# True operadic algebra for OpenCAModel: associative sequential composition (`compose_open`),
# parallel tensor (`otimes_open`), and open undirected wiring diagram application
# (`oapply_open`), preserving explicit input/output interfaces and associative hierarchical
# parameter/seed paths (`Dict{Vector{Symbol}, Any}` / `Dict{Vector{Symbol}, UInt64}`).

"""
    param_paths(m::OpenCAModel) -> Dict{Vector{Symbol},Any}

Hierarchical parameter paths of an [`OpenCAModel`](@ref), mapping each leaf parameter path
`[component_path..., param_name]` to its default value. Composes associatively under
[`compose_open`](@ref), [`otimes_open`](@ref) and [`oapply_open`](@ref).
"""
param_paths(m::OpenCAModel) = m.param_paths

"""
    seed_paths(m::OpenCAModel) -> Dict{Vector{Symbol},UInt64}

Hierarchical PRNG seed-mixing keys of an [`OpenCAModel`](@ref), mapping each leaf
component path `Vector{Symbol}` to its deterministic `UInt64` seed mix. Composes
associatively under [`compose_open`](@ref), [`otimes_open`](@ref) and [`oapply_open`](@ref)
so `(A ⋅ B) ⋅ C` and `A ⋅ (B ⋅ C)` draw identical counter-based random streams.
"""
seed_paths(m::OpenCAModel) = m.seed_paths

# Disjoint-set union-find over integer slot indices.
struct _SlotUF
    parent::Vector{Int}
    _SlotUF(n::Int) = new(collect(1:n))
end

function _uf_find!(uf::_SlotUF, i::Int)
    while uf.parent[i] != i
        uf.parent[i] = uf.parent[uf.parent[i]]
        i = uf.parent[i]
    end
    return i
end

function _uf_union!(uf::_SlotUF, a::Int, b::Int)
    ra, rb = _uf_find!(uf, a), _uf_find!(uf, b)
    ra == rb && return ra
    hi, lo = max(ra, rb), min(ra, rb)
    uf.parent[hi] = lo
    return lo
end

# Disambiguate repeated leaf base paths left-to-right so flattening is strictly associative.
function _resolve_leaf_paths(leaves::Vector{_OpenLeaf})
    counts = Dict{Vector{Symbol}, Int}()
    for leaf in leaves
        counts[leaf.base_path] = get(counts, leaf.base_path, 0) + 1
    end
    seen = Dict{Vector{Symbol}, Int}()
    used = Set{Vector{Symbol}}()
    resolved = Vector{Vector{Symbol}}(undef, length(leaves))
    for (k, leaf) in enumerate(leaves)
        bp = leaf.base_path
        if counts[bp] == 1 && !(bp in used)
            cand = copy(bp)
        else
            idx = get(seen, bp, 0) + 1
            seen[bp] = idx
            cand = vcat(bp[1:(end - 1)], Symbol(bp[end], :_, idx))
            while cand in used
                idx += 1
                seen[bp] = idx
                cand = vcat(bp[1:(end - 1)], Symbol(bp[end], :_, idx))
            end
        end
        push!(used, cand)
        resolved[k] = cand
    end
    return resolved
end

# Build an OpenCAModel from flattened leaves, a union-find over all leaf-layer slots,
# and explicit outer port / input / output specifications `(name => rep_slot)`.
function _build_open_composite(
        leaves::Vector{_OpenLeaf},
        slot_ids::Vector{Vector{Int}},
        uf::_SlotUF,
        outer_ports_spec::Vector{Pair{Symbol, Int}},
        outer_inputs_spec::Vector{Pair{Symbol, Int}},
        outer_outputs_spec::Vector{Pair{Symbol, Int}};
        dims::Integer = 2,
        space = nothing,
        name::Symbol = :composite,
        shared_randomness::Bool = false
    )
    L = length(leaves)
    L >= 1 || throw(ArgumentError("an open composite needs at least one leaf model"))

    resolved_paths = _resolve_leaf_paths(leaves)
    leaf_names = [Symbol(join(p, :_)) for p in resolved_paths]

    # Collect equivalence classes (root slot -> members `(leaf_k, local_j)`).
    root_order = Int[]
    root_members = Dict{Int, Vector{Tuple{Int, Int}}}()
    for k in 1:L, j in eachindex(leaves[k].layers)
        r = _uf_find!(uf, slot_ids[k][j])
        if !haskey(root_members, r)
            push!(root_order, r)
            root_members[r] = Tuple{Int, Int}[]
        end
        push!(root_members[r], (k, j))
    end

    # Map roots to outer port names (checking distinct outer ports on distinct classes).
    root_to_outer = Dict{Int, Symbol}()
    used_layer_names = Set{Symbol}()
    ordered_roots = Int[]
    final_outer_ports = Symbol[]
    for (pname, sid) in outer_ports_spec
        r = _uf_find!(uf, sid)
        if haskey(root_to_outer, r)
            # Same equivalence class exposed once; keep its assigned name.
            continue
        end
        if pname in used_layer_names
            throw(ArgumentError("duplicate outer port name $pname attached to distinct state layers"))
        end
        root_to_outer[r] = pname
        push!(used_layer_names, pname)
        push!(ordered_roots, r)
        push!(final_outer_ports, pname)
    end

    # Name internal equivalence classes canonically from leaf-appearance order.
    root_to_name = copy(root_to_outer)
    internal_roots = [r for r in root_order if !haskey(root_to_name, r)]
    # Count preferred local names among internal classes to avoid collisions.
    preferred_counts = Dict{Symbol, Int}()
    preferred_name = Dict{Int, Union{Nothing, Symbol}}()
    for r in internal_roots
        lnames = unique(leaves[k].layers[j] for (k, j) in root_members[r])
        if length(lnames) == 1 && !(only(lnames) in used_layer_names)
            nm = only(lnames)
            preferred_name[r] = nm
            preferred_counts[nm] = get(preferred_counts, nm, 0) + 1
        else
            preferred_name[r] = nothing
        end
    end
    for r in internal_roots
        pref = preferred_name[r]
        nm = if pref !== nothing && preferred_counts[pref] == 1 &&
                !(pref in used_layer_names)
            pref
        else
            k1, j1 = first(root_members[r])
            base = Symbol(leaf_names[k1], :_, leaves[k1].layers[j1])
            cand = base
            suffix = 2
            while cand in used_layer_names
                cand = Symbol(base, :_, suffix)
                suffix += 1
            end
            cand
        end
        root_to_name[r] = nm
        push!(used_layer_names, nm)
        push!(ordered_roots, r)
    end

    # Verify single ownership and compatible state variable types per equivalence class.
    declared = Dict{Symbol, CAC.StateVariable}()
    layer_has_owner = Dict{Symbol, Bool}()
    for r in ordered_roots
        lname = root_to_name[r]
        owners = Symbol[]
        chosen_sv = nothing
        for (k, j) in root_members[r]
            sv = leaves[k].layer_vars[j]
            if chosen_sv === nothing
                chosen_sv = sv
            else
                typeof(chosen_sv.default) == typeof(sv.default) ||
                    throw(ArgumentError("layer $lname has type $(typeof(chosen_sv.default)) in one box and $(typeof(sv.default)) in $(leaf_names[k])"))
            end
            if leaves[k].owned[j]
                push!(owners, leaf_names[k])
                chosen_sv = sv
            end
        end
        length(owners) > 1 && throw(LayerConflictError(lname, owners))
        declared[lname] = chosen_sv
        layer_has_owner[lname] = !isempty(owners)
    end
    layer_order = Symbol[root_to_name[r] for r in ordered_roots]
    length(layer_order) >= 1 ||
        throw(ArgumentError("an open composite needs at least one layer"))

    # Resolve union neighbourhood across all leaves.
    all_graph = all(leaf -> CAC.neighbourhood(leaf.rule) isa CAC.GraphNeighbours, leaves)
    graph = space isa CAC.GraphSpace || (space === nothing && all_graph)
    offsets_of = if graph
        for leaf in leaves
            n = CAC.neighbourhood(leaf.rule)
            n === nothing &&
                throw(ArgumentError("the rule of $(join(leaf.base_path, :_)) must name its neighbourhood to be composed"))
            n isa CAC.GraphNeighbours ||
                throw(ArgumentError("on a GraphSpace every leaf rule must read GraphNeighbours(), not $n"))
        end
        [CartesianIndex{1}[] for _ in leaves]
    else
        lattice = space === nothing ? CAC.Torus(ntuple(_ -> 201, dims)...) : _large(space)
        map(leaves) do leaf
            n = CAC.neighbourhood(leaf.rule)
            n === nothing &&
                throw(ArgumentError("the rule of $(join(leaf.base_path, :_)) must name its neighbourhood to be composed"))
            return collect(CAC.neighbourhood_offsets(n, lattice))
        end
    end
    union_offsets = graph ? CartesianIndex{1}[] : unique(reduce(vcat, offsets_of))

    # Build hierarchical param_paths, seed_paths, targets, and _Box execution descriptors.
    ppaths = Dict{Vector{Symbol}, Any}()
    spaths = Dict{Vector{Symbol}, UInt64}()
    targets = Vector{Vector{Symbol}}(undef, L)
    prepared = Vector{_Box}(undef, L)
    for k in 1:L
        leaf = leaves[k]
        rpath = resolved_paths[k]
        mix = hash(rpath)
        spaths[rpath] = mix
        for (pn, pv) in pairs(leaf.params)
            ppaths[vcat(rpath, pn)] = pv
        end
        t_k = Symbol[
            root_to_name[_uf_find!(uf, slot_ids[k][j])]
                for j in eachindex(leaf.layers)
        ]
        targets[k] = t_k
        nbrs = graph ? Int[] : Vector{Int}(_positions(offsets_of[k], union_offsets))
        prepared[k] = _Box(
            leaf_names[k], leaf.rule, leaf.layers, t_k, leaf.owned, nbrs,
            graph, length(leaf.layers) == 1, mix, shared_randomness
        )
    end

    rule = CAC.LocalRule(
        _ComposedRule(Tuple(prepared), length(layer_order) == 1),
        graph ? CAC.GraphNeighbours() : CAC.Offsets(union_offsets)
    )
    parameters = [CAC.Parameter(leaf_names[k], leaves[k].params) for k in 1:L]
    fields = (;)
    for leaf in leaves
        clash = intersect(keys(fields), keys(leaf.fields))
        isempty(clash) ||
            throw(ArgumentError("kernel fields $(collect(clash)) are declared by more than one box"))
        fields = merge(fields, leaf.fields)
    end
    covariates = unique(reduce(vcat, [leaf.covariates for leaf in leaves]; init = Symbol[]))
    statevars = [
        CAC.StateVariable(
            t, declared[t].default; domain = declared[t].domain,
            description = declared[t].description
        )
            for t in layer_order
    ]
    model = CAC.CAModel(
        rule; name, states = statevars, parameters, fields, covariates,
        description = "open composite of " * join(leaf_names, ", ")
    )

    final_inputs = Symbol[
        root_to_name[_uf_find!(uf, sid)]
            for (_, sid) in outer_inputs_spec
    ]
    final_outputs = Symbol[
        root_to_name[_uf_find!(uf, sid)]
            for (_, sid) in outer_outputs_spec
    ]
    final_reads = Symbol[p for p in final_outer_ports if !layer_has_owner[p]]

    return OpenCAModel(
        model, final_outer_ports, final_reads, final_inputs, final_outputs,
        ppaths, spaths, leaves, targets, true
    )
end

# Populate slot IDs and intra-model layer unions for a sequence of OpenCAModel operands.
function _collect_operand_slots(
        operands::AbstractVector{OpenCAModel},
        leaf_overrides::Union{Nothing, Vector{Vector{Symbol}}} = nothing
    )
    leaves = _OpenLeaf[]
    slot_ids = Vector{Vector{Int}}()
    total_slots = 0
    # Record, for each operand `o`, a Dict mapping each state layer name of `o.model` -> slot id.
    operand_layer_slot = Vector{Dict{Symbol, Int}}(undef, length(operands))
    unions_to_apply = Tuple{Int, Int}[]

    for (idx, op) in enumerate(operands)
        lmap = Dict{Symbol, Int}()
        for (lk, leaf) in enumerate(op._leaves)
            new_leaf = if leaf_overrides !== nothing && !op._composite
                _OpenLeaf(
                    leaf_overrides[idx], leaf.rule, leaf.layers, leaf.layer_vars,
                    leaf.owned, leaf.params, leaf.fields, leaf.covariates
                )
            else
                leaf
            end
            push!(leaves, new_leaf)
            sids = Int[]
            t_lk = op._targets[lk]
            for j in eachindex(leaf.layers)
                total_slots += 1
                push!(sids, total_slots)
                lname = t_lk[j]
                if haskey(lmap, lname)
                    push!(unions_to_apply, (lmap[lname], total_slots))
                else
                    lmap[lname] = total_slots
                end
            end
            push!(slot_ids, sids)
        end
        operand_layer_slot[idx] = lmap
    end

    uf = _SlotUF(total_slots)
    for (a, b) in unions_to_apply
        _uf_union!(uf, a, b)
    end
    return leaves, slot_ids, uf, operand_layer_slot
end

"""
    compose_open(A::OpenCAModel, B::OpenCAModel; dims=2, space=nothing,
                 name=nothing, shared_randomness=false) -> OpenCAModel

Associative sequential composition `A ⋅ B` of two [`OpenCAModel`](@ref)s, wiring each
output layer of `A` (`A.outputs[i]`) to the corresponding input layer of `B`
(`B.inputs[i]`) as a hidden internal layer while keeping `A.inputs` and `B.outputs`
exposed as the composite's outer interface.

Because internal leaves are flattened in left-to-right order, `(A ⋅ B) ⋅ C` and
`A ⋅ (B ⋅ C)` produce identical exposed interfaces, identical [`param_paths`](@ref),
identical [`seed_paths`](@ref), and bit-for-bit identical simulation trajectories.
Throws [`DomainMismatchError`](@ref) if `length(A.outputs) != length(B.inputs)`, and
[`LayerConflictError`](@ref) if both `A` and `B` claim write ownership of a glued layer.
"""
function compose_open(
        A::OpenCAModel, B::OpenCAModel; dims::Integer = 2, space = nothing,
        name::Union{Nothing, Symbol} = nothing, shared_randomness::Bool = false
    )
    length(A.outputs) == length(B.inputs) ||
        throw(DomainMismatchError("composing open CA models", A.outputs, B.inputs))
    leaves, slot_ids, uf, lmaps = _collect_operand_slots(OpenCAModel[A, B])
    mapA, mapB = lmaps[1], lmaps[2]

    for (outA, inB) in zip(A.outputs, B.inputs)
        _uf_union!(uf, mapA[outA], mapB[inB])
    end

    in_spec = Pair{Symbol, Int}[p => mapA[p] for p in A.inputs]
    out_spec = Pair{Symbol, Int}[]
    in_roots = Dict{Int, Symbol}(_uf_find!(uf, sid) => p for (p, sid) in in_spec)
    used_in_names = Set{Symbol}(A.inputs)
    for p in B.outputs
        sid = mapB[p]
        r = _uf_find!(uf, sid)
        if haskey(in_roots, r)
            push!(out_spec, in_roots[r] => sid)
        elseif p in used_in_names
            push!(out_spec, Symbol(p, :_out) => sid)
        else
            push!(out_spec, p => sid)
        end
    end
    ports_spec = vcat(in_spec, out_spec)
    comp_name = name === nothing ? Symbol(A.model.name, :_, B.model.name) : name
    return _build_open_composite(
        leaves, slot_ids, uf, ports_spec, in_spec, out_spec;
        dims, space, name = comp_name, shared_randomness
    )
end

"""
    otimes_open(A::OpenCAModel, B::OpenCAModel; dims=2, space=nothing,
                name=nothing, shared_randomness=false) -> OpenCAModel

Associative parallel tensor product `A ⊗ B` of two [`OpenCAModel`](@ref)s with disjoint
layers and concatenated input/output port lists. Hierarchical [`param_paths`](@ref) and
[`seed_paths`](@ref) compose associatively so `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)` agree on
paths, seeds and simulation dynamics.
"""
function otimes_open(
        A::OpenCAModel, B::OpenCAModel; dims::Integer = 2, space = nothing,
        name::Union{Nothing, Symbol} = nothing, shared_randomness::Bool = false
    )
    leaves, slot_ids, uf, lmaps = _collect_operand_slots(OpenCAModel[A, B])
    mapA, mapB = lmaps[1], lmaps[2]

    # Disambiguate colliding outer port names across A and B only when needed.
    raw_ports = Pair{Symbol, Int}[]
    for p in A.ports
        push!(raw_ports, p => mapA[p])
    end
    for p in B.ports
        push!(raw_ports, p => mapB[p])
    end
    counts = Dict{Symbol, Int}()
    for (p, _) in raw_ports
        counts[p] = get(counts, p, 0) + 1
    end
    seen = Dict{Symbol, Int}()
    used = Set{Symbol}()
    root_name = Dict{Int, Symbol}()
    ports_spec = Pair{Symbol, Int}[]
    for (p, sid) in raw_ports
        r = _uf_find!(uf, sid)
        nm = if counts[p] == 1 && !(p in used)
            p
        else
            k = get(seen, p, 0) + 1
            seen[p] = k
            cand = Symbol(p, :_, k)
            while cand in used
                k += 1
                seen[p] = k
                cand = Symbol(p, :_, k)
            end
            cand
        end
        push!(used, nm)
        root_name[r] = nm
        push!(ports_spec, nm => sid)
    end

    in_spec = Pair{Symbol, Int}[]
    for p in A.inputs
        sid = mapA[p]
        push!(in_spec, root_name[_uf_find!(uf, sid)] => sid)
    end
    for p in B.inputs
        sid = mapB[p]
        push!(in_spec, root_name[_uf_find!(uf, sid)] => sid)
    end
    out_spec = Pair{Symbol, Int}[]
    for p in A.outputs
        sid = mapA[p]
        push!(out_spec, root_name[_uf_find!(uf, sid)] => sid)
    end
    for p in B.outputs
        sid = mapB[p]
        push!(out_spec, root_name[_uf_find!(uf, sid)] => sid)
    end
    comp_name = name === nothing ? Symbol(A.model.name, :_otimes_, B.model.name) : name
    return _build_open_composite(
        leaves, slot_ids, uf, ports_spec, in_spec, out_spec;
        dims, space, name = comp_name, shared_randomness
    )
end

"""
    oapply_open(d::AbstractUWD, boxes::AbstractVector{<:OpenCAModel};
                dims=2, space=nothing, name=:composite, shared_randomness=false) -> OpenCAModel
    oapply_open(d::AbstractUWD, boxes::NamedTuple; kwargs...) -> OpenCAModel

Operadic composition of [`OpenCAModel`](@ref)s along an undirected wiring diagram `d`
(such as one built with Catlab's `@relation`), returning a new [`OpenCAModel`](@ref)
whose exposed `ports` are the outer junctions of `d` rather than closing prematurely into
a bare `CAModel`.

Internal junctions become hidden state layers, outer junctions remain exposed for further
nested `oapply_open`, [`compose_open`](@ref) or [`otimes_open`](@ref) calls, and leaf
[`param_paths`](@ref) and [`seed_paths`](@ref) are flattened associatively so nested
wiring-diagram application agrees with applying the flattened composite diagram.
"""
function oapply_open(
        d::AbstractUWD, boxes::AbstractVector{<:OpenCAModel};
        dims::Integer = 2, space = nothing, name::Symbol = :composite,
        shared_randomness::Bool = false
    )
    nb = nparts(d, :Box)
    length(boxes) == nb ||
        throw(ArgumentError("the diagram has $nb boxes, but $(length(boxes)) models were given"))
    boxnames = _symbol_vec(subpart(d, :name))
    allunique(boxnames) || throw(ArgumentError("box names must be distinct, got $boxnames"))
    variables = _symbol_vec(subpart(d, :variable))

    for (b, open) in enumerate(boxes)
        ps = ports(d, b)
        length(ps) == length(open.ports) ||
            throw(ArgumentError("box $(boxnames[b]) has $(length(ps)) ports, but its model exposes $(length(open.ports))"))
    end

    overrides = [Symbol[bn] for bn in boxnames]
    leaves, slot_ids, uf, lmaps = _collect_operand_slots(OpenCAModel[boxes...], overrides)

    # Wire ports attached to the same junction together.
    junction_rep = Dict{Int, Int}()
    for (b, open) in enumerate(boxes)
        ps = ports(d, b)
        lmap = lmaps[b]
        for (port, layer) in zip(ps, open.ports)
            j = subpart(d, port, :junction)
            sid = lmap[layer]
            if haskey(junction_rep, j)
                _uf_union!(uf, junction_rep[j], sid)
            else
                junction_rep[j] = sid
            end
        end
    end

    outer_js = subpart(d, :outer_junction)
    for j in outer_js
        haskey(junction_rep, j) ||
            throw(ArgumentError("outer junction $(variables[j]) is attached to no box"))
    end

    # Determine ownership of each equivalence class to classify outer inputs vs outputs.
    owned_roots = Set{Int}()
    for (k, leaf) in enumerate(leaves), j in eachindex(leaf.layers)
        leaf.owned[j] && push!(owned_roots, _uf_find!(uf, slot_ids[k][j]))
    end

    ports_spec = Pair{Symbol, Int}[]
    in_spec = Pair{Symbol, Int}[]
    out_spec = Pair{Symbol, Int}[]
    seen_j = Set{Int}()
    for j in outer_js
        j in seen_j && continue
        push!(seen_j, j)
        vname = variables[j]
        sid = junction_rep[j]
        push!(ports_spec, vname => sid)
        if _uf_find!(uf, sid) in owned_roots
            push!(out_spec, vname => sid)
        else
            push!(in_spec, vname => sid)
        end
    end

    return _build_open_composite(
        leaves, slot_ids, uf, ports_spec, in_spec, out_spec;
        dims, space, name, shared_randomness
    )
end

function oapply_open(d::AbstractUWD, boxes::NamedTuple; kwargs...)
    names = _symbol_vec(subpart(d, :name))
    for k in keys(boxes)
        k in names || throw(ArgumentError("the diagram has no box $k; boxes are $names"))
    end
    return oapply_open(d, OpenCAModel[getfield(boxes, n) for n in names]; kwargs...)
end
