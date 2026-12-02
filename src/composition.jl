# Composition of CellularAutomataCore models with undirected wiring diagrams. Each box is a CAModel
# exposing some of its state layers as ports; junctions identify layers across boxes. The composite is
# the pairing, in the product of all its layers, of each box's update restricted to the layers it owns,
# which is the product theorem of the categorical framework applied to whole models. Each layer has at
# most one owner; boxes read shared layers freely. Random numbers are drawn per box: each box's rule
# sees a seed derived from its name, unless `shared_randomness=true`.

# Internal leaf descriptor for flat, strictly associative operadic OpenCAModel composition.
struct _OpenLeaf
    base_path::Vector{Symbol}
    rule::CAC.AbstractRule
    layers::Vector{Symbol}
    layer_vars::Vector{CAC.StateVariable}
    owned::Vector{Bool}
    params::NamedTuple
    fields::NamedTuple
    covariates::Vector{Symbol}
end

"""
    OpenCAModel(model; ports=all states, reads=(), inputs=nothing, outputs=nothing)

A CellularAutomataCore `CAModel` with some of its state layers exposed as
ports, in order, for composition with an undirected wiring diagram
([`oapply`](@ref), [`oapply_open`](@ref)) or sequential/parallel open composition
([`compose_open`](@ref), [`otimes_open`](@ref)). Layers listed in `reads` are read
but not updated by this model: in a composite, its rule's result for them is ignored,
and another box may own them.

Explicit `inputs` and `outputs` layer port lists may also be supplied (when given,
`ports` defaults to `unique(vcat(inputs, outputs))` and `reads` defaults to input
layers not in `outputs`). Hierarchical parameter and seed paths are tracked in
`param_paths` and `seed_paths` (`Dict{Vector{Symbol}, Any}` and
`Dict{Vector{Symbol}, UInt64}`) and compose associatively under [`compose_open`](@ref),
[`otimes_open`](@ref) and [`oapply_open`](@ref).
"""
struct OpenCAModel
    model::CAC.CAModel
    ports::Vector{Symbol}
    reads::Vector{Symbol}
    inputs::Vector{Symbol}
    outputs::Vector{Symbol}
    param_paths::Dict{Vector{Symbol}, Any}
    seed_paths::Dict{Vector{Symbol}, UInt64}
    _leaves::Vector{_OpenLeaf}
    _targets::Vector{Vector{Symbol}}
    _composite::Bool
    function OpenCAModel(
            model::CAC.CAModel, ports::Vector{Symbol}, reads::Vector{Symbol},
            inputs::Vector{Symbol}, outputs::Vector{Symbol},
            param_paths::Dict{Vector{Symbol}, Any},
            seed_paths::Dict{Vector{Symbol}, UInt64},
            leaves::Vector{_OpenLeaf}, targets::Vector{Vector{Symbol}},
            composite::Bool
        )
        return new(
            model, ports, reads, inputs, outputs, param_paths, seed_paths, leaves,
            targets, composite
        )
    end
end

function OpenCAModel(
        model::CAC.CAModel; ports = nothing, reads = nothing, inputs = nothing,
        outputs = nothing
    )
    sv = CAC.states(model)
    names = Symbol[s.name for s in sv]
    if inputs !== nothing || outputs !== nothing
        ins = inputs === nothing ? Symbol[] : Symbol[inputs...]
        outs = outputs === nothing ? Symbol[] : Symbol[outputs...]
        for p in vcat(ins, outs)
            p in names ||
                throw(ArgumentError("model $(model.name) has no state $p; states are $names"))
        end
        allunique(ins) || throw(ArgumentError("inputs must be distinct, got $ins"))
        allunique(outs) || throw(ArgumentError("outputs must be distinct, got $outs"))
        ps = ports === nothing ? unique(vcat(ins, outs)) : Symbol[ports...]
        rs = reads === nothing ? Symbol[p for p in ins if !(p in outs)] : Symbol[reads...]
    else
        ps = ports === nothing ? copy(names) : Symbol[ports...]
        rs = reads === nothing ? Symbol[] : Symbol[reads...]
        ins = copy(rs)
        outs = Symbol[p for p in ps if !(p in rs)]
    end
    for p in ps
        p in names ||
            throw(ArgumentError("model $(model.name) has no state $p; states are $names"))
    end
    allunique(ps) || throw(ArgumentError("ports must be distinct, got $ps"))
    for r in rs
        r in ps ||
            throw(ArgumentError("a read-only layer must be a port; $r is not one of $ps"))
    end
    base_path = Symbol[model.name]
    ppaths = Dict{Vector{Symbol}, Any}(
        Symbol[model.name, p.name] => p.default
            for p in CAC.parameters(model)
    )
    spaths = Dict{Vector{Symbol}, UInt64}(base_path => hash(base_path))
    owned = Bool[!(s.name in rs) for s in sv]
    leaf = _OpenLeaf(
        base_path, model.rule, copy(names), copy(sv), owned,
        CAC.defaults(model), model.fields, copy(model.covariates)
    )
    return OpenCAModel(
        model, ps, rs, ins, outs, ppaths, spaths, _OpenLeaf[leaf],
        Vector{Symbol}[copy(names)], false
    )
end

function Base.show(io::IO, m::OpenCAModel)
    print(io, "OpenCAModel ", m.model.name, " with ports (", join(m.ports, ", "), ")")
    isempty(m.reads) || print(io, ", reading (", join(m.reads, ", "), ")")
    return nothing
end

# One box of a composite, prepared for the composite rule.
struct _Box{R}
    name::Symbol
    rule::R
    layers::Vector{Symbol}        # the model's own state names
    targets::Vector{Symbol}       # the composite layer of each
    owned::Vector{Bool}           # whether the box updates that layer
    neighbours::Vector{Int}       # positions of the box's neighbours in the composite's
    all::Bool                     # on a graph: every neighbour, in the graph's order
    single::Bool                  # a one-layer model has scalar cells
    seedmix::UInt64
    shared::Bool                  # whether to reuse the composite's seed unmodified
end

# The composite local rule: each box sees its own view of the cell and its neighbours, its own
# parameters and its own random numbers, and writes the layers it owns.
struct _ComposedRule{B <: Tuple}
    boxes::B
    single::Bool                  # true when the composite itself has one layer (scalar cells)
end

# The core shows a rule by its function's name.
Base.nameof(r::_ComposedRule) = Symbol(join((b.name for b in r.boxes), " + "))

@inline function _view(box::_Box, cell::NamedTuple)
    box.single && return getfield(cell, only(box.targets))
    return NamedTuple{Tuple(box.layers)}(Tuple(getfield(cell, k) for k in box.targets))
end
@inline function _view_scalar(box::_Box, cell)
    box.single && return cell
    return NamedTuple{Tuple(box.layers)}(ntuple(_ -> cell, length(box.layers)))
end

function (r::_ComposedRule)(cell, nbrs, ctx)
    out = cell
    for box in r.boxes
        view = r.single ? _view_scalar(box, cell) : _view(box, cell)
        nb = if r.single
            box.all ? Tuple(_view_scalar(box, n) for n in nbrs) :
                Tuple(_view_scalar(box, nbrs[i]) for i in box.neighbours)
        else
            box.all ? Tuple(_view(box, n) for n in nbrs) :
                Tuple(_view(box, nbrs[i]) for i in box.neighbours)
        end
        p = ctx.p isa NamedTuple && haskey(ctx.p, box.name) ? getfield(ctx.p, box.name) :
            ctx.p
        seed = box.shared ? ctx.seed : hash(box.seedmix, ctx.seed)
        bctx = CAC.CellContext(
            p, ctx.index, ctx.t, ctx.cellid, seed,
            ctx.covariates, ctx.fields
        )
        new = CAC.local_rule(box.rule, view, nb, bctx)
        for (k, layer) in enumerate(box.layers)
            box.owned[k] || continue
            v = box.single ? new : getfield(new, layer)
            out = r.single ? v : merge(out, NamedTuple{(box.targets[k],)}((v,)))
        end
    end
    return out
end

function _symbol_vec(xs)
    out = Symbol[]
    for x in xs
        push!(out, Symbol(x))
    end
    return out
end

"""
    oapply(diagram, boxes; dims=2, space=nothing, name=:composite, shared_randomness=false) -> CAModel

Compose CellularAutomataCore models along an undirected wiring diagram, such as
one written with Catlab's `@relation`. `boxes` gives an [`OpenCAModel`](@ref)
for each box of the diagram, as a vector in the diagram's order or a
`NamedTuple` by box name. A research extension, beyond the papers. (A method of
Catlab's `oapply`.)

The ports of each box are matched, in order, to the junctions its ports attach
to, and every junction attached to a box becomes one state layer of the
composite, named after the junction's variable. Layers a box does not expose
become layers of their own, named `box_layer`. This returns a closed `CAModel`
holding all such layers rather than an `OpenCAModel` restricted to outer ports;
wrap the result in [`OpenCAModel`](@ref) to expose ports for further nested
composition. Any outer junction attached to no box raises `ArgumentError`. Each
layer is updated by the one box that owns it: the box that exposes it without
listing it in `reads`. Two owners raise [`LayerConflictError`](@ref); a layer
without one keeps its state. All boxes update synchronously from the same state,
so the composite is the pairing of the boxes' updates, and its neighbourhood is
the union of theirs.

The composite's parameters are the boxes' default parameters, one
`NamedTuple` per box, named after the box. Its kernel fields and covariates
are the union of the boxes'. Each box draws its own random numbers from an
order-preserving hash of its name and the problem seed (`hash(hash(name), seed)`),
unless `shared_randomness=true`, in which case boxes receive the problem seed
unmodified and draw the same uniforms for the same draw numbers. Every box's
rule must name its neighbourhood (`Moore`, `VonNeumann`, `Hexagonal`, `Offsets`,
...), which is resolved on `space`, a CellularAutomataCore space of the kind the
composite will run on (a hexagonal grid for `Hexagonal` neighbourhoods; only
its shape matters, not its size), or, if `space` is `nothing`, on a square
lattice of `dims` dimensions. On a `GraphSpace` every box must read
`GraphNeighbours()`, and the composite does too. The composite must have at
least one layer.
"""
function oapply(
        d::AbstractUWD, boxes::AbstractVector{OpenCAModel}; dims::Integer = 2,
        space = nothing, name::Symbol = :composite, shared_randomness::Bool = false
    )
    nb = nparts(d, :Box)
    length(boxes) == nb ||
        throw(ArgumentError("the diagram has $nb boxes, but $(length(boxes)) models were given"))
    boxnames = _symbol_vec(subpart(d, :name))
    allunique(boxnames) || throw(ArgumentError("box names must be distinct, got $boxnames"))
    variables = _symbol_vec(subpart(d, :variable))

    # the composite layer of each box layer, and who owns it
    target = Dict{Tuple{Int, Symbol}, Symbol}()
    owners = Dict{Symbol, Vector{Symbol}}()
    declared = Dict{Symbol, CAC.StateVariable}()
    order = Symbol[]
    attached_junctions = Set{Int}()
    for (b, open) in enumerate(boxes)
        ps = ports(d, b)
        length(ps) == length(open.ports) ||
            throw(ArgumentError("box $(boxnames[b]) has $(length(ps)) ports, but its model exposes $(length(open.ports))"))
        for (port, layer) in zip(ps, open.ports)
            j = subpart(d, port, :junction)
            push!(attached_junctions, j)
            target[(b, layer)] = variables[j]
        end
        for s in CAC.states(open.model)
            t = get!(target, (b, s.name), Symbol(boxnames[b], :_, s.name))
            if haskey(declared, t)
                typeof(declared[t].default) == typeof(s.default) ||
                    throw(ArgumentError("layer $t has type $(typeof(declared[t].default)) in one box and $(typeof(s.default)) in $(boxnames[b])"))
            else
                push!(order, t)
            end
            owns = !(s.name in open.reads)
            owns && push!(get!(owners, t, Symbol[]), boxnames[b])
            (owns || !haskey(declared, t)) && (declared[t] = s)
        end
    end
    for j in subpart(d, :outer_junction)
        j in attached_junctions ||
            throw(ArgumentError("outer junction $(variables[j]) is attached to no box"))
    end
    for (t, os) in owners
        length(os) > 1 && throw(LayerConflictError(t, os))
    end
    length(order) >= 1 ||
        throw(ArgumentError("a composite needs at least one layer, got $(length(order))"))

    # the union neighbourhood, resolved on a lattice of the given shape large enough for any
    # radius in use (on a graph, every box reads all neighbours)
    graph = space isa CAC.GraphSpace
    lattice = space === nothing ? CAC.Torus(ntuple(_ -> 201, dims)...) :
        graph ? space : _large(space)
    offsets_of = map(boxes) do open
        n = CAC.neighbourhood(open.model.rule)
        n === nothing &&
            throw(ArgumentError("the rule of $(open.model.name) must name its neighbourhood to be composed"))
        if graph
            n isa CAC.GraphNeighbours ||
                throw(ArgumentError("on a GraphSpace the rule of $(open.model.name) must read GraphNeighbours(), not $n"))
            return CartesianIndex{1}[]
        end
        return collect(CAC.neighbourhood_offsets(n, lattice))
    end
    union_offsets = unique(reduce(vcat, offsets_of))

    prepared = map(enumerate(boxes)) do (b, open)
        layers = [s.name for s in CAC.states(open.model)]
        targets = [target[(b, l)] for l in layers]
        owned = [!(l in open.reads) for l in layers]
        nbrs = graph ? Int[] : Vector{Int}(_positions(offsets_of[b], union_offsets))
        mix = hash(boxnames[b])
        return _Box(
            boxnames[b], open.model.rule, layers, targets, owned, nbrs, graph,
            length(layers) == 1, mix, shared_randomness
        )
    end
    rule = CAC.LocalRule(
        _ComposedRule(Tuple(prepared), length(order) == 1),
        graph ? CAC.GraphNeighbours() : CAC.Offsets(union_offsets)
    )

    parameters = [
        CAC.Parameter(boxnames[b], CAC.defaults(open.model))
            for (b, open) in enumerate(boxes)
    ]
    fields = (;)
    for open in boxes
        clash = intersect(keys(fields), keys(open.model.fields))
        isempty(clash) ||
            throw(ArgumentError("kernel fields $(collect(clash)) are declared by more than one box"))
        fields = merge(fields, open.model.fields)
    end
    covariates = unique(reduce(vcat, [open.model.covariates for open in boxes]))
    statevars = [
        CAC.StateVariable(
            t, declared[t].default; domain = declared[t].domain,
            description = declared[t].description
        ) for t in order
    ]
    return CAC.CAModel(
        rule; name, states = statevars, parameters, fields, covariates,
        description = "composite of " * join(boxnames, ", ")
    )
end

# A lattice of the same shape and edges as `space`, large enough for any radius in use.
function _large(space::CAC.Lattice{N, S}) where {N, S}
    return CAC.Lattice(ntuple(_ -> 201, N), CAC.boundaries(space), S())
end
function _large(space)
    return throw(ArgumentError("space must be a CellularAutomataCore lattice or GraphSpace, got $space"))
end

function oapply(
        d::AbstractUWD,
        boxes::NamedTuple{<:Any, <:Tuple{OpenCAModel, Vararg{OpenCAModel}}};
        kwargs...
    )
    names = _symbol_vec(subpart(d, :name))
    for k in keys(boxes)
        k in names || throw(ArgumentError("the diagram has no box $k; boxes are $names"))
    end
    return oapply(d, OpenCAModel[getfield(boxes, n) for n in names]; kwargs...)
end
