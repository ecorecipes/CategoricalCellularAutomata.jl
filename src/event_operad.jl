# Additive propensity operad for CellularAutomataCore.EventRule: independent continuous-time
# Gillespie processes combine via disjoint-union events with additive total propensity
# λ_total(x) = Σ_i λ_i(x). Associative (by flattening leaf event generators), commutative up
# to event relabelling, with an empty zero-propensity unit.

struct _ZeroEventFn end
(::_ZeroEventFn)(cell, nbrs, ctx) = ()
Base.nameof(::_ZeroEventFn) = :zero_event

struct _EventTerm{F,I,N}
    f::F
    nbr_idx::I     # nothing (pass nbrs directly) or NTuple{K,Int} indexing into union offsets
    orig_nbhd::N   # original neighbourhood of this leaf term for re-flattening
end

struct _PropensitySum{T<:Tuple}
    terms::T
end
Base.nameof(::_PropensitySum) = :propensity_sum

@inline _pick_nbrs(nbrs, ::Nothing) = nbrs
@inline _pick_nbrs(nbrs, idx::Tuple) = map(i -> @inbounds(nbrs[i]), idx)

@inline _concat_tuples(::Tuple{}) = ()
@inline _concat_tuples(t::Tuple{Tuple}) = first(t)
@inline _concat_tuples(t::Tuple{Tuple,Vararg{Tuple}}) = (first(t)...,
                                                         _concat_tuples(Base.tail(t))...)

function _concat_transitions(parts::Tuple)
    if all(p -> p isa Tuple, parts)
        return _concat_tuples(parts)
    end
    out = Pair[]
    for p in parts
        for tr in p
            push!(out, tr)
        end
    end
    return out
end

function (ps::_PropensitySum)(cell, nbrs, ctx)
    parts = map(t -> t.f(cell, _pick_nbrs(nbrs, t.nbr_idx), ctx), ps.terms)
    return _concat_transitions(parts)
end

function _extract_event_terms(r::CAC.EventRule)
    r.f isa _ZeroEventFn && return Tuple{Any,Any}[]
    if r.f isa _PropensitySum
        return Tuple{Any,Any}[(t.f, t.orig_nbhd) for t in r.f.terms]
    end
    return Tuple{Any,Any}[(r.f, r.neighbourhood)]
end

function _merge_event_states(rules)
    specified = [r.states for r in rules if r.states !== nothing]
    isempty(specified) && return nothing
    acc = collect(first(specified))
    for s in specified[2:end]
        acc = intersect(acc, collect(s))
    end
    isempty(acc) &&
        throw(ArgumentError("combined EventRules have disjoint allowed `states` domains"))
    return acc
end

"""
    propensity_sum(rules::CellularAutomataCore.EventRule...; space=nothing, dims=2)
        -> CellularAutomataCore.EventRule
    propensity_sum(rules::AbstractVector{<:CellularAutomataCore.EventRule};
                   space=nothing, dims=2) -> CellularAutomataCore.EventRule

Combine independent Gillespie `EventRule`s via the additive propensity operad: each cell's
transition list is the disjoint union of the component rules' `rate => new_state` pairs, so
its total exit propensity is the exact sum `Σ_i λ_i(x)` and competing channels fire with
probabilities proportional to their rates.

Nested `propensity_sum` / [`compose_event_rules`](@ref) calls flatten their leaf terms so
composition is strictly associative, commutative up to event relabelling (identical
destination rate distributions), and unital with respect to `propensity_sum()` (the zero
event rule returning `()`). When component rules use different lattice neighbourhoods, the
composite reads the union of their offsets resolved on `space` (or a `dims`-dimensional
torus if `space === nothing`).
"""
function propensity_sum(rules::AbstractVector{<:CAC.EventRule}; space=nothing,
                        dims::Integer=2)
    isempty(rules) && return CAC.EventRule(_ZeroEventFn(), nothing)
    leaf_pairs = Tuple{Any,Any}[]
    for r in rules
        append!(leaf_pairs, _extract_event_terms(r))
    end
    merged_states = _merge_event_states(rules)
    isempty(leaf_pairs) &&
        return CAC.EventRule(_ZeroEventFn(), nothing; states=merged_states)
    if length(leaf_pairs) == 1 && length(rules) == 1
        return only(rules)
    end

    nbs = [nb for (_, nb) in leaf_pairs]
    first_nb = first(nbs)

    if all(nb -> nb == first_nb, nbs)
        terms = Tuple(_EventTerm(f, nothing, nb) for (f, nb) in leaf_pairs)
        return CAC.EventRule(_PropensitySum(terms), first_nb; states=merged_states)
    end

    if any(nb -> nb isa CAC.GraphNeighbours, nbs)
        all(nb -> nb isa CAC.GraphNeighbours || nb === nothing, nbs) ||
            throw(ArgumentError("cannot combine a GraphNeighbours EventRule with a lattice EventRule"))
        terms = Tuple(_EventTerm(f, nothing, nb) for (f, nb) in leaf_pairs)
        return CAC.EventRule(_PropensitySum(terms), CAC.GraphNeighbours();
                             states=merged_states)
    end

    # Lattice neighbourhoods: resolve offsets and map each leaf into the union offsets.
    if space === nothing && all(nb -> nb isa CAC.Offsets, nbs)
        nd0 = length(first(first_nb.offsets))
        all(nb -> length(first(nb.offsets)) == nd0, nbs) ||
            throw(ArgumentError("cannot combine Offsets EventRules of different dimensions"))
        offs_list = [collect(nb.offsets) for nb in nbs]
        union_offs = unique(reduce(vcat, offs_list))
        terms = Tuple(_EventTerm(leaf_pairs[i][1],
                                 Tuple(_positions(offs_list[i], union_offs)),
                                 leaf_pairs[i][2])
                      for i in eachindex(leaf_pairs))
        return CAC.EventRule(_PropensitySum(terms), CAC.Offsets(Tuple(union_offs));
                             states=merged_states)
    end

    if any(isnothing, nbs) && space === nothing
        throw(ArgumentError("combining EventRules with mixed unnamed (`nothing`) and named neighbourhoods requires `space`"))
    end
    lattice = space === nothing ? CAC.Torus(ntuple(_ -> 201, dims)...) : _large(space)
    offs_list = map(nbs) do nb
        resolved_nb = nb === nothing ? CAC.default_neighbourhood(space) : nb
        return collect(CAC.neighbourhood_offsets(resolved_nb, lattice))
    end
    union_offs = unique(reduce(vcat, offs_list))
    terms = Tuple(_EventTerm(leaf_pairs[i][1],
                             Tuple(_positions(offs_list[i], union_offs)),
                             leaf_pairs[i][2])
                  for i in eachindex(leaf_pairs))
    return CAC.EventRule(_PropensitySum(terms), CAC.Offsets(Tuple(union_offs));
                         states=merged_states)
end

function propensity_sum(rules::CAC.EventRule...; space=nothing, dims::Integer=2)
    return propensity_sum(CAC.EventRule[rules...]; space, dims)
end

"""
    compose_event_rules(r1::CellularAutomataCore.EventRule,
                        r2::CellularAutomataCore.EventRule;
                        space=nothing, dims=2) -> CellularAutomataCore.EventRule

Binary operation of the additive propensity operad: combines two independent Gillespie
`EventRule`s via [`propensity_sum`](@ref)`(r1, r2; space, dims)` with disjoint-union events
and additive total rate `λ₁(x) + λ₂(x)`.
"""
function compose_event_rules(r1::CAC.EventRule, r2::CAC.EventRule; space=nothing,
                             dims::Integer=2)
    return propensity_sum(CAC.EventRule[r1, r2]; space, dims)
end

"""
    total_propensity(r::CellularAutomataCore.EventRule, cell, nbrs, ctx) -> Float64

The total exit rate `Σ λ(x → y)` of `r` at local configuration `(cell, nbrs, ctx)`.
Throws `ArgumentError` if any transition rate is negative or non-finite.
"""
function total_propensity(r::CAC.EventRule, cell, nbrs, ctx)
    trs = r.f(cell, nbrs, ctx)
    acc = 0.0
    for tr in trs
        rate = Float64(first(tr))
        (isfinite(rate) && rate >= 0.0) ||
            throw(ArgumentError("EventRule transition rate must be finite and nonnegative, got $rate"))
        acc += rate
    end
    return acc
end

"""
    event_rate_distribution(r::CellularAutomataCore.EventRule, cell, nbrs, ctx)
        -> Dict{Any,Float64}

Aggregate `r`'s transition list `rate => new_state` by destination state `new_state`,
summing rates of parallel transitions into the same destination (omitting zero-rate
entries). Two composed `EventRule`s define the same continuous-time Markov chain generator
iff their `event_rate_distribution`s agree on every local configuration.
"""
function event_rate_distribution(r::CAC.EventRule, cell, nbrs, ctx)
    trs = r.f(cell, nbrs, ctx)
    out = Dict{Any,Float64}()
    for tr in trs
        rate = Float64(first(tr))
        (isfinite(rate) && rate >= 0.0) ||
            throw(ArgumentError("EventRule transition rate must be finite and nonnegative, got $rate"))
        rate > 0.0 || continue
        dst = last(tr)
        out[dst] = get(out, dst, 0.0) + rate
    end
    return out
end
