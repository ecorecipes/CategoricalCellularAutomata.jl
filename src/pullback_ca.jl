# Categorical pullback (fibered product) on CAModel and ModelMap.
# Given a cospan M1 --m1--> B <--m2-- M2 of ModelMaps over a common base CAModel B,
# computes the fibered product model P whose cell state alphabet is
# {(a, b) ∈ A1 × A2 | m1.h(a) == m2.h(b)}, with lifted union neighbourhood, lifted local
# rule, projection ModelMaps proj1 : P → M1 and proj2 : P → M2 satisfying
# proj1 ⋅ m1 == proj2 ⋅ m2, and the universal mediating morphism `pullback_mediating`.

function _has_finite_domain(m::CAC.CAModel)
    return all(s -> s.domain !== nothing, m.states)
end

"""
    f::ModelMap == g::ModelMap -> Bool

Extensional equality of [`ModelMap`](@ref)s between the same domain and codomain `CAModel`s:
when every state variable of the domain carries a finite `domain`, checks that `f.h` and
`g.h` agree on every cell value and that `f.parameters` and `g.parameters` agree at the
domain's default parameters. Otherwise compares the stored maps directly.
"""
function Base.:(==)(f::ModelMap, g::ModelMap)
    (f.dom === g.dom && f.codom === g.codom) || return false
    if _has_finite_domain(f.dom)
        vals = _domain_values(f.dom)
        all(c -> isequal(f.h(c), g.h(c)), vals) || return false
        p0 = isempty(f.dom.parameters) ? CAC.NullParameters() : CAC.defaults(f.dom)
        return isequal(f.parameters(p0), g.parameters(p0))
    end
    return f.h == g.h && f.parameters == g.parameters
end

struct _PullbackRule{R1 <: CAC.AbstractRule, R2 <: CAC.AbstractRule, I1, I2, N, P1, P2} <:
    CAC.AbstractRule
    rule1::R1
    rule2::R2
    idx1::I1
    idx2::I2
    nbhd::N
    has_p1::Bool
    has_p2::Bool
    def_p1::P1
    def_p2::P2
end

CAC.neighbourhood(r::_PullbackRule) = r.nbhd
function Base.show(io::IO, r::_PullbackRule)
    return print(io, "pullback of (", r.rule1, ", ", r.rule2, ")")
end

@inline _pb_nbrs(nbrs, ::Nothing, proj) = map(proj, nbrs)
@inline _pb_nbrs(nbrs, idx::Tuple, proj) = map(j -> proj(@inbounds(nbrs[j])), idx)

@inline function CAC.local_rule(r::_PullbackRule, cell, nbrs, ctx)
    a, b = cell
    n1 = _pb_nbrs(nbrs, r.idx1, first)
    n2 = _pb_nbrs(nbrs, r.idx2, last)
    p1 = !r.has_p1 ? CAC.NullParameters() :
        (ctx.p isa NamedTuple && haskey(ctx.p, :left) ? ctx.p.left : r.def_p1)
    p2 = !r.has_p2 ? CAC.NullParameters() :
        (ctx.p isa NamedTuple && haskey(ctx.p, :right) ? ctx.p.right : r.def_p2)
    ctx1 = CAC.CellContext(
        p1, ctx.index, ctx.t, ctx.cellid, ctx.seed, ctx.covariates,
        ctx.fields
    )
    ctx2 = CAC.CellContext(
        p2, ctx.index, ctx.t, ctx.cellid, ctx.seed, ctx.covariates,
        ctx.fields
    )
    return (CAC.local_rule(r.rule1, a, n1, ctx1), CAC.local_rule(r.rule2, b, n2, ctx2))
end

function _default_cell_value(m::CAC.CAModel)
    length(m.states) == 1 && return only(m.states).default
    return NamedTuple{_names(m)}(Tuple(s.default for s in m.states))
end

function _lift_pullback_neighbourhood(m1::CAC.CAModel, m2::CAC.CAModel, space, dims)
    n1 = CAC.neighbourhood(m1.rule)
    n2 = CAC.neighbourhood(m2.rule)
    if n1 === nothing
        space === nothing &&
            throw(ArgumentError("the rule of $(m1.name) must name its neighbourhood (or pass `space`)"))
        n1 = CAC.default_neighbourhood(space)
    end
    if n2 === nothing
        space === nothing &&
            throw(ArgumentError("the rule of $(m2.name) must name its neighbourhood (or pass `space`)"))
        n2 = CAC.default_neighbourhood(space)
    end
    n1 == n2 && return n1, nothing, nothing
    g1, g2 = n1 isa CAC.GraphNeighbours, n2 isa CAC.GraphNeighbours
    g1 == g2 ||
        throw(ArgumentError("cannot pull back a graph model $(m1.name) with a lattice model $(m2.name)"))
    g1 && return CAC.GraphNeighbours(), nothing, nothing
    lattice = space === nothing ? CAC.Torus(ntuple(_ -> 201, dims)...) : _large(space)
    o1 = collect(CAC.neighbourhood_offsets(n1, lattice))
    o2 = collect(CAC.neighbourhood_offsets(n2, lattice))
    o1 == o2 && return CAC.Offsets(Tuple(o1)), nothing, nothing
    u = unique(vcat(o1, o2))
    return CAC.Offsets(Tuple(u)), Tuple(_positions(o1, u)), Tuple(_positions(o2, u))
end

"""
    pullback_ca(m1::ModelMap, m2::ModelMap; name=nothing, state_name=:pair,
                cells1=nothing, cells2=nothing, space=nothing, dims=2)
        -> (model::CAModel, proj1::ModelMap, proj2::ModelMap)
    pullback(m1::ModelMap, m2::ModelMap; kwargs...)

Compute the categorical pullback (fibered product) of two [`ModelMap`](@ref)s
`m1 : M1 → B` and `m2 : M2 → B` over a common base `CAModel` `B`.

Constructs the fibered product cell alphabet `P = {(a, b) ∈ A1 × A2 | m1.h(a) == m2.h(b)}`
(from the finite domains of `M1` and `M2`, or explicit `cells1`/`cells2`), lifts both
neighbourhoods to their union and both local rules to act componentwise on `(a, b)` with
shared cell id, time and seed, and returns `(; model, proj1, proj2)` where `proj1 : model → M1`
and `proj2 : model → M2` satisfy `is_model_map(proj1)`, `is_model_map(proj2)` and
`proj1 ⋅ m1 == proj2 ⋅ m2`. (Also available as a method of Catlab's `pullback`.)

Raises [`DomainMismatchError`](@ref) if `m1.codom !== m2.codom`, and `ArgumentError` if
the fibered product is empty or either model uses an `EventRule` or `BlockRule`.
"""
function pullback_ca(
        m1::ModelMap, m2::ModelMap; name::Union{Nothing, Symbol} = nothing,
        state_name::Symbol = :pair, cells1 = nothing, cells2 = nothing,
        space = nothing, dims::Integer = 2
    )
    m1.codom === m2.codom ||
        throw(
        DomainMismatchError(
            "pullback of model maps (common codomain)",
            m1.codom.name, m2.codom.name
        )
    )
    M1, M2, B = m1.dom, m2.dom, m1.codom
    for m in (M1, M2)
        m.rule isa Union{CAC.EventRule, CAC.BlockRule} &&
            throw(ArgumentError("pullback_ca does not support EventRule or BlockRule on $(m.name)"))
    end

    vals1 = cells1 === nothing ? _domain_values(M1) : collect(cells1)
    vals2 = cells2 === nothing ? _domain_values(M2) : collect(cells2)
    raw_fiber = [(a, b) for a in vals1 for b in vals2 if isequal(m1.h(a), m2.h(b))]
    isempty(raw_fiber) &&
        throw(ArgumentError("fibered product of $(M1.name) and $(M2.name) over $(B.name) is empty"))
    fiber = [x for x in raw_fiber]

    d1, d2 = _default_cell_value(M1), _default_cell_value(M2)
    default_pair = (isequal(m1.h(d1), m2.h(d2)) && (d1, d2) in fiber) ? (d1, d2) :
        first(fiber)

    nbhd, idx1, idx2 = _lift_pullback_neighbourhood(M1, M2, space, dims)
    has_p1 = !isempty(M1.parameters)
    has_p2 = !isempty(M2.parameters)
    def_p1 = has_p1 ? CAC.defaults(M1) : CAC.NullParameters()
    def_p2 = has_p2 ? CAC.defaults(M2) : CAC.NullParameters()

    rule = _PullbackRule(
        M1.rule, M2.rule, idx1, idx2, nbhd, has_p1, has_p2, def_p1,
        def_p2
    )

    params = if !has_p1 && !has_p2
        CAC.Parameter[]
    else
        CAC.Parameter[
            CAC.Parameter(:left, CAC.defaults(M1)),
            CAC.Parameter(:right, CAC.defaults(M2)),
        ]
    end

    f1 = map(f -> _lift_field(f, first), M1.fields)
    f2 = map(f -> _lift_field(f, last), M2.fields)
    clash = intersect(keys(f1), keys(f2))
    isempty(clash) ||
        throw(ArgumentError("pullback_ca: kernel fields $(collect(clash)) clash between $(M1.name) and $(M2.name)"))
    fields = merge(f1, f2)
    covariates = unique(vcat(M1.covariates, M2.covariates))

    pb_name = name === nothing ? Symbol(M1.name, :_x_, M2.name, :_over_, B.name) : name
    sv = CAC.StateVariable[
        CAC.StateVariable(
            state_name, default_pair; domain = fiber,
            description = "fibered product of $(M1.name) and $(M2.name) over $(B.name)"
        ),
    ]
    model = CAC.CAModel(
        rule; name = pb_name, states = sv, parameters = params, fields,
        covariates,
        description = "pullback of $(M1.name) and $(M2.name) over $(B.name)"
    )

    p1_map = !has_p1 ? (_ -> CAC.NullParameters()) : (p -> p.left)
    p2_map = !has_p2 ? (_ -> CAC.NullParameters()) : (p -> p.right)
    proj1 = ModelMap(model, M1, first; parameters = p1_map)
    proj2 = ModelMap(model, M2, last; parameters = p2_map)
    return (; model, proj1, proj2)
end

pullback(m1::ModelMap, m2::ModelMap; kwargs...) = pullback_ca(m1, m2; kwargs...)

"""
    pullback_mediating(pb, f1::ModelMap, f2::ModelMap) -> ModelMap

Construct the unique mediating [`ModelMap`](@ref) `u : X → pb.model` induced by the
universal property of the pullback `pb = pullback_ca(m1, m2)` from a cone `f1 : X → M1`,
`f2 : X → M2` satisfying `f1 ⋅ m1 == f2 ⋅ m2`. Satisfies `u ⋅ pb.proj1 == f1` and
`u ⋅ pb.proj2 == f2`.
"""
function pullback_mediating(pb::NamedTuple, f1::ModelMap, f2::ModelMap)
    f1.dom === f2.dom ||
        throw(
        DomainMismatchError(
            "pullback_mediating (common domain)", f1.dom.name,
            f2.dom.name
        )
    )
    f1.codom === pb.proj1.codom ||
        throw(
        DomainMismatchError(
            "pullback_mediating (first leg)", pb.proj1.codom.name,
            f1.codom.name
        )
    )
    f2.codom === pb.proj2.codom ||
        throw(
        DomainMismatchError(
            "pullback_mediating (second leg)", pb.proj2.codom.name,
            f2.codom.name
        )
    )
    fiber = only(pb.model.states).domain
    if _has_finite_domain(f1.dom) && fiber !== nothing
        for c in _domain_values(f1.dom)
            pair = (f1.h(c), f2.h(c))
            pair in fiber ||
                throw(ArgumentError("pullback_mediating: cone does not commute on cell state $c: $pair is not in the fibered product"))
        end
    end
    h = c -> (f1.h(c), f2.h(c))
    p_map = if isempty(pb.model.parameters)
        _ -> CAC.NullParameters()
    else
        p -> (left = f1.parameters(p), right = f2.parameters(p))
    end
    return ModelMap(f1.dom, pb.model, h; parameters = p_map)
end
