# Maps between models that read neighbours. A `ModelMap` sends a cell's state to a cell state; a
# sliding block map reads the cell and a window around it, as a rule reads its neighbourhood, so it
# can see what lies between cells (a boundary between two species). It is a map of models when one
# step of the domain followed by the map is the map followed by one step of the codomain. Runs then
# map to runs exactly. A stochastic domain's next state at a cell depends on the random numbers of
# every cell in the window, so a codomain rule has to read those cells' numbers too.
#
# A map can also go the other way about: a cell-by-cell map down, with a section that reads
# neighbours. Then the codomain's rule can be built from the domain's, reading further.

"""
    SlidingBlockMap(dom, codom, h, window; parameters=nothing, section=nothing, section_window=nothing)

A map from the CellularAutomataCore `CAModel` `dom` to the model `codom` that
reads neighbours: the cell of `codom` at a position is `h(cell, nbrs)`, where
`cell` and `nbrs` are the cell of `dom` at that position and the cells in the
neighbourhood `window`, in that neighbourhood's order, read as a rule reads them,
edges included. `parameters` sends the parameters of a problem of `dom` to those
of `codom` (by default, by name). A research extension, beyond the papers.

It is a map of models when it commutes with the rules: one step of `dom` followed
by the map is the map followed by one step of `codom`, with the mapped parameters
and the same cell ids, times and seed ([`is_model_map`](@ref is_model_map(::SlidingBlockMap))).
Then every run of `dom` mapped by `h` is the run of `codom` from the mapped initial state
([`pushforward`](@ref pushforward(::SlidingBlockMap, ::Any, ::CellularAutomataCore.AbstractSpace))). On a lattice these are the
sliding block codes of symbolic dynamics, and with a [`ModelMap`](@ref), which is the case of an
empty window, they form a category ([`compose`](@ref compose(::SlidingBlockMap, ::SlidingBlockMap))).

Unlike a `ModelMap` it can see what lies between cells, such as the boundaries
between regions. In general `codom` is written by hand and then checked. `window` may be
`nothing`, for a map that reads the cell alone, and `section`, with the neighbourhood
`section_window` it reads, lifts a state of `codom` to one of `dom`, which a callback needs in
order to move; the [`quotient`](@ref quotient(::CellularAutomataCore.CAModel, ::Any, ::Any, ::CellularAutomataCore.AbstractNeighbourhood))
by a section that reads neighbours builds both `codom` and the map. A stochastic `dom` makes the next state at a cell depend on the
random numbers of every cell in the window, so the rule of `codom` must draw those too:
a `CellularAutomataCore.CellContext` with another cell's id gives its numbers.
"""
struct SlidingBlockMap{H, W, P, S, SW}
    dom::CAC.CAModel
    codom::CAC.CAModel
    h::H
    window::W
    parameters::P
    section::S
    section_window::SW
end
function SlidingBlockMap(
        dom::CAC.CAModel, codom::CAC.CAModel, h,
        window::Union{Nothing, CAC.AbstractNeighbourhood};
        parameters = nothing, section = nothing, section_window = nothing
    )
    (section === nothing) == (section_window === nothing) ||
        throw(ArgumentError("`section` and `section_window` go together: `section(cell, nbrs)` reads the neighbourhood `section_window`"))
    π = parameters === nothing ? _shared_parameters(codom) : parameters
    return SlidingBlockMap(dom, codom, h, window, π, section, section_window)
end

function Base.show(io::IO, f::SlidingBlockMap)
    return print(
        io, "SlidingBlockMap(", f.dom.name, " → ", f.codom.name, ", window ",
        f.window, ")"
    )
end

_is_periodic(space::CAC.Lattice) = all(b -> b isa CAC.Periodic, CAC.boundaries(space))
_is_periodic(::CAC.AbstractSpace) = false

function _window_of(f::SlidingBlockMap, space)
    f.window === nothing && return ()
    return CAC.offsets_of(CAC.resolve_neighbourhood(f.window, space))
end

# Constant boundary value of `space` on axis `out`, converted to the cell layout of model `m`.
function _model_boundary_const(m::CAC.CAModel, space::CAC.Lattice, out::Int)
    v = CAC.boundaries(space)[out].value
    if length(m.states) == 1
        T = typeof(only(m.states).default)
        return v isa Number && T <: Number ? convert(T, v) : v
    end
    names = _names(m)
    if v isa NamedTuple
        return NamedTuple{names}(
            Tuple(
                haskey(v, s.name) ?
                    convert(typeof(s.default), getfield(v, s.name)) :
                    convert(typeof(s.default), 0) for s in m.states
            )
        )
    end
    return NamedTuple{names}(Tuple(convert(typeof(s.default), v) for s in m.states))
end

function _cell_neighbour_states(m::CAC.CAModel, space::CAC.Lattice, arr, I, offs)
    return map(offs) do o
        J, out = CAC.boundary_lookup(space, I + o)
        return out == 0 ? arr[J] : _model_boundary_const(m, space, out)
    end
end
function _cell_neighbour_states(::CAC.CAModel, space::CAC.GraphSpace, arr, i, offs)
    return CAC.neighbour_states(space, arr, i, offs)
end

# Reading a composite's window: on periodic lattices `_window_sum` flattens the two windows into one
# pass; on non-periodic spaces `first` and `second` are applied sequentially so boundary lookups
# (reflecting or constant edges) are never conflated with offset addition.
struct _ComposedCode{M1, M2, F, G, C, N}
    first::M1
    second::M2
    f::F
    g::G
    at_centre::C
    at_neighbours::N
end
@inline _slot(cell, nbrs, k) = k == 0 ? cell : nbrs[k]
function _apply_at(code, (centre, around), cell, nbrs)
    return code.f(_slot(cell, nbrs, centre), map(k -> _slot(cell, nbrs, k), around))
end
function (c::_ComposedCode)(cell, nbrs)
    return c.g(
        _apply_at(c, c.at_centre, cell, nbrs),
        map(a -> _apply_at(c, a, cell, nbrs), c.at_neighbours)
    )
end

# Cell-by-cell map (ModelMap or window === nothing SlidingBlockMap) followed by a SlidingBlockMap.
struct _PreComposedCode{M1, M2}
    first::M1
    second::M2
end
function (c::_PreComposedCode)(cell, nbrs)
    if c.first isa ModelMap
        return c.second.h(c.first.h(cell), map(c.first.h, nbrs))
    end
    return c.second.h(c.first.h(cell, ()), map(x -> c.first.h(x, ()), nbrs))
end

# SlidingBlockMap followed by a cell-by-cell map (ModelMap or window === nothing SlidingBlockMap).
struct _PostComposedCode{M1, M2}
    first::M1
    second::M2
end
function (c::_PostComposedCode)(cell, nbrs)
    v = c.first.h(cell, nbrs)
    return c.second isa ModelMap ? c.second.h(v) : c.second.h(v, ())
end

# Composite section: lifts in reverse order (second then first) on any space.
struct _ComposedSection{M1, M2}
    first::M1
    second::M2
end

"""
    pushforward(f::SlidingBlockMap, u, space)
    pushforward(f::SlidingBlockMap, prob::CAProblem; callback) -> CAProblem

The state `u` of a problem of `f`'s domain on `space` mapped by `f`: every cell
reads its window, edges as a rule reads them. The second form maps a problem of the
domain to the problem of the codomain on the same space, from the mapped initial state,
with the mapped parameters and the same seed, time span, covariates, mask and solver
keywords. It also accepts a problem pulled back along a map of spaces: the window is read
on the new space, so a map that reverses slots needs a window to match, and
[`is_model_map`](@ref is_model_map(::SlidingBlockMap)) will tell.

A problem with a callback raises `ArgumentError` unless `callback` gives the new problem's
own, or `nothing` for none. With a section and identity parameters it can also be `:lift` or
`:lift_step`, as for a [`ModelMap`](@ref pushforward(::ModelMap, ::Any)), with `alg` the scheme of
the original's whole step; without them these raise `ArgumentError`. A problem whose rule is not the domain's raises
[`DomainMismatchError`](@ref), a mapped initial state outside a state variable's
domain raises `CellularAutomataCore.InvalidStateError`, and a missing covariate of the
codomain an `ArgumentError`.
"""
function pushforward(f::SlidingBlockMap, u, space::CAC.AbstractSpace)
    if f.h isa _ComposedCode && !_is_periodic(space)
        return pushforward(f.h.second, pushforward(f.h.first, u, space), space)
    elseif f.h isa _PreComposedCode && !_is_periodic(space)
        mid = f.h.first isa ModelMap ? pushforward(f.h.first, u) :
            pushforward(f.h.first, u, space)
        return pushforward(f.h.second, mid, space)
    elseif f.h isa _PostComposedCode && !_is_periodic(space)
        mid = pushforward(f.h.first, u, space)
        return f.h.second isa ModelMap ? pushforward(f.h.second, mid) :
            pushforward(f.h.second, mid, space)
    end
    offs = _window_of(f, space)
    cells = map(
        I -> f.h(CAC.read_cell(u, I), CAC.neighbour_states(space, u, I, offs)),
        collect(CAC.cells(space))
    )
    return _from_cell_values(f.codom, cells)
end

_state_down(f::SlidingBlockMap, u, space) = pushforward(f, u, space)
function _lift_with(dom::CAC.CAModel, section, section_window, u, space::CAC.AbstractSpace)
    offs = CAC.offsets_of(CAC.resolve_neighbourhood(section_window, space))
    cells = map(
        I -> section(CAC.read_cell(u, I), CAC.neighbour_states(space, u, I, offs)),
        collect(CAC.cells(space))
    )
    return _from_cell_values(dom, cells)
end
function _lift_state(f::SlidingBlockMap, u, space)
    if f.section isa _ComposedSection
        return _lift_state(f.section.first, _lift_state(f.section.second, u, space), space)
    end
    return _lift_with(f.dom, f.section, f.section_window, u, space)
end

function _mapped_initial_state(f::SlidingBlockMap, prob::CAC.CAProblem)
    u0 = pushforward(f, prob.u0, prob.space)
    _check_state_domains(f.codom, u0)
    return u0
end

function pushforward(f::SlidingBlockMap, prob::CAC.CAProblem; callback = _UNSET, alg = nothing)
    callback === :lift_step &&
        return _whole_step_problem(f, prob, alg === nothing ? CAC.Synchronous() : alg)
    alg === nothing ||
        throw(ArgumentError("pushforward uses `alg` only with `callback=:lift_step`; otherwise give the scheme to `solve`"))
    callback === :lift && (callback = _lift_callback(f, prob))
    keywords = _moved_keywords(
        prob, callback,
        "pushing a problem forward along a sliding block map"
    )
    return _pushed_problem(
        f, prob, _retarget(prob.rule, f), _mapped_initial_state(f, prob),
        keywords, nothing
    )
end

# Where a cell of `space` reads: itself and its neighbours, without those off the edge.
function _reads(space::CAC.Lattice, offs, I)
    around = [I]
    for o in offs
        J, out = CAC.boundary_lookup(space, I + o)
        out == 0 && push!(around, J)
    end
    return unique(around)
end
_reads(space::CAC.GraphSpace, offs, i) = unique([i; space.neighbours[i]])

_halo_of(offs) = isempty(offs) ? 0 : maximum(o -> maximum(abs, Tuple(o)), offs)

# A torus large enough that what the square reads does not wrap round on itself.
function _checking_space(f::SlidingBlockMap, dims)
    probe = CAC.Torus(ntuple(_ -> 201, dims)...)
    reach = _halo_of(_window_of(f, probe)) +
        maximum(m -> _halo_of(_rule_offsets(m, probe)), (f.dom, f.codom))
    side = 4 * reach + 3
    return CAC.Torus(ntuple(_ -> side, dims)...)
end

function _rule_offsets(m::CAC.CAModel, space)
    n = CAC.neighbourhood(m.rule)
    n === nothing &&
        throw(ArgumentError("the rule of $(m.name) must name its neighbourhood to be checked"))
    return CAC.offsets_of(CAC.resolve_neighbourhood(n, space))
end

# Exact cells read by a (possibly composed) sliding map or sliding quotient rule on `space`.
function _reads_map(f::SlidingBlockMap, space, C)
    if f.h isa _ComposedCode && !_is_periodic(space)
        return unique(
            reduce(
                vcat,
                (
                    _reads_map(f.h.first, space, J)
                        for J in _reads_map(f.h.second, space, C)
                )
            )
        )
    elseif f.h isa _PreComposedCode && !_is_periodic(space)
        return _reads_map(f.h.second, space, C)
    elseif f.h isa _PostComposedCode && !_is_periodic(space)
        return _reads_map(f.h.first, space, C)
    end
    return _reads(space, _window_of(f, space), C)
end

function _reads_rule(m::CAC.CAModel, space, C)
    if m.rule isa _SlidingQuotientRule && !_is_periodic(space)
        dom_offs = CAC.offsets_of(
            CAC.resolve_neighbourhood(
                CAC.neighbourhood(m.rule.rule),
                space
            )
        )
        sec_offs = CAC.offsets_of(CAC.resolve_neighbourhood(m.rule.section_window, space))
        return unique(
            reduce(
                vcat,
                (
                    _reads(space, sec_offs, J)
                        for J in _reads(space, dom_offs, C)
                )
            )
        )
    end
    return _reads(space, _rule_offsets(m, space), C)
end

function _eval_map_cell(f::SlidingBlockMap, space::CAC.AbstractSpace, arr, C)
    if f.h isa _ComposedCode && !_is_periodic(space)
        offs = _window_of(f.h.second, space)
        centre = _eval_map_cell(f.h.first, space, arr, C)
        nbrs = if space isa CAC.GraphSpace
            [_eval_map_cell(f.h.first, space, arr, J) for J in space.neighbours[C]]
        else
            map(offs) do o
                J, out = CAC.boundary_lookup(space, C + o)
                return out == 0 ? _eval_map_cell(f.h.first, space, arr, J) :
                    _model_boundary_const(f.h.second.dom, space, out)
            end
        end
        return f.h.second.h(centre, nbrs)
    elseif f.h isa _PreComposedCode && !_is_periodic(space)
        offs = _window_of(f.h.second, space)
        eval1(J) = f.h.first isa ModelMap ? f.h.first.h(arr[J]) : f.h.first.h(arr[J], ())
        centre = eval1(C)
        nbrs = if space isa CAC.GraphSpace
            [eval1(J) for J in space.neighbours[C]]
        else
            map(offs) do o
                J, out = CAC.boundary_lookup(space, C + o)
                return out == 0 ? eval1(J) :
                    _model_boundary_const(f.h.second.dom, space, out)
            end
        end
        return f.h.second.h(centre, nbrs)
    elseif f.h isa _PostComposedCode && !_is_periodic(space)
        v = _eval_map_cell(f.h.first, space, arr, C)
        return f.h.second isa ModelMap ? f.h.second.h(v) : f.h.second.h(v, ())
    end
    offs = _window_of(f, space)
    return f.h(arr[C], _cell_neighbour_states(f.dom, space, arr, C, offs))
end

function _eval_rule_cell(m::CAC.CAModel, space::CAC.AbstractSpace, arr, C, ctx)
    if m.rule isa _SlidingQuotientRule && !_is_periodic(space)
        r = m.rule
        dom_offs = CAC.offsets_of(
            CAC.resolve_neighbourhood(
                CAC.neighbourhood(r.rule),
                space
            )
        )
        sec_offs = CAC.offsets_of(CAC.resolve_neighbourhood(r.section_window, space))
        lift(J) = r.f(arr[J], _cell_neighbour_states(m, space, arr, J, sec_offs))
        c_lifted = lift(C)
        nbrs_lifted = map(dom_offs) do a
            J, out = CAC.boundary_lookup(space, C + a)
            return out == 0 ? lift(J) : _model_boundary_const(r.dom, space, out)
        end
        return r.h(CAC.local_rule(r.rule, c_lifted, nbrs_lifted, ctx))
    end
    offs = _rule_offsets(m, space)
    return CAC.local_rule(
        m.rule, arr[C], _cell_neighbour_states(m, space, arr, C, offs),
        ctx
    )
end

"""
    is_model_map(f::SlidingBlockMap; cells=nothing, p=nothing, contexts=8, samples=nothing,
                 space=nothing, dims=2) -> Bool
    is_model_map(f::SlidingBlockMap, prob::CAProblem; alg=Synchronous(), callback, kwargs...) -> Bool

Whether `f` commutes with the rules of its domain and codomain. The first form tries every
assignment of the values `cells` (by default those in the domains of `f.dom`'s state variables) to
the cells that one step followed by the map, or the map followed by one step, reads around a
position, and compares the two. It does so at `contexts` positions, times and seeds, with the
domain's parameters `p` (by default its defaults) and the codomain's `f.parameters(p)`. For
a deterministic rule that does not read the cell context a `true` proves the map on a torus; for a
stochastic rule it verifies pathwise coupled-PRNG equivariance on those contexts, not general
distributional Markov-kernel lumpability.

The check runs on `space`, by default a torus of `dims` dimensions large enough that nothing
wraps round. A rule that reads another cell's random numbers works out that cell's id from the
size of its space, so it needs its own `space` here. The number of assignments must stay below
`PATTERN_LIMIT`, or `ArgumentError` is raised; with `samples` set, that many are drawn at random
for each context instead, which can find a failure but proves nothing. Models that read covariates
or kernel fields, and block and event rules, raise `ArgumentError`: check them by running.

The second form solves `prob` and `pushforward(f, prob; callback)` with the scheme
`alg` (and `kwargs`, such as `saveat`) and compares every saved state, exactly. A `false` disproves
the map; a `true` holds for that problem and span only. A map whose section reads neighbours may
hold only on the states where what it forgets agrees with the section, so the first form
can say no while a run from such a state says yes.
"""
function is_model_map(
        f::SlidingBlockMap; cells = nothing, p = nothing, contexts::Integer = 8,
        samples::Union{Nothing, Integer} = nothing, space = nothing,
        dims::Integer = 2
    )
    for m in (f.dom, f.codom)
        isempty(m.covariates) && isempty(m.fields) ||
            throw(ArgumentError("model $(m.name) reads covariates or kernel fields; check it by running a problem: is_model_map(f, prob)"))
        m.rule isa Union{CAC.EventRule, CAC.BlockRule} &&
            throw(ArgumentError("model $(m.name) has an event or block rule; check it by running a problem: is_model_map(f, prob)"))
    end
    vals = cells === nothing ? _domain_values(f.dom) : collect(cells)
    lattice = space === nothing ? _checking_space(f, dims) : space
    # validate neighbourhoods up front even if contexts == 0
    _window_of(f, lattice)
    _rule_offsets(f.dom, lattice)
    _rule_offsets(f.codom, lattice)
    positions = collect(CAC.cells(lattice))
    ids = Dict(I => id for (id, I) in enumerate(positions))
    centres = [
        positions[mod1(div(length(positions), 2) + i, length(positions))]
            for i in 1:contexts
    ]
    regions = map(centres) do C
        return unique(
            vcat(
                (
                    _reads_rule(f.dom, lattice, J)
                        for J in _reads_map(f, lattice, C)
                )...,
                (
                    _reads_map(f, lattice, K)
                        for K in _reads_rule(f.codom, lattice, C)
                )...
            )
        )
    end
    if samples === nothing
        total = sum(r -> big(length(vals))^length(r), regions)
        total <= PATTERN_LIMIT ||
            throw(ArgumentError("checking $f needs $total local configurations, more than PATTERN_LIMIT = $PATTERN_LIMIT; give `samples` to sample them"))
    end
    pdom = p === nothing ?
        (isempty(f.dom.parameters) ? CAC.NullParameters() : CAC.defaults(f.dom)) : p
    pcod = f.parameters(pdom)
    shape = size(positions)
    # filled, though only what each step writes is read: a graph's reads look at the first cell's type
    x = fill!(Array{Any}(undef, shape), first(vals))
    next = copy(x)
    y = fill!(Array{Any}(undef, shape), _eval_map_cell(f, lattice, x, first(positions)))
    for (i, C) in enumerate(centres)
        region = regions[i]
        moved = _reads_map(f, lattice, C)
        read_by_rule = _reads_rule(f.codom, lattice, C)
        patterns = samples === nothing ?
            Iterators.product(ntuple(_ -> vals, length(region))...) :
            (_sampled_pattern(vals, length(region) - 1, i, s) for s in 1:samples)
        for pattern in patterns
            foreach((K, v) -> x[K] = v, region, pattern)
            for J in moved
                ctx = CAC.CellContext(pdom, J, i, ids[J], UInt64(i))
                next[J] = _eval_rule_cell(f.dom, lattice, x, J, ctx)
            end
            for K in read_by_rule
                y[K] = _eval_map_cell(f, lattice, x, K)
            end
            one_way = _eval_map_cell(f, lattice, next, C)
            ctx = CAC.CellContext(pcod, C, i, ids[C], UInt64(i))
            other = _eval_rule_cell(f.codom, lattice, y, C, ctx)
            isequal(one_way, other) || return false
        end
    end
    return true
end

function is_model_map(
        f::SlidingBlockMap, prob::CAC.CAProblem; alg = CAC.Synchronous(),
        callback = _UNSET, kwargs...
    )
    sol = CAC.solve(prob, alg; kwargs...)
    other = callback === :lift_step ?
        CAC.solve(pushforward(f, prob; callback, alg); kwargs...) :
        CAC.solve(pushforward(f, prob; callback), alg; kwargs...)
    return sol.t == other.t &&
        all(
        t -> isequal(pushforward(f, sol.u[t], prob.space), other.u[t]),
        eachindex(sol.u)
    )
end

# Where a code with the offsets `inner` reads when it is centred at the origin and at each of `outer`:
# their sums as one window, and the slots in it of each centre and what it reads. Valid as a single
# pass on periodic lattices; non-periodic spaces compose boundary lookups explicitly instead.
function _window_sum(inner, outer)
    origin = zero(first(inner))
    sums = unique([a + b for a in (origin, outer...) for b in (origin, inner...)])
    window = CAC.Offsets(Tuple(filter(!=(origin), sums)))
    slot(o) = o == origin ? 0 : findfirst(==(o), window.offsets)
    read_at(a) = (slot(a), map(b -> slot(a + b), inner))
    return window, read_at(origin), map(read_at, outer)
end

function _offsets_for_composite(f::SlidingBlockMap)
    f.window isa CAC.Offsets ||
        throw(ArgumentError("composing sliding block maps needs each window as `Offsets`; `neighbourhood_offsets(window, space)` gives them, and $f has $(f.window)"))
    return f.window.offsets
end

function _check_composable(f, g)
    f.codom === g.dom ||
        throw(DomainMismatchError("composing maps of models", f.codom.name, g.dom.name))
    return nothing
end

function _composed_parameters(f, g)
    f.parameters === identity && return g.parameters
    g.parameters === identity && return f.parameters
    return g.parameters ∘ f.parameters
end

function _composed_section(f, g)
    (f.section === nothing || g.section === nothing) && return nothing, nothing
    if f isa ModelMap && g isa SlidingBlockMap
        return (c, nbrs) -> f.section(g.section(c, nbrs)), g.section_window
    elseif f isa SlidingBlockMap && g isa ModelMap
        return _ComposedSection(f, g), f.section_window
    elseif f.section_window isa CAC.Offsets && g.section_window isa CAC.Offsets
        sw, _, _ = _window_sum(g.section_window.offsets, f.section_window.offsets)
        return _ComposedSection(f, g), sw
    else
        return _ComposedSection(f, g), g.section_window
    end
end

"""
    compose(f::SlidingBlockMap, g::SlidingBlockMap) -> SlidingBlockMap
    compose(f::ModelMap, g::SlidingBlockMap) -> SlidingBlockMap
    compose(f::SlidingBlockMap, g::ModelMap) -> SlidingBlockMap

`f` followed by `g`, as for [`ModelMap`](@ref)s, raising [`DomainMismatchError`](@ref) unless the
codomain of `f` is the domain of `g` (the same model object). On periodic lattices the composite's
window holds the sums of the two windows' offsets, so both must be `Offsets`
(`neighbourhood_offsets` gives them), or `ArgumentError` is raised; on non-periodic spaces
(`Reflecting` or `Constant` boundaries) `pushforward` and `is_model_map` resolve each map's
boundary lookups in sequence rather than adding raw offsets. A `ModelMap` reads no neighbours, so
composing with one keeps the other's window, on any space. Sections, when both maps carry one, are
composed in reverse order. Composites of maps of models are maps of models.
"""
function compose(f::SlidingBlockMap, g::SlidingBlockMap)
    _check_composable(f, g)
    parameters = _composed_parameters(f, g)
    section, section_window = _composed_section(f, g)
    # a map that reads the cell alone adds nothing to the other's window
    if f.window === nothing
        return SlidingBlockMap(
            f.dom, g.codom, _PreComposedCode(f, g), g.window; parameters,
            section, section_window
        )
    elseif g.window === nothing
        return SlidingBlockMap(
            f.dom, g.codom, _PostComposedCode(f, g), f.window;
            parameters, section, section_window
        )
    end
    window, at_centre, at_neighbours = _window_sum(
        _offsets_for_composite(f),
        _offsets_for_composite(g)
    )
    code = _ComposedCode(f, g, f.h, g.h, at_centre, at_neighbours)
    return SlidingBlockMap(
        f.dom, g.codom, code, window; parameters, section,
        section_window
    )
end
function compose(f::ModelMap, g::SlidingBlockMap)
    _check_composable(f, g)
    section, section_window = _composed_section(f, g)
    return SlidingBlockMap(
        f.dom, g.codom, _PreComposedCode(f, g), g.window;
        parameters = _composed_parameters(f, g), section, section_window
    )
end
function compose(f::SlidingBlockMap, g::ModelMap)
    _check_composable(f, g)
    section, section_window = _composed_section(f, g)
    return SlidingBlockMap(
        f.dom, g.codom, _PostComposedCode(f, g), f.window;
        parameters = _composed_parameters(f, g), section, section_window
    )
end
dom(f::SlidingBlockMap) = f.dom
codom(f::SlidingBlockMap) = f.codom

"""
    CellularAutomaton(f::SlidingBlockMap, space; alphabet, codom=alphabet)

The sliding block map `f` as a cellular automaton between the full shifts on `alphabet` and
`codom`, over the group of the periodic lattice `space`: its memory set is the identity followed by
`f`'s window. So a map of models between deterministic models with finite states is a
square of [`CellularAutomaton`](@ref)s: `compose(φ, G) == compose(F, φ)`.
"""
function CellularAutomaton(
        f::SlidingBlockMap, space::CAC.Lattice{N};
        alphabet::FinAlphabet, codom::FinAlphabet = alphabet
    ) where {N}
    G = torus_group(space)
    els = [_element(G, o) for o in _window_of(f, space)]
    memory = unique([identity_element(G); els])
    pos = _positions(els, memory)
    T = eltype(codom)
    μ = y -> convert(T, f.h(y[1], Tuple(y[i] for i in pos)))
    return CellularAutomaton(G, memory, μ; dom = alphabet, codom)
end

# The rule of a quotient by a section that reads neighbours: on periodic lattices it lifts via the
# summed window in one pass (`local_rule`); on non-periodic lattices (`Reflecting`/`Constant`)
# `advance!` lifts the state with `section` on the space first and then applies `rule` with the
# space's true boundary conditions.
struct _SlidingQuotientRule{R <: CAC.AbstractRule, H, F, SW, W, C, N} <: CAC.AbstractRule
    rule::R
    h::H
    f::F
    section_window::SW
    dom::CAC.CAModel
    window::W
    at_centre::C
    at_neighbours::N
end
@inline function CAC.local_rule(r::_SlidingQuotientRule, cell, nbrs, ctx)
    lifted = _apply_at(r, r.at_centre, cell, nbrs)
    around = map(a -> _apply_at(r, a, cell, nbrs), r.at_neighbours)
    return r.h(CAC.local_rule(r.rule, lifted, around, ctx))
end
CAC.neighbourhood(r::_SlidingQuotientRule) = r.window
Base.show(io::IO, r::_SlidingQuotientRule) = print(io, "sliding quotient of ", r.rule)

mutable struct _SlidingQuotientState{U}
    cur::U
    next::U
end

function CAC.check_problem(
        b::CAC.AbstractBackend,
        prob::CAC.CAProblem{<:_SlidingQuotientRule}, scheme
    )
    if !_is_periodic(prob.space) && !(b isa Union{CAC.ArrayBackend, CAC.ReferenceBackend})
        throw(ArgumentError("a sliding quotient on non-periodic space $(prob.space) requires ArrayBackend or ReferenceBackend, got $b"))
    end
    return nothing
end
function CAC.check_problem(
        b::CAC.SparseBackend,
        prob::CAC.CAProblem{<:_SlidingQuotientRule}, scheme
    )
    if !_is_periodic(prob.space)
        throw(ArgumentError("a sliding quotient on non-periodic space $(prob.space) requires ArrayBackend or ReferenceBackend, got $b"))
    end
    return invoke(CAC.check_problem, Tuple{CAC.SparseBackend, Any, Any}, b, prob, scheme)
end

function CAC.allocate_state(
        b::CAC.ArrayBackend,
        prob::CAC.CAProblem{<:_SlidingQuotientRule}, scheme
    )
    _is_periodic(prob.space) &&
        return invoke(CAC.allocate_state, Tuple{CAC.ArrayBackend, Any, Any}, b, prob, scheme)
    return _SlidingQuotientState(CAC.copy_state(prob.u0), CAC.copy_state(prob.u0))
end
function CAC.allocate_state(
        ::CAC.ArrayBackend,
        prob::CAC.CAProblem{<:_SlidingQuotientRule},
        alg::CAC.Gillespie
    )
    return throw(ArgumentError("cannot solve a sliding quotient rule with $alg"))
end
function CAC.allocate_state(
        b::CAC.ReferenceBackend,
        prob::CAC.CAProblem{<:_SlidingQuotientRule}, scheme
    )
    _is_periodic(prob.space) &&
        return invoke(
        CAC.allocate_state, Tuple{CAC.ReferenceBackend, Any, Any}, b, prob,
        scheme
    )
    return _SlidingQuotientState(CAC.copy_state(prob.u0), CAC.copy_state(prob.u0))
end
function CAC.allocate_state(
        ::CAC.ReferenceBackend,
        prob::CAC.CAProblem{<:_SlidingQuotientRule},
        alg::CAC.Gillespie
    )
    return throw(ArgumentError("cannot solve a sliding quotient rule with $alg"))
end

function CAC.advance!(
        ::Union{CAC.ArrayBackend, CAC.ReferenceBackend},
        st::_SlidingQuotientState,
        prob::CAC.CAProblem{<:_SlidingQuotientRule},
        scheme::CAC.GatedScheme, params, t
    )
    r = prob.rule
    space = prob.space
    dom_offs = CAC.offsets_of(CAC.resolve_neighbourhood(CAC.neighbourhood(r.rule), space))
    for gate in CAC.sweep_gates(scheme)
        lifted = _lift_with(r.dom, r.f, r.section_window, st.cur, space)
        for (id, I) in enumerate(CAC.cells(space))
            ctx = CAC.cell_context(prob, params, I, t, id)
            if CAC.is_masked(prob, I) || !CAC.gate_open(gate, ctx, I)
                CAC.write_cell!(st.next, I, CAC.read_cell(st.cur, I))
            else
                c_lifted = CAC.read_cell(lifted, I)
                nbrs_lifted = CAC.neighbour_states(space, lifted, I, dom_offs)
                out = r.h(CAC.local_rule(r.rule, c_lifted, nbrs_lifted, ctx))
                CAC.write_cell!(st.next, I, CAC.convert_cell(st.next, out))
            end
        end
        st.cur, st.next = st.next, st.cur
    end
    return nothing
end

function CAC.advance!(
        ::Union{CAC.ArrayBackend, CAC.ReferenceBackend},
        st::_SlidingQuotientState,
        prob::CAC.CAProblem{<:_SlidingQuotientRule},
        ::CAC.RandomSequential, params, t
    )
    r = prob.rule
    space = prob.space
    dom_offs = CAC.offsets_of(CAC.resolve_neighbourhood(CAC.neighbourhood(r.rule), space))
    sec_offs = CAC.offsets_of(CAC.resolve_neighbourhood(r.section_window, space))
    all_cells = vec(collect(CAC.cells(space)))
    u = st.cur
    lift(J) = r.f(CAC.read_cell(u, J), CAC.neighbour_states(space, u, J, sec_offs))
    for id in CAC.visit_order(prob, t)
        I = all_cells[id]
        CAC.is_masked(prob, I) && continue
        ctx = CAC.cell_context(prob, params, I, t, id)
        c_lifted = lift(I)
        nbrs_lifted = map(dom_offs) do a
            J, out = CAC.boundary_lookup(space, I + a)
            return out == 0 ? lift(J) : _model_boundary_const(r.dom, space, out)
        end
        out = r.h(CAC.local_rule(r.rule, c_lifted, nbrs_lifted, ctx))
        CAC.write_cell!(u, I, CAC.convert_cell(u, out))
    end
    return nothing
end

function CAC.current_state(::CAC.AbstractBackend, st::_SlidingQuotientState)
    return CAC.copy_state(st.cur)
end
function CAC.set_state!(::CAC.AbstractBackend, st::_SlidingQuotientState, u)
    CAC.copy_state!(st.cur, u)
    return nothing
end
function CAC.read_cell(::CAC.AbstractBackend, st::_SlidingQuotientState, I)
    return CAC.read_cell(st.cur, I)
end
function CAC.write_cell!(::CAC.AbstractBackend, st::_SlidingQuotientState, I, v)
    return CAC.write_cell!(st.cur, I, CAC.convert_cell(st.cur, v))
end

"""
    quotient(model, h, section, section_window; states, name, description="", space=nothing, dims=2)
        -> SlidingBlockMap

The map from `model` to its quotient by the map of cell states `h`, where the lift reads neighbours:
`section(b, nbrs)` reads a cell of the quotient and those of the neighbourhood `section_window`, read
as a rule reads them, and gives a cell of `model` with `h(section(b, nbrs)) == b`. On periodic
lattices the quotient's rule lifts the cell and each neighbour `model`'s rule reads in a single pass
whose neighbourhood holds the sums of the two sets of offsets, found on `space` (by default a torus
of `dims` dimensions); on non-periodic lattices (`Reflecting` or `Constant` edges) `ArrayBackend`
and `ReferenceBackend` lift the state on the space first and apply `model`'s rule with the space's
exact boundary conditions. The rule draws the random numbers of its own cell, as `model`'s
does. It has `states` and `model`'s parameters and covariates. A problem's callback moves with
`callback=:lift` or `:lift_step`.

This can forget a layer that feeds back, if a cell can work it out from its neighbours. Such a map
need not hold everywhere, since a state can say something else in that layer. It holds from a state
where what is forgotten agrees with the section, as long as a run keeps it so, and the Lean library
proves that (`SlidingLumping.run_consistent`). So [`is_model_map`](@ref is_model_map(::SlidingBlockMap))
on a problem is the real test, and its first form can say no. A rule on a graph,
a block or event rule, or a model with kernel fields raises `ArgumentError`, as does a rule that
does not name its neighbourhood.
"""
function quotient(
        model::CAC.CAModel, h, section, section_window::CAC.AbstractNeighbourhood;
        states, name::Symbol = Symbol(model.name, :_quotient),
        description::AbstractString = "quotient of $(model.name)", space = nothing,
        dims::Integer = 2
    )
    model.rule isa Union{CAC.EventRule, CAC.BlockRule} &&
        throw(ArgumentError("cannot take a quotient of $(model.name) by a section that reads neighbours: it has an event or block rule"))
    isempty(model.fields) ||
        throw(ArgumentError("cannot take a quotient of $(model.name) by a section that reads neighbours: it has kernel fields, whose sources read one cell"))
    lattice = space === nothing ? CAC.Torus(ntuple(_ -> 201, dims)...) : space
    lattice isa CAC.Lattice ||
        throw(ArgumentError("a section that reads neighbours needs a lattice, whose offsets can be added; got $lattice"))
    reads = _rule_offsets(model, lattice)
    window, at_centre, at_neighbours = _window_sum(
        CAC.offsets_of(
            CAC.resolve_neighbourhood(
                section_window,
                lattice
            )
        ),
        reads
    )
    rule = _SlidingQuotientRule(
        model.rule, h, section, section_window, model, window,
        at_centre, at_neighbours
    )
    q = CAC.CAModel(
        rule; name, states, parameters = model.parameters,
        covariates = model.covariates, description
    )
    return SlidingBlockMap(
        model, q, (c, _) -> h(c), nothing; parameters = identity, section,
        section_window
    )
end
