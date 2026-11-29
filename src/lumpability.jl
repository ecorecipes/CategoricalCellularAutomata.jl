# Distributional Markov-kernel lumpability (ProbabilisticRule → FinStoch) and exact
# worst-case 1-step total-variation coarsening defects (Kemeny–Snell 1960; Perrone /
# CategoricalDecisionAnalysis compositional fidelity Bridge 3).

"""
    CoarseningBound

Summary of a configuration-space Markov coarsening produced by
[`is_distributionally_lumpable`](@ref):

- `lumpable::Bool`: whether the chain satisfies exact Kemeny–Snell strong lumpability
  within the requested tolerance.
- `tv_defect::Float64`: exact worst-case 1-step total-variation coarsening defect
  `ε_TV = max_x TV((Q K)[:, x], (K_bar Q)[:, x])`, directly compatible with
  `CategoricalDecisionAnalysis.with_error` (so `T` steps accumulate at most `T * tv_defect`
  in total variation).
- `fiber_diameter::Float64`: exact Kemeny–Snell maximum pairwise fiber total-variation
  diameter `max_{a, x, x' ∈ F_a} TV((Q K)[:, x], (Q K)[:, x'])`.
- `lumped_matrix::Matrix{Float64}`: column-stochastic lumped transition matrix `K_bar`
  (`K_bar[b, a] = P(macrostate b | macrostate a)`).
- `macrostates::Vector{Any}`: macrostate labels in column/row order of `lumped_matrix`.
- `fiber_sizes::Vector{Int}`: number of microstates in each macrostate fiber.
- `worst_macrostate::Any`: macrostate label attaining `tv_defect`.
"""
struct CoarseningBound
    lumpable::Bool
    tv_defect::Float64
    fiber_diameter::Float64
    lumped_matrix::Matrix{Float64}
    macrostates::Vector{Any}
    fiber_sizes::Vector{Int}
    worst_macrostate::Any
end

function Base.show(io::IO, b::CoarseningBound)
    return print(io, "CoarseningBound(lumpable=", b.lumpable, ", tv_defect=", b.tv_defect,
                 ", macrostates=", length(b.macrostates), ")")
end

"""
    coarsening_event(lump_or_bound, target::Symbol; inputs=Symbol[], note="")

Convert a [`CoarseningBound`](@ref) (or the result of
[`is_distributionally_lumpable`](@ref)) into a `ResilienceCore.DerivationEvent` of kind
`:coarsen` carrying `error_bound = tv_defect`. Requires the `ResilienceCore` extension
(`using ResilienceCore`).
"""
function coarsening_event end

"""
    global_configurations(ca::CellularAutomataCore.CAModel, space; cells=nothing, max_states=4096)
        -> Vector
    global_configurations(T::StochasticCA; max_states=4096) -> Vector{Configuration}

Enumerate every global configuration of a finite-alphabet `CAModel` on `space` (or of a
[`StochasticCA`](@ref) over its finite group/monoid) in column-major product order (first
cell varying fastest). Raises `ArgumentError` if `|A|^ncells > max_states`.
"""
function global_configurations(ca::CAC.CAModel, space::CAC.AbstractSpace; cells=nothing,
                               max_states::Integer=4096)
    vals = cells === nothing ? _domain_values(ca) : collect(cells)
    isempty(vals) &&
        throw(ArgumentError("global_configurations requires a nonempty alphabet"))
    dims = size(space)
    ncells = prod(dims)
    total = big(length(vals))^ncells
    total <= max_states ||
        throw(ArgumentError("global_configurations would enumerate $total states ($(length(vals))^$ncells), exceeding max_states = $max_states"))
    return vec([_from_cell_values(ca, reshape(collect(tup), dims))
                for tup in Iterators.product(ntuple(_ -> vals, ncells)...)])
end

function global_configurations(T::StochasticCA; max_states::Integer=4096)
    G = T.group
    A = alphabet(T.dom)
    total = big(length(A))^length(G)
    total <= max_states ||
        throw(ArgumentError("global_configurations would enumerate $total states ($(length(A))^$(length(G))), exceeding max_states = $max_states"))
    return vec([Configuration(G, reshape(collect(tup), shape(G)))
                for tup in Iterators.product(ntuple(_ -> A.values, length(G))...)])
end

function _u0map_from_config(ca::CAC.CAModel, u)
    if length(ca.states) == 1
        return NamedTuple{(only(ca.states).name,)}((u,))
    end
    return u
end

_scheme_prob(::CAC.Synchronous, q::Real, ::Bool) = Float64(q)
function _scheme_prob(s::CAC.Stochastic, q::Real, unchanged::Bool)
    return (1.0 - Float64(s.p)) * (unchanged ? 1.0 : 0.0) + Float64(s.p) * Float64(q)
end

"""
    global_transition_matrix(ca::CellularAutomataCore.CAModel, space; p=nothing,
                             alg=Synchronous(), t=0, cells=nothing, covariates=(;),
                             fields=(;), mask=nothing, max_states=4096) -> Matrix{Float64}
    global_transition_matrix(ca::CellularAutomataCore.CAModel; space, kwargs...) -> Matrix{Float64}
    global_transition_matrix(T::StochasticCA; max_states=4096) -> Matrix{Float64}

Build the exact column-stochastic global Markov transition matrix `K` over
[`global_configurations`](@ref)`(ca, space; cells)` (or `global_configurations(T)`):

    K[j, i] = P(X_{t+1} = configs[j] | X_t = configs[i]),

matching the **FinStoch** / `FiniteKernels.kernel_matrix` column-stochastic convention.
Works for any `CellularAutomataCore` rule supporting `transition_probability` /
`transition_logpdf` (notably `ProbabilisticRule` and the built-in deterministic rules)
under `Synchronous()` or `Stochastic(q)`.
"""
function global_transition_matrix(ca::CAC.CAModel, space::CAC.AbstractSpace; p=nothing,
                                  alg::CAC.AbstractScheme=CAC.Synchronous(), t::Integer=0,
                                  cells=nothing, covariates=(;), fields=(;), mask=nothing,
                                  max_states::Integer=4096)
    vals = cells === nothing ? _domain_values(ca) : collect(cells)
    configs = global_configurations(ca, space; cells=vals, max_states)
    N = length(configs)
    pmap = p === nothing ? () : p
    prob = CAC.CAProblem(ca, _u0map_from_config(ca, configs[1]), (Int(t), Int(t) + 1), pmap;
                         space, covariates, fields, mask)

    # Validate rule/scheme support via a single public transition_logpdf probe.
    CAC.transition_logpdf(prob, configs[1], configs[1], Int(t); p=prob.p, alg)

    K = Matrix{Float64}(undef, N, N)
    simple_env = isempty(ca.fields) && isempty(fields) && isempty(ca.covariates) &&
                 isempty(covariates) && mask === nothing &&
                 alg isa Union{CAC.Synchronous,CAC.Stochastic}
    if simple_env
        cs = vec(collect(CAC.cells(space)))
        nbhd = something(CAC.neighbourhood(ca.rule), CAC.default_neighbourhood(space))
        offs = CAC.offsets_of(CAC.resolve_neighbourhood(nbhd, space))
        nvals = length(vals)
        cell_q = Vector{Float64}(undef, nvals)
        for i in 1:N
            u = configs[i]
            col = Float64[1.0]
            for (id, I) in enumerate(cs)
                c = CAC.read_cell(u, I)
                nbrs = CAC.neighbour_states(space, u, I, offs)
                ctx = CAC.CellContext(prob.p, I, Int(t), id, UInt64(0))
                for k in 1:nvals
                    v = vals[k]
                    q = CAC.transition_probability(ca.rule, v, c, nbrs, ctx)
                    cell_q[k] = _scheme_prob(alg, q, c == v)
                end
                col = vec(col * cell_q')
            end
            K[:, i] .= col
        end
    else
        for i in 1:N, j in 1:N
            ll = CAC.transition_logpdf(prob, configs[i], configs[j], Int(t); p=prob.p, alg)
            K[j, i] = ll == -Inf ? 0.0 : exp(ll)
        end
    end
    return K
end

function global_transition_matrix(ca::CAC.CAModel; space::CAC.AbstractSpace, kwargs...)
    return global_transition_matrix(ca, space; kwargs...)
end

function global_transition_matrix(T::StochasticCA; max_states::Integer=4096)
    configs = global_configurations(T; max_states)
    idx = Dict{Configuration,Int}(c => i for (i, c) in enumerate(configs))
    N = length(configs)
    K = zeros(Float64, N, N)
    for (i, x) in enumerate(configs)
        for (y, pr) in distribution(T, x)
            K[idx[y], i] = pr
        end
    end
    return K
end

function _apply_quotient_map(q::ModelMap, u, _)
    return pushforward(q, u)
end
function _apply_quotient_map(q::SlidingBlockMap, u, space)
    return pushforward(q, u, space)
end
function _apply_quotient_map(q, u, _)
    return q(u)
end

"""
    is_distributionally_lumpable(K::AbstractMatrix, quotient_labels::AbstractVector;
                                 atol=1e-10, weights=nothing) -> NamedTuple
    is_distributionally_lumpable(ca::CellularAutomataCore.CAModel, quotient_map, space;
                                 atol=1e-10, p=nothing, alg=Synchronous(), t=0,
                                 cells=nothing, covariates=(;), fields=(;), mask=nothing,
                                 max_states=4096, weights=nothing) -> NamedTuple
    is_distributionally_lumpable(ca::CellularAutomataCore.CAModel, quotient_map; space,
                                 kwargs...) -> NamedTuple
    is_distributionally_lumpable(T::StochasticCA, quotient_map; atol=1e-10,
                                 max_states=4096, weights=nothing) -> NamedTuple

Test exact Kemeny–Snell distributional (strong) lumpability of a finite-space Markov
transition matrix (built from a `ProbabilisticRule` `CAModel` or [`StochasticCA`](@ref))
under `quotient_map` (a callable `u -> macrostate`, a [`ModelMap`](@ref), or a
[`SlidingBlockMap`](@ref)), and compute both the column-stochastic lumped Markov transition
matrix `K_bar` and the exact worst-case 1-step total-variation coarsening defect

    ε_TV = max_x TV((Q K)[:, x], (K_bar Q)[:, x])

(where `Q[b, y] = [q(y) == b]` is the quotient projection). For any initial microstate
distribution `μ`, `T` steps satisfy `TV(Q K^T μ, K_bar^T Q μ) ≤ T * ε_TV`, so `tv_defect`
plugs directly into `CategoricalDecisionAnalysis.with_error`.

Returns a `NamedTuple` `(; lumpable, lumped_matrix, tv_defect, fiber_diameter, macrostates,
fiber_sizes, worst_macrostate, full_matrix, bound)` (plus `configurations` for the
`CAModel` and `StochasticCA` methods).
"""
function is_distributionally_lumpable(K::AbstractMatrix{<:Real},
                                      quotient_labels::AbstractVector; atol::Real=1e-10,
                                      weights::Union{Nothing,AbstractVector{<:Real}}=nothing)
    N, M = size(K)
    N == M && N >= 1 ||
        throw(ArgumentError("transition matrix must be square and non-empty, got $(size(K))"))
    length(quotient_labels) == N ||
        throw(ArgumentError("quotient_labels length ($(length(quotient_labels))) must match matrix size ($N)"))
    Kf = Matrix{Float64}(K)
    col_tol = max(Float64(atol), 1e-8)
    all(x -> isfinite(x) && x >= -col_tol, Kf) ||
        throw(ArgumentError("transition matrix entries must be finite and nonnegative"))
    all(i -> abs(sum(@view(Kf[:, i])) - 1.0) <= col_tol, 1:N) ||
        throw(ArgumentError("transition matrix must be column-stochastic (each column summing to 1)"))
    if weights !== nothing
        length(weights) == N ||
            throw(ArgumentError("weights length ($(length(weights))) must match state count ($N)"))
        all(w -> isfinite(w) && w >= 0, weights) ||
            throw(ArgumentError("weights must be finite and nonnegative"))
    end

    # Partition microstates 1:N into macrostate fibers (preserving first-seen order).
    macrostates = Any[]
    label_to_id = Dict{Any,Int}()
    fibers = Vector{Vector{Int}}()
    micro_to_macro = Vector{Int}(undef, N)
    for i in 1:N
        lbl = quotient_labels[i]
        mid = get(label_to_id, lbl, 0)
        if mid == 0
            push!(macrostates, lbl)
            mid = length(macrostates)
            label_to_id[lbl] = mid
            push!(fibers, Int[])
        end
        push!(fibers[mid], i)
        micro_to_macro[i] = mid
    end
    r = length(macrostates)

    # Projected transition distributions Q * K (r × N): column x is P(q(X_{t+1}) | X_t = x).
    QK = zeros(Float64, r, N)
    for x in 1:N, y in 1:N
        QK[micro_to_macro[y], x] += Kf[y, x]
    end

    # Lumped transition matrix K_bar (r × r), worst-case 1-step TV defect, and Kemeny–Snell diameter.
    K_bar = zeros(Float64, r, r)
    fiber_sizes = Int[length(f) for f in fibers]
    tv_defect = 0.0
    fiber_diameter = 0.0
    worst_macrostate = macrostates[1]

    for a in 1:r
        F = fibers[a]
        if weights === nothing
            w = fill(1.0 / length(F), length(F))
        else
            raw = Float64[weights[x] for x in F]
            s = sum(raw)
            s > 0 ||
                throw(ArgumentError("fiber weights for macrostate $(macrostates[a]) sum to zero"))
            w = raw ./ s
        end
        for (idx, x) in enumerate(F)
            @. K_bar[:, a] += w[idx] * @view(QK[:, x])
        end
        # Ensure exact column normalisation against floating-point drift.
        col_sum = sum(@view(K_bar[:, a]))
        col_sum > 0 && (K_bar[:, a] ./= col_sum)

        for x in F
            tv = 0.5 * sum(b -> abs(QK[b, x] - K_bar[b, a]), 1:r)
            if tv > tv_defect
                tv_defect = tv
                worst_macrostate = macrostates[a]
            end
        end
        for i in eachindex(F), j in (i + 1):length(F)
            x, xp = F[i], F[j]
            d = 0.5 * sum(b -> abs(QK[b, x] - QK[b, xp]), 1:r)
            d > fiber_diameter && (fiber_diameter = d)
        end
    end

    lumpable = (fiber_diameter <= atol) && (tv_defect <= atol)
    bound = CoarseningBound(lumpable, tv_defect, fiber_diameter, K_bar, macrostates,
                            fiber_sizes, worst_macrostate)
    return (; lumpable, lumped_matrix=K_bar, tv_defect, fiber_diameter, macrostates,
            fiber_sizes, worst_macrostate, full_matrix=Kf, bound)
end

function is_distributionally_lumpable(ca::CAC.CAModel, quotient_map,
                                      space::CAC.AbstractSpace; atol::Real=1e-10,
                                      p=nothing, alg::CAC.AbstractScheme=CAC.Synchronous(),
                                      t::Integer=0, cells=nothing, covariates=(;),
                                      fields=(;), mask=nothing, max_states::Integer=4096,
                                      weights::Union{Nothing,AbstractVector{<:Real}}=nothing)
    configs = global_configurations(ca, space; cells, max_states)
    K = global_transition_matrix(ca, space; p, alg, t, cells, covariates, fields, mask,
                                 max_states)
    qlabels = Any[_apply_quotient_map(quotient_map, u, space) for u in configs]
    res = is_distributionally_lumpable(K, qlabels; atol, weights)
    return merge(res, (; configurations=configs))
end

function is_distributionally_lumpable(ca::CAC.CAModel, quotient_map;
                                      space::CAC.AbstractSpace, kwargs...)
    return is_distributionally_lumpable(ca, quotient_map, space; kwargs...)
end

function is_distributionally_lumpable(T::StochasticCA, quotient_map; atol::Real=1e-10,
                                      max_states::Integer=4096,
                                      weights::Union{Nothing,AbstractVector{<:Real}}=nothing)
    configs = global_configurations(T; max_states)
    K = global_transition_matrix(T; max_states)
    qlabels = Any[quotient_map(u) for u in configs]
    res = is_distributionally_lumpable(K, qlabels; atol, weights)
    return merge(res, (; configurations=configs))
end
