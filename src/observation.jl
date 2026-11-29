# Extension stubs for Bridge 4 (Spatial CA Observation Functor → FiniteKernels.FiniteKernel)
# and FinStoch Markov-kernel compilation (`transition_kernel`). Implemented in
# `ext/CategoricalCellularAutomataFiniteKernelsExt.jl` when `FiniteKernels` is loaded.

"""
    observation_kernel(obs::CellularAutomataCore.Observation, alphabet; ncells=nothing,
                       domain_name=:Configuration, outcome_name=:Observation,
                       state_labels=nothing, mask=nothing, factorize_domain=false,
                       max_states=4096, max_outcomes=4096) -> FiniteKernel
    observation_kernel(obs::CellularAutomataCore.Observation, configurations;
                       state_labels=nothing, domain_name=:State, outcome_name=:Observation,
                       mask=nothing, max_outcomes=4096) -> FiniteKernel
    observation_kernel(F::CellularAutomataCore.Footprint, alphabet_or_configs;
                       signal=identity, readout=identity, domain_name=:Configuration,
                       outcome_name=:Observation, outcome_labels=nothing,
                       state_labels=nothing, max_states=4096) -> FiniteKernel

Compile a finite-`Footprint` spatial `CellularAutomataCore.Observation` (deterministic or
noisy `Detection` / `Misclassification` sensor) into a typed `FiniteKernels.FiniteKernel`
channel mapping local spatial configurations (or ecological macrostate configurations /
macrostate distributions) to discrete observation outcomes.

The resulting kernel is column-stochastic (`P(y | u) = exp(observation_logpdf(obs, y, u))`),
composes functorially with observation post-processing via `FiniteKernels.compose_kernel`,
and supports Blackwell comparability between finer and coarser footprints over a shared
configuration domain. Requires the `FiniteKernels` package extension (`using FiniteKernels`).
"""
function observation_kernel end

"""
    transition_kernel(ca::CellularAutomataCore.CAModel, space; space_name=:State,
                      state_labels=nothing, kwargs...) -> FiniteKernel
    transition_kernel(T::StochasticCA; space_name=:State, state_labels=nothing,
                      max_states=4096) -> FiniteKernel
    transition_kernel(b::CoarseningBound; space_name=:Macrostate,
                      state_labels=nothing) -> FiniteKernel
    transition_kernel(lump::NamedTuple; kwargs...) -> FiniteKernel

Compile a finite-space Markov transition matrix (from [`global_transition_matrix`](@ref)
or [`is_distributionally_lumpable`](@ref)) into a typed `FiniteKernels.FiniteKernel`
endokernel `X → X` in **FinStoch**. Requires the `FiniteKernels` package extension
(`using FiniteKernels`).
"""
function transition_kernel end
