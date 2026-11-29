module CategoricalCellularAutomataResilienceCoreExt

using CategoricalCellularAutomata
using CategoricalCellularAutomata: CoarseningBound
using ResilienceCore: ResilienceCore, DerivationEvent, MarkovKernel

function CategoricalCellularAutomata.coarsening_event(b::CoarseningBound, target::Symbol;
                                                      inputs::AbstractVector{Symbol}=Symbol[],
                                                      note::AbstractString="")
    msg = isempty(note) ?
          "Kemeny-Snell distributional coarsening onto $(length(b.macrostates)) macrostates (tv_defect=$(b.tv_defect))" :
          String(note)
    witness = (; lumpable=b.lumpable, tv_defect=b.tv_defect,
               fiber_diameter=b.fiber_diameter, n_macrostates=length(b.macrostates),
               worst_macrostate=b.worst_macrostate)
    return DerivationEvent(:coarsen, target; inputs, witness,
                           verification=:checked_runtime, error_bound=b.tv_defect,
                           note=msg)
end

function CategoricalCellularAutomata.coarsening_event(lump::NamedTuple, target::Symbol;
                                                      kwargs...)
    haskey(lump, :bound) && lump.bound isa CoarseningBound ||
        throw(ArgumentError("coarsening_event(::NamedTuple, ...) expects a result of is_distributionally_lumpable carrying a CoarseningBound"))
    return CategoricalCellularAutomata.coarsening_event(lump.bound, target; kwargs...)
end

function ResilienceCore.linearise(b::CoarseningBound)
    P = max.(permutedims(b.lumped_matrix), 0.0)
    P ./= sum(P; dims=2)
    return MarkovKernel(P)
end

end # module
