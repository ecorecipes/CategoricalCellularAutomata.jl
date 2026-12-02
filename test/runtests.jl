using Test
using Random
using CategoricalCellularAutomata
using CellularAutomataCore
using Catlab: @present, @program, @relation, FreeCartesianCategory

@testset "CategoricalCellularAutomata" begin
    include("test_groups.jl")
    include("test_cartesian.jl")
    include("test_chl_bridge.jl")
    include("test_generalized.jl")
    include("test_markov.jl")
    include("test_open_ca.jl")
    include("test_lumpability_observation.jl")
    include("test_event_pullback_monoid.jl")
    include("test_spaces.jl")
    include("test_gluing.jl")
    include("test_model_maps.jl")
    include("test_sliding_block_maps.jl")
    include("test_errors.jl")
    include("test_docstrings.jl")
    include("test_aqua.jl")
    include("test_jet.jl")
end
