using JET
using CategoricalCellularAutomata
using Test

@testset "JET static analysis" begin
    JET.test_package(
        CategoricalCellularAutomata;
        target_modules = (CategoricalCellularAutomata,),
        toplevel_logger = nothing,
    )
end
