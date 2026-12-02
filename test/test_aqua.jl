using Aqua
using CategoricalCellularAutomata
using CellularAutomataCore
using Test

@testset "Aqua.jl" begin
    # `id(::CAModel)` implements Catlab's `ThCategory{CAModel,ModelMap}` on the sibling
    # `CellularAutomataCore.CAModel` type (CellularAutomataCore cannot depend on Catlab),
    # and 0-arg `munit()` is kept for backward compatibility alongside `munit(FullShift)`.
    Aqua.test_all(
        CategoricalCellularAutomata;
        piracies = (
            treat_as_own = [
                CellularAutomataCore.CAModel,
                CategoricalCellularAutomata.munit,
            ],
        ),
    )
end
