# API Reference

```@docs
CategoricalCellularAutomata
```

## Groups and monoids

```@docs
AbstractMonoid
AbstractFiniteMonoid
AbstractGroup
AbstractFiniteGroup
CyclicGroup
TorusGroup
FiniteGroup
FiniteMonoid
DirectedShiftMonoid
branching_river_monoid
river_network_space
elements(::AbstractFiniteGroup)
mul
identity_element
inverse
has_inverse
shape(::AbstractFiniteGroup)
label
```

## Alphabets, configurations and full shifts

```@docs
FinAlphabet
Configuration
group
shift
restrict(::Configuration, ::Any)
FullShift
alphabet
```

## Cellular automata

```@docs
CellularAutomaton
memory_set
local_map
Base.:(==)(::CellularAutomaton, ::CellularAutomaton)
Base.:^(::CellularAutomaton, ::Integer)
```

## The cartesian category

Cellular automata over a group `G` form a cartesian category whose objects are
full shifts. The package implements Catlab's `ThCartesianCategory` for
[`FullShift`](@ref) and [`CellularAutomaton`](@ref) and re-exports its
operations:

| operation | cellular automaton | memory set |
|:--|:--|:--|
| `compose(τ, σ)`, `σ ∘ τ` | `x ↦ σ(τ(x))` | `{s t : s ∈ S, t ∈ T}` |
| `id(X)` | `x ↦ x` | `{e}` |
| `otimes(X, Y)`, `X ⊗ Y` | the product full shift (flat tuples) | |
| `pair(σ, τ)` | `x ↦ (σ(x), τ(x))` | `S ∪ T` |
| `proj1(X, Y)`, `proj2(X, Y)` | the projections of `X ⊗ Y` | `{e}` |
| `otimes(σ, τ)` | `(x, y) ↦ (σ(x), τ(y))` | `S ∪ T` |
| `braid(X, Y)` | `(x, y) ↦ (y, x)` | `{e}` |
| `mcopy(X)`, `delete(X)` | `x ↦ (x, x)`, `x ↦ ()` | `{e}` |
| `munit()` | the unit object | |
| `dom(τ)`, `codom(τ)` | the domain and codomain full shifts | |

```@docs
realize
```

## Group homomorphisms and free products

```@docs
GroupHom
FreeProduct
ball
inclusion
induced_hom
```

## Generalised cellular automata

Cellular automata between configurations over different groups, related by a
group homomorphism, and their weak products over free products.

```@docs
GeneralizedCA
factorize(::GeneralizedCA)
pullback(::GroupHom, ::Configuration)
pushforward(::Any, ::Union{AbstractFiniteGroup, AbstractFiniteMonoid})
Base.:(==)(::GeneralizedCA, ::GeneralizedCA)
weak_product
weak_projections
weak_pair
```

## Linear and monotone cellular automata

Cellular automata whose alphabets are vector spaces over a prime field, and
partially ordered sets.

```@docs
LinearCA
coefficients
isinvertible
Base.inv(::LinearCA)
is_monotone
```

## Research extension: stochastic cellular automata

Beyond the papers, which treat deterministic automata: stochastic cellular
automata as morphisms of a Markov category, where copying is not natural and
pairs depend on a coupling.

```@docs
StochasticCA
distribution
marginal
stochastic_pair
CellularAutomataCore.LocalRule(::StochasticCA{<:Union{CyclicGroup, TorusGroup}})
CoarseningBound
coarsening_event
global_configurations
global_transition_matrix
is_distributionally_lumpable
observation_kernel
transition_kernel
```

## Research extension: composing models and event rules

CellularAutomataCore models composed along undirected wiring diagrams over
shared layers, associative open operadic composition, and additive propensity composition
of continuous-time `EventRule`s.

```@docs
OpenCAModel
oapply(::Catlab.WiringDiagrams.UndirectedWiringDiagrams.AbstractUWD, ::AbstractVector{OpenCAModel})
compose_open
otimes_open
oapply_open
param_paths
seed_paths
compose_event_rules
propensity_sum
total_propensity
event_rate_distribution
```

## Research extension: maps between models and pullbacks

Maps of cell states that commute with the rules of two CellularAutomataCore
models: they send every run of one model to a run of the other, and with the
models they form a category with categorical pullbacks (fibered products).

```@docs
ModelMap
is_model_map
pushforward(::ModelMap, ::Any)
quotient
forget_layers
compose(::ModelMap, ::ModelMap)
Base.:(==)(::ModelMap, ::ModelMap)
pullback_ca
pullback_mediating
```

Maps that read a window around each cell, the sliding block codes of symbolic dynamics.

```@docs
SlidingBlockMap
is_model_map(::SlidingBlockMap)
pushforward(::SlidingBlockMap, ::Any, ::CellularAutomataCore.AbstractSpace)
compose(::SlidingBlockMap, ::SlidingBlockMap)
CellularAutomaton(::SlidingBlockMap, ::CellularAutomataCore.Lattice)
```

## The Curtis–Hedlund–Lyndon theorem

```@docs
is_equivariant
cellular_automaton
minimal_neighbourhood
```

## CellularAutomataCore

```@docs
torus_group
torus_space
CellularAutomaton(::CellularAutomataCore.AbstractRule, ::CellularAutomataCore.Lattice)
CellularAutomataCore.LocalRule(::CellularAutomaton{<:Union{CyclicGroup, TorusGroup}})
CellularAutomataCore.CAProblem(::CellularAutomaton{<:Union{CyclicGroup, TorusGroup}}, ::Any, ::Any, ::Vararg)
```

## Exceptions

Every exception the package defines subtypes the abstract root
[`CategoricalCellularAutomataError`](@ref). Invalid arguments and keywords raise
Base's `ArgumentError`, which is outside it.

```@docs
CategoricalCellularAutomataError
GroupMismatchError
DomainMismatchError
LayerConflictError
```
