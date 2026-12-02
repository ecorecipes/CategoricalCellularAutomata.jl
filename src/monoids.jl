# Finite monoids without inverses, and the directed river-network shift monoid showcase.
# Cellular automata over a finite monoid M act by τ(x)(r) = μ((x(s ⋅ r))_{s ∈ S}), which
# requires only associativity and an identity (no inverses): shift equivariance, cartesian
# composition, extensional equality and the finite Curtis–Hedlund–Lyndon theorem all hold.

"""
    FiniteMonoid(table; labels=1:n)
    FiniteMonoid(elems, op)

A finite monoid of order `n` given by its Cayley table (or elements and binary operation
`op(a, b)`): elements are `1:n` and `mul(M, a, b) == table[a, b]`. Checks closure,
associativity and the existence of a two-sided identity, without requiring inverses.
Use [`has_inverse`](@ref) to test whether a given element is invertible.
"""
struct FiniteMonoid{L} <: AbstractFiniteMonoid
    table::Matrix{Int}
    identity::Int
    inverses::Vector{Union{Nothing, Int}}
    labels::Vector{L}
end

function FiniteMonoid(table::AbstractMatrix{<:Integer}; labels = 1:size(table, 1))
    n = size(table, 1)
    (n >= 1 && size(table, 2) == n) ||
        throw(ArgumentError("a Cayley table must be square and non-empty, got size $(size(table))"))
    length(labels) == n ||
        throw(ArgumentError("need $n labels, got $(length(labels))"))
    all(x -> 1 <= x <= n, table) ||
        throw(ArgumentError("Cayley table entries must lie in 1:$n"))
    for a in 1:n, b in 1:n, c in 1:n
        table[table[a, b], c] == table[a, table[b, c]] ||
            throw(ArgumentError("the table is not associative: ($a $b) $c ≠ $a ($b $c)"))
    end
    e = findfirst(i -> all(table[i, j] == j && table[j, i] == j for j in 1:n), 1:n)
    e === nothing && throw(ArgumentError("the table has no two-sided identity element"))
    inverses = Union{Nothing, Int}[
        findfirst(b -> table[a, b] == e && table[b, a] == e, 1:n)
            for a in 1:n
    ]
    return FiniteMonoid(Matrix{Int}(table), e, inverses, collect(labels))
end

function FiniteMonoid(elems::AbstractVector, op)
    allunique(elems) || throw(ArgumentError("monoid elements must be distinct"))
    function position(a, b)
        i = findfirst(==(op(a, b)), elems)
        i === nothing &&
            throw(ArgumentError("the elements are not closed under the operation: $(op(a, b))"))
        return i
    end
    return FiniteMonoid([position(a, b) for a in elems, b in elems]; labels = elems)
end

elements(M::FiniteMonoid) = 1:size(M.table, 1)
mul(M::FiniteMonoid, a, b) = M.table[a, b]
identity_element(M::FiniteMonoid) = M.identity
shape(M::FiniteMonoid) = (size(M.table, 1),)
_cellindex(::FiniteMonoid, a::Integer) = a
_ismember(M::FiniteMonoid, a) = a isa Integer && 1 <= a <= size(M.table, 1)
label(M::FiniteMonoid, a) = M.labels[a]

function has_inverse(M::FiniteMonoid, a)
    _check_member(M, a, "has_inverse")
    return M.inverses[a] !== nothing
end

function inverse(M::FiniteMonoid, a)
    _check_member(M, a, "inverse")
    b = M.inverses[a]
    b === nothing &&
        throw(ArgumentError("element $a has no two-sided inverse in non-group monoid $M"))
    return b
end

Base.:(==)(M::FiniteMonoid, N::FiniteMonoid) = M.table == N.table
Base.hash(M::FiniteMonoid, h::UInt) = hash(M.table, hash(:FiniteMonoid, h))
function Base.show(io::IO, M::FiniteMonoid)
    return print(io, "FiniteMonoid of order ", size(M.table, 1))
end

# ------------------------------------------------------------------ directed river shift monoid

"""
    DirectedShiftMonoid(n::Integer)
    DirectedShiftMonoid(branches, depth::Integer)

A finite directed shift monoid modelling irreversible downstream advection on a river
network without group inverses.

- **Directed chain (`DirectedShiftMonoid(n)`)**: reaches `0, 1, …, n - 1` ordered from
  estuary/mouth (`0`, the identity) to headwater (`n - 1`, absorbing), with associative
  truncated addition `mul(M, a, b) = min(a + b, n - 1)`. A cellular automaton with memory
  set `[1]` (or `[0, 1]`) reads upstream reach `min(r + 1, n - 1)`, advecting material
  irreversibly downstream until it flushes out the mouth.
- **Branching river (`DirectedShiftMonoid(branches, depth)` or
  [`branching_river_monoid`](@ref))**: reaches are upstream tributary paths of length
  `0:depth` over `branches` (for example `(:L, :R)`), rooted at the mouth `()` (identity),
  with non-commutative prefix-truncated composition `mul(M, a, b) = trunc_depth(b ++ a)`.
  At every confluence `r`, `mul(M, (:L,), r)` and `mul(M, (:R,), r)` step into the left
  and right upstream tributaries, saturating at headwaters of length `depth`.

For `n ≥ 2` (or `depth ≥ 1`), only the identity element has a two-sided inverse
([`has_inverse`](@ref)), so `DirectedShiftMonoid` is a genuine non-group monoid. All
monoid cellular automaton operations (`Configuration`, `shift`, `CellularAutomaton`,
`compose`, `is_equivariant`, `cellular_automaton`, `minimal_neighbourhood`) hold without
inverses.
"""
struct DirectedShiftMonoid{K, E} <: AbstractFiniteMonoid
    depth::Int
    branches::Vector{Symbol}
    elems::Vector{E}
    index::Dict{E, Int}
end

function DirectedShiftMonoid(n::Integer)
    n >= 1 || throw(ArgumentError("DirectedShiftMonoid chain needs n ≥ 1, got $n"))
    elems = collect(0:(Int(n) - 1))
    idx = Dict{Int, Int}(e => i for (i, e) in enumerate(elems))
    return DirectedShiftMonoid{:chain, Int}(Int(n) - 1, Symbol[], elems, idx)
end

function DirectedShiftMonoid(branches::Union{Tuple, AbstractVector}, depth::Integer)
    depth >= 0 || throw(ArgumentError("DirectedShiftMonoid depth must be ≥ 0, got $depth"))
    bs = Symbol[Symbol(b) for b in branches]
    isempty(bs) &&
        throw(ArgumentError("branching DirectedShiftMonoid needs at least one branch"))
    allunique(bs) || throw(ArgumentError("branch labels must be distinct, got $bs"))
    elems = Tuple{Vararg{Symbol}}[()]
    frontier = Tuple{Vararg{Symbol}}[()]
    for _ in 1:depth
        next = Tuple{Vararg{Symbol}}[]
        for w in frontier, b in bs
            push!(next, (w..., b))
        end
        append!(elems, next)
        frontier = next
    end
    idx = Dict{Tuple{Vararg{Symbol}}, Int}(e => i for (i, e) in enumerate(elems))
    return DirectedShiftMonoid{:tree, Tuple{Vararg{Symbol}}}(Int(depth), bs, elems, idx)
end

"""
    branching_river_monoid(depth::Integer; branches=(:L, :R)) -> DirectedShiftMonoid

Build a branching river-network [`DirectedShiftMonoid`](@ref) of tributary depth `depth`
with branch labels `branches` (default `(:L, :R)` for a binary confluence tree).
"""
function branching_river_monoid(depth::Integer; branches = (:L, :R))
    return DirectedShiftMonoid(branches, depth)
end

elements(M::DirectedShiftMonoid) = M.elems
shape(M::DirectedShiftMonoid) = (length(M.elems),)
Base.length(M::DirectedShiftMonoid) = length(M.elems)
_cellindex(M::DirectedShiftMonoid{:chain, Int}, g::Integer) = Int(g) + 1
_cellindex(M::DirectedShiftMonoid{:tree}, g) = M.index[g]
_ismember(M::DirectedShiftMonoid{:chain, Int}, g) = g isa Integer && 0 <= g <= M.depth
_ismember(M::DirectedShiftMonoid{:tree}, g) = haskey(M.index, g)

identity_element(::DirectedShiftMonoid{:chain, Int}) = 0
identity_element(::DirectedShiftMonoid{:tree}) = ()

function mul(M::DirectedShiftMonoid{:chain, Int}, a, b)
    _check_member(M, a, "mul")
    _check_member(M, b, "mul")
    return min(Int(a) + Int(b), M.depth)
end

function mul(M::DirectedShiftMonoid{:tree}, a, b)
    _check_member(M, a, "mul")
    _check_member(M, b, "mul")
    w = (b..., a...)
    return length(w) <= M.depth ? w : w[1:(M.depth)]
end

function has_inverse(M::DirectedShiftMonoid, g)
    _check_member(M, g, "has_inverse")
    return g == identity_element(M)
end

function inverse(M::DirectedShiftMonoid, g)
    _check_member(M, g, "inverse")
    g == identity_element(M) && return g
    return throw(ArgumentError("element $g has no inverse in non-group monoid $M"))
end

function Base.:(==)(M::DirectedShiftMonoid{K1}, N::DirectedShiftMonoid{K2}) where {K1, K2}
    return K1 === K2 && M.depth == N.depth && M.branches == N.branches
end
function Base.hash(M::DirectedShiftMonoid{K}, h::UInt) where {K}
    return hash(M.branches, hash(M.depth, hash(K, hash(:DirectedShiftMonoid, h))))
end

function Base.show(io::IO, M::DirectedShiftMonoid{:chain, Int})
    return print(io, "DirectedShiftMonoid(", M.depth + 1, ")")
end
function Base.show(io::IO, M::DirectedShiftMonoid{:tree})
    return print(io, "DirectedShiftMonoid(", Tuple(M.branches), ", depth=", M.depth, ")")
end

"""
    river_network_space(M::DirectedShiftMonoid) -> CellularAutomataCore.GraphSpace

Convert a [`DirectedShiftMonoid`](@ref) (directed river chain or branching river tree)
into a directed `CellularAutomataCore.GraphSpace` where each reach's ordered neighbour
list consists of its immediate upstream reaches `mul(M, gen, r)` (self-looping at
headwaters so every reach has uniform upstream degree). Enables running
`CellularAutomataCore.CAModel`s, [`ModelMap`](@ref)s and [`SlidingBlockMap`](@ref)s
directly on the river network.
"""
function river_network_space(M::DirectedShiftMonoid{:chain, Int})
    gens = M.depth >= 1 ? [1] : [0]
    nbrs = [Int[_cellindex(M, mul(M, g, r)) for g in gens] for r in elements(M)]
    return CAC.GraphSpace(nbrs)
end

function river_network_space(M::DirectedShiftMonoid{:tree})
    gens = M.depth >= 1 ? [(b,) for b in M.branches] : [()]
    nbrs = [Int[_cellindex(M, mul(M, g, r)) for g in gens] for r in elements(M)]
    return CAC.GraphSpace(nbrs)
end
