# Associative operadic algebra for OpenCAModel: compose_open, otimes_open, oapply_open,
# hierarchical param_paths / seed_paths, and bit-for-bit trajectory associativity.

@testset "open CA operadic algebra" begin
    # Three-stage stochastic cascade: x (input) -> y -> z -> w (output)
    stageA = @camodel StageA begin
        @states x::Int8 = 0 y::Int8 = 0
        @parameters pA = 0.4
        @neighbourhood VonNeumann(1)
        @rule begin
            ny = (cell.x == 1 || bernoulli(ctx, pA, 1)) ? Int8(1) : Int8(0)
            (x = cell.x, y = ny)
        end
    end
    stageB = @camodel StageB begin
        @states y::Int8 = 0 z::Int8 = 0
        @parameters pB = 0.3
        @neighbourhood Moore(1)
        @rule begin
            active = cell.y == 1 || any(n -> n.y == 1, nbrs)
            nz = (active && bernoulli(ctx, pB, 1)) ? Int8(1) : Int8(0)
            (y = cell.y, z = nz)
        end
    end
    stageC = @camodel StageC begin
        @states z::Int8 = 0 w::Int8 = 0
        @parameters pC = 0.5
        @neighbourhood VonNeumann(1)
        @rule begin
            nw = (cell.z == 1 && bernoulli(ctx, pC, 1)) ? Int8(1) : Int8(0)
            (z = cell.z, w = nw)
        end
    end

    A = OpenCAModel(stageA; inputs = [:x], outputs = [:y])
    B = OpenCAModel(stageB; inputs = [:y], outputs = [:z])
    C = OpenCAModel(stageC; inputs = [:z], outputs = [:w])

    @test A.inputs == [:x] && A.outputs == [:y] && A.reads == [:x]
    @test param_paths(A) == Dict([:StageA, :pA] => 0.4)
    @test seed_paths(A) == Dict([:StageA] => hash([:StageA]))

    # Strict associativity of compose_open: (A ⋅ B) ⋅ C vs A ⋅ (B ⋅ C)
    AB_C = compose_open(compose_open(A, B), C; name = :Cascade)
    A_BC = compose_open(A, compose_open(B, C); name = :Cascade)

    @test AB_C.inputs == A_BC.inputs == [:x]
    @test AB_C.outputs == A_BC.outputs == [:w]
    @test AB_C.ports == A_BC.ports == [:x, :w]
    @test AB_C.reads == A_BC.reads == [:x]
    @test param_paths(AB_C) == param_paths(A_BC)
    @test param_paths(AB_C) ==
        Dict([:StageA, :pA] => 0.4, [:StageB, :pB] => 0.3, [:StageC, :pC] => 0.5)
    @test seed_paths(AB_C) == seed_paths(A_BC)
    @test Set(keys(seed_paths(AB_C))) == Set([[:StageA], [:StageB], [:StageC]])
    @test [s.name for s in states(AB_C.model)] == [s.name for s in states(A_BC.model)]
    @test defaults(AB_C.model) == defaults(A_BC.model)

    # Bit-for-bit identical stochastic trajectories under both bracketings
    space = Torus(8, 8)
    rng = Xoshiro(77)
    x0 = Int8.(rand(rng, 0:1, 8, 8))
    sol_left = solve(CAProblem(AB_C.model, (; x = x0), 6; space, seed = 19))
    sol_right = solve(CAProblem(A_BC.model, (; x = x0), 6; space, seed = 19))
    @test sol_left.u == sol_right.u
    @test any(==(1), sol_left.u[end].w)

    # Associativity even when composing identical models with colliding names
    relay = @camodel Relay begin
        @states src::Int8 = 0 dst::Int8 = 0
        @parameters rate = 0.6
        @neighbourhood VonNeumann(1)
        @rule (
            src = cell.src,
            dst = (cell.src == 1 && bernoulli(ctx, rate, 1)) ? Int8(1) : Int8(0),
        )
    end
    R = OpenCAModel(relay; inputs = [:src], outputs = [:dst])
    RR_R = compose_open(compose_open(R, R), R; name = :R3)
    R_RR = compose_open(R, compose_open(R, R); name = :R3)
    @test param_paths(RR_R) == param_paths(R_RR)
    @test seed_paths(RR_R) == seed_paths(R_RR)
    @test solve(CAProblem(RR_R.model, (; src = x0), 5; space, seed = 5)).u ==
        solve(CAProblem(R_RR.model, (; src = x0), 5; space, seed = 5)).u

    # Associativity of otimes_open: (P ⊗ Q) ⊗ S vs P ⊗ (Q ⊗ S)
    mk_layer(mname, sname, pname, pval) = begin
        rule = LocalRule(VonNeumann(1)) do c, n, ctx
            return Int8(bernoulli(ctx, getfield(ctx.p, pname), 1))
        end
        m = CAModel(
            rule; name = mname, states = [StateVariable(sname, Int8(0))],
            parameters = [Parameter(pname, pval)]
        )
        return OpenCAModel(m; inputs = Symbol[], outputs = [sname])
    end
    P = mk_layer(:P, :a, :p, 0.25)
    Q = mk_layer(:Q, :b, :q, 0.5)
    S = mk_layer(:S, :c, :s, 0.75)
    PQ_S = otimes_open(otimes_open(P, Q), S; name = :Par)
    P_QS = otimes_open(P, otimes_open(Q, S); name = :Par)
    @test PQ_S.outputs == P_QS.outputs == [:a, :b, :c]
    @test param_paths(PQ_S) == param_paths(P_QS)
    @test seed_paths(PQ_S) == seed_paths(P_QS)
    @test solve(CAProblem(PQ_S.model, (;), 5; space, seed = 11)).u ==
        solve(CAProblem(P_QS.model, (;), 5; space, seed = 11)).u

    # True operadic oapply_open: stays open (does NOT close prematurely) and satisfies
    # nested-vs-flat operad associativity!
    d_in = @relation (x, z) begin
        a(x, y)
        b(y, z)
    end
    open_ab = oapply_open(d_in, [A, B]; name = :OpenAB)
    @test open_ab isa OpenCAModel
    @test open_ab.ports == [:x, :z]
    @test open_ab.inputs == [:x]
    @test open_ab.outputs == [:z]
    @test open_ab.reads == [:x]
    # Internal layer :y exists inside the model but is NOT exposed as an outer port
    @test :y in [s.name for s in states(open_ab.model)]
    @test !(:y in open_ab.ports)

    # Nested oapply_open vs flat oapply_open on 3-box UWD
    d_out = @relation (x, w) begin
        ab(x, z)
        c(z, w)
    end
    d_flat = @relation (x, w) begin
        a(x, y)
        b(y, z)
        c(z, w)
    end
    nested = oapply_open(d_out, [open_ab, C]; name = :All3)
    flat = oapply_open(d_flat, [A, B, C]; name = :All3)
    @test nested.ports == flat.ports == [:x, :w]
    @test nested.inputs == flat.inputs == [:x]
    @test nested.outputs == flat.outputs == [:w]
    @test param_paths(nested) == param_paths(flat)
    @test seed_paths(nested) == seed_paths(flat)
    @test solve(CAProblem(nested.model, (; x = x0), 6; space, seed = 29)).u ==
        solve(CAProblem(flat.model, (; x = x0), 6; space, seed = 29)).u

    # NamedTuple overload + feeding oapply_open directly into compose_open
    nested_nt = oapply_open(d_out, (ab = open_ab, c = C); name = :All3NT)
    @test param_paths(nested_nt) == param_paths(flat)
    via_compose = compose_open(open_ab, C; name = :ViaCompose)
    @test via_compose.ports == [:x, :w]
    @test via_compose.inputs == [:x] && via_compose.outputs == [:w]

    # Error handling
    @test_throws DomainMismatchError compose_open(PQ_S, B)
    conflict_B = OpenCAModel(stageB; ports = [:y, :z], reads = Symbol[])
    @test_throws LayerConflictError compose_open(
        A,
        OpenCAModel(
            stageB; inputs = [:y],
            outputs = [:y, :z]
        )
    )
    d_bad = @relation (x, ghost) begin
        a(x, y)
    end
    @test_throws ArgumentError oapply_open(d_bad, [A])
end
