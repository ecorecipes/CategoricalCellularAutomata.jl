# Additive propensity operad for EventRule, categorical pullback_ca on CAModel/ModelMap,
# and directed [Monoid G] river-network CA showcase (DirectedShiftMonoid & FiniteMonoid).

@testset "event operad, model pullbacks and directed river monoids" begin
    @testset "additive propensity operad (EventRule)" begin
        r_infect = EventRule(VonNeumann(1); states = (0, 1, 2)) do cell, nbrs, ctx
            cell == 0 ? (0.4 * count(==(1), nbrs) => 1,) : ()
        end
        r_recover = EventRule(VonNeumann(1); states = (0, 1, 2)) do cell, nbrs, ctx
            cell == 1 ? (0.25 => 2,) : ()
        end
        r_seed = EventRule(Moore(1); states = (0, 1, 2)) do cell, nbrs, ctx
            cell == 0 ? (0.05 + 0.02 * count(==(1), nbrs) => 1,) : ()
        end

        # 1. Associativity on same neighbourhood
        r_wane = EventRule(VonNeumann(1); states = (0, 1, 2)) do cell, nbrs, ctx
            cell == 2 ? (0.1 => 0,) : ()
        end
        left_assoc = compose_event_rules(compose_event_rules(r_infect, r_recover), r_wane)
        right_assoc = compose_event_rules(r_infect, compose_event_rules(r_recover, r_wane))
        nary = propensity_sum(r_infect, r_recover, r_wane)

        ctx = CellContext(NullParameters(), CartesianIndex(1, 1), 0, 1, UInt64(1))
        for cell in (0, 1, 2), nbrs in ((0, 0, 0, 0), (1, 0, 1, 2), (1, 1, 1, 1))
            @test left_assoc.f(cell, nbrs, ctx) == right_assoc.f(cell, nbrs, ctx) ==
                nary.f(cell, nbrs, ctx)
            @test total_propensity(nary, cell, nbrs, ctx) ≈
                total_propensity(r_infect, cell, nbrs, ctx) +
                total_propensity(r_recover, cell, nbrs, ctx) +
                total_propensity(r_wane, cell, nbrs, ctx)
        end

        # 2. Commutativity up to event relabelling (identical destination rate distributions)
        ab = compose_event_rules(r_infect, r_recover)
        ba = compose_event_rules(r_recover, r_infect)
        for cell in (0, 1, 2), nbrs in ((0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 1, 1))
            @test event_rate_distribution(ab, cell, nbrs, ctx) ==
                event_rate_distribution(ba, cell, nbrs, ctx)
            @test total_propensity(ab, cell, nbrs, ctx) ≈
                total_propensity(ba, cell, nbrs, ctx)
        end

        # 3. Additive identity (empty propensity_sum())
        z = propensity_sum()
        @test total_propensity(z, 0, (1, 0, 0, 0), ctx) == 0.0
        @test compose_event_rules(z, r_infect).f(0, (1, 1, 0, 0), ctx) ==
            r_infect.f(0, (1, 1, 0, 0), ctx)
        @test compose_event_rules(r_infect, z).f(0, (1, 1, 0, 0), ctx) ==
            r_infect.f(0, (1, 1, 0, 0), ctx)

        # 4. Mixed neighbourhoods (VonNeumann(1) + Moore(1)): parallel transitions to same state 1 add!
        mixed_12 = compose_event_rules(r_infect, r_seed; dims = 2)
        mixed_21 = compose_event_rules(r_seed, r_infect; dims = 2)
        # Moore(1) has 8 neighbours; all-1 neighbourhood has 4 VN infected and 8 Moore infected
        moore_all1 = ntuple(_ -> 1, 8)
        @test total_propensity(mixed_12, 0, moore_all1, ctx) ≈
            (0.4 * 4) + (0.05 + 0.02 * 8)
        @test event_rate_distribution(mixed_12, 0, moore_all1, ctx)[1] ≈
            event_rate_distribution(mixed_21, 0, moore_all1, ctx)[1]

        # 5. Full Gillespie simulation against hand-written combined EventRule
        combined_sirs = propensity_sum(r_infect, r_recover, r_wane)
        hand_sirs = EventRule(VonNeumann(1); states = (0, 1, 2)) do cell, nbrs, ctx
            if cell == 0
                return (0.4 * count(==(1), nbrs) => 1,)
            elseif cell == 1
                return (0.25 => 2,)
            else
                return (0.1 => 0,)
            end
        end
        u0 = zeros(Int, 6, 6)
        u0[3, 3] = 1
        u0[3, 4] = 1
        sol_op = solve(
            CAProblem(combined_sirs, u0, (0.0, 4.0); space = Torus(6, 6), seed = 13),
            Gillespie()
        )
        sol_hand = solve(
            CAProblem(hand_sirs, u0, (0.0, 4.0); space = Torus(6, 6), seed = 13),
            Gillespie()
        )
        @test sol_op.t == sol_hand.t && sol_op.u == sol_hand.u
        @test sol_op.u[end] != u0
    end

    @testset "categorical pullback_ca on CAModel and ModelMap" begin
        # Base model B: Conway's Life (states 0, 1)
        life = @camodel LifeBase begin
            @states alive::Int = 0 ∈ (0, 1)
            @neighbourhood Moore(1)
            @rule begin
                n = sum(nbrs)
                cell == 1 ? Int(n == 2 || n == 3) : Int(n == 3)
            end
        end
        # M1: Immigration Life (live cells coloured 1 or 2)
        imm = @camodel Immigration begin
            @states colour::Int = 0 ∈ (0, 1, 2)
            @neighbourhood Moore(1)
            @rule begin
                n = count(!=(0), nbrs)
                if cell != 0
                    (n == 2 || n == 3) ? cell : 0
                elseif n == 3
                    count(==(1), nbrs) >= 2 ? 1 : 2
                else
                    0
                end
            end
        end
        # M2: Age-capped Life (0 = dead, 1 = newborn, 2 = mature)
        aged = @camodel AgedLife begin
            @states age::Int = 0 ∈ (0, 1, 2)
            @neighbourhood Moore(1)
            @rule begin
                n = count(!=(0), nbrs)
                if cell != 0
                    (n == 2 || n == 3) ? min(2, cell + 1) : 0
                else
                    n == 3 ? 1 : 0
                end
            end
        end

        m1 = ModelMap(imm, life, c -> Int(c != 0))
        m2 = ModelMap(aged, life, c -> Int(c != 0))
        @test is_model_map(m1; contexts = 1) && is_model_map(m2; contexts = 1)

        pb = pullback_ca(m1, m2)
        @test pb.proj1 isa ModelMap && pb.proj2 isa ModelMap
        # Fibered product alphabet: (0,0) plus {1,2}×{1,2} = 5 states (not 3×3 = 9!)
        @test length(only(states(pb.model)).domain) == 5
        @test (0, 0) in only(states(pb.model)).domain
        @test !((1, 0) in only(states(pb.model)).domain)
        @test is_model_map(pb.proj1; contexts = 1)
        @test is_model_map(pb.proj2; contexts = 1)
        @test pb.proj1 ⋅ m1 == pb.proj2 ⋅ m2
        @test compose(pb.proj1, m1) == compose(pb.proj2, m2)

        # Catlab `pullback` generic dispatches to `pullback_ca`
        pb2 = pullback(m1, m2)
        @test only(states(pb2.model)).domain == only(states(pb.model)).domain
        @test pb2.proj1 ⋅ m1 == pb2.proj2 ⋅ m2

        # Runs of the pullback model push forward cleanly to M1, M2, and B
        rng = Xoshiro(31)
        fiber = only(states(pb.model)).domain
        u0_pb = [fiber[rand(rng, 1:length(fiber))] for _ in 1:8, _ in 1:8]
        prob_pb = CAProblem(pb.model, (; pair = u0_pb), 10; space = Torus(8, 8))
        @test is_model_map(pb.proj1, prob_pb)
        @test is_model_map(pb.proj2, prob_pb)
        @test is_model_map(pb.proj1 ⋅ m1, prob_pb)
        @test solve(pushforward(pb.proj1 ⋅ m1, prob_pb)).u ==
            solve(pushforward(pb.proj2 ⋅ m2, prob_pb)).u

        # Universal property: any commuting cone f1 : X -> M1, f2 : X -> M2 factors uniquely
        # through pb.model via pullback_mediating!
        combined = @camodel ColouredAgedLife begin
            @states colour::Int = 0 ∈ (0, 1, 2) age::Int = 0 ∈ (0, 1, 2)
            @neighbourhood Moore(1)
            @rule begin
                n = count(x -> x.colour != 0, nbrs)
                if cell.colour != 0
                    (n == 2 || n == 3) ? (colour = cell.colour, age = min(2, cell.age + 1)) :
                        (colour = 0, age = 0)
                elseif n == 3
                    c = count(x -> x.colour == 1, nbrs) >= 2 ? 1 : 2
                    (colour = c, age = 1)
                else
                    (colour = 0, age = 0)
                end
            end
        end
        # Restrict combined's valid initial pairs to the consistent states where (colour==0) == (age==0)
        valid_cells = [
            (colour = 0, age = 0), (colour = 1, age = 1), (colour = 1, age = 2),
            (colour = 2, age = 1), (colour = 2, age = 2),
        ]
        combined_clean = CAModel(
            combined.rule; name = :CleanCombined,
            states = [
                StateVariable(
                    :st, (colour = 0, age = 0);
                    domain = valid_cells
                ),
            ]
        )
        f1 = ModelMap(combined_clean, imm, c -> c.colour)
        f2 = ModelMap(combined_clean, aged, c -> c.age)
        @test f1 ⋅ m1 == f2 ⋅ m2
        u = pullback_mediating(pb, f1, f2)
        @test u ⋅ pb.proj1 == f1
        @test u ⋅ pb.proj2 == f2
        @test is_model_map(u; contexts = 1)

        # Pullback with different neighbourhoods & parameters
        base_const = @camodel BaseConst begin
            @states x::Int = 0 ∈ (0, 1)
            @parameters c = 0
            @neighbourhood VonNeumann(1)
            @rule cell
        end
        left_vn = @camodel LeftVN begin
            @states x::Int = 0 ∈ (0, 1)
            @parameters c = 0
            @neighbourhood VonNeumann(1)
            @rule cell
        end
        right_m = @camodel RightMoore begin
            @states x::Int = 0 ∈ (0, 1)
            @parameters c = 0
            @neighbourhood Moore(1)
            @rule cell
        end
        pb_mixed = pullback_ca(
            ModelMap(left_vn, base_const, identity),
            ModelMap(right_m, base_const, identity)
        )
        @test is_model_map(pb_mixed.proj1; contexts = 1)
        @test is_model_map(pb_mixed.proj2; contexts = 1)
        @test pb_mixed.proj1 ⋅ ModelMap(left_vn, base_const, identity) ==
            pb_mixed.proj2 ⋅ ModelMap(right_m, base_const, identity)

        # Error cases
        @test_throws DomainMismatchError pullback_ca(m1, ModelMap(aged, aged, identity))
        @test_throws ArgumentError pullback_ca(
            ModelMap(life, life, _ -> 0),
            ModelMap(life, life, _ -> 1)
        )
    end

    @testset "directed [Monoid G] river-network CA showcase" begin
        function check_monoid_axioms(M)
            E = collect(elements(M))
            e = identity_element(M)
            for a in E
                mul(M, e, a) == a == mul(M, a, e) || return false
                for b in E, c in E
                    mul(M, mul(M, a, b), c) == mul(M, a, mul(M, b, c)) || return false
                end
            end
            return true
        end

        # 1. Directed river chain monoid (irreversible downstream advection, NO inverses!)
        chain = DirectedShiftMonoid(5)
        @test chain isa AbstractFiniteMonoid
        @test check_monoid_axioms(chain)
        @test length(chain) == 5 && identity_element(chain) == 0
        @test has_inverse(chain, 0)
        @test all(g -> !has_inverse(chain, g), 1:4)
        @test inverse(chain, 0) == 0
        @test_throws ArgumentError inverse(chain, 1)

        # Shift action laws hold without inverses
        B = FinAlphabet(0:1)
        x0 = Configuration(chain, [0, 0, 0, 1, 0])  # pulse at reach 3 (headwater 4 is 0)
        for a in elements(chain), b in elements(chain)
            @test shift(shift(x0, b), a) == shift(x0, mul(chain, a, b))
        end
        @test shift(x0, identity_element(chain)) == x0

        # Irreversible downstream advection CA: reach r reads upstream reach min(r+1, 4)
        advect = CellularAutomaton(chain, [1], only; dom = B)
        @test parent(advect(x0)) == [0, 0, 1, 0, 0]
        @test parent((advect^2)(x0)) == [0, 1, 0, 0, 0]
        @test parent((advect^3)(x0)) == [1, 0, 0, 0, 0]
        @test parent((advect^4)(x0)) == [0, 0, 0, 0, 0]  # flushed irreversibly out the mouth!
        @test is_equivariant(advect, chain, B)
        # Finite monoid Curtis–Hedlund–Lyndon theorem!
        recovered = cellular_automaton(advect, chain; dom = B)
        @test recovered == advect
        @test memory_set(minimal_neighbourhood(recovered)) == [1]

        # Non-equivariant position-dependent map fails equivariance
        non_equiv = x -> Configuration(r -> r == 0 ? 1 : x[r], chain)
        @test !is_equivariant(non_equiv, chain, B)

        # Sliding-block morphism commuting with irreversible advection on DirectedShiftMonoid
        # Coarse-grain 3-level concentration {0, 1, 2} -> presence {0, 1}, and sliding window
        # max(cell, upstream) commutes with downstream advection!
        C3 = FinAlphabet(0:2)
        advect3 = CellularAutomaton(chain, [1], only; dom = C3)
        slide_max = CellularAutomaton(
            chain, [0, 1], p -> Int(max(p[1], p[2]) > 0);
            dom = C3, codom = B
        )
        @test is_equivariant(slide_max, chain, C3)
        @test compose(advect3, slide_max) == compose(slide_max, advect)

        # 2. Non-commutative branching river-network monoid (depth 2 binary confluence tree)
        river = branching_river_monoid(2; branches = (:L, :R))
        @test river isa DirectedShiftMonoid && river isa AbstractFiniteMonoid
        @test check_monoid_axioms(river)
        @test length(river) == 7  # (), (:L,), (:R,), (:L,:L), (:L,:R), (:R,:L), (:R,:R)
        @test mul(river, (:L,), (:R,)) == (:R, :L)
        @test mul(river, (:R,), (:L,)) == (:L, :R)
        @test mul(river, (:L,), (:R,)) != mul(river, (:R,), (:L,))  # non-commutative!
        @test has_inverse(river, ())
        @test all(g -> !has_inverse(river, g), elements(river)[2:end])

        # Confluence advection CA: reach receives contaminant if EITHER upstream tributary has it
        confluence = CellularAutomaton(river, [(:L,), (:R,)], p -> max(p[1], p[2]); dom = B)
        @test is_equivariant(confluence, river, B)
        @test cellular_automaton(confluence, river; dom = B) == confluence
        @test Set(
            memory_set(
                minimal_neighbourhood(
                    cellular_automaton(
                        confluence, river;
                        dom = B
                    )
                )
            )
        ) ==
            Set([(:L,), (:R,)])
        # Pulse in single left-right headwater (:L, :R) flows down to (:L,) then mouth ()
        y_init = Configuration(r -> r == (:L, :R) ? 1 : 0, river)
        y1 = confluence(y_init)
        @test y1[(:L,)] == 1 && y1[(:R,)] == 0 && y1[()] == 0
        y2 = confluence(y1)
        @test y2[()] == 1  # arrives at mouth after 2 downstream steps!

        # 3. Running as a CAModel + SlidingBlockMap on `river_network_space(river)`
        rspace = river_network_space(river)
        @test rspace isa GraphSpace && length(rspace) == 7
        fine_river = @camodel FineRiver begin
            @states load::Int = 0 ∈ (0, 1, 2)
            @neighbourhood GraphNeighbours()
            @rule maximum(nbrs)
        end
        coarse_river = @camodel CoarseRiver begin
            @states present::Int = 0 ∈ (0, 1)
            @neighbourhood GraphNeighbours()
            @rule maximum(nbrs)
        end
        # Sliding-block map on the directed branching river reading immediate upstream reaches!
        sbm = SlidingBlockMap(
            fine_river, coarse_river,
            (c, nbrs) -> Int(max(c, maximum(nbrs)) > 0),
            GraphNeighbours()
        )
        @test is_model_map(sbm; space = rspace, contexts = 1)
        u0_river = [0, 0, 0, 0, 2, 0, 0]  # load=2 at (:L, :R)
        rprob = CAProblem(fine_river, (; load = u0_river), 4; space = rspace)
        @test is_model_map(sbm, rprob)

        # 4. General FiniteMonoid from Cayley table (non-group absorbing monoid)
        M_abs = FiniteMonoid([1 2 3; 2 3 3; 3 3 3]; labels = [:e, :a, :z])
        @test check_monoid_axioms(M_abs)
        @test has_inverse(M_abs, 1) && !has_inverse(M_abs, 2) && !has_inverse(M_abs, 3)
        @test label(M_abs, 3) === :z
        @test_throws ArgumentError inverse(M_abs, 2)
        @test_throws ArgumentError FiniteMonoid([1 2; 1 1])  # no two-sided identity
    end

    @testset "no method ambiguities" begin
        ext_fk = Base.get_extension(
            CategoricalCellularAutomata,
            :CategoricalCellularAutomataFiniteKernelsExt
        )
        ext_rc = Base.get_extension(
            CategoricalCellularAutomata,
            :CategoricalCellularAutomataResilienceCoreExt
        )
        mods = filter(!isnothing, Any[CategoricalCellularAutomata, ext_fk, ext_rc])
        own_ambs = filter(Test.detect_ambiguities(mods...)) do (m1, m2)
            return any(m -> m.module in mods, (m1, m2))
        end
        @test isempty(own_ambs)
    end
end
