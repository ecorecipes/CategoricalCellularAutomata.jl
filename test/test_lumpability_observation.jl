# Bridge 3 (Distributional Markov-kernel lumpability & TV coarsening defect)
# and Bridge 4 (Spatial CA Observation Functor → FiniteKernels.FiniteKernel).

using FiniteKernels: FiniteKernels, FiniteKernel, FiniteSpace, is_stochastic, probability,
    deterministic, compose_kernel, kernel_matrix, labels
using ResilienceCore: ResilienceCore

@testset "distributional lumpability and observation kernels" begin
    @testset "global_transition_matrix against transition_logpdf" begin
        # 1D binary stochastic SI rule on Torus(4) (16 global states)
        si_rule = ProbabilisticRule(Offsets((-1,), (1,))) do cell, nbrs, ctx
            cell == 1 && return (1 => 1.0,)
            q = 1.0 - (1.0 - ctx.p.β)^count(==(1), nbrs)
            return (0 => 1.0 - q, 1 => q)
        end
        si = CAModel(
            si_rule; name = :SI, states = [StateVariable(:s, 0; domain = (0, 1))],
            parameters = (β = 0.35,)
        )
        space = Torus(4)
        configs = global_configurations(si, space)
        @test length(configs) == 16

        for alg in (Synchronous(), Stochastic(0.6))
            K = global_transition_matrix(si, space; alg)
            @test size(K) == (16, 16)
            @test all(i -> isapprox(sum(@view(K[:, i])), 1.0; atol = 1.0e-12), 1:16)
            @test all(>=(0.0), K)

            prob = CAProblem(si, (; s = configs[1]), (0, 1); space)
            for i in 1:16, j in 1:16
                ll = transition_logpdf(prob, configs[i], configs[j], 0; alg)
                ref = ll == -Inf ? 0.0 : exp(ll)
                @test isapprox(K[j, i], ref; atol = 1.0e-13)
            end
        end

        # Keyword `space` form and StochasticCA form
        @test global_transition_matrix(si; space) == global_transition_matrix(si, space)
        G = CyclicGroup(3)
        B = FinAlphabet(0:1)
        sca = StochasticCA(
            G, [2, 0, 1],
            p -> (q = 0.1 + 0.25 * sum(p); [1 - q, q]); dom = B
        )
        K_sca = global_transition_matrix(sca)
        @test size(K_sca) == (8, 8)
        @test all(i -> isapprox(sum(@view(K_sca[:, i])), 1.0; atol = 1.0e-12), 1:8)
    end

    @testset "Kemeny–Snell distributional lumpability and TV coarsening defect" begin
        # 1. Symmetric two-strain SIS model: states 0 (S), 1 (I_a), 2 (I_b).
        #    When strain a and strain b have identical infection/recovery probabilities,
        #    forgetting strain identity (0 -> 0, 1 -> 1, 2 -> 1) is EXACTLY distributionally
        #    lumpable even if the two strains couple differently to the PRNG!
        make_two_strain(γa, γb; reverse_b::Bool = false) = begin
            prule = ProbabilisticRule(Offsets((-1,), (1,))) do cell, nbrs, ctx
                if cell == 0
                    k = count(!=(0), nbrs)
                    q = 1.0 - (1.0 - ctx.p.β)^k
                    return (0 => 1.0 - q, 1 => 0.5 * q, 2 => 0.5 * q)
                elseif cell == 1
                    return (0 => γa, 1 => 1.0 - γa)
                else
                    return reverse_b ? (2 => 1.0 - γb, 0 => γb) : (0 => γb, 2 => 1.0 - γb)
                end
            end
            return CAModel(
                prule; name = :TwoStrain,
                states = [StateVariable(:s, 0; domain = (0, 1, 2))],
                parameters = (β = 0.3,)
            )
        end

        # Symmetric case with reversed outcome order on strain 2:
        # Pathwise `is_model_map` FAILS because strain 1 and strain 2 invert uniform(ctx, 1)
        # in opposite order, YET distributional Kemeny–Snell lumpability HOLDS EXACTLY!
        sym_rev = make_two_strain(0.25, 0.25; reverse_b = true)
        collapsed_rule = ProbabilisticRule(Offsets((-1,), (1,))) do cell, nbrs, ctx
            if cell == 0
                k = count(==(1), nbrs)
                q = 1.0 - (1.0 - ctx.p.β)^k
                return (0 => 1.0 - q, 1 => q)
            else
                return (0 => 0.25, 1 => 0.75)
            end
        end
        collapsed = CAModel(
            collapsed_rule; name = :CollapsedSIS,
            states = [StateVariable(:s, 0; domain = (0, 1))],
            parameters = (β = 0.3,)
        )
        forget_strain = ModelMap(sym_rev, collapsed, c -> c == 0 ? 0 : 1)
        @test !is_model_map(forget_strain; dims = 1)  # pathwise coupling differs!

        space3 = Torus(3)
        lump_sym = is_distributionally_lumpable(sym_rev, forget_strain, space3)
        @test lump_sym.lumpable
        @test lump_sym.tv_defect <= 1.0e-12
        @test lump_sym.fiber_diameter <= 1.0e-12
        @test size(lump_sym.lumped_matrix) == (8, 8)
        @test sum(lump_sym.fiber_sizes) == 27
        # Lumped matrix matches the collapsed 2-state SIS model's transition matrix!
        K_col = global_transition_matrix(collapsed, space3)
        col_cfgs = global_configurations(collapsed, space3)
        perm = [findfirst(==(u), lump_sym.macrostates) for u in col_cfgs]
        @test isapprox(lump_sym.lumped_matrix[perm, perm], K_col; atol = 1.0e-12)

        # 2. Asymmetric recovery (γa = 0.25, γb = 0.45): NOT lumpable, exact positive TV defect,
        #    and multi-step TV error is bounded by T * tv_defect (Bridge 3 compositional fidelity)!
        asym = make_two_strain(0.25, 0.45)
        lump_asym = is_distributionally_lumpable(asym, forget_strain, space3)
        @test !lump_asym.lumpable
        @test lump_asym.tv_defect > 0.05
        @test lump_asym.fiber_diameter >= lump_asym.tv_defect - 1.0e-12

        # Verify telescoping T-step TV bound: TV(Q K^T μ, K_bar^T Q μ) ≤ T * tv_defect
        N = length(lump_asym.configurations)
        r = length(lump_asym.macrostates)
        Q = zeros(Float64, r, N)
        for (i, u) in enumerate(lump_asym.configurations)
            m = pushforward(forget_strain, u)
            Q[findfirst(==(m), lump_asym.macrostates), i] = 1.0
        end
        K = lump_asym.full_matrix
        K_bar = lump_asym.lumped_matrix
        rng = Xoshiro(99)
        for _ in 1:5
            μ = rand(rng, N)
            μ ./= sum(μ)
            μ_micro = copy(μ)
            μ_macro = Q * μ
            for T in 1:5
                μ_micro = K * μ_micro
                μ_macro = K_bar * μ_macro
                tv = 0.5 * sum(abs, Q * μ_micro .- μ_macro)
                @test tv <= T * lump_asym.tv_defect + 1.0e-12
            end
        end

        # 3. Spatial symmetry: total-infected-count quotient is EXACTLY lumpable on a complete
        #    graph K_4 (all cells interchangeable), but NOT lumpable on a 4-cycle ring!
        graph_si_rule = ProbabilisticRule(GraphNeighbours()) do cell, nbrs, ctx
            cell == 1 && return (1 => 1.0 - ctx.p.γ, 0 => ctx.p.γ)
            q = 1.0 - (1.0 - ctx.p.β)^count(==(1), nbrs)
            return (0 => 1.0 - q, 1 => q)
        end
        graph_sis = CAModel(
            graph_si_rule; name = :GraphSIS,
            states = [StateVariable(:s, 0; domain = (0, 1))],
            parameters = (β = 0.3, γ = 0.2)
        )
        K4 = GraphSpace(4, [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)])
        C4 = GraphSpace(4, [(1, 2), (2, 3), (3, 4), (4, 1)])
        total_infected(u) = count(==(1), u)

        lump_K4 = is_distributionally_lumpable(graph_sis, total_infected, K4)
        lump_C4 = is_distributionally_lumpable(graph_sis, total_infected, C4)
        @test lump_K4.lumpable && lump_K4.tv_defect <= 1.0e-12
        @test !lump_C4.lumpable && lump_C4.tv_defect > 1.0e-3
        @test lump_C4.worst_macrostate == 2  # adjacent vs opposite pair of 2 infected cells!

        # 4. Bridge 3 ResilienceCore & FiniteKernels extensions on CoarseningBound
        ev = coarsening_event(lump_C4, :RingSIS_Count; inputs = [:GraphSIS])
        @test ev isa ResilienceCore.DerivationEvent
        @test ev.kind === :coarsen
        @test ev.error_bound == lump_C4.tv_defect
        @test ev.verification === :checked_runtime

        mk = ResilienceCore.linearise(lump_K4.bound)
        @test mk isa ResilienceCore.MarkovKernel
        tk = transition_kernel(lump_K4)
        @test tk isa FiniteKernel && is_stochastic(tk)
        @test isapprox(
            ResilienceCore.resilience(tk), ResilienceCore.resilience(mk);
            atol = 1.0e-10
        )
    end

    @testset "Bridge 4: spatial CA observation_kernel functor" begin
        # 4-cell 1D landscape with MapGrid and Footprint
        cell_grid = MapGrid(4; origin = 0, spacing = 1)
        fine_units = MapGrid(2; origin = 0, spacing = 1)      # units covering cell 1 and cell 2 separately
        narrow_units = MapGrid(1; origin = 0, spacing = 1)    # 1 unit covering cell 1 only
        coarse_units = MapGrid(1; origin = 0, spacing = 2)    # 1 aggregated unit covering cells 1 & 2 (weights 0.5, 0.5)

        F_fine = footprint(cell_grid, fine_units)
        F_narrow = footprint(cell_grid, narrow_units)
        F_coarse = footprint(cell_grid, coarse_units)

        det = Detection(0.05, 0.85)
        obs_fine = Observation(det; signal = identity, footprint = F_fine)
        obs_narrow = Observation(det; signal = identity, footprint = F_narrow)
        obs_coarse = Observation(det; signal = identity, footprint = F_coarse)

        A = FinAlphabet([0, 1])
        K_fine = observation_kernel(obs_fine, A)
        K_narrow = observation_kernel(obs_narrow, A)
        K_coarse = observation_kernel(obs_coarse, A)

        @test K_fine isa FiniteKernel && is_stochastic(K_fine)
        @test K_narrow isa FiniteKernel && is_stochastic(K_narrow)
        @test K_coarse isa FiniteKernel && is_stochastic(K_coarse)
        @test K_fine.dom == K_narrow.dom == K_coarse.dom
        @test length(K_fine.dom) == 16
        @test size(K_fine.codom) == (2, 2)
        @test size(K_narrow.codom) == (2,)
        @test size(K_coarse.codom) == (2,)

        # Exact match with CellularAutomataCore.observation_logpdf for every (outcome, config)
        configs4 = [collect(t) for t in Iterators.product(ntuple(_ -> [0, 1], 4)...)]
        dom_labels = labels(K_fine.dom)[1]
        for (i, u) in enumerate(configs4)
            for (y1_sym, y1_b) in ((:neg, false), (:pos, true)),
                    (y2_sym, y2_b) in ((:neg, false), (:pos, true))
                expected = exp(observation_logpdf(obs_fine, [y1_b, y2_b], u))
                @test isapprox(
                    probability(K_fine, (y1_sym, y2_sym), dom_labels[i]),
                    expected; atol = 1.0e-13
                )
            end
        end

        # Functoriality under observation post-processing:
        # "any positive" detector post : (Y1 ⊗ Y2) → AnyPos
        AnyPos = FiniteSpace(:AnyPos, [:none, :detected])
        post_any = deterministic(
            K_fine.codom, AnyPos,
            (y1, y2) -> (y1 == :pos || y2 == :pos) ? :detected : :none
        )
        K_any = compose_kernel(K_fine, post_any)
        @test is_stochastic(K_any)
        for (i, u) in enumerate(configs4)
            p_none = exp(observation_logpdf(obs_fine, [false, false], u))
            @test isapprox(probability(K_any, :none, dom_labels[i]), p_none; atol = 1.0e-13)
            @test isapprox(
                probability(K_any, :detected, dom_labels[i]), 1.0 - p_none;
                atol = 1.0e-13
            )
        end

        # Blackwell comparability 1: narrower footprint (unit 1 only) is an EXACT garbling of
        # wider footprint (units 1 & 2) by discarding unit 2!
        G_drop_u2 = deterministic(K_fine.codom, K_narrow.codom, (y1, y2) -> y1)
        @test isapprox(compose_kernel(K_fine, G_drop_u2), K_narrow; atol = 1.0e-12)

        # Blackwell comparability 2: 2-cell spatially aggregated coarse pixel is an EXACT
        # Blackwell garbling of 2 separate fine pixels under linear Detection (flipping a
        # fair coin to pick which sub-pixel report to keep)!
        # Codomain order of K_fine: (:neg,:neg), (:pos,:neg), (:neg,:pos), (:pos,:pos)
        G_avg = FiniteKernel(
            K_fine.codom, K_coarse.codom,
            reshape(
                [
                    1.0 0.5 0.5 0.0;
                    0.0 0.5 0.5 1.0
                ], 2, 2, 2
            )
        )
        @test isapprox(compose_kernel(K_fine, G_avg), K_coarse; atol = 1.0e-12)

        # Masking a unit in observation_kernel matches discarding that unit
        K_masked = observation_kernel(obs_fine, A; mask = [true, false])
        @test isapprox(kernel_matrix(K_masked), kernel_matrix(K_narrow); atol = 1.0e-12)

        # Factorized domain option
        K_fac = observation_kernel(obs_narrow, A; factorize_domain = true)
        @test size(K_fac.dom) == (2, 2, 2, 2)
        @test isapprox(kernel_matrix(K_fac), kernel_matrix(K_narrow); atol = 1.0e-12)

        # Misclassification link (no footprint, explicit ncells)
        M_conf = [0.9 0.1; 0.2 0.8]
        obs_misc = Observation(Misclassification(M_conf; classes = [0, 1]))
        K_misc = observation_kernel(obs_misc, [0, 1]; ncells = 2)
        @test is_stochastic(K_misc) && size(K_misc.codom) == (2, 2) &&
            length(K_misc.dom) == 4
        @test isapprox(
            probability(K_misc, (:class_1, :class_2), labels(K_misc.dom)[1][3]),
            0.9 * 0.8; atol = 1.0e-13
        )  # config [0, 1] -> true (0,1) reported (1,2)

        # Ecological macrostates: explicit spatial states AND macrostate distributions
        u_clean = [0, 0, 0, 0]
        u_edge = [1, 0, 0, 0]
        u_pair = [1, 1, 0, 0]
        macro_entries = [
            :healthy => u_clean,
            :incipient => Dict(u_edge => 0.5, [0, 1, 0, 0] => 0.5),
            :outbreak => u_pair,
        ]
        K_macro = observation_kernel(obs_coarse, macro_entries; domain_name = :EcoState)
        @test is_stochastic(K_macro)
        @test labels(K_macro.dom)[1] == [:healthy, :incipient, :outbreak]
        @test isapprox(probability(K_macro, :pos, :healthy), 0.05; atol = 1.0e-13)
        @test isapprox(
            probability(K_macro, :pos, :incipient), 0.05 + 0.8 * 0.5;
            atol = 1.0e-13
        )
        @test isapprox(probability(K_macro, :pos, :outbreak), 0.85; atol = 1.0e-13)

        # Deterministic Footprint readout
        K_det = observation_kernel(F_coarse, A; readout = v -> round(Int, 2 * v[1]))
        @test is_stochastic(K_det)
        @test all(x -> x == 0.0 || x == 1.0, kernel_matrix(K_det))
        @test length(K_det.codom) == 3  # counts 0, 1, 2 infected in cells {1, 2}

        # End-to-end Bridge 3 + Bridge 4: compose CA transition kernel with spatial observation
        si_rule = ProbabilisticRule(Offsets((-1,), (1,))) do cell, nbrs, ctx
            cell == 1 && return (1 => 1.0,)
            q = 1.0 - (1.0 - 0.3)^count(==(1), nbrs)
            return (0 => 1.0 - q, 1 => q)
        end
        si = CAModel(si_rule; name = :SI4, states = [StateVariable(:s, 0; domain = (0, 1))])
        T_si = transition_kernel(si, Torus(4))
        obs_after_step = compose_kernel(
            T_si,
            observation_kernel(
                obs_coarse,
                global_configurations(
                    si,
                    Torus(4)
                );
                domain_name = :State
            )
        )
        @test is_stochastic(obs_after_step)

        # GaussianError is continuous and rejected cleanly
        @test_throws ArgumentError observation_kernel(
            Observation(
                GaussianError(0.1);
                footprint = F_coarse
            ), A
        )
    end
end
