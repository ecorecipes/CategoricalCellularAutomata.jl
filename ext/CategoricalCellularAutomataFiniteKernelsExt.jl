module CategoricalCellularAutomataFiniteKernelsExt

using CategoricalCellularAutomata
using CategoricalCellularAutomata: CAC, CoarseningBound, global_configurations,
                                   global_transition_matrix
using FiniteKernels: FiniteAxis, FiniteSpace, FiniteKernel

function _to_symbol_label(x, prefix::Symbol=:s)
    x isa Symbol && return x
    if x isa Tuple || x isa AbstractVector
        return Symbol(prefix, :_, join((string(v) for v in x), :_))
    end
    if x isa AbstractArray
        return Symbol(prefix, :_, join((string(v) for v in vec(x)), :_))
    end
    return Symbol(prefix, :_, replace(string(x), r"[^A-Za-z0-9_]" => "_"))
end

function _unique_symbol_labels(items, prefix::Symbol)
    raw = Symbol[_to_symbol_label(x, prefix) for x in items]
    allunique(raw) && return raw
    return Symbol[Symbol(prefix, :_, i) for i in eachindex(items)]
end

function _unit_outcome_spec(link::CAC.Detection)
    return Symbol[:neg, :pos], Bool[false, true]
end

function _unit_outcome_spec(link::CAC.Misclassification)
    nc = size(link.M, 2)
    return Symbol[Symbol(:class_, c) for c in 1:nc], collect(1:nc)
end

function _unit_outcome_spec(link)
    return throw(ArgumentError("observation_kernel requires a discrete Observation link (Detection or Misclassification), got $(typeof(link))"))
end

function _obs_nunits(obs::CAC.Observation, sample_u)
    obs.footprint !== nothing && return first(size(obs.footprint))
    sample_u isa NamedTuple && return length(first(sample_u))
    return length(sample_u)
end

function _obs_column_for_state(obs::CAC.Observation, u, nunits::Int,
                               obs_units::Vector{Int}, unit_vals::Vector)
    T = eltype(unit_vals)
    y_probe = Vector{Union{Missing,T}}(missing, nunits)
    n_out = length(unit_vals)
    q = Vector{Float64}(undef, n_out)
    col = Float64[1.0]
    for j in obs_units
        for (k, v) in enumerate(unit_vals)
            y_probe[j] = v
            ll = CAC.observation_logpdf(obs, y_probe, u)
            q[k] = ll == -Inf ? 0.0 : exp(ll)
        end
        y_probe[j] = missing
        col = vec(col * q')
    end
    return col
end

function _extract_config_entry(entry)
    entry isa Configuration && return parent(entry)
    return entry
end

function _is_config_or_macrostate(x)
    return x isa AbstractArray || x isa NamedTuple || x isa Configuration ||
           x isa AbstractDict || x isa Pair
end

function _build_obs_kernel_from_entries(obs::CAC.Observation, entries::AbstractVector,
                                        state_labels, domain_name::Symbol,
                                        outcome_name::Symbol, mask,
                                        max_outcomes::Integer)
    isempty(entries) &&
        throw(ArgumentError("observation_kernel requires at least one configuration or macrostate"))
    unit_labels, unit_vals = _unit_outcome_spec(obs.link)

    # Unpack optional `label => state_or_dist` pairs.
    inferred_labels = Vector{Any}(undef, length(entries))
    payloads = Vector{Any}(undef, length(entries))
    for (i, e) in enumerate(entries)
        if e isa Pair
            inferred_labels[i] = first(e)
            payloads[i] = _extract_config_entry(last(e))
        else
            inferred_labels[i] = e
            payloads[i] = _extract_config_entry(e)
        end
    end

    first_state = payloads[1] isa AbstractDict ?
                  _extract_config_entry(first(keys(payloads[1]))) :
                  payloads[1]
    nunits = _obs_nunits(obs, first_state)
    obs_units = if mask === nothing
        collect(1:nunits)
    else
        length(mask) == nunits ||
            throw(ArgumentError("mask length ($(length(mask))) must match number of observation units ($nunits)"))
        findall(identity, collect(Bool, mask))
    end
    isempty(obs_units) &&
        throw(ArgumentError("observation_kernel requires at least one unmasked observation unit"))

    n_outcomes = big(length(unit_vals))^length(obs_units)
    n_outcomes <= max_outcomes ||
        throw(ArgumentError("observation_kernel would enumerate $n_outcomes outcomes ($(length(unit_vals))^$(length(obs_units))), exceeding max_outcomes = $max_outcomes"))

    dom_labels = if state_labels !== nothing
        length(state_labels) == length(entries) ||
            throw(ArgumentError("state_labels length ($(length(state_labels))) must match number of states ($(length(entries)))"))
        Symbol[Symbol(l) for l in state_labels]
    elseif all(e -> e isa Pair, entries)
        _unique_symbol_labels(inferred_labels, :state)
    else
        _unique_symbol_labels(inferred_labels, :cfg)
    end
    dom_space = FiniteSpace(domain_name, dom_labels)

    codom_space = if length(obs_units) == 1
        FiniteSpace(outcome_name, copy(unit_labels))
    else
        FiniteSpace([FiniteAxis(Symbol(outcome_name, :_, j), copy(unit_labels))
                     for j in obs_units])
    end

    M = Matrix{Float64}(undef, Int(n_outcomes), length(payloads))
    for (i, payload) in enumerate(payloads)
        if payload isa AbstractDict
            isempty(payload) &&
                throw(ArgumentError("macrostate distribution at index $i is empty"))
            col = zeros(Float64, Int(n_outcomes))
            total_w = 0.0
            for (u, w) in payload
                wf = Float64(w)
                (isfinite(wf) && wf >= 0.0) ||
                    throw(ArgumentError("macrostate weights must be finite and nonnegative, got $w"))
                total_w += wf
                col .+= wf .* _obs_column_for_state(obs, _extract_config_entry(u), nunits,
                                                    obs_units, unit_vals)
            end
            isapprox(total_w, 1.0; atol=1e-8) ||
                throw(ArgumentError("macrostate distribution weights at index $i sum to $total_w, not 1"))
            M[:, i] .= col
        else
            M[:, i] .= _obs_column_for_state(obs, payload, nunits, obs_units, unit_vals)
        end
    end

    table = reshape(M, (size(codom_space)..., size(dom_space)...))
    return FiniteKernel(dom_space, codom_space, table; check=true)
end

function CategoricalCellularAutomata.observation_kernel(obs::CAC.Observation,
                                                        alphabet::FinAlphabet;
                                                        ncells::Union{Nothing,Integer}=nothing,
                                                        domain_name::Symbol=:Configuration,
                                                        outcome_name::Symbol=:Observation,
                                                        state_labels=nothing,
                                                        mask=nothing,
                                                        factorize_domain::Bool=false,
                                                        max_states::Integer=4096,
                                                        max_outcomes::Integer=4096)
    _unit_outcome_spec(obs.link)
    nc = if obs.footprint !== nothing
        if ncells !== nothing && Int(ncells) != obs.footprint.ncells
            throw(ArgumentError("ncells ($ncells) does not match obs.footprint.ncells ($(obs.footprint.ncells))"))
        end
        obs.footprint.ncells
    else
        ncells === nothing &&
            throw(ArgumentError("observation_kernel without a Footprint requires `ncells`"))
        Int(ncells)
    end
    nc >= 1 || throw(ArgumentError("ncells must be ≥ 1, got $nc"))
    vals = alphabet.values
    isempty(vals) && throw(ArgumentError("alphabet must be non-empty"))
    total = big(length(vals))^nc
    total <= max_states ||
        throw(ArgumentError("observation_kernel would enumerate $total configurations ($(length(vals))^$nc), exceeding max_states = $max_states"))

    configs = vec([collect(tup) for tup in Iterators.product(ntuple(_ -> vals, nc)...)])
    k = _build_obs_kernel_from_entries(obs, configs, state_labels, domain_name,
                                       outcome_name, mask, max_outcomes)
    if !factorize_domain
        return k
    end
    cell_labels = _unique_symbol_labels(vals, :v)
    dom_space = FiniteSpace([FiniteAxis(Symbol(:cell_, i), copy(cell_labels)) for i in 1:nc])
    table = reshape(k.table, (size(k.codom)..., size(dom_space)...))
    return FiniteKernel(dom_space, k.codom, table; check=true)
end

function CategoricalCellularAutomata.observation_kernel(obs::CAC.Observation,
                                                        items::AbstractVector;
                                                        ncells::Union{Nothing,Integer}=nothing,
                                                        domain_name::Symbol=:State,
                                                        outcome_name::Symbol=:Observation,
                                                        state_labels=nothing,
                                                        mask=nothing,
                                                        factorize_domain::Bool=false,
                                                        max_states::Integer=4096,
                                                        max_outcomes::Integer=4096)
    isempty(items) &&
        throw(ArgumentError("observation_kernel requires a non-empty alphabet or configuration list"))
    if all(_is_config_or_macrostate, items)
        return _build_obs_kernel_from_entries(obs, items, state_labels, domain_name,
                                              outcome_name, mask, max_outcomes)
    end
    return CategoricalCellularAutomata.observation_kernel(obs, FinAlphabet(items); ncells,
                                                          domain_name, outcome_name,
                                                          state_labels, mask,
                                                          factorize_domain, max_states,
                                                          max_outcomes)
end

function CategoricalCellularAutomata.observation_kernel(F::CAC.Footprint,
                                                        alphabet_or_configs::Union{FinAlphabet,
                                                                                   AbstractVector};
                                                        signal=identity,
                                                        readout=identity,
                                                        domain_name::Symbol=:Configuration,
                                                        outcome_name::Symbol=:Observation,
                                                        outcome_labels=nothing,
                                                        state_labels=nothing,
                                                        max_states::Integer=4096)
    configs, dom_labels = if alphabet_or_configs isa FinAlphabet ||
                             (!isempty(alphabet_or_configs) &&
                              !all(_is_config_or_macrostate, alphabet_or_configs))
        vals = alphabet_or_configs isa FinAlphabet ? alphabet_or_configs.values :
               collect(alphabet_or_configs)
        nc = F.ncells
        total = big(length(vals))^nc
        total <= max_states ||
            throw(ArgumentError("observation_kernel would enumerate $total configurations ($(length(vals))^$nc), exceeding max_states = $max_states"))
        cfgs = vec([collect(tup) for tup in Iterators.product(ntuple(_ -> vals, nc)...)])
        lbls = state_labels === nothing ? _unique_symbol_labels(cfgs, :cfg) :
               Symbol[Symbol(l) for l in state_labels]
        cfgs, lbls
    else
        isempty(alphabet_or_configs) &&
            throw(ArgumentError("observation_kernel requires at least one configuration"))
        cfgs = [_extract_config_entry(e isa Pair ? last(e) : e)
                for e in alphabet_or_configs]
        lbls = if state_labels !== nothing
            Symbol[Symbol(l) for l in state_labels]
        elseif all(e -> e isa Pair, alphabet_or_configs)
            _unique_symbol_labels([first(e) for e in alphabet_or_configs], :state)
        else
            _unique_symbol_labels(cfgs, :cfg)
        end
        cfgs, lbls
    end

    outs = [readout(CAC.aggregate(F, map(signal, u))) for u in configs]
    unique_outs = unique(outs)
    out_idx = Dict(y => i for (i, y) in enumerate(unique_outs))
    y_labels = if outcome_labels !== nothing
        length(outcome_labels) == length(unique_outs) ||
            throw(ArgumentError("outcome_labels length ($(length(outcome_labels))) must match number of distinct outcomes ($(length(unique_outs)))"))
        Symbol[Symbol(l) for l in outcome_labels]
    else
        _unique_symbol_labels(unique_outs, :obs)
    end

    M = zeros(Float64, length(unique_outs), length(configs))
    for (j, y) in enumerate(outs)
        M[out_idx[y], j] = 1.0
    end
    dom_space = FiniteSpace(domain_name, dom_labels)
    codom_space = FiniteSpace(outcome_name, y_labels)
    return FiniteKernel(dom_space, codom_space, M; check=true)
end

# ------------------------------------------------------------------ transition_kernel

function CategoricalCellularAutomata.transition_kernel(ca::CAC.CAModel,
                                                       space::CAC.AbstractSpace;
                                                       space_name::Symbol=:State,
                                                       state_labels=nothing,
                                                       p=nothing,
                                                       alg::CAC.AbstractScheme=CAC.Synchronous(),
                                                       t::Integer=0,
                                                       cells=nothing,
                                                       covariates=(;),
                                                       fields=(;),
                                                       mask=nothing,
                                                       max_states::Integer=4096)
    configs = global_configurations(ca, space; cells, max_states)
    K = global_transition_matrix(ca, space; p, alg, t, cells, covariates, fields, mask,
                                 max_states)
    lbls = state_labels === nothing ? _unique_symbol_labels(configs, :cfg) :
           Symbol[Symbol(l) for l in state_labels]
    S = FiniteSpace(space_name, lbls)
    return FiniteKernel(S, S, K; check=true)
end

function CategoricalCellularAutomata.transition_kernel(T::StochasticCA;
                                                       space_name::Symbol=:State,
                                                       state_labels=nothing,
                                                       max_states::Integer=4096)
    configs = global_configurations(T; max_states)
    K = global_transition_matrix(T; max_states)
    lbls = state_labels === nothing ?
           _unique_symbol_labels([parent(c) for c in configs], :cfg) :
           Symbol[Symbol(l) for l in state_labels]
    S = FiniteSpace(space_name, lbls)
    return FiniteKernel(S, S, K; check=true)
end

function CategoricalCellularAutomata.transition_kernel(b::CoarseningBound;
                                                       space_name::Symbol=:Macrostate,
                                                       state_labels=nothing)
    lbls = state_labels === nothing ? _unique_symbol_labels(b.macrostates, :m) :
           Symbol[Symbol(l) for l in state_labels]
    S = FiniteSpace(space_name, lbls)
    return FiniteKernel(S, S, b.lumped_matrix; check=true)
end

function CategoricalCellularAutomata.transition_kernel(lump::NamedTuple; kwargs...)
    haskey(lump, :bound) && lump.bound isa CoarseningBound ||
        throw(ArgumentError("transition_kernel(::NamedTuple) expects a result of is_distributionally_lumpable carrying a CoarseningBound"))
    return CategoricalCellularAutomata.transition_kernel(lump.bound; kwargs...)
end

end # module
