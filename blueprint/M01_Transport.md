# M01: elementary properties of `W₁` (`Transport`)
* `IsCoupling.swap`: `Measure.map_map` with `fst ∘ swap = snd`.
* `vaserstein_comm`: by `swap`, each inf is `≤` the other; `lintegral_map_equiv` for `MeasurableEquiv.prodComm` needs no measurability of `edist`; `edist_comm`.
* `vaserstein_smul`: `ρ ↦ c•ρ` is a bijection between the couplings (`Measure.map_smul`), inverse `c⁻¹•` (for `c = 0` both sides are `0`: `ρ = 0`); `lintegral_smul_measure`. `≤`: for each `ρ`, `W₁(cμ,cν) ≤ c∫edist dρ`, then `ENNReal.mul_iInf_of_ne`. `≥`: apply `≤` to `c⁻¹`.
* `posMeasure_univ_eq_negMeasure_univ`, `posMeasure_univ_of_integral_eq_zero`: `withDensity_apply _ univ`; `∫f = ∫f⁺ - ∫f⁻` (`integral_eq_lintegral_pos_part_sub_lintegral_neg_part`), `|f| = f⁺+f⁻`.
* `isFiniteMeasure_*`: `∫⁻ofReal f ≤ ∫⁻‖f‖ₑ < ∞`.
* `isSignedCoupling_sub`: evaluate on measurable sets: `(P-N).map fst (A) = P(fst⁻¹A) - N(fst⁻¹A) = μ(A)` (real values, finite measures).
* `totalVariation_toSignedMeasure_sub_le`: with a Hahn set `H` of `ρ = P-N` (`toJordanDecomposition_spec`): `ρ⁺(A) = ρ(A∩H) ≤ P(A∩H)`, `ρ⁻(A) = -ρ(A∩Hᶜ) ≤ N(A∩Hᶜ)`.
* `integral_posMeasure_sub_integral_negMeasure`: `integral_withDensity_eq_integral_toReal_smul₀`: the difference is `∫h·max(f,0) - ∫h·max(-f,0)`; both are integrable, as `h·f⁺ = 1_{f>0}·(hf)` and `{f>0}` is null measurable (`h` is not assumed measurable); `max(f,0)-max(-f,0) = f`.
* `ofReal_integral_sub_le_vaserstein`: proved already, from the review rv1.
* `ofReal_integral_sub_le_lintegral_totalVariation` ([P] p. 13): let `P, N` be the Jordan decomposition of `ρ`. The marginals give `P.map fst = μ + N.map fst`, `P.map snd = ν + N.map snd` (the converse of `isSignedCoupling_sub`). So
`∫hdμ-∫hdν = ∫(h(x)-h(y))dP - ∫(h(x)-h(y))dN ≤ ∫|h(x)-h(y)|d(P+N) ≤ ∫dist d|ρ|`.

## Implementation notes
* `vaserstein_eq_transportCost` identifies `W₁` with `TauCeti.transportCost` of `edist`; then
  `vaserstein_comm` and `vaserstein_smul` are `TauCeti.transportCost_comm` and
  `TauCeti.transportCost_smul`.
* `totalVariation_toSignedMeasure_sub_le` does not use a Hahn set: by
  `Measure.toJordanDecomposition_toSignedMeasure_sub` the two parts are `P - N` and `N - P`.
* New public lemma `integrable_of_continuous` (continuous functions on a compact space, finite
  measure), used also by `Example`.
