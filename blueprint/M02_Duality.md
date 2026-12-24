# M02: Monge-Kantorovich duality (`Duality`)
Quoted in the paper from Villani and from Lev and Ortega-Cerdà; proved here for compact metric spaces.

**`exists_isCoupling_lintegral_edist_le`.** The hypothesis `h` for constant functions gives `k(μ(X)-ν(X)) ≤ c` for all `k ∈ ℝ`, so `0 ≤ c` and `μ(X) = ν(X) = m`. If `m = 0`, `ρ = 0`. Let `m > 0`. For `u ∈ C(X×X,ℝ)` let
`N(u) = inf{∫φdμ+∫ψdν : φ,ψ ∈ C(X,ℝ), φ(x)+ψ(y) ≥ u(x,y) ∀x,y}`.
1. The set is not empty (constants). It is bounded below: if `φ⊕ψ ≥ u`, integrate against `μ⊗ν`: `m(∫φdμ+∫ψdν) ≥ ∬u ≥ -‖u‖m²`. So `N` is finite; `N(0) = 0` (`≥` by the same computation).
2. `N(tu) = tN(u)` for `t > 0`, `N(u+v) ≤ N(u)+N(v)`, `N(u) ≤ 0` if `u ≤ 0`.
3. Let `w = -dist`. **`N(w) ≥ -c`.** Let `φ(x)+ψ(y) ≥ -dist(x,y)`; put `φ' = -φ`, `ψ' = -ψ`, so `φ'(x)+ψ'(y) ≤ dist(x,y)`, and `h(x) = inf_y(dist(x,y)-ψ'(y))`: `1`-Lipschitz, `φ' ≤ h`, `h(y) ≤ -ψ'(y)` (take the point `y` itself). So `∫φ'dμ+∫ψ'dν ≤ ∫hdμ-∫hdν ≤ c`.
4. Hahn-Banach, `exists_extension_of_le_sublinear`, with `f : ℝw → ℝ`, `tw ↦ tN(w)` (`LinearPMap.mkSpanSingleton`, needs `w ≠ 0`; if `w = 0` start from the domain `⊥`, or note that then `X` is a subsingleton). `f ≤ N`: for `t ≥ 0` equality; for `t < 0`, `0 = N(0) ≤ N(tw)+N(-tw) = N(tw)-tN(w)`.
We get `T : C(X×X) →ₗ ℝ`, `T ≤ N`, `T(w) = N(w)`. If `u ≥ 0`: `-T(u) = T(-u) ≤ N(-u) ≤ 0`. For `u = φ∘fst+ψ∘snd`: `T(u) ≤ N(u) ≤ ∫φdμ+∫ψdν`, and the same with `-u`: equality.
5. Riesz-Markov (`RealRMK.integral_rieszMeasure`, for `C_c(X×X,ℝ)`; the space is compact, `CompactlySupportedContinuousMap` and `C(X×X,ℝ)` are the same): a measure `ρ`, finite on compact sets, so finite, with `∫udρ = T(u)`.
6. `∫φ d(ρ.map fst) = T(φ∘fst) = ∫φdμ` for all continuous `φ`: `ρ.map fst = μ` (`ext_of_forall_integral_eq_of_IsFiniteMeasure`); the same for `snd`. `∫dist dρ = -T(w) = -N(w) ≤ c`; `edist = ofReal dist`.

**`vaserstein_eq_iSup`.** (If the masses are different both sides are `∞`: there is no coupling, and take constant functions.) `≥`: M01 for `h` and `-h`. `≤`: let `S` be the supremum. If `S = ∞`, nothing (it does not happen). Else apply the first theorem with `c = S.toReal`: `∫gdμ-∫gdν ≤ |…| ≤ S.toReal`.

**`vaserstein_le_lintegral_totalVariation`.** If the right side is `∞`, nothing. Else the first theorem with `c` = its `toReal` and `ofReal_integral_sub_le_lintegral_totalVariation`.

**`vaserstein_eq_signedCost_one`.** (Signed couplings exist only if the masses are equal: evaluate the marginals at `univ`.) `≤` is the previous result (`rpow_one`). `≥`: a coupling `ρ` is finite (`ρ(X×X) = μ(X)`), `ρ.toSignedMeasure` is a signed coupling (`isSignedCoupling_sub` with `N = 0`, or directly) and its total variation is `≤ ρ`.

## Implementation notes
* The Hahn–Banach and Riesz–Markov argument above (steps 1–6) is not used. For probability
  measures the duality and the optimal plan are in Tau Ceti
  (`wassersteinEDist_one_eq_iSup_of_compactSpace`, `exists_isOptimalCoupling_edist`); two measures
  of the same mass `m > 0` are reduced to this case by multiplying by `m⁻¹`.
