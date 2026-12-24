# Referee rv3: ManifoldDefs, Manifold (M09), Eigenfunctions (M10)

Reviewed on the scaffold `a491279`; `dc6034c` was read afterwards as far as it touches these files. Sources: the two PDFs. Lean checks: `scratch/rv3_a.lean`, `rv3_b.lean`, `rv3_c.lean`. The proofs marked "proved" below have only the axioms `propext, Classical.choice, Quot.sound`.

| Module | Statements | Written proof |
|---|---|---|
| ManifoldDefs | true, faithful; no blocker, no major | no proofs |
| Manifold (M09) | **one false statement (1, blocker), already repaired in `dc6034c`**; the rest is true and faithful | correct; two shortcuts (6, 7), small gaps (8) |
| Eigenfunctions (M10) | true, faithful; hypotheses can be weakened (2, 3) | correct; shortcuts (9), one missing step (10) |

`SoggeKernelEstimate`: true as stated for every compact connected Riemannian manifold, not vacuous, not contradictory. I did not see the text of Sogge's Lemma 2.1, see section 2.

## 1. Findings

1. **`preconnectedSpace_of_isRiemannianManifold`, BLOCKER, repaired in `dc6034c`.** `d` did not occur in the statement, so Lean dropped the chart, the metric and `IsRiemannianManifold`. The elaborated statement was `∀ {M} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M], PreconnectedSpace M`. `rv3_b.lean` derives `False` from it with `M = {0, 1} ⊆ ℝ` (this example, `scaffold_false`, is for the old statement and fails after the repair).
   The new version, with explicit binders, is true. Its `[IsManifold (𝓡 d) 1 M]` is not used: the statement without it is proved in `rv3_c.lean` (`preconn`, 8 lines, with `TauCeti.Manifold.joined_of_riemannianEDist_lt_top`). *Fix*: remove `IsManifold`; copy the proof.
   I printed the elaborated types of all the other theorems of `Manifold` and `Eigenfunctions` except `exists_isCutoff`, `isRiemannianVolume_riemannianVolume`, `finite_setOf_lt`, `exists_isLaplaceEigenbasis` and `vaserstein_le_of_orthogonal`. These mention `d` and the metric, or no manifold at all, so nothing can be dropped there.
2. **`theorem3`, minor (redundant hypothesis).** `MemLp f 2 V` follows from the `Tendsto` hypothesis: in this Mathlib `eLpNorm` is `∞` for a function that is not a.e. strongly measurable, and the partial sums are in `L²`. Proved (`memLp_red` in `rv3_b.lean`). *Fix*: remove it, and say in the docstring that the convergence gives `f ∈ L²(M)`.
3. **`vaserstein_le_of_orthogonal`, minor (hypothesis too strong).** The proof uses only `f ∈ L¹`: `B_L` and the `φ_i` are bounded. *Fix*: `Integrable f V` instead of `MemLp f 2 V`; `theorem3` applies it through `MemLp.integrable`.
4. **Section variables that are not needed, minor.** The linter `unusedSectionVars` will report them once there are proofs.
   * `[IsRiemannianManifold (𝓡 d) M]` in `isRiemannianVolume_riemannianVolume` (proved without it, `A` in `rv3_b.lean`), `eq_riemannianVolume`, `isFiniteMeasure`, `finite_setOf_lt`.
   * `[MeasurableSpace M] [BorelSpace M]` in `exists_eq_const` (proved without them, `const` in `rv3_c.lean`, with `borelize M`).
   * `[CompactSpace M]` in `exists_box_chart`, if the proof uses `IsRiemannianVolume` directly and not `riemannianVolume`.
   *Fix*: `omit … in`, or put `IsRiemannianManifold` in a later `variable`.
5. **Name `exists_lintegral_le`, minor.** It is ambiguous with `MeasureTheory.exists_lintegral_le` when both namespaces are open (Lean reports "Ambiguous term"). It is also in `comparator/challenge.json`. *Fix*: `exists_lintegral_kernel_le`.
6. **M09, `isRiemannianVolume_riemannianVolume`, minor (route).** `setIntegral_riemannianVolume_std_of_subset` is for Bochner integrals, and the measurable structure of `E` in `riemannianVolume_apply_eq_setLIntegral_of_subset` is a local instance of Tau Ceti, different from that of `EuclideanSpace`. Tau Ceti has no `∫⁻` version of `setIntegral_addHaar_congr_measurableSpace`. *Fix*: copy the proof of `rv3_b.lean`: `lint_congr` (2 lines), `density` (`stdChartVolumeDensity α (e.symm y) = √det metricMatrix`, by `stdChartVolumeDensity_eq_sqrt_det_gram`), and `A`.
7. **M09, `exists_box_chart` (a), minor (shortcut).** The lemma that the blueprint asks to look for exists and is compiled: `TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt` (module `Riemannian/MetricBridge`): an open `U ∋ p` and `C` with `LipschitzOnWith C (extChartAt I p) U`. Take `ball p ρ ⊆ U ∩ source`. The argument with paths is not needed.
   Do not use `riemannianEDist_le_mul_of_norm_mfderiv_le_on_ball` (`Distance/LocalComparison`): it wants a map that is `C¹` on all of `M`.
8. **M09, small gaps, minor.**
   * `exists_boxAtlas`: if `M = ∅` then `N = 0` and there is no maximum of the constants, but `Λ > 0` is a field. Take `Λ = 1 + ∑ C_i`.
   * (e): `IsRiemannianVolume` applies only to measurable sets. `ψ(s) = e.source ∩ e⁻¹(θ(s))` is measurable by `ContinuousOn.measurableSet_preimage_inter` (`TauCeti.MeasureTheory.Constructions.BorelSpace.Basic`).
   * (e): the scaling `|θ(s)| = (2r)^d|s|` goes from `Fin d → ℝ` to `EuclideanSpace`; add the volume-preserving equivalence of `WithLp`.
   * (e): the lemmas are `continuousOn_chartVolumeDensity_extChartAt_symm` and `chartVolumeDensity_pos`, for the density of `finBasis`; go to `metricMatrix` with `density` of item 6 and `finBasisAddHaarFactor_pos`.
9. **M10, shortcuts, minor.**
   * `exists_eq_const`: proved in `rv3_c.lean`, with `integral_mul_laplaceBeltrami` and `MDifferentiable.apply_eq_of_mfderiv_eq_zero` (`TauCeti.Geometry.Manifold.MFDeriv.Constancy`, compiled). The step `lipschitzWith_of_norm_mfderiv_le` with small `C` is not needed.
   * `exists_isLaplaceEigenbasis` (2): the enumeration is `TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le` (`TauCeti.Order.Northcott.Enumeration`, compiled): `f : ι → α`, `ι` infinite, finite sublevel sets, gives `e : ℕ ≃ ι` with `f ∘ e` monotone. `orderIsoNatOfLinearSuccPredArch` exists but needs several order instances.
   * `exists_isLaplaceEigenbasis` (1): `exists_seq_infinite_isOpen_pairwise_disjoint` (Mathlib) and `TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint` (`MeasureTheory/Function/Lp/Indicator`, compiled). `M` is infinite because `d > 0`.
   * Positivity on open sets: instance `TauCeti.isOpenPosMeasure_riemannianVolume` (`VolumeDensity/Support`, compiled). `IsFiniteMeasure (riemannianVolume …)` is found by instance search.
10. **M10, `vaserstein_le_of_orthogonal`, minor (missing step).** `f` is only a.e. strongly measurable, but `P` and `N` are defined with `B(x,y)f(x)` on `M × M`. Say that `f` is replaced by a measurable representative: `posMeasure`, `negMeasure` and the integrals do not change (`withDensity_congr_ae`). For the marginals, `isSignedCoupling_sub` asks for `P.map fst = μ + N.map fst` in `[0,∞]`; it follows from the real identity because the four masses are finite.
11. **Docstring of `SoggeKernelEstimate`, minor.** It presents the Lean statement as the text of Lemma 2.1 of Sogge. *Fix*: "as it is quoted in the paper, (20)", and add that the hypothesis is used only for one cut-off and `N = d + 2`.
12. **`SoggeKernelEstimate` is stronger than what is used, no change proposed.** A weaker hypothesis (some cut-off, `N = d + 2`) would give a formally stronger theorem, but the present form is the quoted result and is easier to compare with the paper.

## 2. The hypothesis `SoggeKernelEstimate`

* **Faithful to (20), p. 13.** Same sum over `lam_i < L`, same cut-off, `L^{d/2}` with a real exponent (`L ≥ lam 1 > 0`, so no junk value), and `dist` is the Riemannian distance in all the theorems that use it. Every smooth decreasing `a` on `[0,1]` with the values of the paper extends by constants to an `IsCutoff`, and conversely, so nothing is lost. Differences: `N = 0` is allowed (it follows from `N = 1`), and `L ≥ lam 1`.
* **`L ≥ lam 1` is necessary in some form.** For `L < lam 1`, `B_L = 1/V(M)`, and the right side tends to `0` at `x = y`.
* **Uniformity in the basis.** Since the system is complete and orthonormal, `{φ_i : lam_i = μ}` spans the whole eigenspace of `μ`. So `B_L = ∑_μ a(μ/L)Π_μ(x,y)` and `lam 1` depend only on `M`. The order `∀ a, ∀ N, ∃ C, ∀ basis, ∀ L` is therefore correct.
* **True.** `B_L` is the kernel of `a(-Δ/L)`, with `a` smooth and constant near `0` and `∞`. The heat kernel of a compact manifold has Gaussian upper bounds for times `≤ 1/λ₁`, and the volume of balls is comparable to `s^d` for `s ≤ diam M`. The known theorems on smooth spectral multipliers (or finite propagation speed for `cos(t√-Δ)`) give the bound for all `N`, uniformly for `L ≥ λ₁`. This is an argument from standard theory, not a proof that I checked in Lean.
* **Numerical check.** Supremum over `x, y` of `|B_L|(1+√L d)^{d+2}/L^{d/2}`, with the cut-off of M10: on the circle it is at most 76 at the values tried in `1 ≤ L ≤ 10⁵`, and 69.2 from `L = 10³` on. On `S²` the largest value found is 2024 (`L = 200`, at the antipode), and it is 169 to 172 for `10⁴ ≤ L ≤ 10⁵`. Bounded, as expected.
* **Not vacuous, not contradictory.** Bases exist for `d > 0`, `M ≠ ∅` (`exists_isLaplaceEigenbasis`). For `d = 0` or `M = ∅` there is no basis indexed by `ℕ` and the hypothesis holds trivially; the theorems have `0 < d` anyway.
* **Source.** I did not have the article of Sogge; a web search did not show the text of Lemma 2.1. What is confirmed is that the paper attributes (20) to it. Somebody with access should compare the lemma (operator of order 2, normalization of `λ`, range of `L`).

## 3. Definitions

* **`metricMatrix`.** The inner product is the one of the `RiemannianBundle` (checked by `rfl`), not the one of `EuclideanSpace`. `mfderiv` of `extChartAt.symm` is not junk on the target, which is open; `extChartAt '' s` is inside the target.
* **`IsRiemannianVolume`.** It is the Riemannian volume, with Lebesgue measure and the standard basis. `riemannianVolume (𝓡 d) M` satisfies it: proved. So the change of basis and the Haar normalization are right. Uniqueness is true (finitely many chart sources cover `M`).
* **Typeclasses.** `MetricSpace`, `CompactSpace`, `IsManifold (𝓡 d) ∞`, smooth `RiemannianBundle`, `IsRiemannianManifold`: compact, Hausdorff, without boundary, smooth, connected. No diamond: the only norm on the tangent spaces comes from the bundle, and `isContMDiffRiemannianBundle_one`, `isContinuousRiemannianBundle_of_smooth` are propositions.
* **`IsLaplaceEigenfunction`, `IsLaplaceEigenbasis`.** `laplaceBeltrami` is `div grad`, so the sign is right. Completeness is stated as "the orthogonal complement is zero", which is equivalent. `lam_one_pos` is the convention `0 = λ₀ < λ₁` of the paper.
* **`bernsteinKernel`.** `∑ᶠ` is a true sum because `{lam_i < L}` is finite.

## 4. Truth in the degenerate cases

* `M = ∅`: `theorem2` and `hausdorffMeasure_zeroSet_ge` have left side `0`; there is no eigenbasis.
* `f = 0`: `0/0 = 0` and `0^(2-1/d) = 0`, as `2 - 1/d ≥ 1`; left sides `0`.
* `f ≠ 0`, zero mean: `W₁ > 0` and `H^{d-1}(Z) > 0`, so no product `0·∞` appears in `theorem2`.
* `d = 1`: `μHE[0]`, exponent `1`; true. `(2 - 1 / d : ℝ)` uses the real `d`; `d - 1` is a natural subtraction and `0 < d`.
* `0 < L < lam 1`: treated correctly in M10.

## 5. Library names

All the lemmas named in M09 and M10 that I looked up exist, in modules that are compiled: `riemannianVolume_apply_eq_setLIntegral_of_subset`, `eq_riemannianVolume_iff`, `exists_lipschitzOnWith_extChartAt_symm_of_isCompact`, `lipschitzWith_of_norm_mfderiv_le`, `eventually_norm_mfderiv_extChartAt_lt`, `isOpen_extChartAt_preimage'`, `finite_setOf_le_of_orthonormal`, `ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq`, `exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`, `integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul`, `integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul`, `Real.smoothTransition.monotone`.

The compiled modules to import: `Riemannian/{Distance, MetricBridge, Laplacian}`, `Riemannian/VolumeDensity/{Basic, Measure, Volume, Support, Total}`, `Riemannian/DivergenceTheorem/Basic`, `Riemannian/Sobolev/{H1, Eigenspace, Eigenbasis}`, `DifferentialOperator/LaplaceType/Basic`, `MFDeriv/Constancy`, `Order/Northcott/Enumeration`, `MeasureTheory/Function/Lp/Indicator`.

Not compiled (no `.olean`), so they cannot be imported:
* `Riemannian/Harmonic`: `apply_eq_of_laplaceBeltrami_eq_zero` is `exists_eq_const`. Not needed, `const` in `rv3_c.lean` replaces it.
* `Riemannian/Sobolev/{Laplacian, Spectrum}`, `Riemannian/Distance/{Component, Length}`: related, not needed.

## 6. For NOTEBOOK.md

* Page 3, after Theorem 3: "the result holds for any elliptic operator with smooth coefficients". The proof uses that the constants are eigenfunctions with eigenvalue `0`, for (19) and for `∫f = 0`, and that the eigenfunctions are orthogonal. For `-Δ + q` with `q` not constant, `φ₀` is not constant and `f = ∑_{λ_k ≥ L} a_kφ_k` need not have mean zero, so `W₁(f⁺, f⁻)` is not defined. The remark needs a self-adjoint operator that annihilates the constants. Not in the notebook yet.
* Page 13: `φ₀ = 1` is a choice, the basis could have `φ₀ = -1`; the product `φ₀(x)∫φ₀` is `1` in both cases. Trivial.
* Page 15: the formula with the distribution function and the condition `N > d + 1` are correct.
* Items 6, 9, 12 and 13 of the notebook agree with what I found.
