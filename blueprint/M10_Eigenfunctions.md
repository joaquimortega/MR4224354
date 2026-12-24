# M10: Theorem 3 (`Eigenfunctions`)
* `exists_isCutoff`: `a(t) = Real.smoothTransition((3/4-t)·2)`: `1` for `t ≤ 1/4`, `0` for `t ≥ 3/4`; decreasing (`Real.smoothTransition` is monotone).
* `IsRiemannianVolume.isFiniteMeasure`: `V = riemannianVolume`, locally finite on a compact space.
* `IsLaplaceEigenfunction.exists_eq_const`: proved in the review rv3.
* `finite_setOf_lt`: `V = riemannianVolume`; `TauCeti.Manifold.SobolevH1.finite_setOf_le_of_orthonormal` with `u_i = ofSmooth φ_i`, weak eigenfunctions by `ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq` (`Sobolev/Eigenspace`), orthonormal in `L²`.
* `exists_isLaplaceEigenbasis`: `exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`: a Hilbert basis `(b_x)_{x∈s}` of smooth functions `u_x`, `-Δu_x = μ_xu_x`, `μ_x ≥ 0`, `{μ_x ≤ C}` finite. (1) `s` is infinite: `L²(V)` is infinite dimensional, as `d > 0`, `M ≠ ∅` (`exists_seq_infinite_isOpen_pairwise_disjoint` and `TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint`; `TauCeti.isOpenPosMeasure_riemannianVolume`). (2) Order `s` by `μ_x`, ties by any linear order: every initial segment is finite, so the order is that of `ℕ`
  (`TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le`). (3) `lam₀ = 0`: the constant `1` is an eigenfunction with eigenvalue `0`; if all `μ_x ≠ 0` it is orthogonal to all `u_x`, so `0`. (4) `lam₁ > 0`: two eigenfunctions with eigenvalue `0` are constant, and two constants of norm `1` are not orthogonal. (5) `complete` from `HilbertBasis`.
* `integral_bernsteinKernel` (19): `φ₀ = c` constant, `c²V(M) = 1`, `∫φ_i = c^{-1}∫φ_iφ₀ = 0` for `i ≥ 1`. The sum is finite (`finsum_mem` on the finite set) and `a(0) = 1`: `∫B_L(x,y)dV(y) = a(0)φ₀(x)∫φ₀ = c²V(M) = 1`. `V(M) = 1` is not needed.
* `exists_lintegral_kernel_le` (21): let `G(y) = (1+√L d(x,y))^{-(d+1)} ≤ 1`. Layer cake: `∫G = ∫₀^1V{G > t}dt`, `{G > t} ⊆ B(x,t^{-1/(d+1)}/√L)`, of volume `≤ C L^{-d/2}t^{-d/(d+1)}` (`exists_measure_closedBall_le` for the atlas of M09). `∫₀^1t^{-d/(d+1)}dt = d+1`. So the integral is `≤ (d+1)C`. (The paper uses the variable `s`, `t = (1+√Ls)^{-(d+1)}`; it is the same computation.)

* `vaserstein_le_of_orthogonal`. Fix a cut-off `a`, `C₂₀` from (20) with `N = d+2`, `C₂₁` from (21). `f` is only a.e. measurable: replace it by a measurable representative; `posMeasure`, `negMeasure` and the integrals do not change (`withDensity_congr_ae`). *First let `L ≥ lam₁`.* Let `B = B_L`, continuous on `M×M`, symmetric. Put
  `P = (B(x,y)f(x))⁺dV(x)dV(y) + σ`, `N = (B(x,y)f(x))⁻dV(x)dV(y)`, `σ` = image of `f⁻dV` by `x ↦ (x,x)`. All finite: `B` is bounded and `f ∈ L¹`. `ρ_L = P-N`.
  Marginals (`isSignedCoupling_sub`): on a measurable set `A`, `∬1_A(x)B(x,y)f(x) = ∫_Af` by (19), so the first marginal is `f+f⁻ = f⁺`; `∬1_A(y)B(x,y)f(x) = ∑a(lam_i/L)(∫_Aφ_i)(∫fφ_i) = 0`, so the second one is `f⁻`.
  By `vaserstein_le_lintegral_totalVariation` and `totalVariation_toSignedMeasure_sub_le`: `W₁ ≤ ∬d(x,y)|B(x,y)||f(x)|dVdV` (`σ` lives on the diagonal)
  `≤ ∫|f(x)|∫C₂₀L^{d/2}d(x,y)/(1+√Ld(x,y))^{d+2}dV(y)dV(x) ≤ (C₂₀/√L)C₂₁‖f‖₁`, since `√Ld ≤ 1+√Ld`. `B` depends on `f` only through `L`.
  *If `0 < L < lam₁`*: `lam_i < lam₁` only for `i = 0`, so `f` is also orthogonal to the `φ_i` with `lam_i < lam₁`: `W₁ ≤ (C/√lam₁)‖f‖₁ ≤ (C/√L)‖f‖₁`. `C = max(C₂₀C₂₁,1)`, independent of the basis.
* `theorem3`: `f ∈ L²` follows from the convergence:
```lean
theorem memLp_red {X : Type*} [MeasurableSpace X] {V : Measure X} {f : X → ℝ} {S : ℕ → X → ℝ}
    (hS : ∀ n, MemLp (S n) 2 V)
    (h : Tendsto (fun n ↦ eLpNorm (fun x ↦ f x - S n x) 2 V) atTop (𝓝 0)) : MemLp f 2 V := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by simp))).exists
  have h1 : MemLp (fun x ↦ f x - S n x) 2 V :=
    (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (hn.trans ENNReal.one_lt_top)
  have h2 := h1.add (hS n)
  have h3 : ((fun x ↦ f x - S n x) + S n) = f := by ext x; simp
  rwa [h3] at h2
```
  so `f ∈ L¹`. `f` is the limit in `L²` of `∑_{k<n}a_kφ_k`; for `lam_i < L`, `∫φ_i∑_{k<n}a_kφ_k = a_i = 0` for `n > i`; the scalar product is continuous (Hölder), so `∫fφ_i = 0`.
* `hausdorffMeasure_zeroSet_ge`: `M = ∅` or `φ = 0`: the left side is `0`. Take a basis (`exists_isLaplaceEigenbasis`). `φ` is orthogonal to `φ_i` if `lam_i ≠ L` (`integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul`). So `W₁(φ⁺,φ⁻) ≤ (C₃/√L)‖φ‖₁`; `∫φ = 0`. With Theorem 2: `C₂‖φ‖₁ ≤ (C₃/√L)‖φ‖₁H(Z)(‖φ‖_∞/‖φ‖₁)^{2-1/d}`; divide by `‖φ‖₁ > 0`. `c = C₂/C₃`.

## Implementation notes

* The signed plan is built for any integrable density `F` on `M × M` with marginals `f dV` and `0` (`transportCost_le_lintegral_of_marginals`, `map_withDensity_add_diagonal`); `F(x, y) = B_L(x, y) f(x)`.
* (21): the layer cake computation is done for any measure whose balls satisfy `V(B(x, s)) ≤ C s^d` (`lintegral_inv_one_add_mul_dist_pow_le`).
* `vaserstein_le_of_orthogonal`: the case `L ≥ lam₁` is `transportCost_le_of_lam_one_le`; `C₂₀` is replaced by `max C₂₀ 0`.
* `theorem3`: the lemma `memLp_red` above is `memLp_of_tendsto_eLpNorm_sub`.
* The Laplacian of the project is turned into the one of Tau Ceti with `laplacian_eq_laplaceBeltrami` (`IsLaplaceEigenfunction.laplaceBeltrami_eq`).
* The facts on eigenfunctions and the existence of the basis are in the module `Eigenbasis`. The hypothesis `SoggeKernelEstimate` of this document, the estimate (20), is now a theorem, see M12.
