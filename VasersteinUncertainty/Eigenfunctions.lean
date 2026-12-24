/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Manifold
public import VasersteinUncertainty.Duality
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenspace
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.Order.Northcott.Enumeration

/-!
# Theorem 3: linear combinations of eigenfunctions

The only result that is quoted and not proved is the estimate (20) of the kernel `B_L`, the
hypothesis `SoggeKernelEstimate`.

## Implementation notes

* `SoggeKernelEstimate` is used for one cut-off function and `N = d + 2`, and only for `L ≥ lam 1`.
  For `0 < L < lam 1` the bound at `lam 1` is applied.
* The signed plan of the proof of Theorem 3 is built in the private lemma
  `transportCost_le_lintegral_kernel`, for a measurable representative of `f`.
-/

public section

open MeasureTheory Set Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

namespace VasersteinUncertainty

/-- A cut-off function as in the proof of Theorem 3 exists. -/
theorem exists_isCutoff : ∃ a : ℝ → ℝ, IsCutoff a := by
  refine ⟨fun t ↦ Real.smoothTransition ((3 / 4 - t) * 2), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
  · exact fun s t hst ↦ Real.smoothTransition.monotone (by linarith)
  · exact fun t ht ↦ Real.smoothTransition.one_of_one_le (by linarith)
  · exact fun t ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The finite sum that defines the kernel `B_L`. -/
private theorem bernsteinKernel_eq_sum {M : Type*} (a : ℝ → ℝ) (φ : ℕ → M → ℝ) {lam : ℕ → ℝ} {L : ℝ}
    (hfin : {i | lam i < L}.Finite) (x y : M) :
    bernsteinKernel a φ lam L x y =
      ∑ i ∈ hfin.toFinset, a (lam i / L) * φ i x * φ i y :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

variable {d : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsRiemannianManifold (𝓡 d) M]

omit [IsRiemannianManifold (𝓡 d) M] in
/-- The Riemannian volume of a compact manifold is finite. -/
theorem IsRiemannianVolume.isFiniteMeasure {V : Measure M} (hV : IsRiemannianVolume d V) :
    IsFiniteMeasure V := by
  rw [hV.eq_riemannianVolume]
  infer_instance

omit [MeasurableSpace M] [BorelSpace M] in
/-- An eigenfunction with eigenvalue `0` is constant. -/
theorem IsLaplaceEigenfunction.exists_eq_const {φ : M → ℝ} (h : IsLaplaceEigenfunction d φ 0) :
    ∃ c : ℝ, ∀ x, φ x = c := by
  have := preconnectedSpace_of_isRiemannianManifold d M
  borelize M
  have hu : ContMDiff (𝓡 d) 𝓘(ℝ) 2 φ := h.contMDiff.of_le (by simp)
  have hΔ : ∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = 0 := fun x ↦ by
    simpa [laplacian_eq_laplaceBeltrami] using h.neg_laplaceBeltrami x
  have hcont : Continuous fun y ↦ ‖TauCeti.Manifold.mgradient (𝓡 d) φ y‖ ^ 2 :=
    TauCeti.Manifold.continuous_norm_sq_mgradient (hu.of_le one_le_two)
  have hint := TauCeti.Manifold.integral_mul_laplaceBeltrami (hu.of_le one_le_two)
    (HasCompactSupport.of_compactSpace φ) hu
  simp only [hΔ, mul_zero, integral_zero, real_inner_self_eq_norm_sq, zero_eq_neg] at hint
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun y ↦ sq_nonneg ‖TauCeti.Manifold.mgradient (𝓡 d) φ y‖)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  have hzero := (hcont.ae_eq_iff_eq _ continuous_zero).mp hae
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ hM.elim x⟩
  refine ⟨φ x₀, fun x ↦ (hu.mdifferentiable (by norm_num)).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ ?_) x x₀⟩
  exact TauCeti.mvfderiv_eq_zero_iff.mp (TauCeti.Manifold.mgradient_eq_zero_iff.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hzero z))))

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Only finitely many eigenvalues are below `L`, so the sum in the definition of `B_L` is
finite. -/
theorem IsLaplaceEigenbasis.finite_setOf_lt {V : Measure M}
    (hV : IsRiemannianVolume d V) {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam)
    (L : ℝ) : {i | lam i < L}.Finite := by
  obtain rfl := hV.eq_riemannianVolume
  let u : ℕ → C^∞⟮𝓡 d, M; ℝ⟯ := fun i ↦ ⟨φ i, (h.eigenfunction i).contMDiff⟩
  have hw : ∀ i, TauCeti.Manifold.SobolevH1.ofSmooth (u i) ∈
      TauCeti.Manifold.SobolevH1.weakEigenspace (𝓡 d) M (lam i) := fun i ↦ by
    refine TauCeti.Manifold.SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq ?_
    ext x
    have := (h.eigenfunction i).neg_laplaceBeltrami x
    rw [TauCeti.smoothLaplaceBeltrami_apply]
    change TauCeti.Manifold.laplaceBeltrami (𝓡 d) (φ i) x = -lam i * φ i x
    rw [laplacian_eq_laplaceBeltrami] at this
    linarith
  have hon : Orthonormal ℝ (TauCeti.Manifold.SobolevH1.toLp ∘
      fun i ↦ TauCeti.Manifold.SobolevH1.ofSmooth (u i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← h.orthonormal i j, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u i),
      TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u j)] with x hi hj
    simp only [Function.comp_apply, hi, hj, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  exact (TauCeti.Manifold.SobolevH1.finite_setOf_le_of_orthonormal hon hw L).subset
    fun i (hi : lam i < L) ↦ hi.le

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Eigenfunctions are integrable. -/
private theorem IsLaplaceEigenfunction.integrable {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (V : Measure M) [IsFiniteMeasure V] : Integrable φ V :=
  h.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- An orthonormal basis of eigenfunctions, ordered by the eigenvalue, exists. -/
theorem exists_isLaplaceEigenbasis (hd : 0 < d) [Nonempty M] {V : Measure M}
    (hV : IsRiemannianVolume d V) :
    ∃ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam := by
  obtain rfl := hV.eq_riemannianVolume
  set V := TauCeti.riemannianVolume (𝓡 d) M
  obtain ⟨s, b, μ, u, hb, hbu, hΔ, hμ0, hμfin⟩ :=
    TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul
      (I := 𝓡 d) (M := M)
  have : Infinite M := by
    obtain ⟨p⟩ := ‹Nonempty M›
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine ⟨fun hfin ↦ ?_⟩
    have hmem : (extChartAt (𝓡 d) p).target ∈ 𝓝 (extChartAt (𝓡 d) p p) :=
      (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
    refine infinite_of_mem_nhds _ hmem ?_
    rw [← (extChartAt (𝓡 d) p).image_source_eq_target]
    exact (toFinite _).image _
  have : Infinite s := by
    refine not_finite_iff_infinite.mp fun _ ↦ ?_
    have := Fintype.ofFinite s
    obtain ⟨U, hUinf, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint M
    exact TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint (𝕜 := ℝ) (E := ℝ) (p := 2)
      (μ := V) (s := U) (fun n ↦ (hUo n).measurableSet) (fun n ↦ measure_ne_top _ _)
      (fun n ↦ (hUo n).measure_ne_zero V (hUinf n).nonempty) hUd
      (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le μ hμfin
  have heig : ∀ x, IsLaplaceEigenfunction d (u x) (μ x) := fun x ↦ by
    refine ⟨(u x).contMDiff, fun y ↦ ?_⟩
    have := DFunLike.congr_fun (hΔ x) y
    rw [TauCeti.smoothLaplaceBeltrami_apply] at this
    rw [laplacian_eq_laplaceBeltrami, this]
    change -(-μ x * u x y) = μ x * u x y
    ring
  have hae : ∀ x : s, (x : Lp ℝ 2 V) =ᵐ[V] u x := fun x ↦ by
    have := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u x)
    rwa [hbu x] at this
  have hinner : ∀ (x : s) (g : M → ℝ) (hg : MemLp g 2 V),
      inner ℝ (b x) (hg.toLp g) = ∫ y, g y * u x y ∂V := fun x g hg ↦ by
    rw [hb, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae x, hg.coeFn_toLp] with y h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial]
  have huL : ∀ x, MemLp (u x) 2 V := fun x ↦
    (u x).contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  classical
  have horth : ∀ i j, ∫ y, u (e i) y * u (e j) y ∂V = if i = j then 1 else 0 := fun i j ↦ by
    have hbe : (huL (e i)).toLp _ = b (e i) := by
      rw [hb]
      exact Lp.ext ((huL (e i)).coeFn_toLp.trans (hae (e i)).symm)
    rw [← hinner (e j) _ (huL (e i)), hbe, orthonormal_iff_ite.mp b.orthonormal]
    simp only [e.injective.eq_iff, eq_comm]
  have hcomplete : ∀ g : M → ℝ, MemLp g 2 V → (∀ x, ∫ y, g y * u x y ∂V = 0) → g =ᵐ[V] 0 := by
    intro g hg h0
    have hzero : hg.toLp g = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext x
      rw [b.repr_apply_apply, hinner x g hg, h0 x]
      rfl
    exact hg.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero _ _ _)
  have h0 : ∃ x, μ x = 0 := by
    by_contra hne
    push Not at hne
    have h1 : (fun _ : M ↦ (1 : ℝ)) =ᵐ[V] 0 := by
      refine hcomplete _ (memLp_const 1) fun x ↦ ?_
      refine TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
        (I := 𝓡 d) (lam₁ := 0) (lam₂ := μ x) contMDiff_const
        (HasCompactSupport.of_compactSpace _) ((heig x).contMDiff.of_le (by simp))
        (fun y ↦ ?_) (fun y ↦ ?_) (hne x).symm
      · rw [TauCeti.Manifold.laplaceBeltrami_const]; ring
      · have := (heig x).neg_laplaceBeltrami y
        rw [laplacian_eq_laplaceBeltrami] at this
        linarith
    have : (ae V).NeBot := ae_neBot.mpr (NeZero.ne V)
    obtain ⟨_, hy⟩ := h1.exists
    exact one_ne_zero hy
  have hlam0 : μ (e 0) = 0 := by
    obtain ⟨x, hx⟩ := h0
    refine le_antisymm ?_ (hμ0 _)
    have := he (Nat.zero_le (e.symm x))
    simpa [hx] using this
  refine ⟨fun i ↦ u (e i), fun i ↦ μ (e i), ⟨fun i ↦ heig _, horth, fun g hg hg0 ↦ ?_, hlam0,
    ?_, he⟩⟩
  · refine hcomplete g hg fun x ↦ ?_
    simpa using hg0 (e.symm x)
  · refine lt_of_le_of_ne (hμ0 _) fun h1 ↦ ?_
    have hc : ∀ i, μ (e i) = 0 → ∃ c : ℝ, ∀ y, u (e i) y = c := fun i hi ↦
      IsLaplaceEigenfunction.exists_eq_const (d := d) (hi ▸ heig (e i))
    obtain ⟨c₀, hc₀⟩ := hc 0 hlam0
    obtain ⟨c₁, hc₁⟩ := hc 1 h1.symm
    have h00 := horth 0 0
    have h11 := horth 1 1
    have h01 := horth 0 1
    simp only [hc₀, hc₁, integral_const, smul_eq_mul, ite_true, zero_ne_one, ite_false]
      at h00 h11 h01
    have : (1 : ℝ) = 0 := by
      linear_combination (-(V.real univ * (c₁ * c₁))) * h00 - h11 +
        (V.real univ * (c₀ * c₁)) * h01
    exact one_ne_zero this

/-- The marginal of `B_L(x, y) dV(y)`: `∫ B_L(x, y) dV(y) = 1` if `L > 0`. -/
theorem integral_bernsteinKernel {V : Measure M} (hV : IsRiemannianVolume d V)
    {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam) {a : ℝ → ℝ} (ha : IsCutoff a)
    {L : ℝ} (hL : 0 < L) (x : M) : ∫ y, bernsteinKernel a φ lam L x y ∂V = 1 := by
  have := hV.isFiniteMeasure
  have h0 : IsLaplaceEigenfunction d (φ 0) 0 := h.lam_zero ▸ h.eigenfunction 0
  obtain ⟨c, hc⟩ := h0.exists_eq_const
  have h00 : V.real univ * (c * c) = 1 := by
    simpa [hc, integral_const, smul_eq_mul] using h.orthonormal 0 0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h00
  have hint : ∀ i, i ≠ 0 → ∫ y, φ i y ∂V = 0 := fun i hi ↦ by
    have := h.orthonormal i 0
    rw [ite_eq_right hi] at this
    simp only [hc, integral_mul_const] at this
    exact (mul_eq_zero.mp this).resolve_right hc0
  have hfin := h.finite_setOf_lt hV L
  simp only [bernsteinKernel_eq_sum a φ hfin]
  rw [integral_finsetSum _ fun i _ ↦
    ((h.eigenfunction i).integrable V).const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by rw [hint i hi, mul_zero])]
  · rw [h.lam_zero, zero_div, ha.eq_one 0 (by norm_num), hc x]
    simp only [hc, integral_const, smul_eq_mul]
    linear_combination h00
  · intro h'
    exact absurd (hfin.mem_toFinset.mpr (show lam 0 < L by rw [h.lam_zero]; exact hL)) h'

/-- The estimate (21): `∫ L^{d/2} / (1 + √L d(x, y))^{N-1} dV(y) ≤ C` for `N = d + 2`, uniformly in
`L > 0` and `x`. -/
theorem exists_lintegral_kernel_le (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V) :
    ∃ C : ℝ≥0, ∀ L : ℝ, 0 < L → ∀ x : M,
      ∫⁻ y, ENNReal.ofReal (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) ∂V ≤ C := by
  obtain ⟨N, ⟨A⟩⟩ := exists_boxAtlas hd hV
  obtain ⟨C, hC⟩ := A.exists_measure_closedBall_le
  refine ⟨C * (d + 1), fun L hL x ↦ ?_⟩
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL
  set G : M → ℝ := fun y ↦ ((1 + √L * dist x y) ^ (d + 1))⁻¹
  have hbase : ∀ y, 1 ≤ 1 + √L * dist x y := fun y ↦
    le_add_of_nonneg_right (mul_nonneg hsL.le dist_nonneg)
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦
    inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hbase y)) _)
  have hG1 : ∀ y, G y ≤ 1 := fun y ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (hbase y))
  have hGm : Measurable G := by fun_prop
  set r : ℝ := -((d : ℝ) / (d + 1)) with hr
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hr1 : -1 < r := by
    rw [hr, neg_lt_neg_iff, div_lt_one hd1]
    exact lt_add_one _
  set K : ℝ≥0∞ := C * ENNReal.ofReal ((√L ^ d)⁻¹) with hK
  have hlevel : ∀ t ∈ Ioi (0 : ℝ),
      V {y | t < G y} ≤ (Ioo (0 : ℝ) 1).indicator (fun t ↦ K * ENNReal.ofReal (t ^ r)) t := by
    intro t (ht : 0 < t)
    by_cases ht1 : t < 1
    swap
    · have : {y | t < G y} = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ ht1 (lt_of_lt_of_le hy (hG1 y))
      simp [this]
    rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, ht1⟩)]
    set q : ℝ := t ^ (-((d : ℝ) + 1)⁻¹) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg ht.le _
    have hqpow : q ^ (d + 1) = t⁻¹ := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, Nat.cast_add_one, neg_mul,
        inv_mul_cancel₀ hd1.ne', Real.rpow_neg_one]
    have hsub : {y | t < G y} ⊆ Metric.closedBall x (q / √L) := by
      intro y (hy : t < G y)
      rw [Metric.mem_closedBall, dist_comm, le_div_iff₀ hsL, mul_comm]
      have h1 : (1 + √L * dist x y) ^ (d + 1) < q ^ (d + 1) := by
        rw [hqpow]
        exact (lt_inv_comm₀ ht (pow_pos (zero_lt_one.trans_le (hbase y)) _)).mp hy
      have h2 := lt_of_pow_lt_pow_left₀ _ hq0 h1
      linarith
    refine (measure_mono hsub).trans ((hC x _ (div_nonneg hq0 hsL.le)).trans ?_)
    have hqd : q ^ d = t ^ r := by
      rw [hq, hr, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, neg_mul, inv_mul_eq_div]
    rw [hK, mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_pow, hqd, div_eq_inv_mul]
  have hI : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (d + 1) := by
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hr1), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    have : r + 1 = ((d : ℝ) + 1)⁻¹ := by
      rw [hr]
      field_simp
      ring
    rw [this, one_div, inv_inv]
  have hGint : ∫⁻ y, ENNReal.ofReal (G y) ∂V ≤ K * ENNReal.ofReal (d + 1) := by
    rw [lintegral_eq_lintegral_meas_lt V (.of_forall hG0) hGm.aemeasurable]
    refine (setLIntegral_mono' measurableSet_Ioi hlevel).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop), hI]
  have hLd : L ^ ((d : ℝ) / 2) = √L ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le, one_div_mul_eq_div]
  have heq : ∀ y, ENNReal.ofReal (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) =
      ENNReal.ofReal (√L ^ d) * ENNReal.ofReal (G y) := fun y ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), hLd, div_eq_mul_inv]
  simp only [heq]
  rw [lintegral_const_mul _ hGm.ennreal_ofReal]
  refine (mul_le_mul_right hGint _).trans (le_of_eq ?_)
  have h1 : ENNReal.ofReal (√L ^ d) * ENNReal.ofReal ((√L ^ d)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal (d + 1) = ((d + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  rw [hK, h2, ENNReal.coe_mul]
  calc _ = (ENNReal.ofReal (√L ^ d) * ENNReal.ofReal ((√L ^ d)⁻¹)) *
        ((C : ℝ≥0∞) * ((d + 1 : ℝ≥0) : ℝ≥0∞)) := by ring
    _ = _ := by rw [h1, one_mul]

/-- The signed plan `B_L(x, y) f(x) dV(x) dV(y) + σ` of the proof of Theorem 3, where `σ` is the
plan `f⁻ dV` carried by the diagonal. -/
private theorem transportCost_le_lintegral_kernel {V : Measure M} (hV : IsRiemannianVolume d V)
    {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam) {a : ℝ → ℝ} (ha : IsCutoff a)
    {L : ℝ} (hL : 0 < L) {f : M → ℝ} (hfm : Measurable f) (hf : Integrable f V)
    (horth : ∀ i, lam i < L → ∫ x, f x * φ i x ∂V = 0) :
    transportCost V f ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y * |bernsteinKernel a φ lam L x y * f x|) ∂V ∂V := by
  have := hV.isFiniteMeasure
  have := isFiniteMeasure_posMeasure hf
  have := isFiniteMeasure_negMeasure hf
  have hfin := h.finite_setOf_lt hV L
  set B : M → M → ℝ := bernsteinKernel a φ lam L with hBdef
  have hφc : ∀ i, Continuous (φ i) := fun i ↦ (h.eigenfunction i).contMDiff.continuous
  have hBc : Continuous fun z : M × M ↦ B z.1 z.2 := by
    simp only [hBdef, bernsteinKernel_eq_sum a φ hfin]
    fun_prop
  set F : M × M → ℝ := fun z ↦ B z.1 z.2 * f z.1 with hFdef
  have hFm : Measurable F := hBc.measurable.mul (hfm.comp measurable_fst)
  have hF : Integrable F (V.prod V) := by
    obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hBc.continuousOn
    exact (hf.comp_fst V).bdd_mul hBc.aestronglyMeasurable
      (.of_forall fun z ↦ hc z (mem_univ _))
  have hF' : Integrable (fun z ↦ -F z) (V.prod V) := hF.neg
  set δ : M → M × M := fun x ↦ (x, x) with hδdef
  have hδ : Measurable δ := measurable_id.prodMk measurable_id
  set σ : Measure (M × M) := (negMeasure V f).map δ with hσ
  set P₀ := (V.prod V).withDensity fun z ↦ ENNReal.ofReal (F z) with hP₀
  set N := (V.prod V).withDensity fun z ↦ ENNReal.ofReal (-F z) with hN
  have : IsFiniteMeasure P₀ := isFiniteMeasure_withDensity_ofReal hF.2
  have : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hF'.2
  -- The two marginals.
  have hsplit : ∀ s : Set (M × M), MeasurableSet s →
      (P₀ s).toReal - (N s).toReal = ∫ z in s, F z ∂(V.prod V) := fun s hs ↦ by
    rw [hP₀, hN, withDensity_apply _ hs, withDensity_apply _ hs,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF.integrableOn]
  have hsplit' : ∀ t : Set M, MeasurableSet t →
      (posMeasure V f t).toReal - (negMeasure V f t).toReal = ∫ x in t, f x ∂V := fun t ht ↦ by
    rw [posMeasure, negMeasure, withDensity_apply _ ht, withDensity_apply _ ht,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.integrableOn]
  have hmarg₁ : ∀ t : Set M, MeasurableSet t →
      ∫ z in t ×ˢ univ, F z ∂(V.prod V) = ∫ x in t, f x ∂V := fun t _ ↦ by
    rw [setIntegral_prod _ hF.integrableOn]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hFdef, setIntegral_univ, integral_mul_const]
    rw [hBdef, integral_bernsteinKernel hV h ha hL, one_mul]
  have hmarg₂ : ∀ t : Set M, MeasurableSet t →
      ∫ z in univ ×ˢ t, F z ∂(V.prod V) = 0 := fun t _ ↦ by
    have hFt : Integrable F (V.prod (V.restrict t)) := by
      have := hF.integrableOn (s := univ ×ˢ t)
      rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at this
    rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hFt]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    have hterm : ∀ i ∈ hfin.toFinset,
        Integrable (fun x ↦ a (lam i / L) * φ i y * (f x * φ i x)) V := fun i _ ↦ by
      obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (hφc i).continuousOn
      exact (hf.mul_bdd (hφc i).aestronglyMeasurable
        (.of_forall fun x ↦ hc x (mem_univ _))).const_mul _
    have hFy : ∀ x, F (x, y) = ∑ i ∈ hfin.toFinset, a (lam i / L) * φ i y * (f x * φ i x) := by
      intro x
      simp only [hFdef, hBdef, bernsteinKernel_eq_sum a φ hfin, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hFy, Pi.zero_apply]
    rw [integral_finsetSum _ hterm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_const_mul, horth i (hfin.mem_toFinset.mp hi), mul_zero]
  have hmap : ∀ (p : M × M → M), Measurable p → (∀ x, p (δ x) = x) →
      σ.map p = negMeasure V f := fun p hp hpδ ↦ by
    rw [hσ, Measure.map_map hp hδ, show p ∘ δ = id from funext hpδ, Measure.map_id]
  have h₁ : (P₀ + σ).map Prod.fst = posMeasure V f + N.map Prod.fst := by
    rw [Measure.map_add _ _ measurable_fst, hmap _ measurable_fst fun _ ↦ rfl]
    ext t ht
    rw [add_apply, add_apply, Measure.map_apply measurable_fst ht,
      Measure.map_apply measurable_fst ht,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    have e1 := hsplit _ (measurable_fst ht)
    have e2 := hsplit' t ht
    have e3 := hmarg₁ t ht
    rw [show t ×ˢ (univ : Set M) = Prod.fst ⁻¹' t from prod_univ] at e3
    linarith
  have h₂ : (P₀ + σ).map Prod.snd = negMeasure V f + N.map Prod.snd := by
    rw [Measure.map_add _ _ measurable_snd, hmap _ measurable_snd fun _ ↦ rfl]
    ext t ht
    rw [add_apply, add_apply, Measure.map_apply measurable_snd ht,
      Measure.map_apply measurable_snd ht,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    have e1 := hsplit _ (measurable_snd ht)
    have e3 := hmarg₂ t ht
    rw [show (univ : Set M) ×ˢ t = Prod.snd ⁻¹' t from univ_prod] at e3
    linarith
  have hρ := isSignedCoupling_sub h₁ h₂
  refine (vaserstein_le_lintegral_totalVariation hρ).trans ?_
  refine (lintegral_mono' (totalVariation_toSignedMeasure_sub_le _ _) le_rfl).trans ?_
  have hed : Measurable fun z : M × M ↦ edist z.1 z.2 := continuous_edist.measurable
  have hdiag : ∫⁻ z, edist z.1 z.2 ∂σ = 0 := by
    rw [hσ, lintegral_map hed hδ]
    simp [hδdef]
  rw [lintegral_add_measure, lintegral_add_measure, hdiag, add_zero, hP₀, hN,
    lintegral_withDensity_eq_lintegral_mul _ hFm.ennreal_ofReal hed,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun z ↦ ENNReal.ofReal (-F z) from hFm.neg.ennreal_ofReal) hed,
    ← lintegral_add_left (hFm.ennreal_ofReal.mul hed)]
  have hsum : ∀ z : M × M, ENNReal.ofReal (F z) * edist z.1 z.2 +
      ENNReal.ofReal (-F z) * edist z.1 z.2 = ENNReal.ofReal (dist z.1 z.2 * |F z|) := fun z ↦ by
    rw [← add_mul, edist_dist, mul_comm, ENNReal.ofReal_mul dist_nonneg]
    congr 1
    rcases le_total 0 (F z) with hz | hz
    · rw [abs_of_nonneg hz, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hz), add_zero]
    · rw [abs_of_nonpos hz, ENNReal.ofReal_of_nonpos hz, zero_add]
  simp only [Pi.mul_apply, hsum]
  rw [lintegral_prod]
  exact (continuous_dist.measurable.mul (continuous_abs.measurable.comp hFm)).ennreal_ofReal
    |>.aemeasurable

/-- Theorem 3 for every `f ∈ L¹` that is orthogonal to the eigenfunctions with eigenvalue
below `L`. -/
theorem vaserstein_le_of_orthogonal (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V)
    (hS : SoggeKernelEstimate d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam →
      ∀ L : ℝ, 0 < L → ∀ f : M → ℝ, Integrable f V →
      (∀ i, lam i < L → ∫ x, f x * φ i x ∂V = 0) →
      transportCost V f ≤
        ENNReal.ofReal (C / √L * ∫ x, |f x| ∂V) := by
  have := hV.isFiniteMeasure
  obtain ⟨a, ha⟩ := exists_isCutoff
  obtain ⟨C₂₀, h20⟩ := hS a ha (d + 2)
  obtain ⟨C₂₁, h21⟩ := exists_lintegral_kernel_le hd hV
  set C₀ : ℝ := max C₂₀ 0
  refine ⟨max (C₀ * C₂₁) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun φ lam h L hL f hf horth ↦ ?_⟩
  set C := max (C₀ * C₂₁) 1
  have hC0 : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  -- The case `L ≥ lam₁`, for a measurable function.
  have main : ∀ L : ℝ, lam 1 ≤ L → ∀ g : M → ℝ, Measurable g → Integrable g V →
      (∀ i, lam i < L → ∫ x, g x * φ i x ∂V = 0) →
      transportCost V g ≤ ENNReal.ofReal (C / √L * ∫ x, |g x| ∂V) := by
    intro L hL1 g hgm hg hg0
    have hL : 0 < L := h.lam_one_pos.trans_le hL1
    have hsL : 0 < √L := Real.sqrt_pos.mpr hL
    refine (transportCost_le_lintegral_kernel hV h ha hL hgm hg hg0).trans ?_
    have hptw : ∀ x y : M, dist x y * |bernsteinKernel a φ lam L x y| ≤
        C₀ / √L * (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) := by
      intro x y
      set D := 1 + √L * dist x y with hD
      have hD0 : 0 < D := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hsL.le dist_nonneg)
      have hLp : 0 ≤ L ^ ((d : ℝ) / 2) := Real.rpow_nonneg hL.le _
      have h1 : |bernsteinKernel a φ lam L x y| ≤ C₀ * L ^ ((d : ℝ) / 2) / D ^ (d + 2) :=
        (h20 φ lam h L hL1 x y).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hLp) (pow_nonneg hD0.le _))
      have h2 : dist x y ≤ D / √L := by
        rw [le_div_iff₀ hsL, hD]
        linarith
      refine (mul_le_mul h2 h1 (abs_nonneg _) (div_nonneg hD0.le hsL.le)).trans_eq ?_
      rw [pow_succ D (d + 1)]
      field_simp
    have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (dist x y * |bernsteinKernel a φ lam L x y * g x|) ∂V
        ≤ ENNReal.ofReal (C₀ / √L * C₂₁) * ENNReal.ofReal |g x| := by
      intro x
      have hcst : 0 ≤ C₀ / √L := div_nonneg (le_max_right _ _) hsL.le
      calc _ ≤ ∫⁻ y, ENNReal.ofReal (C₀ / √L) * ENNReal.ofReal |g x| *
            ENNReal.ofReal (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) ∂V := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul hcst, ← ENNReal.ofReal_mul (by positivity), abs_mul,
              ← mul_assoc]
            refine ENNReal.ofReal_le_ofReal ?_
            refine (mul_le_mul_of_nonneg_right (hptw x y) (abs_nonneg _)).trans_eq ?_
            ring
        _ ≤ ENNReal.ofReal (C₀ / √L) * ENNReal.ofReal |g x| * C₂₁ := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp))]
            exact mul_le_mul_right (h21 L hL x) _
        _ = _ := by
            rw [ENNReal.ofReal_mul hcst, ENNReal.ofReal_coe_nnreal]
            ring
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_const_mul' _ _ (by simp),
      ← ofReal_integral_eq_lintegral_ofReal hg.abs (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (show 0 ≤ C₀ / √L * C₂₁ from
        mul_nonneg (div_nonneg (le_max_right _ _) hsL.le) C₂₁.coe_nonneg)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun _ ↦ abs_nonneg _))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hsL.le
  -- A measurable representative.
  obtain ⟨g, hgm, hfg⟩ := hf.aemeasurable
  have hg : Integrable g V := hf.congr hfg
  have hcost : transportCost V f = transportCost V g := by
    have hp : posMeasure V f = posMeasure V g :=
      withDensity_congr_ae (hfg.mono fun x hx ↦ by simp [hx])
    have hn : negMeasure V f = negMeasure V g :=
      withDensity_congr_ae (hfg.mono fun x hx ↦ by simp [hx])
    rw [transportCost, transportCost, hp, hn]
  have habs : ∫ x, |f x| ∂V = ∫ x, |g x| ∂V :=
    integral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])
  have hg0 : ∀ i, lam i < L → ∫ x, g x * φ i x ∂V = 0 := fun i hi ↦ by
    rw [← horth i hi]
    exact integral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])
  rw [hcost, habs]
  rcases le_or_gt (lam 1) L with hL1 | hL1
  · exact main L hL1 g hgm hg hg0
  refine (main (lam 1) le_rfl g hgm hg fun i hi ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hi0 : i = 0 := by
      by_contra hne
      exact hi.not_ge (h.monotone (Nat.one_le_iff_ne_zero.mpr hne))
    subst hi0
    exact hg0 0 (by rw [h.lam_zero]; exact hL)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC0 (Real.sqrt_pos.mpr hL) (Real.sqrt_le_sqrt hL1.le))
      (integral_nonneg fun _ ↦ abs_nonneg _)

/-- **Theorem 3.** Let `φ₀, φ₁, …` be an orthonormal basis of `L²(M)` of eigenfunctions,
`-Δφ_i = lam_i φ_i`, `0 = lam₀ < lam₁ ≤ ⋯`, and let `f = ∑_{lam_k ≥ L} a_k φ_k ∈ L²(M)`, `L > 0`.
Then `W₁(f⁺, f⁻) ≤ (C / √L) ‖f‖₁`, where `C` depends only on `M`. The convergence of
the series in `L²` includes that `f ∈ L²(M)`. The hypothesis
`SoggeKernelEstimate` is the estimate (20), quoted from Sogge. -/
theorem theorem3 (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V)
    (hS : SoggeKernelEstimate d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam →
      ∀ L : ℝ, 0 < L → ∀ (f : M → ℝ) (a : ℕ → ℝ), (∀ k, lam k < L → a k = 0) →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ f x - ∑ k ∈ Finset.range n, a k * φ k x) 2 V) atTop
        (𝓝 0) →
      transportCost V f ≤
        ENNReal.ofReal (C / √L * ∫ x, |f x| ∂V) := by
  have := hV.isFiniteMeasure
  obtain ⟨C, hC, hmain⟩ := vaserstein_le_of_orthogonal hd hV hS
  refine ⟨C, hC, fun φ lam h L hL f a ha hlim ↦ ?_⟩
  set S : ℕ → M → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, a k * φ k x with hSdef
  have hφ : ∀ k, MemLp (φ k) 2 V := fun k ↦
    (h.eigenfunction k).contMDiff.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS2 : ∀ n, MemLp (S n) 2 V := fun n ↦
    memLp_finsetSum _ fun k _ ↦ (hφ k).const_mul _
  have hf : MemLp f 2 V := by
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
    have h1 : MemLp (fun x ↦ f x - S n x) 2 V :=
      (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (hn.trans ENNReal.one_lt_top)
    have h2 := h1.add (hS2 n)
    have h3 : ((fun x ↦ f x - S n x) + S n) = f := by
      ext x
      simp
    rwa [h3] at h2
  refine hmain φ lam h L hL f (hf.integrable one_le_two) fun i hi ↦ ?_
  have hinner : ∀ g : M → ℝ, ∀ hg : MemLp g 2 V,
      inner ℝ ((hφ i).toLp _) (hg.toLp g) = ∫ x, g x * φ i x ∂V := fun g hg ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ i).coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial]
  have hconv : Tendsto (fun n ↦ (hS2 n).toLp (S n)) atTop (𝓝 (hf.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS2 f hf]
    refine hlim.congr fun n ↦ ?_
    rw [eLpNorm_sub_comm]
    rfl
  have hlim' := (tendsto_const_nhds (x := (hφ i).toLp _)).inner (𝕜 := ℝ) hconv
  simp only [hinner] at hlim'
  refine tendsto_nhds_unique hlim' (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop i] with n hn
  have hterm : ∀ k, ∫ x, a k * φ k x * φ i x ∂V = if k = i then a k else 0 := fun k ↦ by
    simp only [mul_assoc]
    rw [integral_const_mul, h.orthonormal k i, mul_ite, mul_one, mul_zero]
  simp only [hSdef, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [hterm, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left hn, ha i hi]
  · exact fun k _ ↦ Continuous.integrable_of_hasCompactSupport
      ((continuous_const.mul (h.eigenfunction k).contMDiff.continuous).mul
        (h.eigenfunction i).contMDiff.continuous) (HasCompactSupport.of_compactSpace _)

/-- **The consequence of Theorems 2 and 3**: if `-Δφ = L φ` with `L > 0`, then
`H^{d-1}(Z(φ)) ≥ c √L (‖φ‖₁ / ‖φ‖_∞)^{2 - 1/d}`. -/
theorem hausdorffMeasure_zeroSet_ge (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V)
    (hS : SoggeKernelEstimate d V) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℝ) (φ : C(M, ℝ)), 0 < L → IsLaplaceEigenfunction d φ L →
      ENNReal.ofReal (c * √L * ((∫ x, |φ x| ∂V) / ‖φ‖) ^ (2 - 1 / d : ℝ)) ≤
        μHE[d - 1] (zeroSet φ) := by
  have := hV.isFiniteMeasure
  obtain ⟨C₂, hC₂, h2⟩ := theorem2 hd hV
  obtain ⟨C₃, hC₃, h3⟩ := vaserstein_le_of_orthogonal hd hV hS
  refine ⟨C₂ / C₃, div_pos hC₂ hC₃, fun L φ hL hφ ↦ ?_⟩
  have hexp : (0 : ℝ) < 2 - 1 / d := by
    have : 1 / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hd)]
      exact_mod_cast hd
    linarith
  by_cases hφ0 : φ = 0
  · subst hφ0
    rw [one_div] at hexp ⊢
    simp [Real.zero_rpow hexp.ne']
  have : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    exact hφ0 (ContinuousMap.ext fun x ↦ hM.elim x)
  obtain ⟨ψ, lam, h⟩ := exists_isLaplaceEigenbasis hd hV
  have heq : ∀ (χ : M → ℝ) (μ : ℝ), IsLaplaceEigenfunction d χ μ →
      ∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 d) χ x = -μ * χ x := fun χ μ hχ x ↦ by
    have := hχ.neg_laplaceBeltrami x
    rw [laplacian_eq_laplaceBeltrami] at this
    linarith
  have horth : ∀ i, lam i ≠ L → ∫ x, φ x * ψ i x ∂V = 0 := fun i hi ↦ by
    have hVr := hV.eq_riemannianVolume
    rw [hVr]
    exact TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
      (I := 𝓡 d) (lam₁ := L) (lam₂ := lam i) (hφ.contMDiff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) ((h.eigenfunction i).contMDiff.of_le (by simp))
      (heq _ _ hφ) (heq _ _ (h.eigenfunction i)) hi.symm
  have hint : Integrable φ V :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : ∫ x, φ x ∂V = 0 := by
    have h0 : IsLaplaceEigenfunction d (ψ 0) 0 := h.lam_zero ▸ h.eigenfunction 0
    obtain ⟨c, hc⟩ := h0.exists_eq_const
    have hc0 : c ≠ 0 := by
      rintro rfl
      simpa [hc] using h.orthonormal 0 0
    have := horth 0 (by rw [h.lam_zero]; exact hL.ne)
    simp only [hc, integral_mul_const] at this
    exact (mul_eq_zero.mp this).resolve_right hc0
  set m := ∫ x, |φ x| ∂V with hm
  have hm0 : 0 < m := by
    have : V.IsOpenPosMeasure := by
      rw [hV.eq_riemannianVolume]
      infer_instance
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hφ0 (ContinuousMap.ext hc)
    exact φ.continuous.abs.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ abs_nonneg _) (abs_ne_zero.mpr hx)
  have hn0 : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have hW := h3 ψ lam h L hL φ hint fun i hi ↦ horth i hi.ne
  have hT := h2 φ hzero
  rw [← hm] at hW hT
  set R : ℝ := (‖φ‖ / m) ^ (2 - 1 / d : ℝ) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos (div_pos hn0 hm0) _
  have hinv : (m / ‖φ‖) ^ (2 - 1 / d : ℝ) = R⁻¹ := by
    rw [hR, ← Real.inv_rpow (div_pos hn0 hm0).le, inv_div]
  rw [hinv]
  have key := hT.trans (mul_le_mul_left (mul_le_mul_left hW _) _)
  rcases eq_or_ne (μHE[d - 1] (zeroSet φ)) ∞ with htop | htop
  · rw [htop]
    exact le_top
  obtain ⟨H, hH0, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ μHE[d - 1] (zeroSet φ) = ENNReal.ofReal H :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL
  have hA : 0 ≤ C₃ / √L * m := by positivity
  rw [hH, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hH0),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA hH0) hR0.le)] at key
  rw [hH]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : C₂ * √L ≤ C₃ * H * R := by
    refine le_of_mul_le_mul_right ?_ (div_pos hm0 hsL)
    calc C₂ * √L * (m / √L) = C₂ * m := by field_simp
      _ ≤ C₃ / √L * m * H * R := key
      _ = C₃ * H * R * (m / √L) := by ring
  rw [← div_eq_mul_inv, div_le_iff₀ hR0, div_mul_eq_mul_div, div_le_iff₀ hC₃]
  linarith

end VasersteinUncertainty
