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
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.Order.Northcott.Enumeration

/-!
# Theorem 3: linear combinations of eigenfunctions

This file proves Theorem 3 of T. Carroll, X. Massaneda and J. Ortega-Cerdà, *An enhanced
uncertainty principle for the Vaserstein distance* (`theorem3`), and the lower bound for the size
of nodal sets that follows from Theorems 2 and 3 (`hausdorffMeasure_zeroSet_ge`). It also proves
that the eigenbasis of the statements exists (`exists_isLaplaceEigenbasis`).

The only result that is quoted and not proved is the estimate (20) of the kernel `B_L`, the
hypothesis `SoggeKernelEstimate`. It is used for one cut-off function and `N = d + 2`, and only
for `L ≥ lam 1`, see item 1.9 of `NOTEBOOK.md`; for `0 < L < lam 1` the bound at `lam 1` is
applied. The volume of `M` is not normalized, see item 1.12 of `NOTEBOOK.md`.

The proof of Theorem 3 uses the signed transport plan `B_L(x, y) f(x) dV(x) dV(y) + σ`, where `σ`
is the plan `f⁻ dV` carried by the diagonal. Its marginals are `f⁺ dV` and `f⁻ dV`
(`transportCost_le_lintegral_of_marginals`), and its cost is estimated with (20) and with the
estimate (21) of an integral of the kernel (`exists_lintegral_kernel_le`).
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

/-! ### Facts on measures and on `L²` -/

/-- A function that is the limit in `L²` of functions of `L²` is in `L²`. -/
private lemma memLp_of_tendsto_eLpNorm_sub {X : Type*} [MeasurableSpace X] {V : Measure X}
    {f : X → ℝ} {S : ℕ → X → ℝ} (hS : ∀ n, MemLp (S n) 2 V)
    (h : Tendsto (fun n ↦ eLpNorm (fun x ↦ f x - S n x) 2 V) atTop (𝓝 0)) : MemLp f 2 V := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from one_pos))).exists
  have h1 : MemLp (fun x ↦ f x - S n x) 2 V :=
    (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (hn.trans ENNReal.one_lt_top)
  have h2 := h1.add (hS n)
  have h3 : ((fun x ↦ f x - S n x) + S n) = f := by
    ext x
    simp
  rwa [h3] at h2

/-- The scalar product in `L²` of the classes of two real functions. -/
private lemma inner_toLp_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u g : X → ℝ} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hu.toLp u) (hg.toLp g) = ∫ x, g x * u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]

section HilbertBasis

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
  {u : ι → X → ℝ}

/-- The integral of the product of two functions of a Hilbert basis of `L²`. -/
private lemma integral_mul_hilbertBasis (hu : ∀ i, (b i : X → ℝ) =ᵐ[μ] u i) (i j : ι) :
    ∫ x, u i x * u j x ∂μ = inner ℝ (b i) (b j) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu i, hu j] with x hi hj
  simp only [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]

/-- A function of `L²` that is orthogonal to a Hilbert basis vanishes. -/
private lemma ae_eq_zero_of_forall_integral_mul_hilbertBasis (hu : ∀ i, (b i : X → ℝ) =ᵐ[μ] u i)
    {g : X → ℝ} (hg : MemLp g 2 μ) (h0 : ∀ i, ∫ x, g x * u i x ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hzero : hg.toLp g = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    have hui : MemLp (u i) 2 μ := (Lp.memLp (b i)).ae_eq (hu i)
    have hbi : hui.toLp (u i) = b i := Lp.ext (hui.coeFn_toLp.trans (hu i).symm)
    rw [b.repr_apply_apply, ← hbi, inner_toLp_eq_integral_mul, h0 i]
    rfl
  exact hg.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero _ _ _)

/-- The index set of a Hilbert basis of `L²` of an infinite space is infinite, if the measure is
finite and positive on the open sets. -/
private lemma infinite_of_hilbertBasis_Lp [TopologicalSpace X] [T2Space X] [BorelSpace X]
    [Infinite X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) : Infinite ι := by
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have := Fintype.ofFinite ι
  obtain ⟨U, hUinf, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  exact TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint (𝕜 := ℝ) (E := ℝ) (p := 2)
    (μ := μ) (s := U) (fun n ↦ (hUo n).measurableSet) (fun n ↦ measure_ne_top _ _)
    (fun n ↦ (hUo n).measure_ne_zero μ (hUinf n).nonempty) hUd
    (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

end HilbertBasis

/-- A nonempty manifold of positive dimension is infinite. -/
private lemma infinite_of_chartedSpace {d : ℕ} (hd : 0 < d) (M : Type*) [TopologicalSpace M]
    [T1Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [Nonempty M] : Infinite M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨fun hfin ↦ ?_⟩
  have hmem : (extChartAt (𝓡 d) p).target ∈ 𝓝 (extChartAt (𝓡 d) p p) :=
    (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  refine infinite_of_mem_nhds _ hmem ?_
  rw [← (extChartAt (𝓡 d) p).image_source_eq_target]
  exact (toFinite _).image _

/-! ### Two integrals -/

/-- `∫₀¹ t^r dt = 1 / (r + 1)` for `r > -1`, as a Lebesgue integral. -/
private lemma lintegral_Ioo_rpow {r : ℝ} (hr : -1 < r) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (r + 1)⁻¹ := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]

/-- If the volume of the balls satisfies `V(B(x, s)) ≤ C s^d`, then
`∫ (1 + K d(x, y))^{-(d+1)} dV(y) ≤ C (d + 1) K^{-d}` (layer cake). -/
private lemma lintegral_inv_one_add_mul_dist_pow_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {V : Measure X} {d : ℕ} {C : ℝ≥0∞}
    (hV : ∀ (x : X) (s : ℝ), 0 ≤ s → V (Metric.closedBall x s) ≤ C * ENNReal.ofReal (s ^ d))
    {K : ℝ} (hK : 0 < K) (x : X) :
    ∫⁻ y, ENNReal.ofReal (((1 + K * dist x y) ^ (d + 1))⁻¹) ∂V ≤
      C * ENNReal.ofReal ((K ^ d)⁻¹) * ENNReal.ofReal (d + 1) := by
  set G : X → ℝ := fun y ↦ ((1 + K * dist x y) ^ (d + 1))⁻¹
  have hbase : ∀ y, 1 ≤ 1 + K * dist x y := fun y ↦
    le_add_of_nonneg_right (mul_nonneg hK.le dist_nonneg)
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦
    inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hbase y)) _)
  have hG1 : ∀ y, G y ≤ 1 := fun y ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (hbase y))
  have hGm : Measurable G := by fun_prop
  set r : ℝ := -((d : ℝ) / (d + 1)) with hr
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hr1 : -1 < r := by
    rw [hr, neg_lt_neg_iff, div_lt_one hd1]
    exact lt_add_one _
  set C' : ℝ≥0∞ := C * ENNReal.ofReal ((K ^ d)⁻¹) with hC'
  -- The measure of the superlevel sets.
  have hlevel : ∀ t ∈ Ioi (0 : ℝ),
      V {y | t < G y} ≤ (Ioo (0 : ℝ) 1).indicator (fun t ↦ C' * ENNReal.ofReal (t ^ r)) t := by
    intro t (ht : 0 < t)
    by_cases ht1 : t < 1
    swap
    · have : {y | t < G y} = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ ht1 (lt_of_lt_of_le hy (hG1 y))
      rw [this, measure_empty]
      exact zero_le
    rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, ht1⟩)]
    set q : ℝ := t ^ (-((d : ℝ) + 1)⁻¹) with hq
    have hq0 : 0 ≤ q := Real.rpow_nonneg ht.le _
    have hqpow : q ^ (d + 1) = t⁻¹ := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, Nat.cast_add_one, neg_mul,
        inv_mul_cancel₀ hd1.ne', Real.rpow_neg_one]
    have hsub : {y | t < G y} ⊆ Metric.closedBall x (q / K) := by
      intro y (hy : t < G y)
      rw [Metric.mem_closedBall, dist_comm, le_div_iff₀ hK, mul_comm]
      have h1 : (1 + K * dist x y) ^ (d + 1) < q ^ (d + 1) := by
        rw [hqpow]
        exact (lt_inv_comm₀ ht (pow_pos (zero_lt_one.trans_le (hbase y)) _)).mp hy
      have h2 := lt_of_pow_lt_pow_left₀ _ hq0 h1
      linarith
    refine (measure_mono hsub).trans ((hV x _ (div_nonneg hq0 hK.le)).trans_eq ?_)
    have hqd : q ^ d = t ^ r := by
      rw [hq, hr, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, neg_mul, inv_mul_eq_div]
    rw [hC', mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_pow, hqd, div_eq_inv_mul]
  have hI : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (d + 1) := by
    have : r + 1 = ((d : ℝ) + 1)⁻¹ := by
      rw [hr]
      field_simp
      ring
    rw [lintegral_Ioo_rpow hr1, this, inv_inv]
  rw [lintegral_eq_lintegral_meas_lt V (.of_forall hG0) hGm.aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioi hlevel).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop), hI]

/-! ### Transport plans given by a density -/

/-- The transport cost of `f` only depends on the class of `f` modulo null functions. -/
private lemma transportCost_congr_ae {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {V : Measure X} {f g : X → ℝ} (h : f =ᵐ[V] g) : transportCost V f = transportCost V g := by
  have hp : posMeasure V f = posMeasure V g :=
    withDensity_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  have hn : negMeasure V f = negMeasure V g :=
    withDensity_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  rw [transportCost, transportCost, hp, hn]

section Density

variable {X : Type*} [MeasurableSpace X] {V : Measure X} {f : X → ℝ}
  {F : X × X → ℝ}

/-- A marginal of the plan `F⁺ dV dV + σ`, where `σ` is the plan `f⁻ dV` carried by the diagonal.
The projection `p` is one of the two coordinates and `μ` is the expected marginal of
`(F⁺ - F⁻) dV dV + σ`. -/
private lemma map_withDensity_add_diagonal (hf : Integrable f V) (hF : Integrable F (V.prod V))
    {p : X × X → X} (hp : Measurable p) (hpδ : ∀ x, p (x, x) = x) (μ : Measure X)
    [IsFiniteMeasure μ]
    (hmarg : ∀ t, MeasurableSet t →
      ∫ z in p ⁻¹' t, F z ∂(V.prod V) = (μ t).toReal - (negMeasure V f t).toReal) :
    ((V.prod V).withDensity (fun z ↦ ENNReal.ofReal (F z)) +
        (negMeasure V f).map fun x ↦ (x, x)).map p =
      μ + ((V.prod V).withDensity fun z ↦ ENNReal.ofReal (-F z)).map p := by
  have := isFiniteMeasure_negMeasure hf
  have : IsFiniteMeasure ((V.prod V).withDensity fun z ↦ ENNReal.ofReal (F z)) :=
    isFiniteMeasure_withDensity_ofReal hF.2
  have : IsFiniteMeasure ((V.prod V).withDensity fun z ↦ ENNReal.ofReal (-F z)) :=
    isFiniteMeasure_withDensity_ofReal hF.neg.2
  have hδ : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  have hdiag : ((negMeasure V f).map fun x ↦ (x, x)).map p = negMeasure V f := by
    rw [Measure.map_map hp hδ, show (p ∘ fun x ↦ (x, x)) = id from funext hpδ, Measure.map_id]
  rw [Measure.map_add _ _ hp, hdiag]
  ext t ht
  rw [add_apply, add_apply, Measure.map_apply hp ht, Measure.map_apply hp ht,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  have h1 : ((V.prod V).withDensity (fun z ↦ ENNReal.ofReal (F z)) (p ⁻¹' t)).toReal -
      ((V.prod V).withDensity (fun z ↦ ENNReal.ofReal (-F z)) (p ⁻¹' t)).toReal =
      ∫ z in p ⁻¹' t, F z ∂(V.prod V) := by
    rw [withDensity_apply _ (hp ht), withDensity_apply _ (hp ht),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF.integrableOn]
  have h2 := hmarg t ht
  linarith

/-- If `F ∈ L¹(V × V)` has marginals `f dV` and `0`, then `W₁(f⁺, f⁻)` is at most
`∬ d(x, y) |F(x, y)| dV(x) dV(y)`. -/
private lemma transportCost_le_lintegral_of_marginals [MetricSpace X] [CompactSpace X]
    [BorelSpace X] (hf : Integrable f V) (hFm : Measurable F) (hF : Integrable F (V.prod V))
    (h₁ : ∀ t, MeasurableSet t → ∫ z in t ×ˢ univ, F z ∂(V.prod V) = ∫ x in t, f x ∂V)
    (h₂ : ∀ t, MeasurableSet t → ∫ z in univ ×ˢ t, F z ∂(V.prod V) = 0) :
    transportCost V f ≤ ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 * |F z|) ∂(V.prod V) := by
  have := isFiniteMeasure_posMeasure hf
  have := isFiniteMeasure_negMeasure hf
  have : IsFiniteMeasure ((V.prod V).withDensity fun z ↦ ENNReal.ofReal (F z)) :=
    isFiniteMeasure_withDensity_ofReal hF.2
  have : IsFiniteMeasure ((V.prod V).withDensity fun z ↦ ENNReal.ofReal (-F z)) :=
    isFiniteMeasure_withDensity_ofReal hF.neg.2
  have hfst := map_withDensity_add_diagonal hf hF measurable_fst (fun _ ↦ rfl) (posMeasure V f)
    fun t ht ↦ by
      rw [← prod_univ, h₁ t ht, posMeasure, negMeasure, withDensity_apply _ ht,
        withDensity_apply _ ht,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.integrableOn]
  have hsnd := map_withDensity_add_diagonal hf hF measurable_snd (fun _ ↦ rfl) (negMeasure V f)
    fun t ht ↦ by rw [← univ_prod, h₂ t ht, sub_self]
  have hρ := isSignedCoupling_sub hfst hsnd
  refine (vaserstein_le_lintegral_totalVariation hρ).trans ?_
  refine (lintegral_mono' (totalVariation_toSignedMeasure_sub_le _ _) le_rfl).trans_eq ?_
  have hed : Measurable fun z : X × X ↦ edist z.1 z.2 := continuous_edist.measurable
  have hδ : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  have hdiag : ∫⁻ z, edist z.1 z.2 ∂((negMeasure V f).map fun x ↦ (x, x)) = 0 := by
    rw [lintegral_map hed hδ]
    simp only [edist_self, lintegral_zero]
  have hneg : Measurable fun z ↦ ENNReal.ofReal (-F z) := hFm.neg.ennreal_ofReal
  rw [lintegral_add_measure, lintegral_add_measure, hdiag, add_zero,
    lintegral_withDensity_eq_lintegral_mul _ hFm.ennreal_ofReal hed,
    lintegral_withDensity_eq_lintegral_mul _ hneg hed,
    ← lintegral_add_left (hFm.ennreal_ofReal.mul hed)]
  refine lintegral_congr fun z ↦ ?_
  rw [Pi.mul_apply, Pi.mul_apply, ← add_mul, edist_dist, mul_comm,
    ENNReal.ofReal_mul dist_nonneg]
  congr 1
  rcases le_total 0 (F z) with hz | hz
  · rw [abs_of_nonneg hz, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hz), add_zero]
  · rw [abs_of_nonpos hz, ENNReal.ofReal_of_nonpos hz, zero_add]

end Density

/-! ### The kernel `B_L` -/

/-- The finite sum that defines the kernel `B_L`. -/
private theorem bernsteinKernel_eq_sum {M : Type*} (a : ℝ → ℝ) (φ : ℕ → M → ℝ) {lam : ℕ → ℝ} {L : ℝ}
    (hfin : {i | lam i < L}.Finite) (x y : M) :
    bernsteinKernel a φ lam L x y =
      ∑ i ∈ hfin.toFinset, a (lam i / L) * φ i x * φ i y :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

/-! ### Eigenfunctions -/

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

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 d) M] in
/-- The equation of an eigenfunction, for the Laplace–Beltrami operator of Tau Ceti. -/
private lemma IsLaplaceEigenfunction.laplaceBeltrami_eq {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (x : M) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = -lam * φ x := by
  have := h.neg_laplaceBeltrami x
  rw [laplacian_eq_laplaceBeltrami] at this
  linarith

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Eigenfunctions are integrable. -/
private theorem IsLaplaceEigenfunction.integrable {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (V : Measure M) [IsFiniteMeasure V] : Integrable φ V :=
  h.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Eigenfunctions are in `L²`. -/
private lemma IsLaplaceEigenfunction.memLp {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (V : Measure M) [IsFiniteMeasure V] : MemLp φ 2 V :=
  h.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 d) M] in
/-- The constant `1` is an eigenfunction with eigenvalue `0`. -/
private lemma isLaplaceEigenfunction_one : IsLaplaceEigenfunction d (fun _ : M ↦ (1 : ℝ)) 0 :=
  ⟨contMDiff_const, fun x ↦ by
    rw [laplacian_eq_laplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_const, neg_zero, zero_mul]⟩

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Eigenfunctions with different eigenvalues are orthogonal. -/
private lemma IsLaplaceEigenfunction.integral_mul_eq_zero {V : Measure M}
    (hV : IsRiemannianVolume d V) {φ ψ : M → ℝ} {lam μ : ℝ} (hφ : IsLaplaceEigenfunction d φ lam)
    (hψ : IsLaplaceEigenfunction d ψ μ) (hne : lam ≠ μ) : ∫ x, φ x * ψ x ∂V = 0 := by
  rw [hV.eq_riemannianVolume]
  exact TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
    (I := 𝓡 d) (lam₁ := lam) (lam₂ := μ) (hφ.contMDiff.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (hψ.contMDiff.of_le (by simp))
    hφ.laplaceBeltrami_eq hψ.laplaceBeltrami_eq hne

omit [MeasurableSpace M] [BorelSpace M] in
/-- An eigenfunction with eigenvalue `0` is constant. -/
theorem IsLaplaceEigenfunction.exists_eq_const {φ : M → ℝ} (h : IsLaplaceEigenfunction d φ 0) :
    ∃ c : ℝ, ∀ x, φ x = c := by
  have := preconnectedSpace_of_isRiemannianManifold d M
  borelize M
  have hu : ContMDiff (𝓡 d) 𝓘(ℝ) 2 φ := h.contMDiff.of_le (by simp)
  have hΔ : ∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = 0 := fun x ↦ by
    rw [h.laplaceBeltrami_eq, neg_zero, zero_mul]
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

omit [BorelSpace M] in
/-- There are no two orthonormal eigenfunctions with eigenvalue `0`. -/
private lemma false_of_orthonormal_eigenvalue_zero {V : Measure M}
    {φ ψ : M → ℝ} (hφ : IsLaplaceEigenfunction d φ 0) (hψ : IsLaplaceEigenfunction d ψ 0)
    (h11 : ∫ x, φ x * φ x ∂V = 1) (h22 : ∫ x, ψ x * ψ x ∂V = 1)
    (h12 : ∫ x, φ x * ψ x ∂V = 0) : False := by
  obtain ⟨c₀, hc₀⟩ := hφ.exists_eq_const
  obtain ⟨c₁, hc₁⟩ := hψ.exists_eq_const
  simp only [hc₀, hc₁, integral_const, smul_eq_mul] at h11 h22 h12
  have : (1 : ℝ) = 0 := by
    linear_combination (-(V.real univ * (c₁ * c₁))) * h11 - h22 +
      (V.real univ * (c₀ * c₁)) * h12
  exact one_ne_zero this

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
    rw [TauCeti.smoothLaplaceBeltrami_apply]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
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
/-- The Hilbert basis of eigenfunctions of Tau Ceti, in the terms of this project. -/
private lemma exists_hilbertBasis_isLaplaceEigenfunction {V : Measure M}
    (hV : IsRiemannianVolume d V) :
    ∃ (s : Set (Lp ℝ 2 V)) (b : HilbertBasis s ℝ (Lp ℝ 2 V)) (μ : s → ℝ) (u : s → M → ℝ),
      (∀ x : s, (b x : M → ℝ) =ᵐ[V] u x) ∧ (∀ x, IsLaplaceEigenfunction d (u x) (μ x)) ∧
      (∀ x, 0 ≤ μ x) ∧ ∀ C, {x | μ x ≤ C}.Finite := by
  obtain rfl := hV.eq_riemannianVolume
  obtain ⟨s, b, μ, u, hb, hbu, hΔ, hμ0, hμfin⟩ :=
    TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul
      (I := 𝓡 d) (M := M)
  refine ⟨s, b, μ, fun x ↦ u x, fun x ↦ ?_, fun x ↦ ⟨(u x).contMDiff, fun y ↦ ?_⟩, hμ0, hμfin⟩
  · have := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u x)
    rw [hbu x] at this
    rwa [hb]
  · have := DFunLike.congr_fun (hΔ x) y
    rw [TauCeti.smoothLaplaceBeltrami_apply] at this
    rw [laplacian_eq_laplaceBeltrami, this]
    change -(-μ x * u x y) = μ x * u x y
    ring

/-- An orthonormal basis of eigenfunctions, ordered by the eigenvalue, exists. -/
theorem exists_isLaplaceEigenbasis (hd : 0 < d) [Nonempty M] {V : Measure M}
    (hV : IsRiemannianVolume d V) :
    ∃ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam := by
  have := hV.isFiniteMeasure
  have : V.IsOpenPosMeasure := by
    rw [hV.eq_riemannianVolume]
    infer_instance
  obtain ⟨s, b, μ, u, hbu, hΔ, hμ0, hμfin⟩ := exists_hilbertBasis_isLaplaceEigenfunction hV
  have := infinite_of_chartedSpace hd M
  have : Infinite s := infinite_of_hilbertBasis_Lp b
  -- Order the basis by the eigenvalue.
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le μ hμfin
  -- Some eigenvalue is `0`, because the constants are not orthogonal to all the basis.
  have h0 : ∃ x, μ x = 0 := by
    by_contra hne
    push Not at hne
    have h1 : (fun _ : M ↦ (1 : ℝ)) =ᵐ[V] 0 :=
      ae_eq_zero_of_forall_integral_mul_hilbertBasis b hbu (memLp_const 1) fun x ↦
        isLaplaceEigenfunction_one.integral_mul_eq_zero hV (hΔ x) (hne x).symm
    have : (ae V).NeBot := ae_neBot.mpr (NeZero.ne V)
    obtain ⟨_, hy⟩ := h1.exists
    exact one_ne_zero hy
  have hlam0 : μ (e 0) = 0 := by
    obtain ⟨x, hx⟩ := h0
    refine le_antisymm ?_ (hμ0 _)
    have := he (Nat.zero_le (e.symm x))
    simpa [hx] using this
  have horth : ∀ i j, ∫ y, u (e i) y * u (e j) y ∂V = if i = j then 1 else 0 := fun i j ↦ by
    rw [integral_mul_hilbertBasis b hbu]
    split_ifs with hij
    · rw [hij, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
    · exact b.orthonormal.2 (e.injective.ne hij)
  refine ⟨fun i ↦ u (e i), fun i ↦ μ (e i), ⟨fun i ↦ hΔ _, horth, fun g hg hg0 ↦ ?_, hlam0,
    ?_, he⟩⟩
  · refine ae_eq_zero_of_forall_integral_mul_hilbertBasis b hbu hg fun x ↦ ?_
    simpa using hg0 (e.symm x)
  · refine lt_of_le_of_ne (hμ0 _) fun h1 ↦ ?_
    exact false_of_orthonormal_eigenvalue_zero (V := V) (hlam0 ▸ hΔ (e 0)) (h1 ▸ hΔ (e 1))
      (by rw [horth, ite_eq_left rfl]) (by rw [horth, ite_eq_left rfl])
      (by rw [horth, ite_eq_right zero_ne_one])

omit [BorelSpace M] in
/-- A function that is orthogonal to the first function of an eigenbasis has mean zero. -/
private lemma IsLaplaceEigenbasis.integral_eq_zero {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}
    (h : IsLaplaceEigenbasis d V φ lam) {f : M → ℝ} (hf : ∫ x, f x * φ 0 x ∂V = 0) :
    ∫ x, f x ∂V = 0 := by
  have h0 : IsLaplaceEigenfunction d (φ 0) 0 := h.lam_zero ▸ h.eigenfunction 0
  obtain ⟨c, hc⟩ := h0.exists_eq_const
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa [hc] using h.orthonormal 0 0
  simp only [hc, integral_mul_const] at hf
  exact (mul_eq_zero.mp hf).resolve_right hc0

/-- The marginal of `B_L(x, y) dV(y)`: `∫ B_L(x, y) dV(y) = 1` if `L > 0`. -/
theorem integral_bernsteinKernel {V : Measure M} (hV : IsRiemannianVolume d V)
    {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam) {a : ℝ → ℝ} (ha : IsCutoff a)
    {L : ℝ} (hL : 0 < L) (x : M) : ∫ y, bernsteinKernel a φ lam L x y ∂V = 1 := by
  have := hV.isFiniteMeasure
  have h0 : IsLaplaceEigenfunction d (φ 0) 0 := h.lam_zero ▸ h.eigenfunction 0
  obtain ⟨c, hc⟩ := h0.exists_eq_const
  have h00 : V.real univ * (c * c) = 1 := by
    simpa [hc, integral_const, smul_eq_mul] using h.orthonormal 0 0
  have hint : ∀ i, i ≠ 0 → ∫ y, φ i y ∂V = 0 := fun i hi ↦
    h.integral_eq_zero (by rw [h.orthonormal i 0, ite_eq_right hi])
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
  have hLd : L ^ ((d : ℝ) / 2) = √L ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le, one_div_mul_eq_div]
  have heq : ∀ y, ENNReal.ofReal (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) =
      ENNReal.ofReal (√L ^ d) * ENNReal.ofReal (((1 + √L * dist x y) ^ (d + 1))⁻¹) := fun y ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), hLd, div_eq_mul_inv]
  simp only [heq]
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right (lintegral_inv_one_add_mul_dist_pow_le hC hsL x) _).trans_eq ?_
  have h1 : ENNReal.ofReal (√L ^ d) * ENNReal.ofReal ((√L ^ d)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal (d + 1) = ((d + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one]
  rw [h2, ENNReal.coe_mul]
  calc _ = (ENNReal.ofReal (√L ^ d) * ENNReal.ofReal ((√L ^ d)⁻¹)) *
        ((C : ℝ≥0∞) * ((d + 1 : ℝ≥0) : ℝ≥0∞)) := by ring
    _ = _ := by rw [h1, one_mul]

omit [CompactSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 d) M] in
/-- The kernel `B_L` is continuous. -/
private lemma continuous_bernsteinKernel {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}
    (h : IsLaplaceEigenbasis d V φ lam) (a : ℝ → ℝ) {L : ℝ} (hfin : {i | lam i < L}.Finite) :
    Continuous fun z : M × M ↦ bernsteinKernel a φ lam L z.1 z.2 := by
  have hφc : ∀ i, Continuous (φ i) := fun i ↦ (h.eigenfunction i).contMDiff.continuous
  simp only [bernsteinKernel_eq_sum a φ hfin]
  fun_prop

omit [IsRiemannianManifold (𝓡 d) M] in
/-- If `f` is orthogonal to the eigenfunctions with eigenvalue below `L`, then
`∫ B_L(x, y) f(x) dV(x) = 0`. -/
private lemma integral_bernsteinKernel_mul_eq_zero {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}
    (h : IsLaplaceEigenbasis d V φ lam) (a : ℝ → ℝ) {L : ℝ} (hfin : {i | lam i < L}.Finite)
    {f : M → ℝ} (hf : Integrable f V) (horth : ∀ i, lam i < L → ∫ x, f x * φ i x ∂V = 0)
    (y : M) : ∫ x, bernsteinKernel a φ lam L x y * f x ∂V = 0 := by
  have hterm : ∀ i ∈ hfin.toFinset,
      Integrable (fun x ↦ a (lam i / L) * φ i y * (f x * φ i x)) V := fun i _ ↦ by
    have hφc : Continuous (φ i) := (h.eigenfunction i).contMDiff.continuous
    obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
    exact (hf.mul_bdd hφc.aestronglyMeasurable
      (.of_forall fun x ↦ hc x (mem_univ _))).const_mul _
  have hsum : ∀ x, bernsteinKernel a φ lam L x y * f x =
      ∑ i ∈ hfin.toFinset, a (lam i / L) * φ i y * (f x * φ i x) := fun x ↦ by
    rw [bernsteinKernel_eq_sum a φ hfin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hsum]
  rw [integral_finsetSum _ hterm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [integral_const_mul, horth i (hfin.mem_toFinset.mp hi), mul_zero]

/-! ### Theorem 3 -/

/-- The cost of the signed plan `B_L(x, y) f(x) dV(x) dV(y) + σ` of the proof of Theorem 3. -/
private theorem transportCost_le_lintegral_kernel {V : Measure M} (hV : IsRiemannianVolume d V)
    {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam) {a : ℝ → ℝ} (ha : IsCutoff a)
    {L : ℝ} (hL : 0 < L) {f : M → ℝ} (hfm : Measurable f) (hf : Integrable f V)
    (horth : ∀ i, lam i < L → ∫ x, f x * φ i x ∂V = 0) :
    transportCost V f ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y * |bernsteinKernel a φ lam L x y * f x|) ∂V ∂V := by
  have := hV.isFiniteMeasure
  have hfin := h.finite_setOf_lt hV L
  have hBc := continuous_bernsteinKernel h a hfin
  set F : M × M → ℝ := fun z ↦ bernsteinKernel a φ lam L z.1 z.2 * f z.1 with hFdef
  have hFm : Measurable F := hBc.measurable.mul (hfm.comp measurable_fst)
  have hF : Integrable F (V.prod V) := by
    obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hBc.continuousOn
    exact (hf.comp_fst V).bdd_mul hBc.aestronglyMeasurable
      (.of_forall fun z ↦ hc z (mem_univ _))
  have hmarg₁ : ∀ t : Set M, MeasurableSet t →
      ∫ z in t ×ˢ univ, F z ∂(V.prod V) = ∫ x in t, f x ∂V := fun t _ ↦ by
    rw [setIntegral_prod _ hF.integrableOn]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hFdef, setIntegral_univ, integral_mul_const]
    rw [integral_bernsteinKernel hV h ha hL, one_mul]
  have hmarg₂ : ∀ t : Set M, MeasurableSet t →
      ∫ z in univ ×ˢ t, F z ∂(V.prod V) = 0 := fun t _ ↦ by
    have hFt : Integrable F (V.prod (V.restrict t)) := by
      have := hF.integrableOn (s := univ ×ˢ t)
      rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at this
    rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hFt]
    exact integral_eq_zero_of_ae
      (.of_forall fun y ↦ integral_bernsteinKernel_mul_eq_zero h a hfin hf horth y)
  refine (transportCost_le_lintegral_of_marginals hf hFm hF hmarg₁ hmarg₂).trans_eq ?_
  rw [lintegral_prod]
  exact (continuous_dist.measurable.mul (continuous_abs.measurable.comp hFm)).ennreal_ofReal
    |>.aemeasurable

/-- A bound of `b` with the exponent `n + 1`, multiplied by the distance `δ`, is a bound with the
exponent `n`. -/
private lemma mul_abs_le_of_abs_le_div_pow {s δ A b : ℝ} {n : ℕ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (hb : |b| ≤ A / (1 + s * δ) ^ (n + 1)) : δ * |b| ≤ s⁻¹ * (A / (1 + s * δ) ^ n) := by
  have hD0 : 0 < 1 + s * δ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le hδ)
  have h : δ ≤ (1 + s * δ) / s := by
    rw [le_div_iff₀ hs]
    linarith
  refine (mul_le_mul h hb (abs_nonneg _) (div_nonneg hD0.le hs.le)).trans_eq ?_
  rw [pow_succ (1 + s * δ) n]
  field_simp

/-- The bound of Theorem 3 for `L ≥ lam 1` and a measurable function, in terms of the constants of
the estimates (20) and (21). -/
private lemma transportCost_le_of_lam_one_le {V : Measure M} (hV : IsRiemannianVolume d V)
    {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam) {a : ℝ → ℝ} (ha : IsCutoff a)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {C₁ : ℝ≥0} {L : ℝ} (hL1 : lam 1 ≤ L)
    (h20 : ∀ x y : M, |bernsteinKernel a φ lam L x y| ≤
      C₀ * L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 2))
    (h21 : ∀ x : M,
      ∫⁻ y, ENNReal.ofReal (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) ∂V ≤ C₁)
    {g : M → ℝ} (hgm : Measurable g) (hg : Integrable g V)
    (hg0 : ∀ i, lam i < L → ∫ x, g x * φ i x ∂V = 0) :
    transportCost V g ≤ ENNReal.ofReal (C₀ * C₁ / √L * ∫ x, |g x| ∂V) := by
  have hL : 0 < L := h.lam_one_pos.trans_le hL1
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL
  have hcst : 0 ≤ C₀ / √L := div_nonneg hC₀ hsL.le
  refine (transportCost_le_lintegral_kernel hV h ha hL hgm hg hg0).trans ?_
  have hptw : ∀ x y : M, dist x y * |bernsteinKernel a φ lam L x y| ≤
      C₀ / √L * (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) := fun x y ↦ by
    refine (mul_abs_le_of_abs_le_div_pow hsL dist_nonneg (h20 x y)).trans_eq ?_
    ring
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (dist x y * |bernsteinKernel a φ lam L x y * g x|) ∂V
      ≤ ENNReal.ofReal (C₀ / √L * C₁) * ENNReal.ofReal |g x| := by
    intro x
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (C₀ / √L) * ENNReal.ofReal |g x| *
          ENNReal.ofReal (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) ∂V := by
          refine lintegral_mono fun y ↦ ?_
          rw [← ENNReal.ofReal_mul hcst, ← ENNReal.ofReal_mul (by positivity), abs_mul,
            ← mul_assoc]
          refine ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_mul_of_nonneg_right (hptw x y) (abs_nonneg _)).trans_eq ?_
          ring
      _ ≤ ENNReal.ofReal (C₀ / √L) * ENNReal.ofReal |g x| * C₁ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp))]
          exact mul_le_mul_right (h21 x) _
      _ = _ := by
          rw [ENNReal.ofReal_mul hcst, ENNReal.ofReal_coe_nnreal]
          ring
  refine (lintegral_mono hinner).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by simp),
    ← ofReal_integral_eq_lintegral_ofReal hg.abs (.of_forall fun _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg hcst C₁.coe_nonneg), div_mul_eq_mul_div]

/-- Theorem 3 for every `f ∈ L¹` that is orthogonal to the eigenfunctions with eigenvalue
below `L`. -/
theorem vaserstein_le_of_orthogonal (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V)
    (hS : SoggeKernelEstimate d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam →
      ∀ L : ℝ, 0 < L → ∀ f : M → ℝ, Integrable f V →
      (∀ i, lam i < L → ∫ x, f x * φ i x ∂V = 0) →
      transportCost V f ≤
        ENNReal.ofReal (C / √L * ∫ x, |f x| ∂V) := by
  obtain ⟨a, ha⟩ := exists_isCutoff
  obtain ⟨C₂₀, h20⟩ := hS a ha (d + 2)
  obtain ⟨C₂₁, h21⟩ := exists_lintegral_kernel_le hd hV
  set C₀ : ℝ := max C₂₀ 0
  set C := max (C₀ * C₂₁) 1
  have hC0 : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_right _ _), fun φ lam h L hL f hf horth ↦ ?_⟩
  -- The case `L ≥ lam₁`, for a measurable function.
  have main : ∀ L : ℝ, lam 1 ≤ L → ∀ g : M → ℝ, Measurable g → Integrable g V →
      (∀ i, lam i < L → ∫ x, g x * φ i x ∂V = 0) →
      transportCost V g ≤ ENNReal.ofReal (C / √L * ∫ x, |g x| ∂V) := by
    intro L hL1 g hgm hg hg0
    have hL : 0 < L := h.lam_one_pos.trans_le hL1
    have h20' : ∀ x y : M, |bernsteinKernel a φ lam L x y| ≤
        C₀ * L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 2) := fun x y ↦ by
      refine (h20 φ lam h L hL1 x y).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL.le _)) ?_)
      positivity
    refine (transportCost_le_of_lam_one_le hV h ha (le_max_right _ _) hL1 h20' (h21 L hL)
      hgm hg hg0).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  -- A measurable representative.
  obtain ⟨g, hgm, hfg⟩ := hf.aemeasurable
  have hg : Integrable g V := hf.congr hfg
  have habs : ∫ x, |f x| ∂V = ∫ x, |g x| ∂V :=
    integral_congr_ae (hfg.mono fun x hx ↦ by simp only [hx])
  have hg0 : ∀ i, lam i < L → ∫ x, g x * φ i x ∂V = 0 := fun i hi ↦ by
    rw [← horth i hi]
    exact integral_congr_ae (hfg.mono fun x hx ↦ by simp only [hx])
  rw [transportCost_congr_ae hfg, habs]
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
  have hφ : ∀ k, MemLp (φ k) 2 V := fun k ↦ (h.eigenfunction k).memLp V
  have hS2 : ∀ n, MemLp (S n) 2 V := fun n ↦
    memLp_finsetSum _ fun k _ ↦ (hφ k).const_mul _
  have hf : MemLp f 2 V := memLp_of_tendsto_eLpNorm_sub hS2 hlim
  refine hmain φ lam h L hL f (hf.integrable one_le_two) fun i hi ↦ ?_
  have hconv : Tendsto (fun n ↦ (hS2 n).toLp (S n)) atTop (𝓝 (hf.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS2 f hf]
    refine hlim.congr fun n ↦ ?_
    rw [eLpNorm_sub_comm]
    rfl
  have hlim' := (tendsto_const_nhds (x := (hφ i).toLp _)).inner (𝕜 := ℝ) hconv
  simp only [inner_toLp_eq_integral_mul] at hlim'
  refine tendsto_nhds_unique hlim' (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop i] with n hn
  have hterm : ∀ k, ∫ x, a k * φ k x * φ i x ∂V = if k = i then a k else 0 := fun k ↦ by
    simp only [mul_assoc]
    rw [integral_const_mul, h.orthonormal k i, mul_ite, mul_one, mul_zero]
  simp only [hSdef, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [hterm, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left hn, ha i hi]
  · exact fun k _ ↦ ((hφ k).const_mul _).integrable_mul (hφ i)

/-- The arithmetic of the last step: the bounds of Theorems 2 and 3 give a lower bound of the
size `H` of the zero set, where `m = ‖φ‖₁` and `n = ‖φ‖_∞`. -/
private lemma ofReal_le_of_transport_bounds {C₂ C₃ L m n e : ℝ} (hC₃ : 0 < C₃) (hL : 0 < L)
    (hm : 0 < m) (hn : 0 < n) {W H : ℝ≥0∞} (hW : W ≤ ENNReal.ofReal (C₃ / √L * m))
    (hT : ENNReal.ofReal (C₂ * m) ≤ W * H * ENNReal.ofReal ((n / m) ^ e)) :
    ENNReal.ofReal (C₂ / C₃ * √L * (m / n) ^ e) ≤ H := by
  rcases eq_or_ne H ∞ with htop | htop
  · exact htop ▸ le_top
  obtain ⟨k, hk0, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ H = ENNReal.ofReal k :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  set R : ℝ := (n / m) ^ e with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos (div_pos hn hm) _
  have hinv : (m / n) ^ e = R⁻¹ := by
    rw [hR, ← Real.inv_rpow (div_pos hn hm).le, inv_div]
  have key := hT.trans (mul_le_mul_left (mul_le_mul_left hW _) _)
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL
  have hA : 0 ≤ C₃ / √L * m := by positivity
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hk0),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA hk0) hR0.le)] at key
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : C₂ * √L ≤ C₃ * k * R := by
    refine le_of_mul_le_mul_right ?_ (div_pos hm hsL)
    calc C₂ * √L * (m / √L) = C₂ * m := by field_simp
      _ ≤ C₃ / √L * m * k * R := key
      _ = C₃ * k * R * (m / √L) := by ring
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hR0, div_mul_eq_mul_div, div_le_iff₀ hC₃]
  linarith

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
  have horth : ∀ i, lam i ≠ L → ∫ x, φ x * ψ i x ∂V = 0 := fun i hi ↦
    hφ.integral_mul_eq_zero hV (h.eigenfunction i) hi.symm
  have hint : Integrable φ V := hφ.integrable V
  have hzero : ∫ x, φ x ∂V = 0 := h.integral_eq_zero (horth 0 (by rw [h.lam_zero]; exact hL.ne))
  have hm0 : 0 < ∫ x, |φ x| ∂V := by
    have : V.IsOpenPosMeasure := by
      rw [hV.eq_riemannianVolume]
      infer_instance
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hφ0 (ContinuousMap.ext hc)
    exact φ.continuous.abs.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ abs_nonneg _) (abs_ne_zero.mpr hx)
  exact ofReal_le_of_transport_bounds hC₃ hL hm0 (norm_pos_iff.mpr hφ0)
    (h3 ψ lam h L hL φ hint fun i hi ↦ horth i hi.ne) (h2 φ hzero)

end VasersteinUncertainty
