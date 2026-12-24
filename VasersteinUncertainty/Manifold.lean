/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.LowerBounds
public import VasersteinUncertainty.ManifoldBasic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Theorem 2: compact Riemannian manifolds

This file proves Theorem 2 of T. Carroll, X. Massaneda and J. Ortega-Cerdà, *An enhanced
uncertainty principle for the Vaserstein distance* (`theorem2`).

The volume of the statement, `IsRiemannianVolume`, is the Riemannian volume of Tau Ceti
(`IsRiemannianVolume.eq_riemannianVolume`). The box chart at `p` is `ψ = e⁻¹ ∘ boxMap (e p) r`,
where `e` is the extended chart at `p` and `boxMap c r` is the affine map from the unit box onto
the cube of centre `c` and half side `r` (`exists_box_chart`; its steps are the private lemmas
before it). Finitely many such charts form a `BoxAtlas`, and Theorem 2 is the uncertainty
principle in a space with a box atlas.

The paper does not assume that `M` is connected, but Theorem 2 needs it, see item 1.6 of
`NOTEBOOK.md`; here it follows from the assumption that the Riemannian distance is finite
(`preconnectedSpace_of_isRiemannianManifold`). The sketch of the proof in the paper has one more
gap, see item 1.7 of `NOTEBOOK.md`; it is filled in the proof of the uncertainty principle.
-/

public section

open MeasureTheory Set Bundle
open scoped ENNReal NNReal Manifold ContDiff Pointwise

namespace VasersteinUncertainty

variable {d : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsRiemannianManifold (𝓡 d) M]

/-- The integral with respect to the Haar measure of a basis does not depend on the instance of the
Borel σ-algebra. -/
theorem setLIntegral_addHaar_congr {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (b : Module.Basis ι ℝ V) (s : Set V) (f : V → ℝ≥0∞)
    (ms₁ ms₂ : MeasurableSpace V) (hb₁ : @BorelSpace V _ ms₁) (hb₂ : @BorelSpace V _ ms₂) :
    ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₁ hb₁ b) =
      ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₂ hb₂ b) := by
  obtain rfl : ms₁ = ms₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
  rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M] in
/-- The volume density of Tau Ceti in the coordinates of a chart is `√det(g_ij)`. -/
theorem stdChartVolumeDensity_eq_sqrt_det_metricMatrix (α : M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ (extChartAt (𝓡 d) α).target) :
    TauCeti.stdChartVolumeDensity (I := 𝓡 d) α ((extChartAt (𝓡 d) α).symm y) =
      √(metricMatrix d α y).det := by
  have hx : (extChartAt (𝓡 d) α).symm y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) α).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 d) α).map_target hy
  have hx' : (extChartAt (𝓡 d) α).symm y ∈
      (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [TauCeti.stdChartVolumeDensity_eq_sqrt_det_gram α hx', metricMatrix]
  congr 3
  ext i
  rw [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_trivializationAt hx,
    (extChartAt (𝓡 d) α).right_inv hy]
  rw [show range (𝓡 d) = univ from (𝓡 d).range_eq_univ, mfderivWithin_univ]
  congr 1
  simp

omit [IsRiemannianManifold (𝓡 d) M] in
/-- The Riemannian volume of Tau Ceti satisfies `IsRiemannianVolume`. -/
theorem isRiemannianVolume_riemannianVolume :
    IsRiemannianVolume d (TauCeti.riemannianVolume (𝓡 d) M) := by
  intro α s hs hsα
  have hy : ∀ y ∈ extChartAt (𝓡 d) α '' s, y ∈ (extChartAt (𝓡 d) α).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt (𝓡 d) α).map_source (by simpa using hsα hx)
  have hm : MeasurableSet (extChartAt (𝓡 d) α '' s) := by
    rw [(extChartAt (𝓡 d) α).image_eq_target_inter_inv_preimage (by simpa using hsα)]
    rw [inter_comm]
    exact (continuousOn_extChartAt_symm α).measurableSet_preimage_inter
      (isOpen_extChartAt_target α).measurableSet hs
  rw [TauCeti.riemannianVolume_apply_eq_setLIntegral_of_subset hsα hs,
    setLIntegral_addHaar_congr _ _ _ _ inferInstance _ inferInstance,
    TauCeti.EuclideanSpace.finBasis_addHaar_eq_smul_volume, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun hm fun y h ↦ ?_
  rw [← stdChartVolumeDensity_eq_sqrt_det_metricMatrix α (hy y h),
    TauCeti.stdChartVolumeDensity_def,
    ENNReal.ofReal_mul (TauCeti.EuclideanSpace.finBasisAddHaarFactor_pos d).le]

omit [IsRiemannianManifold (𝓡 d) M] in
/-- There is only one Riemannian volume. -/
theorem IsRiemannianVolume.eq_riemannianVolume {V : Measure M} (hV : IsRiemannianVolume d V) :
    V = TauCeti.riemannianVolume (𝓡 d) M := by
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α
  rw [← TauCeti.riemannianVolume_restrict_source α]
  ext s hs
  have hm : MeasurableSet (s ∩ (chartAt (EuclideanSpace ℝ (Fin d)) α).source) :=
    hs.inter (chartAt _ α).open_source.measurableSet
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hV α _ hm inter_subset_right,
    isRiemannianVolume_riemannianVolume α _ hm inter_subset_right]

/-- A Riemannian manifold with a finite distance is connected. -/
theorem preconnectedSpace_of_isRiemannianManifold (d : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M] :
    PreconnectedSpace M := by
  rcases isEmpty_or_nonempty M with h | h
  · infer_instance
  have : PathConnectedSpace M := ⟨h, fun x y ↦
    TauCeti.Manifold.joined_of_riemannianEDist_lt_top (I := 𝓡 d) (by
      rw [← IsRiemannianManifold.out (I := 𝓡 d) x y]; exact edist_lt_top x y)⟩
  infer_instance

/-! ### The box chart at a point -/

/-- The affine map that sends the unit box onto the cube of centre `c` and half side `r`. -/
private noncomputable def boxMap (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (u : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  c + r • WithLp.toLp 2 ((2 : ℝ) • u - 1)

/-- The inverse of `boxMap`. -/
private noncomputable def boxInv (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    Fin d → ℝ :=
  (2 : ℝ)⁻¹ • (r⁻¹ • WithLp.ofLp (z - c) + 1)

private lemma boxInv_boxMap (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≠ 0) (u : Fin d → ℝ) :
    boxInv c r (boxMap c r u) = u := by
  ext i
  simp only [boxInv, boxMap, add_sub_cancel_left, WithLp.ofLp_smul, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, Pi.one_apply, smul_eq_mul]
  field_simp
  ring

private lemma boxMap_boxInv (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) : boxMap c r (boxInv c r z) = z := by
  ext i
  simp only [boxInv, boxMap, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, Pi.one_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp
  ring

private lemma continuous_boxInv (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Continuous (boxInv c r) := by
  unfold boxInv
  fun_prop

private lemma boxMap_sub (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (u v : Fin d → ℝ) :
    boxMap c r u - boxMap c r v = (2 * r) • WithLp.toLp 2 (u - v) := by
  ext i
  simp only [boxMap, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  ring

private lemma norm_toLp_le (w : Fin d → ℝ) : ‖WithLp.toLp 2 w‖ ≤ √d * ‖w‖ := by
  have h := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d ↦ ℝ)).dist_le_mul w 0
  simpa [Real.sqrt_eq_rpow] using h

private lemma norm_le_norm_toLp (w : Fin d → ℝ) : ‖w‖ ≤ ‖WithLp.toLp 2 w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2 w) i

private lemma dist_boxMap_le (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (u v : Fin d → ℝ) : dist (boxMap c r u) (boxMap c r v) ≤ 2 * r * √d * dist u v := by
  rw [dist_eq_norm, boxMap_sub, norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm,
    mul_assoc (2 * r)]
  exact mul_le_mul_of_nonneg_left (norm_toLp_le _) (by positivity)

private lemma dist_le_dist_boxMap (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (u v : Fin d → ℝ) : dist u v ≤ (2 * r)⁻¹ * dist (boxMap c r u) (boxMap c r v) := by
  rw [dist_eq_norm (boxMap c r u), boxMap_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel_left₀ (by positivity), dist_eq_norm]
  exact norm_le_norm_toLp _

private lemma dist_boxMap_center_le (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    {u : Fin d → ℝ} (hu : u ∈ unitBox d) : dist (boxMap c r u) c ≤ r * √d := by
  have h1 : ‖(2 : ℝ) • u - 1‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    have h0 : 0 ≤ u i := hu.1 i
    have h1 : u i ≤ 1 := hu.2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [dist_eq_norm, boxMap, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ((norm_toLp_le _).trans ?_) hr
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1

private lemma image_boxMap (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≠ 0)
    (s : Set (Fin d → ℝ)) : boxMap c r '' s = boxInv c r ⁻¹' s :=
  congrFun (image_eq_preimage_of_inverse (boxInv_boxMap c hr) (boxMap_boxInv c hr)) s

private lemma volume_image_boxMap (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
    volume (boxMap c r '' s) = ENNReal.ofReal ((2 * r) ^ d) * volume s := by
  have h : boxMap c r '' s = (fun z ↦ -(c - r • WithLp.toLp 2 1) + z) ⁻¹'
      ((2 * r) • (WithLp.ofLp ⁻¹' s : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [image_boxMap c hr.ne']
    ext z
    rw [mem_preimage, mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (by positivity), mem_preimage]
    congr! 1
    ext i
    simp only [boxInv, WithLp.ofLp_sub, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
      PiLp.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul]
    field_simp
    ring
  rw [h, measure_preimage_add, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity),
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hs.nullMeasurableSet]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] in
/-- Step (a): the chart is Lipschitz on a ball around its centre. -/
private lemma exists_ball_lipschitzOnWith_extChartAt
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] (p : M) :
    ∃ ρ > 0, ∃ C : ℝ≥0, Metric.ball p ρ ⊆ (extChartAt (𝓡 d) p).source ∧
      LipschitzOnWith C (extChartAt (𝓡 d) p) (Metric.ball p ρ) := by
  obtain ⟨U, hU, hpU, C, hC⟩ :=
    TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt (I := 𝓡 d) p
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (hU.inter (isOpen_extChartAt_source (I := 𝓡 d) p)) p
    ⟨hpU, mem_extChartAt_source p⟩
  exact ⟨ρ, hρ, C, h.trans inter_subset_right, hC.mono (h.trans inter_subset_left)⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] in
/-- Step (b): the inverse chart is Lipschitz on a closed ball of coordinates. -/
private lemma exists_closedBall_lipschitzOnWith_symm
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] (p : M) :
    ∃ R > 0, ∃ C : ℝ≥0, Metric.closedBall (extChartAt (𝓡 d) p p) R ⊆ (extChartAt (𝓡 d) p).target ∧
      LipschitzOnWith C (extChartAt (𝓡 d) p).symm
        (Metric.closedBall (extChartAt (𝓡 d) p p) R) := by
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 d) p).mem_nhds (mem_extChartAt_target p))
  obtain ⟨C, hC⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_extChartAt_symm_of_isCompact (I := 𝓡 d) p
      (isCompact_closedBall _ _) h
  exact ⟨R, hR, C, h, hC⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 d) M] in
/-- The density `√det(g_ij)` is bounded above and below on a compact set of coordinates. -/
private lemma exists_density_bounds (p : M) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKt : K ⊆ (extChartAt (𝓡 d) p).target) :
    ∃ m₁ > 0, ∃ m₂ > 0, ∀ z ∈ K, √(metricMatrix d p z).det ∈ Icc m₁ m₂ := by
  have heq : EqOn (fun z ↦ TauCeti.EuclideanSpace.finBasisAddHaarFactor d *
      TauCeti.chartVolumeDensity (I := 𝓡 d) p ((extChartAt (𝓡 d) p).symm z))
      (fun z ↦ √(metricMatrix d p z).det) K := fun z hz ↦ by
    simp only [← stdChartVolumeDensity_eq_sqrt_det_metricMatrix p (hKt hz),
      TauCeti.stdChartVolumeDensity_def]
  have hc : ContinuousOn (fun z ↦ √(metricMatrix d p z).det) K :=
    (continuousOn_const.mul
      ((TauCeti.continuousOn_chartVolumeDensity_extChartAt_symm (I := 𝓡 d) p).mono hKt)).congr
      heq.symm
  have hpos : ∀ z ∈ K, 0 < √(metricMatrix d p z).det := fun z hz ↦ by
    refine lt_of_lt_of_eq ?_ (heq hz)
    refine mul_pos (TauCeti.EuclideanSpace.finBasisAddHaarFactor_pos d)
      (TauCeti.chartVolumeDensity_pos p ?_)
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 d) p).map_target (hKt hz)
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hc
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKne hc
  exact ⟨_, hpos a ha, _, hpos b hb, fun z hz ↦ ⟨hmin hz, hmax hz⟩⟩

omit [CompactSpace M] [IsRiemannianManifold (𝓡 d) M] in
/-- Step (e): the volume of the images of the sets of the box. -/
private lemma exists_measure_image_bounds {V : Measure M} (hV : IsRiemannianVolume d V) (p : M)
    {r R : ℝ} (hr : 0 < r)
    (hR : Metric.closedBall (extChartAt (𝓡 d) p p) R ⊆ (extChartAt (𝓡 d) p).target)
    (hθ : ∀ u ∈ unitBox d, boxMap (extChartAt (𝓡 d) p p) r u ∈
      Metric.closedBall (extChartAt (𝓡 d) p p) R) :
    ∃ a > 0, ∃ b > 0, ∀ s ⊆ unitBox d, MeasurableSet s →
      let ψ := (extChartAt (𝓡 d) p).symm ∘ boxMap (extChartAt (𝓡 d) p p) r
      V (ψ '' s) ≤ ENNReal.ofReal a * volume s ∧ volume s ≤ ENNReal.ofReal b * V (ψ '' s) := by
  set e := extChartAt (𝓡 d) p with he
  set c := e p
  have h0 : (0 : Fin d → ℝ) ∈ unitBox d := ⟨le_rfl, zero_le_one⟩
  obtain ⟨m₁, hm₁, m₂, hm₂, hg⟩ := exists_density_bounds p (isCompact_closedBall c R)
    ⟨_, hθ 0 h0⟩ hR
  refine ⟨m₂ * (2 * r) ^ d, by positivity, (m₁ * (2 * r) ^ d)⁻¹, by positivity,
    fun s hs hsm ↦ ?_⟩
  intro ψ
  have hT : boxMap c r '' s ⊆ Metric.closedBall c R := image_subset_iff.2 fun u hu ↦ hθ u (hs hu)
  have hTm : MeasurableSet (boxMap c r '' s) := by
    rw [image_boxMap c hr.ne']
    exact (continuous_boxInv c r).measurable hsm
  have himg : ψ '' s = e.symm '' (boxMap c r '' s) := image_comp _ _ _
  have hsrc : e.symm '' (boxMap c r '' s) ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) p).source := by
    rw [← extChartAt_source (𝓡 d)]
    exact image_subset_iff.2 fun z hz ↦ e.map_target (hR (hT hz))
  have hm : MeasurableSet (e.symm '' (boxMap c r '' s)) := by
    rw [e.symm_image_eq_source_inter_preimage (hT.trans hR), inter_comm]
    exact (continuousOn_extChartAt p).measurableSet_preimage_inter
      (isOpen_extChartAt_source p).measurableSet hTm
  have hback : e '' (e.symm '' (boxMap c r '' s)) = boxMap c r '' s :=
    e.image_symm_image_of_subset_target (hT.trans hR)
  have hVs : V (ψ '' s) = ∫⁻ z in boxMap c r '' s, ENNReal.ofReal √(metricMatrix d p z).det := by
    rw [himg, hV p _ hm hsrc, ← he, hback]
  have hup : V (ψ '' s) ≤ ENNReal.ofReal m₂ * volume (boxMap c r '' s) := by
    rw [hVs, ← setLIntegral_const]
    exact setLIntegral_mono' hTm fun z hz ↦ ENNReal.ofReal_le_ofReal (hg z (hT hz)).2
  have hlow : ENNReal.ofReal m₁ * volume (boxMap c r '' s) ≤ V (ψ '' s) := by
    rw [hVs, ← setLIntegral_const]
    exact setLIntegral_mono' hTm fun z hz ↦ ENNReal.ofReal_le_ofReal (hg z (hT hz)).1
  rw [volume_image_boxMap c hr hsm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hup hlow
  refine ⟨hup, ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hlow _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M] in
/-- Step (c): a small cube of coordinates lies in the ball of step (b), and the inverse chart sends
it into the ball of radius `ρ / 2`. -/
private lemma exists_radius (hd : 0 < d) (p : M) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) {C : ℝ≥0}
    (hC : LipschitzOnWith C (extChartAt (𝓡 d) p).symm
      (Metric.closedBall (extChartAt (𝓡 d) p p) R)) :
    ∃ r > 0, (∀ u ∈ unitBox d, boxMap (extChartAt (𝓡 d) p p) r u ∈
        Metric.closedBall (extChartAt (𝓡 d) p p) R) ∧
      ∀ u ∈ unitBox d,
        dist ((extChartAt (𝓡 d) p).symm (boxMap (extChartAt (𝓡 d) p p) r u)) p < ρ / 2 := by
  set e := extChartAt (𝓡 d) p
  set c := e p
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set δ := min R (ρ / (2 * (C + 1)))
  have hδ0 : 0 < δ := lt_min hR (by positivity)
  set r := δ / √d
  have hr : 0 < r := div_pos hδ0 hsd
  have hrd : r * √d = δ := div_mul_cancel₀ _ hsd.ne'
  have hθ : ∀ u ∈ unitBox d, boxMap c r u ∈ Metric.closedBall c R := fun u hu ↦
    Metric.mem_closedBall.2 <|
      (dist_boxMap_center_le c hr.le hu).trans (hrd.le.trans (min_le_left _ _))
  refine ⟨r, hr, hθ, fun u hu ↦ ?_⟩
  have h1 := hC.dist_le_mul _ (hθ u hu) c (Metric.mem_closedBall_self hR.le)
  rw [show e.symm c = p from e.left_inv (mem_extChartAt_source p)] at h1
  refine h1.trans_lt ?_
  have h2 : dist (boxMap c r u) c ≤ ρ / (2 * (C + 1)) :=
    (dist_boxMap_center_le c hr.le hu).trans (hrd.le.trans (min_le_right _ _))
  refine (mul_le_mul_of_nonneg_left h2 C.coe_nonneg).trans_lt ?_
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- A box of side at most `1` fits in the unit box. -/
private lemma radius_le_half (hd : 0 < d) {u : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall u r ⊆ unitBox d) : r ≤ 1 / 2 := by
  let i : Fin d := ⟨0, hd⟩
  have hmem : ∀ t : ℝ, |t| ≤ r → Function.update u i (u i + t) ∈ unitBox d := fun t ht ↦ by
    refine h ((dist_pi_le_iff hr).2 fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj
    · simpa [Real.dist_eq] using ht
    · simpa [hj] using hr
  have h1 := (hmem r (abs_of_nonneg hr).le).2 i
  have h2 := (hmem (-r) (by rw [abs_neg, abs_of_nonneg hr])).1 i
  simp only [Function.update_self, Pi.one_apply, Pi.zero_apply] at h1 h2
  linarith

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M] in
/-- Step (d): the points outside the image of the box are far from the images of its cubes. -/
private lemma le_dist_of_notMem_image (hd : 0 < d) (p : M) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {C : ℝ≥0} (hsrc : Metric.ball p ρ ⊆ (extChartAt (𝓡 d) p).source)
    (hC : LipschitzOnWith C (extChartAt (𝓡 d) p) (Metric.ball p ρ))
    (hθ : ∀ u ∈ unitBox d, boxMap (extChartAt (𝓡 d) p p) r u ∈ (extChartAt (𝓡 d) p).target)
    (hψ : ∀ u ∈ unitBox d,
      dist ((extChartAt (𝓡 d) p).symm (boxMap (extChartAt (𝓡 d) p p) r u)) p < ρ / 2)
    {u : Fin d → ℝ} (hu : u ∈ unitBox d) {t : ℝ} (ht : Metric.closedBall u t ⊆ unitBox d) {y : M}
    (hy : y ∉ (extChartAt (𝓡 d) p).symm ∘ boxMap (extChartAt (𝓡 d) p p) r '' unitBox d) :
    t ≤ (ρ⁻¹ + (2 * r)⁻¹ * C) *
      dist ((extChartAt (𝓡 d) p).symm (boxMap (extChartAt (𝓡 d) p p) r u)) y := by
  set e := extChartAt (𝓡 d) p
  set c := e p
  set x := e.symm (boxMap c r u) with hx
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact ht0.le.trans (by positivity)
  have ht2 := radius_le_half hd ht0 ht
  rw [add_mul]
  rcases le_or_gt ρ (dist y p) with hfar | hnear
  · have h1 : ρ / 2 ≤ dist x y := by
      have := dist_triangle y x p
      have := hψ u hu
      rw [dist_comm x y]
      linarith
    refine le_add_of_le_of_nonneg (ht2.trans ?_) (by positivity)
    rw [inv_mul_eq_div, le_div_iff₀ hρ]
    linarith
  · have hyb : y ∈ Metric.ball p ρ := hnear
    have hxb : x ∈ Metric.ball p ρ := (hψ u hu).trans (by linarith)
    set v := boxInv c r (e y)
    have hθv : boxMap c r v = e y := boxMap_boxInv c hr.ne' _
    have hvB : v ∉ unitBox d := fun h ↦ hy ⟨v, h, by
      rw [Function.comp_apply, hθv, e.left_inv (hsrc hyb)]⟩
    have htv : t < dist u v := by
      rw [dist_comm]
      exact lt_of_not_ge fun h ↦ hvB (ht h)
    refine le_add_of_nonneg_of_le (by positivity) (htv.le.trans ?_)
    refine (dist_le_dist_boxMap c hr u v).trans ?_
    rw [mul_assoc, hθv, ← e.right_inv (hθ u hu), ← hx]
    exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x hxb y hyb) (by positivity)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M] [IsManifold (𝓡 d) ∞ M] in
/-- Step (f): the centre of the chart is in the interior of the image of the box. -/
private lemma mem_interior_image_box (p : M) {r : ℝ} (hr : 0 < r) :
    p ∈ interior ((extChartAt (𝓡 d) p).symm ∘ boxMap (extChartAt (𝓡 d) p p) r '' unitBox d) := by
  set e := extChartAt (𝓡 d) p
  set c := e p
  set h : Fin d → ℝ := fun _ ↦ 1 / 2
  have hO : IsOpen (e.source ∩ e ⁻¹' (boxInv c r ⁻¹' Metric.ball h (1 / 2))) :=
    isOpen_extChartAt_preimage' p (Metric.isOpen_ball.preimage (continuous_boxInv c r))
  refine interior_maximal ?_ hO ⟨mem_extChartAt_source p, ?_⟩
  · rintro x ⟨hx, hxb⟩
    refine ⟨boxInv c r (e x), ?_, by
      rw [Function.comp_apply, boxMap_boxInv c hr.ne', e.left_inv hx]⟩
    have hb : ∀ i, dist (boxInv c r (e x) i) (1 / 2) ≤ 1 / 2 := fun i ↦
      (dist_le_pi_dist _ h i).trans (le_of_lt hxb)
    simp only [Real.dist_eq, abs_le] at hb
    exact ⟨fun i ↦ show 0 ≤ boxInv c r (e x) i by linarith [(hb i).1],
      fun i ↦ show boxInv c r (e x) i ≤ 1 by linarith [(hb i).2]⟩
  · have : boxInv c r c = h := by
      ext i
      simp [boxInv, h]
    simp only [mem_preimage]
    rw [show e p = c from rfl, this]
    exact Metric.mem_ball_self (by norm_num)

omit [CompactSpace M] in
/-- Every point has a chart from the unit box as in the definition of `BoxAtlas`, and the point is
in the interior of its image. -/
theorem exists_box_chart (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V) (p : M) :
    ∃ (ψ : (Fin d → ℝ) → M) (C : ℝ≥0), 0 < C ∧ LipschitzOnWith C ψ (unitBox d) ∧
      (∀ u ∈ unitBox d, ∀ v ∈ unitBox d, dist u v ≤ C * dist (ψ u) (ψ v)) ∧
      (∀ u ∈ unitBox d, ∀ r : ℝ, Metric.closedBall u r ⊆ unitBox d →
        ∀ y ∉ ψ '' unitBox d, r ≤ C * dist (ψ u) y) ∧
      (∀ s ⊆ unitBox d, MeasurableSet s → V (ψ '' s) ≤ C * volume s) ∧
      (∀ s ⊆ unitBox d, MeasurableSet s → volume s ≤ C * V (ψ '' s)) ∧
      p ∈ interior (ψ '' unitBox d) := by
  obtain ⟨ρ, hρ, C₂, hsrc, hC₂⟩ := exists_ball_lipschitzOnWith_extChartAt (d := d) p
  obtain ⟨R, hR, C₁, hRt, hC₁⟩ := exists_closedBall_lipschitzOnWith_symm (d := d) p
  set e := extChartAt (𝓡 d) p
  set c := e p
  obtain ⟨r, hr, hθ, hψp⟩ := exists_radius hd p hρ hR hC₁
  have hθt : ∀ u ∈ unitBox d, boxMap c r u ∈ e.target := fun u hu ↦ hRt (hθ u hu)
  set ψ := e.symm ∘ boxMap c r with hψdef
  have hψb : ∀ u ∈ unitBox d, ψ u ∈ Metric.ball p ρ := fun u hu ↦
    (hψp u hu).trans (by linarith)
  obtain ⟨a, ha, b, hb, hvol⟩ := exists_measure_image_bounds hV p hr hRt hθ
  set L₁ : ℝ := C₁ * (2 * r * √d) with hL₁
  set L₂ : ℝ := (2 * r)⁻¹ * C₂ with hL₂
  set C : ℝ := L₁ + L₂ + (ρ⁻¹ + L₂) + a + b
  have hL₁0 : 0 ≤ L₁ := by positivity
  have hL₂0 : 0 ≤ L₂ := by positivity
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hC0 : 0 < C := by positivity
  have hCc : (C.toNNReal : ℝ) = C := Real.coe_toNNReal C hC0.le
  refine ⟨ψ, C.toNNReal, Real.toNNReal_pos.2 hC0, ?_, ?_, ?_, ?_, ?_,
    mem_interior_image_box p hr⟩
  · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [hCc]
    calc dist (ψ u) (ψ v) ≤ C₁ * dist (boxMap c r u) (boxMap c r v) :=
          hC₁.dist_le_mul _ (hθ u hu) _ (hθ v hv)
      _ ≤ C₁ * (2 * r * √d * dist u v) :=
          mul_le_mul_of_nonneg_left (dist_boxMap_le c hr.le u v) C₁.coe_nonneg
      _ = L₁ * dist u v := by rw [hL₁]; ring
      _ ≤ C * dist u v := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · intro u hu v hv
    rw [hCc]
    have h1 : dist (boxMap c r u) (boxMap c r v) ≤ C₂ * dist (ψ u) (ψ v) := by
      have := hC₂.dist_le_mul _ (hψb u hu) _ (hψb v hv)
      rwa [hψdef, Function.comp_apply, Function.comp_apply, e.right_inv (hθt u hu),
        e.right_inv (hθt v hv)] at this
    calc dist u v ≤ (2 * r)⁻¹ * dist (boxMap c r u) (boxMap c r v) := dist_le_dist_boxMap c hr u v
      _ ≤ (2 * r)⁻¹ * (C₂ * dist (ψ u) (ψ v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L₂ * dist (ψ u) (ψ v) := by rw [hL₂]; ring
      _ ≤ C * dist (ψ u) (ψ v) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · intro u hu t ht y hy
    rw [hCc]
    refine (le_dist_of_notMem_image hd p hr hρ hsrc hC₂ hθt hψp hu ht hy).trans ?_
    exact mul_le_mul_of_nonneg_right (show ρ⁻¹ + L₂ ≤ C by linarith) dist_nonneg
  · intro s hs hsm
    refine (hvol s hs hsm).1.trans (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (show a ≤ C by linarith)
  · intro s hs hsm
    refine (hvol s hs hsm).2.trans (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (show b ≤ C by linarith)

/-- A compact Riemannian manifold has a finite box atlas. -/
theorem exists_boxAtlas (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V) :
    ∃ N : ℕ, Nonempty (BoxAtlas d M V (Fin N)) := by
  choose ψ C _ hlip hinv hout hup hlow hint using exists_box_chart hd hV
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p ↦ interior (ψ p '' unitBox d)) (fun _ ↦ isOpen_interior)
    (fun p _ ↦ mem_iUnion.2 ⟨p, hint p⟩)
  set q : Fin t.card → M := fun i ↦ (t.equivFin.symm i : M) with hq
  set Λ : ℝ≥0 := 1 + ∑ i, C (q i)
  have hle : ∀ i, C (q i) ≤ Λ := fun i ↦
    le_add_left (Finset.single_le_sum (f := fun i ↦ C (q i)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ i))
  set O : Fin t.card → Set M := fun i ↦ interior (ψ (q i) '' unitBox d) with hO
  have hcover : ∀ x, ∃ i, x ∈ O i := fun x ↦ by
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨t.equivFin ⟨p, hp⟩, by simpa [hO, hq] using hx⟩
  have hpos : ∀ i j, (O i ∩ O j).Nonempty →
      0 < V (ψ (q i) '' unitBox d ∩ ψ (q j) '' unitBox d) := fun i j h ↦ by
    rw [hV.eq_riemannianVolume]
    exact ((isOpen_interior.inter isOpen_interior).measure_pos _ h).trans_le
      (measure_mono (inter_subset_inter interior_subset interior_subset))
  refine ⟨t.card, ⟨{
    ψ := fun i ↦ ψ (q i)
    Λ := Λ
    Λ_pos := by positivity
    lipschitzOnWith := fun i ↦ (hlip (q i)).weaken (hle i)
    dist_le := fun i u hu v hv ↦ (hinv (q i) u hu v hv).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hle i)) dist_nonneg)
    le_dist_of_notMem := fun i u hu r hr y hy ↦ (hout (q i) u hu r hr y hy).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hle i)) dist_nonneg)
    iUnion_eq := eq_univ_of_forall fun x ↦ by
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.2 ⟨i, interior_subset hi⟩
    measure_image_le := fun i s hs hsm ↦ (hup (q i) s hs hsm).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (hle i)) _)
    volume_le := fun i s hs hsm ↦ (hlow (q i) s hs hsm).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (hle i)) _)
    chain := fun j k ↦ ?_ }⟩⟩
  set J : Set (Fin t.card) := {i | Relation.ReflTransGen
    (fun i i' ↦ 0 < V (ψ (q i) '' unitBox d ∩ ψ (q i') '' unitBox d)) j i}
  have := preconnectedSpace_of_isRiemannianManifold d M
  by_contra hk
  have hdisj : Disjoint (⋃ i ∈ J, O i) (⋃ i ∈ Jᶜ, O i) := by
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    obtain ⟨i', hi', hxi'⟩ := mem_iUnion₂.1 hx'
    exact hi' (Relation.ReflTransGen.tail hi (hpos i i' ⟨x, hxi, hxi'⟩))
  have hsub : (univ : Set M) ⊆ (⋃ i ∈ J, O i) ∪ ⋃ i ∈ Jᶜ, O i := fun x _ ↦ by
    obtain ⟨i, hi⟩ := hcover x
    rcases em (i ∈ J) with h | h
    · exact Or.inl (mem_iUnion₂.2 ⟨i, h, hi⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩)
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_univ _ _
    (isOpen_biUnion fun _ _ ↦ isOpen_interior) (isOpen_biUnion fun _ _ ↦ isOpen_interior) hsub
    ⟨q j, mem_univ _, mem_iUnion₂.2 ⟨j, Relation.ReflTransGen.refl, hint _⟩⟩
    ⟨q k, mem_univ _, mem_iUnion₂.2 ⟨k, hk, hint _⟩⟩
  exact Set.disjoint_left.1 hdisj hx hx'

/-- **Theorem 2.** Let `M` be a compact (connected) smooth Riemannian manifold of dimension `d`,
without boundary, with volume `V`. For every continuous function `f` on `M` with zero mean,
`W₁(f⁺, f⁻) H^{d-1}(Z(f)) (‖f‖_∞ / ‖f‖₁)^{2 - 1/d} ≥ C ‖f‖₁`, with `C > 0` that depends only on
`M`. -/
theorem theorem2 (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C(M, ℝ), ∫ x, f x ∂V = 0 →
      ENNReal.ofReal (C * ∫ x, |f x| ∂V) ≤
        transportCost V f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ x, |f x| ∂V) ^ (2 - 1 / d : ℝ)) := by
  obtain ⟨N, ⟨A⟩⟩ := exists_boxAtlas hd hV
  exact A.uncertainty hd

end VasersteinUncertainty
