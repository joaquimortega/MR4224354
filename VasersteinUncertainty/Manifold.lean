/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.LowerBounds
public import VasersteinUncertainty.ManifoldDefs
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Theorem 2: compact Riemannian manifolds

The distance of `M` has finite values, so `M` is connected. This assumption is not written in the
paper, but Theorem 2 needs it.
-/

public section

open MeasureTheory Set Bundle
open scoped ENNReal NNReal Manifold ContDiff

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
  sorry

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
  sorry

/-- A compact Riemannian manifold has a finite box atlas. -/
theorem exists_boxAtlas (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V) :
    ∃ N : ℕ, Nonempty (BoxAtlas d M V (Fin N)) := by
  sorry

/-- **Theorem 2.** Let `M` be a compact (connected) smooth Riemannian manifold of dimension `d`,
without boundary, with volume `V`. For every continuous function `f` on `M` with zero mean,
`W₁(f⁺, f⁻) H^{d-1}(Z(f)) (‖f‖_∞ / ‖f‖₁)^{2 - 1/d} ≥ C ‖f‖₁`, with `C > 0` that depends only on
`M`. -/
theorem theorem2 (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C(M, ℝ), ∫ x, f x ∂V = 0 →
      ENNReal.ofReal (C * ∫ x, |f x| ∂V) ≤
        transportCost V f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ x, |f x| ∂V) ^ (2 - 1 / d : ℝ)) := by
  sorry

end VasersteinUncertainty
