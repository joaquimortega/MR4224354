/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.LowerBounds
public import VasersteinUncertainty.ManifoldDefs
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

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

/-- The Riemannian volume of Tau Ceti satisfies `IsRiemannianVolume`. -/
theorem isRiemannianVolume_riemannianVolume :
    IsRiemannianVolume d (TauCeti.riemannianVolume (𝓡 d) M) := by
  sorry

/-- There is only one Riemannian volume. -/
theorem IsRiemannianVolume.eq_riemannianVolume {V : Measure M} (hV : IsRiemannianVolume d V) :
    V = TauCeti.riemannianVolume (𝓡 d) M := by
  sorry

/-- A Riemannian manifold with a finite distance is connected. -/
theorem preconnectedSpace_of_isRiemannianManifold (d : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M] :
    PreconnectedSpace M := by
  sorry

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
