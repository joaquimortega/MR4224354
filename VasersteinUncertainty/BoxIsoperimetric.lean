/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Defs

/-!
# The relative isoperimetric inequality (10) in a box

Let `g` be continuous in a box of `ℝ^{n+1}` with sides between `l/2` and `l`. Then the
`n`-dimensional Hausdorff measure of `{g = 0}` is at least `c min(|{g > 0}|, |{g < 0}|)^{n/(n+1)}`.
The paper quotes (10) for cubes; the corrigendum needs it for the intersection of a cube with `Q₀`.
The distance is the one of the maximum.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

variable {n : ℕ}

/-- The points `u` of the box such that the segment of the box through `u` in the direction `i`
meets `Z`. -/
@[expose] def lineSet (a b : Fin (n + 1) → ℝ) (Z : Set (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) :
    Set (Fin (n + 1) → ℝ) :=
  {u | u ∈ Icc a b ∧ ∃ t ∈ Icc (a i) (b i), Function.update u i t ∈ Z}

/-- The volume of `lineSet` is at most the length of the side times `H^n(Z)`, because the projection
of `Z` in the direction `i` does not increase distances. -/
theorem volume_lineSet_le {a b : Fin (n + 1) → ℝ} {Z : Set (Fin (n + 1) → ℝ)}
    (i : Fin (n + 1)) :
    volume (lineSet a b Z i) ≤ ENNReal.ofReal (b i - a i) * μH[n] Z := by
  have hL : LipschitzWith 1 (fun u : Fin (n + 1) → ℝ ↦ i.removeNth u) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simp only [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).2 fun j ↦ dist_le_pi_dist u v _
  have hsub : lineSet a b Z i ⊆ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹'
      (Icc (a i) (b i) ×ˢ ((fun u : Fin (n + 1) → ℝ ↦ i.removeNth u) '' Z)) := by
    rintro u ⟨hu, t, -, htZ⟩
    refine ⟨⟨hu.1 i, hu.2 i⟩, _, htZ, ?_⟩
    ext j
    simp only [Fin.removeNth, Function.update_of_ne (Fin.succAbove_ne i j)]
    rfl
  refine (measure_mono hsub).trans ?_
  rw [(volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  gcongr
  have h1 : (volume : Measure (Fin n → ℝ)) = μH[(n : ℝ)] := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin n)).symm
  rw [h1]
  simpa using hL.hausdorffMeasure_image_le (d := n) (by positivity) Z

/-- `|A| |B| ≤ ∑_i |{u : the segment in the direction i meets Z}| |Q|`: to go from `u ∈ A` to
`v ∈ B` changing one coordinate at a time, one has to cross `Z`. -/
theorem volume_mul_volume_le {a b : Fin (n + 1) → ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    volume {u ∈ Icc a b | 0 < g u} * volume {u ∈ Icc a b | g u < 0} ≤
      ∑ i, volume (lineSet a b {u ∈ Icc a b | g u = 0} i) * volume (Icc a b) := by
  sorry

/-- **The relative isoperimetric inequality (10)** for the zero set of a continuous function in a
box with sides between `l/2` and `l`. -/
theorem exists_isoperimetric_box (n : ℕ) : ∃ C : ℝ≥0, 0 < C ∧ ∀ (a b : Fin (n + 1) → ℝ) (l : ℝ),
    0 < l → (∀ i, l / 2 ≤ b i - a i ∧ b i - a i ≤ l) → ∀ g : (Fin (n + 1) → ℝ) → ℝ,
    ContinuousOn g (Icc a b) → 0 < volume {u ∈ Icc a b | 0 < g u} →
    0 < volume {u ∈ Icc a b | g u < 0} →
    min (volume {u ∈ Icc a b | 0 < g u}) (volume {u ∈ Icc a b | g u < 0}) ^
      ((n : ℝ) / (n + 1)) ≤ C * μH[n] {u ∈ Icc a b | g u = 0} := by
  sorry

end VasersteinUncertainty
