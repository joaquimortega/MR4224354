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
theorem volume_lineSet_le {a b : Fin (n + 1) → ℝ} {Z : Set (Fin (n + 1) → ℝ)} (hZ : IsCompact Z)
    (hZb : Z ⊆ Icc a b) (i : Fin (n + 1)) :
    volume (lineSet a b Z i) ≤ ENNReal.ofReal (b i - a i) * μH[n] Z := by
  sorry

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
