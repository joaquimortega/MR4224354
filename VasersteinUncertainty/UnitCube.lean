/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.LowerBounds

/-!
# Theorem 1
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

/-- The unit cube is compact. -/
instance compactSpace_unitCube (d : ℕ) : CompactSpace (unitCube d) := by
  sorry

/-- The unit cube is covered by one box. -/
theorem nonempty_boxAtlas_unitCube (d : ℕ) :
    Nonempty (BoxAtlas d (unitCube d) (cubeVolume d) Unit) := by
  sorry

/-- **Theorem 1** (Theorem 1 of the corrigendum). For every continuous function `f` on
`Q₀ = [0, 1]^d` with zero mean,
`W₁(f⁺, f⁻) H^{d-1}(Z(f)) (‖f‖_∞ / ‖f‖₁)^{2 - 1/d} ≥ C ‖f‖₁`, with `C > 0` that depends only on
`d`. -/
theorem theorem1 {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C(unitCube d, ℝ), ∫ x, f x ∂cubeVolume d = 0 →
      ENNReal.ofReal (C * ∫ x, |f x| ∂cubeVolume d) ≤
        transportCost (cubeVolume d) f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ x, |f x| ∂cubeVolume d) ^ (2 - 1 / d : ℝ)) := by
  sorry

end VasersteinUncertainty
