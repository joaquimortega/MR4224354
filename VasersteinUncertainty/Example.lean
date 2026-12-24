/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.UnitCube

/-!
# Proposition 5: an example

The function `f_ε(x) = h_ε(x_d)`. The dimension is `d = n + 1` and `x_d` is `x (Fin.last n)`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

/-- The height of the graph of `|h_ε|` at distance `t` from the point `1/2`, away from `1/2`: the
descending side of the peak and the level `ε²`. -/
@[expose] def peakHeight (ε t : ℝ) : ℝ := max (ε ^ 2) (2 / ε - 2 * |t| / ε ^ 2)

/-- The function `h_ε` of the picture: it goes from `0` at `1/2` to `1/ε` at `1/2 + ε/2`, then down
to the level `ε²`, which it keeps until `1`; and `h_ε(1 - t) = -h_ε(t)`. -/
@[expose] def exampleProfile (ε t : ℝ) : ℝ :=
  max (-peakHeight ε (t - 1 / 2)) (min (2 * (t - 1 / 2) / ε ^ 2) (peakHeight ε (t - 1 / 2)))

/-- `h_ε` is continuous. -/
theorem continuous_exampleProfile (ε : ℝ) : Continuous (exampleProfile ε) := by
  sorry

/-- The function `f_ε(x) = h_ε(x_d)` on the unit cube. -/
@[expose] def exampleFun (n : ℕ) (ε : ℝ) : C(unitCube (n + 1), ℝ) where
  toFun x := exampleProfile ε (x.val (Fin.last n))
  continuous_toFun := by
    have := continuous_exampleProfile ε
    fun_prop

/-- `f_ε` has zero mean. -/
theorem integral_exampleFun (n : ℕ) (ε : ℝ) : ∫ x, exampleFun n ε x ∂cubeVolume (n + 1) = 0 := by
  sorry

/-- **Proposition 5 (i)**: `‖f_ε‖_∞ = 1/ε`. -/
theorem norm_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ‖exampleFun n ε‖ = 1 / ε := by
  sorry

/-- **Proposition 5 (i)**: `1 ≤ ‖f_ε‖₁ ≤ 1 + ε²`. -/
theorem integral_abs_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    1 ≤ ∫ x, |exampleFun n ε x| ∂cubeVolume (n + 1) ∧
      ∫ x, |exampleFun n ε x| ∂cubeVolume (n + 1) ≤ 1 + ε ^ 2 := by
  sorry

/-- **Proposition 5 (ii)**: `Z(f_ε) = {x : x_d = 1/2}`. -/
theorem zeroSet_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    zeroSet (exampleFun n ε) = {x | x.val (Fin.last n) = 1 / 2} := by
  sorry

/-- **Proposition 5 (ii)**: `H^{d-1}(Z(f_ε)) = 1`. -/
theorem hausdorffMeasure_zeroSet_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    μHE[n] (zeroSet (exampleFun n ε)) = 1 := by
  sorry

/-- **Proposition 5 (iii)**: `ε/2 ≤ W₁(f_ε⁺, f_ε⁻) ≤ ε/2 + ε²/4`. -/
theorem vaserstein_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ENNReal.ofReal (ε / 2) ≤
        transportCost (cubeVolume (n + 1)) (exampleFun n ε) ∧
      transportCost (cubeVolume (n + 1)) (exampleFun n ε) ≤
        ENNReal.ofReal (ε / 2 + ε ^ 2 / 4) := by
  sorry

/-- **Proposition 5.** The inequality of Theorem 1 does not hold with an exponent `α < 1`. -/
theorem proposition5 {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : α < 1) :
    ¬∃ C : ℝ, 0 < C ∧ ∀ f : C(unitCube d, ℝ), ∫ x, f x ∂cubeVolume d = 0 →
      ENNReal.ofReal (C * ∫ x, |f x| ∂cubeVolume d) ≤
        transportCost (cubeVolume d) f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ x, |f x| ∂cubeVolume d) ^ α) := by
  sorry

/-- **The remark after Proposition 5**: the inequality `W₁(f⁺, f⁻) H^{d-1}(Z(f)) ‖f‖_∞ ≥ C ‖f‖₁²`,
which is (1) for `d = 2`, does not hold with `C > 1/2`. (The paper says `C > 1`.) -/
theorem remark_best_constant {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 1 / 2 < C) :
    ¬∀ f : C(unitCube d, ℝ), ∫ x, f x ∂cubeVolume d = 0 →
      ENNReal.ofReal (C * (∫ x, |f x| ∂cubeVolume d) ^ 2) ≤
        transportCost (cubeVolume d) f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ‖f‖ := by
  sorry

end VasersteinUncertainty
