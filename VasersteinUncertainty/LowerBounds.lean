/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Selection
public import VasersteinUncertainty.Transport

/-!
# The lower bounds for the zero set and for the transport

Propositions 3 and 4 for the cubes of the corrigendum, and the end of the proof of Theorem 1.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace VasersteinUncertainty

namespace BoxAtlas

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {V : Measure M} {κ : Type*} [Finite κ]

/-- **Proposition 3.** `H^{d-1}(Z(f)) ≥ c (‖f‖₁ / ‖f‖_∞)^{(d-1)/d} ∑ l(Q)^{d-1}`, where the sum is
over disjoint cubes that are in the limit case or are the whole box; `d = n + 1`. -/
theorem proposition3 {n : ℕ} (A : BoxAtlas (n + 1) M V κ) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : C(M, ℝ), ∫ y, f y ∂V = 0 → 0 < ∫ y, |f y| ∂V →
      ∀ (k : κ) (s : Set (Fin (n + 1) → ℝ)) (l : (Fin (n + 1) → ℝ) → ℝ), s ⊆ unitBox (n + 1) →
      (∀ x ∈ s, 0 < l x ∧ l x ≤ 2) → (s.PairwiseDisjoint fun x ↦ closedBall x (l x / 2)) →
      (∀ x ∈ s, l x = 2 ∨
        IsThreshold V (balanceConst (n + 1) κ V f) f (A.cube k x (l x))) →
      c * ENNReal.ofReal (((∫ y, |f y| ∂V) / ‖f‖) ^ ((n : ℝ) / (n + 1))) *
          ∑' x : s, ENNReal.ofReal (l x ^ n) ≤ μH[n] (zeroSet f) := by
  sorry

omit [CompactSpace M] [Finite κ] in
/-- The transport out of one cube: if `ν ≤ ‖f‖_∞ V` is a measure on the cube `S` of side `l`, then
`∫ d(y, M ∖ S) dν(y) ≥ c ν(S)² / (‖f‖_∞ l^{d-1})`, by the formula with the distribution function. -/
theorem exists_mul_sq_le_lintegral_infEDist {n : ℕ} (A : BoxAtlas (n + 1) M V κ) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (k : κ), ∀ x ∈ unitBox (n + 1), ∀ l : ℝ, 0 < l → l ≤ 2 →
      ∀ F : ℝ≥0, 0 < F → ∀ ν : Measure M, ν ≤ (F : ℝ≥0∞) • V.restrict (A.cube k x l) →
      c * ν univ ^ 2 / (F * ENNReal.ofReal (l ^ n)) ≤ ∫⁻ y, infEDist y (A.cube k x l)ᶜ ∂ν := by
  sorry

/-- **Proposition 4.** `W₁(f⁺, f⁻) ≥ (c / ‖f‖_∞) ∑ (∫_Q |f|)² / l(Q)^{d-1}`, where the sum is over
disjoint, full and unbalanced cubes; `d = n + 1`. -/
theorem proposition4 {n : ℕ} (A : BoxAtlas (n + 1) M V κ) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : C(M, ℝ), 0 < ∫ y, |f y| ∂V →
      ∀ (k : κ) (s : Set (Fin (n + 1) → ℝ)) (l : (Fin (n + 1) → ℝ) → ℝ), s ⊆ unitBox (n + 1) →
      (∀ x ∈ s, 0 < l x ∧ l x ≤ 2) → (s.PairwiseDisjoint fun x ↦ closedBall x (l x / 2)) →
      (∀ x ∈ s, IsFull (n + 1) κ V f (A.cube k x (l x))) →
      (∀ x ∈ s, IsUnbalanced V (balanceConst (n + 1) κ V f) f (A.cube k x (l x))) →
      c * ENNReal.ofReal ‖f‖⁻¹ *
          ∑' x : s, ENNReal.ofReal ((∫ y in A.cube k x (l x), |f y| ∂V) ^ 2 / l x ^ n) ≤
        transportCost V f := by
  sorry

/-- **The uncertainty principle in a space with a box atlas.** -/
theorem uncertainty {d : ℕ} (A : BoxAtlas d M V κ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C(M, ℝ), ∫ y, f y ∂V = 0 →
      ENNReal.ofReal (C * ∫ y, |f y| ∂V) ≤
        transportCost V f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ y, |f y| ∂V) ^ (2 - 1 / d : ℝ)) := by
  sorry

end BoxAtlas

end VasersteinUncertainty
