/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Atlas

/-!
# The selection of the cubes

The stopping time argument of the corrigendum: around almost every point there is a cube which is
just between balanced and unbalanced, and the covering theorem of Besicovitch gives a disjoint
family of full cubes with a fixed part of the mass of `|f|`.
-/

public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace VasersteinUncertainty

namespace BoxAtlas

variable {d : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {V : Measure M}
  {κ : Type*}

/-- `V_f^+(S) = V(S ∩ {f > 0})`, as a real number. -/
@[expose] def posVol (V : Measure M) (f : M → ℝ) (S : Set M) : ℝ := V.real (S ∩ {y | 0 < f y})

/-- `V_f^-(S) = V(S ∩ {f < 0})`, as a real number. -/
@[expose] def negVol (V : Measure M) (f : M → ℝ) (S : Set M) : ℝ := V.real (S ∩ {y | f y < 0})

/-- `S` is unbalanced, or in the limit case, with the constant `K`: one of the two volumes is at
least `K` times the other one, inequalities (6) and (7). -/
@[expose] def IsUnbalanced (V : Measure M) (K : ℝ) (f : M → ℝ) (S : Set M) : Prop :=
  K * negVol V f S ≤ posVol V f S ∨ K * posVol V f S ≤ negVol V f S

/-- The limit case between balanced and unbalanced: one of the inequalities (3) of the
corrigendum is an identity, and both volumes are positive. -/
@[expose] def IsThreshold (V : Measure M) (K : ℝ) (f : M → ℝ) (S : Set M) : Prop :=
  0 < posVol V f S ∧ 0 < negVol V f S ∧
    (posVol V f S = K * negVol V f S ∨ negVol V f S = K * posVol V f S)

/-- The volumes `V_f^±` of the cube with centre `x` are continuous functions of the side. -/
theorem continuousOn_posVol_cube [Finite κ] (A : BoxAtlas d M V κ) (hd : 0 < d) (k : κ)
    {x : Fin d → ℝ} (hx : x ∈ unitBox d) {f : M → ℝ} (hf : Continuous f) :
    ContinuousOn (fun l ↦ posVol V f (A.cube k x l)) (Ioc 0 2) := by
  sorry

/-- **The stopping time.** If `f(ψ_k(x)) ≠ 0`, there is a side `0 < l ≤ 2` such that the cube with
centre `x` is unbalanced or in the limit case, and it is in the limit case unless it is the
whole box. -/
theorem exists_side [Finite κ] (A : BoxAtlas d M V κ) (hd : 0 < d) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {f : M → ℝ} (hf : Continuous f) (hfx : f (A.ψ k x) ≠ 0) {K : ℝ}
    (hK : 1 ≤ K) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 2 ∧ IsUnbalanced V K f (A.cube k x l) ∧
      (l = 2 ∨ IsThreshold V K f (A.cube k x l)) := by
  sorry

/-- The number `#κ · 5^d` of disjoint families of cubes. -/
@[expose] def familyCount (d : ℕ) (κ : Type*) : ℝ := Nat.card κ * 5 ^ d

/-- The constant `K = 100 · #κ · 5^d · V(M) ‖f‖_∞ / ‖f‖₁` of the definition of balanced cubes,
(3) of the corrigendum. In the corrigendum `#κ = V(M) = ‖f‖₁ = 1`. -/
@[expose] def balanceConst (d : ℕ) (κ : Type*) [CompactSpace M] (V : Measure M)
    (f : C(M, ℝ)) : ℝ :=
  100 * familyCount d κ * V.real univ * ‖f‖ / ∫ y, |f y| ∂V

/-- `S` is full: `∫_S |f| ≥ (1 / (10 · #κ · 5^d)) (‖f‖₁ / V(M)) V(S)`. -/
@[expose] def IsFull (d : ℕ) (κ : Type*) (V : Measure M) (f : M → ℝ) (S : Set M) :
    Prop :=
  (∫ y, |f y| ∂V) / (10 * familyCount d κ * V.real univ) * V.real S ≤ ∫ y in S, |f y| ∂V

/-- **The selection of the cubes** (it replaces Proposition 2 and Remark 1). There is a countable
family of cubes `Q_x`, with centres `x ∈ s` in one of the boxes and sides `0 < l(x) ≤ 2`, that are
pairwise disjoint, full, unbalanced, in the limit case unless they are the whole box, and
`∑_x ∫_{Q_x} |f| ≥ (9/10) ‖f‖₁ / (#κ · 5^d)`. -/
theorem exists_selection [CompactSpace M] [Finite κ] (A : BoxAtlas d M V κ) (hd : 0 < d)
    (f : C(M, ℝ)) (hf : 0 < ∫ y, |f y| ∂V) :
    ∃ (k : κ) (s : Set (Fin d → ℝ)) (l : (Fin d → ℝ) → ℝ), s.Countable ∧ s ⊆ unitBox d ∧
      (∀ x ∈ s, 0 < l x ∧ l x ≤ 2) ∧
      (s.PairwiseDisjoint fun x ↦ closedBall x (l x / 2)) ∧
      (∀ x ∈ s, IsFull d κ V f (A.cube k x (l x))) ∧
      (∀ x ∈ s, IsUnbalanced V (balanceConst d κ V f) f (A.cube k x (l x))) ∧
      (∀ x ∈ s, l x = 2 ∨ IsThreshold V (balanceConst d κ V f) f (A.cube k x (l x))) ∧
      9 / 10 * (∫ y, |f y| ∂V) / familyCount d κ ≤
        ∑' x : s, ∫ y in A.cube k x (l x), |f y| ∂V := by
  sorry

/-- **Lemma 1.** In a full cube with `K V_f^-(S) ≤ V_f^+(S)`: `∫_S f⁻ ≤ (1/9) ∫_S f⁺` and
`∫_S f⁺ ≥ (9/10) ∫_S |f|`. The other case is the same with `-f`. -/
theorem lemma1 [CompactSpace M] [Finite κ] (A : BoxAtlas d M V κ) (f : C(M, ℝ))
    (hf : 0 < ∫ y, |f y| ∂V) {S : Set M} (hS : MeasurableSet S) (hfull : IsFull d κ V f S)
    (hunb : balanceConst d κ V f * negVol V f S ≤ posVol V f S) :
    ∫ y in S, max (-f y) 0 ∂V ≤ 1 / 9 * ∫ y in S, max (f y) 0 ∂V ∧
      9 / 10 * ∫ y in S, |f y| ∂V ≤ ∫ y in S, max (f y) 0 ∂V := by
  sorry

end BoxAtlas

end VasersteinUncertainty
