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

omit [BorelSpace M] in
/-- The volume of the part of the cube with centre `x` in any set `P` is a continuous function of
the side. With `P = {f > 0}` and `P = {f < 0}` this gives the volumes `V_f^±`. -/
theorem continuousOn_measureReal_cube_inter (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ)
    (P : Set M) : ContinuousOn (fun l ↦ V.real (A.cube k x l ∩ P)) (Ioc 0 2) := by
  sorry

omit [BorelSpace M] in
/-- **The stopping time.** If `f(ψ_k(x)) ≠ 0`, there is a side `0 < l ≤ 2` such that the cube with
centre `x` is unbalanced or in the limit case, and it is in the limit case unless it is the
whole box. -/
theorem exists_side (A : BoxAtlas d M V κ) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {f : M → ℝ} (hf : Continuous f) (hfx : f (A.ψ k x) ≠ 0) (K : ℝ) :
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
theorem exists_selection [CompactSpace M] [Finite κ] (A : BoxAtlas d M V κ) (f : C(M, ℝ))
    (hf : 0 < ∫ y, |f y| ∂V) :
    ∃ (k : κ) (s : Set (Fin d → ℝ)) (l : (Fin d → ℝ) → ℝ), s.Countable ∧ s ⊆ unitBox d ∧
      (∀ x ∈ s, 0 < l x ∧ l x ≤ 2) ∧
      (s.PairwiseDisjoint fun x ↦ closedBall x (l x / 2)) ∧
      (∀ x ∈ s, IsFull d κ V f (A.cube k x (l x))) ∧
      (∀ x ∈ s, IsUnbalanced V (balanceConst d κ V f) f (A.cube k x (l x))) ∧
      (∀ x ∈ s, l x = 2 ∨ IsThreshold V (balanceConst d κ V f) f (A.cube k x (l x))) ∧
      (Summable fun x : s ↦ ∫ y in A.cube k x (l x), |f y| ∂V) ∧
      9 / 10 * (∫ y, |f y| ∂V) / familyCount d κ ≤
        ∑' x : s, ∫ y in A.cube k x (l x), |f y| ∂V := by
  sorry

/-- **Lemma 1.** In a full cube with `K V_f^-(S) ≤ V_f^+(S)`: `∫_S f⁻ ≤ (1/9) ∫_S f⁺` and
`∫_S f⁺ ≥ (9/10) ∫_S |f|`. The other case is the same with `-f`. -/
theorem lemma1 [CompactSpace M] [Finite κ] [Nonempty κ] [IsFiniteMeasure V] (f : C(M, ℝ))
    (hf : 0 < ∫ y, |f y| ∂V) {S : Set M} (hfull : IsFull d κ V f S)
    (hunb : balanceConst d κ V f * negVol V f S ≤ posVol V f S) :
    ∫ y in S, max (-f y) 0 ∂V ≤ 1 / 9 * ∫ y in S, max (f y) 0 ∂V ∧
      9 / 10 * ∫ y in S, |f y| ∂V ≤ ∫ y in S, max (f y) 0 ∂V := by
  have hN : MeasurableSet {y | f y < 0} := (isOpen_lt f.continuous continuous_const).measurableSet
  have h4 : ∫ y in S, max (-f y) 0 ∂V ≤ ‖f‖ * negVol V f S := by
    have e : ∫ y in S, {y | f y < 0}.indicator (fun _ ↦ ‖f‖) y ∂V = ‖f‖ * negVol V f S := by
      rw [integral_indicator hN, setIntegral_const, negVol, measureReal_restrict_apply hN,
        inter_comm, smul_eq_mul, mul_comm]
    rw [← e]
    refine integral_mono_of_nonneg (.of_forall fun y ↦ le_max_right _ _)
      ((integrable_const _).indicator hN) (.of_forall fun y ↦ ?_)
    by_cases h : f y < 0
    · simp only [indicator, mem_ofPred_eq, h, ite_true]
      exact max_le ((neg_le_abs _).trans (f.norm_coe_le_norm y)) (norm_nonneg _)
    · simp only [indicator, mem_ofPred_eq, h, ite_false]
      exact max_le (by linarith) le_rfl
  have ip : Integrable (fun y ↦ max (f y) 0) (V.restrict S) :=
    (integrableOn_univ.1
      (ContinuousOn.integrableOn_compact isCompact_univ (by fun_prop))).integrableOn
  have im : Integrable (fun y ↦ max (-f y) 0) (V.restrict S) :=
    (integrableOn_univ.1
      (ContinuousOn.integrableOn_compact isCompact_univ (by fun_prop))).integrableOn
  have sum : ∫ y in S, |f y| ∂V = ∫ y in S, max (f y) 0 ∂V + ∫ y in S, max (-f y) 0 ∂V := by
    rw [← integral_add ip im]; congr 1; ext y
    rcases le_total 0 (f y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  have hV : 0 < V.real univ := by
    refine measureReal_nonneg.lt_of_ne fun h ↦ ?_
    have : V = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff).1 h.symm
    simp [this] at hf
  have hK : 0 < familyCount d κ := by
    have : 0 < Nat.card κ := Nat.card_pos
    unfold familyCount; positivity
  have hle : posVol V f S ≤ V.real S := measureReal_mono inter_subset_left
  unfold IsFull at hfull
  unfold balanceConst at hunb
  set m := ∫ y, |f y| ∂V
  set K₀ := familyCount d κ
  set V₀ := V.real univ
  have k1 : ‖f‖ * negVol V f S ≤ m / (100 * K₀ * V₀) * V.real S := by
    have := hunb.trans hle
    rw [div_mul_eq_mul_div, div_le_iff₀ hf] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have k2 : m / (100 * K₀ * V₀) * V.real S = 1 / 10 * (m / (10 * K₀ * V₀) * V.real S) := by
    field_simp; ring
  constructor <;> linarith

end BoxAtlas

end VasersteinUncertainty
