/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.BoxIsoperimetric

/-!
# Spaces covered by finitely many bi-Lipschitz boxes

`Q₀` and the compact Riemannian manifolds are treated together: both are covered by finitely many
bi-Lipschitz images `ψ_k([0, 1]^d)` of the unit box, linked to each other. For `Q₀` there is only
one box and `ψ` is the identity. The proof of Theorem 1 is done in such a space.
-/

public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace VasersteinUncertainty

/-- The unit box `[0, 1]^d` in `Fin d → ℝ`, with the distance of the maximum. -/
@[expose] def unitBox (d : ℕ) : Set (Fin d → ℝ) := Icc 0 1

/-- A finite family of bi-Lipschitz maps `ψ_k` of the unit box into `M`, that cover `M`, for which
`V` is comparable with the Lebesgue measure, and such that any two boxes are linked by a chain of
boxes with intersections of positive measure. -/
structure BoxAtlas (d : ℕ) (M : Type*) [MetricSpace M] [MeasurableSpace M] (V : Measure M)
    (κ : Type*) where
  /-- The maps. -/
  ψ : κ → (Fin d → ℝ) → M
  /-- A constant for all the estimates. -/
  Λ : ℝ≥0
  /-- The constant is positive. -/
  Λ_pos : 0 < Λ
  /-- The maps are Lipschitz. -/
  lipschitzOnWith : ∀ k, LipschitzOnWith Λ (ψ k) (unitBox d)
  /-- The inverse maps are Lipschitz. -/
  dist_le : ∀ k, ∀ u ∈ unitBox d, ∀ v ∈ unitBox d, dist u v ≤ Λ * dist (ψ k u) (ψ k v)
  /-- The points outside a box are not closer than the boundary of the box. -/
  le_dist_of_notMem : ∀ k, ∀ u ∈ unitBox d, ∀ r : ℝ, closedBall u r ⊆ unitBox d →
    ∀ y ∉ ψ k '' unitBox d, r ≤ Λ * dist (ψ k u) y
  /-- The boxes cover the space. -/
  iUnion_eq : ⋃ k, ψ k '' unitBox d = univ
  /-- `V` is at most a constant times the Lebesgue measure. -/
  measure_image_le : ∀ k, ∀ s ⊆ unitBox d, MeasurableSet s → V (ψ k '' s) ≤ Λ * volume s
  /-- The Lebesgue measure is at most a constant times `V`. -/
  volume_le : ∀ k, ∀ s ⊆ unitBox d, MeasurableSet s → volume s ≤ Λ * V (ψ k '' s)
  /-- Any two boxes are linked by a chain. -/
  chain : ∀ j k, Relation.ReflTransGen
    (fun i i' ↦ 0 < V (ψ i '' unitBox d ∩ ψ i' '' unitBox d)) j k

namespace BoxAtlas

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {V : Measure M}
  {κ : Type*}

/-- The set `S = ψ_k(Q ∩ [0, 1]^d)`, where `Q` is the closed cube with centre `x` and side `l`. -/
@[expose] def cube {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ) (l : ℝ) : Set M :=
  A.ψ k '' (closedBall x (l / 2) ∩ unitBox d)

omit [BorelSpace M] in
/-- The cubes are compact. -/
theorem isCompact_cube {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ) (l : ℝ) :
    IsCompact (A.cube k x l) := by
  sorry

omit [BorelSpace M] in
/-- The space is compact. -/
theorem compactSpace {d : ℕ} [Finite κ] (A : BoxAtlas d M V κ) : CompactSpace M := by
  sorry

omit [BorelSpace M] in
/-- `V` is finite. -/
theorem isFiniteMeasure {d : ℕ} [Finite κ] (A : BoxAtlas d M V κ) : IsFiniteMeasure V := by
  sorry

omit [BorelSpace M] in
/-- The volume of a cube with centre in the box and side `l ≤ 2` is comparable to `l^d`. -/
theorem measure_cube_bounds {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 2) :
    ENNReal.ofReal ((l / 2) ^ d) ≤ A.Λ * V (A.cube k x l) ∧
      V (A.cube k x l) ≤ A.Λ * ENNReal.ofReal (l ^ d) := by
  sorry

/-- A set whose `n`-dimensional Hausdorff measure is finite is a null set, `d = n + 1`. -/
theorem measure_eq_zero_of_hausdorffMeasure_ne_top {n : ℕ} [Countable κ]
    (A : BoxAtlas (n + 1) M V κ) {Z : Set M} (h : μH[n] Z ≠ ∞) : V Z = 0 := by
  classical
  have hB : MeasurableSet (unitBox (n + 1)) := measurableSet_Icc
  have key : ∀ k, V (Z ∩ A.ψ k '' unitBox (n + 1)) = 0 := by
    intro k
    set Zk := unitBox (n + 1) ∩ A.ψ k ⁻¹' Z
    set φ := Function.invFunOn (A.ψ k) (unitBox (n + 1))
    have inj : InjOn (A.ψ k) (unitBox (n + 1)) := fun u hu v hv e ↦ by
      have := A.dist_le k u hu v hv
      rw [e, dist_self, mul_zero] at this
      exact dist_le_zero.1 this
    have hφ : ∀ u ∈ unitBox (n + 1), φ (A.ψ k u) = u := fun u hu ↦ inj.leftInvOn_invFunOn hu
    have lip : LipschitzOnWith A.Λ φ (Z ∩ A.ψ k '' unitBox (n + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨-, u, hu, rfl⟩ _ ⟨-, v, hv, rfl⟩
      rw [hφ u hu, hφ v hv]; exact A.dist_le k u hu v hv
    have h1 := lip.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
    have sub : Zk ⊆ φ '' (Z ∩ A.ψ k '' unitBox (n + 1)) := fun u hu ↦
      ⟨A.ψ k u, ⟨hu.2, u, hu.1, rfl⟩, hφ u hu.1⟩
    have h2 : μH[(n : ℝ)] Zk ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ ((measure_mono sub).trans h1)
      exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top h (measure_mono inter_subset_left))
    have h3 : volume Zk = 0 := by
      have e := hausdorffMeasure_pi_real (ι := Fin (n + 1))
      rw [← e]
      refine (Measure.hausdorffMeasure_zero_or_top (d₁ := (n : ℝ)) ?_ Zk).resolve_right h2
      simp
    have s2 : Z ∩ A.ψ k '' unitBox (n + 1) ⊆
        A.ψ k '' (toMeasurable volume Zk ∩ unitBox (n + 1)) := by
      rintro _ ⟨hz, u, hu, rfl⟩
      exact ⟨u, ⟨subset_toMeasurable _ _ ⟨hu, hz⟩, hu⟩, rfl⟩
    refine le_antisymm ((measure_mono s2).trans ((A.measure_image_le k _ inter_subset_right
      ((measurableSet_toMeasurable _ _).inter hB)).trans ?_)) zero_le
    have : volume (toMeasurable volume Zk ∩ unitBox (n + 1)) = 0 :=
      measure_mono_null inter_subset_left (by rw [measure_toMeasurable, h3])
    rw [this, mul_zero]
  have : Z = ⋃ k, Z ∩ A.ψ k '' unitBox (n + 1) := by
    rw [← inter_iUnion, A.iUnion_eq, inter_univ]
  rw [this]; exact measure_iUnion_null key

/-- **The isoperimetric inequality (10) in the cubes of an atlas.** -/
theorem exists_isoperimetric_cube {n : ℕ} (A : BoxAtlas (n + 1) M V κ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (k : κ), ∀ x ∈ unitBox (n + 1), ∀ l : ℝ, 0 < l → l ≤ 2 →
      ∀ f : M → ℝ, Continuous f → 0 < V (A.cube k x l ∩ {y | 0 < f y}) →
      0 < V (A.cube k x l ∩ {y | f y < 0}) →
      min (V (A.cube k x l ∩ {y | 0 < f y})) (V (A.cube k x l ∩ {y | f y < 0})) ^
        ((n : ℝ) / (n + 1)) ≤ C * μH[n] (A.cube k x l ∩ zeroSet f) := by
  sorry

/-- **The isoperimetric inequality in the whole space.** It replaces the assumption of the sketch of
the proof of Theorem 2 that the first cells are balanced. -/
theorem exists_isoperimetric {n : ℕ} [Finite κ] (A : BoxAtlas (n + 1) M V κ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : M → ℝ, Continuous f → 0 < V {y | 0 < f y} → 0 < V {y | f y < 0} →
      min (V {y | 0 < f y}) (V {y | f y < 0}) ^ ((n : ℝ) / (n + 1)) ≤ C * μH[n] (zeroSet f) := by
  sorry

omit [BorelSpace M] in
/-- The volume of the balls: `V(B(x, s)) ≤ C s^d`. -/
theorem exists_measure_closedBall_le {d : ℕ} [Finite κ] (A : BoxAtlas d M V κ) :
    ∃ C : ℝ≥0, ∀ (x : M) (s : ℝ), 0 ≤ s → V (closedBall x s) ≤ C * ENNReal.ofReal (s ^ d) := by
  sorry

end BoxAtlas

end VasersteinUncertainty
