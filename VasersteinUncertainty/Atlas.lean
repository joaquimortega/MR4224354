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

## Implementation notes

* `closedBall_inter_unitBox` and `side_bounds` describe `closedBall x (l / 2) ∩ unitBox d`;
  `injOn_ψ`, `measure_image_le_of_subset` (no measurability needed) and
  `hausdorffMeasure_le_image` are the facts on the maps that are used several times.
* `exists_isoperimetric`: the constant is `C (D + 1)`, where `C` is the constant for the cubes and
  `D = (V(M) / (η / 2))^p + (#κ)^p`, `p = n / (n + 1)`; it covers the two cases of the proof.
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

/-- The part in the unit box of the cube with centre `x` and side `l` is the box with sides
`[max (x i - l / 2) 0, min (x i + l / 2) 1]`. -/
theorem closedBall_inter_unitBox {d : ℕ} (x : Fin d → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    closedBall x (l / 2) ∩ unitBox d =
      Icc (fun i ↦ max (x i - l / 2) 0) (fun i ↦ min (x i + l / 2) 1) := by
  have h : closedBall x (l / 2) = Icc (fun i ↦ x i - l / 2) (fun i ↦ x i + l / 2) := by
    rw [closedBall_pi x (by positivity), ← pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc]
  rw [h, unitBox, Icc_inter_Icc]
  rfl

/-- If the centre is in the unit box and `l ≤ 2`, then the sides of
`closedBall x (l / 2) ∩ unitBox d` have lengths between `l / 2` and `l`. -/
theorem side_bounds {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitBox d) {l : ℝ} (hl : 0 < l)
    (hl2 : l ≤ 2) (i : Fin d) :
    l / 2 ≤ min (x i + l / 2) 1 - max (x i - l / 2) 0 ∧
      min (x i + l / 2) 1 - max (x i - l / 2) 0 ≤ l := by
  have h0 : 0 ≤ x i := hx.1 i
  have h1 : x i ≤ 1 := hx.2 i
  rcases min_cases (x i + l / 2) 1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases max_cases (x i - l / 2) 0 with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> constructor <;> linarith

/-- The Lebesgue measure of the unit box is `1`. -/
theorem volume_unitBox (d : ℕ) : volume (unitBox d) = 1 := by
  simp [unitBox, Real.volume_Icc_pi]

omit [BorelSpace M] in
/-- The maps of an atlas are injective on the unit box. -/
theorem injOn_ψ {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) : InjOn (A.ψ k) (unitBox d) := by
  intro u hu v hv e
  have := A.dist_le k u hu v hv
  rw [e, dist_self, mul_zero] at this
  exact dist_le_zero.1 this

omit [BorelSpace M] in
/-- `V (ψ_k(s)) ≤ Λ |s|`, also if `s` is not measurable. -/
theorem measure_image_le_of_subset {d : ℕ} (A : BoxAtlas d M V κ) (k : κ)
    {s : Set (Fin d → ℝ)} (hs : s ⊆ unitBox d) : V (A.ψ k '' s) ≤ A.Λ * volume s := by
  have hB : MeasurableSet (unitBox d) := measurableSet_Icc
  have h : s ⊆ toMeasurable volume s ∩ unitBox d := subset_inter (subset_toMeasurable _ _) hs
  refine (measure_mono (image_mono h)).trans ((A.measure_image_le k _ inter_subset_right
    ((measurableSet_toMeasurable _ _).inter hB)).trans ?_)
  exact mul_le_mul_right ((measure_mono inter_subset_left).trans (measure_toMeasurable s).le) _

/-- The inverse of `ψ_k` increases the Hausdorff measure at most by the factor `Λ ^ t`. -/
theorem hausdorffMeasure_le_image {d : ℕ} (A : BoxAtlas d M V κ) (k : κ)
    {s : Set (Fin d → ℝ)} (hs : s ⊆ unitBox d) {t : ℝ} (ht : 0 ≤ t) :
    μH[t] s ≤ (A.Λ : ℝ≥0∞) ^ t * μH[t] (A.ψ k '' s) := by
  set φ := Function.invFunOn (A.ψ k) (unitBox d)
  have hφ : ∀ u ∈ unitBox d, φ (A.ψ k u) = u :=
    fun u hu ↦ (A.injOn_ψ k).leftInvOn_invFunOn hu
  have lip : LipschitzOnWith A.Λ φ (A.ψ k '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hφ u (hs hu), hφ v (hs hv)]; exact A.dist_le k u (hs hu) v (hs hv)
  have sub : s ⊆ φ '' (A.ψ k '' s) := fun u hu ↦ ⟨A.ψ k u, ⟨u, hu, rfl⟩, hφ u (hs hu)⟩
  exact (measure_mono sub).trans (lip.hausdorffMeasure_image_le ht)

omit [BorelSpace M] in
/-- A cube of side at least `2` with centre in the box is the whole box. -/
theorem cube_eq_image_unitBox {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {l : ℝ} (hl : 2 ≤ l) : A.cube k x l = A.ψ k '' unitBox d := by
  have h : unitBox d ⊆ closedBall x (l / 2) := by
    intro u hu
    refine mem_closedBall.2 ((dist_pi_le_iff (by linarith)).2 fun i ↦ ?_)
    have h1 : u i ∈ Icc (0 : ℝ) 1 := ⟨hu.1 i, hu.2 i⟩
    have h2 : x i ∈ Icc (0 : ℝ) 1 := ⟨hx.1 i, hx.2 i⟩
    have := Real.dist_le_of_mem_Icc_01 h1 h2
    linarith
  rw [cube, inter_eq_right.2 h]

omit [BorelSpace M] in
/-- `V (S) ≤ Λ` for every cube `S`. -/
theorem measure_cube_le {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ) (l : ℝ) :
    V (A.cube k x l) ≤ A.Λ := by
  refine (A.measure_image_le_of_subset k inter_subset_right).trans ?_
  calc (A.Λ : ℝ≥0∞) * volume (closedBall x (l / 2) ∩ unitBox d)
      ≤ A.Λ * volume (unitBox d) := by gcongr; exact inter_subset_right
    _ = A.Λ := by rw [volume_unitBox, mul_one]

omit [BorelSpace M] in
/-- The cubes are compact. -/
theorem isCompact_cube {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ) (l : ℝ) :
    IsCompact (A.cube k x l) :=
  ((isCompact_closedBall x _).inter_right (isClosed_Icc (a := 0) (b := 1))).image_of_continuousOn
    ((A.lipschitzOnWith k).continuousOn.mono inter_subset_right)

omit [BorelSpace M] in
/-- The space is compact. -/
theorem compactSpace {d : ℕ} [Finite κ] (A : BoxAtlas d M V κ) : CompactSpace M := by
  refine ⟨?_⟩
  rw [← A.iUnion_eq]
  exact isCompact_iUnion fun k ↦
    (isCompact_Icc (a := 0) (b := 1)).image_of_continuousOn (A.lipschitzOnWith k).continuousOn

omit [BorelSpace M] in
/-- `V` is finite. -/
theorem isFiniteMeasure {d : ℕ} [Finite κ] (A : BoxAtlas d M V κ) : IsFiniteMeasure V := by
  have := Fintype.ofFinite κ
  refine ⟨?_⟩
  rw [← A.iUnion_eq]
  refine (measure_iUnion_fintype_le V _).trans_lt (ENNReal.sum_lt_top.2 fun k _ ↦ ?_)
  refine (A.measure_image_le_of_subset k Subset.rfl).trans_lt ?_
  rw [volume_unitBox, mul_one]
  exact ENNReal.coe_lt_top

omit [BorelSpace M] in
/-- The volume of a cube with centre in the box and side `l ≤ 2` is comparable to `l^d`. -/
theorem measure_cube_bounds {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 2) :
    ENNReal.ofReal ((l / 2) ^ d) ≤ A.Λ * V (A.cube k x l) ∧
      V (A.cube k x l) ≤ A.Λ * ENNReal.ofReal (l ^ d) := by
  have hm : MeasurableSet (closedBall x (l / 2) ∩ unitBox d) :=
    measurableSet_closedBall.inter measurableSet_Icc
  have hvol : volume (closedBall x (l / 2) ∩ unitBox d) =
      ∏ i, ENNReal.ofReal (min (x i + l / 2) 1 - max (x i - l / 2) 0) := by
    rw [closedBall_inter_unitBox x hl.le, Real.volume_Icc_pi]
  have low : ENNReal.ofReal ((l / 2) ^ d) ≤ volume (closedBall x (l / 2) ∩ unitBox d) := by
    rw [hvol, ENNReal.ofReal_pow (by positivity)]
    calc ENNReal.ofReal (l / 2) ^ d = ∏ _i : Fin d, ENNReal.ofReal (l / 2) := by simp
      _ ≤ _ := Finset.prod_le_prod fun i _ ↦
        ENNReal.ofReal_le_ofReal (side_bounds hx hl hl2 i).1
  have up : volume (closedBall x (l / 2) ∩ unitBox d) ≤ ENNReal.ofReal (l ^ d) := by
    rw [hvol, ENNReal.ofReal_pow hl.le]
    calc _ ≤ ∏ _i : Fin d, ENNReal.ofReal l := Finset.prod_le_prod fun i _ ↦
          ENNReal.ofReal_le_ofReal (side_bounds hx hl hl2 i).2
      _ = ENNReal.ofReal l ^ d := by simp
  refine ⟨low.trans (A.volume_le k _ inter_subset_right hm), ?_⟩
  refine (A.measure_image_le k _ inter_subset_right hm).trans ?_
  gcongr

/-- A set whose `n`-dimensional Hausdorff measure is finite is a null set, `d = n + 1`. -/
theorem measure_eq_zero_of_hausdorffMeasure_ne_top {n : ℕ} [Countable κ]
    (A : BoxAtlas (n + 1) M V κ) {Z : Set M} (h : μH[n] Z ≠ ∞) : V Z = 0 := by
  have key : ∀ k, V (Z ∩ A.ψ k '' unitBox (n + 1)) = 0 := by
    intro k
    set Zk := unitBox (n + 1) ∩ A.ψ k ⁻¹' Z
    have h2 : μH[(n : ℝ)] Zk ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_
        (A.hausdorffMeasure_le_image k (inter_subset_left : Zk ⊆ _) (t := n) (by positivity))
      refine ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top h (measure_mono ?_))
      exact image_subset_iff.2 inter_subset_right
    have h3 : volume Zk = 0 := by
      have e := hausdorffMeasure_pi_real (ι := Fin (n + 1))
      rw [← e]
      refine (Measure.hausdorffMeasure_zero_or_top (d₁ := (n : ℝ)) ?_ Zk).resolve_right h2
      simp
    have s2 : Z ∩ A.ψ k '' unitBox (n + 1) ⊆ A.ψ k '' Zk := by
      rintro _ ⟨hz, u, hu, rfl⟩
      exact ⟨u, ⟨hu, hz⟩, rfl⟩
    refine le_antisymm ((measure_mono s2).trans
      ((A.measure_image_le_of_subset k inter_subset_left).trans ?_)) zero_le
    rw [h3, mul_zero]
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
  obtain ⟨C, hC, H⟩ := exists_isoperimetric_box n
  set p : ℝ := (n : ℝ) / (n + 1)
  have hp0 : 0 ≤ p := by positivity
  have hΛ := A.Λ_pos
  refine ⟨A.Λ ^ p * A.Λ ^ n * C, mul_pos (mul_pos (NNReal.rpow_pos hΛ) (pow_pos hΛ _)) hC, ?_⟩
  intro k x hx l hl hl2 f hf hpos hneg
  set a : Fin (n + 1) → ℝ := fun i ↦ max (x i - l / 2) 0
  set b : Fin (n + 1) → ℝ := fun i ↦ min (x i + l / 2) 1
  have hbox : closedBall x (l / 2) ∩ unitBox (n + 1) = Icc a b :=
    closedBall_inter_unitBox x hl.le
  have hsub : Icc a b ⊆ unitBox (n + 1) := hbox ▸ inter_subset_right
  set g : (Fin (n + 1) → ℝ) → ℝ := f ∘ A.ψ k
  have hg : ContinuousOn g (Icc a b) :=
    hf.comp_continuousOn ((A.lipschitzOnWith k).continuousOn.mono hsub)
  have himg : ∀ q : ℝ → Prop, A.cube k x l ∩ {y | q (f y)} = A.ψ k '' {u ∈ Icc a b | q (g u)} := by
    intro q
    rw [cube, hbox]
    ext y
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      exact ⟨u, ⟨hu, h⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, h⟩
  have hle : ∀ q : ℝ → Prop,
      V (A.cube k x l ∩ {y | q (f y)}) ≤ A.Λ * volume {u ∈ Icc a b | q (g u)} := by
    intro q
    rw [himg q]
    exact A.measure_image_le_of_subset k ((sep_subset _ _).trans hsub)
  have hvol : ∀ q : ℝ → Prop, 0 < V (A.cube k x l ∩ {y | q (f y)}) →
      0 < volume {u ∈ Icc a b | q (g u)} := fun q h ↦
    pos_iff_ne_zero.2 (right_ne_zero_of_mul (h.trans_le (hle q)).ne')
  have key := H a b l hl (fun i ↦ side_bounds hx hl hl2 i) g hg (hvol (0 < ·) hpos)
    (hvol (· < 0) hneg)
  have hZ : μH[n] {u ∈ Icc a b | g u = 0} ≤
      (A.Λ : ℝ≥0∞) ^ n * μH[n] (A.cube k x l ∩ zeroSet f) := by
    have := A.hausdorffMeasure_le_image k (s := {u ∈ Icc a b | g u = 0})
      ((sep_subset _ _).trans hsub) (t := n) (by positivity)
    rwa [ENNReal.rpow_natCast, ← himg (· = 0)] at this
  have hmin : min (V (A.cube k x l ∩ {y | 0 < f y})) (V (A.cube k x l ∩ {y | f y < 0})) ≤
      A.Λ * min (volume {u ∈ Icc a b | 0 < g u}) (volume {u ∈ Icc a b | g u < 0}) := by
    rw [mul_min]
    exact min_le_min (hle (0 < ·)) (hle (· < 0))
  refine (ENNReal.rpow_le_rpow hmin hp0).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
  refine (mul_le_mul_right (key.trans (mul_le_mul_right hZ _)) _).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0, ENNReal.coe_pow]
  ring

/-- **The isoperimetric inequality in the whole space.** It replaces the assumption of the sketch of
the proof of Theorem 2 that the first cells are balanced. -/
theorem exists_isoperimetric {n : ℕ} [Finite κ] (A : BoxAtlas (n + 1) M V κ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : M → ℝ, Continuous f → 0 < V {y | 0 < f y} → 0 < V {y | f y < 0} →
      min (V {y | 0 < f y}) (V {y | f y < 0}) ^ ((n : ℝ) / (n + 1)) ≤ C * μH[n] (zeroSet f) := by
  classical
  have := Fintype.ofFinite κ
  have := A.isFiniteMeasure
  obtain ⟨C, hC, H⟩ := A.exists_isoperimetric_cube
  set p : ℝ := (n : ℝ) / (n + 1)
  have hp0 : 0 ≤ p := by positivity
  set S : κ → Set M := fun k ↦ A.ψ k '' unitBox (n + 1) with hS
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ unitBox (n + 1) := ⟨le_rfl, zero_le_one⟩
  have hcube : ∀ k, A.cube k 0 2 = S k := fun k ↦ A.cube_eq_image_unitBox k h0 le_rfl
  have hSpos : ∀ k, 0 < V (S k) := by
    intro k
    have h := (A.measure_cube_bounds k h0 two_pos le_rfl).1
    rw [hcube, div_self two_ne_zero, one_pow, ENNReal.ofReal_one] at h
    exact pos_iff_ne_zero.2 (right_ne_zero_of_mul (zero_lt_one.trans_le h).ne')
  -- `η` is the smallest positive volume of an intersection of two boxes
  set E : Finset (κ × κ) := Finset.univ.filter fun q ↦ 0 < V (S q.1 ∩ S q.2) with hE
  have hmemE : ∀ j k, 0 < V (S j ∩ S k) → (j, k) ∈ E := fun j k h ↦ by simp [hE, h]
  set η : ℝ≥0∞ := E.inf (fun q ↦ V (S q.1 ∩ S q.2)) ⊓ V univ
  have hη0 : η ≠ 0 → η / 2 ≠ 0 := fun h ↦ (ENNReal.div_pos h ENNReal.ofNat_ne_top).ne'
  have hηle : ∀ j k, 0 < V (S j ∩ S k) → η ≤ V (S j ∩ S k) := fun j k h ↦
    inf_le_left.trans (Finset.inf_le (f := fun q ↦ V (S q.1 ∩ S q.2)) (hmemE j k h))
  set D : ℝ≥0∞ := (V univ / (η / 2)) ^ p + (Fintype.card κ : ℝ≥0∞) ^ p
  by_cases hV : V univ = 0
  · refine ⟨1, one_pos, fun f _ hpos _ ↦ ?_⟩
    exact absurd (measure_mono_null (subset_univ _) hV) hpos.ne'
  have hηpos : η ≠ 0 := by
    refine (lt_min ?_ (pos_iff_ne_zero.2 hV)).ne'
    exact (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun q hq ↦ (Finset.mem_filter.1 hq).2
  have hDtop : D ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hp0 ?_,
      ENNReal.rpow_ne_top_of_nonneg hp0 (ENNReal.natCast_ne_top _)⟩
    exact ENNReal.div_ne_top (measure_ne_top _ _) (hη0 hηpos)
  refine ⟨C * (D.toNNReal + 1), by positivity, fun f hf hpos hneg ↦ ?_⟩
  set P : Set M := {y | 0 < f y}
  set N : Set M := {y | f y < 0}
  set Z : Set M := zeroSet f
  have hC' : ((C * (D.toNNReal + 1) : ℝ≥0) : ℝ≥0∞) = C * (D + 1) := by
    rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_toNNReal hDtop, ENNReal.coe_one]
  rw [hC']
  by_cases hZ : μH[n] Z = ∞
  · rw [hZ, ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (ENNReal.coe_ne_zero.2 hC.ne') (by simp)
  have hVZ : V Z = 0 := A.measure_eq_zero_of_hausdorffMeasure_ne_top hZ
  set a : ℝ≥0∞ := min (V P) (V N)
  set μ : κ → ℝ≥0∞ := fun k ↦ min (V (S k ∩ P)) (V (S k ∩ N))
  -- it is enough to compare `a ^ p` with the `μ k ^ p` of one of the boxes
  suffices h : ∃ k, 0 < μ k ∧ a ^ p ≤ D * μ k ^ p by
    obtain ⟨k, hk, h⟩ := h
    have hk' := H k 0 h0 2 two_pos le_rfl f hf (by rw [hcube]; exact (lt_min_iff.1 hk).1)
      (by rw [hcube]; exact (lt_min_iff.1 hk).2)
    rw [hcube] at hk'
    calc a ^ p ≤ D * μ k ^ p := h
      _ ≤ (D + 1) * (C * μH[n] Z) := by
          gcongr
          · exact le_self_add
          · exact hk'.trans (by gcongr; exact inter_subset_right)
      _ = C * (D + 1) * μH[n] Z := by ring
  by_cases h1 : ∃ k, η / 2 ≤ μ k
  · obtain ⟨k, hk⟩ := h1
    refine ⟨k, (pos_iff_ne_zero.2 (hη0 hηpos)).trans_le hk, ?_⟩
    have hb : a ≤ V univ / (η / 2) * μ k := by
      have hηtop : η / 2 ≠ ∞ :=
        ENNReal.div_ne_top (ne_top_of_le_ne_top (measure_ne_top V _) inf_le_right) two_ne_zero
      calc a ≤ V univ := (min_le_left _ _).trans (measure_mono (subset_univ _))
        _ = V univ / (η / 2) * (η / 2) := (ENNReal.div_mul_cancel (hη0 hηpos) hηtop).symm
        _ ≤ V univ / (η / 2) * μ k := by gcongr
    refine (ENNReal.rpow_le_rpow hb hp0).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    gcongr
    exact le_self_add
  push Not at h1
  have hsum : ∀ T : Set M, V T ≤ ∑ k, V (S k ∩ T) := by
    intro T
    refine (measure_mono ?_).trans (measure_iUnion_fintype_le V _)
    rw [← iUnion_inter, hS, A.iUnion_eq, univ_inter]
  -- if all boxes have the same sign
  have concl : ∀ T : Set M, a ≤ V T → 0 < a → (∀ k, μ k = V (S k ∩ T)) →
      ∃ k, 0 < μ k ∧ a ^ p ≤ D * μ k ^ p := by
    intro T haT ha0 hμT
    have hκ : Nonempty κ := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact ha0.ne' (nonpos_iff_eq_zero.1 (haT.trans (by simpa using hsum T)))
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
    have hb : a ≤ Fintype.card κ * μ k := by
      refine haT.trans ((hsum T).trans ?_)
      simp only [← hμT]
      exact (Finset.sum_le_card_nsmul _ _ _ hk).trans_eq (by simp)
    refine ⟨k, pos_iff_ne_zero.2 (right_ne_zero_of_mul (ha0.trans_le hb).ne'), ?_⟩
    refine (ENNReal.rpow_le_rpow hb hp0).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    gcongr
    exact le_add_self
  have ha0 : 0 < a := lt_min hpos hneg
  have one : ∀ k, V (S k ∩ N) < η / 2 ∨ V (S k ∩ P) < η / 2 := fun k ↦ (min_lt_iff.1 (h1 k)).symm
  have excl : ∀ j k, 0 < V (S j ∩ S k) → V (S j ∩ N) < η / 2 → V (S k ∩ P) < η / 2 → False := by
    intro j k hjk hj hk
    have sub : S j ∩ S k ⊆ (S j ∩ N ∪ S k ∩ P) ∪ Z := by
      rintro y ⟨hyj, hyk⟩
      rcases lt_trichotomy (f y) 0 with h | h | h
      · exact Or.inl (Or.inl ⟨hyj, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨hyk, h⟩)
    have : V (S j ∩ S k) < η := by
      calc V (S j ∩ S k) ≤ V (S j ∩ N) + V (S k ∩ P) + V Z :=
            (measure_mono sub).trans ((measure_union_le _ _).trans
              (add_le_add_left (measure_union_le _ _) _))
        _ < η / 2 + η / 2 := by rw [hVZ, add_zero]; exact ENNReal.add_lt_add hj hk
        _ = η := ENNReal.add_halves η
    exact this.not_ge (hηle j k hjk)
  by_cases h2 : ∃ j, V (S j ∩ N) < η / 2
  · obtain ⟨j, hj⟩ := h2
    have all : ∀ k, V (S k ∩ N) < η / 2 := by
      intro k
      induction A.chain j k with
      | refl => exact hj
      | tail _ h ih => exact (one _).resolve_right fun h' ↦ excl _ _ h ih h'
    refine concl N (min_le_right _ _) ha0 fun k ↦ min_eq_right ?_
    exact (all k).le.trans (not_lt.1 fun h ↦ excl k k (by rw [inter_self]; exact hSpos k) (all k) h)
  · push Not at h2
    refine concl P (min_le_left _ _) ha0 fun k ↦ min_eq_left ?_
    exact ((one k).resolve_left (h2 k).not_gt).le.trans (h2 k)

omit [BorelSpace M] in
/-- The volume of the balls: `V(B(x, s)) ≤ C s^d`. -/
theorem exists_measure_closedBall_le {d : ℕ} [Finite κ] (A : BoxAtlas d M V κ) :
    ∃ C : ℝ≥0, ∀ (x : M) (s : ℝ), 0 ≤ s → V (closedBall x s) ≤ C * ENNReal.ofReal (s ^ d) := by
  have := Fintype.ofFinite κ
  refine ⟨Fintype.card κ * (A.Λ * (4 * A.Λ) ^ d), fun x s hs ↦ ?_⟩
  set W : κ → Set (Fin d → ℝ) := fun k ↦ unitBox d ∩ A.ψ k ⁻¹' closedBall x s
  have hsub : closedBall x s ⊆ ⋃ k, A.ψ k '' W k := by
    intro y hy
    have : y ∈ ⋃ k, A.ψ k '' unitBox d := A.iUnion_eq ▸ mem_univ y
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨k, u, ⟨hu, hy⟩, rfl⟩
  have hk : ∀ k, V (A.ψ k '' W k) ≤
      ((A.Λ * (4 * A.Λ) ^ d : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (s ^ d) := by
    intro k
    refine (A.measure_image_le_of_subset k inter_subset_left).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    rcases (W k).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
    · change volume (W k) ≤ _
      rw [h, measure_empty]
      exact zero_le
    have hb : W k ⊆ closedBall u₀ (A.Λ * (2 * s)) := by
      intro u hu
      refine mem_closedBall.2 ((A.dist_le k u hu.1 u₀ hu₀.1).trans ?_)
      gcongr
      have h1 : dist (A.ψ k u) x ≤ s := hu.2
      have h2 : dist (A.ψ k u₀) x ≤ s := hu₀.2
      linarith [dist_triangle_right (A.ψ k u) (A.ψ k u₀) x]
    refine (measure_mono hb).trans_eq ?_
    rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
      show 2 * ((A.Λ : ℝ) * (2 * s)) = 4 * A.Λ * s by ring, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
      ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.coe_ofNat]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le V _).trans
    ((Finset.sum_le_sum fun k _ ↦ hk k).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.coe_mul (Fintype.card κ : ℝ≥0),
    ENNReal.coe_natCast, mul_assoc]

end BoxAtlas

end VasersteinUncertainty
