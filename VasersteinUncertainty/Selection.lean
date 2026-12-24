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

## Main results

* `BoxAtlas.exists_side`: the stopping time (see item 1.1 of `NOTEBOOK.md`). If
  `V_f^+(S_2) - K V_f^-(S_2)` is negative for the whole box `S_2`, the intermediate value theorem
  gives a cube in the limit case; the continuity of the volumes follows from the bound
  `Λ |l'^d - l^d|`. No mean-zero hypothesis is assumed and there may be several boxes, so the whole
  box is allowed to be unbalanced.
* `BoxAtlas.exists_selection`: the covering theorem of Besicovitch in each box, then the choice of
  one of the `#κ · 5^d` families and the removal of the cubes that are not full.
* `BoxAtlas.lemma1`: in a full and unbalanced cube one sign of `f` carries most of the mass.

## References

T. Carroll, X. Massaneda, J. Ortega-Cerdà, *An enhanced uncertainty principle for the Vaserstein
distance*, Bull. Lond. Math. Soc. 52 (2020), 1158–1173; corrigendum, Bull. Lond. Math. Soc. 53
(2021), 1520–1522.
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

omit [MetricSpace M] [BorelSpace M] in
/-- Changing the sign of `f` exchanges the two volumes. -/
theorem posVol_neg (V : Measure M) (f : M → ℝ) (S : Set M) :
    posVol V (fun y ↦ -f y) S = negVol V f S := by
  simp [posVol, negVol]

omit [MetricSpace M] [BorelSpace M] in
/-- Changing the sign of `f` exchanges the two volumes. -/
theorem negVol_neg (V : Measure M) (f : M → ℝ) (S : Set M) :
    negVol V (fun y ↦ -f y) S = posVol V f S := by
  simp [posVol, negVol]

omit [BorelSpace M] in
/-- Enlarging the side from `l` to `l'` adds to `V (S ∩ P)` at most `Λ` times the Lebesgue measure
of the difference of the two cubes. -/
theorem measure_cube_inter_le_add (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ) (P : Set M)
    (l l' : ℝ) :
    V (A.cube k x l' ∩ P) ≤ V (A.cube k x l ∩ P) +
      A.Λ * volume (closedBall x (l' / 2) \ closedBall x (l / 2)) := by
  set D := (closedBall x (l' / 2) \ closedBall x (l / 2)) ∩ unitBox d
  have : A.cube k x l' ∩ P ⊆ (A.cube k x l ∩ P) ∪ A.ψ k '' D := by
    rintro _ ⟨⟨u, ⟨hu, hB⟩, rfl⟩, hP⟩
    by_cases h : u ∈ closedBall x (l / 2)
    · exact Or.inl ⟨⟨u, ⟨h, hB⟩, rfl⟩, hP⟩
    · exact Or.inr ⟨u, ⟨⟨hu, h⟩, hB⟩, rfl⟩
  refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
  gcongr
  exact (A.measure_image_le_of_subset k inter_subset_right).trans
    (mul_le_mul_right (measure_mono inter_subset_left) _)

omit [BorelSpace M] in
/-- The volume of the part of the cube with centre `x` in any set `P` is a continuous function of
the side. With `P = {f > 0}` and `P = {f < 0}` this gives the volumes `V_f^±`. -/
theorem continuousOn_measureReal_cube_inter (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ)
    (P : Set M) : ContinuousOn (fun l ↦ V.real (A.cube k x l ∩ P)) (Ioc 0 2) := by
  set F : ℝ → ℝ := fun l ↦ V.real (A.cube k x l ∩ P)
  have fin : ∀ l, V (A.cube k x l ∩ P) ≠ ∞ := fun l ↦ A.measure_cube_inter_ne_top k x l P
  have key : ∀ l l' : ℝ, 0 ≤ l → l ≤ l' → ‖F l' - F l‖ ≤ A.Λ * (l' ^ d - l ^ d) := by
    intro l l' hl h
    have hl' : 0 ≤ l' := hl.trans h
    have mono : F l ≤ F l' := by
      refine ENNReal.toReal_mono (fin l') (measure_mono (inter_subset_inter_left P
        (image_mono (inter_subset_inter_left _ (closedBall_subset_closedBall ?_)))))
      linarith
    have vol : ∀ r : ℝ, 0 ≤ r → volume (closedBall x (r / 2)) = ENNReal.ofReal (r ^ d) := by
      intro r hr
      rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
        mul_div_cancel₀ r two_ne_zero]
    have hpow : l ^ d ≤ l' ^ d := pow_le_pow_left₀ hl h d
    have hdiff : volume (closedBall x (l' / 2) \ closedBall x (l / 2)) =
        ENNReal.ofReal (l' ^ d - l ^ d) := by
      rw [measure_sdiff (closedBall_subset_closedBall (by linarith))
        measurableSet_closedBall.nullMeasurableSet (by rw [vol l hl]; exact ENNReal.ofReal_ne_top),
        vol l hl, vol l' hl', ENNReal.ofReal_sub _ (pow_nonneg hl d)]
    have le := A.measure_cube_inter_le_add k x P l l'
    rw [hdiff, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul A.Λ.coe_nonneg] at le
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin l, ENNReal.ofReal_ne_top⟩) le
    rw [ENNReal.toReal_add (fin l) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg A.Λ.coe_nonneg (sub_nonneg.2 hpow))] at this
    rw [Real.norm_of_nonneg (sub_nonneg.2 mono), sub_le_iff_le_add']
    exact this
  have bound : ∀ l l' : ℝ, 0 ≤ l → 0 ≤ l' → ‖F l' - F l‖ ≤ A.Λ * |l' ^ d - l ^ d| := by
    intro l l' hl hl'
    rcases le_total l l' with h | h
    · exact (key l l' hl h).trans (by gcongr; exact le_abs_self _)
    · rw [norm_sub_rev, abs_sub_comm]
      exact (key l' l hl' h).trans (by gcongr; exact le_abs_self _)
  intro l hl
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun l' hl' ↦ bound l l' hl.1.le hl'.1.le) ?_)
  have c : Continuous fun l' : ℝ ↦ (A.Λ : ℝ) * |l' ^ d - l ^ d| := by fun_prop
  simpa using (c.tendsto l).mono_left nhdsWithin_le_nhds

omit [BorelSpace M] in
/-- The stopping time at a point where `f` is positive. -/
private theorem exists_side_of_pos (A : BoxAtlas d M V κ) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {f : M → ℝ} (hf : Continuous f) (hfx : 0 < f (A.ψ k x)) (K : ℝ) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 2 ∧ IsUnbalanced V K f (A.cube k x l) ∧
      (l = 2 ∨ IsThreshold V K f (A.cube k x l)) := by
  set g : ℝ → ℝ := fun l ↦ posVol V f (A.cube k x l) - K * negVol V f (A.cube k x l) with hg
  by_cases h2 : 0 ≤ g 2
  · exact ⟨2, two_pos, le_rfl, Or.inl (sub_nonneg.1 h2), Or.inl rfl⟩
  have hcont : ContinuousOn (f ∘ A.ψ k) (unitBox d) :=
    hf.comp_continuousOn (A.lipschitzOnWith k).continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hcont x hx) (Ioi_mem_nhds hfx))
  set l₀ : ℝ := min δ 2
  have l₀pos : 0 < l₀ := lt_min hδ two_pos
  have l₀le : l₀ ≤ 2 := min_le_right _ _
  have small : ∀ l, 0 < l → l ≤ l₀ → A.cube k x l ⊆ {y | 0 < f y} := by
    rintro l - h _ ⟨u, ⟨hu, hB⟩, rfl⟩
    have h1 : l ≤ δ := h.trans (min_le_left _ _)
    exact hball ⟨mem_ball.2 ((mem_closedBall.1 hu).trans_lt (by linarith)), hB⟩
  have pos : ∀ l, 0 < l → l ≤ 2 → 0 < posVol V f (A.cube k x l) := by
    intro l hl hl2
    set l' := min l l₀
    have hl' : 0 < l' := lt_min hl l₀pos
    have hsub : A.cube k x l' ⊆ A.cube k x l ∩ {y | 0 < f y} := by
      refine subset_inter (image_mono (inter_subset_inter_left _ (closedBall_subset_closedBall ?_)))
        (small l' hl' (min_le_right _ _))
      have : l' ≤ l := min_le_left _ _
      linarith
    have h := (A.measure_cube_bounds k hx hl' ((min_le_left _ _).trans hl2)).1
    have h0 : 0 < V (A.cube k x l') := pos_iff_ne_zero.2 (right_ne_zero_of_mul
      ((ENNReal.ofReal_pos.2 (by positivity)).trans_le h).ne')
    exact ENNReal.toReal_pos (h0.trans_le (measure_mono hsub)).ne'
      (A.measure_cube_inter_ne_top k x l _)
  have neg0 : negVol V f (A.cube k x l₀) = 0 := by
    have : A.cube k x l₀ ∩ {y | f y < 0} = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy ↦ ?_
      have h1 : 0 < f y := small l₀ l₀pos le_rfl hy.1
      have h2 : f y < 0 := hy.2
      exact lt_asymm h1 h2
    rw [negVol, this, measureReal_empty]
  have g0 : 0 < g l₀ := by
    simp only [hg, neg0, mul_zero, sub_zero]
    exact pos l₀ l₀pos l₀le
  have gc : ContinuousOn g (Icc l₀ 2) :=
    ((A.continuousOn_measureReal_cube_inter k x _).sub
      (continuousOn_const.mul (A.continuousOn_measureReal_cube_inter k x _))).mono
      fun l hl ↦ ⟨l₀pos.trans_le hl.1, hl.2⟩
  obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc' l₀le gc ⟨(not_le.1 h2).le, g0.le⟩
  have lpos : 0 < l := l₀pos.trans_le hl.1
  have eq : posVol V f (A.cube k x l) = K * negVol V f (A.cube k x l) := sub_eq_zero.1 hgl
  have p := pos l lpos hl.2
  have n : 0 < negVol V f (A.cube k x l) := by
    refine measureReal_nonneg.lt_of_ne fun h ↦ ?_
    have h' : negVol V f (A.cube k x l) = 0 := h.symm
    rw [eq, h', mul_zero] at p
    exact lt_irrefl _ p
  exact ⟨l, lpos, hl.2, Or.inl eq.ge, Or.inr ⟨p, n, Or.inl eq⟩⟩

omit [BorelSpace M] in
/-- **The stopping time.** If `f(ψ_k(x)) ≠ 0`, there is a side `0 < l ≤ 2` such that the cube with
centre `x` is unbalanced or in the limit case, and it is in the limit case unless it is the
whole box. -/
theorem exists_side (A : BoxAtlas d M V κ) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {f : M → ℝ} (hf : Continuous f) (hfx : f (A.ψ k x) ≠ 0) (K : ℝ) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 2 ∧ IsUnbalanced V K f (A.cube k x l) ∧
      (l = 2 ∨ IsThreshold V K f (A.cube k x l)) := by
  rcases hfx.lt_or_gt with h | h
  swap
  · exact A.exists_side_of_pos k hx hf h K
  obtain ⟨l, hl, hl2, hu, ht⟩ :=
    A.exists_side_of_pos k hx (f := fun y ↦ -f y) hf.neg (neg_pos.2 h) K
  simp only [IsUnbalanced, IsThreshold, posVol_neg V f, negVol_neg V f] at hu ht ⊢
  exact ⟨l, hl, hl2, hu.symm, ht.imp_right fun ⟨a, b, c⟩ ↦ ⟨b, a, c.symm⟩⟩

/-- The number `#κ · 5^d` of disjoint families of cubes. -/
@[expose] def familyCount (d : ℕ) (κ : Type*) : ℝ := Nat.card κ * 5 ^ d

/-- The number of families is nonnegative. -/
theorem familyCount_nonneg (d : ℕ) (κ : Type*) : 0 ≤ familyCount d κ := by
  unfold familyCount; positivity

/-- If there is at least one box, there is at least one family. -/
theorem one_le_familyCount (d : ℕ) (κ : Type*) [Finite κ] [Nonempty κ] :
    1 ≤ familyCount d κ :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Nat.card_pos) (one_le_pow₀ (by norm_num))

/-- If there is at least one box, the number of families is positive. -/
theorem familyCount_pos (d : ℕ) (κ : Type*) [Finite κ] [Nonempty κ] : 0 < familyCount d κ :=
  one_pos.trans_le (one_le_familyCount d κ)

/-- The constant `K = 100 · #κ · 5^d · V(M) ‖f‖_∞ / ‖f‖₁` of the definition of balanced cubes,
(3) of the corrigendum. In the corrigendum `#κ = V(M) = ‖f‖₁ = 1`. -/
@[expose] def balanceConst (d : ℕ) (κ : Type*) [CompactSpace M] (V : Measure M)
    (f : C(M, ℝ)) : ℝ :=
  100 * familyCount d κ * V.real univ * ‖f‖ / ∫ y, |f y| ∂V

/-- `S` is full: `∫_S |f| ≥ (1 / (10 · #κ · 5^d)) (‖f‖₁ / V(M)) V(S)`. -/
@[expose] def IsFull (d : ℕ) (κ : Type*) (V : Measure M) (f : M → ℝ) (S : Set M) :
    Prop :=
  (∫ y, |f y| ∂V) / (10 * familyCount d κ * V.real univ) * V.real S ≤ ∫ y in S, |f y| ∂V

omit [BorelSpace M] in
/-- A continuous function on a compact space with `‖f‖₁ > 0` has positive norm. -/
theorem norm_pos_of_integral_abs_pos [CompactSpace M] {f : C(M, ℝ)}
    (hf : 0 < ∫ y, |f y| ∂V) : 0 < ‖f‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  simp [h] at hf

/-- If `‖f‖₁ > 0`, the space has positive volume. -/
private lemma measureReal_univ_pos_of_integral_abs_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : 0 < ∫ y, |f y| ∂μ) :
    0 < μ.real univ := by
  have : NeZero μ := ⟨fun h ↦ by simp [h] at hf⟩
  exact measureReal_univ_pos

/-- The covering theorem of Besicovitch for cubes: there are `multiplicity ≤ 5^d` families of
pairwise disjoint closed cubes with centres in `β` that together cover `β`. -/
private theorem exists_disjoint_families (β : Set (Fin d → ℝ)) (L : (Fin d → ℝ) → ℝ)
    (Lpos : ∀ x, 0 < L x) (Lle : ∀ x, L x ≤ 2) :
    ∃ t : Fin (Besicovitch.multiplicity (Fin d → ℝ)) → Set (Fin d → ℝ), (∀ i, t i ⊆ β) ∧
      (∀ i, (t i).PairwiseDisjoint fun x ↦ closedBall x (L x / 2)) ∧ (∀ i, (t i).Countable) ∧
      β ⊆ ⋃ i, ⋃ x ∈ t i, closedBall x (L x / 2) := by
  obtain ⟨t, tdisj, tcover⟩ :=
    Besicovitch.exist_disjoint_covering_families (Besicovitch.one_lt_goodτ (Fin d → ℝ))
      (Besicovitch.isEmpty_satelliteConfig_multiplicity (Fin d → ℝ))
      { c := fun j : β ↦ j.val
        r := fun j : β ↦ L j.val / 2
        rpos := fun j ↦ half_pos (Lpos j.val)
        r_bound := 1
        r_le := fun j ↦ by linarith [Lle j.val] }
  have disj : ∀ i, (Subtype.val '' t i).PairwiseDisjoint fun x ↦ closedBall x (L x / 2) :=
    fun i ↦ Subtype.val_injective.injOn.pairwiseDisjoint_image.2 (tdisj i)
  refine ⟨fun i ↦ Subtype.val '' t i, fun i ↦ Subtype.coe_image_subset _ _, disj, fun i ↦ ?_, ?_⟩
  · exact countable_of_pairwiseDisjoint_closedBall (fun x _ ↦ half_pos (Lpos x)) (disj i)
  · intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.1 (tcover ⟨⟨u, hu⟩, rfl⟩)
    obtain ⟨j, hj, huj⟩ := mem_iUnion₂.1 hi
    exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨j.val, mem_image_of_mem _ hj,
      ball_subset_closedBall huj⟩⟩

/-- Removing the cubes that are not full from a disjoint family that has a fixed part of the mass
of `|f|` loses at most one tenth of it. -/
private theorem le_tsum_full [CompactSpace M] [IsFiniteMeasure V] (A : BoxAtlas d M V κ)
    (f : C(M, ℝ)) (k : κ) (T : Set (Fin d → ℝ)) (L : (Fin d → ℝ) → ℝ) (Tcount : T.Countable)
    (Tdisj : T.PairwiseDisjoint fun x ↦ closedBall x (L x / 2)) (hf : 0 < ∫ y, |f y| ∂V)
    (hV : 0 < V.real univ) (hK₀ : 0 < familyCount d κ)
    (hp : (∫ y, |f y| ∂V) / familyCount d κ ≤
      ∑' x : T, ∫ y in A.cube k x (L x), |f y| ∂V) :
    let s := {x | x ∈ T ∧ IsFull d κ V f (A.cube k x (L x))}
    (Summable fun x : s ↦ ∫ y in A.cube k x (L x), |f y| ∂V) ∧
      9 / 10 * (∫ y, |f y| ∂V) / familyCount d κ ≤
        ∑' x : s, ∫ y in A.cube k x (L x), |f y| ∂V := by
  intro s
  have int : Integrable (fun y ↦ |f y|) V :=
    (by fun_prop : Continuous fun y ↦ |f y|).integrable_of_hasCompactSupport (.of_compactSpace _)
  set m := ∫ y, |f y| ∂V
  set S : (Fin d → ℝ) → Set M := fun x ↦ A.cube k x (L x)
  have Smeas : ∀ x, MeasurableSet (S x) := fun x ↦ (A.isCompact_cube k x _).measurableSet
  have Sdisj : Pairwise (Function.onFun Disjoint fun x : T ↦ S x) :=
    (A.pairwiseDisjoint_cube k Tdisj).subtype _ _
  set G : (Fin d → ℝ) → ℝ := fun x ↦ ∫ y in S x, |f y| ∂V
  have G0 : ∀ x, 0 ≤ G x := fun x ↦ integral_nonneg fun y ↦ abs_nonneg _
  have := Tcount.to_subtype
  have sT : s ⊆ T := fun x hx ↦ hx.1
  have sumG : Summable fun x : T ↦ G x :=
    (hasSum_integral_iUnion (fun x : T ↦ Smeas x) Sdisj int.integrableOn).summable
  have sumG' : Summable ((fun x : T ↦ G x) ∘ inclusion sT) :=
    sumG.comp_injective (inclusion_injective sT)
  have sums : Summable fun x : s ↦ G x := sumG'
  refine ⟨sums, ?_⟩
  set c := m / (10 * familyCount d κ * V.real univ) with hc
  have c0 : 0 ≤ c := by
    have := hf.le
    positivity
  have hVU : HasSum (fun x : T ↦ V.real (S x)) (V.real (⋃ x : T, S x)) := by
    have h := hasSum_integral_iUnion (μ := V) (f := fun _ ↦ (1 : ℝ)) (fun x : T ↦ Smeas x)
      Sdisj (integrable_const _).integrableOn
    simpa using h
  have sumw : Summable fun x : T ↦ s.indicator G x :=
    sumG.of_nonneg_of_le (fun x ↦ indicator_nonneg (fun _ _ ↦ G0 _) _)
      (fun x ↦ indicator_le_self' (fun _ _ ↦ G0 _) _)
  have le : ∑' x : T, G x ≤ (∑' x : T, s.indicator G x) + c * V.real (⋃ x : T, S x) := by
    rw [← hVU.tsum_eq, ← tsum_mul_left, ← sumw.tsum_add (hVU.summable.mul_left c)]
    refine sumG.tsum_le_tsum (fun x ↦ ?_) (sumw.add (hVU.summable.mul_left c))
    have cV : 0 ≤ c * V.real (S x) := mul_nonneg c0 measureReal_nonneg
    by_cases h : (x : Fin d → ℝ) ∈ s
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_right cV
    · rw [indicator_of_notMem h, zero_add]
      exact (not_le.1 fun hfull ↦ h ⟨x.property, hfull⟩).le
  have eq : ∑' x : s, G x = ∑' x : T, s.indicator G x := by
    rw [tsum_subtype s G, tsum_subtype T (s.indicator G), indicator_indicator,
      inter_eq_right.2 sT]
  have rest : c * V.real (⋃ x : T, S x) ≤ 1 / 10 * (m / familyCount d κ) := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) c0).trans_eq ?_
    rw [hc]
    field_simp
  change _ ≤ ∑' x : s, G x
  rw [eq, mul_div_assoc]
  change m / familyCount d κ ≤ ∑' x : T, G x at hp
  linarith

/-- The families of cubes cover `{f ≠ 0}`, so the mass of `|f|` is at most the sum of the masses
of all the cubes. -/
private theorem integral_abs_le_sum_tsum [CompactSpace M] [IsFiniteMeasure V]
    {ι : Type*} [Fintype ι] (A : BoxAtlas d M V κ) (f : C(M, ℝ)) (κf : ι → κ)
    (T : ι → Set (Fin d → ℝ)) (L : κ → (Fin d → ℝ) → ℝ) (Tcount : ∀ p, (T p).Countable)
    (Tdisj : ∀ p, (T p).PairwiseDisjoint fun x ↦ closedBall x (L (κf p) x / 2))
    (cover : ∀ k, ∀ u ∈ unitBox d, f (A.ψ k u) ≠ 0 →
      ∃ p, κf p = k ∧ ∃ x ∈ T p, u ∈ closedBall x (L k x / 2)) :
    ∫ y, |f y| ∂V ≤ ∑ p, ∑' x : T p, ∫ y in A.cube (κf p) x (L (κf p) x), |f y| ∂V := by
  have int : Integrable (fun y ↦ |f y|) V :=
    (by fun_prop : Continuous fun y ↦ |f y|).integrable_of_hasCompactSupport (.of_compactSpace _)
  set U : ι → Set M := fun p ↦ ⋃ x : T p, A.cube (κf p) x (L (κf p) x)
  have sum : ∀ p, ∑' x : T p, ∫ y in A.cube (κf p) x (L (κf p) x), |f y| ∂V =
      ∫ y in U p, |f y| ∂V := by
    intro p
    have := (Tcount p).to_subtype
    exact (hasSum_integral_iUnion (fun x : T p ↦ (A.isCompact_cube _ _ _).measurableSet)
      ((A.pairwiseDisjoint_cube _ (Tdisj p)).subtype _ _) int.integrableOn).tsum_eq
  have zero : ∀ y ∉ ⋃ p, U p, |f y| = 0 := by
    intro y hy
    rw [abs_eq_zero]
    by_contra h
    apply hy
    have : y ∈ ⋃ k, A.ψ k '' unitBox d := A.iUnion_eq ▸ mem_univ y
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 this
    obtain ⟨p, rfl, x, hx, hux⟩ := cover k u hu h
    exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨⟨x, hx⟩, u, ⟨hux, hu⟩, rfl⟩⟩
  have le : V.restrict (⋃ p, U p) ≤ ∑ p, V.restrict (U p) :=
    Measure.restrict_iUnion_le.trans_eq (Measure.sum_fintype _)
  calc ∫ y, |f y| ∂V = ∫ y in ⋃ p, U p, |f y| ∂V :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero zero).symm
    _ ≤ ∫ y, |f y| ∂(∑ p, V.restrict (U p)) :=
        integral_mono_measure le (.of_forall fun y ↦ abs_nonneg _)
          (integrable_finsetSum_measure.2 fun p _ ↦ int.restrict)
    _ = ∑ p, ∫ y in U p, |f y| ∂V := integral_finsetSum_measure fun p _ ↦ int.restrict
    _ = _ := Finset.sum_congr rfl fun p _ ↦ (sum p).symm

/-- One of the `#κ · 5^d` families of cubes given by the covering theorem has a fixed part of the
mass of `|f|`. -/
private theorem exists_family_le [CompactSpace M] [Finite κ] [IsFiniteMeasure V]
    (A : BoxAtlas d M V κ) (f : C(M, ℝ)) (hf : 0 < ∫ y, |f y| ∂V) {N : ℕ} (hN : N ≤ 5 ^ d)
    (t : κ → Fin N → Set (Fin d → ℝ)) (L : κ → (Fin d → ℝ) → ℝ)
    (tcount : ∀ k i, (t k i).Countable)
    (tdisj : ∀ k i, (t k i).PairwiseDisjoint fun x ↦ closedBall x (L k x / 2))
    (tcover : ∀ k, {x | x ∈ unitBox d ∧ f (A.ψ k x) ≠ 0} ⊆
      ⋃ i, ⋃ x ∈ t k i, closedBall x (L k x / 2)) :
    ∃ k i, (∫ y, |f y| ∂V) / familyCount d κ ≤
      ∑' x : t k i, ∫ y in A.cube k x (L k x), |f y| ∂V := by
  have := Fintype.ofFinite κ
  have mass := A.integral_abs_le_sum_tsum f (ι := κ × Fin N) Prod.fst (fun p ↦ t p.1 p.2) L
    (fun p ↦ tcount p.1 p.2) (fun p ↦ tdisj p.1 p.2) fun k u hu h ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (tcover k ⟨hu, h⟩)
      obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 hi
      exact ⟨(k, i), rfl, x, hx, hux⟩
  set G : κ × Fin N → ℝ := fun p ↦ ∑' x : t p.1 p.2, ∫ y in A.cube p.1 x (L p.1 x), |f y| ∂V
  change _ ≤ ∑ p, G p at mass
  have : Nonempty (κ × Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Fintype.sum_empty] at mass
    exact hf.not_ge mass
  have : Nonempty κ := this.map Prod.fst
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ G Finset.univ_nonempty
  refine ⟨p.1, p.2, (div_le_iff₀' (familyCount_pos d κ)).2
    (mass.trans ((Finset.sum_le_card_nsmul _ _ _ hp).trans ?_))⟩
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_
    (tsum_nonneg fun x ↦ integral_nonneg fun y ↦ abs_nonneg _)
  have : Fintype.card (κ × Fin N) ≤ Nat.card κ * 5 ^ d := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ hN
  unfold familyCount
  exact_mod_cast this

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
  have := A.isFiniteMeasure
  set K := balanceConst d κ V f
  have hκ : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : IsEmpty M := by
      rw [← univ_eq_empty_iff, ← A.iUnion_eq, iUnion_of_empty]
    rw [integral_of_isEmpty] at hf
    exact lt_irrefl _ hf
  -- the points at which `f` does not vanish, and the side of the cube at each of them
  set β : κ → Set (Fin d → ℝ) := fun k ↦ {x | x ∈ unitBox d ∧ f (A.ψ k x) ≠ 0}
  have side : ∀ (k : κ) (x : Fin d → ℝ), ∃ l : ℝ, 0 < l ∧ l ≤ 2 ∧ (x ∈ β k →
      IsUnbalanced V K f (A.cube k x l) ∧ (l = 2 ∨ IsThreshold V K f (A.cube k x l))) := by
    intro k x
    by_cases h : x ∈ β k
    · obtain ⟨l, h1, h2, h3⟩ := A.exists_side k h.1 f.continuous h.2 K
      exact ⟨l, h1, h2, fun _ ↦ h3⟩
    · exact ⟨1, one_pos, one_le_two, fun h' ↦ absurd h' h⟩
  choose L Lpos Lle Lspec using side
  -- the covering theorem of Besicovitch in each box
  have hN : Besicovitch.multiplicity (Fin d → ℝ) ≤ 5 ^ d := by
    simpa using Besicovitch.multiplicity_le (E := Fin d → ℝ)
  choose t tsub tdisj tcount tcover using
    fun k ↦ exists_disjoint_families (β k) (L k) (Lpos k) (Lle k)
  -- one of the families has a fixed part of the mass
  obtain ⟨k, i, hp⟩ := A.exists_family_le f hf hN t L tcount tdisj tcover
  -- remove the cubes that are not full
  obtain ⟨full1, full2⟩ := A.le_tsum_full f k (t k i) (L k) (tcount k i) (tdisj k i) hf
    (measureReal_univ_pos_of_integral_abs_pos hf) (familyCount_pos d κ) hp
  set s : Set (Fin d → ℝ) := {x | x ∈ t k i ∧ IsFull d κ V f (A.cube k x (L k x))}
  have sT : s ⊆ t k i := fun x hx ↦ hx.1
  exact ⟨k, s, L k, (tcount k i).mono sT, fun x hx ↦ (tsub k i (sT hx)).1,
    fun x _ ↦ ⟨Lpos _ _, Lle _ _⟩, (tdisj k i).subset sT, fun x hx ↦ hx.2,
    fun x hx ↦ (Lspec _ _ (tsub k i (sT hx))).1, fun x hx ↦ (Lspec _ _ (tsub k i (sT hx))).2,
    full1, full2⟩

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
    ((by fun_prop : Continuous fun y ↦ max (f y) 0).integrable_of_hasCompactSupport
      (.of_compactSpace _)).restrict
  have im : Integrable (fun y ↦ max (-f y) 0) (V.restrict S) :=
    ((by fun_prop : Continuous fun y ↦ max (-f y) 0).integrable_of_hasCompactSupport
      (.of_compactSpace _)).restrict
  have sum : ∫ y in S, |f y| ∂V = ∫ y in S, max (f y) 0 ∂V + ∫ y in S, max (-f y) 0 ∂V := by
    rw [← integral_add ip im]; congr 1; ext y
    rcases le_total 0 (f y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  have hV : 0 < V.real univ := measureReal_univ_pos_of_integral_abs_pos hf
  have hK : 0 < familyCount d κ := familyCount_pos d κ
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
