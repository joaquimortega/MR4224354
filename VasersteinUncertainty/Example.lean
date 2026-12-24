/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.UnitCube

/-!
# Proposition 5: an example

Carroll, Massaneda and Ortega-Cerdà, Proposition 5: the functions `f_ε(x) = h_ε(x_d)` on the unit
cube, which show that the exponent in Theorem 1 cannot be smaller than `1`. The dimension is
`d = n + 1` and `x_d` is `x (Fin.last n)`.

Every integral over the cube is reduced to an integral on `[0, 1]` (`integral_cubeVolume_last`),
and then, by the oddness of `h_ε` with respect to `1/2`, to `[0, 1/2]`. There `h_ε(s + 1/2)` lies
between the triangle of height `1/ε` and base `[0, ε]` and the same triangle plus `ε²`. The upper
bound for `W₁` uses the plan which moves `x` to its reflection `x_d ↦ 1 - x_d`; the lower bound
uses the `1`-Lipschitz function `x_d - 1/2`.

For the constant in the remark after Proposition 5 (`remark_best_constant`) see item 1.11 of
`NOTEBOOK.md`.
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
  unfold exampleProfile peakHeight
  fun_prop

/-! ### The function of one variable -/

private lemma peakHeight_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < peakHeight ε t :=
  lt_max_of_lt_left (by positivity)

private lemma peakHeight_nonneg (ε t : ℝ) : 0 ≤ peakHeight ε t :=
  le_max_of_le_left (sq_nonneg _)

/-- `h_ε` is odd with respect to `1/2`. -/
private lemma exampleProfile_one_sub (ε t : ℝ) :
    exampleProfile ε (1 - t) = -exampleProfile ε t := by
  have hP : peakHeight ε (1 - t - 1 / 2) = peakHeight ε (t - 1 / 2) := by
    unfold peakHeight
    rw [show 1 - t - 1 / 2 = -(t - 1 / 2) by ring, abs_neg]
  have h2 : 2 * (1 - t - 1 / 2) / ε ^ 2 = -(2 * (t - 1 / 2) / ε ^ 2) := by ring
  have h0 := peakHeight_nonneg ε (t - 1 / 2)
  unfold exampleProfile
  rw [hP, h2]
  generalize peakHeight ε (t - 1 / 2) = P at h0 ⊢
  generalize 2 * (t - 1 / 2) / ε ^ 2 = a
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma exampleProfile_of_half_le (ε : ℝ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    exampleProfile ε t = min (2 * (t - 1 / 2) / ε ^ 2) (peakHeight ε (t - 1 / 2)) := by
  have h0 := peakHeight_nonneg ε (t - 1 / 2)
  have h1 : 0 ≤ 2 * (t - 1 / 2) / ε ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  exact max_eq_right ((neg_nonpos.2 h0).trans (le_min h1 h0))

private lemma exampleProfile_nonneg (ε : ℝ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    0 ≤ exampleProfile ε t := by
  rw [exampleProfile_of_half_le ε ht]
  exact le_min (div_nonneg (by linarith) (sq_nonneg _)) (peakHeight_nonneg _ _)

private lemma exampleProfile_nonpos (ε : ℝ) {t : ℝ} (ht : t ≤ 1 / 2) :
    exampleProfile ε t ≤ 0 := by
  have h := exampleProfile_nonneg ε (t := 1 - t) (by linarith)
  rw [exampleProfile_one_sub] at h
  linarith

private lemma abs_exampleProfile_one_sub (ε t : ℝ) :
    |exampleProfile ε (1 - t)| = |exampleProfile ε t| := by
  rw [exampleProfile_one_sub, abs_neg]

private lemma exampleProfile_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ t) :
    exampleProfile ε t ≤ 1 / ε := by
  rw [exampleProfile_of_half_le ε ht, peakHeight, abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2)]
  rcases le_total (2 * (t - 1 / 2) / ε ^ 2) (1 / ε) with h | h
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans (max_le ?_ ?_)
    · rw [le_div_iff₀ hε, ← pow_succ]
      exact pow_le_one₀ hε.le hε'
    · have : 2 / ε = 1 / ε + 1 / ε := by ring
      linarith

private lemma abs_exampleProfile_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (t : ℝ) :
    |exampleProfile ε t| ≤ 1 / ε := by
  have key : ∀ u : ℝ, 1 / 2 ≤ u → |exampleProfile ε u| ≤ 1 / ε := fun u hu ↦ by
    rw [abs_of_nonneg (exampleProfile_nonneg ε hu)]
    exact exampleProfile_le hε hε' hu
  rcases le_total (1 / 2) t with ht | ht
  · exact key t ht
  · rw [← abs_exampleProfile_one_sub]
    exact key _ (by linarith)

private lemma exampleProfile_eq_zero_iff {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    exampleProfile ε t = 0 ↔ t = 1 / 2 := by
  have key : ∀ u : ℝ, 1 / 2 ≤ u → (exampleProfile ε u = 0 ↔ u = 1 / 2) := by
    intro u hu
    rw [exampleProfile_of_half_le ε hu]
    constructor
    · intro h
      by_contra hne
      have h1 : 0 < 2 * (u - 1 / 2) / ε ^ 2 :=
        div_pos (by linarith [lt_of_le_of_ne hu (Ne.symm hne)]) (by positivity)
      exact (lt_min h1 (peakHeight_pos hε _)).ne' h
    · rintro rfl
      rw [sub_self, mul_zero, zero_div, min_eq_left (peakHeight_nonneg _ _)]
  rcases le_total (1 / 2) t with ht | ht
  · exact key t ht
  · rw [← neg_eq_zero, ← exampleProfile_one_sub, key _ (by linarith)]
    constructor <;> intro h <;> linarith

/-! ### Integrals of the function of one variable -/

/-- The triangle of height `1/ε` and base `[0, ε]`. -/
private def triangle (ε s : ℝ) : ℝ := max 0 (min (2 * s / ε ^ 2) (2 / ε - 2 * s / ε ^ 2))

private lemma continuous_triangle (ε : ℝ) : Continuous (triangle ε) := by
  unfold triangle
  fun_prop

private lemma triangle_le_profile {ε s : ℝ} (hs : 0 ≤ s) :
    triangle ε s ≤ exampleProfile ε (s + 1 / 2) ∧
      exampleProfile ε (s + 1 / 2) ≤ triangle ε s + ε ^ 2 := by
  have ha : 0 ≤ 2 * s / ε ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  rw [exampleProfile_of_half_le ε (by linarith), peakHeight, add_sub_cancel_right,
    abs_of_nonneg hs, min_max_distrib_left, triangle]
  have h1 : 0 ≤ min (2 * s / ε ^ 2) (ε ^ 2) := le_min ha (sq_nonneg _)
  refine ⟨max_le (h1.trans (le_max_left _ _)) (le_max_right _ _), max_le ?_ ?_⟩
  · exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Integrals against the triangle, computed on the three pieces. -/
private lemma integral_mul_triangle {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ s in (0 : ℝ)..1 / 2, g s * triangle ε s =
      (∫ s in (0 : ℝ)..ε / 2, g s * (2 * s / ε ^ 2)) +
        ∫ s in ε / 2..ε, g s * (2 / ε - 2 * s / ε ^ 2) := by
  have hc : Continuous fun s ↦ g s * triangle ε s := hg.mul (continuous_triangle ε)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ g s * triangle ε s) volume a b :=
    fun a b ↦ hc.intervalIntegrable a b
  have hdiff : ∀ s : ℝ, 2 / ε - 2 * s / ε ^ 2 = 2 * (ε - s) / ε ^ 2 := fun s ↦ by
    field_simp
  have hmono : ∀ a b : ℝ, a ≤ b → 2 * a / ε ^ 2 ≤ 2 * b / ε ^ 2 := fun a b h ↦ by gcongr
  have h1 : ∫ s in (0 : ℝ)..ε / 2, g s * triangle ε s =
      ∫ s in (0 : ℝ)..ε / 2, g s * (2 * s / ε ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    have h0 : 0 ≤ 2 * s / ε ^ 2 := div_nonneg (by linarith [hs.1]) (sq_nonneg _)
    have h : 2 * s / ε ^ 2 ≤ 2 / ε - 2 * s / ε ^ 2 := by
      rw [hdiff]
      exact hmono _ _ (by linarith [hs.2])
    simp only [triangle, min_eq_left h, max_eq_right h0]
  have h2 : ∫ s in ε / 2..ε, g s * triangle ε s =
      ∫ s in ε / 2..ε, g s * (2 / ε - 2 * s / ε ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    have h0 : 0 ≤ 2 / ε - 2 * s / ε ^ 2 := by
      rw [hdiff]
      exact div_nonneg (by linarith [hs.2]) (sq_nonneg _)
    have h : 2 / ε - 2 * s / ε ^ 2 ≤ 2 * s / ε ^ 2 := by
      rw [hdiff]
      exact hmono _ _ (by linarith [hs.1])
    simp only [triangle, min_eq_right h, max_eq_right h0]
  have h3 : ∫ s in ε..1 / 2, g s * triangle ε s = 0 := by
    rw [← intervalIntegral.integral_zero (a := ε) (b := 1 / 2) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hε'] at hs
    have h : 2 / ε - 2 * s / ε ^ 2 ≤ 0 := by
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) (sq_nonneg _)
    simp only [triangle, max_eq_left ((min_le_right _ _).trans h), mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (ε / 2)) (hi (ε / 2) ε),
    h1, h2, h3, add_zero]

private lemma integral_quadratic (c d e a b : ℝ) :
    ∫ s in a..b, (c + d * s + e * s ^ 2) =
      c * (b - a) + d * (b ^ 2 - a ^ 2) / 2 + e * (b ^ 3 - a ^ 3) / 3 := by
  have h : ∀ s : ℝ, HasDerivAt (fun s ↦ c * s + d / 2 * s ^ 2 + e / 3 * s ^ 3)
      (c + d * s + e * s ^ 2) s := fun s ↦ by
    refine ((((hasDerivAt_id' s).const_mul c).add ((hasDerivAt_pow 2 s).const_mul (d / 2))).add
      ((hasDerivAt_pow 3 s).const_mul (e / 3))).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private lemma integral_triangle {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∫ s in (0 : ℝ)..1 / 2, triangle ε s = 1 / 2 := by
  have h := integral_mul_triangle hε hε' (g := fun _ ↦ 1) continuous_const
  simp only [one_mul] at h
  have e1 : ∀ s : ℝ, 2 * s / ε ^ 2 = 0 + 2 / ε ^ 2 * s + 0 * s ^ 2 := fun s ↦ by ring
  have e2 : ∀ s : ℝ, 2 / ε - 2 * s / ε ^ 2 = 2 / ε + -(2 / ε ^ 2) * s + 0 * s ^ 2 :=
    fun s ↦ by ring
  rw [h]
  simp only [e2]
  simp only [e1, integral_quadratic]
  field_simp
  ring

private lemma integral_id_mul_triangle {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∫ s in (0 : ℝ)..1 / 2, s * triangle ε s = ε / 4 := by
  have e1 : ∀ s : ℝ, s * (2 * s / ε ^ 2) = 0 + 0 * s + 2 / ε ^ 2 * s ^ 2 := fun s ↦ by ring
  have e2 : ∀ s : ℝ, s * (2 / ε - 2 * s / ε ^ 2) = 0 + 2 / ε * s + -(2 / ε ^ 2) * s ^ 2 :=
    fun s ↦ by ring
  rw [integral_mul_triangle hε hε' (g := fun s ↦ s) continuous_id']
  simp only [e2]
  simp only [e1, integral_quadratic]
  field_simp
  ring

private lemma integral_profile_half {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    1 / 2 ≤ ∫ s in (0 : ℝ)..1 / 2, exampleProfile ε (s + 1 / 2) ∧
      ∫ s in (0 : ℝ)..1 / 2, exampleProfile ε (s + 1 / 2) ≤ 1 / 2 + ε ^ 2 / 2 := by
  have hc := continuous_exampleProfile ε
  have ht := continuous_triangle ε
  have hi : IntervalIntegrable (fun s ↦ exampleProfile ε (s + 1 / 2)) volume 0 (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (ht.intervalIntegrable _ _) hi fun s hs ↦ (triangle_le_profile hs.1).1
  have h2 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hi
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ (triangle_le_profile hs.1).2
  rw [intervalIntegral.integral_add (ht.intervalIntegrable _ _) intervalIntegrable_const,
    integral_triangle hε hε', intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [integral_triangle hε hε'] at h1
  exact ⟨h1, h2.trans_eq (by ring)⟩

private lemma integral_id_mul_profile_half {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ε / 4 ≤ ∫ s in (0 : ℝ)..1 / 2, s * exampleProfile ε (s + 1 / 2) ∧
      ∫ s in (0 : ℝ)..1 / 2, s * exampleProfile ε (s + 1 / 2) ≤ ε / 4 + ε ^ 2 / 8 := by
  have hc := continuous_exampleProfile ε
  have ht := continuous_triangle ε
  have hi : IntervalIntegrable (fun s ↦ s * exampleProfile ε (s + 1 / 2)) volume 0 (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hit : IntervalIntegrable (fun s ↦ s * triangle ε s) volume 0 (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hie : IntervalIntegrable (fun s : ℝ ↦ s * ε ^ 2) volume 0 (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hit hi
    fun s hs ↦ mul_le_mul_of_nonneg_left (triangle_le_profile hs.1).1 hs.1
  have h2 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hi
    (hit.add hie) fun s hs ↦
      (mul_le_mul_of_nonneg_left (triangle_le_profile hs.1).2 hs.1).trans_eq (mul_add _ _ _)
  rw [intervalIntegral.integral_add hit hie, integral_id_mul_triangle hε hε',
    intervalIntegral.integral_mul_const, integral_id] at h2
  rw [integral_id_mul_triangle hε hε'] at h1
  exact ⟨h1, h2.trans_eq (by ring)⟩

/-- A function symmetric with respect to `1/2` is integrated on one half. -/
private lemma integral_of_symmetric {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ t, g (1 - t) = g t) :
    ∫ t in (0 : ℝ)..1, g t = 2 * ∫ s in (0 : ℝ)..1 / 2, g (s + 1 / 2) := by
  have h1 : ∫ t in (0 : ℝ)..1 / 2, g t = ∫ t in (1 / 2 : ℝ)..1, g t := by
    have := intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1 / 2) 1
    simp only [h] at this
    rw [this]
    norm_num
  have h2 : ∫ s in (0 : ℝ)..1 / 2, g (s + 1 / 2) = ∫ t in (1 / 2 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_comp_add_right g]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 / 2))
    (hg.intervalIntegrable (1 / 2) 1), h1, h2, two_mul]

/-! ### Reduction to one variable -/

/-- The integral on the cube of a function of the last coordinate. -/
private lemma integral_cubeVolume_last (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g (x.val (Fin.last n)) ∂cubeVolume (n + 1) = ∫ t in (0 : ℝ)..1, g t := by
  have hprob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [cubeVolume, integral_subtype_comap (measurableSet_unitCube _) fun x ↦ g (x (Fin.last n)),
    unitCube_eq_preimage,
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurableEmbedding
      (fun y ↦ g (y (Fin.last n))), volume_pi, Measure.restrict_pi_pi,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have he := measurePreserving_eval (fun _ : Fin (n + 1) ↦ volume.restrict (Icc (0 : ℝ) 1))
    (Fin.last n)
  conv_rhs => rw [← he.map_eq]
  exact (integral_map he.measurable.aemeasurable hg.aestronglyMeasurable).symm

/-! ### The function on the cube -/

/-- The function `f_ε(x) = h_ε(x_d)` on the unit cube. -/
@[expose] def exampleFun (n : ℕ) (ε : ℝ) : C(unitCube (n + 1), ℝ) where
  toFun x := exampleProfile ε (x.val (Fin.last n))
  continuous_toFun := by
    have := continuous_exampleProfile ε
    fun_prop

/-- `f_ε` has zero mean. -/
theorem integral_exampleFun (n : ℕ) (ε : ℝ) : ∫ x, exampleFun n ε x ∂cubeVolume (n + 1) = 0 := by
  have hc := continuous_exampleProfile ε
  have h := intervalIntegral.integral_comp_sub_left (exampleProfile ε) (a := 0) (b := 1) 1
  simp only [exampleProfile_one_sub, intervalIntegral.integral_neg, sub_self, sub_zero] at h
  refine (integral_cubeVolume_last n hc).trans ?_
  linarith

/-- **Proposition 5 (i)**: `‖f_ε‖_∞ = 1/ε`. -/
theorem norm_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ‖exampleFun n ε‖ = 1 / ε := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).2 fun x ↦
    abs_exampleProfile_le hε hε' _) ?_
  have hx : WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ 1 / 2 + ε / 2) ∈ unitCube (n + 1) :=
    fun _ ↦ show 1 / 2 + ε / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩
  have hval : exampleProfile ε (1 / 2 + ε / 2) = 1 / ε := by
    have h1 : 2 * (ε / 2) / ε ^ 2 = 1 / ε := by field_simp
    have h2 : 2 / ε - 1 / ε = 1 / ε := by ring
    have h3 : ε ^ 2 ≤ 1 / ε := by
      rw [le_div_iff₀ hε, ← pow_succ]
      exact pow_le_one₀ hε.le hε'
    rw [exampleProfile_of_half_le ε (by linarith), peakHeight, add_sub_cancel_left,
      abs_of_pos (by positivity : 0 < ε / 2), h1, h2, max_eq_right h3, min_self]
  refine le_trans ?_ ((exampleFun n ε).norm_coe_le_norm ⟨_, hx⟩)
  exact hval.ge.trans (le_abs_self _)

/-- **Proposition 5 (i)**: `1 ≤ ‖f_ε‖₁ ≤ 1 + ε²`. -/
theorem integral_abs_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    1 ≤ ∫ x, |exampleFun n ε x| ∂cubeVolume (n + 1) ∧
      ∫ x, |exampleFun n ε x| ∂cubeVolume (n + 1) ≤ 1 + ε ^ 2 := by
  have hc := continuous_exampleProfile ε
  have h : ∫ x, |exampleFun n ε x| ∂cubeVolume (n + 1) =
      2 * ∫ s in (0 : ℝ)..1 / 2, exampleProfile ε (s + 1 / 2) := by
    refine (integral_cubeVolume_last n hc.abs).trans ?_
    rw [integral_of_symmetric hc.abs (abs_exampleProfile_one_sub ε)]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    exact abs_of_nonneg (exampleProfile_nonneg ε (by linarith [hs.1]))
  have h' := integral_profile_half hε hε'
  rw [h]
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- **Proposition 5 (ii)**: `Z(f_ε) = {x : x_d = 1/2}`. -/
theorem zeroSet_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    zeroSet (exampleFun n ε) = {x | x.val (Fin.last n) = 1 / 2} := by
  ext x
  exact exampleProfile_eq_zero_iff hε _

/-- **Proposition 5 (ii)**: `H^{d-1}(Z(f_ε)) = 1`. -/
theorem hausdorffMeasure_zeroSet_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    μHE[n] (zeroSet (exampleFun n ε)) = 1 := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp y) (1 / 2))
  have hg : Isometry g := Isometry.of_dist_eq fun y z ↦ by
    simp [g, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  have himage : Subtype.val '' zeroSet (exampleFun n ε) = g '' unitCube n := by
    rw [zeroSet_exampleFun n hε]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.toLp 2 (Fin.init (WithLp.ofLp x.val)), fun i ↦ x.property i.castSucc, ?_⟩
      have hx' : x.val (Fin.last n) = 1 / 2 := hx
      simp only [g, ← hx', Fin.snoc_init_self, WithLp.toLp_ofLp]
    · rintro ⟨z, hz, rfl⟩
      have hmem : g z ∈ unitCube (n + 1) := by
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [g, Fin.snoc_last]
          norm_num
        · simpa only [g, Fin.snoc_castSucc] using hz j
      refine ⟨⟨g z, hmem⟩, ?_, rfl⟩
      simp only [g, mem_ofPred_eq, Fin.snoc_last]
  rw [← isometry_subtypeVal.euclideanHausdorffMeasure_image, himage,
    hg.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    unitCube_eq_preimage,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp

/-- The reflection `x_d ↦ 1 - x_d` of the cube. -/
private lemma exists_reflection (n : ℕ) :
    ∃ r : unitCube (n + 1) → unitCube (n + 1),
      MeasurePreserving r (cubeVolume (n + 1)) (cubeVolume (n + 1)) ∧
      (∀ x, (r x).val (Fin.last n) = 1 - x.val (Fin.last n)) ∧
      ∀ x, dist x (r x) = |1 - 2 * x.val (Fin.last n)| := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
      if i = Fin.last n then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let R : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ L y + EuclideanSpace.single (Fin.last n) 1
  have hR : MeasurePreserving R volume volume :=
    (measurePreserving_add_right volume _).comp L.measurePreserving
  have hlast : ∀ y, R y (Fin.last n) = 1 - y (Fin.last n) := fun y ↦ by
    simp [R, L, neg_add_eq_sub]
  have hne : ∀ y i, i ≠ Fin.last n → R y i = y i := fun y i hi ↦ by
    simp [R, L, hi]
  have hRR : Function.Involutive R := fun y ↦ by
    ext i
    by_cases hi : i = Fin.last n
    · subst hi
      rw [hlast, hlast, sub_sub_cancel]
    · rw [hne _ _ hi, hne _ _ hi]
  have hmaps : ∀ y ∈ unitCube (n + 1), R y ∈ unitCube (n + 1) := fun y hy i ↦ by
    by_cases hi : i = Fin.last n
    · subst hi
      rw [hlast]
      exact ⟨by linarith [(hy (Fin.last n)).2], by linarith [(hy (Fin.last n)).1]⟩
    · rw [hne _ _ hi]
      exact hy i
  let r : unitCube (n + 1) → unitCube (n + 1) := fun x ↦ ⟨R x.val, hmaps _ x.property⟩
  have hrm : Measurable r := (hR.measurable.comp measurable_subtypeVal).subtype_mk
  refine ⟨r, ⟨hrm, ?_⟩, fun x ↦ hlast _, fun x ↦ ?_⟩
  · ext s hs
    have himage : Subtype.val '' (r ⁻¹' s) = R ⁻¹' (Subtype.val '' s) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨r x, hx, rfl⟩
      · rintro ⟨z, hz, hzy⟩
        have hy : y ∈ unitCube (n + 1) := by
          have := hmaps _ z.property
          rwa [hzy, hRR] at this
        refine ⟨⟨y, hy⟩, ?_, rfl⟩
        have : r ⟨y, hy⟩ = z := Subtype.ext hzy.symm
        rwa [mem_preimage, this]
    have hm := measurableSet_unitCube (n + 1)
    rw [Measure.map_apply hrm hs, cubeVolume, comap_subtypeVal_apply hm,
      comap_subtypeVal_apply hm, himage,
      hR.measure_preimage (hm.subtype_image hs).nullMeasurableSet]
  · have h : x.val - R x.val =
        EuclideanSpace.single (Fin.last n) (2 * x.val (Fin.last n) - 1) := by
      ext i
      by_cases hi : i = Fin.last n
      · subst hi
        rw [PiLp.sub_apply, hlast, PiLp.single_apply, ite_eq_left rfl]
        ring
      · rw [PiLp.sub_apply, hne _ _ hi, PiLp.single_apply, ite_eq_right hi, sub_self]
    rw [Subtype.dist_eq, dist_eq_norm, h, PiLp.norm_single, Real.norm_eq_abs, abs_sub_comm]

/-- The lower bound for `W₁`, with the `1`-Lipschitz function `x_d - 1/2`. -/
private lemma le_transportCost_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ENNReal.ofReal (ε / 2) ≤ transportCost (cubeVolume (n + 1)) (exampleFun n ε) := by
  have hc := continuous_exampleProfile ε
  have hint := integral_id_mul_profile_half hε hε'
  set f := exampleFun n ε
  have hfi : Integrable f (cubeVolume (n + 1)) := integrable_of_continuous _ f.continuous
  have := isFiniteMeasure_posMeasure hfi
  have := isFiniteMeasure_negMeasure hfi
  let h : unitCube (n + 1) → ℝ := fun x ↦ x.val (Fin.last n) - 1 / 2
  have hh : LipschitzWith 1 h := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    simp only [h, sub_sub_sub_cancel_right]
    exact PiLp.norm_apply_le (x.val - y.val) (Fin.last n)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_integral_sub_le_vaserstein hh)
  have hhf : Integrable (fun x ↦ h x * f x) (cubeVolume (n + 1)) :=
    integrable_of_continuous _ (hh.continuous.mul f.continuous)
  rw [integral_posMeasure_sub_integral_negMeasure f.continuous.aestronglyMeasurable hhf]
  have hφ : Continuous fun t ↦ (t - 1 / 2) * exampleProfile ε t := by fun_prop
  have hI : ∫ x, h x * f x ∂cubeVolume (n + 1) =
      2 * ∫ s in (0 : ℝ)..1 / 2, s * exampleProfile ε (s + 1 / 2) := by
    refine (integral_cubeVolume_last n hφ).trans ?_
    rw [integral_of_symmetric hφ fun t ↦ by rw [exampleProfile_one_sub]; ring]
    simp only [add_sub_cancel_right]
  rw [hI]
  linarith [hint.1]

/-- The plan which moves each point of `f_ε⁺ dV` to its reflection is a transport plan between
`f_ε⁺ dV` and `f_ε⁻ dV`. -/
private lemma isCoupling_reflection (n : ℕ) (ε : ℝ) {r : unitCube (n + 1) → unitCube (n + 1)}
    (hr : MeasurePreserving r (cubeVolume (n + 1)) (cubeVolume (n + 1)))
    (hlast : ∀ x, (r x).val (Fin.last n) = 1 - x.val (Fin.last n)) :
    IsCoupling ((posMeasure (cubeVolume (n + 1)) (exampleFun n ε)).map fun x ↦ (x, r x))
      (posMeasure (cubeVolume (n + 1)) (exampleFun n ε))
      (negMeasure (cubeVolume (n + 1)) (exampleFun n ε)) := by
  set f := exampleFun n ε
  have hfr : ∀ x, f (r x) = -f x := fun x ↦ by
    change exampleProfile ε ((r x).val (Fin.last n)) = -exampleProfile ε (x.val (Fin.last n))
    rw [hlast, exampleProfile_one_sub]
  have hm : Measurable fun x ↦ ENNReal.ofReal (-f x) :=
    f.continuous.measurable.neg.ennreal_ofReal
  have hmap : (posMeasure (cubeVolume (n + 1)) f).map r =
      negMeasure (cubeVolume (n + 1)) f := by
    ext s hs
    rw [Measure.map_apply hr.measurable hs, posMeasure, negMeasure,
      withDensity_apply _ (hs.preimage hr.measurable), withDensity_apply _ hs,
      ← hr.setLIntegral_comp_preimage hs hm]
    simp only [hfr, neg_neg]
  have hpair : Measurable fun x ↦ (x, r x) := measurable_id.prodMk hr.measurable
  constructor
  · rw [Measure.map_map measurable_fst hpair]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hpair]
    exact hmap

/-- The upper bound for `W₁`, with the plan which moves each point to its reflection. -/
private lemma transportCost_exampleFun_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    transportCost (cubeVolume (n + 1)) (exampleFun n ε) ≤
      ENNReal.ofReal (ε / 2 + ε ^ 2 / 4) := by
  have hc := continuous_exampleProfile ε
  have hint := integral_id_mul_profile_half hε hε'
  obtain ⟨r, hr, hlast, hdist⟩ := exists_reflection n
  refine iInf_le_of_le _ (iInf_le_of_le (isCoupling_reflection n ε hr hlast) ?_)
  set f := exampleFun n ε
  let φ : ℝ → ℝ := fun t ↦ max (exampleProfile ε t) 0 * |1 - 2 * t|
  have hφ : Continuous φ := by
    unfold φ
    fun_prop
  have hcost : ∫⁻ z, edist z.1 z.2
        ∂((posMeasure (cubeVolume (n + 1)) f).map fun x ↦ (x, r x)) =
      ∫⁻ x, ENNReal.ofReal (φ (x.val (Fin.last n))) ∂cubeVolume (n + 1) := by
    have hpair : Measurable fun x ↦ (x, r x) := measurable_id.prodMk hr.measurable
    rw [lintegral_map (by fun_prop) hpair, posMeasure]
    change ∫⁻ x, edist x (r x)
      ∂(cubeVolume (n + 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)) = _
    have he : Measurable fun x ↦ edist x (r x) := measurable_id.edist hr.measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ f.continuous.measurable.ennreal_ofReal he]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (exampleProfile ε (x.val (Fin.last n))) * edist x (r x) = _
    rw [edist_dist, hdist, ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le]
  have hφi : Integrable (fun x : unitCube (n + 1) ↦ φ (x.val (Fin.last n)))
      (cubeVolume (n + 1)) :=
    integrable_of_continuous _ (by fun_prop)
  rw [hcost, ← ofReal_integral_eq_lintegral_ofReal hφi
    (.of_forall fun x ↦ mul_nonneg (le_max_right _ _) (abs_nonneg _)),
    integral_cubeVolume_last n hφ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ t in (0 : ℝ)..1 / 2, φ t = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [φ, max_eq_right (exampleProfile_nonpos ε ht.2), zero_mul]
  have h2 : ∫ t in (1 / 2 : ℝ)..1, φ t =
      2 * ∫ s in (0 : ℝ)..1 / 2, s * exampleProfile ε (s + 1 / 2) := by
    have := intervalIntegral.integral_comp_add_right φ (a := 0) (b := 1 / 2) (1 / 2)
    norm_num only at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    have h0 : |1 - 2 * (s + 1 / 2)| = 2 * s := by
      rw [abs_of_nonpos (by linarith [hs.1])]
      ring
    simp only [φ, h0, max_eq_left (exampleProfile_nonneg ε (t := s + 1 / 2)
      (by linarith [hs.1]))]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hφ.intervalIntegrable 0 (1 / 2))
    (hφ.intervalIntegrable (1 / 2) 1), h1, h2, zero_add]
  linarith [hint.2]

/-- **Proposition 5 (iii)**: `ε/2 ≤ W₁(f_ε⁺, f_ε⁻) ≤ ε/2 + ε²/4`. -/
theorem vaserstein_exampleFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ENNReal.ofReal (ε / 2) ≤
        transportCost (cubeVolume (n + 1)) (exampleFun n ε) ∧
      transportCost (cubeVolume (n + 1)) (exampleFun n ε) ≤
        ENNReal.ofReal (ε / 2 + ε ^ 2 / 4) :=
  ⟨le_transportCost_exampleFun n hε hε', transportCost_exampleFun_le n hε hε'⟩

/-- The right side of the inequality of Theorem 1 for `f_ε`, with `‖f_ε‖_∞ = 1/ε`,
`H^n(Z(f_ε)) = 1` and the upper bound for `W₁`. -/
private lemma transportCost_mul_exampleFun_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (y : ℝ≥0∞) :
    transportCost (cubeVolume (n + 1)) (exampleFun n ε) *
        μHE[n + 1 - 1] (zeroSet (exampleFun n ε)) * y ≤
      ENNReal.ofReal (ε / 2 + ε ^ 2 / 4) * y := by
  rw [Nat.add_sub_cancel, hausdorffMeasure_zeroSet_exampleFun n hε, mul_one]
  exact mul_le_mul_left (vaserstein_exampleFun n hε hε').2 _

/-- **Proposition 5.** The inequality of Theorem 1 does not hold with an exponent `α < 1`. -/
theorem proposition5 {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : α < 1) :
    ¬∃ C : ℝ, 0 < C ∧ ∀ f : C(unitCube d, ℝ), ∫ x, f x ∂cubeVolume d = 0 →
      ENNReal.ofReal (C * ∫ x, |f x| ∂cubeVolume d) ≤
        transportCost (cubeVolume d) f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ x, |f x| ∂cubeVolume d) ^ α) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have ht : Filter.Tendsto (fun ε : ℝ ↦ 2 ^ |α| * ε ^ (1 - α)) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul (2 ^ |α|)
  have hhalf : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε ≤ 1 / 2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  obtain ⟨ε, ⟨hsmall, hε'⟩, hε⟩ :=
    (((ht.eventually_lt_const hC).and hhalf).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  have hm := integral_abs_exampleFun n hε hε'
  have key := (h (exampleFun n ε) (integral_exampleFun n ε)).trans
    (transportCost_mul_exampleFun_le n hε hε' _)
  rw [norm_exampleFun n hε (by linarith)] at key
  generalize ∫ x, |exampleFun n ε x| ∂cubeVolume (n + 1) = m at hm key
  have hm1 : 1 ≤ m := hm.1
  have hm0 : 0 < m := by linarith
  have hm2 : m ≤ 2 := by nlinarith [hm.2]
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have hpow : (1 / ε / m) ^ α = ε ^ (-α) * m ^ (-α) := by
    rw [div_div, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      Real.mul_rpow hε.le hm0.le]
  have hmα : m ^ (-α) ≤ 2 ^ |α| :=
    (Real.rpow_le_rpow_of_exponent_le hm1 (neg_le_abs α)).trans
      (Real.rpow_le_rpow hm0.le hm2 (abs_nonneg _))
  have hεα : ε * ε ^ (-α) = ε ^ (1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
  have : C ≤ 2 ^ |α| * ε ^ (1 - α) :=
    calc C ≤ C * m := le_mul_of_one_le_right hC.le hm1
      _ ≤ (ε / 2 + ε ^ 2 / 4) * (1 / ε / m) ^ α := key
      _ ≤ ε * (ε ^ (-α) * m ^ (-α)) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ ε * (ε ^ (-α) * 2 ^ |α|) := by gcongr
      _ = 2 ^ |α| * ε ^ (1 - α) := by rw [← hεα]; ring
  linarith

/-- **The remark after Proposition 5**: the inequality `W₁(f⁺, f⁻) H^{d-1}(Z(f)) ‖f‖_∞ ≥ C ‖f‖₁²`,
which is (1) for `d = 2`, does not hold with `C > 1/2`. (The paper says `C > 1`.) -/
theorem remark_best_constant {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 1 / 2 < C) :
    ¬∀ f : C(unitCube d, ℝ), ∫ x, f x ∂cubeVolume d = 0 →
      ENNReal.ofReal (C * (∫ x, |f x| ∂cubeVolume d) ^ 2) ≤
        transportCost (cubeVolume d) f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ‖f‖ := by
  intro h
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨ε, hε, hε', hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ≤ C - 1 / 2 :=
    ⟨min (1 / 2) (C - 1 / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have hm := integral_abs_exampleFun n hε hε'
  have key := (h (exampleFun n ε) (integral_exampleFun n ε)).trans
    (transportCost_mul_exampleFun_le n hε hε' _)
  rw [norm_exampleFun n hε (by linarith)] at key
  generalize ∫ x, |exampleFun n ε x| ∂cubeVolume (n + 1) = m at hm key
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have h1 : (ε / 2 + ε ^ 2 / 4) * (1 / ε) = 1 / 2 + ε / 4 := by
    field_simp
  have h2 : C ≤ C * m ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm.1)
  linarith

end VasersteinUncertainty
