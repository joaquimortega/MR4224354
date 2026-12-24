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
`n`-dimensional Hausdorff measure of `{g = 0}` is at least
`c min(|{g > 0}|, |{g < 0}|)^{n/(n+1)}`. Carroll, Massaneda and Ortega-Cerdà quote (10) for cubes;
the corrigendum needs it for the intersection of a cube with `Q₀`. The distance is the one of the
maximum.

## Implementation notes

The proof is elementary: `volume_mul_volume_le` crosses the zero set by changing one coordinate
at a time, and the grid-lines lemma of the Gagliardo–Nirenberg inequality
(`MeasureTheory.lintegral_prod_lintegral_pow_le`) gives the exponent `n / (n + 1)`. The constant is
`5 (n + 1)`.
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
theorem volume_lineSet_le {a b : Fin (n + 1) → ℝ} {Z : Set (Fin (n + 1) → ℝ)}
    (i : Fin (n + 1)) :
    volume (lineSet a b Z i) ≤ ENNReal.ofReal (b i - a i) * μH[n] Z := by
  have hL : LipschitzWith 1 (fun u : Fin (n + 1) → ℝ ↦ i.removeNth u) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simp only [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).2 fun j ↦ dist_le_pi_dist u v _
  have hsub : lineSet a b Z i ⊆ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹'
      (Icc (a i) (b i) ×ˢ ((fun u : Fin (n + 1) → ℝ ↦ i.removeNth u) '' Z)) := by
    rintro u ⟨hu, t, -, htZ⟩
    refine ⟨⟨hu.1 i, hu.2 i⟩, _, htZ, ?_⟩
    ext j
    simp only [Fin.removeNth, Function.update_of_ne (Fin.succAbove_ne i j)]
    rfl
  refine (measure_mono hsub).trans ?_
  rw [(volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  gcongr
  have h1 : (volume : Measure (Fin n → ℝ)) = μH[(n : ℝ)] := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin n)).symm
  rw [h1]
  simpa using hL.hausdorffMeasure_image_le (d := n) (by positivity) Z

private lemma update_mem_Icc {a b u : Fin (n + 1) → ℝ} (hu : u ∈ Icc a b) {i : Fin (n + 1)}
    {t : ℝ} (ht : t ∈ Icc (a i) (b i)) : Function.update u i t ∈ Icc a b :=
  ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hu.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hu.2 j⟩⟩

/-- If `g` changes sign (or vanishes) between `u` and the point obtained by changing its `i`-th
coordinate into `t`, then the segment of the box through `u` in the direction `i` meets the zero
set of `g`. -/
private lemma mem_lineSet_zero {a b u : Fin (n + 1) → ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hu : u ∈ Icc a b) {i : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ Icc (a i) (b i)) (h0 : (0 : ℝ) ∈ uIcc (g u) (g (Function.update u i t))) :
    u ∈ lineSet a b {u ∈ Icc a b | g u = 0} i := by
  have hsub : uIcc (u i) t ⊆ Icc (a i) (b i) := uIcc_subset_Icc ⟨hu.1 i, hu.2 i⟩ ht
  have hcont : ContinuousOn (fun s ↦ g (Function.update u i s)) (uIcc (u i) t) :=
    hg.comp (f := fun s ↦ Function.update u i s) (Continuous.continuousOn (by fun_prop))
      fun s hs ↦ update_mem_Icc hu (hsub hs)
  rw [← Function.update_eq_self i u, Function.update_idem] at h0
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hcont h0
  exact ⟨hu, s, hsub hs, update_mem_Icc hu (hsub hs), hs0⟩

/-- The point with the first `k` coordinates of `v` and the other ones of `u`. -/
private def mix (k : ℕ) (u v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦ if j.val < k then v j else u j

private lemma mix_mem_Icc {a b u v : Fin (n + 1) → ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (k : ℕ) : mix k u v ∈ Icc a b := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only [mix] <;> split_ifs
  exacts [hv.1 j, hu.1 j, hv.2 j, hu.2 j]

/-- To go from `u`, with `g u > 0`, to `v`, with `g v < 0`, changing one coordinate at a time, one
has to cross the zero set of `g`. -/
private lemma exists_mix_mem_lineSet {a b : Fin (n + 1) → ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc a b)) {u v : Fin (n + 1) → ℝ} (hu : u ∈ Icc a b) (hgu : 0 < g u)
    (hv : v ∈ Icc a b) (hgv : g v < 0) :
    ∃ i : Fin (n + 1), mix i.val u v ∈ lineSet a b {u ∈ Icc a b | g u = 0} i := by
  have hex : ∃ i < n + 1, 0 < g (mix i u v) ∧ g (mix (i + 1) u v) ≤ 0 := by
    by_contra! hcon
    have hpos : ∀ k ≤ n + 1, 0 < g (mix k u v) := by
      intro k
      induction k with
      | zero =>
        have h0 : mix 0 u v = u := funext fun j ↦ by simp [mix]
        exact fun _ ↦ h0.symm ▸ hgu
      | succ k ih => exact fun hk ↦ hcon k hk (ih (Nat.le_of_succ_le hk))
    have hlast : mix (n + 1) u v = v := funext fun j ↦ by simp [mix, Fin.is_le]
    exact (hgv.trans (hlast ▸ hpos (n + 1) le_rfl)).false
  obtain ⟨k, hk, h1, h2⟩ := hex
  set i : Fin (n + 1) := ⟨k, hk⟩
  have hsucc : mix (k + 1) u v = Function.update (mix k u v) i (v i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [mix, i]
    · have hjk : j.val ≠ k := fun e ↦ hj (Fin.ext e)
      have : j.val < k + 1 ↔ j.val < k := by omega
      simp [mix, Function.update_of_ne hj, this]
  refine ⟨i, mem_lineSet_zero hg (mix_mem_Icc hu hv k) (t := v i) ⟨hv.1 i, hv.2 i⟩ ?_⟩
  rw [← hsucc]
  exact mem_uIcc.2 (Or.inr ⟨h2, h1.le⟩)

/-- The exchange of the first `k` coordinates of two points preserves the volume. -/
private lemma exists_measurePreserving_mix (n k : ℕ) :
    ∃ T : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      MeasurePreserving T ∧ ∀ p, T p = (mix k p.1 p.2, mix k p.2 p.1) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1))
  let σ : Fin (n + 1) → ℝ × ℝ → ℝ × ℝ := fun j ↦ if j.val < k then Prod.swap else id
  have hσ : ∀ j, MeasurePreserving (σ j) volume volume := by
    intro j
    dsimp only [σ]
    split_ifs
    exacts [Measure.measurePreserving_swap, MeasurePreserving.id _]
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1))
  have hcomp := he.comp ((volume_preserving_pi hσ).comp (he.symm e))
  let T : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun p ↦ (mix k p.1 p.2, mix k p.2 p.1)
  have hTeq : (e ∘ (fun (z : Fin (n + 1) → ℝ × ℝ) j ↦ σ j (z j)) ∘ e.symm) = T := by
    funext p
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      by_cases h : j.val < k <;>
      simp [T, mix, σ, e, h, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [hTeq] at hcomp
  have hinv : Function.Involutive T := fun p ↦ by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      by_cases h : j.val < k <;> simp [T, mix, h]
  exact ⟨⟨hinv.toPerm T, hcomp.measurable, hcomp.measurable⟩, hcomp, fun _ ↦ rfl⟩

/-- `|A| |B| ≤ ∑_i |{u : the segment in the direction i meets Z}| |Q|`: to go from `u ∈ A` to
`v ∈ B` changing one coordinate at a time, one has to cross `Z`. -/
theorem volume_mul_volume_le {a b : Fin (n + 1) → ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    volume {u ∈ Icc a b | 0 < g u} * volume {u ∈ Icc a b | g u < 0} ≤
      ∑ i, volume (lineSet a b {u ∈ Icc a b | g u = 0} i) * volume (Icc a b) := by
  choose T hTm hTa using exists_measurePreserving_mix n
  set L := fun i ↦ lineSet a b {u ∈ Icc a b | g u = 0} i
  have hsub : {u ∈ Icc a b | 0 < g u} ×ˢ {u ∈ Icc a b | g u < 0} ⊆
      ⋃ i : Fin (n + 1), T i.val ⁻¹' (L i ×ˢ Icc a b) := by
    rintro ⟨u, v⟩ ⟨⟨hu, hgu⟩, hv, hgv⟩
    obtain ⟨i, hi⟩ := exists_mix_mem_lineSet hg hu hgu hv hgv
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [mem_preimage, hTa]
    exact ⟨hi, mix_mem_Icc hv hu _⟩
  rw [← Measure.prod_prod, ← Measure.volume_eq_prod]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ ↦ le_of_eq ?_
  rw [(hTm _).measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]

/-- The set of the lines in the direction `i` which meet a compact set is measurable. -/
private lemma measurableSet_lineSet {a b : Fin (n + 1) → ℝ} {Z : Set (Fin (n + 1) → ℝ)}
    (hZ : IsCompact Z) (hZab : Z ⊆ Icc a b) (i : Fin (n + 1)) :
    MeasurableSet (lineSet a b Z i) := by
  have : lineSet a b Z i = Icc a b ∩ (fun u : Fin (n + 1) → ℝ ↦ i.removeNth u) ⁻¹'
      ((fun u : Fin (n + 1) → ℝ ↦ i.removeNth u) '' Z) := by
    ext u
    refine ⟨fun ⟨hu, t, _, htZ⟩ ↦ ⟨hu, _, htZ, ?_⟩, fun ⟨hu, z, hz, hzu⟩ ↦ ?_⟩
    · ext k
      simp [Fin.removeNth]
    · refine ⟨hu, z i, ⟨(hZab hz).1 i, (hZab hz).2 i⟩, ?_⟩
      have : Function.update u i (z i) = z := by
        rw [Function.update_eq_iff]
        refine ⟨rfl, fun k hk ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
        exact (congrFun hzu m).symm
      rwa [this]
  rw [this]
  have hc : Continuous (fun u : Fin (n + 1) → ℝ ↦ i.removeNth u) :=
    continuous_pi fun k ↦ continuous_apply _
  exact measurableSet_Icc.inter ((hZ.image hc).isClosed.preimage hc).measurableSet

/-- The grid-lines lemma in the form used here: if a measurable function `φ` has integral at least
`1` on every line through a point of `A` parallel to an axis, then `|A| ≤ (∫ φ) ^ ((n+1)/n)`. -/
private lemma volume_le_rpow_lintegral {A : Set (Fin (n + 1) → ℝ)} (hA : MeasurableSet A)
    (hn : 0 < n) {φ : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hline : ∀ u ∈ A, ∀ i, 1 ≤ ∫⁻ t, φ (Function.update u i t)) :
    volume A ≤ (∫⁻ u, φ u) ^ (((n : ℝ) + 1) / n) := by
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) - 1 = n := by
    rw [Fintype.card_fin, Nat.cast_add_one, add_sub_cancel_right]
  have hconj : Real.HolderConjugate (Fintype.card (Fin (n + 1))) (((n : ℝ) + 1) / n) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Fintype.card_fin, Nat.cast_add_one]
    refine Real.holderConjugate_iff.2 ⟨by linarith, ?_⟩
    field_simp
    ring
  refine le_trans ?_ (lintegral_prod_lintegral_pow_le (A := fun _ ↦ ℝ) (fun _ ↦ volume)
    hconj hφ)
  rw [← volume_pi, ← lintegral_indicator_one hA]
  refine lintegral_mono fun u ↦ ?_
  by_cases hu : u ∈ A
  swap
  · rw [indicator_of_notMem hu]
    exact zero_le
  rw [indicator_of_mem hu]
  exact Finset.one_le_prod fun i _ ↦
    ENNReal.one_le_rpow (hline u hu i) (by rw [hcard]; positivity)

/-- The function `∑_j l_j⁻¹ 1_{L_j} + (2/l) 1_A` to which the grid-lines lemma is applied. Here
`l_j = b j - a j` and `L_j = lineSet a b Z j`. -/
private noncomputable def gridDensity (a b : Fin (n + 1) → ℝ) (l : ℝ)
    (Z A : Set (Fin (n + 1) → ℝ)) (u : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  (∑ j, (lineSet a b Z j).indicator (fun _ ↦ (ENNReal.ofReal (b j - a j))⁻¹) u) +
    A.indicator (fun _ ↦ ENNReal.ofReal (2 / l)) u

private lemma measurable_gridDensity {a b : Fin (n + 1) → ℝ} {l : ℝ}
    {Z A : Set (Fin (n + 1) → ℝ)} (hL : ∀ j, MeasurableSet (lineSet a b Z j))
    (hA : MeasurableSet A) : Measurable (gridDensity a b l Z A) :=
  (Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.indicator (hL j)).add
    (measurable_const.indicator hA)

/-- `∫ gridDensity ≤ 5 (n + 1) H^n(Z)`, if `|A| ≤ 2 (n + 1) l H^n(Z)`. -/
private lemma lintegral_gridDensity_le {a b : Fin (n + 1) → ℝ} {l : ℝ} (hl : 0 < l)
    (hside : ∀ i, 0 < b i - a i) {Z A : Set (Fin (n + 1) → ℝ)}
    (hL : ∀ j, MeasurableSet (lineSet a b Z j)) (hA : MeasurableSet A)
    (hvol : volume A ≤ 2 * ((n + 1) * (ENNReal.ofReal l * μH[n] Z))) :
    ∫⁻ u, gridDensity a b l Z A u ≤ 5 * (n + 1) * μH[n] Z := by
  set h := μH[n] Z with hhdef
  have e : ∫⁻ u, gridDensity a b l Z A u =
      (∑ j, (ENNReal.ofReal (b j - a j))⁻¹ * volume (lineSet a b Z j)) +
        ENNReal.ofReal (2 / l) * volume A := by
    unfold gridDensity
    rw [lintegral_add_right _ (measurable_const.indicator hA),
      lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hL j),
      lintegral_indicator_const hA]
    simp_rw [lintegral_indicator_const (hL _)]
  have hsum : ∑ j, (ENNReal.ofReal (b j - a j))⁻¹ * volume (lineSet a b Z j) ≤
      (n + 1) * h := by
    refine (Finset.sum_le_card_nsmul _ _ h fun j _ ↦ ?_).trans_eq (by simp)
    refine (mul_le_mul_right (volume_lineSet_le j) _).trans_eq ?_
    rw [← mul_assoc, ← hhdef, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (hside j)).ne'
      ENNReal.ofReal_ne_top, one_mul]
  have hlast : ENNReal.ofReal (2 / l) * volume A ≤ 4 * ((n + 1) * h) := by
    refine (mul_le_mul_right hvol _).trans_eq ?_
    have : ENNReal.ofReal (2 / l) * ENNReal.ofReal l = 2 := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hl.ne', ENNReal.ofReal_ofNat]
    calc _ = 2 * (ENNReal.ofReal (2 / l) * ENNReal.ofReal l) * ((n + 1) * h) := by ring
      _ = 4 * ((n + 1) * h) := by rw [this]; norm_num
  rw [e]
  exact (add_le_add hsum hlast).trans_eq (by ring)

/-- On every line through a point of `{g > 0}` parallel to an axis, the integral of `gridDensity`
is at least `1`: either the line meets the zero set, or it lies in `{g > 0}`. -/
private lemma one_le_lintegral_gridDensity {a b : Fin (n + 1) → ℝ} {l : ℝ} (hl : 0 < l)
    (hside : ∀ i, 0 < b i - a i) (hside' : ∀ i, l / 2 ≤ b i - a i)
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg : ContinuousOn g (Icc a b)) {u : Fin (n + 1) → ℝ}
    (hu : u ∈ Icc a b) (hgu : 0 < g u) (i : Fin (n + 1)) :
    1 ≤ ∫⁻ t, gridDensity a b l {u ∈ Icc a b | g u = 0} {u ∈ Icc a b | 0 < g u}
      (Function.update u i t) := by
  set Z := {u ∈ Icc a b | g u = 0}
  set A := {u ∈ Icc a b | 0 < g u}
  have key : ∀ c : ℝ≥0∞, 1 ≤ c * ENNReal.ofReal (b i - a i) →
      (∀ t ∈ Icc (a i) (b i), c ≤ gridDensity a b l Z A (Function.update u i t)) →
      1 ≤ ∫⁻ t, gridDensity a b l Z A (Function.update u i t) := by
    intro c hc hle
    refine hc.trans ?_
    rw [← Real.volume_Icc, ← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Icc hle).trans (setLIntegral_le_lintegral _ _)
  by_cases huL : u ∈ lineSet a b Z i
  · refine key (ENNReal.ofReal (b i - a i))⁻¹ (ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.2 (hside i)).ne' ENNReal.ofReal_ne_top).ge fun t ht ↦ ?_
    have hmem : Function.update u i t ∈ lineSet a b Z i := by
      obtain ⟨-, s, hs, hsZ⟩ := huL
      exact ⟨update_mem_Icc hu ht, s, hs, by rwa [Function.update_idem]⟩
    refine le_add_right (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
      (Finset.mem_univ i)))
    rw [indicator_of_mem hmem]
  · refine key (ENNReal.ofReal (2 / l)) ?_ fun t ht ↦ ?_
    · rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, div_mul_eq_mul_div,
        le_div_iff₀ hl]
      linarith [hside' i]
    have hmem : Function.update u i t ∈ A :=
      ⟨update_mem_Icc hu ht, lt_of_not_ge fun hle ↦
        huL (mem_lineSet_zero hg hu ht (mem_uIcc.2 (Or.inr ⟨hle, hgu.le⟩)))⟩
    refine le_add_left ?_
    rw [indicator_of_mem hmem]

/-- If the zero set is Lebesgue-null and `{g > 0}` is not larger than `{g < 0}`, then
`|{g > 0}| ≤ 2 ∑_i |L_i|`. -/
private lemma volume_pos_le_sum_lineSet {a b : Fin (n + 1) → ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hA : 0 < volume {u ∈ Icc a b | 0 < g u})
    (hAB : volume {u ∈ Icc a b | 0 < g u} ≤ volume {u ∈ Icc a b | g u < 0})
    (hZ0 : volume {u ∈ Icc a b | g u = 0} = 0) :
    volume {u ∈ Icc a b | 0 < g u} ≤
      2 * ∑ i, volume (lineSet a b {u ∈ Icc a b | g u = 0} i) := by
  set A := {u ∈ Icc a b | 0 < g u}
  set B := {u ∈ Icc a b | g u < 0}
  set Z := {u ∈ Icc a b | g u = 0}
  have hBtop : volume B ≠ ∞ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono fun u hu ↦ hu.1)
  have hB0 : volume B ≠ 0 := (hA.trans_le hAB).ne'
  have hbox : volume (Icc a b) ≤ 2 * volume B := by
    have hcover : Icc a b ⊆ A ∪ B ∪ Z := fun u hu ↦ by
      rcases lt_trichotomy (g u) 0 with h' | h' | h'
      exacts [Or.inl (Or.inr ⟨hu, h'⟩), Or.inr ⟨hu, h'⟩, Or.inl (Or.inl ⟨hu, h'⟩)]
    calc volume (Icc a b) ≤ volume A + volume B + volume Z :=
          (measure_mono hcover).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ 2 * volume B := by
          rw [hZ0, add_zero, two_mul]
          exact add_le_add hAB le_rfl
  refine (ENNReal.mul_le_mul_iff_left hB0 hBtop).1 ?_
  refine (volume_mul_volume_le hg).trans ?_
  rw [← Finset.sum_mul, mul_comm 2, mul_assoc]
  gcongr

/-- The inequality (10) when `{g > 0}` is the smaller of the two sets `{g > 0}` and `{g < 0}`. -/
private theorem rpow_volume_pos_le {a b : Fin (n + 1) → ℝ} {l : ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hl : 0 < l) (hside : ∀ i, l / 2 ≤ b i - a i ∧ b i - a i ≤ l)
    (hg : ContinuousOn g (Icc a b)) (hA : 0 < volume {u ∈ Icc a b | 0 < g u})
    (hAB : volume {u ∈ Icc a b | 0 < g u} ≤ volume {u ∈ Icc a b | g u < 0}) :
    volume {u ∈ Icc a b | 0 < g u} ^ ((n : ℝ) / (n + 1)) ≤
      (5 * (n + 1) : ℝ≥0) * μH[n] {u ∈ Icc a b | g u = 0} := by
  set A := {u ∈ Icc a b | 0 < g u}
  set Z := {u ∈ Icc a b | g u = 0}
  set h := μH[n] Z with hhdef
  have hC : ((5 * (n + 1) : ℝ≥0) : ℝ≥0∞) = 5 * (n + 1) := by push_cast; rfl
  rw [hC]
  rcases eq_or_ne h ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (mul_ne_zero (by norm_num) (by positivity))]
    exact le_top
  have hZ0 : volume Z = 0 := by
    rw [← hausdorffMeasure_pi_real (ι := Fin (n + 1))]
    exact (Measure.hausdorffMeasure_zero_or_top (d₁ := (n : ℝ)) (by simp) Z).resolve_right htop
  -- (1)
  have h2 : volume A ≤ 2 * ((n + 1) * (ENNReal.ofReal l * h)) := by
    refine (volume_pos_le_sum_lineSet hg hA hAB hZ0).trans (mul_le_mul_right ?_ _)
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal l * h) fun i _ ↦ ?_).trans_eq (by simp)
    exact (volume_lineSet_le i).trans (by rw [hhdef]; gcongr; exact (hside i).2)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- (2) the case of dimension one
    have hZne : Z.Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := μH[(n : ℝ)]) fun h0 ↦ ?_
      rw [← hhdef] at h0
      rw [h0, mul_zero, mul_zero, mul_zero] at h2
      exact hA.not_ge h2
    have hh : 1 ≤ h := by
      have key : ∀ d : ℝ, d = 0 → 1 ≤ μH[d] Z := fun d hd ↦
        hd ▸ Measure.one_le_hausdorffMeasure_zero_of_nonempty hZne
      exact key n (by simp [hn])
    have he : (n : ℝ) / (n + 1) = 0 := by simp [hn]
    rw [he, ENNReal.rpow_zero]
    exact one_le_mul (one_le_mul (by norm_num) le_add_self) hh
  -- (3) the grid-lines lemma
  have hside0 : ∀ i, 0 < b i - a i := fun i ↦ lt_of_lt_of_le (by positivity) (hside i).1
  have hAm : MeasurableSet A := by
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hg (Ioi 0) isOpen_Ioi
    have : A = U ∩ Icc a b := by
      rw [← hUeq, inter_comm]
      rfl
    exact this ▸ hU.measurableSet.inter measurableSet_Icc
  have hZc : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) fun u hu ↦ hu.1
  have hLm : ∀ j, MeasurableSet (lineSet a b Z j) :=
    measurableSet_lineSet hZc fun _ hu ↦ hu.1
  have hAle := volume_le_rpow_lintegral hAm hn (measurable_gridDensity (l := l) hLm hAm)
    fun u hu i ↦ one_le_lintegral_gridDensity hl hside0 (fun j ↦ (hside j).1) hg hu.1 hu.2 i
  have hφint := lintegral_gridDensity_le hl hside0 hLm hAm h2
  have hfin := ENNReal.rpow_le_rpow (hAle.trans (ENNReal.rpow_le_rpow hφint (by positivity)))
    (z := (n : ℝ) / (n + 1)) (by positivity)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rwa [← ENNReal.rpow_mul, show ((n : ℝ) + 1) / n * (n / (n + 1)) = 1 by field_simp,
    ENNReal.rpow_one] at hfin

/-- **The relative isoperimetric inequality (10)** for the zero set of a continuous function in a
box with sides between `l/2` and `l`. -/
theorem exists_isoperimetric_box (n : ℕ) : ∃ C : ℝ≥0, 0 < C ∧ ∀ (a b : Fin (n + 1) → ℝ) (l : ℝ),
    0 < l → (∀ i, l / 2 ≤ b i - a i ∧ b i - a i ≤ l) → ∀ g : (Fin (n + 1) → ℝ) → ℝ,
    ContinuousOn g (Icc a b) → 0 < volume {u ∈ Icc a b | 0 < g u} →
    0 < volume {u ∈ Icc a b | g u < 0} →
    min (volume {u ∈ Icc a b | 0 < g u}) (volume {u ∈ Icc a b | g u < 0}) ^
      ((n : ℝ) / (n + 1)) ≤ C * μH[n] {u ∈ Icc a b | g u = 0} := by
  refine ⟨5 * (n + 1), by positivity, fun a b l hl hside g hg hA hB ↦ ?_⟩
  rcases le_total (volume {u ∈ Icc a b | 0 < g u}) (volume {u ∈ Icc a b | g u < 0}) with h | h
  · rw [min_eq_left h]
    exact rpow_volume_pos_le hl hside hg hA h
  · rw [min_eq_right h]
    have h1 : {u ∈ Icc a b | 0 < -g u} = {u ∈ Icc a b | g u < 0} := by simp
    have h2 : {u ∈ Icc a b | -g u < 0} = {u ∈ Icc a b | 0 < g u} := by simp
    have h3 : {u ∈ Icc a b | -g u = 0} = {u ∈ Icc a b | g u = 0} := by simp
    have := rpow_volume_pos_le (g := fun u ↦ -g u) hl hside hg.neg (h1 ▸ hB) (h1 ▸ h2 ▸ h)
    rwa [h1, h3] at this

end VasersteinUncertainty
