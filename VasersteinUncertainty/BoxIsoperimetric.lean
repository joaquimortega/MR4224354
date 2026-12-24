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
`n`-dimensional Hausdorff measure of `{g = 0}` is at least `c min(|{g > 0}|, |{g < 0}|)^{n/(n+1)}`.
The paper quotes (10) for cubes; the corrigendum needs it for the intersection of a cube with `Q₀`.
The distance is the one of the maximum.

## Implementation notes

The proof is elementary and follows the blueprint: `volume_mul_volume_le` crosses the zero set by
changing one coordinate at a time, and the grid-lines lemma of the Gagliardo–Nirenberg inequality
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

/-- `|A| |B| ≤ ∑_i |{u : the segment in the direction i meets Z}| |Q|`: to go from `u ∈ A` to
`v ∈ B` changing one coordinate at a time, one has to cross `Z`. -/
theorem volume_mul_volume_le {a b : Fin (n + 1) → ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    volume {u ∈ Icc a b | 0 < g u} * volume {u ∈ Icc a b | g u < 0} ≤
      ∑ i, volume (lineSet a b {u ∈ Icc a b | g u = 0} i) * volume (Icc a b) := by
  classical
  -- `T k (u, v)` exchanges the first `k` coordinates of `u` and `v`
  let w : ℕ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun k u v j ↦ if j.val < k then v j else u j
  have hw : ∀ k, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, w k u v ∈ Icc a b := by
    intro k u hu v hv
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only [w] <;> split_ifs
    exacts [hv.1 j, hu.1 j, hv.2 j, hu.2 j]
  set L := fun i ↦ lineSet a b {u ∈ Icc a b | g u = 0} i
  have hcross : ∀ u ∈ Icc a b, 0 < g u → ∀ v ∈ Icc a b, g v < 0 →
      ∃ i : Fin (n + 1), w i.val u v ∈ L i := by
    intro u hu hgu v hv hgv
    have hex : ∃ i < n + 1, 0 < g (w i u v) ∧ g (w (i + 1) u v) ≤ 0 := by
      by_contra! hcon
      have hpos : ∀ k ≤ n + 1, 0 < g (w k u v) := by
        intro k
        induction k with
        | zero => exact fun _ ↦ by simpa [w] using hgu
        | succ k ih => exact fun hk ↦ hcon k hk (ih (Nat.le_of_succ_le hk))
      have hlast : w (n + 1) u v = v := funext fun j ↦ by simp [w, Fin.is_le]
      exact (hgv.trans (hlast ▸ hpos (n + 1) le_rfl)).false
    obtain ⟨k, hk, h1, h2⟩ := hex
    refine ⟨⟨k, hk⟩, hw k u hu v hv, ?_⟩
    set i : Fin (n + 1) := ⟨k, hk⟩
    have hsucc : w (k + 1) u v = Function.update (w k u v) i (v i) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [w, i]
      · have hjk : j.val ≠ k := fun e ↦ hj (Fin.ext e)
        have : j.val < k + 1 ↔ j.val < k := by omega
        simp [w, Function.update_of_ne hj, this]
    have hwi : w k u v i = u i := by simp [w, i]
    have hsub : uIcc (u i) (v i) ⊆ Icc (a i) (b i) :=
      uIcc_subset_Icc ⟨hu.1 i, hu.2 i⟩ ⟨hv.1 i, hv.2 i⟩
    have hbox : ∀ t ∈ Icc (a i) (b i), Function.update (w k u v) i t ∈ Icc a b := by
      intro t ht
      have hz := hw k u hu v hv
      exact ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hz.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hz.2 j⟩⟩
    have hcont : ContinuousOn (fun t ↦ g (Function.update (w k u v) i t)) (uIcc (u i) (v i)) :=
      hg.comp (f := fun t ↦ Function.update (w k u v) i t)
        (Continuous.continuousOn (by fun_prop)) fun t ht ↦ hbox t (hsub ht)
    have h0 : (0 : ℝ) ∈ uIcc (g (Function.update (w k u v) i (u i)))
        (g (Function.update (w k u v) i (v i))) := by
      rw [← hsucc, ← hwi, Function.update_eq_self]
      exact mem_uIcc.2 (Or.inr ⟨h2, h1.le⟩)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hcont h0
    exact ⟨t, hsub ht, hbox t (hsub ht), ht0⟩
  -- the exchange of coordinates preserves the volume
  have hT : ∀ k : ℕ, ∃ T : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ≃ᵐ
      (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      MeasurePreserving T ∧ ∀ p, T p = (w k p.1 p.2, w k p.2 p.1) := by
    intro k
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
      fun p ↦ (w k p.1 p.2, w k p.2 p.1)
    have hTeq : (e ∘ (fun (z : Fin (n + 1) → ℝ × ℝ) j ↦ σ j (z j)) ∘ e.symm) = T := by
      funext p
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
        by_cases h : j.val < k <;>
        simp [T, w, σ, e, h, MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow]
    rw [hTeq] at hcomp
    have hinv : Function.Involutive T := fun p ↦ by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
        by_cases h : j.val < k <;> simp [T, w, h]
    exact ⟨⟨hinv.toPerm T, hcomp.measurable, hcomp.measurable⟩, hcomp, fun _ ↦ rfl⟩
  choose T hTm hTa using hT
  have hsub : {u ∈ Icc a b | 0 < g u} ×ˢ {u ∈ Icc a b | g u < 0} ⊆
      ⋃ i : Fin (n + 1), T i.val ⁻¹' (L i ×ˢ Icc a b) := by
    rintro ⟨u, v⟩ ⟨⟨hu, hgu⟩, hv, hgv⟩
    obtain ⟨i, hi⟩ := hcross u hu hgu v hv hgv
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [mem_preimage, hTa]
    exact ⟨hi, hw _ v hv u hu⟩
  rw [← Measure.prod_prod, ← Measure.volume_eq_prod]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ ↦ le_of_eq ?_
  rw [(hTm _).measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]

/-- The inequality (10) when `{g > 0}` is the smaller of the two sets `{g > 0}` and `{g < 0}`. -/
private theorem rpow_volume_pos_le {a b : Fin (n + 1) → ℝ} {l : ℝ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hl : 0 < l) (hside : ∀ i, l / 2 ≤ b i - a i ∧ b i - a i ≤ l)
    (hg : ContinuousOn g (Icc a b)) (hA : 0 < volume {u ∈ Icc a b | 0 < g u})
    (hAB : volume {u ∈ Icc a b | 0 < g u} ≤ volume {u ∈ Icc a b | g u < 0}) :
    volume {u ∈ Icc a b | 0 < g u} ^ ((n : ℝ) / (n + 1)) ≤
      (5 * (n + 1) : ℝ≥0) * μH[n] {u ∈ Icc a b | g u = 0} := by
  classical
  set A := {u ∈ Icc a b | 0 < g u}
  set B := {u ∈ Icc a b | g u < 0}
  set Z := {u ∈ Icc a b | g u = 0}
  set h := μH[n] Z with hhdef
  have hC : ((5 * (n + 1) : ℝ≥0) : ℝ≥0∞) = 5 * (n + 1) := by push_cast; rfl
  rw [hC]
  rcases eq_or_ne h ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (mul_ne_zero (by norm_num) (by positivity))]
    exact le_top
  have hZ0 : volume Z = 0 := by
    have e := hausdorffMeasure_pi_real (ι := Fin (n + 1))
    rw [← e]
    refine (Measure.hausdorffMeasure_zero_or_top (d₁ := (n : ℝ)) (by simp) Z).resolve_right htop
  have hbox_top : volume (Icc a b) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  have hBtop : volume B ≠ ∞ := ne_top_of_le_ne_top hbox_top (measure_mono fun u hu ↦ hu.1)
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
  -- (1)
  have h1 : volume A ≤ 2 * ∑ i, volume (lineSet a b Z i) := by
    refine (ENNReal.mul_le_mul_iff_left hB0 hBtop).1 ?_
    refine (volume_mul_volume_le hg).trans ?_
    rw [← Finset.sum_mul, mul_comm 2, mul_assoc]
    gcongr
  have hL : ∀ i, volume (lineSet a b Z i) ≤ ENNReal.ofReal (b i - a i) * h :=
    fun i ↦ volume_lineSet_le i
  have h2 : volume A ≤ 2 * ((n + 1) * (ENNReal.ofReal l * h)) := by
    refine h1.trans (mul_le_mul_right ?_ _)
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal l * h) fun i _ ↦ ?_).trans_eq ?_
    · exact (hL i).trans (by gcongr; exact (hside i).2)
    · simp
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
  have hLm : ∀ j, MeasurableSet (lineSet a b Z j) := by
    intro j
    have : lineSet a b Z j = Icc a b ∩ (fun u : Fin (n + 1) → ℝ ↦ j.removeNth u) ⁻¹'
        ((fun u : Fin (n + 1) → ℝ ↦ j.removeNth u) '' Z) := by
      ext u
      refine ⟨fun ⟨hu, t, _, htZ⟩ ↦ ⟨hu, _, htZ, ?_⟩, fun ⟨hu, z, hz, hzu⟩ ↦ ?_⟩
      · ext k
        simp [Fin.removeNth]
      · refine ⟨hu, z j, ⟨hz.1.1 j, hz.1.2 j⟩, ?_⟩
        have : Function.update u j (z j) = z := by
          rw [Function.update_eq_iff]
          refine ⟨rfl, fun k hk ↦ ?_⟩
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
          exact (congrFun hzu m).symm
        rwa [this]
    rw [this]
    have hc : Continuous (fun u : Fin (n + 1) → ℝ ↦ j.removeNth u) :=
      continuous_pi fun k ↦ continuous_apply _
    exact measurableSet_Icc.inter ((hZc.image hc).isClosed.preimage hc).measurableSet
  let φ : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun u ↦
    (∑ j, (lineSet a b Z j).indicator (fun _ ↦ (ENNReal.ofReal (b j - a j))⁻¹) u) +
      A.indicator (fun _ ↦ ENNReal.ofReal (2 / l)) u
  have hφm : Measurable φ :=
    (Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.indicator (hLm j)).add
      (measurable_const.indicator hAm)
  have hφint : ∫⁻ u, φ u ≤ 5 * (n + 1) * h := by
    have e : ∫⁻ u, φ u = (∑ j, (ENNReal.ofReal (b j - a j))⁻¹ * volume (lineSet a b Z j)) +
        ENNReal.ofReal (2 / l) * volume A := by
      rw [lintegral_add_right _ (measurable_const.indicator hAm),
        lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hLm j),
        lintegral_indicator_const hAm]
      simp_rw [lintegral_indicator_const (hLm _)]
    have hsum : ∑ j, (ENNReal.ofReal (b j - a j))⁻¹ * volume (lineSet a b Z j) ≤
        (n + 1) * h := by
      refine (Finset.sum_le_card_nsmul _ _ h fun j _ ↦ ?_).trans_eq (by simp)
      refine (mul_le_mul_right (hL j) _).trans_eq ?_
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (hside0 j)).ne'
        ENNReal.ofReal_ne_top, one_mul]
    have hlast : ENNReal.ofReal (2 / l) * volume A ≤ 4 * ((n + 1) * h) := by
      refine (mul_le_mul_right h2 _).trans_eq ?_
      have : ENNReal.ofReal (2 / l) * ENNReal.ofReal l = 2 := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hl.ne', ENNReal.ofReal_ofNat]
      calc _ = 2 * (ENNReal.ofReal (2 / l) * ENNReal.ofReal l) * ((n + 1) * h) := by ring
        _ = 4 * ((n + 1) * h) := by rw [this]; norm_num
    rw [e]
    exact (add_le_add hsum hlast).trans_eq (by ring)
  have hline : ∀ u ∈ A, ∀ i, 1 ≤ ∫⁻ t, φ (Function.update u i t) := by
    intro u hu i
    have key : ∀ c : ℝ≥0∞, 1 ≤ c * ENNReal.ofReal (b i - a i) →
        (∀ t ∈ Icc (a i) (b i), c ≤ φ (Function.update u i t)) →
        1 ≤ ∫⁻ t, φ (Function.update u i t) := by
      intro c hc hle
      refine hc.trans ?_
      rw [← Real.volume_Icc, ← setLIntegral_const]
      exact (setLIntegral_mono' measurableSet_Icc hle).trans (setLIntegral_le_lintegral _ _)
    have hbox' : ∀ t ∈ Icc (a i) (b i), Function.update u i t ∈ Icc a b := fun t ht ↦
      ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hu.1.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hu.1.2 j⟩⟩
    by_cases huL : u ∈ lineSet a b Z i
    · refine key (ENNReal.ofReal (b i - a i))⁻¹ (ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.2 (hside0 i)).ne' ENNReal.ofReal_ne_top).ge fun t ht ↦ ?_
      have hmem : Function.update u i t ∈ lineSet a b Z i := by
        obtain ⟨-, s, hs, hsZ⟩ := huL
        exact ⟨hbox' t ht, s, hs, by rwa [Function.update_idem]⟩
      refine le_add_right (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ i)))
      rw [indicator_of_mem hmem]
    · refine key (ENNReal.ofReal (2 / l)) ?_ fun t ht ↦ ?_
      · rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, div_mul_eq_mul_div,
          le_div_iff₀ hl]
        linarith [(hside i).1]
      have hmem : Function.update u i t ∈ A := by
        refine ⟨hbox' t ht, lt_of_not_ge fun hle ↦ huL ⟨hu.1, ?_⟩⟩
        have hsub : uIcc (u i) t ⊆ Icc (a i) (b i) :=
          uIcc_subset_Icc ⟨hu.1.1 i, hu.1.2 i⟩ ht
        have hcont : ContinuousOn (fun s ↦ g (Function.update u i s)) (uIcc (u i) t) :=
          hg.comp (f := fun s ↦ Function.update u i s)
            (Continuous.continuousOn (by fun_prop)) fun s hs ↦ hbox' s (hsub hs)
        have h0 : (0 : ℝ) ∈ uIcc (g (Function.update u i (u i))) (g (Function.update u i t)) := by
          rw [Function.update_eq_self]
          exact mem_uIcc.2 (Or.inr ⟨hle, hu.2.le⟩)
        obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hcont h0
        exact ⟨s, hsub hs, hbox' s (hsub hs), hs0⟩
      refine le_add_left ?_
      rw [indicator_of_mem hmem]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) - 1 = n := by
    rw [Fintype.card_fin, Nat.cast_add_one, add_sub_cancel_right]
  have hconj : Real.HolderConjugate (Fintype.card (Fin (n + 1))) (((n : ℝ) + 1) / n) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Fintype.card_fin, Nat.cast_add_one]
    refine Real.holderConjugate_iff.2 ⟨by linarith, ?_⟩
    field_simp
    ring
  have hAle : volume A ≤ (∫⁻ u, φ u) ^ (((n : ℝ) + 1) / n) := by
    refine le_trans ?_ (lintegral_prod_lintegral_pow_le (A := fun _ ↦ ℝ) (fun _ ↦ volume)
      hconj hφm)
    rw [← volume_pi, ← lintegral_indicator_one hAm]
    refine lintegral_mono fun u ↦ ?_
    by_cases hu : u ∈ A
    swap
    · rw [indicator_of_notMem hu]
      exact zero_le
    rw [indicator_of_mem hu]
    exact Finset.one_le_prod fun i _ ↦
      ENNReal.one_le_rpow (hline u hu i) (by rw [hcard]; positivity)
  have hfin := ENNReal.rpow_le_rpow (hAle.trans (ENNReal.rpow_le_rpow hφint (by positivity)))
    (z := (n : ℝ) / (n + 1)) (by positivity)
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
