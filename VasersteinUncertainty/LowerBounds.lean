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

## Implementation notes

* SIMPLIFICATION: in `exists_mul_sq_le_lintegral_infEDist` the formula with the distribution
  function is replaced by Markov's inequality. This also covers `S = M`, where `infEDist = ∞`. The
  points of the cube that are close to the complement lie in one layer of width `Λ t` along the
  boundary of the box `closedBall x (l / 2) ∩ [0, 1]^d`, so the constant is `1 / (8 d Λ²)`.
* NOTEBOOK: in the proof of Proposition 4 the paper adds the sets `Q_i × Q₀` for all `i`, but for
  the cubes where the negative part dominates one has to take `Q₀ × Q_i`, and then `Q_i × Q_j` can
  be counted twice. The two halves are estimated separately, which costs a factor `1 / 2`.
* In `uncertainty` no case distinction on infinite values is needed: the two propositions are
  multiplied in `[0, ∞]`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace VasersteinUncertainty

namespace BoxAtlas

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {V : Measure M} {κ : Type*} [Finite κ]

omit [CompactSpace M] [BorelSpace M] [Finite κ] in
/-- The maps of an atlas are injective on the box. -/
private lemma injOn_psi {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) : InjOn (A.ψ k) (unitBox d) := by
  intro u hu v hv e
  have := A.dist_le k u hu v hv
  rw [e, dist_self, mul_zero] at this
  exact dist_le_zero.1 this

omit [CompactSpace M] [BorelSpace M] [Finite κ] in
/-- Disjoint cubes have disjoint images. -/
private lemma pairwiseDisjoint_cube {d : ℕ} (A : BoxAtlas d M V κ) (k : κ)
    {s : Set (Fin d → ℝ)} {l : (Fin d → ℝ) → ℝ}
    (h : s.PairwiseDisjoint fun x ↦ closedBall x (l x / 2)) :
    s.PairwiseDisjoint fun x ↦ A.cube k x (l x) := fun _ hx _ hy hxy ↦
  Disjoint.image ((h hx hy hxy).mono inter_subset_left inter_subset_left) (A.injOn_psi k)
    inter_subset_right inter_subset_right

/-- A disjoint family of cubes with positive sides is countable. -/
private lemma countable_of_pairwiseDisjoint_cubes {d : ℕ} {s : Set (Fin d → ℝ)}
    {l : (Fin d → ℝ) → ℝ} (hl : ∀ x ∈ s, 0 < l x)
    (h : s.PairwiseDisjoint fun x ↦ closedBall x (l x / 2)) : s.Countable :=
  h.countable_of_nonempty_interior fun x hx ↦
    ⟨x, ball_subset_interior_closedBall (mem_ball_self (half_pos (hl x hx)))⟩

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
  have hfin : IsFiniteMeasure V := A.isFiniteMeasure
  obtain ⟨C₁, hC₁, iso⟩ := A.exists_isoperimetric
  obtain ⟨C₂, -, isoc⟩ := A.exists_isoperimetric_cube
  set p : ℝ := (n : ℝ) / (n + 1) with hp
  have hp0 : 0 ≤ p := by positivity
  set E : ℝ := 200 * (familyCount (n + 1) κ + 1) * (V.real univ + 1) * A.Λ + 2 with hE
  have hK₀0 : 0 ≤ familyCount (n + 1) κ := by unfold familyCount; positivity
  have hE2 : 2 ≤ E := le_add_of_nonneg_left (by positivity)
  have hE0 : 0 < E := two_pos.trans_le hE2
  set C : ℝ≥0 := max C₁ C₂
  have hC0 : 0 < C := hC₁.trans_le (le_max_left _ _)
  set c : ℝ≥0 := (C * 2 ^ n * E.toNNReal ^ p)⁻¹ with hc
  have hEnn : 0 < E.toNNReal := Real.toNNReal_pos.2 hE0
  refine ⟨c, inv_pos.2 (mul_pos (mul_pos hC0 (by positivity)) (NNReal.rpow_pos hEnn)), ?_⟩
  intro f hf0 hm k s l hs hl hdisj hcase
  by_cases htop : μH[n] (zeroSet f) = ∞
  · rw [htop]; exact le_top
  have hZ0 : V (zeroSet f) = 0 := A.measure_eq_zero_of_hausdorffMeasure_ne_top htop
  set m : ℝ := ∫ y, |f y| ∂V with hmdef
  have : Integrable f V :=
    integrableOn_univ.1 (ContinuousOn.integrableOn_compact isCompact_univ (by fun_prop))
  have hmF : m ≤ ‖f‖ * V.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := V) (f := fun y ↦ |f y|) (C := ‖f‖)
      (.of_forall fun y ↦ by simpa using f.norm_coe_le_norm y)
    exact (Real.le_norm_self _).trans this
  have hF : 0 < ‖f‖ := by
    refine (norm_nonneg f).lt_of_ne fun h ↦ ?_
    rw [← h, zero_mul] at hmF
    exact hm.not_ge hmF
  set T : ℝ := (m / ‖f‖ / E) ^ p with hT
  have : 0 ≤ T := by positivity
  have hcval : ∀ a : ℝ, 0 ≤ a →
      (c : ℝ≥0∞) * ENNReal.ofReal ((m / ‖f‖) ^ p) * ENNReal.ofReal (a ^ n) =
        ENNReal.ofReal (T * (a / 2) ^ n) / C := by
    intro a _
    have e : (c : ℝ) * (m / ‖f‖) ^ p * a ^ n = T * (a / 2) ^ n / C := by
      rw [hc, hT, Real.div_rpow (by positivity) hE0.le, div_pow]
      push_cast
      rw [Real.coe_toNNReal _ hE0.le]
      have : E ^ p ≠ 0 := (Real.rpow_pos_of_pos hE0 p).ne'
      have : (C : ℝ) ≠ 0 := by exact_mod_cast hC0.ne'
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), e, ENNReal.ofReal_div_of_pos (by exact_mod_cast hC0),
      ENNReal.ofReal_coe_nnreal]
  have hdivle : ∀ {a b : ℝ≥0∞} {D : ℝ≥0}, D ≤ C → a ≤ D * b → a / C ≤ b := fun hD h ↦
    ENNReal.div_le_of_le_mul' (h.trans (by gcongr))
  by_cases h2 : ∃ x ∈ s, l x = 2
  · obtain ⟨x, hx, hlx⟩ := h2
    have hsx : s = {x} := by
      refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 hx)
      by_contra hne
      refine Set.disjoint_left.1 (hdisj hy hx hne) (mem_closedBall_self (by linarith [(hl y hy).1]))
        ?_
      rw [mem_closedBall, hlx, div_self two_ne_zero, dist_pi_le_iff zero_le_one]
      intro i
      have a1 : 0 ≤ x i := (hs hx).1 i
      have a2 : x i ≤ 1 := (hs hx).2 i
      have b1 : 0 ≤ y i := (hs hy).1 i
      have b2 : y i ≤ 1 := (hs hy).2 i
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    have hsum : ∑' y : s, ENNReal.ofReal (l y ^ n) = ENNReal.ofReal (2 ^ n) := by
      rw [hsx, tsum_singleton x fun y ↦ ENNReal.ofReal (l y ^ n), hlx]
    rw [hsum, hcval 2 zero_le_two, div_self two_ne_zero, one_pow, mul_one]
    have half : ∀ g : C(M, ℝ), ∫ y, g y ∂V = 0 → ∫ y, |g y| ∂V = m → ‖g‖ = ‖f‖ →
        ENNReal.ofReal (m / ‖f‖ / E) ≤ V {y | 0 < g y} := by
      intro g hg0 hgm hgF
      have hP : MeasurableSet {y | 0 < g y} :=
        (isOpen_lt continuous_const g.continuous).measurableSet
      have hgi : Integrable g V :=
        integrableOn_univ.1 (ContinuousOn.integrableOn_compact isCompact_univ (by fun_prop))
      have h1 : ∫ y, (g y + |g y|) ∂V = m := by
        rw [integral_add hgi hgi.abs, hg0, hgm, zero_add]
      have h3 : ∫ y, (g y + |g y|) ∂V ≤
          ∫ y, {y | 0 < g y}.indicator (fun _ ↦ 2 * ‖f‖) y ∂V := by
        refine integral_mono (hgi.add hgi.abs) ((integrable_const _).indicator hP) fun y ↦ ?_
        by_cases h : 0 < g y
        · rw [indicator_of_mem (show y ∈ {y | 0 < g y} from h), abs_of_pos h, ← hgF]
          linarith [(le_abs_self _).trans (g.norm_coe_le_norm y)]
        · rw [indicator_of_notMem (show y ∉ {y | 0 < g y} from h),
            abs_of_nonpos (not_lt.1 h), add_neg_cancel]
      rw [h1, integral_indicator_const _ hP, smul_eq_mul] at h3
      refine ENNReal.ofReal_le_of_le_toReal ?_
      change m / ‖f‖ / E ≤ V.real {y | 0 < g y}
      refine le_trans (div_le_div_of_nonneg_left (by positivity) two_pos hE2) ?_
      rw [div_le_iff₀ two_pos, div_le_iff₀ hF]
      linarith
    have hpos := half f hf0 rfl rfl
    have hneg : ENNReal.ofReal (m / ‖f‖ / E) ≤ V {y | f y < 0} := by
      have := half (-f) (by simp [integral_neg, hf0]) (by simp [hmdef]) (norm_neg f)
      simpa using this
    have h0 : 0 < ENNReal.ofReal (m / ‖f‖ / E) := ENNReal.ofReal_pos.2 (by positivity)
    have := iso f f.continuous (h0.trans_le hpos) (h0.trans_le hneg)
    refine hdivle (le_max_left C₁ C₂) (le_trans ?_ this)
    rw [hT, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]
    exact ENNReal.rpow_le_rpow (le_min hpos hneg) hp0
  · have : Countable s :=
      (countable_of_pairwiseDisjoint_cubes (fun x hx ↦ (hl x hx).1) hdisj).to_subtype
    have hZc : IsClosed (zeroSet f) := isClosed_eq f.continuous continuous_const
    have key : ∀ x ∈ s, ENNReal.ofReal (T * (l x / 2) ^ n) / C ≤
        μH[n] (A.cube k x (l x) ∩ zeroSet f) := by
      intro x hx
      obtain ⟨hl0, hl2⟩ := hl x hx
      obtain ⟨hP, hN, heq⟩ := (hcase x hx).resolve_left fun h ↦ h2 ⟨x, hx, h⟩
      set S := A.cube k x (l x)
      set K := balanceConst (n + 1) κ V f with hK
      have hK₀ : 1 ≤ familyCount (n + 1) κ := by
        have : Nonempty κ := ⟨k⟩
        have h1 : (1 : ℝ) ≤ Nat.card κ := Nat.one_le_cast.2 Nat.card_pos
        exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))
      have hK1 : 1 ≤ K := by
        rw [hK, balanceConst, ← hmdef, one_le_div hm]
        have h1 : V.real univ * ‖f‖ ≤ 100 * familyCount (n + 1) κ * (V.real univ * ‖f‖) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have hsum : V.real S ≤ posVol V f S + negVol V f S := by
        have hsub : S ⊆ (S ∩ {y | 0 < f y}) ∪ (S ∩ {y | f y < 0}) ∪ zeroSet f := fun y hy ↦ by
          rcases lt_trichotomy (f y) 0 with h | h | h
          · exact Or.inl (Or.inr ⟨hy, h⟩)
          · exact Or.inr h
          · exact Or.inl (Or.inl ⟨hy, h⟩)
        refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
        have hz : V.real (zeroSet f) = 0 := by rw [measureReal_def, hZ0, ENNReal.toReal_zero]
        rw [hz, add_zero]
        exact measureReal_union_le _ _
      have hmin : V.real S / (2 * K) ≤ min (posVol V f S) (negVol V f S) := by
        rw [div_le_iff₀ (by positivity)]
        rcases heq with h | h
        · have : negVol V f S ≤ posVol V f S := by
            rw [h]; exact le_mul_of_one_le_left hN.le hK1
          rw [min_eq_right this]
          linarith [mul_le_mul_of_nonneg_right hK1 hN.le]
        · have : posVol V f S ≤ negVol V f S := by
            rw [h]; exact le_mul_of_one_le_left hP.le hK1
          rw [min_eq_left this]
          linarith [mul_le_mul_of_nonneg_right hK1 hP.le]
      have hlow : (l x / 2) ^ (n + 1) ≤ A.Λ * V.real S := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top V S))
          (A.measure_cube_bounds k (hs hx) hl0 hl2).1
        rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
          ENNReal.coe_toReal] at this
      have hbase : (l x / 2) ^ (n + 1) * (m / ‖f‖ / E) ≤ min (posVol V f S) (negVol V f S) := by
        refine le_trans ?_ hmin
        rw [le_div_iff₀ (by positivity)]
        have hKm : K * (m / ‖f‖) = 100 * familyCount (n + 1) κ * V.real univ := by
          rw [hK, balanceConst, ← hmdef]; field_simp
        have h1 : 2 * K * (m / ‖f‖ / E) * A.Λ ≤ 1 := by
          have e : 2 * K * (m / ‖f‖ / E) * A.Λ = 2 * (K * (m / ‖f‖)) * A.Λ / E := by ring
          rw [e, hKm, div_le_one hE0, hE]
          have : familyCount (n + 1) κ * V.real univ ≤
              (familyCount (n + 1) κ + 1) * (V.real univ + 1) :=
            mul_le_mul (by linarith) (by linarith) measureReal_nonneg (by positivity)
          linarith [mul_le_mul_of_nonneg_right this (NNReal.coe_nonneg A.Λ)]
        have h3 : 0 ≤ 2 * K * (m / ‖f‖ / E) := by positivity
        calc (l x / 2) ^ (n + 1) * (m / ‖f‖ / E) * (2 * K)
            = 2 * K * (m / ‖f‖ / E) * (l x / 2) ^ (n + 1) := by ring
          _ ≤ 2 * K * (m / ‖f‖ / E) * (A.Λ * V.real S) := mul_le_mul_of_nonneg_left hlow h3
          _ = 2 * K * (m / ‖f‖ / E) * A.Λ * V.real S := by ring
          _ ≤ V.real S := mul_le_of_le_one_left measureReal_nonneg h1
      have hofP : ENNReal.ofReal (posVol V f S) = V (S ∩ {y | 0 < f y}) := ofReal_measureReal
      have hofN : ENNReal.ofReal (negVol V f S) = V (S ∩ {y | f y < 0}) := ofReal_measureReal
      have := isoc k x (hs hx) (l x) hl0 hl2 f f.continuous
        (hofP ▸ ENNReal.ofReal_pos.2 hP) (hofN ▸ ENNReal.ofReal_pos.2 hN)
      refine hdivle (le_max_right C₁ C₂) (le_trans ?_ this)
      have epow : T * (l x / 2) ^ n = ((l x / 2) ^ (n + 1) * (m / ‖f‖ / E)) ^ p := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ (n + 1),
          ← Real.rpow_mul (by positivity), mul_comm T, ← Real.rpow_natCast _ n]
        congr 2
        rw [hp]; push_cast; field_simp
      rw [epow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0, ← hofP, ← hofN,
        ← ENNReal.ofReal_min]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbase) hp0
    rw [← ENNReal.tsum_mul_left]
    calc ∑' x : s, c * ENNReal.ofReal ((m / ‖f‖) ^ p) * ENNReal.ofReal (l x ^ n)
        ≤ ∑' x : s, μH[n] (A.cube k x (l x) ∩ zeroSet f) := by
          refine tsum_le_tsum fun x ↦ ?_
          rw [hcval _ (hl x x.property).1.le]
          exact key x x.property
      _ ≤ μH[n] (⋃ x : s, A.cube k x (l x) ∩ zeroSet f) := by
          refine tsum_meas_le_meas_iUnion_of_disjoint _
            (fun x ↦ ((A.isCompact_cube k x (l x)).measurableSet.inter hZc.measurableSet)) ?_
          intro x y hxy
          exact (A.pairwiseDisjoint_cube k hdisj x.property y.property
              (Subtype.coe_injective.ne hxy)).mono
            inter_subset_left inter_subset_left
      _ ≤ μH[n] (zeroSet f) := measure_mono (iUnion_subset fun _ ↦ inter_subset_right)

/-- A product of numbers in `[0, l]` changes by at most `#ι δ l^{#ι - 1}` if every factor
decreases by at most `δ`. -/
private lemma prod_sub_prod_le {ι : Type*} (t : Finset ι) {v w : ι → ℝ} {l δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i ∈ t, 0 ≤ v i) (hvw : ∀ i ∈ t, v i ≤ w i) (hwl : ∀ i ∈ t, w i ≤ l)
    (h : ∀ i ∈ t, w i - v i ≤ δ) :
    ∏ i ∈ t, w i - ∏ i ∈ t, v i ≤ t.card * δ * l ^ (t.card - 1) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.forall_mem_insert] at hv hvw hwl h
    have hl : 0 ≤ l := (hv.1.trans hvw.1).trans hwl.1
    have ih' := ih hv.2 hvw.2 hwl.2 h.2
    have hle : ∏ i ∈ t, v i ≤ ∏ i ∈ t, w i := Finset.prod_le_prod₀ hv.2 hvw.2
    have hw : ∏ i ∈ t, w i ≤ l ^ t.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i hi ↦ (hv.2 i hi).trans (hvw.2 i hi)) hwl.2
    have hv0 : 0 ≤ ∏ i ∈ t, v i := Finset.prod_nonneg hv.2
    have h1 : (w a - v a) * ∏ i ∈ t, w i ≤ δ * l ^ t.card :=
      mul_le_mul h.1 hw (hv0.trans hle) hδ
    have h2 : v a * (∏ i ∈ t, w i - ∏ i ∈ t, v i) ≤ l * (t.card * δ * l ^ (t.card - 1)) :=
      mul_le_mul (hvw.1.trans hwl.1) ih' (sub_nonneg.2 hle) hl
    have h3 : l * (t.card * δ * l ^ (t.card - 1)) = t.card * δ * l ^ t.card := by
      rcases Nat.eq_zero_or_pos t.card with h0 | h0
      · simp [h0]
      · rw [← mul_pow_sub_one h0.ne' l]; ring
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel, Nat.cast_succ]
    linear_combination h1 + h2 + h3

/-- The volume of the layer of width `s` along the boundary of a box with sides at most `l`. -/
private lemma volume_Icc_diff_Icc_le {n : ℕ} {a b : Fin (n + 1) → ℝ} {l s : ℝ} (hs : 0 ≤ s)
    (hab : a ≤ b) (hl : ∀ i, b i - a i ≤ l) :
    volume (Icc a b \ Icc (fun i ↦ a i + s) (fun i ↦ b i - s)) ≤
      ENNReal.ofReal (2 * (n + 1) * s * l ^ n) := by
  set v : Fin (n + 1) → ℝ := fun i ↦ max (b i - a i - 2 * s) 0 with hv
  have hsub : Icc (fun i ↦ a i + s) (fun i ↦ b i - s) ⊆ Icc a b :=
    Icc_subset_Icc (fun i ↦ le_add_of_nonneg_right hs) (fun i ↦ sub_le_self _ hs)
  have h1 : volume (Icc a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
    rw [Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.2 (hab i)]
  have h2 : volume (Icc (fun i ↦ a i + s) (fun i ↦ b i - s)) = ENNReal.ofReal (∏ i, v i) := by
    rw [Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ le_max_right _ _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have e : b i - s - (a i + s) = b i - a i - 2 * s := by ring
    simp [e]
  rw [measure_sdiff hsub measurableSet_Icc.nullMeasurableSet (by rw [h2]; simp), h1, h2,
    ← ENNReal.ofReal_sub _ (Finset.prod_nonneg fun i _ ↦ le_max_right _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := prod_sub_prod_le Finset.univ (v := v) (w := fun i ↦ b i - a i) (l := l) (δ := 2 * s)
    (by positivity) (fun i _ ↦ le_max_right _ _)
    (fun i _ ↦ max_le (by linarith) (sub_nonneg.2 (hab i))) (fun i _ ↦ hl i)
    (fun i _ ↦ by have := le_max_left (b i - a i - 2 * s) 0; simp only [hv]; linarith)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_succ] at this
  linarith

omit [CompactSpace M] [Finite κ] [BorelSpace M] in
/-- The points of a cube that are close to its complement come from the points of the box that are
close to the boundary of the cube. -/
private lemma cube_inter_infEDist_lt_subset {d : ℕ} (A : BoxAtlas d M V κ) (k : κ)
    (x : Fin d → ℝ) (l t : ℝ) :
    {y | infEDist y (A.cube k x l)ᶜ < ENNReal.ofReal t} ∩ A.cube k x l ⊆
      A.ψ k '' (Icc (fun i ↦ max (x i - l / 2) 0) (fun i ↦ min (x i + l / 2) 1) \
        Icc (fun i ↦ max (x i - l / 2) 0 + A.Λ * t)
          (fun i ↦ min (x i + l / 2) 1 - A.Λ * t)) := by
  rintro _ ⟨hy, u, ⟨hub, huB⟩, rfl⟩
  have hΛ : (0 : ℝ) < A.Λ := A.Λ_pos
  obtain ⟨z, hz, hyz⟩ := infEDist_lt_iff.1 hy
  rw [edist_dist] at hyz
  have hdt : dist (A.ψ k u) z < t := (ENNReal.ofReal_lt_ofReal_iff'.1 hyz).1
  have : 0 < t := dist_nonneg.trans_lt hdt
  have hbox : ∀ i, |u i - x i| ≤ l / 2 := fun i ↦ by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist u x i).trans hub
  refine ⟨u, ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun hin ↦ ?_⟩, rfl⟩
  · exact max_le (by linarith [(abs_le.1 (hbox i)).1]) (huB.1 i)
  · exact le_min (by linarith [(abs_le.1 (hbox i)).2]) (huB.2 i)
  have hlo : ∀ i, x i - l / 2 + A.Λ * t ≤ u i ∧ A.Λ * t ≤ u i := fun i ↦ by
    have h : max (x i - l / 2) 0 + A.Λ * t ≤ u i := hin.1 i
    constructor
    · linarith [le_max_left (x i - l / 2) 0]
    · linarith [le_max_right (x i - l / 2) 0]
  have hhi : ∀ i, u i ≤ x i + l / 2 - A.Λ * t ∧ u i ≤ 1 - A.Λ * t := fun i ↦ by
    have h : u i ≤ min (x i + l / 2) 1 - A.Λ * t := hin.2 i
    constructor
    · linarith [min_le_left (x i + l / 2) 1]
    · linarith [min_le_right (x i + l / 2) 1]
  by_cases hzB : z ∈ A.ψ k '' unitBox d
  · obtain ⟨v, hv, rfl⟩ := hzB
    refine hz ⟨v, ⟨?_, hv⟩, rfl⟩
    have hl : 0 ≤ l / 2 := dist_nonneg.trans hub
    have huv : dist u v ≤ A.Λ * t :=
      (A.dist_le k u huB v hv).trans (mul_le_mul_of_nonneg_left hdt.le hΛ.le)
    refine (dist_pi_le_iff hl).2 fun i ↦ ?_
    have hi := (dist_le_pi_dist u v i).trans huv
    rw [Real.dist_eq, abs_le] at hi
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hlo i).1, (hhi i).1, hi.1, hi.2]
  · have hsub : closedBall u (A.Λ * t) ⊆ unitBox d := fun v hv ↦ by
      have hi : ∀ i, |v i - u i| ≤ A.Λ * t := fun i ↦ by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist v u i).trans hv
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · change (0 : ℝ) ≤ v i
        linarith [(hlo i).2, (abs_le.1 (hi i)).1]
      · change v i ≤ 1
        linarith [(hhi i).2, (abs_le.1 (hi i)).2]
    have := A.le_dist_of_notMem k u huB _ hsub z hzB
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left hdt hΛ))

omit [CompactSpace M] [Finite κ] in
/-- The transport out of one cube: if `ν ≤ ‖f‖_∞ V` is a measure on the cube `S` of side `l`, then
`∫ d(y, M ∖ S) dν(y) ≥ c ν(S)² / (‖f‖_∞ l^{d-1})`, by the formula with the distribution function. -/
theorem exists_mul_sq_le_lintegral_infEDist {n : ℕ} (A : BoxAtlas (n + 1) M V κ) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (k : κ), ∀ x ∈ unitBox (n + 1), ∀ l : ℝ, 0 < l → l ≤ 2 →
      ∀ F : ℝ≥0, 0 < F → ∀ ν : Measure M, ν ≤ (F : ℝ≥0∞) • V.restrict (A.cube k x l) →
      c * ν univ ^ 2 / (F * ENNReal.ofReal (l ^ n)) ≤ ∫⁻ y, infEDist y (A.cube k x l)ᶜ ∂ν := by
  have hΛ : (0 : ℝ) < A.Λ := A.Λ_pos
  set C : ℝ := 2 * (n + 1) * (A.Λ : ℝ) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨(4 * C.toNNReal)⁻¹, inv_pos.2 (mul_pos four_pos (Real.toNNReal_pos.2 hC0)), ?_⟩
  intro k x hx l hl hl2 F hF ν hν
  set S := A.cube k x l
  have : (0 : ℝ) < F := hF
  have hVS : V S ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (A.measure_cube_bounds k hx hl hl2).2
  have hνS : ν univ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hν univ)
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hVS
  set α : ℝ := (ν univ).toReal
  have hνα : ν univ = ENNReal.ofReal α := (ENNReal.ofReal_toReal hνS).symm
  rcases (show 0 ≤ α from ENNReal.toReal_nonneg).eq_or_lt with h0 | h0
  · simp [hνα, ← h0]
  set t : ℝ := α / (2 * C * F * l ^ n) with ht
  have ht0 : 0 < t := by positivity
  set g : M → ℝ≥0∞ := fun y ↦ infEDist y Sᶜ
  have hgc : Continuous g := continuous_infEDist
  have hlt : MeasurableSet {y | g y < ENNReal.ofReal t} :=
    (isOpen_lt hgc continuous_const).measurableSet
  have hnear : ν {y | g y < ENNReal.ofReal t} ≤ ENNReal.ofReal (α / 2) := by
    set a : Fin (n + 1) → ℝ := fun i ↦ max (x i - l / 2) 0
    set b : Fin (n + 1) → ℝ := fun i ↦ min (x i + l / 2) 1
    set E := Icc a b \ Icc (fun i ↦ a i + A.Λ * t) (fun i ↦ b i - A.Λ * t)
    have hab : a ≤ b := fun i ↦ by
      have h1 : 0 ≤ x i := hx.1 i
      have h2 : x i ≤ 1 := hx.2 i
      exact le_trans (max_le (by linarith) h1) (le_min (by linarith) h2)
    have hw : ∀ i, b i - a i ≤ l := fun i ↦ by
      have h1 : b i ≤ x i + l / 2 := min_le_left _ _
      have h2 : x i - l / 2 ≤ a i := le_max_left _ _
      linarith
    have hEB : E ⊆ unitBox (n + 1) := fun u hu ↦
      ⟨fun i ↦ le_trans (le_max_right _ _) (hu.1.1 i),
        fun i ↦ le_trans (hu.1.2 i) (min_le_right _ _)⟩
    have hEm : MeasurableSet E := measurableSet_Icc.diff measurableSet_Icc
    calc ν {y | g y < ENNReal.ofReal t}
        ≤ F * V ({y | g y < ENNReal.ofReal t} ∩ S) := by
          refine (hν _).trans_eq ?_
          rw [smul_apply, Measure.restrict_apply hlt, smul_eq_mul]
      _ ≤ F * (A.Λ * volume E) := by
          gcongr
          exact (measure_mono (A.cube_inter_infEDist_lt_subset k x l t)).trans
            (A.measure_image_le k E hEB hEm)
      _ ≤ F * (A.Λ * ENNReal.ofReal (2 * (n + 1) * (A.Λ * t) * l ^ n)) := by
          gcongr
          exact volume_Icc_diff_Icc_le (by positivity) hab hw
      _ = ENNReal.ofReal (α / 2) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := F), ← ENNReal.ofReal_coe_nnreal (p := A.Λ),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ht, hC]
          field_simp
  have hfar : ENNReal.ofReal (α / 2) ≤ ν {y | ENNReal.ofReal t ≤ g y} := by
    have hcover : ν univ ≤ ν {y | g y < ENNReal.ofReal t} + ν {y | ENNReal.ofReal t ≤ g y} :=
      (measure_mono fun y _ ↦ lt_or_ge (g y) _).trans (measure_union_le _ _)
    have e : ENNReal.ofReal α = ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [hνα, e] at hcover
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1
      (hcover.trans (by gcongr))
  have hmarkov : ENNReal.ofReal t * ν {y | ENNReal.ofReal t ≤ g y} ≤ ∫⁻ y, g y ∂ν :=
    mul_meas_ge_le_lintegral hgc.measurable _
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right hfar _).trans hmarkov)
  have e : (4 * C.toNNReal)⁻¹ * α ^ 2 / (F * l ^ n) = t * (α / 2) := by
    push_cast
    rw [Real.coe_toNNReal _ hC0.le, ht]
    field_simp
    ring
  have : (4 * C.toNNReal)⁻¹ = ((4 * C.toNNReal)⁻¹ : ℝ).toNNReal := by
    rw [← NNReal.coe_ofNat, ← NNReal.coe_mul, ← NNReal.coe_inv, Real.toNNReal_coe]
  rw [← ENNReal.ofReal_mul ht0.le, ← e, hνα,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (NNReal.coe_nonneg F), ENNReal.ofReal_pow h0.le,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- One half of Proposition 4: the cubes in which the positive part dominates. -/
private lemma tsum_le_lintegral_of_coupling {n : ℕ} (A : BoxAtlas (n + 1) M V κ) {c : ℝ≥0}
    (hc : ∀ (k : κ), ∀ x ∈ unitBox (n + 1), ∀ l : ℝ, 0 < l → l ≤ 2 →
      ∀ F : ℝ≥0, 0 < F → ∀ ν : Measure M, ν ≤ (F : ℝ≥0∞) • V.restrict (A.cube k x l) →
      c * ν univ ^ 2 / (F * ENNReal.ofReal (l ^ n)) ≤ ∫⁻ y, infEDist y (A.cube k x l)ᶜ ∂ν)
    (f : C(M, ℝ)) (hm : 0 < ∫ y, |f y| ∂V) (k : κ) {t : Set (Fin (n + 1) → ℝ)}
    {l : (Fin (n + 1) → ℝ) → ℝ} (ht : t ⊆ unitBox (n + 1)) (hl : ∀ x ∈ t, 0 < l x ∧ l x ≤ 2)
    (hdisj : t.PairwiseDisjoint fun x ↦ closedBall x (l x / 2))
    (hfull : ∀ x ∈ t, IsFull (n + 1) κ V f (A.cube k x (l x)))
    (hunb : ∀ x ∈ t, balanceConst (n + 1) κ V f * negVol V f (A.cube k x (l x)) ≤
      posVol V f (A.cube k x (l x)))
    {ρ : Measure (M × M)} (hρ : IsCoupling ρ (posMeasure V f) (negMeasure V f)) :
    ∑' x : t, ENNReal.ofReal (c * (16 / 25) / ‖f‖ *
        ((∫ y in A.cube k x (l x), |f y| ∂V) ^ 2 / l x ^ n)) ≤
      ∫⁻ z, edist z.1 z.2 ∂ρ := by
  have hfin : IsFiniteMeasure V := A.isFiniteMeasure
  have : Nonempty κ := ⟨k⟩
  have hF : 0 < ‖f‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    simp [h] at hm
  have : Countable t :=
    (countable_of_pairwiseDisjoint_cubes (fun x hx ↦ (hl x hx).1) hdisj).to_subtype
  have hSm : ∀ x, MeasurableSet (A.cube k x (l x)) := fun x ↦
    (A.isCompact_cube k x (l x)).measurableSet
  have key : ∀ x ∈ t, ENNReal.ofReal (c * (16 / 25) / ‖f‖ *
      ((∫ y in A.cube k x (l x), |f y| ∂V) ^ 2 / l x ^ n)) ≤
      ∫⁻ z in A.cube k x (l x) ×ˢ univ, edist z.1 z.2 ∂ρ := by
    intro x hx
    obtain ⟨hl0, hl2⟩ := hl x hx
    obtain ⟨h1, h2⟩ := lemma1 f hm (hfull x hx) (hunb x hx)
    set S := A.cube k x (l x)
    have hS' : MeasurableSet S := hSm x
    set I := ∫ y in S, |f y| ∂V
    have : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
    have hmeas : ∀ g : C(M, ℝ), posMeasure V g S = ENNReal.ofReal (∫ y in S, max (g y) 0 ∂V) := by
      intro g
      have gi : Integrable (fun y ↦ max (g y) 0) (V.restrict S) :=
        (integrableOn_univ.1
          (ContinuousOn.integrableOn_compact isCompact_univ (by fun_prop))).integrableOn
      rw [posMeasure, withDensity_apply _ hS',
        ofReal_integral_eq_lintegral_ofReal gi (.of_forall fun _ ↦ le_max_right _ _)]
      simp [ENNReal.ofReal_max]
    set ν := (ρ.restrict (S ×ˢ Sᶜ)).map Prod.fst with hνdef
    have hνA : ∀ B, MeasurableSet B → ν B = ρ (Prod.fst ⁻¹' B ∩ S ×ˢ Sᶜ) := fun B hB ↦ by
      rw [hνdef, Measure.map_apply measurable_fst hB,
        Measure.restrict_apply (measurable_fst hB)]
    have hνle : ν ≤ (‖f‖₊ : ℝ≥0∞) • V.restrict S := by
      refine Measure.le_iff.2 fun B hB ↦ ?_
      rw [hνA B hB, smul_apply, Measure.restrict_apply hB, smul_eq_mul]
      have hsub : Prod.fst ⁻¹' B ∩ S ×ˢ Sᶜ ⊆ Prod.fst ⁻¹' (B ∩ S) := fun z hz ↦ ⟨hz.1, hz.2.1⟩
      refine (measure_mono hsub).trans ?_
      rw [← Measure.map_apply measurable_fst (hB.inter hS'), hρ.map_fst, posMeasure,
        withDensity_apply _ (hB.inter hS'), ← setLIntegral_const]
      refine lintegral_mono fun y ↦ ?_
      rw [← eNorm_eq_nnNorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm y))
    have hmass : ENNReal.ofReal (4 / 5 * I) ≤ ν univ := by
      rw [hνA univ MeasurableSet.univ, preimage_univ, univ_inter]
      have ha : ρ (S ×ˢ univ) = posMeasure V f S := by
        rw [← hρ.map_fst, Measure.map_apply measurable_fst hS', prod_univ]
      have hb : ρ (S ×ˢ S) ≤ negMeasure V f S := by
        rw [← hρ.map_snd, Measure.map_apply measurable_snd hS']
        exact measure_mono fun z hz ↦ hz.2
      have hn : negMeasure V f S = ENNReal.ofReal (∫ y in S, max (-f y) 0 ∂V) := hmeas (-f)
      have hcover : ρ (S ×ˢ univ) ≤ ρ (S ×ˢ S) + ρ (S ×ˢ Sᶜ) := by
        rw [← union_compl_self S, prod_union]
        exact measure_union_le _ _
      rw [ha, hmeas f] at hcover
      have h3 := hcover.trans (add_le_add_left (hb.trans_eq hn) _)
      refine le_trans (ENNReal.ofReal_le_ofReal (q := (∫ y in S, max (f y) 0 ∂V) -
        ∫ y in S, max (-f y) 0 ∂V) (by linarith)) ?_
      rw [ENNReal.ofReal_sub _ (integral_nonneg fun y ↦ le_max_right (-f y) 0)]
      exact tsub_le_iff_left.2 h3
    have hmain := hc k x (ht hx) (l x) hl0 hl2 ‖f‖₊ (nnNorm_pos.2 (norm_pos_iff.1 hF)) ν hνle
    have hint : ∫⁻ y, infEDist y Sᶜ ∂ν ≤ ∫⁻ z in S ×ˢ univ, edist z.1 z.2 ∂ρ := by
      rw [hνdef, lintegral_map continuous_infEDist.measurable measurable_fst]
      refine le_trans ?_ (lintegral_mono_set (prod_mono_right (subset_univ Sᶜ)))
      refine setLIntegral_mono' (hS'.prod hS'.compl) fun z hz ↦ ?_
      exact infEDist_le_edist_of_mem hz.2
    refine le_trans ?_ (hmain.trans hint)
    have e : c * (16 / 25) / ‖f‖ * (I ^ 2 / l x ^ n) =
        c * (4 / 5 * I) ^ 2 / (‖f‖ * l x ^ n) := by ring
    rw [e, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg c),
      ENNReal.ofReal_mul (norm_nonneg f), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal, ofReal_norm, eNorm_eq_nnNorm]
    gcongr
  calc _ ≤ ∑' x : t, ∫⁻ z in A.cube k x (l x) ×ˢ univ, edist z.1 z.2 ∂ρ :=
        tsum_le_tsum fun x ↦ key x x.property
    _ = ∫⁻ z in ⋃ x : t, A.cube k x (l x) ×ˢ univ, edist z.1 z.2 ∂ρ := by
        refine (lintegral_iUnion (fun x : t ↦ (hSm x).prod MeasurableSet.univ) ?_ _).symm
        intro x y hxy
        exact Set.disjoint_prod.2 (Or.inl
          (A.pairwiseDisjoint_cube k hdisj x.property y.property (Subtype.coe_injective.ne hxy)))
    _ ≤ ∫⁻ z, edist z.1 z.2 ∂ρ := setLIntegral_le_lintegral _ _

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
  obtain ⟨c, hc0, hc⟩ := A.exists_mul_sq_le_lintegral_infEDist
  refine ⟨c * (8 / 25), mul_pos hc0 (by norm_num), ?_⟩
  intro f hm k s l hs hl hdisj hfull hunb
  refine le_iInf₂ fun ρ hρ ↦ ?_
  set K := balanceConst (n + 1) κ V f with hK
  set sp := {x ∈ s | K * negVol V f (A.cube k x (l x)) ≤ posVol V f (A.cube k x (l x))}
  set sm := {x ∈ s | K * posVol V f (A.cube k x (l x)) ≤ negVol V f (A.cube k x (l x))}
  have hsu : s = sp ∪ sm := by
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset (sep_subset _ _) (sep_subset _ _))
    exact (hunb x hx).imp (fun h ↦ ⟨hx, h⟩) fun h ↦ ⟨hx, h⟩
  have hp : sp ⊆ s := sep_subset _ _
  have hq : sm ⊆ s := sep_subset _ _
  set a : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c * (16 / 25) / ‖f‖ *
      ((∫ y in A.cube k x (l x), |f y| ∂V) ^ 2 / l x ^ n)) with ha
  have h1 : ∑' x : sp, a x ≤ ∫⁻ z, edist z.1 z.2 ∂ρ :=
    A.tsum_le_lintegral_of_coupling hc f hm k (hp.trans hs) (fun x hx ↦ hl x (hp hx))
      (hdisj.subset hp) (fun x hx ↦ hfull x (hp hx)) (fun x hx ↦ hx.2) hρ
  have h2 : ∑' x : sm, a x ≤ ∫⁻ z, edist z.1 z.2 ∂ρ := by
    have hneg : negMeasure V f = posMeasure V ⇑(-f) := rfl
    have hpos : posMeasure V f = negMeasure V ⇑(-f) := by
      simp [posMeasure, negMeasure]
    have hswap := hρ.swap
    rw [hneg, hpos] at hswap
    have hbal : balanceConst (n + 1) κ V (-f) = K := by simp [hK, balanceConst]
    have hPV : ∀ S, posVol V ⇑(-f) S = negVol V f S := fun S ↦ by
      simp [posVol, negVol]
    have hNV : ∀ S, negVol V ⇑(-f) S = posVol V f S := fun S ↦ by
      simp [posVol, negVol]
    have := A.tsum_le_lintegral_of_coupling hc (-f) (by simpa using hm) k (hq.trans hs)
      (fun x hx ↦ hl x (hq hx)) (hdisj.subset hq)
      (fun x hx ↦ by simpa [IsFull] using hfull x (hq hx))
      (fun x hx ↦ by rw [hbal, hPV, hNV]; exact hx.2) hswap
    rw [lintegral_map (by fun_prop) measurable_swap] at this
    simpa [ha, edist_comm] using this
  have hsum : ∑' x : s, a x ≤ 2 * ∫⁻ z, edist z.1 z.2 ∂ρ := by
    rw [two_mul, tsum_congr_set_coe a hsu]
    exact (tsum_union_le a sp sm).trans (add_le_add h1 h2)
  have hterm : ∀ x : s, ((c * (8 / 25) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖f‖⁻¹ *
      ENNReal.ofReal ((∫ y in A.cube k x (l x), |f y| ∂V) ^ 2 / l x ^ n) = 2⁻¹ * a x := by
    intro x
    have h2' : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [h2', ha, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [← ENNReal.tsum_mul_left, tsum_congr hterm, ENNReal.tsum_mul_left]
  calc 2⁻¹ * ∑' x : s, a x ≤ 2⁻¹ * (2 * ∫⁻ z, edist z.1 z.2 ∂ρ) := by gcongr
    _ = ∫⁻ z, edist z.1 z.2 ∂ρ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The Cauchy-Schwarz inequality for series in `[0, ∞]`. -/
private lemma sq_tsum_le {ι : Type*} [Countable ι] {u v w : ι → ℝ≥0∞}
    (h : ∀ i, u i ^ 2 = v i * w i) : (∑' i, u i) ^ 2 ≤ (∑' i, v i) * ∑' i, w i := by
  let _ : MeasurableSpace ι := ⊤
  have half : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = z := fun z ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  have hu : ∀ i, u i = v i ^ (1 / 2 : ℝ) * w i ^ (1 / 2 : ℝ) := fun i ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← h i, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    Real.HolderConjugate.two_two (f := fun i ↦ v i ^ (1 / 2 : ℝ))
    (g := fun i ↦ w i ^ (1 / 2 : ℝ)) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply, ← hu, half, lintegral_count] at this
  refine (pow_le_pow_left₀ zero_le this 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), Nat.cast_ofNat,
    half, half]

/-- **The uncertainty principle in a space with a box atlas.** -/
theorem uncertainty {d : ℕ} (A : BoxAtlas d M V κ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C(M, ℝ), ∫ y, f y ∂V = 0 →
      ENNReal.ofReal (C * ∫ y, |f y| ∂V) ≤
        transportCost V f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ y, |f y| ∂V) ^ (2 - 1 / d : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨c₃, hc₃, h3⟩ := A.proposition3
  obtain ⟨c₄, hc₄, h4⟩ := A.proposition4
  set cn := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] with hcn
  have hcn0 : (0 : ℝ) < cn := by
    have := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
    exact_mod_cast pos_iff_ne_zero.2 this
  have : (0 : ℝ) < c₃ := hc₃
  have : (0 : ℝ) < c₄ := hc₄
  have hK₀0 : 0 ≤ familyCount (n + 1) κ := by unfold familyCount; positivity
  refine ⟨cn * c₃ * c₄ * (81 / 100) / (familyCount (n + 1) κ + 1) ^ 2, by positivity, ?_⟩
  intro f hf0
  set m : ℝ := ∫ y, |f y| ∂V with hmdef
  rcases (show 0 ≤ m from integral_nonneg fun _ ↦ abs_nonneg _).eq_or_lt with hm | hm
  · simp [← hm]
  obtain ⟨k, s, l, hsc, hs, hl, hdisj, hfull, hunb, hthr, hsum, hmass⟩ := A.exists_selection f hm
  have : Countable s := hsc.to_subtype
  have hF : 0 < ‖f‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    simp [hmdef, h] at hm
  set K₀ := familyCount (n + 1) κ with hK₀def
  have hK₀ : 0 < K₀ := by
    have : Nonempty κ := ⟨k⟩
    have : 0 < Nat.card κ := Nat.card_pos
    rw [hK₀def]; unfold familyCount; positivity
  have P3 := h3 f hf0 hm k s l hs hl hdisj hthr
  have P4 := h4 f hm k s l hs hl hdisj hfull hunb
  set a : s → ℝ := fun x ↦ ∫ y in A.cube k x (l x), |f y| ∂V with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have CS : ENNReal.ofReal ((9 / 10 * m / K₀) ^ 2) ≤
      (∑' x : s, ENNReal.ofReal (a x ^ 2 / l x ^ n)) * ∑' x : s, ENNReal.ofReal (l x ^ n) := by
    have h1 : ENNReal.ofReal (9 / 10 * m / K₀) ≤ ∑' x : s, ENNReal.ofReal (a x) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
      exact ENNReal.ofReal_le_ofReal hmass
    rw [ENNReal.ofReal_pow (by positivity)]
    refine (pow_le_pow_left₀ zero_le h1 2).trans (sq_tsum_le fun x ↦ ?_)
    have hln : 0 < l x ^ n := pow_pos (hl x x.property).1 n
    have := ha0 x
    rw [← ENNReal.ofReal_pow this, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hln.ne']
  set p : ℝ := (n : ℝ) / (n + 1) with hp
  set r := m / ‖f‖ with hr
  have hr0 : 0 < r := div_pos hm hF
  have hexp : (2 - 1 / ((n + 1 : ℕ) : ℝ) : ℝ) = 1 + p := by
    rw [hp]; push_cast; field_simp; ring
  have prod : ENNReal.ofReal (c₃ * c₄ * ‖f‖⁻¹ * r ^ p * (9 / 10 * m / K₀) ^ 2) ≤
      transportCost V f * μH[n] (zeroSet f) := by
    refine le_trans ?_ (mul_le_mul' P4 P3)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    refine (mul_le_mul_right CS _).trans_eq ?_
    simp only [ha]
    ring
  have hHE : μHE[n + 1 - 1] (zeroSet f) = cn * μH[n] (zeroSet f) := by
    rw [Nat.add_sub_cancel, Measure.euclideanHausdorffMeasure_def, smul_apply,
      ENNReal.smul_def, smul_eq_mul, hcn]
  have hrinv : ‖f‖ / m = r⁻¹ := by rw [hr, inv_div]
  have hfinal : cn * c₃ * c₄ * (81 / 100) / (K₀ + 1) ^ 2 * m ≤
      cn * (c₃ * c₄ * ‖f‖⁻¹ * r ^ p * (9 / 10 * m / K₀) ^ 2) * r⁻¹ ^ (1 + p) := by
    have e : cn * (c₃ * c₄ * ‖f‖⁻¹ * r ^ p * (9 / 10 * m / K₀) ^ 2) * r⁻¹ ^ (1 + p) =
        cn * c₃ * c₄ * (81 / 100) / K₀ ^ 2 * m := by
      have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr0 p).ne'
      rw [Real.inv_rpow hr0.le, Real.rpow_add hr0, Real.rpow_one, hr]
      rw [hr] at hrp
      field_simp
      ring
    rw [e]
    gcongr
    linarith
  rw [hexp, hrinv, hHE]
  refine (ENNReal.ofReal_le_ofReal hfinal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal, mul_left_comm]
  gcongr

end BoxAtlas

end VasersteinUncertainty
