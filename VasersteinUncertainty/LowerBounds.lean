/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Selection
public import VasersteinUncertainty.Transport
public import TauCeti.Analysis.MeanInequalities
public import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# The lower bounds for the zero set and for the transport

Propositions 3 and 4 of the paper for the cubes of the corrigendum, and the end of the proof of
Theorem 1, in a space covered by boxes.

## Main results

* `BoxAtlas.proposition3`: the lower bound for `H^{d-1}(Z(f))`. Either the whole box is one of the
  cubes, and the isoperimetric inequality in the whole space applies, or all cubes are in the limit
  case, and the inequality (10) applies in each of them (see item 1.2 of `NOTEBOOK.md`).
* `BoxAtlas.exists_mul_sq_le_lintegral_infEDist`: the transport out of one cube. The paper's
  formula with the distribution function is replaced by Markov's inequality, which also covers
  `S = M`, where `infEDist = ∞`. The points of the cube that are close to the complement lie in one
  layer of width `Λ t` along the boundary of the box `closedBall x (l / 2) ∩ [0, 1]^d` (see item
  1.5 of `NOTEBOOK.md`).
* `BoxAtlas.proposition4`: the lower bound for `W₁(f⁺, f⁻)`. The cubes where the positive part
  dominates and those where the negative part dominates are estimated separately, which costs a
  factor `1 / 2` (see item 1.4 of `NOTEBOOK.md`).
* `BoxAtlas.uncertainty`: the two propositions are multiplied in `[0, ∞]` and combined with
  `BoxAtlas.exists_selection` by the Cauchy-Schwarz inequality.

## References

T. Carroll, X. Massaneda, J. Ortega-Cerdà, *An enhanced uncertainty principle for the Vaserstein
distance*, Bull. Lond. Math. Soc. 52 (2020), 1158–1173; corrigendum, Bull. Lond. Math. Soc. 53
(2021), 1520–1522.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace VasersteinUncertainty

namespace BoxAtlas

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {V : Measure M} {κ : Type*} [Finite κ]

omit [CompactSpace M] in
/-- The number `E` such that in a cube of side `l` in the limit case both volumes are at least
`(l / 2)^d ‖f‖₁ / (E ‖f‖_∞)`. -/
private noncomputable def limitConst {d : ℕ} (A : BoxAtlas d M V κ) : ℝ :=
  200 * (familyCount d κ + 1) * (V.real univ + 1) * A.Λ + 2

omit [CompactSpace M] [BorelSpace M] [Finite κ] in
private lemma two_le_limitConst {d : ℕ} (A : BoxAtlas d M V κ) : 2 ≤ A.limitConst := by
  have := familyCount_nonneg d κ
  exact le_add_of_nonneg_left (by positivity)

omit [BorelSpace M] in
/-- In a cube in the limit case the smaller of the two volumes is at least
`(l / 2)^d ‖f‖₁ / (E ‖f‖_∞)`. -/
private lemma mul_le_min_of_isThreshold {d : ℕ} (A : BoxAtlas d M V κ) (f : C(M, ℝ))
    (hm : 0 < ∫ y, |f y| ∂V) (hZ : V (zeroSet f) = 0) (k : κ) {x : Fin d → ℝ}
    (hx : x ∈ unitBox d) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 2)
    (h : IsThreshold V (balanceConst d κ V f) f (A.cube k x l)) :
    (l / 2) ^ d * ((∫ y, |f y| ∂V) / ‖f‖ / A.limitConst) ≤
      min (posVol V f (A.cube k x l)) (negVol V f (A.cube k x l)) := by
  have := A.isFiniteMeasure
  have : Nonempty κ := ⟨k⟩
  have hF : 0 < ‖f‖ := norm_pos_of_integral_abs_pos hm
  have hE0 : 0 < A.limitConst := two_pos.trans_le A.two_le_limitConst
  obtain ⟨hP, hN, heq⟩ := h
  set S := A.cube k x l
  set m : ℝ := ∫ y, |f y| ∂V with hmdef
  set K := balanceConst d κ V f with hK
  have hmF : m ≤ ‖f‖ * V.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := V) (f := fun y ↦ |f y|) (C := ‖f‖)
      (.of_forall fun y ↦ by simpa using f.norm_coe_le_norm y)
    exact (Real.le_norm_self _).trans this
  have hK1 : 1 ≤ K := by
    rw [hK, balanceConst, ← hmdef, one_le_div hm]
    have h1 : V.real univ * ‖f‖ ≤ 100 * familyCount d κ * (V.real univ * ‖f‖) :=
      le_mul_of_one_le_left (by positivity) (by linarith [one_le_familyCount d κ])
    linarith
  have hsum : V.real S ≤ posVol V f S + negVol V f S := by
    have hsub : S ⊆ (S ∩ {y | 0 < f y}) ∪ (S ∩ {y | f y < 0}) ∪ zeroSet f := fun y hy ↦ by
      rcases lt_trichotomy (f y) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hy, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hy, h⟩)
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have hz : V.real (zeroSet f) = 0 := by rw [measureReal_def, hZ, ENNReal.toReal_zero]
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
  have hlow : (l / 2) ^ d ≤ A.Λ * V.real S := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top V S))
      (A.measure_cube_bounds k hx hl hl2).1
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.coe_toReal] at this
  refine le_trans ?_ hmin
  rw [le_div_iff₀ (by positivity)]
  have hKm : K * (m / ‖f‖) = 100 * familyCount d κ * V.real univ := by
    rw [hK, balanceConst, ← hmdef]; field_simp
  have h1 : 2 * K * (m / ‖f‖ / A.limitConst) * A.Λ ≤ 1 := by
    have e : 2 * K * (m / ‖f‖ / A.limitConst) * A.Λ =
        2 * (K * (m / ‖f‖)) * A.Λ / A.limitConst := by ring
    rw [e, hKm, div_le_one hE0, limitConst]
    have := familyCount_nonneg d κ
    have : familyCount d κ * V.real univ ≤ (familyCount d κ + 1) * (V.real univ + 1) :=
      mul_le_mul (by linarith) (by linarith) measureReal_nonneg (by positivity)
    linarith [mul_le_mul_of_nonneg_right this (NNReal.coe_nonneg A.Λ)]
  have h3 : 0 ≤ 2 * K * (m / ‖f‖ / A.limitConst) := by positivity
  calc (l / 2) ^ d * (m / ‖f‖ / A.limitConst) * (2 * K)
      = 2 * K * (m / ‖f‖ / A.limitConst) * (l / 2) ^ d := by ring
    _ ≤ 2 * K * (m / ‖f‖ / A.limitConst) * (A.Λ * V.real S) := mul_le_mul_of_nonneg_left hlow h3
    _ = 2 * K * (m / ‖f‖ / A.limitConst) * A.Λ * V.real S := by ring
    _ ≤ V.real S := mul_le_of_le_one_left measureReal_nonneg h1

/-- The inequality (10) in a cube in the limit case:
`H^n(Q ∩ Z(f)) ≳ (‖f‖₁ / ‖f‖_∞)^{n/(n+1)} l(Q)^n`. -/
private lemma ofReal_le_hausdorffMeasure_of_isThreshold {n : ℕ} (A : BoxAtlas (n + 1) M V κ)
    {C : ℝ≥0}
    (iso : ∀ (k : κ), ∀ x ∈ unitBox (n + 1), ∀ l : ℝ, 0 < l → l ≤ 2 →
      ∀ f : M → ℝ, Continuous f → 0 < V (A.cube k x l ∩ {y | 0 < f y}) →
      0 < V (A.cube k x l ∩ {y | f y < 0}) →
      min (V (A.cube k x l ∩ {y | 0 < f y})) (V (A.cube k x l ∩ {y | f y < 0})) ^
        ((n : ℝ) / (n + 1)) ≤ C * μH[n] (A.cube k x l ∩ zeroSet f))
    (f : C(M, ℝ)) (hm : 0 < ∫ y, |f y| ∂V) (hZ : V (zeroSet f) = 0) (k : κ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ unitBox (n + 1)) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 2)
    (h : IsThreshold V (balanceConst (n + 1) κ V f) f (A.cube k x l)) :
    ENNReal.ofReal
        (((∫ y, |f y| ∂V) / ‖f‖ / A.limitConst) ^ ((n : ℝ) / (n + 1)) * (l / 2) ^ n) ≤
      C * μH[n] (A.cube k x l ∩ zeroSet f) := by
  have := A.isFiniteMeasure
  set p : ℝ := (n : ℝ) / (n + 1) with hp
  have hp0 : 0 ≤ p := by positivity
  have : 0 < A.limitConst := two_pos.trans_le A.two_le_limitConst
  have hbase := A.mul_le_min_of_isThreshold f hm hZ k hx hl hl2 h
  set S := A.cube k x l
  set r : ℝ := (∫ y, |f y| ∂V) / ‖f‖ / A.limitConst
  have : 0 ≤ r := by positivity
  have hofP : ENNReal.ofReal (posVol V f S) = V (S ∩ {y | 0 < f y}) := ofReal_measureReal
  have hofN : ENNReal.ofReal (negVol V f S) = V (S ∩ {y | f y < 0}) := ofReal_measureReal
  have := iso k x hx l hl hl2 f f.continuous
    (hofP ▸ ENNReal.ofReal_pos.2 h.1) (hofN ▸ ENNReal.ofReal_pos.2 h.2.1)
  refine le_trans ?_ this
  have epow : r ^ p * (l / 2) ^ n = ((l / 2) ^ (n + 1) * r) ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ (n + 1),
      ← Real.rpow_mul (by positivity), mul_comm (r ^ p), ← Real.rpow_natCast _ n]
    congr 2
    rw [hp]; push_cast; field_simp
  rw [epow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0, ← hofP, ← hofN,
    ← ENNReal.ofReal_min]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbase) hp0

omit [Finite κ] in
/-- If `∫ g = 0`, then `V {g > 0} ≥ ‖g‖₁ / (2 ‖g‖_∞)`. -/
private lemma ofReal_le_measure_pos [IsFiniteMeasure V] (g : C(M, ℝ)) (hg0 : ∫ y, g y ∂V = 0)
    (hm : 0 < ∫ y, |g y| ∂V) :
    ENNReal.ofReal ((∫ y, |g y| ∂V) / ‖g‖ / 2) ≤ V {y | 0 < g y} := by
  have hF : 0 < ‖g‖ := norm_pos_of_integral_abs_pos hm
  have hP : MeasurableSet {y | 0 < g y} :=
    (isOpen_lt continuous_const g.continuous).measurableSet
  have hgi : Integrable g V :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : ∫ y, (g y + |g y|) ∂V = ∫ y, |g y| ∂V := by
    rw [integral_add hgi hgi.abs, hg0, zero_add]
  have h3 : ∫ y, (g y + |g y|) ∂V ≤ ∫ y, {y | 0 < g y}.indicator (fun _ ↦ 2 * ‖g‖) y ∂V := by
    refine integral_mono (hgi.add hgi.abs) ((integrable_const _).indicator hP) fun y ↦ ?_
    by_cases h : 0 < g y
    · rw [indicator_of_mem (show y ∈ {y | 0 < g y} from h), abs_of_pos h]
      linarith [(le_abs_self _).trans (g.norm_coe_le_norm y)]
    · rw [indicator_of_notMem (show y ∉ {y | 0 < g y} from h),
        abs_of_nonpos (not_lt.1 h), add_neg_cancel]
  rw [h1, integral_indicator_const _ hP, smul_eq_mul] at h3
  refine ENNReal.ofReal_le_of_le_toReal ?_
  change _ ≤ V.real {y | 0 < g y}
  rw [div_le_iff₀ two_pos, div_le_iff₀ hF]
  linarith

/-- The case of the whole box in Proposition 3: the isoperimetric inequality in the whole space
gives `H^n(Z(f)) ≳ (‖f‖₁ / ‖f‖_∞)^{n/(n+1)}` if `∫ f = 0`. -/
private lemma ofReal_le_hausdorffMeasure_of_integral_eq_zero {n : ℕ}
    (A : BoxAtlas (n + 1) M V κ) {C : ℝ≥0}
    (iso : ∀ f : M → ℝ, Continuous f → 0 < V {y | 0 < f y} → 0 < V {y | f y < 0} →
      min (V {y | 0 < f y}) (V {y | f y < 0}) ^ ((n : ℝ) / (n + 1)) ≤ C * μH[n] (zeroSet f))
    (f : C(M, ℝ)) (hf0 : ∫ y, f y ∂V = 0) (hm : 0 < ∫ y, |f y| ∂V) :
    ENNReal.ofReal (((∫ y, |f y| ∂V) / ‖f‖ / A.limitConst) ^ ((n : ℝ) / (n + 1))) ≤
      C * μH[n] (zeroSet f) := by
  have := A.isFiniteMeasure
  have hF : 0 < ‖f‖ := norm_pos_of_integral_abs_pos hm
  have hE0 : 0 < A.limitConst := two_pos.trans_le A.two_le_limitConst
  set r : ℝ := (∫ y, |f y| ∂V) / ‖f‖ / A.limitConst
  have hr0 : 0 < r := div_pos (div_pos hm hF) hE0
  have half : ∀ g : C(M, ℝ), ∫ y, g y ∂V = 0 → ∫ y, |g y| ∂V = ∫ y, |f y| ∂V → ‖g‖ = ‖f‖ →
      ENNReal.ofReal r ≤ V {y | 0 < g y} := by
    intro g hg0 hgm hgF
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_le_measure_pos g hg0 (hgm ▸ hm))
    rw [hgm, hgF]
    exact div_le_div_of_nonneg_left (by positivity) two_pos A.two_le_limitConst
  have hpos := half f hf0 rfl rfl
  have hneg : ENNReal.ofReal r ≤ V {y | f y < 0} := by
    have := half (-f) (by simp [integral_neg, hf0]) (by simp) (norm_neg f)
    simpa using this
  have h0 : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.2 hr0
  refine le_trans ?_ (iso f f.continuous (h0.trans_le hpos) (h0.trans_le hneg))
  rw [← ENNReal.ofReal_rpow_of_nonneg hr0.le (by positivity)]
  exact ENNReal.rpow_le_rpow (le_min hpos hneg) (by positivity)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Finite κ] in
/-- In a disjoint family of cubes with centres in the unit box, a cube of side `2` is the only
one. -/
private lemma eq_singleton_of_side_eq_two {d : ℕ} {s : Set (Fin d → ℝ)}
    {l : (Fin d → ℝ) → ℝ} (hs : s ⊆ unitBox d) (hl : ∀ x ∈ s, 0 < l x)
    (hdisj : s.PairwiseDisjoint fun x ↦ closedBall x (l x / 2)) {x : Fin d → ℝ} (hx : x ∈ s)
    (hlx : l x = 2) : s = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 hx)
  by_contra hne
  refine Set.disjoint_left.1 (hdisj hy hx hne) (mem_closedBall_self (by linarith [hl y hy])) ?_
  exact unitBox_subset_closedBall (hs hx) (by linarith) (hs hy)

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
  obtain ⟨C₁, hC₁, iso⟩ := A.exists_isoperimetric
  obtain ⟨C₂, -, isoc⟩ := A.exists_isoperimetric_cube
  set p : ℝ := (n : ℝ) / (n + 1)
  set E : ℝ := A.limitConst
  have hE0 : 0 < E := two_pos.trans_le A.two_le_limitConst
  set C : ℝ≥0 := max C₁ C₂
  have hC0 : 0 < C := hC₁.trans_le (le_max_left _ _)
  set c : ℝ≥0 := (C * 2 ^ n * E.toNNReal ^ p)⁻¹ with hc
  have hEnn : 0 < E.toNNReal := Real.toNNReal_pos.2 hE0
  refine ⟨c, inv_pos.2 (mul_pos (mul_pos hC0 (by positivity)) (NNReal.rpow_pos hEnn)), ?_⟩
  intro f hf0 hm k s l hs hl hdisj hcase
  by_cases htop : μH[n] (zeroSet f) = ∞
  · rw [htop]; exact le_top
  have hZ0 : V (zeroSet f) = 0 := A.measure_eq_zero_of_hausdorffMeasure_ne_top htop
  set m : ℝ := ∫ y, |f y| ∂V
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
    have hsx := eq_singleton_of_side_eq_two hs (fun y hy ↦ (hl y hy).1) hdisj hx hlx
    have hsum : ∑' y : s, ENNReal.ofReal (l y ^ n) = ENNReal.ofReal (2 ^ n) := by
      rw [hsx, tsum_singleton x fun y ↦ ENNReal.ofReal (l y ^ n), hlx]
    rw [hsum, hcval 2 zero_le_two, div_self two_ne_zero, one_pow, mul_one]
    exact hdivle (le_max_left C₁ C₂)
      (A.ofReal_le_hausdorffMeasure_of_integral_eq_zero iso f hf0 hm)
  · have : Countable s := (countable_of_pairwiseDisjoint_closedBall
      (fun x hx ↦ half_pos (hl x hx).1) hdisj).to_subtype
    have hZc : IsClosed (zeroSet f) := isClosed_eq f.continuous continuous_const
    have key : ∀ x ∈ s, ENNReal.ofReal (T * (l x / 2) ^ n) / C ≤
        μH[n] (A.cube k x (l x) ∩ zeroSet f) := fun x hx ↦
      hdivle (le_max_right C₁ C₂) (A.ofReal_le_hausdorffMeasure_of_isThreshold isoc f hm hZ0 k
        (hs hx) (hl x hx).1 (hl x hx).2 ((hcase x hx).resolve_left fun h ↦ h2 ⟨x, hx, h⟩))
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

/-- The volume of the layer of width `s` along the boundary of a box with sides at most `l`. -/
private lemma volume_Icc_diff_Icc_le {n : ℕ} {a b : Fin (n + 1) → ℝ} {l s : ℝ} (hs : 0 ≤ s)
    (hab : a ≤ b) (hl : ∀ i, b i - a i ≤ l) :
    volume (Icc a b \ Icc (fun i ↦ a i + s) (fun i ↦ b i - s)) ≤
      ENNReal.ofReal (2 * (n + 1) * s * l ^ n) := by
  set v : Fin (n + 1) → ℝ := fun i ↦ max (b i - a i - 2 * s) 0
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
  have hl0 : 0 ≤ l := (sub_nonneg.2 (hab 0)).trans (hl 0)
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ le_max_right _ _
  have hvw : ∀ i, v i ≤ b i - a i := fun i ↦ max_le (by linarith) (sub_nonneg.2 (hab i))
  have hsum : ∑ i, ‖(b i - a i) - v i‖ ≤ ∑ _i : Fin (n + 1), 2 * s := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hvw i))]
    linarith [le_max_left (b i - a i - 2 * s) 0]
  have := TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub Finset.univ
    (a := fun i ↦ b i - a i) (b := v) (c := l)
    (fun i _ ↦ by rw [Real.norm_of_nonneg (sub_nonneg.2 (hab i))]; exact hl i)
    (fun i _ ↦ by rw [Real.norm_of_nonneg (hv0 i)]; exact (hvw i).trans (hl i))
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
  refine (Real.le_norm_self _).trans (this.trans
    ((mul_le_mul_of_nonneg_left hsum (pow_nonneg hl0 n)).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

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
/-- A measure `ν ≤ F V` on a cube gives little mass to the points that are close to the
complement of the cube. -/
private lemma measure_infEDist_lt_le {n : ℕ} (A : BoxAtlas (n + 1) M V κ) (k : κ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ unitBox (n + 1)) {l : ℝ} (hl : 0 ≤ l) (F : ℝ≥0)
    {ν : Measure M} (hν : ν ≤ (F : ℝ≥0∞) • V.restrict (A.cube k x l)) {t : ℝ} (ht : 0 ≤ t) :
    ν {y | infEDist y (A.cube k x l)ᶜ < ENNReal.ofReal t} ≤
      F * (A.Λ * ENNReal.ofReal (2 * (n + 1) * (A.Λ * t) * l ^ n)) := by
  set S := A.cube k x l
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
  have hlt : MeasurableSet {y | infEDist y Sᶜ < ENNReal.ofReal t} :=
    (isOpen_lt continuous_infEDist continuous_const).measurableSet
  calc ν {y | infEDist y Sᶜ < ENNReal.ofReal t}
      ≤ F * V ({y | infEDist y Sᶜ < ENNReal.ofReal t} ∩ S) := by
        refine (hν _).trans_eq ?_
        rw [smul_apply, Measure.restrict_apply hlt, smul_eq_mul]
    _ ≤ F * (A.Λ * volume E) := by
        gcongr
        exact (measure_mono (A.cube_inter_infEDist_lt_subset k x l t)).trans
          (A.measure_image_le_of_subset k hEB)
    _ ≤ F * (A.Λ * ENNReal.ofReal (2 * (n + 1) * (A.Λ * t) * l ^ n)) := by
        gcongr
        exact volume_Icc_diff_Icc_le (by positivity) hab hw

omit [CompactSpace M] [Finite κ] in
/-- The transport out of one cube: if `ν ≤ ‖f‖_∞ V` is a measure on the cube `S` of side `l`, then
`∫ d(y, M ∖ S) dν(y) ≥ c ν(S)² / (‖f‖_∞ l^{d-1})`, by Markov's inequality. -/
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
  have hnear : ν {y | g y < ENNReal.ofReal t} ≤ ENNReal.ofReal (α / 2) := by
    refine (A.measure_infEDist_lt_le k hx hl.le F hν ht0.le).trans_eq ?_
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

omit [Finite κ] in
/-- `(g⁺ dV)(S) = ∫_S max g 0 dV`. -/
private lemma posMeasure_apply_eq_ofReal [IsFiniteMeasure V] (g : C(M, ℝ)) {S : Set M}
    (hS : MeasurableSet S) :
    posMeasure V g S = ENNReal.ofReal (∫ y in S, max (g y) 0 ∂V) := by
  have gi : Integrable (fun y ↦ max (g y) 0) (V.restrict S) :=
    ((by fun_prop : Continuous fun y ↦ max (g y) 0).integrable_of_hasCompactSupport
      (.of_compactSpace _)).restrict
  rw [posMeasure, withDensity_apply _ hS,
    ofReal_integral_eq_lintegral_ofReal gi (.of_forall fun _ ↦ le_max_right _ _)]
  simp [ENNReal.ofReal_max]

omit [BorelSpace M] [Finite κ] in
/-- The part of a plan between `f⁺` and `f⁻` that leaves `S` has a first marginal bounded by
`‖f‖_∞ V` on `S`. -/
private lemma map_fst_restrict_le (f : C(M, ℝ)) {S : Set M} (hS : MeasurableSet S)
    {ρ : Measure (M × M)} (hρ : IsCoupling ρ (posMeasure V f) (negMeasure V f)) :
    (ρ.restrict (S ×ˢ Sᶜ)).map Prod.fst ≤ (‖f‖₊ : ℝ≥0∞) • V.restrict S := by
  refine Measure.le_iff.2 fun B hB ↦ ?_
  rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
    smul_apply, Measure.restrict_apply hB, smul_eq_mul]
  have hsub : Prod.fst ⁻¹' B ∩ S ×ˢ Sᶜ ⊆ Prod.fst ⁻¹' (B ∩ S) := fun z hz ↦ ⟨hz.1, hz.2.1⟩
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply measurable_fst (hB.inter hS), hρ.map_fst, posMeasure,
    withDensity_apply _ (hB.inter hS), ← setLIntegral_const]
  refine lintegral_mono fun y ↦ ?_
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm y))

omit [Finite κ] in
/-- The inequality (16): if `S` is full and unbalanced, a fixed part of the mass of `|f|` in `S`
is transported out of `S`. The two hypotheses are the conclusions of Lemma 1. -/
private lemma ofReal_le_coupling_compl [IsFiniteMeasure V] (f : C(M, ℝ)) {S : Set M}
    (hS : MeasurableSet S) {ρ : Measure (M × M)}
    (hρ : IsCoupling ρ (posMeasure V f) (negMeasure V f))
    (h1 : ∫ y in S, max (-f y) 0 ∂V ≤ 1 / 9 * ∫ y in S, max (f y) 0 ∂V)
    (h2 : 9 / 10 * ∫ y in S, |f y| ∂V ≤ ∫ y in S, max (f y) 0 ∂V) :
    ENNReal.ofReal (4 / 5 * ∫ y in S, |f y| ∂V) ≤ ρ (S ×ˢ Sᶜ) := by
  have : 0 ≤ ∫ y in S, |f y| ∂V := integral_nonneg fun _ ↦ abs_nonneg _
  have ha : ρ (S ×ˢ univ) = posMeasure V f S := by
    rw [← hρ.map_fst, Measure.map_apply measurable_fst hS, prod_univ]
  have hb : ρ (S ×ˢ S) ≤ negMeasure V f S := by
    rw [← hρ.map_snd, Measure.map_apply measurable_snd hS]
    exact measure_mono fun z hz ↦ hz.2
  have hn : negMeasure V f S = ENNReal.ofReal (∫ y in S, max (-f y) 0 ∂V) :=
    posMeasure_apply_eq_ofReal (-f) hS
  have hcover : ρ (S ×ˢ univ) ≤ ρ (S ×ˢ S) + ρ (S ×ˢ Sᶜ) := by
    rw [← union_compl_self S, prod_union]
    exact measure_union_le _ _
  rw [ha, posMeasure_apply_eq_ofReal f hS] at hcover
  have h3 := hcover.trans (add_le_add_left (hb.trans_eq hn) _)
  refine le_trans (ENNReal.ofReal_le_ofReal (q := (∫ y in S, max (f y) 0 ∂V) -
    ∫ y in S, max (-f y) 0 ∂V) (by linarith)) ?_
  rw [ENNReal.ofReal_sub _ (integral_nonneg fun y ↦ le_max_right (-f y) 0)]
  exact tsub_le_iff_left.2 h3

/-- The transport out of a full cube in which the positive part dominates. -/
private lemma ofReal_le_setLIntegral_edist {n : ℕ} (A : BoxAtlas (n + 1) M V κ) {c : ℝ≥0}
    (hc : ∀ (k : κ), ∀ x ∈ unitBox (n + 1), ∀ l : ℝ, 0 < l → l ≤ 2 →
      ∀ F : ℝ≥0, 0 < F → ∀ ν : Measure M, ν ≤ (F : ℝ≥0∞) • V.restrict (A.cube k x l) →
      c * ν univ ^ 2 / (F * ENNReal.ofReal (l ^ n)) ≤ ∫⁻ y, infEDist y (A.cube k x l)ᶜ ∂ν)
    (f : C(M, ℝ)) (hm : 0 < ∫ y, |f y| ∂V) (k : κ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ unitBox (n + 1)) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 2)
    (hfull : IsFull (n + 1) κ V f (A.cube k x l))
    (hunb : balanceConst (n + 1) κ V f * negVol V f (A.cube k x l) ≤
      posVol V f (A.cube k x l))
    {ρ : Measure (M × M)} (hρ : IsCoupling ρ (posMeasure V f) (negMeasure V f)) :
    ENNReal.ofReal (c * (16 / 25) / ‖f‖ * ((∫ y in A.cube k x l, |f y| ∂V) ^ 2 / l ^ n)) ≤
      ∫⁻ z in A.cube k x l ×ˢ univ, edist z.1 z.2 ∂ρ := by
  have := A.isFiniteMeasure
  have : Nonempty κ := ⟨k⟩
  have hF : 0 < ‖f‖ := norm_pos_of_integral_abs_pos hm
  obtain ⟨h1, h2⟩ := lemma1 f hm hfull hunb
  set S := A.cube k x l
  have hS : MeasurableSet S := (A.isCompact_cube k x l).measurableSet
  set I := ∫ y in S, |f y| ∂V
  have : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  set ν := (ρ.restrict (S ×ˢ Sᶜ)).map Prod.fst with hνdef
  have hmass : ENNReal.ofReal (4 / 5 * I) ≤ ν univ := by
    rw [hνdef, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact ofReal_le_coupling_compl f hS hρ h1 h2
  have hmain := hc k x hx l hl hl2 ‖f‖₊ (nnNorm_pos.2 (norm_pos_iff.1 hF)) ν
    (map_fst_restrict_le f hS hρ)
  have hint : ∫⁻ y, infEDist y Sᶜ ∂ν ≤ ∫⁻ z in S ×ˢ univ, edist z.1 z.2 ∂ρ := by
    rw [hνdef, lintegral_map continuous_infEDist.measurable measurable_fst]
    refine le_trans ?_ (lintegral_mono_set (prod_mono_right (subset_univ Sᶜ)))
    refine setLIntegral_mono' (hS.prod hS.compl) fun z hz ↦ ?_
    exact infEDist_le_edist_of_mem hz.2
  refine le_trans ?_ (hmain.trans hint)
  have e : c * (16 / 25) / ‖f‖ * (I ^ 2 / l ^ n) = c * (4 / 5 * I) ^ 2 / (‖f‖ * l ^ n) := by
    ring
  rw [e, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg c),
    ENNReal.ofReal_mul (norm_nonneg f), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_coe_nnreal, ofReal_norm, eNorm_eq_nnNorm]
  gcongr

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
  have : Countable t := (countable_of_pairwiseDisjoint_closedBall
    (fun x hx ↦ half_pos (hl x hx).1) hdisj).to_subtype
  have hSm : ∀ x, MeasurableSet (A.cube k x (l x)) := fun x ↦
    (A.isCompact_cube k x (l x)).measurableSet
  calc _ ≤ ∑' x : t, ∫⁻ z in A.cube k x (l x) ×ˢ univ, edist z.1 z.2 ∂ρ :=
        tsum_le_tsum fun x ↦ A.ofReal_le_setLIntegral_edist hc f hm k (ht x.property)
          (hl x x.property).1 (hl x x.property).2 (hfull x x.property) (hunb x x.property) hρ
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
    have hPV : ∀ S, posVol V ⇑(-f) S = negVol V f S := posVol_neg V f
    have hNV : ∀ S, negVol V ⇑(-f) S = posVol V f S := negVol_neg V f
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

/-- The Cauchy-Schwarz inequality in the form `(∑ a_i)² ≤ (∑ a_i² / l_i^n) (∑ l_i^n)`. -/
private lemma ofReal_sq_le_tsum_mul_tsum {ι : Type*} {a l : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i, 0 < l i) (hsum : Summable a) {b : ℝ} (hb : 0 ≤ b) (h : b ≤ ∑' i, a i) (n : ℕ) :
    ENNReal.ofReal (b ^ 2) ≤
      (∑' i, ENNReal.ofReal (a i ^ 2 / l i ^ n)) * ∑' i, ENNReal.ofReal (l i ^ n) := by
  have h1 : ENNReal.ofReal b ≤ ∑' i, ENNReal.ofReal (a i) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha hsum]
    exact ENNReal.ofReal_le_ofReal h
  have hln : ∀ i, 0 < l i ^ n := fun i ↦ pow_pos (hl i) n
  have CS := TauCeti.sq_tsum_le_tsum_inv_mul_tsum_mul_sq (fun i ↦ ENNReal.ofReal (a i))
    (fun i ↦ (ENNReal.ofReal (l i ^ n))⁻¹) (fun i ↦ ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    fun i ↦ ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (hln i)).ne'
  have e : ∀ i, (ENNReal.ofReal (l i ^ n))⁻¹ * ENNReal.ofReal (a i) ^ 2 =
      ENNReal.ofReal (a i ^ 2 / l i ^ n) := fun i ↦ by
    rw [ENNReal.ofReal_div_of_pos (hln i), ENNReal.ofReal_pow (ha i), ENNReal.div_eq_inv_mul]
  simp only [inv_inv, e] at CS
  rw [ENNReal.ofReal_pow hb, mul_comm]
  exact (pow_le_pow_left₀ zero_le h1 2).trans CS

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
  have hK₀0 := familyCount_nonneg (n + 1) κ
  refine ⟨cn * c₃ * c₄ * (81 / 100) / (familyCount (n + 1) κ + 1) ^ 2, by positivity, ?_⟩
  intro f hf0
  set m : ℝ := ∫ y, |f y| ∂V with hmdef
  rcases (show 0 ≤ m from integral_nonneg fun _ ↦ abs_nonneg _).eq_or_lt with hm | hm
  · simp [← hm]
  obtain ⟨k, s, l, hsc, hs, hl, hdisj, hfull, hunb, hthr, hsum, hmass⟩ := A.exists_selection f hm
  have : Countable s := hsc.to_subtype
  have hF : 0 < ‖f‖ := norm_pos_of_integral_abs_pos (hmdef ▸ hm)
  have : Nonempty κ := ⟨k⟩
  set K₀ := familyCount (n + 1) κ
  have hK₀ : 0 < K₀ := familyCount_pos (n + 1) κ
  have P3 := h3 f hf0 hm k s l hs hl hdisj hthr
  have P4 := h4 f hm k s l hs hl hdisj hfull hunb
  set a : s → ℝ := fun x ↦ ∫ y in A.cube k x (l x), |f y| ∂V with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have CS : ENNReal.ofReal ((9 / 10 * m / K₀) ^ 2) ≤
      (∑' x : s, ENNReal.ofReal (a x ^ 2 / l x ^ n)) * ∑' x : s, ENNReal.ofReal (l x ^ n) :=
    ofReal_sq_le_tsum_mul_tsum ha0 (fun x ↦ (hl x x.property).1) hsum (by positivity) hmass n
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
