/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Transport

/-!
# Proposition 1: signed transport plans for `p > 1`

For `p > 1` the infimum of `∬ |x - y|^p d|ρ|` over the signed transport plans between two
probability measures of `[0, 1]` is `0` (Proposition 1 of Carroll, Massaneda and Ortega-Cerdà).

The plans of the paper go from `δ_s` to `δ_t` by a staircase with `n` steps, of cost
`(2n)^{1-p}`. They are averaged here with respect to a plan `π(s, t)`, which gives plans between
arbitrary probability measures directly, see item 1.8 of `NOTEBOOK.md`.

## Implementation notes

* `π` is the product `μ ⊗ ν`. The nodes `s + a (t - s) / n` of the staircase are defined for real
  `a` with `Set.projIcc`; `a = j` gives the node `x_j` and `a = j + 1/2` the midpoints.
-/

public section

open MeasureTheory Set unitInterval
open scoped ENNReal NNReal

namespace VasersteinUncertainty

/-- The point `s + a (t - s) / n` of `[0, 1]`, for `z = (s, t)`: a node of the staircase. -/
private noncomputable def node (n : ℕ) (a : ℝ) (z : I × I) : I :=
  projIcc 0 1 zero_le_one ((z.1 : ℝ) + a * ((z.2 : ℝ) - z.1) / n)

private lemma continuous_node (n : ℕ) (a : ℝ) : Continuous (node n a) :=
  continuous_projIcc.comp (by fun_prop)

private lemma coe_node {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (han : a ≤ n) (z : I × I) :
    (node n a z : ℝ) = (z.1 : ℝ) + a * ((z.2 : ℝ) - z.1) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0 : 0 ≤ a / n := div_nonneg ha hn'.le
  have h1 : a / n ≤ 1 := (div_le_one hn').2 han
  have hmem : (z.1 : ℝ) + a * ((z.2 : ℝ) - z.1) / n ∈ Icc (0 : ℝ) 1 := by
    have := convex_Icc (0 : ℝ) 1 z.1.property z.2.property (sub_nonneg.2 h1) h0 (sub_add_cancel _ _)
    convert this using 1
    simp only [smul_eq_mul]
    ring
  rw [node, projIcc_of_mem _ hmem]

private lemma node_zero (n : ℕ) : node n 0 = Prod.fst := by
  funext z
  simp [node]

private lemma node_self {n : ℕ} (hn : 0 < n) : node n n = Prod.snd := by
  funext z
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [node, mul_div_cancel_left₀ _ this]

private lemma edist_node_rpow_le {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : 0 ≤ a) (han : a ≤ n) (hb : 0 ≤ b) (hbn : b ≤ n) (hab : |a - b| = 1 / 2) (z : I × I) :
    edist (node n a z) (node n b z) ^ p ≤ ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
  refine ENNReal.rpow_le_rpow ?_ hp.le
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq, coe_node hn ha han, coe_node hn hb hbn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : |(z.2 : ℝ) - z.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [z.1.property.1, z.1.property.2, z.2.property.1,
      z.2.property.2]
  rw [show (z.1 : ℝ) + a * ((z.2 : ℝ) - z.1) / n - ((z.1 : ℝ) + b * ((z.2 : ℝ) - z.1) / n)
      = (a - b) * ((z.2 : ℝ) - z.1) / n by ring, abs_div, abs_mul, hab, abs_of_pos hn',
    mul_inv, ← one_div, div_eq_mul_inv]
  gcongr
  linarith

/-! ### The staircase plans

For a plan `π(s, t)` the positive part is the image of `π` on the diagonal `(s, s)` plus the images
on the points `(m_{j+1}, x_{j+1})`, and the negative part is the sum of the images on the points
`(m_{j+1}, x_j)`, where `x_j` are the nodes and `m_{j+1}` the midpoints of the staircase. -/

/-- The point `(m_{j+1}, x_{j+1})`. -/
private noncomputable def upStep (n j : ℕ) (z : I × I) : I × I :=
  (node n (j + 1 / 2) z, node n (j + 1) z)

/-- The point `(m_{j+1}, x_j)`. -/
private noncomputable def downStep (n j : ℕ) (z : I × I) : I × I :=
  (node n (j + 1 / 2) z, node n j z)

private lemma measurable_upStep (n j : ℕ) : Measurable (upStep n j) :=
  (continuous_node _ _).measurable.prodMk (continuous_node _ _).measurable

private lemma measurable_downStep (n j : ℕ) : Measurable (downStep n j) :=
  (continuous_node _ _).measurable.prodMk (continuous_node _ _).measurable

/-- The positive part of the staircase plan. -/
private noncomputable def posPlan (n : ℕ) (π : Measure (I × I)) : Measure (I × I) :=
  π.map (fun z ↦ (z.1, z.1)) + ∑ j ∈ Finset.range n, π.map (upStep n j)

/-- The negative part of the staircase plan. -/
private noncomputable def negPlan (n : ℕ) (π : Measure (I × I)) : Measure (I × I) :=
  ∑ j ∈ Finset.range n, π.map (downStep n j)

private instance (n : ℕ) (π : Measure (I × I)) [IsFiniteMeasure π] :
    IsFiniteMeasure (posPlan n π) := by
  unfold posPlan; infer_instance

private instance (n : ℕ) (π : Measure (I × I)) [IsFiniteMeasure π] :
    IsFiniteMeasure (negPlan n π) := by
  unfold negPlan; infer_instance

private lemma map_sum_map {g : I × I → I} (hg : Measurable g) (π : Measure (I × I)) (n : ℕ)
    {T : ℕ → I × I → I × I} (hT : ∀ j, Measurable (T j)) :
    (∑ j ∈ Finset.range n, π.map (T j)).map g = ∑ j ∈ Finset.range n, π.map (g ∘ T j) := by
  rw [Measure.map_finset_sum hg.aemeasurable]
  exact Finset.sum_congr rfl fun j _ ↦ Measure.map_map hg (hT j)

/-- The first marginals of `P = posPlan` and `N = negPlan` satisfy `P₁ = π₁ + N₁`. -/
private lemma map_fst_posPlan (n : ℕ) (π : Measure (I × I)) :
    (posPlan n π).map Prod.fst = π.map Prod.fst + (negPlan n π).map Prod.fst := by
  have hD : Measurable fun z : I × I ↦ (z.1, z.1) := measurable_fst.prodMk measurable_fst
  rw [posPlan, negPlan, Measure.map_add _ _ measurable_fst,
    map_sum_map measurable_fst π n (measurable_upStep n),
    map_sum_map measurable_fst π n (measurable_downStep n), Measure.map_map measurable_fst hD]
  rfl

/-- The second marginals of `P = posPlan` and `N = negPlan` satisfy `P₂ = π₂ + N₂`: the sum over
the nodes telescopes. -/
private lemma map_snd_posPlan {n : ℕ} (hn : 0 < n) (π : Measure (I × I)) :
    (posPlan n π).map Prod.snd = π.map Prod.snd + (negPlan n π).map Prod.snd := by
  have hD : Measurable fun z : I × I ↦ (z.1, z.1) := measurable_fst.prodMk measurable_fst
  rw [posPlan, negPlan, Measure.map_add _ _ measurable_snd,
    map_sum_map measurable_snd π n (measurable_upStep n),
    map_sum_map measurable_snd π n (measurable_downStep n), Measure.map_map measurable_snd hD]
  have e0 : π.map (Prod.snd ∘ fun z : I × I ↦ (z.1, z.1)) = π.map (node n (0 : ℕ)) := by
    rw [Nat.cast_zero, node_zero]; rfl
  have eU : ∀ j : ℕ, π.map (Prod.snd ∘ upStep n j) = π.map (node n (j + 1 : ℕ)) := fun j ↦ by
    rw [Nat.cast_add_one]; rfl
  have eL : ∀ j : ℕ, π.map (Prod.snd ∘ downStep n j) = π.map (node n j) := fun _ ↦ rfl
  have en : π.map (node n n) = π.map Prod.snd := by rw [node_self hn]
  simp only [e0, eU, eL]
  rw [add_comm, ← Finset.sum_range_succ' (fun j : ℕ ↦ π.map (node n j)),
    Finset.sum_range_succ, en, add_comm]

/-- The cost of the `n` images of a probability measure by maps which move the two coordinates to
points at distance at most `1 / (2n)`. -/
private lemma lintegral_sum_map_le (π : Measure (I × I)) [IsProbabilityMeasure π] {p : ℝ} {n : ℕ}
    {T : ℕ → I × I → I × I} (hT : ∀ j, Measurable (T j))
    (h : ∀ j < n, ∀ z, edist (T j z).1 (T j z).2 ^ p ≤ ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p)) :
    ∫⁻ z, edist z.1 z.2 ^ p ∂(∑ j ∈ Finset.range n, π.map (T j))
      ≤ n * ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p) := by
  rw [lintegral_finsetSum_measure]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p))
    fun j hj ↦ ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
  rw [lintegral_map (measurable_edist.pow_const p) (hT j)]
  refine (lintegral_mono (h j (Finset.mem_range.1 hj))).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The total cost of the staircase plan is at most `(2n)^{1-p}`: the diagonal costs nothing and
each of the other `2n` pieces costs at most `(2n)^{-p}`. -/
private lemma lintegral_posPlan_add_negPlan_le (π : Measure (I × I)) [IsProbabilityMeasure π]
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    ∫⁻ z, edist z.1 z.2 ^ p ∂(posPlan n π + negPlan n π)
      ≤ ENNReal.ofReal ((2 * n : ℝ) ^ (1 - p)) := by
  have hD : Measurable fun z : I × I ↦ (z.1, z.1) := measurable_fst.prodMk measurable_fst
  have hdiag : ∫⁻ z, edist z.1 z.2 ^ p ∂π.map (fun z ↦ (z.1, z.1)) = 0 := by
    rw [lintegral_map (measurable_edist.pow_const p) hD]
    simp [ENNReal.zero_rpow_of_pos hp]
  have hnode : ∀ j < n, (0 : ℝ) ≤ j + 1 / 2 ∧ (j : ℝ) + 1 / 2 ≤ n ∧ (j : ℝ) + 1 ≤ n := by
    intro j hj
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    exact ⟨by positivity, by linarith, this⟩
  have hsumU := lintegral_sum_map_le π (p := p) (n := n) (measurable_upStep n) fun j hj z ↦ by
    obtain ⟨a, b, c⟩ := hnode j hj
    refine edist_node_rpow_le hp hn a b (by positivity) c ?_ z
    rw [show (j : ℝ) + 1 / 2 - (j + 1) = -(1 / 2) by ring, abs_neg,
      abs_of_nonneg (by norm_num)]
  have hsumL := lintegral_sum_map_le π (p := p) (n := n) (measurable_downStep n) fun j hj z ↦ by
    obtain ⟨a, b, c⟩ := hnode j hj
    refine edist_node_rpow_le hp hn a b (by positivity) (by linarith) ?_ z
    rw [add_sub_cancel_left, abs_of_nonneg (by norm_num)]
  rw [lintegral_add_measure, posPlan, negPlan, lintegral_add_measure, hdiag, zero_add]
  refine (add_le_add hsumU hsumL).trans_eq ?_
  have h2n : (0 : ℝ) < 2 * n := mul_pos two_pos (Nat.cast_pos.2 hn)
  rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * n = ENNReal.ofReal (2 * n) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul h2n.le, Real.rpow_sub h2n, Real.rpow_one, Real.inv_rpow h2n.le,
    div_eq_mul_inv]

/-- The plans `ρ_n` of the proof of Proposition 1, for two arbitrary measures: the staircase with
`n` steps between `δ_s` and `δ_t`, averaged over a plan `π(s, t)`. The cost is at most
`(2n)^{1-p}`. -/
theorem exists_isSignedCoupling_lintegral_le {μ ν : Measure I} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    ∃ ρ : SignedMeasure (I × I), IsSignedCoupling ρ μ ν ∧
      ∫⁻ z, edist z.1 z.2 ^ p ∂ρ.totalVariation ≤ ENNReal.ofReal ((2 * n : ℝ) ^ (1 - p)) := by
  set π := μ.prod ν with hπ
  have hfst : π.map Prod.fst = μ := by rw [hπ, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : π.map Prod.snd = ν := by rw [hπ, Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨(posPlan n π).toSignedMeasure - (negPlan n π).toSignedMeasure,
    isSignedCoupling_sub (hfst ▸ map_fst_posPlan n π) (hsnd ▸ map_snd_posPlan hn π), ?_⟩
  exact (lintegral_mono' (totalVariation_toSignedMeasure_sub_le _ _) le_rfl).trans
    (lintegral_posPlan_add_negPlan_le π hp hn)

/-- **Proposition 1.** For `p > 1` the infimum of `∬ |x - y|^p d|ρ|(x, y)` over all the signed
transport plans between two probability measures of `[0, 1]` is `0`. -/
theorem proposition1 {p : ℝ} (hp : 1 < p) (μ ν : Measure I) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : signedCost p μ ν = 0 := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * n : ℝ) ^ (1 - p)))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero, ← neg_sub p 1]
    exact ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (sub_pos.2 hp)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  refine le_antisymm (ge_of_tendsto ht ?_) zero_le
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  obtain ⟨ρ, hρ, hle⟩ := exists_isSignedCoupling_lintegral_le (μ := μ) (ν := ν)
    (zero_lt_one.trans hp) hn
  exact (iInf₂_le ρ hρ).trans hle

end VasersteinUncertainty
