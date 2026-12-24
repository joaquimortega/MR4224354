/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Transport

/-!
# Proposition 1: signed transport plans for `p > 1`

## Implementation notes

* The plan `π(s, t)` is the product `μ ⊗ ν`. The nodes `s + a (t - s) / n` of the staircase are
  defined for real `a` with `Set.projIcc`; `a = j` gives `x_j` and `a = j + 1/2` the midpoints.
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
  have hm : ∀ a, Measurable (node n a) := fun a ↦ (continuous_node n a).measurable
  set D : I × I → I × I := fun z ↦ (z.1, z.1) with hD
  set U : ℕ → I × I → I × I := fun j z ↦ (node n (j + 1 / 2) z, node n (j + 1) z)
  set L : ℕ → I × I → I × I := fun j z ↦ (node n (j + 1 / 2) z, node n j z)
  have hDm : Measurable D := measurable_fst.prodMk measurable_fst
  have hUm : ∀ j, Measurable (U j) := fun j ↦ (hm _).prodMk (hm _)
  have hLm : ∀ j, Measurable (L j) := fun j ↦ (hm _).prodMk (hm _)
  set P : Measure (I × I) := π.map D + ∑ j ∈ Finset.range n, π.map (U j) with hP
  set N : Measure (I × I) := ∑ j ∈ Finset.range n, π.map (L j) with hN
  have hmap : ∀ (g : I × I → I), Measurable g → ∀ T : ℕ → I × I → I × I, (∀ j, Measurable (T j)) →
      (∑ j ∈ Finset.range n, π.map (T j)).map g = ∑ j ∈ Finset.range n, π.map (g ∘ T j) := by
    intro g hg T hT
    rw [← Measure.mapₗ_apply_of_measurable hg, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.mapₗ_apply_of_measurable hg, Measure.map_map hg (hT j)]
  have h₁ : P.map Prod.fst = μ + N.map Prod.fst := by
    rw [hP, hN, Measure.map_add _ _ measurable_fst, hmap _ measurable_fst U hUm,
      hmap _ measurable_fst L hLm, Measure.map_map measurable_fst hDm]
    exact congrArg (· + _) hfst
  have h₂ : P.map Prod.snd = ν + N.map Prod.snd := by
    rw [hP, hN, Measure.map_add _ _ measurable_snd, hmap _ measurable_snd U hUm,
      hmap _ measurable_snd L hLm, Measure.map_map measurable_snd hDm]
    have e0 : π.map (Prod.snd ∘ D) = π.map (node n (0 : ℕ)) := by
      rw [Nat.cast_zero, node_zero]; rfl
    have eU : ∀ j : ℕ, π.map (Prod.snd ∘ U j) = π.map (node n (j + 1 : ℕ)) := fun j ↦ by
      rw [Nat.cast_add_one]; rfl
    have eL : ∀ j : ℕ, π.map (Prod.snd ∘ L j) = π.map (node n j) := fun j ↦ rfl
    have en : π.map (node n n) = ν := by rw [node_self hn, hsnd]
    simp only [e0, eU, eL]
    rw [add_comm, ← Finset.sum_range_succ' (fun j : ℕ ↦ π.map (node n j)),
      Finset.sum_range_succ, en, add_comm]
  refine ⟨P.toSignedMeasure - N.toSignedMeasure, isSignedCoupling_sub h₁ h₂, ?_⟩
  refine (lintegral_mono' (totalVariation_toSignedMeasure_sub_le P N) le_rfl).trans ?_
  have hc : Measurable fun z : I × I ↦ edist z.1 z.2 ^ p := measurable_edist.pow_const p
  have hdiag : ∫⁻ z, edist z.1 z.2 ^ p ∂π.map D = 0 := by
    rw [lintegral_map hc hDm]
    simp [hD, ENNReal.zero_rpow_of_pos hp]
  have hbound : ∀ T : I × I → I × I, Measurable T →
      (∀ z, edist (T z).1 (T z).2 ^ p ≤ ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p)) →
      ∫⁻ z, edist z.1 z.2 ^ p ∂π.map T ≤ ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p) := by
    intro T hT h
    rw [lintegral_map hc hT]
    refine (lintegral_mono h).trans_eq ?_
    rw [lintegral_const, hπ, measure_univ, mul_one]
  have hsum : ∀ T : ℕ → I × I → I × I, (∀ j, Measurable (T j)) →
      (∀ j < n, ∀ z, edist (T j z).1 (T j z).2 ^ p ≤ ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p)) →
      ∫⁻ z, edist z.1 z.2 ^ p ∂(∑ j ∈ Finset.range n, π.map (T j))
        ≤ n * ENNReal.ofReal ((2 * n : ℝ)⁻¹ ^ p) := by
    intro T hT h
    rw [lintegral_finsetSum_measure]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj ↦
      hbound (T j) (hT j) (h j (Finset.mem_range.1 hj))).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
  have hnode : ∀ j < n, (0 : ℝ) ≤ j + 1 / 2 ∧ (j : ℝ) + 1 / 2 ≤ n ∧ (j : ℝ) + 1 ≤ n := by
    intro j hj
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    exact ⟨by positivity, by linarith, this⟩
  have hsumU := hsum U hUm fun j hj z ↦ by
    obtain ⟨a, b, c⟩ := hnode j hj
    refine edist_node_rpow_le hp hn a b (by positivity) c ?_ z
    rw [show (j : ℝ) + 1 / 2 - (j + 1) = -(1 / 2) by ring, abs_neg,
      abs_of_nonneg (by norm_num)]
  have hsumL := hsum L hLm fun j hj z ↦ by
    obtain ⟨a, b, c⟩ := hnode j hj
    refine edist_node_rpow_le hp hn a b (by positivity) (by linarith) ?_ z
    rw [add_sub_cancel_left, abs_of_nonneg (by norm_num)]
  rw [lintegral_add_measure, hP, lintegral_add_measure, hdiag, zero_add]
  refine (add_le_add hsumU hsumL).trans_eq ?_
  have h2n : (0 : ℝ) < 2 * n := mul_pos two_pos (Nat.cast_pos.2 hn)
  rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * n = ENNReal.ofReal (2 * n) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul h2n.le, Real.rpow_sub h2n, Real.rpow_one, Real.inv_rpow h2n.le,
    div_eq_mul_inv]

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
