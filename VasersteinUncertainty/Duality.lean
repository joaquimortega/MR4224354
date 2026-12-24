/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Transport
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# The Monge–Kantorovich duality

Formula (3) of Carroll, Massaneda and Ortega-Cerdà, on a compact metric space, with the existence
of an optimal plan, and the equality of `W₁` with the infimum over signed transport plans.

For probability measures both the formula (Kantorovich–Rubinstein duality) and the existence of an
optimal plan are in the Tau Ceti library. Here they are extended to two finite measures of the same
mass by normalization, and it is shown that the bound for all `1`-Lipschitz functions forces the two
masses to be equal.

## Implementation notes

* In `vaserstein_eq_iSup` there is no case distinction on the masses: if the supremum is finite,
  `exists_isCoupling_lintegral_edist_le` already gives a transport plan.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The case of two probability measures: an optimal plan exists, and its cost is given by the
Kantorovich–Rubinstein formula. -/
private lemma exists_isCoupling_of_isProbabilityMeasure {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ}
    (h : ∀ g : X → ℝ, LipschitzWith 1 g → ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ c) :
    ∃ ρ : Measure (X × X), IsCoupling ρ μ ν ∧ ∫⁻ z, edist z.1 z.2 ∂ρ ≤ ENNReal.ofReal c := by
  obtain ⟨ρ, hρ⟩ := TauCeti.exists_isOptimalCoupling_edist μ ν
  refine ⟨ρ, ⟨hρ.toIsCoupling.fst_eq, hρ.toIsCoupling.snd_eq⟩, ?_⟩
  rw [hρ.lintegral_eq, ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  exact iSup₂_le fun g hg ↦ ENNReal.ofReal_le_ofReal (h g hg)

/-- The case of two measures of the same positive mass, by normalization. -/
private lemma exists_isCoupling_of_pos {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ} (hm : ν.real univ = μ.real univ) (hpos : 0 < μ.real univ)
    (h : ∀ g : X → ℝ, LipschitzWith 1 g → ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ c) :
    ∃ ρ : Measure (X × X), IsCoupling ρ μ ν ∧ ∫⁻ z, edist z.1 z.2 ∂ρ ≤ ENNReal.ofReal c := by
  set m := μ univ with hmdef
  have hm0 : m ≠ 0 := fun h0 ↦ by simp [measureReal_def, ← hmdef, h0] at hpos
  have hmtop : m ≠ ∞ := measure_ne_top μ univ
  have hνm : ν univ = m :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hmtop).1 hm
  have hprob : ∀ κ : Measure X, κ univ = m → IsProbabilityMeasure (m⁻¹ • κ) := fun κ hκ ↦
    ⟨by rw [smul_apply, hκ, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hmtop]⟩
  have := hprob μ hmdef.symm
  have := hprob ν hνm
  obtain ⟨ρ, hρ, hle⟩ := exists_isCoupling_of_isProbabilityMeasure (μ := m⁻¹ • μ)
    (ν := m⁻¹ • ν) (c := m⁻¹.toReal * c) fun g hg ↦ by
      rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (h g hg) ENNReal.toReal_nonneg
  have hmm : ∀ κ : Measure X, m • m⁻¹ • κ = κ := fun κ ↦ by
    rw [smul_smul, ENNReal.mul_inv_cancel hm0 hmtop, one_smul]
  refine ⟨m • ρ, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, hρ.map_fst, hmm]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, hρ.map_snd, hmm]
  · rw [lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul_right hle m).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (ENNReal.inv_ne_top.2 hm0), ← mul_assoc, ENNReal.mul_inv_cancel hm0 hmtop, one_mul]

/-- An upper bound for all the differences `∫ h dμ - ∫ h dν` with `h` `1`-Lipschitz is an upper
bound for the cost of some transport plan. -/
theorem exists_isCoupling_lintegral_edist_le {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ}
    (h : ∀ g : X → ℝ, LipschitzWith 1 g → ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ c) :
    ∃ ρ : Measure (X × X), IsCoupling ρ μ ν ∧ ∫⁻ z, edist z.1 z.2 ∂ρ ≤ ENNReal.ofReal c := by
  have hconst : ∀ k : ℝ, (μ.real univ - ν.real univ) * k ≤ c := fun k ↦ by
    simpa [sub_mul] using h (fun _ ↦ k) (.weaken (.const k) zero_le_one)
  have hm : ν.real univ = μ.real univ := by
    by_contra hne
    have := hconst ((c + 1) / (μ.real univ - ν.real univ))
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne))] at this
    linarith
  rcases (measureReal_nonneg (μ := μ) (s := univ)).eq_or_lt with h0 | hpos
  · have hμ : μ = 0 :=
      Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h0.symm)
    have hν : ν = 0 :=
      Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 (hm.trans h0.symm))
    exact ⟨0, ⟨by rw [Measure.map_zero, hμ], by rw [Measure.map_zero, hν]⟩, by simp⟩
  · exact exists_isCoupling_of_pos hm hpos h

/-- **The Monge–Kantorovich duality, formula (3)**:
`W₁(μ, ν) = sup |∫ h dμ - ∫ h dν|`, over all the `1`-Lipschitz functions `h`. -/
theorem vaserstein_eq_iSup {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    vaserstein μ ν =
      ⨆ (h : X → ℝ) (_ : LipschitzWith 1 h), ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
  refine le_antisymm ?_ (iSup₂_le fun h hh ↦ ?_)
  · set S := ⨆ (h : X → ℝ) (_ : LipschitzWith 1 h),
      ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν|
    rcases eq_or_ne S ∞ with htop | htop
    · exact htop ▸ le_top
    obtain ⟨ρ, hρ, hle⟩ := exists_isCoupling_lintegral_edist_le (μ := μ) (ν := ν)
      (c := S.toReal) fun g hg ↦ (le_abs_self _).trans <|
        (ENNReal.ofReal_le_iff_le_toReal htop).1 <|
          le_iSup₂ (f := fun (h : X → ℝ) (_ : LipschitzWith 1 h) ↦
            ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν|) g hg
    rw [ENNReal.ofReal_toReal htop] at hle
    exact (iInf₂_le ρ hρ).trans hle
  · rcases abs_cases (∫ x, h x ∂μ - ∫ x, h x ∂ν) with ⟨he, -⟩ | ⟨he, -⟩
    · rw [he]
      exact ofReal_integral_sub_le_vaserstein hh
    · have := ofReal_integral_sub_le_vaserstein (μ := μ) (ν := ν) (h := fun x ↦ -h x)
        (LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_neg_neg]
          exact hh.dist_le_mul x y)
      rw [integral_neg, integral_neg] at this
      rwa [he, neg_sub, ← neg_sub_neg]

/-- The cost of a signed transport plan bounds the distance. -/
theorem vaserstein_le_lintegral_totalVariation {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {ρ : SignedMeasure (X × X)} (hρ : IsSignedCoupling ρ μ ν) :
    vaserstein μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂ρ.totalVariation := by
  set C := ∫⁻ z, edist z.1 z.2 ∂ρ.totalVariation
  rcases eq_or_ne C ∞ with htop | htop
  · exact htop ▸ le_top
  obtain ⟨κ, hκ, hle⟩ := exists_isCoupling_lintegral_edist_le (μ := μ) (ν := ν)
    (c := C.toReal) fun g hg ↦ (ENNReal.ofReal_le_iff_le_toReal htop).1
      (ofReal_integral_sub_le_lintegral_totalVariation hρ hg)
  rw [ENNReal.ofReal_toReal htop] at hle
  exact (iInf₂_le κ hκ).trans hle

/-- The Vaserstein distance does not change if signed transport plans are allowed. -/
theorem vaserstein_eq_signedCost_one {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    vaserstein μ ν = signedCost 1 μ ν := by
  unfold signedCost
  simp_rw [ENNReal.rpow_one]
  refine le_antisymm (le_iInf₂ fun ρ hρ ↦ vaserstein_le_lintegral_totalVariation hρ)
    (le_iInf₂ fun ρ hρ ↦ ?_)
  have : IsFiniteMeasure ρ := ⟨by
    have := congrArg (fun m : Measure X ↦ m univ) hρ.map_fst
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
    rw [this]
    exact measure_lt_top μ univ⟩
  have hs : IsSignedCoupling (ρ.toSignedMeasure - (0 : Measure (X × X)).toSignedMeasure) μ ν :=
    isSignedCoupling_sub (by rw [Measure.map_zero, add_zero, hρ.map_fst])
      (by rw [Measure.map_zero, add_zero, hρ.map_snd])
  refine (iInf₂_le (ρ.toSignedMeasure - (0 : Measure (X × X)).toSignedMeasure) hs).trans
    (lintegral_mono' ?_ le_rfl)
  exact (totalVariation_toSignedMeasure_sub_le ρ 0).trans_eq (add_zero ρ)

end VasersteinUncertainty
