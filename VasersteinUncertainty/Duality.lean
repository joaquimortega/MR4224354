/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Transport

/-!
# The Monge–Kantorovich duality

Formula (3) of the paper on a compact metric space, with the existence of an optimal plan, and the
equality of `W₁` with the infimum over signed transport plans. The proof uses the theorems of
Hahn–Banach and Riesz–Markov.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- An upper bound for all the differences `∫ h dμ - ∫ h dν` with `h` `1`-Lipschitz is an upper
bound for the cost of some transport plan. -/
theorem exists_isCoupling_lintegral_edist_le {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ univ = ν univ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g : X → ℝ, LipschitzWith 1 g → ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ c) :
    ∃ ρ : Measure (X × X), IsCoupling ρ μ ν ∧ ∫⁻ z, edist z.1 z.2 ∂ρ ≤ ENNReal.ofReal c := by
  sorry

/-- **The Monge–Kantorovich duality, formula (3)**:
`W₁(μ, ν) = sup |∫ h dμ - ∫ h dν|`, over all the `1`-Lipschitz functions `h`. -/
theorem vaserstein_eq_iSup {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ univ = ν univ) :
    vaserstein μ ν =
      ⨆ (h : X → ℝ) (_ : LipschitzWith 1 h), ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
  sorry

/-- The Vaserstein distance does not change if signed transport plans are allowed. -/
theorem vaserstein_eq_signedCost_one {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ univ = ν univ) : vaserstein μ ν = signedCost 1 μ ν := by
  sorry

/-- The cost of a signed transport plan bounds the distance. -/
theorem vaserstein_le_lintegral_totalVariation {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ univ = ν univ) {ρ : SignedMeasure (X × X)}
    (hρ : IsSignedCoupling ρ μ ν) :
    vaserstein μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂ρ.totalVariation := by
  sorry

end VasersteinUncertainty
