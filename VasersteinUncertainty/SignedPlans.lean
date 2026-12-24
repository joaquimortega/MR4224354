/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Transport

/-!
# Proposition 1: signed transport plans for `p > 1`
-/

public section

open MeasureTheory Set unitInterval
open scoped ENNReal NNReal

namespace VasersteinUncertainty

/-- The plans `ρ_n` of the proof of Proposition 1, for two arbitrary measures: the staircase with
`n` steps between `δ_s` and `δ_t`, averaged over a plan `π(s, t)`. The cost is at most `(2n)^{1-p}`. -/
theorem exists_isSignedCoupling_lintegral_le {μ ν : Measure I} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    ∃ ρ : SignedMeasure (I × I), IsSignedCoupling ρ μ ν ∧
      ∫⁻ z, edist z.1 z.2 ^ p ∂ρ.totalVariation ≤ ENNReal.ofReal ((2 * n : ℝ) ^ (1 - p)) := by
  sorry

/-- **Proposition 1.** For `p > 1` the infimum of `∬ |x - y|^p d|ρ|(x, y)` over all the signed
transport plans between two probability measures of `[0, 1]` is `0`. -/
theorem proposition1 {p : ℝ} (hp : 1 < p) (μ ν : Measure I) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : signedCost p μ ν = 0 := by
  sorry

end VasersteinUncertainty
