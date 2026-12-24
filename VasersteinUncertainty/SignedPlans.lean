/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Defs

/-!
# Proposition 1: signed transport plans for `p > 1`
-/

public section

open MeasureTheory Set unitInterval
open scoped ENNReal NNReal

namespace VasersteinUncertainty

/-- The positive part of the staircase plan of the proof of Proposition 1 between `δ_s` and `δ_t`,
averaged over a plan `π`: the images of `π` by `(s, t) ↦ (x₀, x₀)` and `(x_j, m_j)`,
`1 ≤ j ≤ n`, where `x_j = s + j (t - s) / n` and `m_j = (x_{j-1} + x_j) / 2`. The first marginal
is `δ_t` and the second one is `δ_s`, as in the paper. -/
theorem exists_isSignedCoupling_lintegral_le {μ ν : Measure I} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : 0 < n) :
    ∃ ρ : SignedMeasure (I × I), IsSignedCoupling ρ μ ν ∧
      ∫⁻ z, edist z.1 z.2 ^ p ∂ρ.totalVariation ≤ ENNReal.ofReal ((2 * n : ℝ) ^ (1 - p)) := by
  sorry

/-- **Proposition 1.** For `p > 1` the infimum of `∬ |x - y|^p d|ρ|(x, y)` over all the signed
transport plans between two probability measures of `[0, 1]` is `0`. -/
theorem proposition1 {p : ℝ} (hp : 1 < p) (μ ν : Measure I) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : signedCost p μ ν = 0 := by
  sorry

end VasersteinUncertainty
