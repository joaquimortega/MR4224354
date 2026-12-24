/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Defs

/-!
# Elementary properties of the Vaserstein distance

The easy half of the Monge–Kantorovich duality (3), also for signed transport plans, and the
measures `f⁺ dV`, `f⁻ dV`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

section Basic

variable {X : Type*} [MeasurableSpace X]

/-- The swapped plan is a plan between `ν` and `μ`. -/
theorem IsCoupling.swap {ρ : Measure (X × X)} {μ ν : Measure X} (h : IsCoupling ρ μ ν) :
    IsCoupling (ρ.map Prod.swap) ν μ := by
  sorry

/-- The distance is symmetric. -/
theorem vaserstein_comm [PseudoEMetricSpace X] (μ ν : Measure X) :
    vaserstein μ ν = vaserstein ν μ := by
  sorry

/-- The distance is homogeneous. With `c = 2/‖f‖₁` this is the remark on measures that are not
probability measures at the beginning of the proof of Theorem 1. -/
theorem vaserstein_smul [PseudoEMetricSpace X] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (μ ν : Measure X) : vaserstein (c • μ) (c • ν) = c * vaserstein μ ν := by
  sorry

/-- `f⁺ dV` and `f⁻ dV` have the same mass if `f` has zero mean. -/
theorem posMeasure_univ_eq_negMeasure_univ {V : Measure X} {f : X → ℝ} (hf : Integrable f V)
    (h : ∫ x, f x ∂V = 0) : posMeasure V f univ = negMeasure V f univ := by
  sorry

/-- The mass of `f⁺ dV` is `‖f‖₁ / 2` if `f` has zero mean. -/
theorem posMeasure_univ_of_integral_eq_zero {V : Measure X} {f : X → ℝ} (hf : Integrable f V)
    (h : ∫ x, f x ∂V = 0) : posMeasure V f univ = ENNReal.ofReal ((∫ x, |f x| ∂V) / 2) := by
  sorry

/-- `f⁺ dV` is a finite measure. -/
theorem isFiniteMeasure_posMeasure {V : Measure X} {f : X → ℝ} (hf : Integrable f V) :
    IsFiniteMeasure (posMeasure V f) := by
  sorry

/-- `f⁻ dV` is a finite measure. -/
theorem isFiniteMeasure_negMeasure {V : Measure X} {f : X → ℝ} (hf : Integrable f V) :
    IsFiniteMeasure (negMeasure V f) := by
  sorry

/-- The marginals of a difference `P - N` of two positive measures. -/
theorem isSignedCoupling_sub {P N : Measure (X × X)} [IsFiniteMeasure P] [IsFiniteMeasure N]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h₁ : P.map Prod.fst = μ + N.map Prod.fst) (h₂ : P.map Prod.snd = ν + N.map Prod.snd) :
    IsSignedCoupling (P.toSignedMeasure - N.toSignedMeasure) μ ν := by
  sorry

/-- The total variation of a difference `P - N` of two positive measures is at most `P + N`. -/
theorem totalVariation_toSignedMeasure_sub_le {Y : Type*} [MeasurableSpace Y] (P N : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure N] :
    (P.toSignedMeasure - N.toSignedMeasure).totalVariation ≤ P + N := by
  sorry

/-- The integral against `f⁺ dV - f⁻ dV`. -/
theorem integral_posMeasure_sub_integral_negMeasure {V : Measure X} {f h : X → ℝ}
    (hf : AEStronglyMeasurable f V) (hfh : Integrable (fun x ↦ h x * f x) V) :
    ∫ x, h x ∂posMeasure V f - ∫ x, h x ∂negMeasure V f = ∫ x, h x * f x ∂V := by
  sorry

end Basic

section WeakDuality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The easy half of (3): `∫ h dμ - ∫ h dν ≤ W₁(μ, ν)` if `h` is `1`-Lipschitz. -/
theorem ofReal_integral_sub_le_vaserstein {μ ν : Measure X} {h : X → ℝ}
    (hh : LipschitzWith 1 h) :
    ENNReal.ofReal (∫ x, h x ∂μ - ∫ x, h x ∂ν) ≤ vaserstein μ ν := by
  refine le_iInf₂ fun ρ hρ ↦ ?_
  by_cases hfin : ∫⁻ z, edist z.1 z.2 ∂ρ = ∞
  · simp [hfin]
  have hm : Measurable h := hh.continuous.measurable
  have h1 : ∫ x, h x ∂μ = ∫ z, h z.1 ∂ρ := by
    rw [← hρ.map_fst, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  have h2 : ∫ x, h x ∂ν = ∫ z, h z.2 ∂ρ := by
    rw [← hρ.map_snd, integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  have hle : ∀ z : X × X, ENNReal.ofReal ‖h z.1 - h z.2‖ ≤ edist z.1 z.2 := fun z ↦ by
    have := hh z.1 z.2
    rwa [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at this
  have hd : Integrable (fun z : X × X ↦ h z.1 - h z.2) ρ := by
    refine ⟨((hm.comp measurable_fst).sub (hm.comp measurable_snd)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact (lintegral_mono hle).trans_lt (lt_top_iff_ne_top.2 hfin)
  rw [h1, h2]
  by_cases hi : Integrable (fun z : X × X ↦ h z.2) ρ
  · have hi1 : Integrable (fun z : X × X ↦ h z.1) ρ :=
      (hd.add hi).congr (.of_forall fun z ↦ by simp)
    rw [← integral_sub hi1 hi]
    refine (ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans
      (norm_integral_le_integral_norm _))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hd.norm (.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_mono hle
  · have hi1 : ¬Integrable (fun z : X × X ↦ h z.1) ρ := fun hi1 ↦
      hi ((hi1.sub hd).congr (.of_forall fun z ↦ by simp))
    simp [integral_undef hi, integral_undef hi1]

/-- The same for signed transport plans, as in the proof of Theorem 3:
`∫ h dμ - ∫ h dν ≤ ∬ d(x, y) d|ρ|(x, y)`. -/
theorem ofReal_integral_sub_le_lintegral_totalVariation [CompactSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ρ : SignedMeasure (X × X)}
    (hρ : IsSignedCoupling ρ μ ν) {h : X → ℝ} (hh : LipschitzWith 1 h) :
    ENNReal.ofReal (∫ x, h x ∂μ - ∫ x, h x ∂ν) ≤ ∫⁻ z, edist z.1 z.2 ∂ρ.totalVariation := by
  sorry

end WeakDuality

end VasersteinUncertainty
