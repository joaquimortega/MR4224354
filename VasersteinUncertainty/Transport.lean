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
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h.map_snd
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h.map_fst

/-- The distance is symmetric. -/
theorem vaserstein_comm [PseudoEMetricSpace X] (μ ν : Measure X) :
    vaserstein μ ν = vaserstein ν μ := by
  have key : ∀ μ ν : Measure X, vaserstein μ ν ≤ vaserstein ν μ := fun μ ν ↦ by
    refine le_iInf₂ fun ρ hρ ↦ (iInf₂_le (ρ.map Prod.swap) hρ.swap).trans_eq ?_
    rw [show (Prod.swap : X × X → X × X) = MeasurableEquiv.prodComm from rfl, lintegral_map_equiv]
    exact lintegral_congr fun z ↦ edist_comm _ _
  exact le_antisymm (key μ ν) (key ν μ)

/-- The distance is homogeneous. With `c = 2/‖f‖₁` this is the remark on measures that are not
probability measures at the beginning of the proof of Theorem 1. -/
theorem vaserstein_smul [PseudoEMetricSpace X] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (μ ν : Measure X) : vaserstein (c • μ) (c • ν) = c * vaserstein μ ν := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul, zero_smul, zero_mul]
    refine le_antisymm ?_ zero_le
    refine (iInf₂_le (0 : Measure (X × X))
      ⟨Measure.map_zero _, Measure.map_zero _⟩).trans_eq ?_
    exact lintegral_zero_measure _
  have key : ∀ d : ℝ≥0∞, d ≠ 0 → d ≠ ∞ → ∀ μ ν : Measure X,
      vaserstein (d • μ) (d • ν) ≤ d * vaserstein μ ν := by
    intro d hd0 hd μ ν
    conv_rhs => rw [vaserstein, ENNReal.mul_iInf_of_ne hd0 hd]
    refine le_iInf fun ρ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hd0 hd]
    refine le_iInf fun hρ ↦ ?_
    refine (iInf₂_le (d • ρ) ⟨by
        rw [Measure.map_smul, hρ.map_fst]; exact measurable_fst.aemeasurable,
      by
        rw [Measure.map_smul, hρ.map_snd]; exact measurable_snd.aemeasurable⟩).trans_eq ?_
    exact lintegral_smul_measure _ _
  refine le_antisymm (key c hc0 hc μ ν) ?_
  have h := key c⁻¹ (ENNReal.inv_ne_zero.2 hc) (ENNReal.inv_ne_top.2 hc0) (c • μ) (c • ν)
  simp only [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul] at h
  calc c * vaserstein μ ν ≤ c * (c⁻¹ * vaserstein (c • μ) (c • ν)) := by gcongr
    _ = vaserstein (c • μ) (c • ν) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

/-- `f⁺ dV` and `f⁻ dV` have the same mass if `f` has zero mean. -/
theorem posMeasure_univ_eq_negMeasure_univ {V : Measure X} {f : X → ℝ} (hf : Integrable f V)
    (h : ∫ x, f x ∂V = 0) : posMeasure V f univ = negMeasure V f univ := by
  have : IsFiniteMeasure (posMeasure V f) :=
    isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral
  have : IsFiniteMeasure (negMeasure V f) :=
    isFiniteMeasure_withDensity_ofReal hf.neg.hasFiniteIntegral
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, sub_eq_zero] at h
  simpa only [posMeasure, negMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h

/-- The mass of `f⁺ dV` is `‖f‖₁ / 2` if `f` has zero mean. -/
theorem posMeasure_univ_of_integral_eq_zero {V : Measure X} {f : X → ℝ} (hf : Integrable f V)
    (h : ∫ x, f x ∂V = 0) : posMeasure V f univ = ENNReal.ofReal ((∫ x, |f x| ∂V) / 2) := by
  have : IsFiniteMeasure (posMeasure V f) :=
    isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral
  have heq := posMeasure_univ_eq_negMeasure_univ hf h
  have habs : ∫⁻ x, ENNReal.ofReal |f x| ∂V = posMeasure V f univ + negMeasure V f univ := by
    simp only [posMeasure, negMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← lintegral_add_left' hf.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rcases le_total 0 (f x) with hx | hx
    · rw [abs_of_nonneg hx, ENNReal.ofReal_of_nonpos (neg_nonpos.2 hx), add_zero]
    · rw [abs_of_nonpos hx, ENNReal.ofReal_of_nonpos hx, zero_add]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ abs_nonneg (f x))
    hf.abs.aestronglyMeasurable, habs, ← heq, ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), add_self_div_two, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `f⁺ dV` is a finite measure. -/
theorem isFiniteMeasure_posMeasure {V : Measure X} {f : X → ℝ} (hf : Integrable f V) :
    IsFiniteMeasure (posMeasure V f) := by
  exact isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral

/-- `f⁻ dV` is a finite measure. -/
theorem isFiniteMeasure_negMeasure {V : Measure X} {f : X → ℝ} (hf : Integrable f V) :
    IsFiniteMeasure (negMeasure V f) := by
  exact isFiniteMeasure_withDensity_ofReal hf.neg.hasFiniteIntegral

/-- The marginals of a difference `P - N` of two positive measures. -/
theorem isSignedCoupling_sub {P N : Measure (X × X)} [IsFiniteMeasure P] [IsFiniteMeasure N]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h₁ : P.map Prod.fst = μ + N.map Prod.fst) (h₂ : P.map Prod.snd = ν + N.map Prod.snd) :
    IsSignedCoupling (P.toSignedMeasure - N.toSignedMeasure) μ ν := by
  have key : ∀ (g : X × X → X), Measurable g → ∀ κ : Measure X, [IsFiniteMeasure κ] →
      P.map g = κ + N.map g →
      (P.toSignedMeasure - N.toSignedMeasure).map g = κ.toSignedMeasure := by
    intro g hg κ _ h
    ext s hs
    have := congrArg (fun m : Measure X ↦ m.real s) h
    rw [measureReal_add_apply, map_measureReal_apply hg hs, map_measureReal_apply hg hs] at this
    rw [VectorMeasure.map_apply _ hg hs, sub_apply,
      Measure.toSignedMeasure_apply_measurable (hg hs),
      Measure.toSignedMeasure_apply_measurable (hg hs),
      Measure.toSignedMeasure_apply_measurable hs]
    linarith
  exact ⟨key _ measurable_fst μ h₁, key _ measurable_snd ν h₂⟩

/-- The total variation of a difference `P - N` of two positive measures is at most `P + N`. -/
theorem totalVariation_toSignedMeasure_sub_le {Y : Type*} [MeasurableSpace Y] (P N : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure N] :
    (P.toSignedMeasure - N.toSignedMeasure).totalVariation ≤ P + N := by
  set ρ := P.toSignedMeasure - N.toSignedMeasure with hρ
  obtain ⟨i, hi, hpos, hneg, hP, hN⟩ := ρ.toJordanDecomposition_spec
  have hval : ∀ s, MeasurableSet s → ρ s = P.real s - N.real s := fun s hs ↦ by
    rw [hρ, sub_apply, Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable hs]
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have h1 : ρ.toJordanDecomposition.posPart A ≤ P (i ∩ A) := by
    rw [hP, SignedMeasure.toMeasureOfZeroLE_apply _ hpos hi hA,
      ← ENNReal.ofReal_toReal (measure_ne_top P (i ∩ A))]
    rw [ENNReal.coe_nnreal_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    change ρ (i ∩ A) ≤ P.real (i ∩ A)
    rw [hval _ (hi.inter hA)]
    exact sub_le_self _ measureReal_nonneg
  have h2 : ρ.toJordanDecomposition.negPart A ≤ N (iᶜ ∩ A) := by
    rw [hN, SignedMeasure.toMeasureOfLEZero_apply _ hneg hi.compl hA,
      ← ENNReal.ofReal_toReal (measure_ne_top N (iᶜ ∩ A))]
    rw [ENNReal.coe_nnreal_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    change -ρ (iᶜ ∩ A) ≤ N.real (iᶜ ∩ A)
    rw [hval _ (hi.compl.inter hA), neg_sub]
    exact sub_le_self _ measureReal_nonneg
  rw [SignedMeasure.totalVariation, add_apply, add_apply]
  exact add_le_add (h1.trans (measure_mono inter_subset_right))
    (h2.trans (measure_mono inter_subset_right))

/-- The integral against `f⁺ dV - f⁻ dV`. -/
theorem integral_posMeasure_sub_integral_negMeasure {V : Measure X} {f h : X → ℝ}
    (hf : AEStronglyMeasurable f V) (hfh : Integrable (fun x ↦ h x * f x) V) :
    ∫ x, h x ∂posMeasure V f - ∫ x, h x ∂negMeasure V f = ∫ x, h x * f x ∂V := by
  have key : ∀ g : X → ℝ, AEStronglyMeasurable g V → Integrable (fun x ↦ h x * g x) V →
      ∫ x, h x ∂posMeasure V g = ∫ x, max (g x) 0 * h x ∂V ∧
        Integrable (fun x ↦ max (g x) 0 * h x) V := by
    intro g hg hgh
    constructor
    · rw [posMeasure, integral_withDensity_eq_integral_toReal_smul₀
        hg.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    · have hs : MeasurableSet {x | 0 < hg.mk g x} :=
        measurableSet_lt measurable_const hg.stronglyMeasurable_mk.measurable
      refine (hgh.indicator hs).congr (hg.ae_eq_mk.mono fun x hx ↦ ?_)
      dsimp only
      rcases lt_or_ge 0 (g x) with h0 | h0
      · rw [indicator_of_mem (show x ∈ {x | 0 < hg.mk g x} by simpa [← hx]), max_eq_left h0.le,
          mul_comm]
      · rw [indicator_of_notMem (show x ∉ {x | 0 < hg.mk g x} by simpa [← hx]),
          max_eq_right h0, zero_mul]
  obtain ⟨h1, i1⟩ := key f hf hfh
  obtain ⟨h2, i2⟩ := key (fun x ↦ -f x) hf.neg
    (hfh.neg.congr (.of_forall fun x ↦ (mul_neg (h x) (f x)).symm))
  rw [show negMeasure V f = posMeasure V (fun x ↦ -f x) from rfl, h1, h2, ← integral_sub i1 i2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]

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
  set P := ρ.toJordanDecomposition.posPart
  set N := ρ.toJordanDecomposition.negPart
  have hPN : P.toSignedMeasure - N.toSignedMeasure = ρ :=
    ρ.toSignedMeasure_toJordanDecomposition
  have hmarg : ∀ (g : X × X → X), Measurable g → ∀ κ : Measure X, [IsFiniteMeasure κ] →
      ρ.map g = κ.toSignedMeasure → P.map g = κ + N.map g := by
    intro g hg κ _ hκ
    ext s hs
    have := congrArg (fun m : SignedMeasure X ↦ m s) hκ
    simp only [← hPN, VectorMeasure.map_apply _ hg hs, sub_apply,
      Measure.toSignedMeasure_apply_measurable (hg hs),
      Measure.toSignedMeasure_apply_measurable hs, sub_eq_iff_eq_add] at this
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    change (P.map g).real s = (κ + N.map g).real s
    rwa [measureReal_add_apply, map_measureReal_apply hg hs, map_measureReal_apply hg hs]
  have hcont := hh.continuous
  have hint : ∀ {Y : Type _} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
      [OpensMeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m] (u : Y → ℝ), Continuous u →
      Integrable u m := fun m _ u hu ↦
    hu.integrable_of_hasCompactSupport (.of_compactSpace u)
  have hsplit : ∀ (g : X × X → X), Continuous g → ∀ κ : Measure X, [IsFiniteMeasure κ] →
      P.map g = κ + N.map g → ∫ x, h x ∂κ = ∫ z, h (g z) ∂P - ∫ z, h (g z) ∂N := by
    intro g hg κ _ hκ
    have := congrArg (fun m : Measure X ↦ ∫ x, h x ∂m) hκ
    rw [integral_add_measure (hint _ h hcont) (hint _ h hcont),
      integral_map hg.aemeasurable hcont.aestronglyMeasurable,
      integral_map hg.aemeasurable hcont.aestronglyMeasurable] at this
    rw [this, add_sub_cancel_right]
  rw [hsplit _ continuous_fst μ (hmarg _ measurable_fst μ hρ.map_fst),
    hsplit _ continuous_snd ν (hmarg _ measurable_snd ν hρ.map_snd)]
  set u : X × X → ℝ := fun z ↦ h z.1 - h z.2
  have hucont : Continuous u := (hcont.comp continuous_fst).sub (hcont.comp continuous_snd)
  have hsub : ∀ m : Measure (X × X), [IsFiniteMeasure m] →
      ∫ z, h z.1 ∂m - ∫ z, h z.2 ∂m = ∫ z, u z ∂m := fun m _ ↦
    (integral_sub (hint m _ (hcont.comp continuous_fst))
      (hint m _ (hcont.comp continuous_snd))).symm
  have hle : ∀ z : X × X, ENNReal.ofReal ‖u z‖ ≤ edist z.1 z.2 := fun z ↦ by
    have := hh z.1 z.2
    rwa [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at this
  have hkey : ∫ z, h z.1 ∂P - ∫ z, h z.1 ∂N - (∫ z, h z.2 ∂P - ∫ z, h z.2 ∂N)
      ≤ ∫ z, ‖u z‖ ∂(P + N) := by
    rw [sub_sub_sub_comm, hsub P, hsub N,
      integral_add_measure (hint P _ hucont.norm) (hint N _ hucont.norm)]
    refine (Real.le_norm_self _).trans ((norm_sub_le _ _).trans ?_)
    exact add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
  refine (ENNReal.ofReal_le_ofReal hkey).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint _ _ hucont.norm)
    (.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_mono hle

end WeakDuality

end VasersteinUncertainty
