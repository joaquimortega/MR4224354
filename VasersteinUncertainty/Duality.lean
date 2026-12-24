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

## Implementation notes

* The one-dimensional functional of the Hahn–Banach step is defined with
  `LinearPMap.mkSpanSingleton'`, so the case `dist = 0` needs no separate argument.
* In `vaserstein_eq_iSup` there is no case distinction on the masses: if the supremum is finite,
  `exists_isCoupling_lintegral_edist_le` already gives a transport plan.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma integrable_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m]
    {u : Y → ℝ} (hu : Continuous u) : Integrable u m :=
  hu.integrable_of_hasCompactSupport (.of_compactSpace u)

/-- The values `∫ φ dμ + ∫ ψ dν` of the pairs of continuous functions with `u ≤ φ ⊕ ψ`. -/
private def dualValues (μ ν : Measure X) (u : C(X × X, ℝ)) : Set ℝ :=
  {r | ∃ φ ψ : C(X, ℝ), (∀ x y, u (x, y) ≤ φ x + ψ y) ∧ r = ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν}

omit [BorelSpace X] in
private lemma dualValues_nonempty (μ ν : Measure X) (u : C(X × X, ℝ)) :
    (dualValues μ ν u).Nonempty := by
  refine ⟨_, ContinuousMap.const X ‖u‖, 0, fun x y ↦ ?_, rfl⟩
  simpa using (le_abs_self _).trans (u.norm_coe_le_norm (x, y))

private lemma integral_prod_div_le {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ν.real univ = μ.real univ) (hpos : 0 < μ.real univ) (u : C(X × X, ℝ)) {r : ℝ}
    (hr : r ∈ dualValues μ ν u) : (∫ z, u z ∂μ.prod ν) / μ.real univ ≤ r := by
  obtain ⟨φ, ψ, hle, rfl⟩ := hr
  rw [div_le_iff₀ hpos]
  have h1 : Integrable (fun z : X × X ↦ φ z.1) (μ.prod ν) :=
    integrable_of_continuous _ (φ.continuous.comp continuous_fst)
  have h2 : Integrable (fun z : X × X ↦ ψ z.2) (μ.prod ν) :=
    integrable_of_continuous _ (ψ.continuous.comp continuous_snd)
  refine (integral_mono (integrable_of_continuous _ u.continuous) (h1.add h2)
    fun z ↦ hle z.1 z.2).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_fun_fst, integral_fun_snd, hm, smul_eq_mul, smul_eq_mul]
  ring

/-- The Hahn–Banach and Riesz–Markov argument, for two measures of the same positive mass. -/
private lemma exists_isCoupling_of_pos {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ} (hm : ν.real univ = μ.real univ) (hpos : 0 < μ.real univ)
    (h : ∀ g : X → ℝ, LipschitzWith 1 g → ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ c) :
    ∃ ρ : Measure (X × X), IsCoupling ρ μ ν ∧ ∫⁻ z, edist z.1 z.2 ∂ρ ≤ ENNReal.ofReal c := by
  have : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    simp [univ_eq_empty_iff.2 hX] at hpos
  set N : C(X × X, ℝ) → ℝ := fun u ↦ sInf (dualValues μ ν u)
  have hbdd : ∀ u, BddBelow (dualValues μ ν u) := fun u ↦
    ⟨_, fun r hr ↦ integral_prod_div_le hm hpos u hr⟩
  have hNle : ∀ (u : C(X × X, ℝ)) (φ ψ : C(X, ℝ)), (∀ x y, u (x, y) ≤ φ x + ψ y) →
      N u ≤ ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν := fun u φ ψ hu ↦ csInf_le (hbdd u) ⟨φ, ψ, hu, rfl⟩
  have hleN : ∀ (u : C(X × X, ℝ)) (a : ℝ), (∀ r ∈ dualValues μ ν u, a ≤ r) → a ≤ N u :=
    fun u a ha ↦ le_csInf (dualValues_nonempty μ ν u) ha
  have hN0 : N 0 = 0 := by
    refine le_antisymm ?_ (hleN _ _ fun r hr ↦ ?_)
    · simpa using hNle 0 0 0 (by simp)
    · simpa using integral_prod_div_le hm hpos 0 hr
  have hNadd : ∀ u v, N (u + v) ≤ N u + N v := by
    intro u v
    have key : ∀ r ∈ dualValues μ ν u, N (u + v) - r ≤ N v := by
      rintro r ⟨φ, ψ, hu, rfl⟩
      refine hleN _ _ fun r' ⟨φ', ψ', hv, hr'⟩ ↦ ?_
      have := hNle (u + v) (φ + φ') (ψ + ψ') fun x y ↦ by
        simp only [add_apply]
        linarith [hu x y, hv x y]
      simp only [add_apply] at this
      rw [integral_add (integrable_of_continuous μ φ.continuous)
          (integrable_of_continuous μ φ'.continuous),
        integral_add (integrable_of_continuous ν ψ.continuous)
          (integrable_of_continuous ν ψ'.continuous)] at this
      linarith
    have := hleN u (N (u + v) - N v) fun r hr ↦ by linarith [key r hr]
    linarith
  have hNsmul_le : ∀ t : ℝ, 0 < t → ∀ u, N (t • u) ≤ t * N u := by
    intro t ht u
    rw [← div_le_iff₀' ht]
    refine hleN _ _ fun r ⟨φ, ψ, hu, hr⟩ ↦ ?_
    rw [div_le_iff₀' ht, hr]
    refine (hNle (t • u) (t • φ) (t • ψ) fun x y ↦ ?_).trans_eq ?_
    · simp only [smul_apply, smul_eq_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hu x y) ht.le
    · simp only [smul_apply, smul_eq_mul, integral_const_mul, mul_add]
  have hNsmul : ∀ t : ℝ, 0 < t → ∀ u, N (t • u) = t * N u := by
    intro t ht u
    refine le_antisymm (hNsmul_le t ht u) ?_
    have := hNsmul_le t⁻¹ (inv_pos.2 ht) (t • u)
    rwa [inv_smul_smul₀ ht.ne', le_inv_mul_iff₀ ht] at this
  set w : C(X × X, ℝ) := -⟨fun z ↦ dist z.1 z.2, continuous_dist⟩ with hw
  have hwN : -c ≤ N w := by
    refine hleN _ _ fun r ⟨φ, ψ, hu, hr⟩ ↦ ?_
    set g : X → ℝ := fun x ↦ ⨅ y, (dist x y + ψ y)
    have hb : ∀ x, BddBelow (range fun y ↦ dist x y + ψ y) := fun x ↦
      (isCompact_range ((continuous_const.dist continuous_id).add ψ.continuous)).bddBelow
    have hglip : LipschitzWith 1 g := by
      refine LipschitzWith.of_le_add fun x x' ↦ ?_
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun y ↦ ?_
      rw [sub_le_iff_le_add]
      refine (ciInf_le (hb x) y).trans ?_
      linarith [dist_triangle x x' y]
    have hφg : ∀ x, -φ x ≤ g x := fun x ↦ le_ciInf fun y ↦ by
      have : -dist x y ≤ φ x + ψ y := hu x y
      linarith
    have hgψ : ∀ y, g y ≤ ψ y := fun y ↦ (ciInf_le (hb y) y).trans_eq (by simp)
    have h1 := integral_mono (integrable_of_continuous μ φ.continuous.neg)
      (integrable_of_continuous μ hglip.continuous) hφg
    have h2 := integral_mono (integrable_of_continuous ν hglip.continuous)
      (integrable_of_continuous ν ψ.continuous) hgψ
    simp only [Pi.neg_apply, integral_neg] at h1
    linarith [h g hglip]
  have hH : ∀ t : ℝ, t • w = 0 → (RingHom.id ℝ) t • N w = 0 := by
    intro t ht
    rcases smul_eq_zero.1 ht with rfl | h0
    · simp
    · simp [h0, hN0]
  obtain ⟨T, hText, hTN⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' w (N w) hH) N hNsmul hNadd (by
      rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
      change t * N w ≤ N (t • w)
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h1 := hNadd (t • w) ((-t) • w)
        rw [← add_smul, add_neg_cancel, zero_smul, hN0, hNsmul (-t) (neg_pos.2 ht)] at h1
        linarith
      · rw [zero_mul, zero_smul, hN0]
      · exact (hNsmul t ht w).ge)
  have hTw : T w = N w := by
    have hmem : w ∈ (LinearPMap.mkSpanSingleton' w (N w) hH).domain :=
      Submodule.mem_span_singleton_self w
    exact (hText ⟨w, hmem⟩).trans (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  have hTpos : ∀ u : C(X × X, ℝ), (∀ z, 0 ≤ u z) → 0 ≤ T u := by
    intro u hu
    have h1 : N (-u) ≤ 0 := by
      simpa using hNle (-u) 0 0 fun x y ↦ by simpa using hu (x, y)
    have h2 := (hTN (-u)).trans h1
    rw [map_neg] at h2
    linarith
  set Λ₀ : CompactlySupportedContinuousMap (X × X) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ T f.toContinuousMap
      map_add' := fun f g ↦ map_add T f.toContinuousMap g.toContinuousMap
      map_smul' := fun t f ↦ map_smul T t f.toContinuousMap }
  set Λ := PositiveLinearMap.mk₀ Λ₀ fun f hf ↦
    hTpos f.toContinuousMap (CompactlySupportedContinuousMap.le_def.1 hf)
  set ρ := RealRMK.rieszMeasure Λ
  have hint : ∀ u : C(X × X, ℝ), ∫ z, u z ∂ρ = T u := fun u ↦
    RealRMK.integral_rieszMeasure Λ ⟨u, .of_compactSpace u⟩
  have hmarg : ∀ (π : C(X × X, X)) (κ : Measure X) [IsFiniteMeasure κ],
      (∀ φ : C(X, ℝ), T (φ.comp π) ≤ ∫ x, φ x ∂κ) → ρ.map π = κ := by
    intro π κ _ hκ
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    set φ : C(X, ℝ) := f.toContinuousMap
    change ∫ x, φ x ∂ρ.map π = ∫ x, φ x ∂κ
    rw [integral_map π.continuous.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
    refine (hint (φ.comp π)).trans (le_antisymm (hκ φ) ?_)
    have h1 := hκ (-φ)
    rw [show (-φ).comp π = -(φ.comp π) from rfl, map_neg] at h1
    simp only [neg_apply, integral_neg] at h1
    linarith
  refine ⟨ρ, ⟨hmarg ⟨Prod.fst, continuous_fst⟩ μ fun φ ↦ ?_,
    hmarg ⟨Prod.snd, continuous_snd⟩ ν fun φ ↦ ?_⟩, ?_⟩
  · refine (hTN _).trans ((hNle _ φ 0 fun x y ↦ ?_).trans_eq ?_)
    · simp
    · simp
  · refine (hTN _).trans ((hNle _ 0 φ fun x y ↦ ?_).trans_eq ?_)
    · simp
    · simp
  have hd : Integrable (fun z : X × X ↦ dist z.1 z.2) ρ :=
    integrable_of_continuous _ continuous_dist
  simp_rw [edist_dist]
  rw [← ofReal_integral_eq_lintegral_ofReal hd (.of_forall fun _ ↦ dist_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ z, w z ∂ρ = -∫ z, dist z.1 z.2 ∂ρ := by
    simp only [hw, neg_apply, ContinuousMap.coe_mk, integral_neg]
  rw [hint, hTw] at h1
  linarith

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

private lemma vaserstein_le_of_isSignedCoupling {μ ν : Measure X} [IsFiniteMeasure μ]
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
  refine le_antisymm (le_iInf₂ fun ρ hρ ↦ vaserstein_le_of_isSignedCoupling hρ)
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

/-- The cost of a signed transport plan bounds the distance. -/
theorem vaserstein_le_lintegral_totalVariation {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {ρ : SignedMeasure (X × X)} (hρ : IsSignedCoupling ρ μ ν) :
    vaserstein μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂ρ.totalVariation :=
  vaserstein_le_of_isSignedCoupling hρ

end VasersteinUncertainty
