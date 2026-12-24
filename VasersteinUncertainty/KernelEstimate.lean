/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.MeanValue
public import BeurlingLandau.Manifold.Propagation
public import VasersteinUncertainty.Eigenbasis

/-!
# The estimate (20) of the kernel `B_L`

The estimate (20) of T. Carroll, X. Massaneda and J. Ortega-Cerdà, *An enhanced uncertainty
principle for the Vaserstein distance*, which the paper quotes from C. D. Sogge, *On the
convergence of Riesz means on compact manifolds*, Ann. of Math. 126 (1987), Lemma 2.1:
`|B_L(x, y)| ≤ C_N L^{d/2} / (1 + √L d(x, y))^N` (`exists_abs_bernsteinKernel_le`).

The proof is the one of the formalization of J. Ortega-Cerdà and B. Pridhnani, *Beurling–Landau's
density on compact manifolds*, copied in the folder `BeurlingLandau`: finite propagation speed of
`cos (t √(-Δ))` and the bound of the functions of the spectral spaces. It is stated there for one
orthonormal basis and for frequencies `√lam_i`. Here it is applied to the multiplier
`t ↦ a(t²)`, and it is shown that `B_L` does not depend on the basis
(`kernel_eq_of_isLaplace`), so that the constant depends only on the manifold, on the cut-off
function and on `N`. For `lam 1 ≤ L ≤ 1` the estimate is a bound of finitely many functions.
-/

public section

open MeasureTheory Set Bundle Filter TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace VasersteinUncertainty

/-- A cut-off function is at most `1` in absolute value. -/
private lemma IsCutoff.abs_le_one {a : ℝ → ℝ} (ha : IsCutoff a) (t : ℝ) : |a t| ≤ 1 := by
  have h0 : 0 ≤ a t := (ha.eq_zero _ (le_max_right t (3 / 4))).symm.trans_le
    (ha.antitone (le_max_left _ _))
  rw [abs_of_nonneg h0]
  exact (ha.antitone (min_le_left _ _)).trans_eq (ha.eq_one _ (min_le_right t (1 / 4)))

/-- If `a` is a cut-off function, `t ↦ a(t²)` is a multiplier: smooth, even and supported in
`[-1, 1]`. -/
private lemma IsCutoff.isMultiplier {a : ℝ → ℝ} (ha : IsCutoff a) :
    BL.IsMultiplier fun t ↦ a (t ^ 2) where
  contDiff := ha.contDiff.comp (contDiff_id.pow 2)
  even t := by rw [neg_sq]
  eq_zero t ht := ha.eq_zero _ (by
    have := (one_le_sq_iff_one_le_abs t).2 ht
    linarith)

variable {d : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- The kernels of a multiplier do not depend on the orthonormal basis of eigenfunctions: the change
of basis is orthogonal in the space of every eigenvalue. -/
private lemma kernel_eq_of_isLaplace
    {S S' : BL.SpectralSystem M (riemannianVolume (𝓡 d) M)} (h : S.IsLaplace (𝓡 d))
    (h' : S'.IsLaplace (𝓡 d)) (H : ℝ → ℝ) (Λ : ℝ) (x y : M) :
    S.kernel H Λ x y = S'.kernel H Λ x y := by
  set c : S.ι → S'.ι → ℝ := fun i j ↦ ∫ z, S.φ i z * S'.φ j z ∂riemannianVolume (𝓡 d) M
  have hE : S.E Λ = S'.E Λ := (h.E_eq Λ).trans (h'.E_eq Λ).symm
  have h1 : ∀ i ∈ S.idx Λ, S.φ i x = ∑ j ∈ S'.idx Λ, c i j * S'.φ j x := fun i hi ↦
    S'.eq_sum_coef (hE ▸ S.φ_mem_E (S.mem_idx.1 hi)) x
  have h2 : ∀ j ∈ S'.idx Λ, S'.φ j y = ∑ i ∈ S.idx Λ, c i j * S.φ i y := fun j hj ↦ by
    refine (S.eq_sum_coef (hE.symm ▸ S'.φ_mem_E (S'.mem_idx.1 hj)) y).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (· * S.φ i y) ?_)
    exact integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
  have h4 : ∀ i j, H (S.lam i / Λ) * c i j = H (S'.lam j / Λ) * c i j := fun i j ↦ by
    by_cases hij : S.lam i = S'.lam j
    · rw [hij]
    · have hc : c i j = 0 := TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
        (I := 𝓡 d) ((h.contMDiff i).of_le (by simp)) (HasCompactSupport.of_compactSpace _)
        ((h'.contMDiff j).of_le (by simp)) (h.laplaceBeltrami_eq i) (h'.laplaceBeltrami_eq j)
        fun h0 ↦ hij ((sq_eq_sq₀ (S.lam_nonneg i) (S'.lam_nonneg j)).1 h0)
      rw [hc, mul_zero, mul_zero]
  calc S.kernel H Λ x y
      = ∑ i ∈ S.idx Λ, ∑ j ∈ S'.idx Λ, H (S.lam i / Λ) * c i j * (S'.φ j x * S.φ i y) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [h1 i hi, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ S'.idx Λ, ∑ i ∈ S.idx Λ, H (S'.lam j / Λ) * c i j * (S'.φ j x * S.φ i y) := by
        rw [Finset.sum_comm]
        simp only [h4]
    _ = S'.kernel H Λ x y := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [h2 j hj, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

section System

variable {φ ψ : ℕ → M → ℝ} {lam μ : ℕ → ℝ}

omit [CompactSpace M] [BorelSpace M] in
/-- The eigenvalues are nonnegative. -/
private lemma IsLaplaceEigenbasis.lam_nonneg {V : Measure M} (h : IsLaplaceEigenbasis d V φ lam)
    (i : ℕ) : 0 ≤ lam i :=
  h.lam_zero.symm.trans_le (h.monotone (Nat.zero_le i))

/-- The spectral system of an eigenbasis: the frequencies are the numbers `√lam_i`. -/
private noncomputable def system (h : IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) φ lam) :
    BL.SpectralSystem M (riemannianVolume (𝓡 d) M) where
  ι := ℕ
  φ := φ
  lam i := √(lam i)
  continuous_φ i := (h.eigenfunction i).contMDiff.continuous
  lam_nonneg i := Real.sqrt_nonneg _
  finite_le L := (h.finite_setOf_lt isRiemannianVolume_riemannianVolume (L ^ 2 + 1)).subset
    fun i hi ↦ lt_of_le_of_lt (Real.sqrt_le_iff.1 hi).2 (lt_add_one _)
  integral_mul i j := by
    rw [h.orthonormal i j]
    congr

/-- Parseval's identity for an eigenbasis. -/
private lemma isComplete_system (h : IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) φ lam) :
    (system h).IsComplete := by
  intro f hf
  have hφ : ∀ i, MemLp (φ i) 2 (riemannianVolume (𝓡 d) M) := fun i ↦ (h.eigenfunction i).memLp _
  set v : ℕ → Lp ℝ 2 (riemannianVolume (𝓡 d) M) := fun i ↦ (hφ i).toLp (φ i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toLp_eq_integral_mul, h.orthonormal j i]
    simp only [eq_comm]
  have hbot : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg ↦ ?_
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (h.complete g (Lp.memLp g) fun i ↦ ?_)
    have h1 := (Submodule.mem_orthogonal _ _).1 hg (v i) (Submodule.subset_span ⟨i, rfl⟩)
    have h2 := inner_toLp_eq_integral_mul (hφ i) (Lp.memLp g)
    rw [Lp.toLp_coeFn] at h2
    exact h2.symm.trans h1
  have hsum := (HilbertBasis.mkOfOrthogonalEqBot hv hbot).hasSum_inner_mul_inner
    (hf.toLp f) (hf.toLp f)
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hsum
  have key : HasSum (fun i : ℕ ↦ (∫ x, f x * φ i x ∂riemannianVolume (𝓡 d) M) ^ 2)
      (∫ x, f x ^ 2 ∂riemannianVolume (𝓡 d) M) := by
    simp only [sq]
    rw [← inner_toLp_eq_integral_mul hf hf]
    refine hsum.congr_fun fun i ↦ ?_
    rw [real_inner_comm, inner_toLp_eq_integral_mul]
  exact key

/-- An eigenbasis is a complete family of eigenfunctions in the sense of `BeurlingLandau`. -/
private lemma isLaplace_system (h : IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) φ lam) :
    (system h).IsLaplace (𝓡 d) where
  contMDiff i := (h.eigenfunction i).contMDiff
  laplaceBeltrami_eq i x := by
    change _ = -√(lam i) ^ 2 * φ i x
    rw [Real.sq_sqrt (h.lam_nonneg i)]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
  complete := isComplete_system h

/-- `B_L` is the kernel of the multiplier `t ↦ a(t²)` for the frequency `√L`. -/
private lemma bernsteinKernel_eq_kernel
    (h : IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) φ lam) {a : ℝ → ℝ} (ha : IsCutoff a)
    {L : ℝ} (hL : 0 < L) (x y : M) :
    bernsteinKernel a φ lam L x y = (system h).kernel (fun t ↦ a (t ^ 2)) (√L) x y := by
  have hfin := h.finite_setOf_lt isRiemannianVolume_riemannianVolume L
  have hterm : ∀ i, a (lam i / L) = a ((√(lam i) / √L) ^ 2) := fun i ↦ by
    rw [div_pow, Real.sq_sqrt (h.lam_nonneg i), Real.sq_sqrt hL.le]
  rw [bernsteinKernel_eq_sum a φ hfin]
  refine Eq.trans (Finset.sum_subset (s₂ := (system h).idx (√L)) (fun i hi ↦ ?_)
    fun i hi hi' ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ congrArg (· * φ i x * φ i y) (hterm i))
  · exact (system h).mem_idx.2 (Real.sqrt_le_sqrt (hfin.mem_toFinset.1 hi).le)
  · have h1 : lam i = L := le_antisymm
      ((Real.sqrt_le_sqrt_iff hL.le).1 ((system h).mem_idx.1 hi))
      (not_lt.1 fun h2 ↦ hi' (hfin.mem_toFinset.2 h2))
    rw [h1, div_self hL.ne', ha.eq_zero 1 (by norm_num), zero_mul, zero_mul]

/-- The first positive eigenvalue does not depend on the basis; the inequality is enough here. -/
private lemma lam_one_le (h : IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) φ lam)
    (h' : IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) ψ μ) : lam 1 ≤ μ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, μ 1 = lam i := by
    by_contra! hne
    have h0 := h.complete (ψ 1) ((h'.eigenfunction 1).memLp _) fun i ↦
      (h'.eigenfunction 1).integral_mul_eq_zero isRiemannianVolume_riemannianVolume
        (h.eigenfunction i) (hne i)
    have h1 := h'.orthonormal 1 1
    rw [integral_eq_zero_of_ae (h0.mono fun x hx ↦ by
      simp only [hx, Pi.zero_apply, mul_zero])] at h1
    simp at h1
  rw [hi]
  refine h.monotone (Nat.one_le_iff_ne_zero.2 ?_)
  rintro rfl
  exact h'.lam_one_pos.ne' (hi.trans h.lam_zero)

/-- The kernels `B_L` with `L ≤ 1` are uniformly bounded. -/
private lemma exists_abs_kernel_le (h : IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) φ lam)
    {a : ℝ → ℝ} (ha : IsCutoff a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, L ≤ 1 → ∀ x y : M,
      |(system h).kernel (fun t ↦ a (t ^ 2)) (√L) x y| ≤ B := by
  have hφ : ∀ i, Continuous (φ i) := fun i ↦ (h.eigenfunction i).contMDiff.continuous
  have hc : Continuous fun z : M × M ↦ ∑ i ∈ (system h).idx 1, |φ i z.1| * |φ i z.2| :=
    continuous_finsetSum _ fun i _ ↦
      ((hφ i).comp continuous_fst).abs.mul ((hφ i).comp continuous_snd).abs
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun L hL x y ↦ ?_⟩
  calc |(system h).kernel (fun t ↦ a (t ^ 2)) (√L) x y|
      ≤ ∑ i ∈ (system h).idx (√L), |φ i x| * |φ i y| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (ha.abs_le_one _)
    _ ≤ ∑ i ∈ (system h).idx 1, |φ i x| * |φ i y| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦
          mul_nonneg (abs_nonneg _) (abs_nonneg _)
        exact (system h).mem_idx.2 (((system h).mem_idx.1 hi).trans (Real.sqrt_le_one.2 hL))
    _ ≤ max B 0 := (le_abs_self _).trans ((hB (x, y) (mem_univ _)).trans (le_max_left _ _))

end System

/-- **The estimate (20)**: for every cut-off function `a` and every `N` there is `C_N` such that
`|B_L(x, y)| ≤ C_N L^{d/2} / (1 + √L d(x, y))^N` for all `x, y ∈ M`. The constant depends on `M`,
on `a` and on `N`, not on the basis. The estimate cannot hold as `L → 0`, where `B_L` is a positive
constant; it holds for `L ≥ lam₁`. -/
theorem exists_abs_bernsteinKernel_le [IsRiemannianManifold (𝓡 d) M] {V : Measure M}
    (hV : IsRiemannianVolume d V) {a : ℝ → ℝ} (ha : IsCutoff a) (N : ℕ) :
    ∃ C : ℝ, ∀ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam →
      ∀ L : ℝ, lam 1 ≤ L → ∀ x y : M,
        |bernsteinKernel a φ lam L x y| ≤ C * L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ N := by
  obtain rfl := hV.eq_riemannianVolume
  by_cases hex : ∃ (φ₀ : ℕ → M → ℝ) (lam₀ : ℕ → ℝ),
    IsLaplaceEigenbasis d (riemannianVolume (𝓡 d) M) φ₀ lam₀
  swap
  · exact ⟨0, fun φ lam h ↦ (hex ⟨φ, lam, h⟩).elim⟩
  -- The constant is the one of a fixed basis.
  obtain ⟨φ₀, lam₀, h₀⟩ := hex
  have hS := isLaplace_system h₀
  obtain ⟨c, hc, hprop⟩ := hS.exists_hasPropagation
  obtain ⟨C₁, hC₁, hdecay⟩ := BL.SpectralSystem.kernel_decay_of_propagation (S := system h₀) hc
    hS.complete hprop hS.hasSupBound ha.isMultiplier N
  rw [finrank_euclideanSpace_fin] at hdecay
  obtain ⟨B, hB0, hB⟩ := exists_abs_kernel_le h₀ ha
  set D : ℝ := Metric.diam (univ : Set M)
  have hl : 0 < lam₀ 1 := h₀.lam_one_pos
  have hl' : 0 < lam₀ 1 ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hl _
  have : 0 ≤ D := Metric.diam_nonneg
  set C₂ : ℝ := B * (1 + D) ^ N / lam₀ 1 ^ ((d : ℝ) / 2) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, fun φ lam h L hL x y ↦ ?_⟩
  have hL₀ : lam₀ 1 ≤ L := (lam_one_le h₀ h).trans hL
  have hL0 : 0 < L := hl.trans_le hL₀
  have hLd : √L ^ d = L ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, one_div_mul_eq_div]
  have : 0 ≤ L ^ ((d : ℝ) / 2) := Real.rpow_nonneg hL0.le _
  have hden : 0 < (1 + √L * dist x y) ^ N := by positivity
  rw [bernsteinKernel_eq_kernel h ha hL0, kernel_eq_of_isLaplace (isLaplace_system h) hS]
  rcases le_total 1 L with h1 | h1
  · refine (hdecay (√L) (Real.one_le_sqrt.2 h1) x y).trans ?_
    rw [hLd]
    gcongr
    exact le_add_of_nonneg_right hC₂0
  · refine (hB L h1 x y).trans ?_
    rw [le_div_iff₀ hden]
    have hdist : √L * dist x y ≤ D :=
      (mul_le_of_le_one_left dist_nonneg (Real.sqrt_le_one.2 h1)).trans
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y))
    calc B * (1 + √L * dist x y) ^ N ≤ B * (1 + D) ^ N := by gcongr
      _ = C₂ * lam₀ 1 ^ ((d : ℝ) / 2) := by rw [hC₂, div_mul_cancel₀ _ hl'.ne']
      _ ≤ (C₁ + C₂) * L ^ ((d : ℝ) / 2) := by
        gcongr
        exact le_add_of_nonneg_left hC₁.le

end VasersteinUncertainty
