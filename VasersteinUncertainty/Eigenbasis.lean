/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Manifold
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.Order.Northcott.Enumeration

/-!
# The basis of eigenfunctions of the Laplacian

Facts on the eigenfunctions of the Laplacian of a compact Riemannian manifold that are used for
Theorem 3 of T. Carroll, X. Massaneda and J. Ortega-Cerdà, *An enhanced uncertainty principle for
the Vaserstein distance*: the eigenbasis of the statements exists (`exists_isLaplaceEigenbasis`),
only finitely many eigenvalues are below a given bound (`IsLaplaceEigenbasis.finite_setOf_lt`),
and the eigenfunctions with eigenvalue `0` are constant
(`IsLaplaceEigenfunction.exists_eq_const`). The spectral theorem is the one of Tau Ceti.
-/

public section

open MeasureTheory Set Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

namespace VasersteinUncertainty

/-! ### Facts on `L²` -/

/-- The scalar product in `L²` of the classes of two real functions. -/
theorem inner_toLp_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u g : X → ℝ} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hu.toLp u) (hg.toLp g) = ∫ x, g x * u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]

section HilbertBasis

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
  {u : ι → X → ℝ}

/-- The integral of the product of two functions of a Hilbert basis of `L²`. -/
private lemma integral_mul_hilbertBasis (hu : ∀ i, (b i : X → ℝ) =ᵐ[μ] u i) (i j : ι) :
    ∫ x, u i x * u j x ∂μ = inner ℝ (b i) (b j) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu i, hu j] with x hi hj
  simp only [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]

/-- A function of `L²` that is orthogonal to a Hilbert basis vanishes. -/
private lemma ae_eq_zero_of_forall_integral_mul_hilbertBasis (hu : ∀ i, (b i : X → ℝ) =ᵐ[μ] u i)
    {g : X → ℝ} (hg : MemLp g 2 μ) (h0 : ∀ i, ∫ x, g x * u i x ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hzero : hg.toLp g = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    have hui : MemLp (u i) 2 μ := (Lp.memLp (b i)).ae_eq (hu i)
    have hbi : hui.toLp (u i) = b i := Lp.ext (hui.coeFn_toLp.trans (hu i).symm)
    rw [b.repr_apply_apply, ← hbi, inner_toLp_eq_integral_mul, h0 i]
    rfl
  exact hg.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero _ _ _)

/-- The index set of a Hilbert basis of `L²` of an infinite space is infinite, if the measure is
finite and positive on the open sets. -/
private lemma infinite_of_hilbertBasis_Lp [TopologicalSpace X] [T2Space X] [BorelSpace X]
    [Infinite X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) : Infinite ι := by
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have := Fintype.ofFinite ι
  obtain ⟨U, hUinf, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  exact TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint (𝕜 := ℝ) (E := ℝ) (p := 2)
    (μ := μ) (s := U) (fun n ↦ (hUo n).measurableSet) (fun n ↦ measure_ne_top _ _)
    (fun n ↦ (hUo n).measure_ne_zero μ (hUinf n).nonempty) hUd
    (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

end HilbertBasis

/-- A nonempty manifold of positive dimension is infinite. -/
private lemma infinite_of_chartedSpace {d : ℕ} (hd : 0 < d) (M : Type*) [TopologicalSpace M]
    [T1Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [Nonempty M] : Infinite M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨fun hfin ↦ ?_⟩
  have hmem : (extChartAt (𝓡 d) p).target ∈ 𝓝 (extChartAt (𝓡 d) p p) :=
    (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  refine infinite_of_mem_nhds _ hmem ?_
  rw [← (extChartAt (𝓡 d) p).image_source_eq_target]
  exact (toFinite _).image _

/-! ### The kernel `B_L` -/

/-- The finite sum that defines the kernel `B_L`. -/
theorem bernsteinKernel_eq_sum {M : Type*} (a : ℝ → ℝ) (φ : ℕ → M → ℝ) {lam : ℕ → ℝ} {L : ℝ}
    (hfin : {i | lam i < L}.Finite) (x y : M) :
    bernsteinKernel a φ lam L x y =
      ∑ i ∈ hfin.toFinset, a (lam i / L) * φ i x * φ i y :=
  finsum_mem_eq_finite_toFinset_sum _ hfin

/-! ### Eigenfunctions -/

variable {d : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsRiemannianManifold (𝓡 d) M]

omit [IsRiemannianManifold (𝓡 d) M] in
/-- The Riemannian volume of a compact manifold is finite. -/
theorem IsRiemannianVolume.isFiniteMeasure {V : Measure M} (hV : IsRiemannianVolume d V) :
    IsFiniteMeasure V := by
  rw [hV.eq_riemannianVolume]
  infer_instance

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 d) M] in
/-- The equation of an eigenfunction, for the Laplace–Beltrami operator of Tau Ceti. -/
theorem IsLaplaceEigenfunction.laplaceBeltrami_eq {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (x : M) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = -lam * φ x := by
  have := h.neg_laplaceBeltrami x
  rw [laplacian_eq_laplaceBeltrami] at this
  linarith

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Eigenfunctions are integrable. -/
theorem IsLaplaceEigenfunction.integrable {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (V : Measure M) [IsFiniteMeasure V] : Integrable φ V :=
  h.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Eigenfunctions are in `L²`. -/
theorem IsLaplaceEigenfunction.memLp {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (V : Measure M) [IsFiniteMeasure V] : MemLp φ 2 V :=
  h.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 d) M] in
/-- The constant `1` is an eigenfunction with eigenvalue `0`. -/
private lemma isLaplaceEigenfunction_one : IsLaplaceEigenfunction d (fun _ : M ↦ (1 : ℝ)) 0 :=
  ⟨contMDiff_const, fun x ↦ by
    rw [laplacian_eq_laplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_const, neg_zero, zero_mul]⟩

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Eigenfunctions with different eigenvalues are orthogonal. -/
theorem IsLaplaceEigenfunction.integral_mul_eq_zero {V : Measure M}
    (hV : IsRiemannianVolume d V) {φ ψ : M → ℝ} {lam μ : ℝ} (hφ : IsLaplaceEigenfunction d φ lam)
    (hψ : IsLaplaceEigenfunction d ψ μ) (hne : lam ≠ μ) : ∫ x, φ x * ψ x ∂V = 0 := by
  rw [hV.eq_riemannianVolume]
  exact TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
    (I := 𝓡 d) (lam₁ := lam) (lam₂ := μ) (hφ.contMDiff.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (hψ.contMDiff.of_le (by simp))
    hφ.laplaceBeltrami_eq hψ.laplaceBeltrami_eq hne

omit [MeasurableSpace M] [BorelSpace M] in
/-- An eigenfunction with eigenvalue `0` is constant. -/
theorem IsLaplaceEigenfunction.exists_eq_const {φ : M → ℝ} (h : IsLaplaceEigenfunction d φ 0) :
    ∃ c : ℝ, ∀ x, φ x = c := by
  have := preconnectedSpace_of_isRiemannianManifold d M
  borelize M
  have hu : ContMDiff (𝓡 d) 𝓘(ℝ) 2 φ := h.contMDiff.of_le (by simp)
  have hΔ : ∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = 0 := fun x ↦ by
    rw [h.laplaceBeltrami_eq, neg_zero, zero_mul]
  have hcont : Continuous fun y ↦ ‖TauCeti.Manifold.mgradient (𝓡 d) φ y‖ ^ 2 :=
    TauCeti.Manifold.continuous_norm_sq_mgradient (hu.of_le one_le_two)
  have hint := TauCeti.Manifold.integral_mul_laplaceBeltrami (hu.of_le one_le_two)
    (HasCompactSupport.of_compactSpace φ) hu
  simp only [hΔ, mul_zero, integral_zero, real_inner_self_eq_norm_sq, zero_eq_neg] at hint
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun y ↦ sq_nonneg ‖TauCeti.Manifold.mgradient (𝓡 d) φ y‖)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  have hzero := (hcont.ae_eq_iff_eq _ continuous_zero).mp hae
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ hM.elim x⟩
  refine ⟨φ x₀, fun x ↦ (hu.mdifferentiable (by norm_num)).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ ?_) x x₀⟩
  exact TauCeti.mvfderiv_eq_zero_iff.mp (TauCeti.Manifold.mgradient_eq_zero_iff.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hzero z))))

omit [BorelSpace M] in
/-- There are no two orthonormal eigenfunctions with eigenvalue `0`. -/
private lemma false_of_orthonormal_eigenvalue_zero {V : Measure M}
    {φ ψ : M → ℝ} (hφ : IsLaplaceEigenfunction d φ 0) (hψ : IsLaplaceEigenfunction d ψ 0)
    (h11 : ∫ x, φ x * φ x ∂V = 1) (h22 : ∫ x, ψ x * ψ x ∂V = 1)
    (h12 : ∫ x, φ x * ψ x ∂V = 0) : False := by
  obtain ⟨c₀, hc₀⟩ := hφ.exists_eq_const
  obtain ⟨c₁, hc₁⟩ := hψ.exists_eq_const
  simp only [hc₀, hc₁, integral_const, smul_eq_mul] at h11 h22 h12
  have : (1 : ℝ) = 0 := by
    linear_combination (-(V.real univ * (c₁ * c₁))) * h11 - h22 +
      (V.real univ * (c₀ * c₁)) * h12
  exact one_ne_zero this

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Only finitely many eigenvalues are below `L`, so the sum in the definition of `B_L` is
finite. -/
theorem IsLaplaceEigenbasis.finite_setOf_lt {V : Measure M}
    (hV : IsRiemannianVolume d V) {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam)
    (L : ℝ) : {i | lam i < L}.Finite := by
  obtain rfl := hV.eq_riemannianVolume
  let u : ℕ → C^∞⟮𝓡 d, M; ℝ⟯ := fun i ↦ ⟨φ i, (h.eigenfunction i).contMDiff⟩
  have hw : ∀ i, TauCeti.Manifold.SobolevH1.ofSmooth (u i) ∈
      TauCeti.Manifold.SobolevH1.weakEigenspace (𝓡 d) M (lam i) := fun i ↦ by
    refine TauCeti.Manifold.SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq ?_
    ext x
    rw [TauCeti.smoothLaplaceBeltrami_apply]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
  have hon : Orthonormal ℝ (TauCeti.Manifold.SobolevH1.toLp ∘
      fun i ↦ TauCeti.Manifold.SobolevH1.ofSmooth (u i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← h.orthonormal i j, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u i),
      TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u j)] with x hi hj
    simp only [Function.comp_apply, hi, hj, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  exact (TauCeti.Manifold.SobolevH1.finite_setOf_le_of_orthonormal hon hw L).subset
    fun i (hi : lam i < L) ↦ hi.le

omit [IsRiemannianManifold (𝓡 d) M] in
/-- The Hilbert basis of eigenfunctions of Tau Ceti, in the terms of this project. -/
private lemma exists_hilbertBasis_isLaplaceEigenfunction {V : Measure M}
    (hV : IsRiemannianVolume d V) :
    ∃ (s : Set (Lp ℝ 2 V)) (b : HilbertBasis s ℝ (Lp ℝ 2 V)) (μ : s → ℝ) (u : s → M → ℝ),
      (∀ x : s, (b x : M → ℝ) =ᵐ[V] u x) ∧ (∀ x, IsLaplaceEigenfunction d (u x) (μ x)) ∧
      (∀ x, 0 ≤ μ x) ∧ ∀ C, {x | μ x ≤ C}.Finite := by
  obtain rfl := hV.eq_riemannianVolume
  obtain ⟨s, b, μ, u, hb, hbu, hΔ, hμ0, hμfin⟩ :=
    TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul
      (I := 𝓡 d) (M := M)
  refine ⟨s, b, μ, fun x ↦ u x, fun x ↦ ?_, fun x ↦ ⟨(u x).contMDiff, fun y ↦ ?_⟩, hμ0, hμfin⟩
  · have := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u x)
    rw [hbu x] at this
    rwa [hb]
  · have := DFunLike.congr_fun (hΔ x) y
    rw [TauCeti.smoothLaplaceBeltrami_apply] at this
    rw [laplacian_eq_laplaceBeltrami, this]
    change -(-μ x * u x y) = μ x * u x y
    ring

/-- An orthonormal basis of eigenfunctions, ordered by the eigenvalue, exists. -/
theorem exists_isLaplaceEigenbasis (hd : 0 < d) [Nonempty M] {V : Measure M}
    (hV : IsRiemannianVolume d V) :
    ∃ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam := by
  have := hV.isFiniteMeasure
  have : V.IsOpenPosMeasure := by
    rw [hV.eq_riemannianVolume]
    infer_instance
  obtain ⟨s, b, μ, u, hbu, hΔ, hμ0, hμfin⟩ := exists_hilbertBasis_isLaplaceEigenfunction hV
  have := infinite_of_chartedSpace hd M
  have : Infinite s := infinite_of_hilbertBasis_Lp b
  -- Order the basis by the eigenvalue.
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le μ hμfin
  -- Some eigenvalue is `0`, because the constants are not orthogonal to all the basis.
  have h0 : ∃ x, μ x = 0 := by
    by_contra hne
    push Not at hne
    have h1 : (fun _ : M ↦ (1 : ℝ)) =ᵐ[V] 0 :=
      ae_eq_zero_of_forall_integral_mul_hilbertBasis b hbu (memLp_const 1) fun x ↦
        isLaplaceEigenfunction_one.integral_mul_eq_zero hV (hΔ x) (hne x).symm
    have : (ae V).NeBot := ae_neBot.mpr (NeZero.ne V)
    obtain ⟨_, hy⟩ := h1.exists
    exact one_ne_zero hy
  have hlam0 : μ (e 0) = 0 := by
    obtain ⟨x, hx⟩ := h0
    refine le_antisymm ?_ (hμ0 _)
    have := he (Nat.zero_le (e.symm x))
    simpa [hx] using this
  have horth : ∀ i j, ∫ y, u (e i) y * u (e j) y ∂V = if i = j then 1 else 0 := fun i j ↦ by
    rw [integral_mul_hilbertBasis b hbu]
    split_ifs with hij
    · rw [hij, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
    · exact b.orthonormal.2 (e.injective.ne hij)
  refine ⟨fun i ↦ u (e i), fun i ↦ μ (e i), ⟨fun i ↦ hΔ _, horth, fun g hg hg0 ↦ ?_, hlam0,
    ?_, he⟩⟩
  · refine ae_eq_zero_of_forall_integral_mul_hilbertBasis b hbu hg fun x ↦ ?_
    simpa using hg0 (e.symm x)
  · refine lt_of_le_of_ne (hμ0 _) fun h1 ↦ ?_
    exact false_of_orthonormal_eigenvalue_zero (V := V) (hlam0 ▸ hΔ (e 0)) (h1 ▸ hΔ (e 1))
      (by rw [horth, ite_eq_left rfl]) (by rw [horth, ite_eq_left rfl])
      (by rw [horth, ite_eq_right zero_ne_one])

omit [BorelSpace M] in
/-- A function that is orthogonal to the first function of an eigenbasis has mean zero. -/
theorem IsLaplaceEigenbasis.integral_eq_zero {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}
    (h : IsLaplaceEigenbasis d V φ lam) {f : M → ℝ} (hf : ∫ x, f x * φ 0 x ∂V = 0) :
    ∫ x, f x ∂V = 0 := by
  have h0 : IsLaplaceEigenfunction d (φ 0) 0 := h.lam_zero ▸ h.eigenfunction 0
  obtain ⟨c, hc⟩ := h0.exists_eq_const
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa [hc] using h.orthonormal 0 0
  simp only [hc, integral_mul_const] at hf
  exact (mul_eq_zero.mp hf).resolve_right hc0

end VasersteinUncertainty
