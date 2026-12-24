/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Manifold
public import VasersteinUncertainty.Duality
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenspace
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.Order.Northcott.Enumeration

/-!
# Theorem 3: linear combinations of eigenfunctions

The only result that is quoted and not proved is the estimate (20) of the kernel `B_L`, the
hypothesis `SoggeKernelEstimate`.
-/

public section

open MeasureTheory Set Bundle Filter
open scoped ENNReal NNReal Manifold ContDiff Topology

namespace VasersteinUncertainty

/-- A cut-off function as in the proof of Theorem 3 exists. -/
theorem exists_isCutoff : ∃ a : ℝ → ℝ, IsCutoff a := by
  sorry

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
  sorry

omit [MeasurableSpace M] [BorelSpace M] in
/-- An eigenfunction with eigenvalue `0` is constant. -/
theorem IsLaplaceEigenfunction.exists_eq_const {φ : M → ℝ} (h : IsLaplaceEigenfunction d φ 0) :
    ∃ c : ℝ, ∀ x, φ x = c := by
  have := preconnectedSpace_of_isRiemannianManifold d M
  borelize M
  have hu : ContMDiff (𝓡 d) 𝓘(ℝ) 2 φ := h.contMDiff.of_le (by simp)
  have hΔ : ∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = 0 := fun x ↦ by
    simpa [laplacian] using h.neg_laplaceBeltrami x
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

omit [IsRiemannianManifold (𝓡 d) M] in
/-- Only finitely many eigenvalues are below `L`, so the sum in the definition of `B_L` is
finite. -/
theorem IsLaplaceEigenbasis.finite_setOf_lt {V : Measure M}
    (hV : IsRiemannianVolume d V) {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam)
    (L : ℝ) : {i | lam i < L}.Finite := by
  sorry

/-- An orthonormal basis of eigenfunctions, ordered by the eigenvalue, exists. -/
theorem exists_isLaplaceEigenbasis (hd : 0 < d) [Nonempty M] {V : Measure M}
    (hV : IsRiemannianVolume d V) :
    ∃ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam := by
  sorry

/-- The marginal of `B_L(x, y) dV(y)`: `∫ B_L(x, y) dV(y) = 1` if `L > 0`. -/
theorem integral_bernsteinKernel {V : Measure M} (hV : IsRiemannianVolume d V)
    {φ : ℕ → M → ℝ} {lam : ℕ → ℝ} (h : IsLaplaceEigenbasis d V φ lam) {a : ℝ → ℝ} (ha : IsCutoff a)
    {L : ℝ} (hL : 0 < L) (x : M) : ∫ y, bernsteinKernel a φ lam L x y ∂V = 1 := by
  sorry

/-- The estimate (21): `∫ L^{d/2} / (1 + √L d(x, y))^{N-1} dV(y) ≤ C` for `N = d + 2`, uniformly in
`L > 0` and `x`. -/
theorem exists_lintegral_kernel_le (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V) :
    ∃ C : ℝ≥0, ∀ L : ℝ, 0 < L → ∀ x : M,
      ∫⁻ y, ENNReal.ofReal (L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ (d + 1)) ∂V ≤ C := by
  sorry

/-- Theorem 3 for every `f ∈ L¹` that is orthogonal to the eigenfunctions with eigenvalue
below `L`. -/
theorem vaserstein_le_of_orthogonal (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V)
    (hS : SoggeKernelEstimate d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam →
      ∀ L : ℝ, 0 < L → ∀ f : M → ℝ, Integrable f V →
      (∀ i, lam i < L → ∫ x, f x * φ i x ∂V = 0) →
      transportCost V f ≤
        ENNReal.ofReal (C / √L * ∫ x, |f x| ∂V) := by
  sorry

/-- **Theorem 3.** Let `φ₀, φ₁, …` be an orthonormal basis of `L²(M)` of eigenfunctions,
`-Δφ_i = lam_i φ_i`, `0 = lam₀ < lam₁ ≤ ⋯`, and let `f = ∑_{lam_k ≥ L} a_k φ_k ∈ L²(M)`, `L > 0`.
Then `W₁(f⁺, f⁻) ≤ (C / √L) ‖f‖₁`, where `C` depends only on `M`. The convergence of
the series in `L²` includes that `f ∈ L²(M)`. The hypothesis
`SoggeKernelEstimate` is the estimate (20), quoted from Sogge. -/
theorem theorem3 (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V)
    (hS : SoggeKernelEstimate d V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam →
      ∀ L : ℝ, 0 < L → ∀ (f : M → ℝ) (a : ℕ → ℝ), (∀ k, lam k < L → a k = 0) →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ f x - ∑ k ∈ Finset.range n, a k * φ k x) 2 V) atTop
        (𝓝 0) →
      transportCost V f ≤
        ENNReal.ofReal (C / √L * ∫ x, |f x| ∂V) := by
  sorry

/-- **The consequence of Theorems 2 and 3**: if `-Δφ = L φ` with `L > 0`, then
`H^{d-1}(Z(φ)) ≥ c √L (‖φ‖₁ / ‖φ‖_∞)^{2 - 1/d}`. -/
theorem hausdorffMeasure_zeroSet_ge (hd : 0 < d) {V : Measure M} (hV : IsRiemannianVolume d V)
    (hS : SoggeKernelEstimate d V) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℝ) (φ : C(M, ℝ)), 0 < L → IsLaplaceEigenfunction d φ L →
      ENNReal.ofReal (c * √L * ((∫ x, |φ x| ∂V) / ‖φ‖) ^ (2 - 1 / d : ℝ)) ≤
        μHE[d - 1] (zeroSet φ) := by
  sorry

end VasersteinUncertainty
