/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.Defs

/-!
# Definitions on Riemannian manifolds

The volume, the eigenfunctions of the Laplacian and the kernel `B_L` of Theorems 2 and 3. The
manifold `M` has dimension `d` and no boundary; its tangent spaces carry a smooth Riemannian
metric, and the distance of `M` is the one induced by the metric (`IsRiemannianManifold`).

The definitions use only Mathlib. The volume and the Laplacian are the ones of Tau Ceti, see
`isRiemannianVolume_riemannianVolume` and `laplacian_eq_laplaceBeltrami`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

namespace VasersteinUncertainty

section Volume

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- The matrix `g_ij` of the metric in the coordinates of the chart at `α`, at the point of
coordinates `y`. -/
def metricMatrix (α : M) (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.gram ℝ fun i ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) (extChartAt (𝓡 d) α).symm y
    (EuclideanSpace.single i (1 : ℝ))

/-- `V` is the volume form of the metric, as a measure: in the coordinates of every chart
`dV = √det(g_ij) dy`. This determines `V`, see `IsRiemannianVolume.eq_riemannianVolume`. -/
def IsRiemannianVolume [MeasurableSpace M] (V : Measure M) : Prop :=
  ∀ (α : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) α).source →
    V s = ∫⁻ y in extChartAt (𝓡 d) α '' s, ENNReal.ofReal √(metricMatrix d α y).det

end Volume

section Laplace

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- A smooth metric is of class `C¹`. -/
instance isContMDiffRiemannianBundle_one :
    IsContMDiffRiemannianBundle (𝓡 d) 1 (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The gradient of `φ` at `x`: the tangent vector that represents the differential of `φ`. -/
def gradient (φ : M → ℝ) (x : M) : TangentSpace (𝓡 d) x :=
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 d) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 d) x)
  (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 d) x)).symm (mvfderiv (𝓡 d) φ x)

/-- The Laplace–Beltrami operator `Δ = div grad` of the smooth manifold `M`. The divergence of a
vector field is the trace of its Levi-Civita covariant derivative. -/
def laplacian (φ : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace (𝓡 d) x)
    (CovariantDerivative.leviCivitaConnection (𝓡 d) M (gradient d φ) x).toLinearMap

/-- A smooth function `φ` with `-Δφ = lam φ`. -/
structure IsLaplaceEigenfunction (φ : M → ℝ) (lam : ℝ) : Prop where
  /-- `φ` is smooth. -/
  contMDiff : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ
  /-- The equation `-Δφ = lam φ`. -/
  neg_laplaceBeltrami : ∀ x, -laplacian d φ x = lam * φ x

/-- `φ₀, φ₁, …` is an orthonormal basis of `L²(V)` of eigenfunctions, `-Δφ_i = lam_i φ_i`, with
`0 = lam₀ < lam₁ ≤ lam₂ ≤ ⋯`. -/
structure IsLaplaceEigenbasis [MeasurableSpace M] (V : Measure M) (φ : ℕ → M → ℝ) (lam : ℕ → ℝ) :
    Prop where
  /-- Every `φ_i` is an eigenfunction. -/
  eigenfunction : ∀ i, IsLaplaceEigenfunction d (φ i) (lam i)
  /-- The functions are orthonormal. -/
  orthonormal : ∀ i j, ∫ x, φ i x * φ j x ∂V = if i = j then 1 else 0
  /-- The system is complete in `L²(V)`. -/
  complete : ∀ g : M → ℝ, MemLp g 2 V → (∀ i, ∫ x, g x * φ i x ∂V = 0) → g =ᵐ[V] 0
  /-- `lam₀ = 0`. -/
  lam_zero : lam 0 = 0
  /-- `lam₁ > 0`. -/
  lam_one_pos : 0 < lam 1
  /-- The eigenvalues are in increasing order. -/
  monotone : Monotone lam

end Laplace

section Kernel

/-- The cut-off functions of the proof of Theorem 3: `a` is smooth and decreasing, `a = 1` on
`[0, 1/4]` and `a = 0` on `[3/4, 1]`. (The function is extended to `ℝ` by constants.) -/
structure IsCutoff (a : ℝ → ℝ) : Prop where
  /-- `a` is smooth. -/
  contDiff : ContDiff ℝ ∞ a
  /-- `a` is decreasing. -/
  antitone : Antitone a
  /-- `a(t) = 1` for `t ≤ 1/4`. -/
  eq_one : ∀ t ≤ 1 / 4, a t = 1
  /-- `a(t) = 0` for `t ≥ 3/4`. -/
  eq_zero : ∀ t, 3 / 4 ≤ t → a t = 0

/-- The kernel `B_L(x, y) = ∑_{lam_i < L} a(lam_i / L) φ_i(x) φ_i(y)`. The sum is finite, because
`lam_i → ∞`, see `IsLaplaceEigenbasis.finite_setOf_lt`. -/
def bernsteinKernel {M : Type*} (a : ℝ → ℝ) (φ : ℕ → M → ℝ) (lam : ℕ → ℝ) (L : ℝ) (x y : M) : ℝ :=
  ∑ᶠ (i : ℕ) (_ : lam i < L), a (lam i / L) * φ i x * φ i y

variable (d : ℕ) {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- **The estimate (20)**, as the paper quotes it from C. D. Sogge, *On the convergence of Riesz
means on compact manifolds*, Ann. of Math. 126 (1987), Lemma 2.1: for every `N` there is `C_N`
such that `|B_L(x, y)| ≤ C_N L^{d/2} / (1 + √L d(x, y))^N` for all `x, y ∈ M`. The constant depends
on `M`, on the cut-off and on `N`, not on the basis. The estimate cannot hold as `L → 0`, where
`B_L` is a positive constant; it is stated for `L ≥ lam₁`, which is enough. This is a hypothesis of
Theorem 3; it is the only result that is quoted and not proved. It is used for one cut-off function
and `N = d + 2`. -/
def SoggeKernelEstimate [MeasurableSpace M] (V : Measure M) : Prop :=
  ∀ a : ℝ → ℝ, IsCutoff a → ∀ N : ℕ, ∃ C : ℝ, ∀ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ),
    IsLaplaceEigenbasis d V φ lam → ∀ L : ℝ, lam 1 ≤ L → ∀ x y : M,
      |bernsteinKernel a φ lam L x y| ≤ C * L ^ ((d : ℝ) / 2) / (1 + √L * dist x y) ^ N

end Kernel

end VasersteinUncertainty
