/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.ManifoldDefs
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# The definitions on manifolds and the ones of Tau Ceti

The definitions of the project use only Mathlib. Here we prove that the gradient and the Laplacian
are the ones of Tau Ceti, whose theorems are used in the proofs of Theorems 2 and 3.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace VasersteinUncertainty

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- A smooth metric is continuous. -/
instance isContinuousRiemannianBundle_of_smooth
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 d) (n := ∞)

/-- The gradient is the one of Tau Ceti. -/
theorem gradient_eq_mgradient (φ : M → ℝ) :
    gradient d φ = TauCeti.Manifold.mgradient (𝓡 d) φ := by
  ext x : 1
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.Manifold.inner_mgradient]
  simp [gradient]

/-- The Laplacian is the Laplace–Beltrami operator of Tau Ceti. -/
theorem laplacian_eq_laplaceBeltrami
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] (φ : M → ℝ) (x : M) :
    laplacian d φ x = TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x := by
  rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def, laplacian,
    gradient_eq_mgradient]

end VasersteinUncertainty
