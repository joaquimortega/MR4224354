/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# An enhanced uncertainty principle for the Vaserstein distance: definitions

T. Carroll, X. Massaneda, J. Ortega-Cerdà, *An enhanced uncertainty principle for the Vaserstein
distance*, Bull. Lond. Math. Soc. 52 (2020), 1158–1173, with its corrigendum, Bull. Lond. Math.
Soc. 53 (2021), 1520–1522.

The transport cost has values in `[0, ∞]`. The Hausdorff measure `H^{d-1}` of the paper is
Mathlib's `μHE[d - 1]`, normalized so that it is the Lebesgue measure on `ℝ^{d-1}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace VasersteinUncertainty

/-! ### Transport -/

section Transport

variable {X : Type*} [MeasurableSpace X]

/-- `ρ` is a transport plan (or coupling) between `μ` and `ν`: its marginals are `μ` and `ν`. -/
structure IsCoupling (ρ : Measure (X × X)) (μ ν : Measure X) : Prop where
  /-- The first marginal is `μ`. -/
  map_fst : ρ.map Prod.fst = μ
  /-- The second marginal is `ν`. -/
  map_snd : ρ.map Prod.snd = ν

/-- The Vaserstein distance `W₁(μ, ν) = inf_ρ ∬ d(x, y) dρ(x, y)`, formula (2). It is defined for
measures with the same total mass; if the masses are different it is `∞`. -/
def vaserstein [PseudoEMetricSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (ρ : Measure (X × X)) (_ : IsCoupling ρ μ ν), ∫⁻ z, edist z.1 z.2 ∂ρ

/-- `ρ` is a signed transport plan between `μ` and `ν`. -/
structure IsSignedCoupling (ρ : SignedMeasure (X × X)) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : Prop where
  /-- The first marginal is `μ`. -/
  map_fst : ρ.map Prod.fst = μ.toSignedMeasure
  /-- The second marginal is `ν`. -/
  map_snd : ρ.map Prod.snd = ν.toSignedMeasure

/-- The cost `inf_ρ ∬ d(x, y)^p d|ρ|(x, y)` over all the signed transport plans, as in
Proposition 1. -/
def signedCost [PseudoEMetricSpace X] (p : ℝ) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : ℝ≥0∞ :=
  ⨅ (ρ : SignedMeasure (X × X)) (_ : IsSignedCoupling ρ μ ν),
    ∫⁻ z, edist z.1 z.2 ^ p ∂ρ.totalVariation

/-- The measure `f⁺ dV`. -/
def posMeasure (V : Measure X) (f : X → ℝ) : Measure X :=
  V.withDensity fun x ↦ ENNReal.ofReal (f x)

/-- The measure `f⁻ dV`. -/
def negMeasure (V : Measure X) (f : X → ℝ) : Measure X :=
  V.withDensity fun x ↦ ENNReal.ofReal (-f x)

/-- The distance `W₁(f⁺, f⁻)` between the measures `f⁺ dV` and `f⁻ dV`. -/
def transportCost [PseudoEMetricSpace X] (V : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  vaserstein (posMeasure V f) (negMeasure V f)

end Transport

/-- The zero set `Z(f)`. -/
def zeroSet {X : Type*} (f : X → ℝ) : Set X := {x | f x = 0}

/-- The unit cube `Q₀ = [0, 1]^d` of `ℝ^d`, with the Euclidean distance. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- The Lebesgue measure `dV` of the unit cube. -/
def cubeVolume (d : ℕ) : Measure (unitCube d) := volume.comap Subtype.val

end VasersteinUncertainty
