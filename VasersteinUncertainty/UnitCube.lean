/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VasersteinUncertainty.LowerBounds

/-!
# Theorem 1

The unit cube `Q₀ = [0, 1]^d`, with the Euclidean distance and the Lebesgue measure, is covered by
one box: the identity `[0, 1]^d → Q₀`, which changes the distance of the maximum into the Euclidean
one with constants `1` and `max 1 √d`. Theorem 1 of Carroll, Massaneda and Ortega-Cerdà (in the
form of the corrigendum) is then `BoxAtlas.uncertainty`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VasersteinUncertainty

/-- The unit cube is compact. -/
instance compactSpace_unitCube (d : ℕ) : CompactSpace (unitCube d) := by
  refine isCompact_iff_compactSpace.1 ?_
  have h : unitCube d = (EuclideanSpace.equiv (Fin d) ℝ).symm '' Icc 0 1 := by
    ext x
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    simp [unitCube, Pi.le_def, forall_and]
  rw [h]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- The unit cube is a product of intervals. -/
theorem unitCube_eq_preimage (d : ℕ) :
    unitCube d = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
  ext x
  simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi]

/-- The unit cube is a measurable set. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isCompact_iff_compactSpace.2 (compactSpace_unitCube d)).isClosed.measurableSet

/-- The Lebesgue measure of the unit cube is finite. -/
instance isFiniteMeasure_cubeVolume (d : ℕ) : IsFiniteMeasure (cubeVolume d) := by
  refine ⟨?_⟩
  rw [cubeVolume, comap_subtypeVal_apply (measurableSet_unitCube d), image_univ,
    Subtype.range_coe]
  exact (isCompact_iff_compactSpace.2 (compactSpace_unitCube d)).measure_lt_top

/-- The unit cube is covered by one box. -/
theorem nonempty_boxAtlas_unitCube (d : ℕ) :
    Nonempty (BoxAtlas d (unitCube d) (cubeVolume d) Unit) := by
  classical
  have mem : ∀ u : Fin d → ℝ, WithLp.toLp 2 u ∈ unitCube d ↔ u ∈ unitBox d := fun u ↦ by
    simp [unitCube, unitBox, Pi.le_def, forall_and]
  have h0 : WithLp.toLp 2 (0 : Fin d → ℝ) ∈ unitCube d :=
    (mem 0).2 ⟨le_rfl, zero_le_one⟩
  let ψ : (Fin d → ℝ) → unitCube d := fun u ↦
    if h : u ∈ unitBox d then ⟨WithLp.toLp 2 u, (mem u).2 h⟩ else ⟨_, h0⟩
  have hψ : ∀ u ∈ unitBox d, (ψ u : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 u :=
    fun u hu ↦ by simp [ψ, hu]
  have hsurj : ψ '' unitBox d = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    have hy : WithLp.ofLp y.val ∈ unitBox d := (mem _).1 y.property
    exact ⟨_, hy, Subtype.ext (by rw [hψ _ hy, WithLp.toLp_ofLp])⟩
  set Λ : ℝ≥0 := max 1 ((d : ℝ≥0) ^ (1 / 2 : ℝ)) with hΛ
  have hΛ1 : (1 : ℝ≥0) ≤ Λ := le_max_left _ _
  have hΛ1' : (1 : ℝ≥0∞) ≤ Λ := by exact_mod_cast hΛ1
  have hlip : LipschitzWith Λ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    refine (PiLp.lipschitzWith_toLp 2 fun _ : Fin d ↦ ℝ).weaken ?_
    simp [hΛ]
  have hdist : ∀ u v : Fin d → ℝ, dist u v ≤ dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) :=
    fun u v ↦ by
      simpa using (PiLp.lipschitzWith_ofLp 2 fun _ : Fin d ↦ ℝ).dist_le_mul
        (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have hvol : ∀ s ⊆ unitBox d, MeasurableSet s → cubeVolume d (ψ '' s) = volume s := by
    intro s hs hsm
    have himg : Subtype.val '' (ψ '' s) = WithLp.ofLp ⁻¹' s := by
      rw [image_image]
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [hψ u (hs hu)] using hu
      · intro hy
        exact ⟨_, hy, by simp [hψ _ (hs hy)]⟩
    rw [cubeVolume, (MeasurableEmbedding.subtypeVal (measurableSet_unitCube d)).comap_apply, himg]
    exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hsm.nullMeasurableSet
  refine ⟨{
    ψ := fun _ ↦ ψ
    Λ := Λ
    Λ_pos := zero_lt_one.trans_le hΛ1
    lipschitzOnWith := fun _ u hu v hv ↦ ?_
    dist_le := fun _ u hu v hv ↦ ?_
    le_dist_of_notMem := fun _ _ _ _ _ y hy ↦ absurd (hsurj ▸ mem_univ y) hy
    iUnion_eq := by rw [iUnion_const, hsurj]
    measure_image_le := fun _ s hs hsm ↦ ?_
    volume_le := fun _ s hs hsm ↦ ?_
    chain := fun _ _ ↦ Relation.ReflTransGen.refl }⟩
  · rw [Subtype.edist_eq, hψ u hu, hψ v hv]
    exact hlip u v
  · rw [Subtype.dist_eq, hψ u hu, hψ v hv]
    exact (hdist u v).trans (le_mul_of_one_le_left dist_nonneg (by exact_mod_cast hΛ1))
  · rw [hvol s hs hsm]
    exact le_mul_of_one_le_left' hΛ1'
  · rw [hvol s hs hsm]
    exact le_mul_of_one_le_left' hΛ1'

/-- **Theorem 1** (Theorem 1 of the corrigendum). For every continuous function `f` on
`Q₀ = [0, 1]^d` with zero mean,
`W₁(f⁺, f⁻) H^{d-1}(Z(f)) (‖f‖_∞ / ‖f‖₁)^{2 - 1/d} ≥ C ‖f‖₁`, with `C > 0` that depends only on
`d`. -/
theorem theorem1 {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C(unitCube d, ℝ), ∫ x, f x ∂cubeVolume d = 0 →
      ENNReal.ofReal (C * ∫ x, |f x| ∂cubeVolume d) ≤
        transportCost (cubeVolume d) f * μHE[d - 1] (zeroSet f) *
          ENNReal.ofReal ((‖f‖ / ∫ x, |f x| ∂cubeVolume d) ^ (2 - 1 / d : ℝ)) := by
  obtain ⟨A⟩ := nonempty_boxAtlas_unitCube d
  exact A.uncertainty hd

end VasersteinUncertainty
