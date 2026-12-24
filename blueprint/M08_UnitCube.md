# M08: Theorem 1 (`UnitCube`)
* `compactSpace_unitCube`: `unitCube d` is closed and bounded in `EuclideanSpace` (or the image of `Icc 0 1` by the homeomorphism `EuclideanSpace.equiv`); `isCompact_iff_compactSpace`. Use only Mathlib and `Defs`: the proof is copied in the comparator file.
* `nonempty_boxAtlas_unitCube`: `ψ(u) = ` the point of coordinates `u` for `u ∈ B`, any point otherwise. `‖x‖_∞ ≤ ‖x‖₂ ≤ √d‖x‖_∞`, `Λ = max(1,√d)`. `ψ(B)` is everything, so `le_dist_of_notMem` is empty. `V(ψ(s)) = |s|`: `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `PiLp.volume_preserving_ofLp` and `Measure.comap_apply` for the measurable embedding of the subtype. `chain`: reflexivity.
* `theorem1`: `BoxAtlas.uncertainty`.

## Implementation notes
* New public results for the cube: `unitCube_eq_preimage`, `measurableSet_unitCube` and the
  instance `isFiniteMeasure_cubeVolume` (used by `Example`).
