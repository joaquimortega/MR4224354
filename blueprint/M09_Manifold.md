# M09: Theorem 2 (`Manifold`)
`E = EuclideanSpace ℝ (Fin d)`, `e = extChartAt (𝓡 d) p`, open target. Tau Ceti: `Geometry/Manifold/Riemannian/{Distance,VolumeDensity/*}`.

* `isRiemannianVolume_riemannianVolume`, `stdChartVolumeDensity_eq_sqrt_det_metricMatrix`: proved in the review rv3.
* `eq_riemannianVolume`: both measures agree on the measurable subsets of each chart source; `eq_riemannianVolume_iff` with `Measure.ext`, or a finite cover by charts (`Measure.ext_of_...`).
* `preconnectedSpace_of_isRiemannianManifold`: proved in the review rv3.
* `exists_box_chart`. (a) There is `ρ > 0` such that `closedBall p ρ` is in the chart source and `‖e(x)-e(y)‖ ≤ C₂dist(x,y)` for `x,y ∈ ball p ρ`. This is `TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt` (`Riemannian/MetricBridge`): take `ball p ρ` inside `U` and the source.
  (b) `closedBall (e p) R₀ ⊆ target`, compact; `e.symm` is `C₁`-Lipschitz there (`IsRiemannianManifold.exists_lipschitzOnWith_extChartAt_symm_of_isCompact`).
  (c) `θ(u) = e(p)+r(2u-1)` (coordinates), `r` so small that `θ(B) ⊆ closedBall (e p) R₀` and `e.symm(θ(B)) ⊆ ball p (ρ/2)`. `ψ = e.symm∘θ`. Lipschitz: composition. Inverse: `‖u-v‖_∞ ≤ (2r)^{-1}‖θu-θv‖₂ ≤ (C₂/(2r))dist(ψu,ψv)`.
  (d) Let `y ∉ ψ(B)`, `closedBall u r' ⊆ B`; `d ≥ 1` gives `r' ≤ 1/2`. If `dist(p,y) ≥ ρ`: `dist(ψu,y) ≥ ρ/2 ≥ ρr'`. Else `v = θ⁻¹(e y) ∉ B`, so `v ∉ closedBall u r'` and `r' < ‖u-v‖_∞ ≤ (C₂/(2r))dist(ψu,y)`.
  (e) Volume: `V(ψ(s)) = ∫_{θ(s)}√det g ≤ M'|θ(s)| = M'(2r)^d|s|`, and `≥ m'(2r)^d|s|`, where `0 < m' ≤ √det g ≤ M'` on the compact set `θ(B)`: the density is continuous and positive on the chart target (`continuousOn_chartVolumeDensity_extChartAt_symm`, `chartVolumeDensity_pos`, for the density of `finBasis`; pass to `metricMatrix` with `stdChartVolumeDensity_eq_sqrt_det_metricMatrix` and `finBasisAddHaarFactor_pos`). `ψ(s) = e.source ∩ e⁻¹(θ(s))` is measurable by `ContinuousOn.measurableSet_preimage_inter`. The scaling of the volume uses `PiLp.volume_preserving_toLp`. 
  (f) `ψ(interior B) = e.symm(θ(interior B))` is open (`isOpen_extChartAt_preimage'`) and contains `p = ψ(1/2,…,1/2)`.
* `exists_boxAtlas`: `M` compact: finitely many `p_i` with `⋃interior ψ_i(B) = M`. `Λ = 1+∑C_i` (every condition is monotone in the constant). If `M = ∅`, `N = 0`. **chain**: `O_i = interior ψ_i(B)` open, not empty. Fix `j`; let `J` be the set of indices linked to `j`; `U = ⋃_{J}O_i`, `U' = ⋃_{J^c}O_i` are open and cover `M`. If `O_i∩O_{i'} ≠ ∅` then `V(ψ_i(B)∩ψ_{i'}(B)) > 0` (a nonempty open set has positive volume: its preimage by `ψ_i` contains a nonempty open part of `interior B`, `volume_le`), so `U∩U' = ∅`. `M` is connected and `U ≠ ∅`: `U' = ∅`, `J^c = ∅`.
* `theorem2`: `uncertainty`. (Borel sets: `𝓡 d` has the usual topology.)

## Implementation notes

* `exists_boxAtlas`, chain condition: a nonempty open set has positive volume because `V` is the Riemannian volume, which is positive on open sets (`IsRiemannianVolume.eq_riemannianVolume`); the preimage by `ψ_i` and `volume_le` are not needed.
* `exists_box_chart`: steps (a), (b), (c), (d), (e), (f) are the private lemmas `exists_ball_lipschitzOnWith_extChartAt`, `exists_closedBall_lipschitzOnWith_symm`, `exists_radius`, `le_dist_of_notMem_image`, `exists_measure_image_bounds` (with `exists_density_bounds`) and `mem_interior_image_box`.
* The definitions on manifolds now use only Mathlib; `ManifoldBasic` compares the Laplacian with the one of Tau Ceti (`laplacian_eq_laplaceBeltrami`).
