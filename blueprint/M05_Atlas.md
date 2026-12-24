# M05: spaces covered by boxes (`Atlas`)
`B = unitBox d`, `b(x,l) = closedBall x (l/2) ∩ B`, `S = A.cube k x l = ψ_k(b(x,l))`.

* `isCompact_cube`: continuous image of a compact set. `compactSpace`: `univ = ⋃ψ_k(B)`. `isFiniteMeasure`: `V(ψ_k(B)) ≤ Λ`, finite sum.
* `measure_cube_bounds`: `b(x,l) = ∏[max(x_i-l/2,0),min(x_i+l/2,1)]`; for `x_i ∈ [0,1]`, `l ≤ 2`, each side is in `[l/2,l]` (the three cases: `x_i+l/2 ≤ 1`; `x_i-l/2 ≥ 0`; neither, side `1 ≥ l/2` and `1 ≤ l`). `Real.volume_Icc_pi`; `volume_le`, `measure_image_le`.
  Keep the fact on the sides as a lemma: it is the hypothesis of `exists_isoperimetric_box`.
* `measure_eq_zero_of_hausdorffMeasure_ne_top` (proved in the review rv2, for any `Z`): `Z_k = {u ∈ B : ψ_k(u) ∈ Z}` is closed. The inverse of `ψ_k` is `Λ`-Lipschitz on `ψ_k(B)`, so `μH[n](Z_k) ≤ Λ^nμH[n](Z) < ∞` (`LipschitzOnWith.hausdorffMeasure_image_le` for the inverse, or `AntilipschitzWith.hausdorffMeasure_preimage_le` for the restriction to the subtype `B`). So `|Z_k| = μH[n+1](Z_k) = 0`, `V(Z∩ψ_k(B)) = 0`.
* `exists_isoperimetric_cube`: apply M04 to `g = f∘ψ_k` in `b(x,l)`. `V(S∩{f>0}) ≤ Λ|{g>0}|`, so both volumes in the box are positive, `min(V…) ≤ Λ min(|…|)`, `μH[n]({g=0}) ≤ Λ^nμH[n](S∩Z(f))`. `C' = Λ^{n/(n+1)}Λ^nC`, made positive.

* `exists_isoperimetric` (the whole space). Let `S_k = ψ_k(B)` (the cube with `x` = centre of `B`, `l = 1`, or `l = 2`), `N = #κ` (`N ≥ 1` since `V ≠ 0`), `C` the constant of the previous result, `V₀ = V(M) < ∞`,
  `η = min{V(S_j∩S_k) : V(S_j∩S_k) > 0}` over the finite set of pairs (`(j,j)` counts, so it is not empty: `V(S_j) ≥ Λ^{-1}`), `0 < η ≤ V₀`. Let `a = min(V{f>0},V{f<0}) > 0`, `μ_k = min(V(S_k∩{f>0}),V(S_k∩{f<0}))`. We may assume `μH[n](Z) < ∞`, so `V(Z) = 0`.
  *Case 1: some `μ_k ≥ η/2`.* Then `μ_k > 0` and `CμH[n](Z) ≥ μ_k^{n/(n+1)} ≥ (η/2)^{n/(n+1)} ≥ (η/(2V₀))^{n/(n+1)}a^{n/(n+1)}`, as `a ≤ V₀`.
  *Case 2: all `μ_k < η/2`.* Call `k` positive if `V(S_k∩{f<0}) < η/2`, negative if `V(S_k∩{f>0}) < η/2`. Each `k` is positive or negative. If `V(S_j∩S_k) > 0`, one cannot have `j` positive and `k` negative: `η ≤ V(S_j∩S_k) ≤ V(S_j∩{f<0})+V(S_k∩{f>0}) < η`. In particular (`j = k`) no `k` is both.
  By `chain` (induction on `ReflTransGen`) all the `k` are of the same sign, say positive. Then `μ_k = V(S_k∩{f<0})` (otherwise `V(S_k∩{f>0}) < η/2` too), so `a ≤ V{f<0} ≤ ∑μ_k`, and some `μ_k ≥ a/N > 0`: `CμH[n](Z) ≥ (a/N)^{n/(n+1)}`.
* `exists_measure_closedBall_le`: `V(B(x,s)) ≤ ∑_kV(ψ_k({u ∈ B : ψ_k(u) ∈ B(x,s)}))`. Two points `u,v` of the `k`-th set have `|u-v| ≤ Λ·2s`, so it is empty or inside `closedBall u₀ (2Λs)`, of volume `(4Λs)^d`. `C = #κ·Λ(4Λ)^d`.

## Implementation notes
* `exists_isoperimetric` is split: `exists_box_rpow_le` (one box carries a fixed part of `min(V{f>0}, V{f<0})^p`), with
  `forall_min_eq_of_lt` (Case 2: all boxes have the same small sign) and `exists_le_card_mul` (pigeonhole). `V(M)` does not enter the
  definition of `η` (the minimum over an empty family would be `∞`), so the case `V = 0` needs no separate treatment.
* New public lemmas, used also by `Selection` and `LowerBounds`: `countable_of_pairwiseDisjoint_closedBall`, `unitBox_subset_closedBall`,
  `BoxAtlas.pairwiseDisjoint_cube`, `BoxAtlas.measure_cube_inter_ne_top`. The injectivity of the maps is `BoxAtlas.injOn_ψ`.
