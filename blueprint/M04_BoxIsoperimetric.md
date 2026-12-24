# M04: the isoperimetric inequality (10) in a box (`BoxIsoperimetric`)
`[P]` quotes (10) for cubes from three papers. We need it only for `K = {g > 0}`, with `Z = {g = 0}` instead of `∂K`, and for boxes `b = Icc a b` with sides `l_i = b_i-a_i ∈ [l/2,l]`. The proof is elementary. `d = n+1`, distance of the maximum.
Let `A = {g>0}`, `B = {g<0}`, `Z = {g=0}` in the box, `h = μH[n](Z)`, `L_i = lineSet a b Z i`.

**`volume_lineSet_le`** (proved in the review rv1)**.** Let `π_i : ℝ^{n+1} → ℝ^n` forget the coordinate `i` (`Fin.removeNth i`, `x ∘ i.succAbove`): `1`-Lipschitz for the maximum. `P_i = π_i(Z)` is compact and `|P_i| = μH[n](P_i) ≤ h` (`hausdorffMeasure_pi_real`, `LipschitzWith.hausdorffMeasure_image_le`). `L_i ⊆ {u : u_i ∈ [a_i,b_i], π_i(u) ∈ P_i}`, whose volume is `l_i|P_i|` (`MeasureTheory.volume_preserving_piFinSuccAbove`).

**`volume_mul_volume_le`.** For `u ∈ A`, `v ∈ B` and `0 ≤ i ≤ n+1` let `w_i = (v_0,…,v_{i-1},u_i,…,u_n)` (in the box): `w_0 = u`, `w_{n+1} = v`. Since `g(w_0) > 0 > g(w_{n+1})` there is `i ≤ n` with `g(w_i) > 0 ≥ g(w_{i+1})`. These points differ only in the coordinate `i`; `g` is continuous on the segment, so it has a zero there: `w_i ∈ L_i`.
So `A×B ⊆ ⋃_{i≤n}{(u,v) ∈ b×b : w_i(u,v) ∈ L_i}`. The map `T_i(u,v) = (w_i, w_i')`, `w_i' = (u_0,…,u_{i-1},v_i,…,v_n)`, exchanges the first `i` coordinates of `u` and `v`: it is a measurable involution that preserves `volume ×ˢ volume`, and `b×b`. (Proof: with `MeasurableEquiv.arrowProdEquivProdArrow`, `volume_measurePreserving_arrowProdEquivProdArrow`, it is the product over `j` of `id` or `swap` of `ℝ×ℝ`, `measurePreserving_pi`.)
So the `i`-th set is `T_i⁻¹(L_i ×ˢ b)` up to the condition on the box, of measure `≤ |L_i||b|`. `Measure.prod_prod`, `measure_iUnion_fintype_le`. No measurability of `L_i` is needed if one uses that `T_i` is a measurable equivalence (`MeasurePreserving.measure_preimage_equiv`); `Measure.prod_prod` holds for all sets.

**`exists_isoperimetric_box`.** If `h = ∞`, trivial (`C > 0`). Let `h < ∞`. Then `μH[n+1](Z) = 0` (`hausdorffMeasure_zero_or_top`), i.e. `|Z| = 0`, so `|A|+|B| = |b|`. By symmetry (`-g`) let `α = |A| ≤ |B|`; `|B| ≥ |b|/2`, `0 < |b| < ∞`.
(1) `α ≤ 2∑_i|L_i| ≤ 2(n+1)lh`.
(2) *Case `n = 0`*: `A, B ≠ ∅`, so `Z ≠ ∅` (intermediate value; or `h = 0` contradicts (1)), and `h ≥ 1` (`Measure.one_le_hausdorffMeasure_zero_of_nonempty`); the left side is `α^0 = 1`.
(3) *Case `n ≥ 1`*. Let `φ = ∑_j l_j^{-1}1_{L_j} + (2/l)1_A`. Then `∫φ ≤ ∑_j|P_j| + 2α/l ≤ (n+1)h+4(n+1)h = 5(n+1)h`.
For `u ∈ A` and every `i`: `∫φ(update u i t)dt ≥ 1`. Indeed if `u ∈ L_i`, then `update u i t ∈ L_i` for all `t ∈ [a_i,b_i]`, so the integral is `≥ l_i^{-1}l_i`. If `u ∉ L_i`, then `g ≠ 0` on the segment through `u`, `g > 0` at `u`, so the segment is in `A` and the integral is `≥ (2/l)l_i ≥ 1`.
With `p = (n+1)/n`: `α ≤ ∫∏_i(∫φ(update u i t)dt)^{1/n}du ≤ (∫φ)^p ≤ (5(n+1)h)^{(n+1)/n}` by `MeasureTheory.lintegral_prod_lintegral_pow_le` (the grid-lines lemma of the Gagliardo-Nirenberg inequality; `#ι-1 = n`). Raise to `n/(n+1)`: `C = 5(n+1)`.
(`L_j` is closed: it is the box intersected with `π_j⁻¹(P_j)`; `A` is relatively open in the box, so measurable.)

## Implementation notes
* (10) is proved in `rpow_volume_pos_le` (private) for `|{g > 0}| ≤ |{g < 0}|`; its steps are the
  private lemmas `volume_pos_le_sum_lineSet` (1), `measurableSet_lineSet`,
  `one_le_lintegral_gridDensity`, `lintegral_gridDensity_le` and `volume_le_rpow_lintegral` (3).
* The points `w_i` are `mix i u v`; the exchange `T_i` is `exists_measurePreserving_mix`.
* The intermediate value argument, used twice, is `mem_lineSet_zero`.
