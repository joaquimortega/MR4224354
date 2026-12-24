# M07: Propositions 3 and 4, end of the proof (`LowerBounds`)
`d = n+1`, `S_x = A.cube k x (l x)`, `K = 100K₀V₀F/m`.

In Propositions 3 and 4 `s` is countable by `Set.PairwiseDisjoint.countable_of_nonempty_interior`.

**`proposition3`.** If `μH[n](Z) = ∞`, trivial. Else `V(Z) = 0` (M05). `m > 0`, `F > 0`.
*Case 1: some `x ∈ s` has `l(x) = 2`.* `closedBall x 1 ⊇ B` contains all the centres, so by disjointness `s = {x}` and the sum is `2^n`. As `∫f = 0`: `m/2 = ∫f⁺ ≤ FV{f>0}`, and the same for `f⁻`; so `min(V{f>0},V{f<0}) ≥ m/(2F) > 0`, and `exists_isoperimetric` gives `CμH[n](Z) ≥ (m/(2F))^{n/(n+1)}`.
*Case 2: all in the limit case.* For `x ∈ s`: `V(S_x) = V⁺+V⁻` (as `V(Z) = 0`), and the smaller of them is `V(S_x)/(K+1)` (`K ≥ 1`) `≥ V(S_x)/(2K) ≥ (l/2)^{n+1}/(2KΛ)`. By `exists_isoperimetric_cube`: `CμH[n](S_x∩Z) ≥ ((l/2)^{n+1}/(2KΛ))^{n/(n+1)} = c l^n(m/F)^{n/(n+1)}`, where `c` depends on `Λ, n, K₀, V₀`.
The sets `S_x∩Z` are disjoint (`ψ_k` injective on `B`), compact and countably many: `∑μH[n](S_x∩Z) ≤ μH[n](Z)` (`tsum_meas_le_meas_iUnion_of_disjoint`).

**`exists_mul_sq_le_lintegral_infEDist`** (`[P]` p. 9-10). Let `u ∈ b = closedBall x (l/2) ∩ B`, `t > 0`, and suppose `infEDist(ψ_k(u),Sᶜ) < t`. Then `u ∈ E_t = {u ∈ b : ‖u-x‖ > l/2-Λt} ∪ ⋃_i{u ∈ b : u_i < Λt or u_i > 1-Λt}`. Indeed let `z ∉ S`, `dist(ψ_k(u),z) < t`.
If `z = ψ_k(v)`, `v ∈ B`, then `v ∉ closedBall x (l/2)` and `‖u-v‖ ≤ Λdist < Λt`: first set. If `z ∉ ψ_k(B)`: if `u` is not in the second set, `closedBall u (Λt) ⊆ B`, and `le_dist_of_notMem` gives `Λt ≤ Λdist < Λt`, a contradiction.
Volume: `|E_t| ≤ (l^d-(l-2Λt)₊^d) + 2dΛt·l^n ≤ 4dΛt·l^n` (Bernoulli: `one_add_mul_le_pow`; the sides of `b` are `≤ l`). So `ν{infEDist < t} ≤ F·V(ψ_k(E_t)) ≤ C₁Ft l^n`, `C₁ = 4dΛ²`.
Let `a = ν(M) = ν(S)`; `a < ∞` since `V(S) ≤ Λl^d`. If `a = 0`, nothing. Let `t = a/(2C₁Fl^n)`: `ν{infEDist ≥ t} ≥ a-C₁Fl^nt = a/2`, and by Markov's inequality (`mul_meas_ge_le_lintegral`, `infEDist` is continuous) `∫infEDist dν ≥ ta/2 = a²/(4C₁Fl^n)`. So `c = 1/(4C₁)`.
(The paper uses the formula with the distribution function and gets `a²/(2C₁Fl^n)`. Markov's inequality is enough, and it needs no care when `S = M`, where `infEDist = ∞`.)

**`proposition4`.** Let `ρ` be a coupling of `f⁺dV`, `f⁻dV`. Write `s = s⁺∪s⁻` according to the side of `IsUnbalanced`. Let `x ∈ s⁺`, `S = S_x`, `ν(A) = ρ((A∩S)×Sᶜ)`: `ν ≤ f⁺V|_S ≤ F V|_S`. As in (16): `ν(S) = ρ(S×M)-ρ(S×S) ≥ ∫_Sf⁺-∫_Sf⁻ ≥ (8/9)∫_Sf⁺ ≥ (4/5)∫_S|f|` (`lemma1`; `ρ(S×S) ≤ ρ(M×S) = ∫_Sf⁻`).
So `∬_{S×Sᶜ}d(y,z)dρ ≥ ∫infEDist(y,Sᶜ)dν ≥ c(4/5)²(∫_S|f|)²/(Fl^n)`. The sets `S_x×M`, `x ∈ s⁺`, are disjoint: the sum over `s⁺` is `≤ ∬d dρ`. For `x ∈ s⁻` the same with `M×S_x` (use `ρ.map swap` and `-f`), and the sum over `s⁻` is `≤ ∬d dρ`.
Together `∑_{x∈s} ≤ 2∬d dρ`. (`[P]` adds the sets `Q_i×Q₀` for all `i ∈ F`, but for `i ∈ F⁻` one has to take `Q₀×Q_i`, and `Q_i×Q_j` is then counted twice. Hence the factor `1/2`.)

**`uncertainty`.** If `m = 0` the left side is `0`. Else `exists_selection`, `K₀`: with `a_x = ∫_{S_x}|f|`, Cauchy-Schwarz: `((9/10)m/K₀)² ≤ (∑a_x)² ≤ (∑a_x²/l_x^n)(∑l_x^n) ≤ (F W₁/c₄)·(μH[n](Z)/(c₃(m/F)^{n/(n+1)}))`.
In `[0,∞]` use `ENNReal.inner_le_Lp_mul_Lq` on finite sets (`p = q = 2`) and `tsum_eq_iSup_sum`, or `ENNReal.lintegral_mul_le_Lp_mul_Lq` for `Measure.count`; `ENNReal.ofReal_tsum_of_nonneg` with the `Summable` of `exists_selection`. So `W₁μH[n](Z) ≥ c m²F^{-1}(m/F)^{n/(n+1)} = c m(m/F)^{1+n/(n+1)}`, and `1+n/(n+1) = 2-1/d`. If one factor is `∞`: `W₁ > 0` and `μH[n](Z) > 0` by the two propositions, so the product is `∞` and nothing is left to prove.
Finally `μHE[n] = c_nμH[n]`.

## Implementation notes
* `proposition3` is split: `mul_le_min_of_isThreshold` and `ofReal_le_hausdorffMeasure_of_isThreshold` (limit case), `ofReal_le_measure_pos` and
  `ofReal_le_hausdorffMeasure_of_integral_eq_zero` (whole box), `eq_singleton_of_side_eq_two`. The constant `E` is the private `limitConst`.
* `proposition4`: `tsum_le_lintegral_of_coupling` uses `ofReal_le_setLIntegral_edist` (one cube), `ofReal_le_coupling_compl` (inequality (16)),
  `map_fst_restrict_le` and `posMeasure_apply_eq_ofReal`. The layer estimate of one cube is `measure_infEDist_lt_le`.
* The product estimate of the layer is `TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub` (no Bernoulli), and Cauchy-Schwarz is
  `TauCeti.sq_tsum_le_tsum_inv_mul_tsum_mul_sq`, in `ofReal_sq_le_tsum_mul_tsum`.
* The private copies `injOn_psi`, `pairwiseDisjoint_cube`, `countable_of_pairwiseDisjoint_cubes` are gone: `BoxAtlas.injOn_ψ`,
  `BoxAtlas.pairwiseDisjoint_cube`, `countable_of_pairwiseDisjoint_closedBall` of `Atlas`.
