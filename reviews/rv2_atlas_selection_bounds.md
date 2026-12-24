# rv2: Atlas, Selection, LowerBounds, UnitCube (M05-M08)

Status: complete. Sources read: the corrigendum (accepted manuscript) in full; the paper (Early View PDF), p. 1-2 and p. 5-11.
"Lean" = proved or tested without `sorry` in `scratch/rv2_a.lean`, `scratch/rv2_b.lean`; "hand" = checked by hand only.
(`rv2_a.lean` ends with one error on purpose: it tests the name in finding 7.)

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| M05 Atlas | true; no blocker, no major | correct |
| M06 Selection | true; no blocker, no major | correct |
| M07 LowerBounds | true; no blocker, no major | correct, but a named lemma does not exist and two steps are missing (7, 8, 9) |
| M08 UnitCube | true, faithful to Theorem 1 | correct, one wrong lemma name (10) |

The statements can be frozen after 1-5, which only remove hypotheses.

## Findings: statements (all minor)
1. `measure_eq_zero_of_hausdorffMeasure_ne_top`: `hZ : IsClosed Z` is not needed, and `[Finite κ]` can be `[Countable κ]`. Complete Lean proof: `RV2.f1`; it applies `measure_image_le` to `toMeasurable volume Z_k ∩ unitBox (n+1)`. Fix: drop `hZ`; the proof can be copied.
2. `continuousOn_posVol_cube`: `[Finite κ]`, `hx`, `hf`, `[BorelSpace M]` are not needed. Lean (`RV2.f2`): for every set `P`, every `x`, `l`, `l'`, `V(S_l' ∩ P) ≤ V(S_l ∩ P) + Λ|closedBall x (l'/2) \ closedBall x (l/2)|`. The passage from this to continuity is by hand (`V(S_l) ≤ Λ|B| < ∞` for each `k`). Fix: drop the four. Better, state it for `fun l ↦ V.real (A.cube k x l ∩ P)`, which gives `posVol` and `negVol` at once.
3. `exists_side`: `[Finite κ]` and `[BorelSpace M]` are not needed (hand; it follows from 2 and `measure_cube_bounds`). `hx`, `hf`, `hfx` are used. Fix: drop the two.
4. `lemma1`: `hS : MeasurableSet S` is not needed. `A` only provides `IsFiniteMeasure V` and `Nonempty κ`. Complete Lean proof without `hS` and `A`: `RV2.lemma1'`. Fix: drop `hS`; replace `A` by `[IsFiniteMeasure V] [Nonempty κ]`, or keep `A` for convenience. (`hf` could go too, since `∫|f| = 0` gives `f = 0` a.e.; not worth it.)
5. Section variables that are included but not needed (hand): `[BorelSpace M]` in `isCompact_cube`, `compactSpace`, `isFiniteMeasure`, `measure_cube_bounds`, `exists_measure_closedBall_le`; `[CompactSpace M] [Finite κ]` in `exists_mul_sq_le_lintegral_infEDist` (`ν(M) ≤ FΛl^d < ∞` from one box). Fix: `omit … in`.
6. `uncertainty`, `theorem1` (optional): `hd : 0 < d` is removable. For `d = 0` the field `le_dist_of_notMem` makes `M` a subsingleton (Lean: `RV2.f10`), so zero mean gives `f = 0` and both sides are `0`. I recommend keeping `hd`: `d ≥ 1` is implicit in the paper and `μHE[d - 1]` has no meaning for `d = 0`.

## Findings: written proofs (all minor)
7. M07, `uncertainty`: `ENNReal.inner_le_Lp_mul_Lq_tsum` does not exist (Lean: unknown constant). The `tsum` versions are `NNReal.…` and `Real.…_of_nonneg`. Fix: `ENNReal.inner_le_Lp_mul_Lq` on finsets with `tsum_eq_iSup_sum` (`ENNReal.tsum_eq_iSup_sum` is deprecated), or `ENNReal.lintegral_mul_le_Lp_mul_Lq` for `Measure.count`.
8. M07, `proposition3`, `proposition4`: `s.Countable` is not a hypothesis, and the proofs use it (`lintegral_iUnion`) without a reason. Fix: say that it follows from `Set.PairwiseDisjoint.countable_of_nonempty_interior`, as in M06. (`tsum_meas_le_meas_iUnion_of_disjoint` holds for any index type.)
9. M07, `uncertainty`: the last conclusion of `exists_selection` is a real `tsum`, while Propositions 3 and 4 have `tsum` in `[0,∞]`; `ENNReal.ofReal_tsum_of_nonneg` needs `Summable`. Fix: a non-summable `tsum` is `0`, but this one is `≥ (9/10)m/K₀ > 0`, so it is summable (`tsum_eq_zero_of_not_summable`); or add `Summable` to `exists_selection`, where the proof has it.
10. M08: `EuclideanSpace.volume_preserving_measurableEquiv` does not exist. It is `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`.
11. M07, `exists_mul_sq_le_lintegral_infEDist`: `lintegral_eq_lintegral_meas_le` is for real functions, and `infEDist` is `∞` when `S = M`. Simpler, without layer cake: for `a > 0` and `t = a/(2C₁Fl^n)`, `ν{infEDist ≥ t} ≥ a - C₁Fl^nt = a/2`, so `mul_meas_ge_le_lintegral` gives `∫ ≥ a²/(4C₁Fl^n)`: `c = 1/(4C₁) = 1/(16dΛ²)`. If the layer cake of the paper is kept, apply it to `(min(infEDist, T)).toReal`.
12. M06, `continuousOn_posVol_cube`: the injectivity of `ψ_k` is not used, since `ψ(b') \ ψ(b) ⊆ ψ(b' \ b)` always.

## What was checked and is right
**`BoxAtlas`.**
* *Junk values.* `r < 0` in `le_dist_of_notMem` is harmless; `d = 0` forces `M` to have at most one point; `κ` empty forces `M` empty.
* *Monotone in `Λ`.* Every field stays true if `Λ` grows, so a maximum of constants is enough in M09.
* *Unit cube.* One box, `Λ = max(1,√d)`, `le_dist_of_notMem` empty, `chain` by reflexivity.
* *Compact manifolds.* The conclusions of `exists_box_chart` are the fields for one box, with the same shapes. I followed M09 (c)-(f) and the chain argument: `r' ≤ 1/2` needs `d ≥ 1`, which `hd` gives. `chain` needs `M` connected, as M09 says. I did not review the rest of M09.

**M05.**
* `measure_cube_bounds`: the sides are in `[l/2,l]` in the three cases; `hl`, `hl2` are both needed.
* `exists_isoperimetric_cube`: positivity of both volumes is needed only for `n = 0` (`0^0 = 1`). `C' = Λ^{n/(n+1)}Λ^nC`.
* `exists_isoperimetric`: both cases, the use of `V(Z) = 0`, the chain, and `a ≤ V₀`. For `κ` empty it is vacuous (take `C = 1`).
* `exists_measure_closedBall_le`: `C = #κΛ(4Λ)^d`, also for `s = 0` and `d = 0`.

**M06.**
* `exists_side` holds for every real `K`.
* The Besicovitch lemmas have the form that is used (Lean: `#check`), the package may be empty, and `HasBesicovitchCovering (Fin 0 → ℝ)` is found.
* Loss of the cubes that are not full: `m/(10K₀)`. `lemma1`: `1/10`, then `1/9` and `9/10`.

**M07.**
* `proposition3`: `c` is chosen before `f`, `k`, `s`, `l` and depends on `Λ, n, K₀, V₀`. A cube with `l = 2` is the only one. `K ≥ 100`. For `n = 0` it says that each cube has a zero.
* `|E_t| ≤ 2dΛt l^n + 2dΛt l^n`, `C₁ = 4dΛ²`, integral `a²/(2C₁Fl^n)`. `S = M` gives `∞` or `0` correctly.
* `proposition4`: `(8/9)(9/10) = 4/5`, and the factor `1/2` for `s⁺`, `s⁻`. Zero mean is not needed.
* `uncertainty`: the exponent is `1 + n/(n+1) = 2 - 1/d`. If `m = 0` both sides are `0`. No case `0·∞`: both factors are positive when `m > 0`. `μHE[n] = c_nμH[n]` with `0 < c_n < ∞`.

**Faithfulness.** `theorem1` is Theorem 1 of the corrigendum: continuous `f`, zero mean, Euclidean distance, `C` depends only on `d`, no normalization `‖f‖₁ = 1`. For `#κ = V₀ = m = 1`, `balanceConst` and `IsFull` are the constants of the corrigendum. `IsUnbalanced` and `IsFull` have `≤` where (6), (7) and the corrigendum's "full" have strict inequalities; the limit cubes need this. Propositions 3 and 4 are stated for any family of cubes with the properties that the proofs use.

## For NOTEBOOK.md
Already in `fixed/CHANGES.md`: Remark 1; Proposition 3 for the new cubes; the double count in Proposition 4; the constant of the layer; Theorem 2. Two small additions on the corrigendum, p. 2-3:
* "for side length `l = 2` it is balanced" is stated without proof. With `‖f‖₁ = 1` and zero mean, `V_f^± ≥ 1/(2‖f‖_∞)`, so the ratios are at most `2‖f‖_∞`. For a manifold this fails for a single box, hence the alternative `l = 2` in `exists_side`.
* "These cubes cover `Q₀` up to a zero-measure set" uses `V(Z(f)) = 0`, i.e. `H^{d-1}(Z(f)) < ∞`. It is not needed for the mass: `∫_{Z(f)}|f| = 0` always.
