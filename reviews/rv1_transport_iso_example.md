# rv1: Defs, Transport, Duality, SignedPlans, BoxIsoperimetric, Example (M01-M04, M11)

STATUS: final. The files reviewed are the ones of commits 0b52e6a (statements) and 662bdd2 (blueprint).

## Verdicts
| Module | Statements true | Faithful | Proof in blueprint | Verdict |
|---|---|---|---|---|
| Defs | yes | yes | - | accept |
| Transport (M01) | yes | yes | correct, one measurability detail | accept after 3, 4 |
| Duality (M02) | yes | yes | correct | accept after 1 (redundant hypotheses) |
| SignedPlans (M03) | yes | yes | correct | accept |
| BoxIsoperimetric (M04) | yes | yes (zero set and boxes instead of `∂K ∩ int Q`) | correct, one wrong lemma name | accept after 2 |
| Example (M11) | yes | yes | correct | accept; 6, 7 optional |

No blocker. No false statement was found.

## Findings
1. **[major: redundant hypotheses] `Duality`, all four theorems.**
   * `exists_isCoupling_lintegral_edist_le`: `hc : 0 ≤ c` follows from `h` with `g = 0`. `hμν` follows from `h` with `g` constant: `k(μ(X)-ν(X)) ≤ c` for all real `k`.
   * `vaserstein_le_lintegral_totalVariation`: `hμν` follows from `hρ` (evaluate both marginals at `univ`: `μ(X) = ρ(X×X) = ν(X)`).
   * `vaserstein_eq_iSup`: true without `hμν`; if the masses differ, both sides are `∞` (no coupling; constant functions `h`).
   * `vaserstein_eq_signedCost_one`: true without `hμν`; if the masses differ, neither infimum has a competitor, both are `∞`.
   Fix: delete `hc` and all four `hμν`; add to M02 the two lines above (case `m = 0`, constants).
2. **[major: unused hypotheses] `volume_lineSet_le`: `hZ : IsCompact Z` and `hZb : Z ⊆ Icc a b`.** The proof of M04 does not need them: `L_i ⊆ {u_i ∈ [a_i,b_i], π_i(u) ∈ π_i(Z)}` for every `Z`; `LipschitzWith.hausdorffMeasure_image_le`, `Measure.prod_prod` and `MeasurePreserving.measure_preimage_equiv` hold for arbitrary sets. A proof without them triggers the unused-variable linter, and the statement is frozen. Fix: delete both. (Compactness of `Z` is needed only inside `exists_isoperimetric_box`, for the measurability of `L_j`, where it is available.)
3. **[minor] `vaserstein_smul`: `hc : c ≠ 0` is not needed.** For `c = 0` both sides are `0` (`ρ = 0` is a coupling of `0` and `0`; `0 * ∞ = 0`). `hc'` is needed: `μ = δ`, `ν = 2δ`, `c = ∞` gives `0` on the left and `∞` on the right. Fix: delete `hc`, treat `c = 0` first.
4. **[minor] `ofReal_integral_sub_le_vaserstein`: `[IsFiniteMeasure μ]` and `[CompactSpace X]` are not needed.** If a plan has finite cost, `h(x)-h(y)` is `ρ`-integrable, so `h∘fst` and `h∘snd` are both integrable (then the computation of M01) or both not (then the left side is `ofReal(0-0) = 0`). If the cost is `∞`, trivial. Fix: either generalize (move the theorem out of the section with `CompactSpace`), or keep it: the paper needs only compact spaces and the hypotheses are used by the written proof. The signed version can keep them (without compactness it needs a truncation argument).
5. **[minor] Blueprint, names and details.**
   * M04: `volume_preserving_arrowProdEquivProdArrow` does not exist; it is `MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow` (`MeasureTheory/Constructions/Pi.lean`).
   * M08 (seen in passing): `EuclideanSpace.volume_preserving_measurableEquiv` does not exist; use `PiLp.volume_preserving_ofLp` / `PiLp.volume_preserving_toLp` or `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`.
   * M01, `integral_posMeasure_sub_integral_negMeasure`: `h` is not assumed measurable, so the bound `|h f^±| ≤ |hf|` is not enough for integrability. Say `h·f⁺ = 1_{f>0}·(hf)`, with `{f>0}` null measurable (`hf`).
   * M01, `totalVariation_toSignedMeasure_sub_le`: Mathlib has `SignedMeasure.totalVariation_eq_variation`; possibly a shorter route.
   * M04, case `n = 0`: `Measure.one_le_hausdorffMeasure_zero_of_nonempty` gives `h ≥ 1`.
   * M11, reduction to one variable: `integral_subtype_comap`, `PiLp.volume_preserving_ofLp`, `Measure.restrict_pi_pi`, `measurePreserving_eval`. State this lemma explicitly; it is used five times.
6. **[minor] `Example`: `ε ≤ 1/4` is stronger than needed.** `norm_exampleFun` holds for `ε ≤ 1`; `integral_abs_exampleFun` and `vaserstein_exampleFun` for `ε ≤ 1/2` (the base `[0,ε]` of the triangle must lie in `[0,1/2]`), and the lower bounds fail at `ε = 0.6` (table below). `zeroSet_exampleFun` and `hausdorffMeasure_zeroSet_exampleFun` need only `ε ≠ 0`. Fix (optional): `ε ≤ 1`, `ε ≤ 1/2`, `ε ≤ 1/2`.
7. **[minor, optional strengthening] `remark_best_constant`.** True and stronger than the paper (`C > 1`, `d = 2`). But `1/2` is not the limit of the method: with a steep rise to a plateau of height `1/ε` and width `≈ ε/2`, and then a steep descent to `ε²`, `W₁ → ε/4`, so every `C > 1/4` is excluded (numerically `0.2537` at `ε = 0.01`). The docstring and NOTEBOOK should not suggest that `1/2` is optimal. Fix: a sentence in the notebook, or prove `1/4 < C` with the other profile.

## Checks without findings
* **Defs.** `vaserstein` is `∞` for different masses (`map_fst`, `map_snd` at `univ`). `SignedMeasure.map` has junk value only for nonmeasurable maps; `fst`, `snd` are measurable. `cubeVolume 0` is the unit mass of a point, no problem. `unitCube` has the Euclidean distance, as in (2). `μHE[d-1]` on the subtype equals the ambient one (isometry).
* **Transport.** `posMeasure_*`: both lintegrals are finite, so equality of `toReal` suffices. `isSignedCoupling_sub`, the Hahn argument and the signed duality are correct ([P] p. 13).
* **Duality.** Steps 1-6 checked: sublinearity, the inequality `f ≤ N` for `t < 0`, signs (`N(w) ≥ -c`, `T(w) = N(w)`), positivity of `T`. `RealRMK.integral_rieszMeasure` needs `T2Space`, `LocallyCompactSpace`, `BorelSpace (X×X)`: available. `X` empty is the case `m = 0`.
* **SignedPlans.** Marginals (telescoping), `|x-y| = |t-s|/(2n)`, the cost `2n(2n)^{-p}`. `p > 0` is needed (`0^0 = 1` on the diagonal), and `n > 0` too.
* **BoxIsoperimetric.** `0 * ∞` in `volume_lineSet_le` (side `0`): the left side is `0`, fine. In `exists_isoperimetric_box` the two positivity hypotheses are needed only for `n = 0` (`0^0 = 1` with `Z = ∅`), so they are not removable. Constants: (1) `α ≤ 2(n+1)lh`; `∫φ ≤ 5(n+1)h`; exponents of `lintegral_prod_lintegral_pow_le` (`#ι = n+1`, `p = (n+1)/n`) agree; `C = 5(n+1)` also covers `n = 0`.
* **Example.** `hd` is needed in `proposition5` and `remark_best_constant` (for `d = 0` only `f = 0` has zero mean and the inequality holds). Negative `α` is handled by `2^{|α|}`. `integral_exampleFun` and continuity hold for every real `ε`, also `ε ≤ 0` (`x/0 = 0`). The picture of p. 12 agrees with `exampleProfile` up to the end of the descent, as M11 says.
* All the other Mathlib names cited in M01-M04 and M11 were found by grep.

## Numerical check of Example (4·10⁶ midpoints; `W₁ = ∫|F|` in one variable)
| ε | ‖f‖_∞ ε | ‖f‖₁ | in `[1,1+ε²]` | W₁ | in `[ε/2, ε/2+ε²/4]` | W₁‖f‖_∞/‖f‖₁² |
|---|---|---|---|---|---|---|
| 1 | 1.000 | 0.5000 | NO | 0.16667 | NO | 0.667 |
| 0.6 | 1.000 | 0.9444 | NO | 0.27037 | NO | 0.505 |
| 0.5 | 1.000 | 1.0078 | yes | 0.25382 | yes | 0.49981 |
| 0.25 | 1.000 | 1.0314 | yes | 0.13675 | yes | 0.51423 |
| 0.1 | 1.000 | 1.0080 | yes | 0.05240 | yes | 0.51571 |
| 0.03 | 1.000 | 1.0008 | yes | 0.01522 | yes | 0.50661 |
| 0.01 | 1.000 | 1.0001 | yes | 0.00503 | yes | 0.50239 |

The reflection plan and the function `x_d-1/2` give the same value as `∫|F|`, so the plan is optimal.
Plateau profile: `W₁‖f‖_∞/‖f‖₁²` = 0.3103, 0.2822, 0.2608, 0.2537 for ε = 0.25, 0.1, 0.03, 0.01.

## Candidates for NOTEBOOK.md
* p. 4-5, Proposition 1: the printed `ρ_n` has marginals `(δ₁, δ₀)`, not `(δ₀, δ₁)`: exchange the coordinates. "Weak* density" does not suffice without a continuity property of the cost; averaging the plans over a coupling proves the general case, with cost `≤ (2n)^{1-p}`.
* p. 11, Proposition 5: `ε` must be small (`ε ≤ 1/2` for the constants here); the statement says `ε > 0`. "`H^{d-1} = 1`" depends on the normalization of `H^{d-1}`.
* p. 13, remark after Proposition 5: "greater than `1`" can be improved to `1/2` with the function of the paper and to `1/4` with a plateau; "equality (1)" should be "inequality (1)".
* p. 13, "The other inequality is trivial": yes, a positive plan is a signed plan.
* p. 6, (10): stated for `K ⊂ Q` with no regularity; an elementary proof for zero sets is in M04.

## Lean confirmation
`scratch/rv1_a.lean` compiles without errors and without `sorry` in its own proofs. It proves:
* finding 1: `IsSignedCoupling ρ μ ν → μ univ = ν univ`; and the hypothesis `h` of `exists_isCoupling_lintegral_edist_le` implies `0 ≤ c` and `μ univ = ν univ`. These two facts settle the theorems with `hc`/`hμν` as an added hypothesis; the reduction of `vaserstein_eq_iSup` and `vaserstein_eq_signedCost_one` to them is by hand, not in Lean;
* finding 2: `volume_lineSet_le` for an arbitrary `Z` (complete proof, can be copied);
* finding 3: `vaserstein_smul` for `c = 0`;
* finding 4: `ofReal_integral_sub_le_vaserstein` for every pseudometric Borel space and all measures (complete proof, can be copied).
Not checked in Lean: the other proofs of the blueprint, which were checked by hand, and findings 6 and 7, which are by hand and numerical.

## Consequences outside these files
* The hypotheses `hμν` and `hc` also appear in `VasersteinUncertaintyChallenge.lean` (`vaserstein_eq_iSup`, `vaserstein_eq_signedCost_one`, `vaserstein_smul`): regenerate it after the change. M10 then does not need the step `μ(M) = ν(M)` for `vaserstein_le_lintegral_totalVariation`.
* `NOTEBOOK.md`, item 11: true as written, but add that `1/4` is reached with a plateau profile (finding 7).
