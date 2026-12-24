# Referee rv4: corrected paper, NOTEBOOK, README, final statements

Read: the two PDFs of the sources, `fixed/vaserstein_uncertainty_fixed.tex` from beginning to end, the word diff with `fixed/base.tex`, the 17 + 17 pages of the two fixed PDFs as images, `corrections.py`, `CHANGES.md`, `NOTEBOOK.md`, `README.md`, `formalization.yaml`, and the Lean statements (source text only; no Lean build was run). `make_fixed.py` run on a copy gives exactly the `.tex` files and the `CHANGES.md` of the repository.

## Verdict

**Accept after small corrections. No blocker.** The proofs of the corrected paper are correct, all the corrections of the corrigendum are included, and no sentence of the old dyadic argument is left. One sentence of the introduction that was edited is still false (finding 1, major). The final Lean statements are faithful to the corrected paper. The other findings are minor.

## 1. Findings

### Corrected paper

1. **MAJOR. Page 4, remark on elliptic operators (`corrections.py`, last entry; also NOTEBOOK 1.13).** "The result holds for any positive selfadjoint elliptic operator with smooth coefficients that annihilates the constants" is false if the order is not 2, because the factor `1/√L` is the one of order 2. Example: `Δ²` on the circle, `f = sin(nx)`, `L = n⁴`: `W₁(f⁺,f⁻) ≈ c‖f‖₁/n`, but `1/√L = 1/n²`.
   *Fix*: "any positive selfadjoint **second order** elliptic operator with smooth **real** coefficients …", and one sentence in NOTEBOOK 1.13 (for order `m` the factor would be `L^{-1/m}`).
2. **Minor. Page 14, constant `1/2`.** `W₁(f_ε⁺,f_ε⁻)‖f_ε‖_∞ → 1/2` depends on the position of the peaks, which the text does not give. If the peaks are at `1/2 ± a`, the limit is `(1 + a/ε)/3`, between `1/3` and `2/3`; in the picture the two peaks are not even symmetric. In Lean they are at `1/2 ± ε/2` (`exampleProfile`).
   *Fix*: "…greater than `1/2`: if the peaks of `h_ε` are at `x_d = 1/2 ± ε/2`, then `W₁(…)‖f_ε‖_∞ → 1/2` and `‖f_ε‖₁ → 1`". The same words in NOTEBOOK 1.11.
3. **Minor, unnecessary change. Page 9, before Proposition 4 (CHANGES 11).** "unbalanced, full cubes `Q_i`" is still true for the new cubes. *Fix*: delete this `rep`. The struck-out word that leaves the margin on page 9 of the red version also disappears.
4. **Minor. Page 1.** "It easily extends to functions defined on a smooth, compact Riemannian manifold `M`": the word "connected" was added in the other two places and not here. *Fix*: add it (item 6), or leave it as an informal sentence.

### Typography

5. **Minor. Page 5 (clean) and top of page 6 (red), end of the proof of Proposition 1.** The box `□` is alone on a line; in the red version it is alone at the top of a page. Cause: the empty line before `\end{proof}`. *Fix*: no empty line there (the `block` function adds `"\n\n"`; put `\end{proof}` in the new text, or use `\qedhere`).
6. **Minor. Page 14 of the red version.** Two lines of the paragraph after Proposition 5 leave the margin by 60pt and 49pt ("`W₁(f⁺,f⁻)H¹(Z(f))‖f‖_∞ ⩾`" and the next one). They do not leave the page. *Fix*: `\sloppy` (or `\allowbreak`) in this paragraph of the red version.
7. **Minor. Page 6 of the red version.** The new footnote is black. *Fix*: `\footnote{\color{red}…}` in the red text.
8. **Minor. Page 11, both versions.** `dx_j ⊗` leaves the margin by 6.6pt. *Fix*: display the formula, or write "the Euclidean metric `G_E`".

No undefined references, no missing words, no formula outside the page in the two PDFs. The equation numbers (1)–(8) and (10)–(21) are the ones of the published paper; (9) is now the limit case.

### NOTEBOOK.md

9. **Minor. Item 1.10, wrong page.** `ε > 0` and `H^{d-1}(Z) = 1` are in the statement, on **page 11**; only "symmetric" is on page 12. *Fix*: "Pages 11 and 12, Proposition 5".
10. **Minor. Items 1.11 and 1.13**: see findings 2 and 1.
11. **Minor. Item 1.8.** The formula of `ρ_n` is on page 4, the sentence on the marginals and the density on page 5. *Fix*: "Pages 4 and 5".

All the other items are true and their pages are right (checked on the PDFs: 1.1–1.7, 1.9, 1.12, 1.14, sections 2, 3 and 4). All the Lean names exist and say what the item says; the constant `5d` of 2.2 and the factor `2` of 2.5 are in the Lean proofs.

### README.md and metadata

12. **Minor. Table, row "(19), (21)".** (19) is `∫φ_i dV = 0`; `integral_bernsteinKernel` is its consequence `∫B_L(x,y) dV(y) = 1` (page 14), and (19) has no declaration of its own. *Fix*: "the marginal of `B_L`, from (19); (21)".
13. **Minor. Conventions of the statements that neither README nor NOTEBOOK says** (part is in `formalization.yaml`). *Fix*: two or three lines in the README:
    `d ≥ 1` (`0 < d`); `W₁` has values in `[0, ∞]`; the volume of `M` is a measure `V` with `dV = √det(g_ij) dy` in the charts (`IsRiemannianVolume`); eigenfunctions are smooth functions with `-Δφ = λφ` at every point; `H^{d-1}` is `μHE[d-1]`, equal to the Lebesgue measure on `ℝ^{d-1}`.
14. **Minor. README, row `reviews/`.** After this report there is also a review of the final version. *Fix*: "independent reviews of the statements and proofs before the implementation, and of the final version".
15. **Minor. `formalization.yaml`, status.** "13 files, 1301 lines" is old: there are 14 files and 5045 lines. *Fix*: run `make_yaml.py` again at the end. The README announces a quality pass in `blueprint/`, and the file is not there yet.
16. **Minor. Docstring of `BoxAtlas.exists_mul_sq_le_lintegral_infEDist` (`LowerBounds.lean`, line 372).** It says "by the formula with the distribution function"; the proof uses Markov's inequality, as the notes of the module and NOTEBOOK 2.5 say. *Fix*: "by Markov's inequality".

## 2. The corrected paper as a proof

| Step | Result |
|---|---|
| Proposition 1 | Correct. First marginal of `ρ_n`: `δ₀ + ∑_{j=1}^n δ_{j/n} - ∑_{j=0}^{n-1} δ_{j/n} = δ₁`; second: `δ₀`. The average in `dν(x)dμ(y)` has marginals `μ` and `ν` in this order; the cost is at most `(2n)^{1-p}` |
| Boxes `Q ∩ Q₀` | Correct: with the centre in `Q₀` and `l ≤ 2`, all the sides are between `l/2` and `l` |
| Definitions, (9) | Correct. "Balanced and unbalanced" is equality, and then both volumes are positive |
| Proposition 2 | Correct. At `l = 2` the quotients are at most `2‖f‖_∞ < 100·5^d‖f‖_∞`; continuity gives (9). Closed cubes, bounded set of centres `{f ≠ 0}`: the theorem gives `5^d` disjoint families (the same constant is used in the Lean statement). `5^{-d} - 5^{-d}/10 = (9/10)5^{-d}` |
| (10) for boxes | Correct: linear change with factors between 1 and 2 |
| Lemma 1 | Correct: `1/10 - 1/100 = 9/100`, quotient `1/9`, then `9/10` |
| Proposition 3 | Correct: `1 + 100·5^d‖f‖_∞ ≤ 101·5^d‖f‖_∞`, because `‖f‖_∞ ≥ 1` |
| Proposition 4 | Correct, also for the cubes that leave `Q₀` (`ρ` is a measure on `ℝ^d × ℝ^d`; `Q_i^c` is the complement in `ℝ^d`). `t_i ≤ l/(2d) ≤ l`; the result `ν²/(4d‖f‖_∞l^{d-1})` is right; `(8/9)(9/10) = 4/5` |
| End of Theorem 1 | Correct |
| Theorem 2 (sketch) | Correct. `5^dN` families and `V(M) = 1` give `9/(10·5^dN)`. If no cube centred at `x` gives a balanced cell, the cell `M^l` is unbalanced; it can only be alone in its family. Lemma 1 and Proposition 4 need only "unbalanced"; Proposition 3 is replaced by the isoperimetric inequality of `M`, where the connectedness is used |
| Proposition 5 | Correct for `0 < ε < 1/2` |
| Theorem 3 | Correct. For `0 < L < λ₁` the condition `λ_k ≥ L` is `λ_k ≥ λ₁`, and `1/√λ₁ < 1/√L`. `N > d + 1` is what the last integral needs |

**Corrigendum**: everything is included (extension by 0, constants with `5^d`, definition of empty with `V(Q ∩ Q₀)`, side `l(x)`, Besicovitch, selection, change in Theorem 2, thanks to B. Jaye, the two references). The cubes are closed and not open; this is right for the theorem used.

**Old text**: no "parent", "descendant", "generation" or `Q̃_i`; "dyadic" and "Remark 1" are only in the footnote that explains the change.

**Minimality**: only finding 3 is unnecessary. "Cover" instead of "Partition" (page 11) is justified, because images of closed cubes overlap.

## 3. Final Lean statements against the corrected paper

| Lean | Comparison |
|---|---|
| `theorem1` | Faithful. `C` depends only on `d`; for `f = 0` it is trivial |
| `theorem2` | Faithful. Connected because the distance is finite and Riemannian (said in 1.6). `C` depends only on `M` |
| `theorem3` | Faithful, with the hypothesis `SoggeKernelEstimate`, declared in README and NOTEBOOK 4.1. `L > 0`; the series converges in `L²`; `C` does not depend on the basis, on `L` or on `f` |
| `hausdorffMeasure_zeroSet_ge` | Faithful; the same hypothesis; every eigenfunction with `L > 0` |
| `proposition1` | Faithful: `|ρ|` is the total variation, `p > 1`, all probability measures on `[0,1]` |
| `proposition5` | Faithful: no constant `C > 0` works for all `f` if `α < 1`, for every `d ≥ 1`. (i)–(iii) are the separate theorems of the README table |
| `remark_best_constant` | Faithful, and for every `d ≥ 1`; the paper has only `d = 2` (said in the docstring) |

The only differences that README and NOTEBOOK do not say are the conventions of finding 13. `SoggeKernelEstimate` was compared with (20) in the paper, not with Sogge's article, as NOTEBOOK 4.1 says.

---
After the review: findings 1–16 applied (13 and 14 in the README, 15 at the final generation, 16 in the quality pass).
