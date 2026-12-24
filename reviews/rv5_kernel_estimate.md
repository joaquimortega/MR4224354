# rv5: the estimate (20) as a theorem (commit e91a89c, against v1.0)

**Verdict: accept after small corrections.** The mathematics and the statements are right: `SoggeKernelEstimate` is really removed and nothing replaces it. No blocker. One major finding (metadata out of date) and several minor ones, all in documents or docstrings.

How it was checked: by reading the files, git, and the logs of the coordinator's build (`scratch/final2.log`, `scratch/ax_all.log`). The referee did not compile anything.

## 1. The statement `exists_abs_bernsteinKernel_le`
* Against (20), page 13: `L^{d/2}` is a real power with exponent `(d : ℝ)/2`; the denominator is `(1 + √L d(x,y))^N`; all `x, y`. Right. `N : ℕ` includes `N = 0`, and a real `N > 0` follows from the next integer.
* Range `L ≥ lam 1`. The paper says `L > 0`, which is false as `L → 0`. The restriction is declared (NOTEBOOK 1.9).
* Quantifiers: `∀ a, IsCutoff a → ∀ N, ∃ C, ∀ φ lam, basis → ∀ L ≥ lam 1, ∀ x y`. `C` is chosen before the basis, so it depends only on `M` (with its metric), `a`, `N`.
* `IsCutoff` is unchanged: the `a` of the paper, extended by constants, which is still smooth and decreasing.
* Equivalence: after the binders `a`, `ha`, `N` the text is the body of the removed definition. The extra assumptions (`CompactSpace`, `BorelSpace`, `IsRiemannianManifold`, `IsRiemannianVolume d V`) are those of Theorem 3. So the theorem is exactly `SoggeKernelEstimate d V` in that setting.
* Not vacuous for `d ≥ 1`, `M ≠ ∅`: `exists_isLaplaceEigenbasis`. For `d = 0` or `M = ∅` there is no infinite orthonormal family, and the statement is empty, as it should be.
* `C` is an arbitrary real number: harmless. It can be replaced by `max C 0`, and `vaserstein_le_of_orthogonal` does this.

## 2. Differences with v1.0 (`check_statements.py`, 11 lines)
| Declaration | What happened |
|---|---|
| `inner_toLp_eq_integral_mul`, `bernsteinKernel_eq_sum`, `IsLaplaceEigenfunction.laplaceBeltrami_eq`, `.integrable`, `.memLp`, `.integral_mul_eq_zero`, `IsLaplaceEigenbasis.integral_eq_zero` (7) | moved to `Eigenbasis`, private made public; same statement and proof. All are used in another module |
| `vaserstein_le_of_orthogonal`, `theorem3`, `hausdorffMeasure_zeroSet_ge` (3) | only `(hS : SoggeKernelEstimate d V)` is removed |
| `SoggeKernelEstimate` (1) | removed, now a theorem |

A comparison of all the declarations of the old `Eigenfunctions` with the new `Eigenfunctions` and `Eigenbasis` shows no other change, in statements or proofs. The declarations that moved with the same visibility are not listed by the script.

## 3. The link between the two projects
* Laplacian: `laplacian_eq_laplaceBeltrami` is an equality for every `φ` and `x`. Volume: `eq_riemannianVolume` is an equality of measures. Distance: the same class `IsRiemannianManifold (𝓡 d) M`, used only for the propagation speed.
* `SpectralSystem`: `ι = ℕ`, frequencies `√lam_i`; every field is proved. `IsLaplace`: smooth, `Δφ_i = -(√lam_i)²φ_i`, Parseval. `IsMultiplier (a(t²))`: `a(t²) = 0` for `|t| ≥ 1`, from `a = 0` on `[3/4, ∞)`.
* `HasPropagation` and `HasSupBound` are proved (`IsLaplace.exists_hasPropagation`, `IsLaplace.hasSupBound`, with `m = finrank = d`), not assumed.
* No `sorry` or `axiom` outside the challenge file. The log gives the three standard axioms for the 28 theorems. No `Nonempty` or other hidden hypothesis.
* The 13 files are identical to `2b00a27` (`cmp`), which is `v1.0` and `main` of the public repository. All 13 are in the import closure of `KernelEstimate`. From `Defs` no declaration is used, but it is the root of the imports, so it cannot be removed without changing the copies. `VENDORED.md` is true.

## 4. M12
The proof is right: step 3 (`c_ij = 0` for different frequencies, both expansions in the same `E_Λ`), step 2 (the terms with `lam_i = L` vanish) and step 5 (`lam⁰₁ ≤ lam₁`, `√L d ≤ diam M` for `L ≤ 1`) are complete.

## 5. Findings
1. **major**, `formalization.yaml`: not regenerated in e91a89c. It still says that `SoggeKernelEstimate` is a hypothesis, 27 theorems, 14 files, `literature_dependencies` Sogge. Fix: `python3 scripts/make_yaml.py` and commit. The generator gives 28 theorems, 16 files, 5590 lines and no mention of the hypothesis.
2. minor, `README.md` line 63: "14 files, about 5300 lines". Fix: "16 files, about 5600 lines, and 13 copied files (about 6000 lines)".
3. minor, `NOTEBOOK.md` 1.9: "It is true, and needed, only for `L ≥ λ₁`" is not exact: it is true for `L ≥ c` for every `c > 0`, with a constant that depends on `c`. Fix: "It is true for `L ≥ λ₁`, and this is all that is needed".
4. minor, `blueprint/README.md`, table: M10 also depends on M12; M12 depends on M09, because `Eigenbasis` imports `Manifold` (`eq_riemannianVolume`, `preconnectedSpace_of_isRiemannianManifold`). Fix: "M02, M09, M12" and "M09, `BeurlingLandau/`".
5. minor, `blueprint/QUALITY_PASS.md`: in the last table `infinite_of_chartedSpace` and `integral_mul_hilbertBasis` are now in `Eigenbasis`. The new modules are not mentioned, and "No statement of a theorem in `challenge.json` changed" is true only of the first pass. Fix: correct the file names and add a short section for v1.1 (new modules, hypothesis removed, copied files not touched).
6. minor, `KernelEstimate.lean` line 35: the docstring "The values of a cut-off function are in `[0, 1]`" is not the statement. Fix: "A cut-off function is at most `1` in absolute value."
7. minor, `scripts/make_yaml.py`: the function `statement` is not used any more. Fix: delete it.
8. minor, `KernelEstimate.lean` and `Eigenbasis.lean`, line 6: no blank line between `module` and the first import; the other modules have it. Fix: add it.

## 6. No change needed
* `hd`: absent from `exists_abs_bernsteinKernel_le`. In `exists_isLaplaceEigenbasis` it is necessary. In `theorem3` and `vaserstein_le_of_orthogonal` it comes from the box atlas; for `d = 0` they are empty, and `d ≥ 1` is the declared convention.
* Searches in Mathlib, Tau Ceti and the toolkit found no copy of the new lemmas. Optional: `infinite_of_chartedSpace` (old) could use `ChartedSpace.perfectSpace` of Tau Ceti.
* The corrected paper already says "independent of `L ≥ λ₁`" and does not speak of a hypothesis: no change. That (20) is Lemma 2.1 of Sogge's article was not checked, and NOTEBOOK 2.8 says so.
* M10 (its last note), M12, NOTEBOOK 2.8 and 4.1, and the other sentences of README on (20) are true.

---
After the review: all the findings are applied.
