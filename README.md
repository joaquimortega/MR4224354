# Formalization of Carroll–Massaneda–Ortega-Cerdà, *An enhanced uncertainty principle for the Vaserstein distance* (2020)

A Lean 4 / Mathlib formalization of

> T. Carroll, X. Massaneda, J. Ortega-Cerdà, *An enhanced uncertainty principle for the Vaserstein distance*, Bull. Lond. Math. Soc. 52 (2020), 1158–1173 (MR4224354), with its *Corrigendum*, Bull. Lond. Math. Soc. 53 (2021), 1520–1522 (MR4828008).

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

For a continuous function `f` with zero mean, `W₁(f⁺, f⁻)` is the cost of the transport of `f⁺ dV` to `f⁻ dV`, and `Z(f)` is its zero set. Both cannot be small.

> **Theorem 1.** On the unit cube of `ℝ^d`: `W₁(f⁺, f⁻) · H^{d-1}(Z(f)) · (‖f‖_∞ / ‖f‖₁)^{2-1/d} ≥ C_d ‖f‖₁`.
>
> **Theorem 2.** The same on every compact connected smooth Riemannian manifold without boundary.
>
> **Theorem 3.** If `f` is a combination of eigenfunctions of the Laplacian with eigenvalues `≥ L`, then `W₁(f⁺, f⁻) ≤ (C / √L) ‖f‖₁`.

The proof of Theorem 1 is the one of the corrigendum, with the Besicovitch covering theorem.

| Paper | Lean (namespace `VasersteinUncertainty`) |
|---|---|
| (2), (3): `W₁`, Monge–Kantorovich duality | `vaserstein`, `vaserstein_comm`, `vaserstein_smul`, `vaserstein_eq_iSup` |
| `W₁` with signed transport plans (pages 2 and 13) | `vaserstein_eq_signedCost_one` |
| **Theorem 1** | `theorem1` |
| **Theorem 2** | `theorem2` |
| **Theorem 3**; the consequence for the nodal sets | `theorem3`, `vaserstein_le_of_orthogonal`; `hausdorffMeasure_zeroSet_ge` |
| **Proposition 1** | `proposition1` |
| (10): the relative isoperimetric inequality, in boxes and in the whole space | `exists_isoperimetric_box`, `BoxAtlas.exists_isoperimetric` |
| Corrigendum: stopping time and selection of the cubes | `BoxAtlas.exists_side`, `BoxAtlas.exists_selection` |
| **Lemma 1**, **Propositions 3, 4** | `BoxAtlas.lemma1`, `BoxAtlas.proposition3`, `BoxAtlas.proposition4` |
| The integral of `B_L`, from (19); (21) | `integral_bernsteinKernel`, `exists_lintegral_kernel_le` |
| **(20)**, the estimate of the kernel `B_L` | `exists_abs_bernsteinKernel_le` |
| **Proposition 5** and the remark after it | `integral_exampleFun`, `norm_exampleFun`, `integral_abs_exampleFun`, `zeroSet_exampleFun`, `hausdorffMeasure_zeroSet_exampleFun`, `vaserstein_exampleFun`, `proposition5`, `remark_best_constant` |

### Conventions of the statements

The dimension is `d ≥ 1` and `W₁` has values in `[0, ∞]`. The volume of `M` is a measure `V` with `dV = √det(g_ij) dy` in the charts (`IsRiemannianVolume`), and the distance of `M` is the Riemannian distance. Eigenfunctions are smooth functions with `-Δφ = λφ` at every point. `H^{d-1}` is `μHE[d-1]`, normalized as the Lebesgue measure of `ℝ^{d-1}`.

### Results that the paper quotes

There is no hypothesis from the literature. The isoperimetric inequality (10) is proved here, in the form that is needed. The estimate (20) of the kernel `B_L`, quoted from C. D. Sogge, Ann. of Math. 126 (1987), Lemma 2.1, is `exists_abs_bernsteinKernel_le`; its proof uses the formalization of J. Ortega-Cerdà and B. Pridhnani, *Beurling–Landau's density on compact manifolds* ([`joaquimortega/MR2956935`](https://github.com/joaquimortega/MR2956935)), copied in `BeurlingLandau/`, see [`VENDORED.md`](VENDORED.md). The duality and the existence of the basis of eigenfunctions (`exists_isLaplaceEigenbasis`) come from Tau Ceti.

### Not formalized

Proposition 2 and Remark 1 of the paper (the dyadic selection), which the corrigendum replaces; the remarks on manifolds with boundary and on other elliptic operators; the results and the conjecture that the paper only mentions.

## What the formalization found

The theorems are correct; in Theorem 2 `M` must be connected. [`NOTEBOOK.md`](NOTEBOOK.md) lists the points that need a correction or a precision; the main ones:

- **The sketch of the proof of Theorem 2** (1.7): a first cell can be unbalanced, and then the argument gives nothing. An isoperimetric inequality on the whole manifold closes the gap.
- **Proposition 4** (1.4): the cubes where `f⁻` dominates need the other factor of the product, and this costs a factor `1/2`.
- **Proposition 1** (1.8): the density of the combinations of Dirac deltas is not enough; the plans are averaged.
- **The estimate (20)** (1.9) is false when `L → 0`; it is true for `L ≥ λ₁`, which is enough.
- **The remark after Proposition 5** (1.11): the constant in (1) cannot be greater than `1/2`.

A corrected version of the paper, which includes the corrigendum, is [`fixed/vaserstein_uncertainty_fixed.pdf`](fixed/vaserstein_uncertainty_fixed.pdf).

## Status

- No `sorry`. The main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no hypothesis from the literature.
- 16 files, about 5600 lines, and the 13 files copied in `BeurlingLandau/`, about 6000 lines; no warnings, and no linter is switched off.
- The [comparator](https://github.com/leanprover/comparator) accepts the 28 theorems of [`comparator/config.json`](comparator/config.json) against the self-contained file `VasersteinUncertaintyChallenge.lean`, which imports only Mathlib. See [`comparator/README.md`](comparator/README.md).
- Quality pass with the filters of Tau Ceti: [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (optimal transport; Riemannian manifolds: distance, volume, Laplacian, eigenfunctions), and the library `AnalysisToolkit` `v0.3.0` ([`joaquimortega/AnalysisToolkit`](https://github.com/joaquimortega/AnalysisToolkit), which fixes the versions of the other two).

```sh
lake exe cache get
lake build VasersteinUncertainty
```

## Repository

| Path | Content |
|---|---|
| `VasersteinUncertainty/` | the formalization: `Defs`, `ManifoldDefs` (definitions, only with Mathlib), `ManifoldBasic` (they agree with the ones of Tau Ceti); transport: `Transport`, `Duality`, `SignedPlans`; proof of Theorems 1 and 2: `BoxIsoperimetric`, `Atlas`, `Selection`, `LowerBounds`, `UnitCube`, `Manifold`; Theorem 3: `Eigenbasis`, `KernelEstimate`, `Eigenfunctions`; Proposition 5: `Example` |
| `BeurlingLandau/` | copied from MR2956935, for the estimate (20), see [`VENDORED.md`](VENDORED.md) |
| `VasersteinUncertaintyChallenge.lean`, `VasersteinUncertaintySolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation, and of the final version |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
