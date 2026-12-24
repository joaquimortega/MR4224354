# Quality pass (Tau Ceti filters)

Scope of the first pass (version `v1.0`): all modules of `VasersteinUncertainty/` except `Defs`, `ManifoldDefs` and `ManifoldBasic`. No statement of a theorem in `comparator/challenge.json` changed. The other differences are helper lemmas: made private, moved, merged or replaced by library lemmas.

## Q1. Copies of library lemmas
* `Duality`: our proof of the Monge–Kantorovich duality (Hahn–Banach and Riesz–Markov) is replaced by the theorems of Tau Ceti for probability measures (`exists_isOptimalCoupling_edist`, `wassersteinEDist_one_eq_iSup_of_compactSpace`) and a normalization.
* `Transport`: `vaserstein_eq_transportCost` identifies `W₁` with the transport cost of Tau Ceti, and the symmetry and the homogeneity follow from the library.
* `LowerBounds`: the difference of two products and the weighted Cauchy–Schwarz inequality for series are `TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub` and `TauCeti.sq_tsum_le_tsum_inv_mul_tsum_mul_sq`.
* Kept after a search: `ofReal_integral_sub_le_vaserstein` (Tau Ceti asks for integrability, it is not needed), `setLIntegral_addHaar_congr` (Tau Ceti has only the version for the Bochner integral).
* `exact?` was used on a part of the general lemmas only, and stopped by timeout on two of them; the others were searched by name.

## Q2. Lemmas proved twice
Merged, one public copy each in the lowest module: `integrable_of_continuous` (`Transport`); the facts on the unit cube and its measure (`UnitCube`); the disjointness and the measure of the cells, the countability of disjoint balls (`Atlas`); the symmetry between `f` and `-f`, and the facts on the number of families (`Selection`). Inside `Eigenfunctions` and `BoxIsoperimetric` the repeated steps are private lemmas.

## Q3. Hypotheses and imports
Instances that are not used are omitted in the helper lemmas. Two imports of Tau Ceti that come through others are removed from `Manifold` and `Eigenfunctions`. `Defs` and `ManifoldDefs`, which contain the definitions of the statements, import only Mathlib.

## Q4. Long proofs
The long proofs (up to 180 lines) are split into named lemmas, along the steps of the argument. No proof has more than 80 lines.

## Q5. Names and docstrings
Every module docstring says what is proved, how, and which items of `NOTEBOOK.md` it concerns. `BoxAtlas.lemma1` and `BoxAtlas.proposition3`, `BoxAtlas.proposition4` keep the numbers of the paper.

## Q6. Blueprint
The documents M01–M11 have "Implementation notes": where the final proof differs from the text.

## Version `v1.1`: the estimate (20)
* `theorem3` and `hausdorffMeasure_zeroSet_ge` lose the hypothesis `SoggeKernelEstimate`, which is now the theorem `exists_abs_bernsteinKernel_le`. No other statement of `comparator/challenge.json` changed.
* `Eigenfunctions` is split: the facts on the eigenbasis are in `Eigenbasis`, because `KernelEstimate` needs them. Seven private lemmas became public.
* `BeurlingLandau/` is a copy without changes and was not part of the pass; it had its own in MR2956935.
* `KernelEstimate` was read by an independent referee (`reviews/rv5_kernel_estimate.md`).

## Candidates for the library
| Name | File | Statement |
|---|---|---|
| `vaserstein_eq_iSup` | `Duality` | duality for two finite measures on a compact metric space, without assuming the same mass |
| `ofReal_integral_sub_le_vaserstein` | `Transport` | the easy half of the duality, without integrability |
| `vaserstein_eq_signedCost_one` | `SignedPlans` | for `p = 1` signed transport plans give the same infimum |
| `exists_isoperimetric_box` | `BoxIsoperimetric` | relative isoperimetric inequality in boxes for the zero set of a continuous function |
| `BoxAtlas.exists_isoperimetric` | `LowerBounds` | the same on a connected compact space covered by bi-Lipschitz boxes |
| `BoxAtlas.exists_selection` | `Selection` | stopping time and Besicovitch covering in such a space |
| `infinite_of_chartedSpace`, `integral_mul_hilbertBasis` (`Eigenbasis`), `memLp_of_tendsto_eLpNorm_sub` (private) | `Eigenfunctions` | a manifold of positive dimension is infinite; limits in `L²` and Hilbert bases as integrals |
