# Blueprint
One file per module; the Lean statements are in `VasersteinUncertainty/<Module>.lean`, the proofs are written here. `[P]` = the paper (PDF), `[C]` = the corrigendum (PDF).

| File | Lean modules | Paper | Depends on |
|---|---|---|---|
| M01_Transport | `Transport` | (2), easy half of (3), signed plans | `Defs` |
| M02_Duality | `Duality` | (3); `W₁` with signed plans ([P] p. 2 and p. 13) | M01 |
| M03_SignedPlans | `SignedPlans` | Proposition 1 | M01 |
| M04_BoxIsoperimetric | `BoxIsoperimetric` | (10), quoted in the paper | `Defs` |
| M05_Atlas | `Atlas` | (10) on `M`; cells `M^l` of the sketch of Theorem 2 | M04 |
| M06_Selection | `Selection` | [C] stopping time, Besicovitch, (2); Lemma 1 | M05 |
| M07_LowerBounds | `LowerBounds` | Propositions 3, 4, end of the proof of Theorem 1 | M01, M06 |
| M08_UnitCube | `UnitCube` | Theorem 1 | M07 |
| M09_Manifold | `ManifoldBasic`, `Manifold` | Theorem 2 | M07, `ManifoldDefs` |
| M10_Eigenfunctions | `Eigenfunctions` | Theorem 3, (19), (21), consequence for nodal sets | M02, M09 |
| M11_Example | `Example` | Proposition 5 and the remark after it | M01, M08 |
| M12_KernelEstimate | `Eigenbasis`, `KernelEstimate` | (20), quoted in the paper | `ManifoldDefs`, `BeurlingLandau/` |

## Notation and conventions
`W₁(μ,ν)` = `vaserstein μ ν ∈ [0,∞]`; `W₁(f⁺,f⁻)` = `transportCost V f`; `f^±dV` = `posMeasure V f`, `negMeasure V f`; `Z(f)` = `zeroSet f`.
`H^{d-1}` = `μHE[d-1]` in the main theorems. `μHE[n] = c_n • μH[n]` with a constant `0 < c_n < ∞` (`euclideanHausdorffMeasure_def`, `addHaarScalarFactor_volume_hausdorffMeasure_ne_zero`), so the
auxiliary modules use `μH[n]`. In M04-M07 `d = n+1`. On `Fin d → ℝ` the distance is the one of the maximum: closed balls are cubes, `closedBall x (l/2)` has side `l`, and `μH[d] = volume` (`hausdorffMeasure_pi_real`).
`m = ∫|f|dV`, `F = ‖f‖`, `V₀ = V(M)`, `K₀ = familyCount = #κ·5^d`, `K = balanceConst = 100K₀V₀F/m ≥ 100` (as `m ≤ FV₀`, `K₀ ≥ 1`).

## Changes with respect to the paper
* Theorems 1 and 2 are proved together, in a space covered by finitely many bi-Lipschitz boxes (`BoxAtlas`). For `Q₀` there is one box and the argument is the one of the corrigendum.
* The dyadic Proposition 2 and Remark 1 of the paper are replaced by the selection of the corrigendum (`exists_selection`).
* (10) is quoted in the paper; here it has an elementary proof (M04), directly for zero sets and for boxes.
* Theorem 2: `M` is connected, and an isoperimetric inequality on the whole `M` closes a gap of the sketch (a first cell can be unbalanced).
* Theorem 3: (20) is stated for `L ≥ lam₁`, because it is false as `L → 0`; `V(M) = 1` is not needed.
* Proposition 1: the plans are averaged; no density argument.
* (20) is quoted in the paper from Sogge; here it is proved (M12) with the finite propagation speed, from the formalization of MR2956935. No quoted result is assumed.
