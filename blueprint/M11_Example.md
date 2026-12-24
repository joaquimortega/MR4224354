# M11: Proposition 5 (`Example`)
`d = n+1`, `s = x_d-1/2`, `P(s) = max(ε², 2/ε-2|s|/ε²) ≥ 0`, `h(s) = max(-P,min(2s/ε²,P))`: odd, since `P` is even and `P ≥ 0`. For `s ≥ 0`: `h = min(2s/ε²,P)`. The picture of the paper: `0` at `s = 0`, `1/ε` at `s = ε/2`, `ε²` from `s ≈ ε` on. (In the picture the descent ends exactly at `s = ε`; here a little before. Nothing changes.)
Reduction to one variable: `∫_{Q₀}g(x_d)dV = ∫₀^1g(t)dt` for continuous `g`: `cubeVolume` is the image of a product of Lebesgue measures on `[0,1]`; state this as a lemma, it is used five times (`integral_subtype_comap`, `PiLp.volume_preserving_ofLp`, `Measure.restrict_pi_pi`, `measurePreserving_eval`).
* `integral_exampleFun`: `t ↦ 1-t`. `zeroSet_exampleFun`: `P ≥ ε² > 0`, so `h = 0` iff `s = 0`.
* `norm_exampleFun`: for `s ≥ 0`: `min(2s/ε²,2/ε-2s/ε²) ≤ 1/ε`, `ε² ≤ 1/ε`; equality at `s = ε/2 ≤ 1/2`.
* `integral_abs_exampleFun`: let `T(s) = max(0,min(2s/ε²,2/ε-2s/ε²))` for `s ≥ 0`, a triangle with base `[0,ε] ⊆ [0,1/2]` and height `1/ε`, `∫T = 1/2`, `∫sT = ε/4`. `T ≤ h ≤ T+ε²` on `[0,1/2]`. So `2∫₀^{1/2}h ∈ [1,1+ε²]`.
* `vaserstein_exampleFun`. Upper bound: the plan `(x,x̃)_*(f⁺dV)`, `x̃ = (x',1-x_d)`; the reflection preserves `V` and `f⁺(x̃) = f⁻(x)`. Cost `∫f⁺|1-2x_d| = 2∫₀^{1/2}s h(s)ds ≤ 2(ε/4+ε²/8) = ε/2+ε²/4`. Lower bound: `ofReal_integral_sub_le_vaserstein` with the `1`-Lipschitz function `x_d-1/2`: `∫(x_d-1/2)f = 2∫₀^{1/2}s h ≥ ε/2`.
* `hausdorffMeasure_zeroSet_exampleFun`: `Z` is isometric to `unitCube n` (insert `1/2` as last coordinate; `Isometry.euclideanHausdorffMeasure_image`), and `μHE[n] = volume` on `EuclideanSpace ℝ (Fin n)` (`EuclideanSpace.euclideanHausdorffMeasure_eq_volume`), of value `1` on the cube. Take first the image by `Subtype.val`.
* `proposition5`: `d = n+1`. With `m = ‖f_ε‖₁ ∈ [1,2]`: `C ≤ Cm ≤ (ε/2+ε²/4)(1/(εm))^α ≤ ε(1/(εm))^α ≤ 2^{|α|}ε^{1-α} → 0`: contradiction for small `ε`.
* `remark_best_constant`: `C ≤ Cm² ≤ (ε/2+ε²/4)/ε = 1/2+ε/4`: contradiction for small `ε`. The paper says "greater than `1`"; the same family gives `1/2`.

## Implementation notes
* (iii) is split into the private lemmas `le_transportCost_exampleFun`, `isCoupling_reflection`
  and `transportCost_exampleFun_le`.
* `proposition5` and `remark_best_constant` share `transportCost_mul_exampleFun_le`.
