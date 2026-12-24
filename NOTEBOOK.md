# Notebook: T. Carroll, X. Massaneda, J. Ortega-Cerdà, *An enhanced uncertainty principle for the Vaserstein distance*

Pages are those of the published version (Bull. Lond. Math. Soc. 52 (2020), 1158–1173), numbered from 1 to 16 as in the Early View file. The corrigendum is Bull. Lond. Math. Soc. 53 (2021), 1520–1522. The names in parentheses are those of the Lean declarations.
The theorems are correct, with one precision in Theorem 2: `M` must be connected. The proof of Theorem 1 had a mistake, corrected by the corrigendum, and the sketch of the proof of Theorem 2 has one more gap (item 7).

## 1. Mistakes, gaps and points that need a precision

1. **Page 7, Remark 1** (corrigendum). It is false in general that the chosen descendants `Q_i` carry a fixed part of the mass: the mass of `|f|` in the parent cube may be in its balanced descendants. The corrigendum (following B. Jaye) replaces the dyadic cubes by cubes centred at the points where `f ≠ 0`, with a side length for which the quotient of the two volumes is exactly the constant of the definition, and by the Besicovitch covering theorem.
   This is what is formalized (`BoxAtlas.exists_side`, `BoxAtlas.exists_selection`). The dyadic Proposition 2 and Remark 1 are not in Lean.
2. **Page 8, proof of Proposition 3.** "Its parent cube is balanced" is not guaranteed when the parent is of the first generation, because then nothing was checked before. The cubes of the corrigendum are balanced themselves, so the problem disappears (`BoxAtlas.proposition3`).
3. **Corrigendum, page 2.** Some points that it does not mention. (a) `Q_i ∩ Q₀` is not a cube but a box with sides between `l/2` and `l`, so (10) is needed for these boxes (`exists_isoperimetric_box`). (b) `E` and `F` are the indices of the empty and the full cubes, in this order. (c) "Balanced and unbalanced" means that there is equality in (3); with the strict inequalities of the paper no cube is both. (d) That the cube of side `2` is balanced needs a line: as `∫f⁺ = ∫f⁻ = 1/2`, both volumes are at least `1/(2‖f‖_∞)`, so the quotients are at most `2‖f‖_∞`.
4. **Page 9, proof of Proposition 4.** The sum over all `i ∈ F` of the integrals over `Q_i × Q₀` is right for `i ∈ F⁺`, but for `i ∈ F⁻` one has to use `Q₀ × Q_i`. The sets of the first kind and of the second kind are not disjoint, so the two sums are estimated separately and there is a factor `1/2` (`BoxAtlas.proposition4`).
5. **Page 10, the same proof.** `V(Q_i ∩ {d < t}) ≤ 2d·t·l(Q_i)^{d-1}`; the constant is dropped in the next lines. With it the result is `ν(Q_i)²/(4d ‖f‖_∞ l^{d-1})` (`BoxAtlas.exists_mul_sq_le_lintegral_infEDist`).
6. **Page 3, Theorem 2.** `M` must be connected. If not, the function that is equal to a positive constant on one component and to a negative constant on another one has mean zero for suitable constants, and `Z(f) = ∅`; the product `W₁·H^{d-1}(Z)` is then `∞·0`. In Theorem 3 the connectedness follows from `λ₀ < λ₁`.
   In Lean the distance of `M` is finite and it is the Riemannian distance, so `M` is connected (`preconnectedSpace_of_isRiemannianManifold`).
7. **Page 11, sketch of the proof of Theorem 2.** The process begins with the cells `M^l`, and `f` does not need to have mean zero in each of them. So a cell `M^l` can be unbalanced from the beginning (for instance, `f > 0` there), and then it says nothing about the zero set. This can happen for all the cells that are selected. The proof is completed with an isoperimetric inequality on the whole of `M`:
   `H^{d-1}(Z(f)) ≳ min(V{f>0}, V{f<0})^{(d-1)/d}` (`BoxAtlas.exists_isoperimetric`), and this is where the connectedness is used. (Also `t_i` has a spurious `t`.)
8. **Page 5, proof of Proposition 1.** With the printed `ρ_n` the first marginal is `δ₁` and the second one is `δ₀`. The last step, from Dirac deltas to all probability measures by weak-* density, is not justified, since the cost is not known to be continuous. It is enough to average the plans with respect to `μ × ν` (`exists_isSignedCoupling_lintegral_le`).
9. **Page 13, (20).** The estimate is false when `L → 0`: `B_L` is then the constant `1/V(M)` and the right side tends to `0`. It is needed only for `L ≥ λ₁` (`SoggeKernelEstimate`). If `0 < L < λ₁` one applies the result for `λ₁` (`vaserstein_le_of_orthogonal`).
10. **Page 12, Proposition 5.** One needs `ε` small, and `H^{d-1}(Z) = 1` depends on the normalization of the Hausdorff measure (`hausdorffMeasure_zeroSet_exampleFun`). `h_ε` is antisymmetric, not symmetric.
11. **Page 13, remark after Proposition 5.** The constant in (1) cannot be greater than `1`: the same functions `f_ε` show that it cannot be greater than `1/2` (`remark_best_constant`), since `W₁ ≈ ε/2`, `‖f_ε‖_∞ = 1/ε` and `‖f_ε‖₁ ≈ 1`. This is not the best that one can get: if the peak is replaced by a plateau of height `1/ε` and width `ε/2`, then `W₁ ≈ ε/4` and the constant cannot be greater than `1/4` (this is not in Lean).
12. **Page 13, normalization.** `V(M) = 1` is not needed, neither for the theorem nor for its proof (`integral_bernsteinKernel`).
13. **Page 3, the remark on elliptic operators.** The proof of Theorem 3 uses that the constants are eigenfunctions with eigenvalue `0`. For an operator without this property, as `-Δ + q`, the function `f` need not have mean zero, and then `W₁(f⁺, f⁻)` is not defined. So the remark is for selfadjoint operators that annihilate the constants. It is not formalized.
14. **Misprints.** Page 2 and corrigendum page 1: `x ∈ Q` instead of `x ∈ Q₀`. Page 6: `2^{nd}`, "subdiving". Page 7: "Haussdorff". Page 11: `diam(M_l)`. Page 13: "the first eigenvector" (eigenvectors), "the equality (1)", `dμ(w)dV(w)` instead of `dμ(w)`. Corrigendum page 2: "Besicovich". Reference [1] is not cited.

## 2. What is proved in another way, and why

1. **Theorems 1 and 2 together** (`BoxAtlas.uncertainty`). The proof is written once, for a compact metric space with a measure that is covered by finitely many bi-Lipschitz images of the unit box (`BoxAtlas`). For the cube there is one box, and the argument is the one of the corrigendum with `f` not extended outside `Q₀`: the cubes are intersected with `Q₀`. The paper gives only a sketch for manifolds.
2. **The isoperimetric inequality (10)** (`exists_isoperimetric_box`). The paper quotes it from three articles for cubes and general sets. We prove what is needed: the case `K = {f > 0}`, with the zero set of `f` instead of `∂K`, in boxes with sides between `l/2` and `l`. To go from a point where `f > 0` to a point where `f < 0`, changing one coordinate at a time, one crosses the zero set; this gives a weak form of the inequality,
   and the grid-lines lemma of the proof of the Gagliardo–Nirenberg inequality, which is in Mathlib, gives the right exponent. The constant is `5d`.
3. **The isoperimetric inequality on `M`** (`BoxAtlas.exists_isoperimetric`). It follows from the inequality in the boxes: if in every box one of the two signs takes nearly all the volume, then it is the same sign in boxes that intersect, and so in all of them, because `M` is connected.
4. **The Monge–Kantorovich duality** (`vaserstein_eq_iSup`), quoted in the paper from Villani's book, is proved for compact metric spaces with the theorems of Hahn–Banach and Riesz–Markov. The equality with the infimum over signed plans (`vaserstein_eq_signedCost_one`) follows as on page 13.
5. **Proposition 4** (`BoxAtlas.exists_mul_sq_le_lintegral_infEDist`). Instead of the formula with the distribution function we use Markov's inequality at half of the crossover point. One loses a factor `2`, and there is no special case when the cube is the whole space.
6. **Proposition 1** (`proposition1`). The plans of the paper are averaged (item 1.8).
7. **Theorem 3.** The proof is the one of the paper. For (21) we integrate in the variable `t`, before the substitution `t = (1+√L s)^{-N+1}`.

## 3. What is not needed

1. `V(M) = 1` in Theorem 3 (item 1.12). In Theorem 3 it is enough that `f ∈ L¹` is orthogonal to the eigenfunctions with eigenvalue smaller than `L` (`vaserstein_le_of_orthogonal`).
2. The points that are not covered by the cubes `Q_x` are in `Z(f)`, where `|f| = 0`. So the hypothesis `H^{d-1}(Z(f)) < ∞` is not needed for the selection (`BoxAtlas.exists_selection`), only for Proposition 3.
3. The assumption that `μ` and `ν` have the same mass in the duality (3): if the masses are different both sides are `∞`.

## 4. What is assumed, and what is not formalized

1. **Assumed**: the estimate (20) for `L ≥ λ₁` (`SoggeKernelEstimate`), that the paper quotes from Lemma 2.1 of Sogge's article. It is used only in Theorem 3 and in the bound for the nodal sets. The estimate says that a smooth function of `-Δ/L` has a kernel concentrated near the diagonal at the scale `1/√L`; the known proofs use the parametrix of the wave equation or Gaussian bounds of the heat kernel, and neither is available for
   compact manifolds in Mathlib or in Tau Ceti. We compared the hypothesis with (20) in the paper, not with the text of Sogge's article.
2. **Not formalized**: Proposition 2 and Remark 1 of the paper (item 1.1); the remarks on manifolds with boundary (page 3) and on elliptic operators (item 1.13); the results that the paper only mentions: (1) with its history, the Conjecture for `p > 1`, Yau's conjecture.
