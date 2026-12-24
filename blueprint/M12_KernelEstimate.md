# M12 — `Eigenbasis`, `KernelEstimate`: the estimate (20)

`Eigenbasis` contains the facts on eigenfunctions of M10 (existence of the basis, finitely many eigenvalues below `L`, orthogonality for different eigenvalues). `KernelEstimate` proves (20).

**Statement** (`exists_abs_bernsteinKernel_le`). For a cut-off `a` and `N` there is `C`, which depends only on `M`, `a`, `N`, such that for every eigenbasis `(φ, lam)`, every `L ≥ lam₁` and all `x, y`: `|B_L(x,y)| ≤ C L^{d/2}/(1+√L d(x,y))^N`.

**Input**, from `BeurlingLandau/` (see `VENDORED.md`). A spectral system `S` is an orthonormal family of continuous functions with frequencies `l_i ≥ 0`, finitely many below each bound; `S.kernel H Λ x y = ∑_{l_i ≤ Λ} H(l_i/Λ) φ_i(x) φ_i(y)`.
* `kernel_decay_of_propagation`: if `S` is complete, `cos(t√(-Δ))` has finite propagation speed and `|f(x)|² ≤ CΛ^m‖f‖₂²` on `E_Λ` for `Λ ≥ 1`, then `|S.kernel H Λ x y| ≤ CΛ^m/(1+Λd(x,y))^N` for `Λ ≥ 1`, for `H` smooth, even, zero for `|t| ≥ 1`.
* `IsLaplace.exists_hasPropagation`, `IsLaplace.hasSupBound`: the two hypotheses on a compact Riemannian manifold, with `m = d`.
* `IsLaplace.E_eq`: `E_Λ` is the span of all the smooth eigenfunctions with frequency at most `Λ`; it does not depend on `S`.

**Proof.**
1. *The system of a basis.* `l_i = √lam_i`; the family is complete in the sense of Parseval, because the span of the `φ_i` is dense (`IsLaplaceEigenbasis.complete`).
2. *`B_L` is a kernel.* With `H(t) = a(t²)` and `Λ = √L`: `H(l_i/Λ) = a(lam_i/L)`. The terms with `lam_i = L` are zero, `a(1) = 0`. `H` is smooth, even, and zero for `|t| ≥ 1`, as `a = 0` on `[3/4, ∞)`.
3. *The kernel does not depend on the basis.* Let `S`, `S'` be two systems, `c_ij = ∫φ_iφ'_j`. As `E_Λ` is the same, `φ_i = ∑_j c_ijφ'_j` and `φ'_j = ∑_i c_ijφ_i` (sums over frequencies `≤ Λ`), and `c_ij = 0` if `l_i ≠ l'_j`. So `∑_i H(l_i/Λ)φ_i(x)φ_i(y) = ∑_{i,j} H(l'_j/Λ)c_ijφ'_j(x)φ_i(y) = ∑_j H(l'_j/Λ)φ'_j(x)φ'_j(y)`.
4. *`L ≥ 1`.* If there is no eigenbasis there is nothing to prove. If not, fix one, `(φ⁰, lam⁰)`, and take the constant `C₁` of its system. By 3 it serves for all.
5. *`lam₁ ≤ L ≤ 1`.* `lam⁰₁ ≤ lam₁`: `φ_1` is not orthogonal to all the `φ⁰_i`, so `lam₁ = lam⁰_i` for some `i`, and `i ≠ 0`. The kernel is at most `B = max ∑_{lam⁰_i ≤ 1}|φ⁰_i(x)||φ⁰_i(y)|`, and `L^{d/2}/(1+√L d(x,y))^N ≥ (lam⁰₁)^{d/2}/(1+diam M)^N`. Take `C₂ = B(1+diam M)^N/(lam⁰₁)^{d/2}` and `C = C₁ + C₂`.
