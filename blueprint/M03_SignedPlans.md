# M03: Proposition 1 (`SignedPlans`)
The paper takes `μ = δ₀`, `ν = δ₁` and says that the general case follows by density. Weak-* density is not enough without some continuity of the cost, so we average the plans of the paper. They have marginals `(δ₁,δ₀)`, not `(δ₀,δ₁)`; we write them in the right order.

**`exists_isSignedCoupling_lintegral_le`.** `n ≥ 1`. For `s,t ∈ [0,1]`: `x_j = s+j(t-s)/n`, `0 ≤ j ≤ n`, `m_j = (x_{j-1}+x_j)/2`, `1 ≤ j ≤ n`: all in `[0,1]` (convex combinations: `x_j = (1-j/n)s+(j/n)t`). Let `π = μ⊗ν` (any coupling), and
`P = (s,t) ↦ (s,s) + ∑_{j=1}^n (s,t) ↦ (m_j,x_j)`, `N = ∑_{j=1}^n (s,t) ↦ (m_j,x_{j-1})` (sums of the images of `π` by these continuous maps).
First marginals: `P.map fst = μ + ∑(m_j)_*π = μ + N.map fst`. Second: `P.map snd = (x_0)_*π + ∑_{j=1}^n(x_j)_*π = (x_n)_*π + ∑_{j=1}^n(x_{j-1})_*π = ν + N.map snd`, since `x_0 = s`, `x_n = t` (`Finset.sum_range_succ`, `sum_range_succ'`).
So `ρ = P-N` is a signed coupling (`isSignedCoupling_sub`), `|ρ| ≤ P+N`. Cost: on the diagonal `0^p = 0` (`p > 0`); each of the other `2n` maps has `|x-y| = |t-s|/(2n) ≤ 1/(2n)`, so the total is `≤ 2n(2n)^{-p}`. The maps can be defined with `Set.projIcc` or by `⟨_, proof⟩`.

**`proposition1`.** `(2n)^{1-p} → 0` as `p > 1` (`tendsto_rpow_neg_atTop`), so `signedCost ≤ ofReal((2n)^{1-p}) → 0` (`le_of_tendsto'`).

## Implementation notes
* The positive and negative parts are the private definitions `posPlan n π` and `negPlan n π`
  (indices `j < n`, points `(m_{j+1}, x_{j+1})` and `(m_{j+1}, x_j)`), for an arbitrary plan `π`;
  their marginals are `map_fst_posPlan`, `map_snd_posPlan`, their cost
  `lintegral_posPlan_add_negPlan_le`.
