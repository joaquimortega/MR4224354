# M06: selection of the cubes (`Selection`)
This is the argument of `[C]` p. 2-3, in the box `ψ_k(B)`. For `Q₀`: `ψ = id`, `S = Q∩Q₀`.

* `continuousOn_measureReal_cube_inter`: for `0 < l < l' ≤ 2`, `0 ≤ V(S_{l'}∩P)-V(S_l∩P) ≤ V(S_{l'} ∖ S_l) ≤ Λ|closedBall x (l'/2) ∖ closedBall x (l/2)| = Λ(l'^d-l^d)` (`Real.volume_pi_closedBall`; `ψ(b')∖ψ(b) ⊆ ψ(b'∖b)`), and `V(S_l) ≤ Λ < ∞`. So the difference is `≤ Λ|l^d-l'^d|`: continuous. The inequality is proved in the review rv2 (`scratch/rv2_a.lean`, `f2`, copied below).
```lean
theorem f2 {d : ℕ} (A : BoxAtlas d M V κ) (k : κ) (x : Fin d → ℝ) (P : Set M) (l l' : ℝ) :
    V (A.cube k x l' ∩ P) ≤ V (A.cube k x l ∩ P) +
      A.Λ * volume (closedBall x (l' / 2) \ closedBall x (l / 2)) := by
  set D := (closedBall x (l' / 2) \ closedBall x (l / 2)) ∩ unitBox d
  have hD : MeasurableSet D :=
    (measurableSet_closedBall.diff measurableSet_closedBall).inter measurableSet_Icc
  have : A.cube k x l' ∩ P ⊆ (A.cube k x l ∩ P) ∪ A.ψ k '' D := by
    rintro _ ⟨⟨u, ⟨hu, hB⟩, rfl⟩, hP⟩
    by_cases h : u ∈ closedBall x (l / 2)
    · exact Or.inl ⟨⟨u, ⟨h, hB⟩, rfl⟩, hP⟩
    · exact Or.inr ⟨u, ⟨⟨hu, h⟩, hB⟩, rfl⟩
  refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
  gcongr
  exact (A.measure_image_le k D inter_subset_right hD).trans (by gcongr; exact inter_subset_left)
```
* `exists_side`: let `f(ψ_k(x)) > 0` (else `-f`). `g(l) = V⁺(S_l)-KV⁻(S_l)`, continuous on `(0,2]`. `V⁺(S_l) > 0` for all `l ∈ (0,2]`: near `x` in `B` one has `f∘ψ_k > 0`, and small cubes have positive volume (`measure_cube_bounds`). For small `l`, `V⁻(S_l) = 0`, so `g(l) > 0`.
  If `g > 0` on `(0,2]`: `l = 2`, unbalanced. If not, `g` has a zero `l` by the intermediate value theorem: `V⁺ = KV⁻`, `V⁺ > 0`, so `V⁻ ≠ 0`: limit case, and `IsUnbalanced` with equality. (`[C]`: "for side length `l = 2` it is balanced", which is right for one box; for several boxes the whole box can be unbalanced.)
* `exists_selection`. For each `k` let `β_k = {x ∈ B : f(ψ_k x) ≠ 0}`, `l_k(x)` the side of `exists_side` with `K = balanceConst`. `Besicovitch.exist_disjoint_covering_families` for the `BallPackage` with `c = Subtype.val`, `r = l_k/2 ≤ 1`, `τ = goodτ E` (`one_lt_goodτ`, `isEmpty_satelliteConfig_multiplicity`, `E = Fin d → ℝ`): `N = multiplicity E ≤ 5^d` families (`multiplicity_le`, `finrank_fin_fun`), each of pairwise disjoint closed cubes; together the open cubes cover `β_k`.
  Every family is countable (`Set.PairwiseDisjoint.countable_of_nonempty_interior`; the closed ball with `r > 0` has interior points), and the sets `S_x` of one family are disjoint and compact.
  `m = ∫|f| ≤ ∑_{k}∑_{i<N}∑_{x∈s_{k,i}}∫_{S_x}|f|`, because `{f ≠ 0} ⊆ ⋃_kψ_k(β_k)`. So one of the `#κ·N ≤ K₀` families has `∑_x∫_{S_x}|f| ≥ m/K₀`. (Work with `∫⁻` or with `integral_iUnion`; the sums are summable by `hasSum_integral_iUnion`.)
  Remove the cubes that are not full: their sum is `≤ (m/(10K₀V₀))∑V(S_x) ≤ m/(10K₀)`. The rest have sum `≥ (9/10)m/K₀`. `l` on `Fin d → ℝ` is the extension of `l_k` by any value.
* `lemma1` (proved in the review rv2): `m > 0` gives `F > 0`, `V₀ > 0`, `κ ≠ ∅`, `K > 0`. `f⁻ ≤ F1_{f<0}`, so `∫_Sf⁻ ≤ FV⁻(S) ≤ FV⁺(S)/K ≤ FV(S)/K = mV(S)/(100K₀V₀) ≤ (1/10)∫_S|f|` by `IsFull`. As `|f| = f⁺+f⁻`: `∫_Sf⁺ ≥ (9/10)∫_S|f|` and `∫_Sf⁻ ≤ (1/10)(∫f⁺+∫f⁻)`, i.e. `∫_Sf⁻ ≤ (1/9)∫_Sf⁺`.

## Implementation notes
* `exists_selection` is split in four private lemmas: `exists_disjoint_families` (Besicovitch in one box), `integral_abs_le_sum_tsum`
  (the cubes cover `{f ≠ 0}`), `exists_family_le` (pigeonhole) and `le_tsum_full` (removal of the cubes that are not full).
* New public lemmas: `posVol_neg`, `negVol_neg`, `familyCount_nonneg`, `familyCount_pos`, `one_le_familyCount`, `norm_pos_of_integral_abs_pos`.
  The difference of volumes `f2` of this document is `BoxAtlas.measure_cube_inter_le_add`.
