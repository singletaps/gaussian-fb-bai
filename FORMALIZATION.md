# From the manuscripts to Lean

Start with [GaussianBAI.lean](lean/GaussianBAI.lean) and
[Defs.lean](lean/GaussianBAI/Defs.lean). The library uses zero-based indices.
A row of a `UnitGap` matrix is a mean vector with its diagonal entry at least
one unit above every other entry. `Base.column` is a full variance.
`halfVar` divides it by two. This factor matters when translating a
variance inequality to a Gaussian cost.

The table describes what the **types** of the formal results establish.
Numbers refer to the [three- and four-arm manuscript](docs/三四臂无参考值.md).
The [named axiom reports](audit/AXIOMS.txt) include the fully qualified names.

| Source | Lean entry point and conclusion | Further argument in the manuscripts |
|---|---|---|
| [A](docs/高斯最优臂识别.md) and [variance lemma](docs/方差引理.md) | [`Base.variance_lower`](lean/GaussianBAI/Base/Main.lean) gives a column variance bound for $K\ge5$ under gap, probability and cutoff conditions. | Conditional expectation, policy construction, the converse, localization and the $K=2$ calculation. |
| [H and I](docs/小臂数与参考值.md) | [`no_fixed_cutoff_three` and `no_fixed_cutoff_four`](lean/GaussianBAI/Base/Small.lean) give counterexamples. [`variance_with_reference`](lean/GaussianBAI/Base/Complete.lean) uses diagonal and row-sum conditions. | Transfer of the reference constraint, the minimax claim and reduction to a bounded class. |
| [B](docs/复合模型的指数.md) | No Lean theorem for the general minimax recursion. [Finite mesh tests](verification/base/test_game.py) cover small examples. | Both operator comparisons, the existence of the limit and the approximation guarantee. |
| 1 and 2 | The pathwise bounds for [the rational construction](lean/GaussianBAI/Theorem1_K3RationalConverse.lean) and [the algebraic construction](lean/GaussianBAI/Theorem2_K3AlgebraicConverse.lean) give a switch time and two labels for a given sequence of actions. | A causal switch, Gaussian likelihood ratios and change of measure. |
| 3 | [`theorem3_k3_lower_bound` and `theorem3_attainment`](lean/GaussianBAI/Theorem3_K3LowerBound.lean) give the matrix bound $125/1152$ and its witness at cutoff $5/12$. | From the matrix bound to an achievable exponent. |
| 4 | [`theorem4_k4_static_bound`](lean/GaussianBAI/Theorem4_K4StaticBound.lean) gives a half-variance of at least $2107/22500$ in some column at cutoff $3/10$. | Static potential and error analysis. |
| Proposition 1 | [`proposition1_convex_obstruction`](lean/GaussianBAI/Prop1_K4ConvexObstruction.lean) assumes convexity, cyclic symmetry and a two-coordinate witness and constructs a failure below $3/32$. | Deriving the witness and the scope of the potential class. |
| 5 | [Tail cases](lean/GaussianBAI/K4/Tails.lean), [ball cases](lean/GaussianBAI/K4/Balls.lean), [integer evaluators](lean/GaussianBAI/K4/IntDualSound.lean), [tree soundness](lean/GaussianBAI/K4/ReplaySound.lean) and [conditional global assembly](lean/ReviewAssembly.lean#L167). | The concrete certificate check is native. The probabilistic argument includes density cancellation, amortization, tail bounds and removing the box. |
| 6 | [Two cutoffs and perturbation](lean/GaussianBAI/Theorem6_K3StrictSeparation.lean). `theorem6_final_exponent` compares explicitly defined real constants. | Justifying the pilot, projection, pruning, switching, error decomposition and passage to $E^*(3)$. |
| 7 | [`theorem7_causal_boundary`](lean/GaussianBAI/Theorem7_K3SharpConverse.lean#L1619) covers the ordered exit cases for a common reference and a fixed menu. | First exit, symmetry, measurable choice, rounding, martingale concentration and the finite union bound. |
| 8 | For every fixed $R\ge1$, Lean proves the [upper](lean/GaussianBAI/Theorem8_K3HjiCeiling.lean#L1186) and [lower](lean/GaussianBAI/Theorem8_K3HjiCeiling.lean#L1691) finite-horizon bounds and the [exact limit](lean/GaussianBAI/Theorem8_K3HjiCeiling.lean#L1741) of the deterministic three-score recursion. | Relating this limit to $E^*(3)$ uses Theorem 6. No extension to an unspecified class of policies is claimed. |
| 9 | [`theorem9A_attainment` and `theorem9B_universal_3inst_floor`](lean/GaussianBAI/Theorem9_K3ThreeInstFloor.lean) address fixed matrices. `four_tier_separation_chain` orders explicit constants. | Sets with repeated labels, probabilistic achievability and identification of operational quantities in the chain. |

## Three points to inspect

### Four arms and the finite check

[ReplaySpec](lean/GaussianBAI/K4/ReplaySpec.lean) defines executable integer
and rational checks. [IntDualSound](lean/GaussianBAI/K4/IntDualSound.lean)
relates the four-arm numerators, including the directional Hessian, to
the real quantities in [DualCore](lean/GaussianBAI/K4/DualCore.lean).
[ReplaySound](lean/GaussianBAI/K4/ReplaySound.lean) proves the local checks
and subdivisions sound, including the coupled prism geometry.

The additional [ReviewSpec](lean/ReviewSpec.lean) builds every box directly
from the grid cuts, checks each slice on the root triangle and checks each
interior block with `checkInteriorBlock`. The [assembly proof](lean/ReviewAssembly.lean)
uses interval coverage in all three axes, normalizes the three free coordinates
of each face by $1-c>0$, and handles the tails, translation and simultaneous
permutation of arms and labels. Any tie breaking consistent with the sorted
order is allowed. Its conclusion has the following form.

```lean
theorem global_bound {c : Bundle} (accepted : checkBundle c = true)
    (μ p : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ)
    (hp : Adaptive μ p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 μ p M
```

This is a conditional theorem. The [second reader](lean/ReviewNative.lean)
decodes the archived trees with Lean's JSON library. It returns success only
when the complete `checkBundle` evaluates to true. The kernel has not reduced
this entire concrete computation. No compiled result enters the proof context.
The reader and the [streaming replayer](lean/GaussianBAI/K4/Replay.lean)
share the same mathematical checks. [Python](verification/small_k/verify_k4_exact_proof.py)
recomputes them separately on the same archive. Agreement can still miss
a common modeling error.

### Three arms and the order of play

At an ordered exit point $a$, the reference $\nu$ is chosen before the
continuation $b$. A statement of the form $\forall b\,\exists\nu$ does not
imply $\exists\nu\,\forall b$. The [`CausalCover` predicate](lean/GaussianBAI/Theorem7_K3SharpConverse.lean#L618)
also fixes the three shifts before quantifying over $b$. The two indices whose
costs are small may depend on $b$. Every certified leaf checks membership in
the shift lists. [`shift_menu_size`](lean/GaussianBAI/Theorem7_K3SharpConverse.lean#L609)
counts $25+80+80=185$ labelled codes and proves the two lists have no repeated
entries. The Python calculation separately enumerates the 185 distinct mean
vectors including reflections. The older pointwise result follows as a corollary.

### Three scores and the Bellman domain

The [matrix domain](lean/GaussianBAI/Theorem8_K3HjiCeiling.lean#L638)
intersects the bounded box with the unit-gap class. The unrestricted box
would admit the zero matrix, giving value zero at the origin. With a fixed
$R\ge1$, horizon $N\ge1$, and $\beta>0$, the formal development proves

$$
\frac{125}{1152}-\beta\log 3-\frac{2R^4}{N\beta}
\le V_N(0) \le
\frac{125}{1152}+\frac{2\sqrt6}{3\sqrt N}.
$$

The local tuning lemma still takes a comparison premise. The upper-bound
proof now derives that premise by induction. The limit theorem specializes
the lower estimate to $\beta=N^{-1/2}$. Its conclusion concerns the specified
deterministic Bellman iteration. It leaves open the exact value of the
three-arm minimax exponent in the original Gaussian model.

## How to review a claim

1. Read the exact type and the definitions in its hypotheses.
2. Trace which reductions are still in the manuscript. In particular, check
   whether a witness can depend on later observations or actions.
3. Inspect the axiom list and rerun the verification commands in the [README](README.md).
4. Report a discrepancy with a declaration name, section number and a reproducible example.

This organization follows the emphasis on statement fidelity in
[Formal Papers](https://github.com/google-deepmind/formal-papers) and the
[Formal Conjectures proof guidance](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md).
This is an independent project.
