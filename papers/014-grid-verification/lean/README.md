# What Lean checks

[Paper](../paper.pdf) · [Lean source](GridVerification.lean) · [Generated axiom report](axioms.txt)

The file contains 25 checked supporting results. Neither Theorem 1.1 nor Corollary 6.3 has a complete Lean proof. A statement that assumes a linear algebra model, inequality or count checks the deduction from those assumptions. The paper has to supply the assumptions.

## Reproduce

Use the pinned Lean and mathlib 4.19.0. With elan and Git installed, run in this directory.

```sh
lake update
lake exe cache get
lake env lean GridVerification.lean > run.txt && diff -u axioms.txt run.txt
```

With a matching mathlib build already on `LEAN_PATH`, use `lean GridVerification.lean` in the last command. Check the exit status. The report lists only subsets of propositional extensionality, classical choice and quotient soundness. There are no added axioms or admitted proofs.

## Statement guide

| Lean declaration | What is proved | Where it enters |
|---|---|---|
| `solve_fiber` | Given a left inverse and the range as a kernel, solving for the invisible coordinates is equivalent to the two reduced equations. | §3.1 |
| `lifted_kernel` | Substituting the residual variation gives a trivial block kernel when the substituted map has trivial kernel. | Lemma 3.2 |
| `joint_polarization` | The four sign products give four times the six-term combination with the report coefficient included. The identity works in any commutative ring. Division by four is used in the paper. | Lemma 3.1 |
| `penalty_bounds` | Comparing the objective at two points bounds both residual and distance. | Lemma 3.2 |
| `degree_budget` | The upper bound on the number of lifted equations implies the factor $8^s$. | Lemma 4.1 |
| `per_cut` | Total weight cannot grow if degree at most doubles and each child loses a dimension. | Lemma 4.1 |
| `sum_grid` | Given the weighted sum and a common dimension cap, sum the bounds on the grid. | §4 |
| `high_dimension` | The integer ceiling gives the required strict codimension inequality. | §4 |
| `inverse_splits` | Subtracting a normalized section preserves a map killing the section and kills the basis image. | §5.2 |
| `basis_remainder` | A vector in the column space is recovered from the selected rows. | §5.2 |
| `quotient_loss` | An injective family killed by a linear map bounds the dimension of its image. | §5.2 |
| `mixed_modulo` | If the map kills homogeneous responses, any particular response with the same right side gives the same projected value. | §5.3 |
| `second_correction` | The previous identity persists after including the extra quadratic report term. | §5.3 |
| `joint_limit` | Subtraction of a direction killed modulo the output space preserves the residual. | §5.3 |
| `pure_loss` | Intersecting with a pure input space loses at most the ambient codimension. | §6 |
| `enough_light` | The omission count implies that three exceptional column sets fit disjointly. | Lemma 6.1 |
| `three_stages` | The three successive codimensions satisfy the strict restoration thresholds. | Lemma 6.2 |
| `pole_cut` | A term above twice a common pole bound contributes only positive powers. | §6 |
| `stationary_chart` | A product equality holds along a line when its first factor is fixed and its right side varies compatibly. | Lemma 7.1 |
| `isolated_pair` | The two real equations in the example force the origin. | §7 |
| `pair_probability` | The sum-of-squares inequality used in the conditioning argument. | §7 |
| `square_rank_loss` | The exponent contributed by a rank class is at least three quarters of $n^2$. | §7 |
| `threshold` | Derives the denominator 324 from the logarithmic inequality for $b$ at least two. | Theorem 1.1 |
| `two_threshold` | Derives the denominator 8 at the binary endpoint. | Theorem 1.1 |
| `bit_tradeoff` | Combines the cost alternatives into the final minimum bound. | Theorem 1.1 |

## Where the written proof is essential

Lean does not construct an affine section or a minimizer. It does not derive stationarity, the chain rule, the tensor decomposition, the existence of a generic center or the transport of incidence by a field automorphism. The geometric degree bound, transcendence arguments, projection count and algebraic set cover are on paper.

The valuation ring, coefficient field, choice of Laurent parameter, extension of derivations, normalized basis over the series ring and the passage to the residue all need the written proof. So do the Vandermonde and pivot arguments, the symmetry and summation maps restoring the trace tensor, tensor powers and the exponent comparison. Lean also leaves the pivot probability, rank distribution, passage from verification trees and scope examples to the reader. The executable Python file is a separate collection of finite checks.
