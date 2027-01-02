# What Lean checks in Study 026

**Partial verification.** The proofs in [Study026.lean](Study026.lean) check 23 supporting statements. The [paper](../paper.pdf) supplies the matrix arguments and how the estimates fit together. A proof of an inequality conditional on scalar inputs leaves the interpretation and derivation of those inputs to the written proof.

| Paper | Formal statement | Scope |
|---|---|---|
| Section 2 | `clippedRank` | Deduces the rank bound from the two scalar inequalities on root energy and clipped norm. |
| Section 3.1 | `powerTail` | Exponent bound given the range of the moment parameter. |
| Section 3.1 | `conditionalChoice` | In a nonempty finite rational average some value is no larger than the mean. Use equiprobable choices. |
| Section 3.2 | `barrierGap` | Gap between the scaled mean scores from the two scalar estimates. |
| Section 3.2 | `massTrace` | Unit signed rows and diagonal upper bounds imply total mass at most the dimension times the bound. |
| Section 3.2 | `copyBudget` | Padded count from the bound on scaled total mass and one rounding charge per active index. |
| Section 3.2 | `copyScale` | Bound on the unrounded multiplier under the defining square identity. |
| Section 3.2 | `rounding` | Per-index squared-weight loss from rounding down by at most one grid step. |
| Section 4 | `splitCost` | Scalar squared-sum inequality with a free parameter. |
| Section 4 | `pairCost` | Subtracts the diagonal bound. For weighted rows absorb the extra factor $1+\varepsilon$ into the mean term. |
| Section 4 | `diagonalClip` | Positive diagonal excess is bounded by the squared entry sum of a real array in given coordinates. For the complex argument only the real diagonal is needed, with zeros elsewhere. |
| Section 4 | `weightedOverlap` | Reduces the weighted pair estimate to $8\varepsilon D$ under the threshold and mean bounds. |
| Section 5 | `mixSchedule` | Arithmetic bound for a single exponent given a ceiling estimate and a preceding sum bound. |
| Section 5 | `errorStep` | Bounds one weighted error step given the scalar recurrence and energy control. |
| Section 5 | `iterError` | Finite telescoping of a weighted recurrence with a zero terminal value. |
| Section 5 | `summableError` | Finite sum of inverse squares at most two. |
| Section 5.1 | `blocksChebyshev` | Bad fraction from the given mean and variance inequality. |
| Section 5.1 | `signCost` | Success probability lower bound given the two scalar moment estimates. |
| Section 5.1 | `successFraction` | Exact arithmetic for the three failure terms. |
| Section 5.1 | `scalarDensity` | Arithmetic for the overlap of a good fraction with a retained half. |
| Section 6 | `unionSum` | Product of two subset sums as a sum over pairs with union contained in the index. |
| Section 6 | `unionExponent` | Intersection cardinality identity. |
| Section 7 | `clippedTrace` | The square of a clipped nonnegative number is bounded by the cutoff times the number. |

## Gaps

There is no formal theorem here for Theorems 1.1, 2.1 or 8.1 or Corollary 7.1. In particular Lean does not derive the rectangular scaling limit, character and moment estimates, barrier updates, eigenvalue or SVD inequalities, covariance conditions, full schedule, tail control, erasure argument, circuit construction and costs, operator space implication, Gaussian reduction or binary obstruction. No cited external result is certified here. The Python examples are separate.

## Reproduce

Use Lean 4.19.0 with the supplied Lake manifest and pinned mathlib revision. From this directory run

```sh
lake exe cache get
lake build Study026
lake env lean -DwarningAsError=true Study026.lean
lake env lean -DwarningAsError=true Audit.lean > current.txt
diff -u axioms.txt current.txt
```

The release check used the pinned Lean and a local dependency cache. [Audit.lean](Audit.lean) traverses the dependencies of 26 safe local declarations including generated declarations. It prints each of the 23 theorem reports. [Expected output](axioms.txt) uses only propositional extensionality, classical choice and quotient soundness. This checks dependencies, leaving the mathematical interpretation to the reader.
