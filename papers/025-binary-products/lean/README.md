# Partial Lean verification of Study 025

[Study025.lean](Study025.lean) checks 16 results using Lean 4.19.0 and Mathlib. Theorems 1.1 and 1.2 and Corollary 5.1 have written proofs. There is no end-to-end formalization of the storage model or of the probability estimates.

| Part of the paper | What Lean checks | What the paper supplies |
| --- | --- | --- |
| Common answers in Section 2 | `sameInputs` for the first projection of a common graph, `graphDrop` for a union, `oneBatchLoss` for powers of two, `batchCount` for all columns in a given binary subspace | Identification with agreement, the count of compatible matrices, uniformity and normalization |
| Lemma 2.1 | `balancedRatio` and `powerRatio` prove the algebra for the equal-label ratio after setting the variables to the two roots. `aggregate` sums given edge inequalities under a total entropy budget and incidence identity. `iterateWeight` iterates a scalar recurrence. | The edge cases, Hölder step, logarithmic comparison, entropy bound on the actual cube and conditional expectation |
| Section 3 | `missBound` divides by a positive avoidance probability. `baseline` checks rational constants. `halfBase` checks the power comparison at the chosen width parameter. | Lemma 3.1, sampling, tail exponents, the choice of parameters and both certificate bounds |
| Section 4 | `smallPatterns` bounds a truncated sum from a given pattern count. `ambientVolume` counts pairwise disjoint sets. `leafPayment` sums per-leaf inequalities with a common factor. `decoderBound` divides the final estimate. | Realization as padded paths, disjointness and avoidance, the large-fiber estimate, hyperbolic cosine bound, width and exponents |
| Examples and Section 5 | `weightCertificate` proves that containment and equal cardinalities identify the set of ones. | Storage constructions, the zero-redundancy proof, affine extension, examples and limitations |

## Reproduce

From this directory with elan installed, use the [pinned toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json).

```sh
set -eu
lake exe cache get
lake build Study025
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) traverses dependencies of all safe local declarations and rejects local axioms or dependencies beyond `propext`, `Quot.sound` and `Classical.choice`. The [report](axioms.txt) covers 21 safe declarations including the graph definition and generated declarations. The release check compiled the source with the pinned compiler and a local Mathlib cache, then ran the audit. The audit checks dependencies. The match to the paper still requires reading the formal hypotheses.
