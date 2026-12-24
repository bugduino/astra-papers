# Lean verification for Study 011

**Partial verification.** The main formal theorem is an implication. Its two mathematical hypotheses have written proofs in Sections 2–4 of the [paper](../paper.pdf). A successful build checks the implication and the separate lemmas below. It leaves the signed estimates and the external geometric theorems to the reader.

## Start here

[Headline.lean](src/Headline.lean) contains the statement to compare with Theorems 1.1 and 1.2.

```lean
theorem headline (a : SignedMoving) (b : SignedPerSplit) : ProductWeights ∧ AbsoluteCuts
```

- [SignedMoving](src/SignedMoving.lean) assumes a bound on signed sums over full codes for grouped powers of an uncontracted circuit array.
- [SignedPerSplit](src/PerSplit.lean) assumes the analogous estimate when every oriented cut has its own rank budget. Both use [SignedCap](src/SignedRate.lean), with all full codes and all sign assignments allowed at each sufficiently large power. The budget applies to the original array. The power need not itself have that circuit cost.
- `ProductWeights` gives the two conclusions of Theorem 1.1 with the same positive constant and thresholds. The auxiliary theorem `product_weights` takes the minimum of the two rates after accounting for the square, and the maximum of the two thresholds of each kind.
- [AbsoluteCuts](src/PaperClaims.lean) gives Theorem 1.2 at every sufficiently large even moving length $2t$ up to $2\lfloor\sqrt h\rfloor$. Use $t=\lfloor\sqrt h\rfloor$ for the theorem in the introduction. The same file states `signed_consequences` for further deductions.

The excluded case of zero competitor in the paper needs no separate hypothesis in Lean. The formal inequalities multiply through by the squared norms. The function `mass` is squared norm and `overlap` is the unnormalized sum of products of magnitudes. [Equivalence.lean](src/Equivalence.lean) proves the normalized interpretation for the two comparisons.

[Products.lean](src/Products.lean) models previously computed products as shared wires, with free affine operations and no truncation of intermediate degrees. [Models.lean](src/Models.lean) defines the measured arrays, sums and cuts. `Partitions` charges a single total count. `PerCut` uses a separate factorization for each nonempty proper subset. Both orientations count. The closure in the mixed comparison surrounds the whole sum. No bound on a component norm is assumed.

## Guide to the proofs

Numbers in identifiers such as `Goal535` distinguish mathematical statements. Section numbers refer to the current paper.

| Section | Verified material | Scope |
| --- | --- | --- |
| 2 | [Rank integrals](src/CutMeasure.lean), finite encodings, grid and boundary calculations | The numerical integral is related to ordered increments under the stated symmetry. The identification with spectral price and the signed comparison in Proposition 2.1 use written proofs. |
| 3 | [Passing to partial codes](src/SignedRate.lean), weighted switching and marginal identities | The additive reference is supplied or constructed over the chosen field. The fixed-power extension to general abelian groups is written. The [stationary assertion](src/Grouped534.lean) (534) assumes a separate estimate for joint contractions through `joint_box`. |
| 4 | Finite color, share and budget calculations | The Gaussian estimates and the pricing of circuit trees and cuts are written. Together with Section 2 these supply the two hypotheses above. |
| 5 | [Fourth moment](src/CodeMoment.lean), [adaptive contraction](src/CodeAdaptive.lean), the reduction for circuits alone (535) and with products (539) | The finite estimates include the history-dependent projection (538). The asymptotic comparisons use the signed hypotheses. The uncontracted application (532) uses the per-cut hypothesis. |
| 6 | [Marginals](src/Marginal537.lean), [operator estimate](src/Operator.lean), error spans (536), polynomial expansions and common recovery (540) | The elementary bounds (537) are separate. The array and recovery consequences use the relevant comparisons. The smooth and rational Taylor arguments are written. |
| 7 | [A common detector](src/Detect533.lean) (533) | Requires the array comparison and a supplied span satisfying the budgets. The stability argument producing the span is written. |
| 8 | [Compressed diagonal](src/Absolute551.lean) (551), pinning and perturbation estimates (552) | The comparison enters through the arithmetic estimate. The compression uses the supplied additive structure. The derivative applications and neighborhood refinement are written. |

The formal reductions can have different admissible constants from the written arguments. In the compression proofs the normalized map is $q^{-t}B^*$, so distance from the identity is scaled by $q^{-t}$ relative to the paper's unnormalized matrix.

## Reproduce the checks

Use Lean and Mathlib v4.19.0, Git, Bash, Make and Python 3. From the [study directory](../README.md) with Elan installed, run

```sh
make deps
make proof
```

The first command downloads dependencies. The second runs [replay.py](check/replay.py) in the Lake environment. It recompiles every source in import order and treats warnings as errors. To use one worker, run `JOBS=1 make proof`. With an existing matching Mathlib environment and `LEAN_PATH` set, run `python3 check/replay.py` directly in this directory.

[The declaration audit](check/audit.py) checks the printed dependencies requested by the verification modules. [The environment audit](check/foundations) traverses the dependencies of all safe declarations in the study, including generated entries. It excludes unsafe compiler programs as roots. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as foundational dependencies.

The release check covered 310 modules, 594 named declarations and 2,340 safe declarations including generated entries. These counts describe the audit. They do not measure how much of the paper is formalized. Hypotheses passed as arguments to a theorem are visible in its type and do not appear in an axiom report.
