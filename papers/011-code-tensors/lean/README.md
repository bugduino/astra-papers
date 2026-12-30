# Lean verification for Study 011

**Partial verification.** There are two main implications. Their hypotheses have written proofs in Sections 2–4 of the [paper](../paper.pdf). A successful build checks the implications and the separate lemmas below. The geometric inputs, the proof of the moving estimates and the full simultaneous result in Theorem 1.3 remain outside Lean.

## Start here

[Headline.lean](src/Headline.lean) contains the statement to compare with Theorems 1.1 and 1.2.

```lean
theorem headline (a : SignedMoving) (b : SignedPerSplit) : ProductWeights ∧ AbsoluteCuts
```

- [SignedMoving](src/SignedMoving.lean) assumes a bound on signed sums over full codes for grouped powers of an uncontracted circuit array.
- [SignedPerSplit](src/PerSplit.lean) assumes the analogous estimate when every oriented cut has its own rank budget. Both use [SignedCap](src/SignedRate.lean), with all full codes and all sign assignments allowed at each sufficiently large power. The budget applies to the original array. The power need not itself have that circuit cost.
- `ProductWeights` gives the two conclusions of Theorem 1.1 with the same positive constant and thresholds. The auxiliary theorem `product_weights` takes the minimum of the two rates after accounting for the square, and the maximum of the two thresholds of each kind.
- [AbsoluteCuts](src/PaperClaims.lean) gives Theorem 1.2 at every sufficiently large even moving length $2t$ up to $2\lfloor\sqrt h\rfloor$. Use $t=\lfloor\sqrt h\rfloor$ for the theorem in the introduction. The same file states `signed_consequences` for further deductions.

[Growing.lean](src/Growing.lean) treats the special case of [Theorem 1.3](../paper.pdf#page=3) with one larger circuit, no additional small circuits and a uniform rank allowance on every oriented cut.

```lean
theorem large_contraction (moving : LargeMoving) : LargeContraction
```

- The hypothesis is a special case of [Proposition 4.1](../paper.pdf#page=11). For every fixed $0<\varepsilon<1/2$ and sufficiently large $h,t$ with $t\le\lfloor\sqrt h\rfloor$, the moving array allows one circuit with at most $q^{(1/2-\varepsilon)\sqrt{2t}}$ products and at most $q^{1-\varepsilon}$ cut products **in total**. For every partial code $E$ on $2t$ rows the square of the sum of magnitudes over $E$ is at most $q^{t-\beta/\sqrt{\ln(2t)}}$ times the squared norm for some common $\beta>0$. This includes the closure. See [MixedMovingBound](src/SplitApply.lean).
- The conclusion gives the same circuit budget on all surviving rows after product contraction, with rank at most $q^{1-\varepsilon}$ **per oriented cut**. The squared absolute overlap is at most $q^{-2c/\sqrt{\ln(2t)}}$ for some $c>0$. The conclusion includes the closure of the whole sum.
- The proof applies the premise at $\varepsilon/2$. It pays for $3^j$ products per original multiplication when contracting $j$ stationary rows and for combining the cut budgets. The written proof can also retain the long list of small circuits and the larger rank allowances depending on the cut. The Lean implication does not include those two improvements.

The excluded case of zero competitor in the paper needs no separate hypothesis in Lean. The formal inequalities multiply through by the squared norms. The function `mass` is squared norm and `overlap` is the unnormalized sum of products of magnitudes. [Equivalence.lean](src/Equivalence.lean) proves the normalized interpretation for the two comparisons.

[Products.lean](src/Products.lean) models previously computed products as shared wires, with free affine operations and no truncation of intermediate degrees. [Models.lean](src/Models.lean) defines the measured arrays, sums and cuts. `Partitions` charges a single total count. `PerCut` uses a separate factorization for each nonempty proper subset. Both orientations count. The closure in the mixed comparison surrounds the whole sum. No bound on a component norm is assumed.

## Guide to the proofs

Numbers in identifiers such as `Goal535` distinguish mathematical statements. Section numbers refer to the current paper.

| Section | Verified material | Scope |
| --- | --- | --- |
| 2 | [Rank integrals](src/CutMeasure.lean), finite encodings, grid and boundary calculations | The numerical integral is related to ordered increments under the stated symmetry. The identification with spectral price and the signed comparison in Proposition 2.1 use written proofs. |
| 3 | [Passing to partial codes](src/SignedRate.lean), weighted switching and marginal identities | The additive reference is supplied or constructed over the chosen field. The fixed-power extension to general abelian groups is written. The [stationary assertion](src/Grouped534.lean) (534) assumes a separate estimate for joint contractions through `joint_box`. |
| 4 | Finite color, share and budget calculations | The Gaussian estimates and the pricing of circuit trees and cuts are written. Sections 2–4 supply the two signed estimates and the partial-code estimate. |
| 5 | [Prefix counts](src/MaskMoment.lean), [projection cost](src/PrefixLoss.lean), [survivors](src/PrefixComparison.lean), [fourth roots](src/SixAdaptive.lean) and the earlier proofs | See the [version 3 map](#version-3). The older formal reductions use the signed hypotheses or the partial-code hypothesis in [Growing.lean](src/Growing.lean). |
| 6 | [Marginals](src/Marginal537.lean), [operator estimate](src/Operator.lean), error spans (536), polynomial expansions and common recovery (540) | The elementary bounds (537) are separate. The array and recovery consequences use the relevant comparisons. The smooth and rational Taylor arguments are written. |
| 7 | [A common detector](src/Detect533.lean) (533) | Requires the array comparison and a supplied span satisfying the budgets. The stability argument producing the span is written. |
| 8 | [Compressed diagonal](src/Absolute551.lean) (551), pinning and perturbation estimates (552) | The comparison enters through the arithmetic estimate. The compression uses the supplied additive structure. The derivative applications and neighborhood refinement are written. |

The formal reductions can have different admissible constants from the written arguments. In the compression proofs the normalized map is $q^{-t}B^*$, so distance from the identity is scaled by $q^{-t}$ relative to the paper's unnormalized matrix.

## Version 3

The new results correspond to the [two arguments contributed by @blueberryvertigo](https://github.com/bugduino/astra-papers/issues/1#issuecomment-8234833825). The proofs use the same finite code structure as the rest of the study. A word can occur several times in an ordered list. No linearity is assumed.

| Paper | Lean result | What to check in the statement |
| --- | --- | --- |
| [Lemma 5.1](../paper.pdf#page=17) | [completion and nextWord](src/PrefixCompletion.lean), [historyMoment and factorialMoment](src/MaskMoment.lean) | Here Lean's $K$ indexes the already masked positions, and $T$ indexes a prescription. The two sets and the omitted set are pairwise disjoint. The range is $r-\lvert I\rvert\le\lvert T\rvert\le r-\lvert K\rvert$. The product of scaled support sizes is at most one. |
| Equations (5.2) and (5.3) | [cellLaw](src/MaskProductLaw.lean), [prefixRatio and prefixMaximum](src/PrefixMaximum.lean), [codeEnvelope](src/CodeEnvelope.lean) | Each cell has the paper's keep probability. Four nonzero outcomes supply the phases. The envelope uses all $j+1$ supplied prefixes and all optional letter assignments in $J$. The inequality is raised to the power $w=2h$ to eliminate roots. |
| [Equations (5.4) and (5.5)](../paper.pdf#page=18) | [wordSchur](src/WordSchur.lean), [wordProjection](src/WordProjection.lean), [prefixRejection and prefixLoss](src/PrefixLoss.lean) | The first two results count words with multiplicity. The third uses the two count bounds, amplitude cap and squared Frobenius bound on the matrix. The last takes the score and energy telescopes and a pointwise rejection bound as hypotheses. It concludes the squared loss estimate. |
| [Section 5.5](../paper.pdf#page=19) | [allSurvivors](src/AllSurvivors.lean) and [prefixComparison](src/PrefixComparison.lean) | A weighted greedy independent set yields the same factor as coloring. The hypotheses are a multiplicity bound for every label and a common test bound on each collision-free subfamily. The survivor set and array norm may depend on the draw. |
| [Lemma 5.3](../paper.pdf#page=20) | [restricted_operator](src/RestrictedPins.lean), [restricted_leaves](src/RestrictedLeaves.lean), [six_estimate](src/SixSlices.lean), [row_six](src/SixBudget.lean), [six_budgets](src/SixEach.lean), [adaptive_six](src/SixAdaptive.lean) | The side containing the current row has at most $j-\ell$ positions at a leaf with $\ell$ pins. The two pairing branches each cost one, the pinned branch costs four. The constructed elimination plan kills all designated factors. Its squared error uses $j\sqrt{b\,6^{j-1}/q}$ times the lost energy, where $b$ bounds the number of marked factors. |

**Scope.** The proof of the prefix estimate for masks is finite and unconditional given the code and sampling parameters. Lean uses the existing five-outcome implementation of a mask. Its zero pattern is the same as for sparse signs. The extension to general mean-zero unit phases is in the text. The text identifies the concrete matrix rows, columns and moving halves with the prescriptions, substitutes the adaptive process into the inequalities, applies Proposition 4.1 and evaluates the asymptotic rates. No single Lean declaration proves the simultaneous statement of Theorem 1.3. The older [fourth moment](src/CodeMoment.lean) and [adaptive estimate](src/CodeAdaptive.lean) remain available for the earlier formal reductions.

The new declarations are listed in [VerifyRevision](src/VerifyRevision.lean) and [VerifyPrefix](src/VerifyPrefix.lean).

## Reproduce the checks

Use Lean and Mathlib v4.19.0, Git, Bash, Make and Python 3. From the [study directory](../README.md) with Elan installed, run

```sh
make deps
make proof
```

The first command downloads dependencies. The second runs [replay.py](check/replay.py) in the Lake environment. It recompiles every source in import order and treats warnings as errors. To use one worker, run `JOBS=1 make proof`. With an existing matching Mathlib environment and `LEAN_PATH` set, run `python3 check/replay.py` directly in this directory.

[The declaration audit](check/audit.py) checks the printed dependencies requested by the verification modules. [The environment audit](check/foundations) traverses the dependencies of all safe declarations in the study, including generated entries. It excludes unsafe compiler programs as roots. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as foundational dependencies.

The version 3 check covered 330 modules, 624 named declarations and 2,446 safe declarations including generated entries. These counts describe the audit. They do not measure how much of the paper is formalized. Hypotheses passed as arguments to a theorem are visible in its type and do not appear in an axiom report.
