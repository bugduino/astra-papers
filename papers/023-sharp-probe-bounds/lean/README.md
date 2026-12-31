# Partial Lean verification of Study 023

Read [the paper](../paper.pdf) for the complete proofs. [Study023.lean](Study023.lean) checks 13 named results with Lean 4.19.0. The dependency audit counts 18 safe declarations including the transform definition and generated declarations.

| Written statement | Checked component | What still requires written proof |
| --- | --- | --- |
| Theorem 1.1 | No direct formal proof | The matrix specialization, sharp thresholds and applicability to arbitrary adaptive readers |
| Theorem 1.2 | No direct formal proof | Tensor model, all asymptotic probability deductions, matching coordinate construction and general tradeoff |
| Lemma 2.1 | `isometry` shows preservation of inner products assuming orthonormal transform rows. `partition_energy` sums squared coefficient norms over cells under the same hypothesis. `advice` proves the projection inequality using finite sums, assuming the total coefficient energy, per-tuple norm, support on a relation and its incidence bound. | Walsh orthogonality, construction of transcript extensions, product degree, identification of the relation with the shifted ball, normalized probability and passage to the prediction bound |
| Lemma 3.1 | `contraction_budget` converts two size bounds to the 11/16 order budget in (2). | Field encoding, minors, degrees, nullity, probabilities and (1) |
| Lemma 3.2 and Appendix A | No formal proof | Existence of the weights, prime splitting, local estimates, grid and iteration |
| Lemma 4.1 | `one_step` and `list_step` propagate the count given the per-step inequalities. | Conditioning, selection of lists and probability of losing too many labels |
| Section 4, full answer | `output_rank` proves the final rank arithmetic from coverage and a deletion bound. `whole_output` sums assumed leaf mass inequalities over leaves and advice. | Actual rank, fiber size, cylinder disjointness and failure probabilities |
| Section 4, one bit | No direct formal proof | Last-vector conditioning, independence on lists, exponential moment and shifted tail |
| Corollary 4.2 and Section 6 | `expected_cost` proves the weighted cost inequality from the cheap credit bound, nonnegative costs and credit at most one. | Instantiation, limiting constants and the achieving randomized algorithm |
| Lemma 5.1 | `moment_step` gives the comparison of the two moment parameters when $sL\ge b$. `root_exponent` and `inductive_exponent` check the exponent calculations. | Character positivity, both uses of Hölder, contraction, averaging and the induction itself |
| Lemma 6.1 | `atom_cost` checks the exponent budget given a sufficiently large constant. | Subspace incidence, deficiency, counting, conditioning and relative atom estimate |
| Remainder of Section 6 | Cost inequality as above | Choice of $k$, entropy estimates, ranges of advice, reduction from partial outputs and scope |

## Reproduce

From this directory with elan and Git installed, run the following in a fresh checkout. The manifest pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > current.txt
diff -u axioms.txt current.txt
```

[Audit.lean](Audit.lean) traverses the dependencies of all safe local declarations and prints the axioms of every named theorem. The [expected output](axioms.txt) uses only propositional extensionality, classical choice and quotient soundness. The release check compiled the source with Lean 4.19.0 and a local mathlib cache and audited the compiled module. The dependency audit cannot check that a formal statement matches its intended interpretation.
