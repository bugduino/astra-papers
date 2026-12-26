# What Lean checks in Study 012

[Paper](../paper.pdf) · [Source](WeightedSAT.lean) · [Axiom report](axioms.txt)

The two main theorems have **partial verification**. The most substantial formal result here is the adaptive probability estimate in Section 4.3, proved for an abstract finite tree. Its application requires the mathematical construction and hypotheses in the paper.

## Run

Install Lean via elan. From this directory use the Lean and mathlib versions pinned here, both v4.19.0.

```sh
lake update
lake exe cache get
lake env lean WeightedSAT.lean > run.txt
diff -u axioms.txt run.txt
```

Check the Lean exit status as well as the comparison. A local environment with the matching mathlib build on LEAN_PATH can instead run `lean WeightedSAT.lean`. The report lists each result. The only dependencies it reports are propositional extensionality, classical choice and quotient soundness, in the combinations shown. No additional axiom or admitted proof is used.

## The 21 statements

All names are in the WeightedSAT namespace. Each row says what the Lean statement actually proves. Section numbers refer to version 1.

| Statement | Passage | Scope |
|---|---|---|
| folded | 3, Lemma 3.1 | Converts the assumed multiplicity estimate into the total deficit inequality for a single graded piece. |
| activeReport | 5 | Isolates one of two ring terms with an idempotent and an orthogonal selector. |
| data_freedom | 5 | Bounds the dimension of a linear kernel below by input dimension minus output dimension. |
| sparse_reconstruction | 4.2 | Recovers the old bit in the scalar two-term parity cancellation identity over ZMod 2. |
| sparse_numerics | 4.2 | Bounds the numerical description length under the stated size inequalities. |
| survival_supermartingale | 4.3, assertion 2 | Proves the single-step survival factor is at most one. |
| meter | 4.3, assertion 3 | Bounds the exponential factor at one opportunity. |
| tail_repair | 4.3, assertion 3 | Derives the strict positive margin using the coefficient η/2. |
| adaptive_bound | 4.3, assertion 3 | Inducts over any finite BadProb derivation, with arbitrary current counts and future splits. |
| adaptive_tail | 4.3, assertion 3 | At zero initial counts bounds the probability of D ≥ H/8 and P < ηH/32 by exp(−ηH/32). |
| risky_window | 4.3 | From the aggregate risk bound limits the number of steps with high risk. |
| scan_low | 4.3 | Converts the assumed coverage inequality and J ≤ H/48 to the lower bound on total change cost. |
| representative_charge | 4.3 | Proves 1−b/a ≤ ln(a/b) for positive sizes. |
| clock_cost | 5 and 7 | Counts expensive visits from a finite sum bound and a positive threshold. |
| signs_of_large | 6 | Two smaller perturbations preserve the sign of a larger term. |
| offset_layer | 6 | For a zero pure reading, matching or dominance gives a tie or consistent strict signs. |
| tie_reading | 6 | Strict dominance on nonzero readings implies a tie has zero reading. |
| independence_step | 6 | Bounds the evaluation of a span element from an assumed determinant estimate at the smaller cutoff. |
| earlier_small | 6 | Checks the numerical spacing inequality for adjacent cutoffs. |
| endpoint | 7 | Verifies the two limiting exponent identities. |
| mask_count | 7 | Bounds the payload length when at least half the visits are settled. The mask itself costs one more bit per visit. |

The inductive proposition BadProb describes a finite weighted binary tree. At a leaf the probability is one or zero according to the final counts. A mix is an arbitrary probability split leaving the counts unchanged. A mark records one opportunity, splitting into success and failure with success probability at least η. Its subtrees may differ. This allows adaptive choices. Mapping the actual conditional laws to these trees uses the written eligibility proof.

## What remains mathematical

Theorems 1.1 and 1.2, Lemma 2.1, the folding determinant and extension of scalars, the product algorithm and Boolean formula, the general parity decoder and its probability count, Proposition 4.1 and Lemma 4.2, the complete offset splitting in Lemma 6.1, the injection, the sampler, bit complexity and the limiting argument are not formalized end to end. In particular no numerical inequality in this file supplies the premises of the corresponding circuit argument. The Python examples constitute separate finite tests.
