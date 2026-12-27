# Which claims have Lean proofs?

Use Lean 4.19.0 and the mathlib revision in [lakefile.toml](lakefile.toml). With Lean managed by elan, run these commands from this folder. Lake can fetch the pinned dependencies on the first run.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Compare with [axioms.txt](axioms.txt). The audited declarations use only propext, Classical.choice and Quot.sound. All files are independent of the finite tests.

| Claim | Lean coverage |
| --- | --- |
| The rank comparison of Lemma 2.3 | [ThreeSlices.overlap](ThreeSlices.lean) works on a retained subspace and quotient. Its second restriction is applied to the translate. The two maps agree on the pivot kernel. |
| Mean-rank compression and fiber selection | `pivot_sum`, `trim`, `averaged`, `double_count` and `select_fiber` prove the finite inequalities with cardinality weights. |
| Ordinary slice counts | `weighted`, `decomposition`, `slice_bound_weighted` and `slice_bound` give actual linear maps summing to the tensor at cost at most $(a+b+c)r$, hence total at most $3r$. |
| Proposition 4.1 for ordinary slices | [Balance.lean](Balance.lean) implements a finite probability law. `split` couples the two mean bounds. `balanced` gives one law on subspace triples, decompositions for every outcome and three expectations. `tilted_le` bounds the two tilted ranks by analytic rank, using `arank_flip` for the second. |
| Selected steps of Theorem 2.1 | [Moment.lean](Moment.lean) verifies the change of variable, the sum with an exceptional pivot and the maximum argument given the real recurrence and inequalities. |

The formal object is a bilinear map into a vector space. For the paper take that space to be the dual of the third input and evaluate there. Its analytic rank uses the natural logarithm of the reciprocal zero-pair density divided by the logarithm of the field size. The third count is the dimension of an output subspace, which equals the codimension of its annihilator. A finite type instance supplies each input enumeration.

The equivalence with the character definition, the restriction to actual contractions, the full induction and moment estimate in Theorem 2.1, the sharp constant and strictness in Theorem 1.1, and both results in Section 3 have written proofs. In particular `slice_bound` proves the factor three. It does not certify the sharper constant.
