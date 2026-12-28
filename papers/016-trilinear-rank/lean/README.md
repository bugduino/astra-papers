# Lean proofs for Study 016

Version 2 of [the paper](../paper.pdf) has proofs of all seven numbered results and the sharp examples. The main statements are in [MainBounds.lean](MainBounds.lean), [Trilinear.lean](Trilinear.lean) and [Admissible.lean](Admissible.lean). All declarations below belong to the `ThreeSlices` namespace.

## Reproduce the checks

Use Lean 4.19.0 with the [pinned mathlib revision](lakefile.toml). With Lean managed by elan, run these commands from this directory. The first run downloads the dependencies.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > current.txt
diff -u axioms.txt current.txt
```

[Audit.lean](Audit.lean) reports the axioms of 163 public proof declarations. The [expected output](axioms.txt) uses only `propext`, `Classical.choice` and `Quot.sound`. The finite checks in Python are independent of these proofs.

## Reading the statements

- **Trilinear forms.** Most of the proof uses a bilinear map into a vector space. For the article take the target to be `Dual F W`. Evaluating on the third input gives the scalar form. In [ThreeSlices.lean](ThreeSlices.lean), `rk T` is the matrix image dimension $d$, while `rk (T u)` is the rank $R(u)$ at one first input. The analytic rank `arank T` uses the logarithm of the reciprocal zero-pair density divided by the logarithm of the field size. [CharBias.lean](CharBias.lean) proves existence of a nontrivial character, the zero-pair and average-rank formulas for its bias, and invariance under the two adjacent swaps.
- **Which slices count?** `Slices` gives a sum of ordinary slices. [ContractionSlices.trilinear](Admissible.lean) exhibits the two fixed input vectors for each separated factor. `Slices.to_admissible` converts any ordinary sum into such a sum without increasing any of the three counts. `Admissible.slices` forgets the extra witnesses.
- **What is minimized?** [Optimal T a b c S](Price.lean) includes a decomposition by contractions of cost $S$ and a lower bound of $S$ on every ordinary decomposition. `optimal_exists` proves attainment for nonnegative real prices. The paper's normalized $s$ is $S/a$ in the moment theorem. The formal theorems use the raw cost as the last argument to `Optimal`.

## Theorems and proofs

| Paper | Formal statement and scope |
| --- | --- |
| Theorem 1.1 | [sharp_uniform](MainBounds.lean) attains the ordinary minimum with contractions and proves the sharp constant, with strictness for nonzero forms when $q>2$. |
| Theorem 2.1 | [weighted_moment and price_bound](MainBounds.lean) cover positive real prices and the entire interval $0\le x\le 1$. [three_prices](Trilinear.lean) bounds the same optimum for all choices of first direction. |
| Lemma 2.2 | [lift_both](Lift.lean) bounds every decomposition after restriction to the kernel or projection to the quotient by the image. The quotient represents restriction of the third input to the annihilator of that image. |
| Lemma 2.3 | [overlap](ThreeSlices.lean) compares a matrix and its translate by $A$. Take the two matrices to be $C$ and $C+A=B$ in the paper. |
| Proposition 3.1 | [unequal_bound](MainBounds.lean) gives the estimate for every $p>1$. [improved_price](Trilinear.lean) gives a strictly better choice when the remaining prices differ, the optimum is positive and $0<x<1$. |
| Theorem 3.2 | [trilinear_equality](Trilinear.lean) gives both implications for a nonzero form at any single interior point. `TriBlocks` requires the scalar double sum and three surjective linear maps to coordinate spaces of dimensions $d,dk,dk$. This permits unused coordinates in every input. |
| Proposition 4.1 | [balanced_admissible](Admissible.lean) gives one finite probability distribution on actual decompositions, independent of prices. `tiltedRank_pairs` identifies the means on zero pairs. `admissible_bound_weighted` gives the deterministic conclusion for nonnegative prices. |

### How the proofs fit together

[Geometry](Geometry.lean) tracks a lower bound on cost while restricting the source and quotienting the target. [Joint](Joint.lean) treats the two projections and the zero matrix separately. [Induction](Induction.lean) proves the moment bound by decreasing the sum of the two remaining dimensions. [Averages](Averages.lean) takes a supremum on the positive interval and the induction handles zero separately. The moment estimate needed in [HolderApply](HolderApply.lean) is supplied by [moment_rule](Rigidity.lean). [HolderStep](HolderStep.lean) proves the strict improvement by varying the Hölder exponent.

For equality, [Rigidity](Rigidity.lean) propagates equality by squaring the argument. [Spectrum](Spectrum.lean) recovers the first positive exponent and its coefficient. [Fibers16](Fibers16.lean) counts distinct matrices and bounds the cost of each matrix subspace. [Structure16](Structure16.lean) proves that the minimum-rank matrices form a basis with independent blocks. [NormalForm](NormalForm.lean) and [Equality](Equality.lean) assemble both directions, and [triBlocks_iff](Trilinear.lean) converts the conclusion to the scalar form.

[Blocks](Blocks.lean) and [BlocksSharp](BlocksSharp.lean) prove sharpness for the binary block families, the lower limit on the sum-of-prices coefficient, and the one-bit example with mean counts $1/3$ and no simultaneous deterministic bound. [Balance](Balance.lean) constructs the finite law underlying Section 4. These are existence proofs. No running time is claimed for finding or sampling the decompositions.
