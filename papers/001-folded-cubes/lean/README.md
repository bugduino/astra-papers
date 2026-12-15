# Checking the folded-cube result

The [original question](https://github.com/skishore23/Oli-Research/blob/b95ed0b86ebc4a34275a812cbf24dd4f5b8113ee/conjectures/odd-folded-cube-storage/README.md) asks whether storage codes can reach the earlier upper bound in every odd dimension. **No.** [`no_attainment`](Comparison.lean#L46) rules this out for every dimension from seven onward. On the folded 7-cube the earlier estimate allowed 38 bits. [`folded_seven`](Optimal.lean#L37) proves the maximum is 36 and the minimum broadcast cost is 28. It includes examples attaining both numbers.

This supplement extends the Lean coverage described in the [original PDF](../paper.pdf). The Lean proofs cover the stated mathematical results, including the matching construction, the auxiliary lemmas and the unequal-capacity corollary. The PDF preserves the original account of what was available when the draft was written.

## What the main theorem says

Start with [`CubeBound.optimal_codes`](Optimal.lean#L10-L20). Its only size assumptions are $k\ge 1$ and a finite alphabet $Q$ with $q=|Q|>1$. There are three conclusions.

1. For **every** nonempty storage code $C$ satisfying local recovery, $\log_q|C|\le(4^k+2^k)/2$.
2. For **every** zero-error broadcast $L$ on the full input space, $\log_q|\operatorname{im} L|\ge(4^k-2^k)/2$.
3. For **every** alphabet of size $2^m$, there exist a code and a broadcast attaining the two bounds. This includes the case $m=1$. The theorem makes no attainment claim for other alphabet sizes.

## Checking the model

| Question to check | Translation into Lean |
| --- | --- |
| Is the graph the antipodal quotient? | [`rep_eq` and `quotient_adjacency`](Folded.lean#L82-L111) show that the last-bit-zero representative identifies exactly an antipodal pair and that an edge exists exactly when some representatives differ in one of the original $2k+1$ bits. |
| Which coordinates can be read? | [`FoldAdj`](Folded.lean#L13) permits one retained bit flip or the complement of all $2k$ retained bits. [`T_invol` and `change_coordinates`](Folded.lean#L113-L128) prove equivalence in both directions with at most one agreeing bit. The $k=0$ recursion base is excluded from the coding theorem. |
| Could a nonlinear code escape the bound? | [`StorageCode`](Bounds.lean#L12) quantifies over a set of assignments. Equal neighbor values must force equal values at the vertex for every pair of codewords. There are no assumptions about independence, linearity or the decoder algorithm. |
| Is the sender charged for unused outputs? | [`Broadcast`](Bounds.lean#L17) tests every pair of inputs with the same broadcast. [`broadcast_card`](Bounds.lean#L37) counts the range of the function, even when its codomain is infinite. |
| Are the units the same as in the paper? | [`symbols` and the logarithmic bounds](Bounds.lean#L54-L93) convert cardinalities to base-$q$ logarithms. A nonempty code, a nonempty image and $q>1$ justify this conversion. |

## Statement map

| [Paper](../paper.tex) | Checked declarations in the `CubeBound` namespace |
| --- | --- |
| Equation (1) and Lemma 2 | [`Half`](HintLowerBound.lean#L183) states the residual inequality for arbitrary blocks of a normalized, monotone set function with diminishing returns. [`extend_half`](HintLowerBound.lean#L253) proves the extension step. |
| Lemma 3 | [`Signs.signed_half`](Signs.lean#L240) proves the inequality on nonzero ternary words with $\lVert a+b\rVert_1\le 1$. The file also proves the bijection with recursive nodes and verifies the signs read from bit pairs. |
| Theorem 4 | [`half_grouped`](HintLowerBound.lean#L471) and [`cube_bound`](HintLowerBound.lean#L538) give the bound in the transformed coordinates. [`recoverable_information`](Recovery.lean#L51) states it on the representative graph using ordinary union and intersection submodularity. |
| Corollary 5 | [`unequal_capacities`](Unequal.lean#L122) sums all translates, which also handles zero total capacity. [`recoverable_unequal`](Recovery.lean#L58) transports the result back to the original graph. |
| Theorem 1, converses | [`storage_bound`](Storage.lean#L64) starts with an injective encoder. [`hint_bound`](HintLowerBound.lean#L885) uses conditional information for the broadcast bound. The paper uses a shorter fiber argument. [`Bounds`](Bounds.lean) specializes the statements to storage sets and actual broadcast images. |
| Theorem 1, equality | [`Binary`](Binary.lean) proves the parity operator is identity plus adjacency, the basis change, the kernel and image recurrences, and an explicit choice of transmitted rows. [`binary_rank`](Binary.lean#L496) states rank in the equivalent form of image cardinality. [`basis_rows`](Binary.lean#L406) proves the selected parities give a bijection with all possible strings of that length. [`attain`](Binary.lean#L516) transports the construction to an arbitrary alphabet of the required size. |
| Section 4, earlier bound | [`Comparison`](Comparison.lean) checks the strict binomial comparison for $k\ge 3$ and the small cases. |

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git, curl and Make. From the parent study directory, run the following in a fresh checkout.

```sh
make deps
make proof
make check
```

The [toolchain](lean-toolchain), [configuration](lakefile.toml) and [manifest](lake-manifest.json) pin Lean 4.19.0, mathlib and its dependencies. The first command retrieves the imported dependencies. The second runs Lake with [Audit](Audit.lean) as its default target. It imports the ten proof modules and fails if a theorem depends on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The printed axiom reports let a reader inspect the main statements separately.

The Lean file [Optimal](Optimal.lean) also checks the six table rows and rules out reading the failed vertex itself. The Python check recomputes the example table through dimension 13. Lean checks the general results independently of those computations. Reviewing how the definitions capture the intended problem remains a separate mathematical judgment. Neither the formal proofs nor the examples establish priority or peer review.
