# The linear extension coincidence problem

[Paper](paper.pdf) · [Study overview](README.md) · Literature review through 16 December 2026

## What the conjecture asks

Write $e(P)$ for the number of linear extensions of a finite poset $P$. In [Section 12.4, page 36 of their survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf#page=36), Swee Hong Chan and Igor Pak conjecture that deciding $e(P)=e(Q)$ is $\mathsf{C}_{=}\mathsf P$-complete under Turing reductions. The survey [appeared online in 2025](https://doi.org/10.4171/EMSS/97). The conjecture appears in the paragraph immediately before Theorem 12.4.

Theorem 1 of this study gives a polynomial-time **many-one** reduction. For each input to a counting-gap test it constructs a single comparison whose answer is the required answer. In particular it implies the Turing-reduction claim. The output has height two, bounded degree and a single changed leaf attachment.

The same construction compares the two possible relative orders of two maximal elements in one poset. A second terminal factor gives this conclusion directly. No assumption is made that the difference in counts after attaching a leaf always has the same sign as the difference in relative-order counts for an arbitrary poset.

## Comparing the closest results

| Source | Scope of the earlier result | Distinction |
| --- | --- | --- |
| [Brightwell and Winkler, 1991](https://doi.org/10.1007/BF00383444), particularly Section 5 | Hardness of counting linear extensions and computing the exact probability that one element precedes another. | The ability to recover a whole probability using an oracle for its exact value does not supply a reduction to testing a tie at $1/2$. |
| [Dittmer and Pak, 2020](https://arxiv.org/abs/1802.06312), Theorem 1.1 and Section 6 | Counting linear extensions at height two is $`\#\mathsf P`$-complete. The construction recovers residues of an extension count modulo many primes. | The combined residues recover the count. One modular comparison could give a tie for unequal values. |
| [Chan and Pak, 2024](https://arxiv.org/abs/2308.10214), Theorem 1.4, Example 5.15 and Section 6.18 | Placing the coincidence test for dimension-two posets in the polynomial hierarchy would collapse that hierarchy. The introduction separates the height-two case. The authors also explain why counting hardness alone is insufficient. | Dimension two means an intersection of two linear orders. Height two means that a chain has at most two elements. Neither the restriction nor the complexity conclusion is the same. |
| [Arenas, Schild and Subercaseaux, 2026](https://arxiv.org/abs/2606.29157), version 2, Section 4 | An alternative counting reduction for height-two posets via amplification and interpolation from exact covers. | It recovers the answer using evaluations at several parameter values. It gives no direct sign identity for a single comparison. |
| [Lee, 2026](https://hal.science/hal-05793069v1), Theorem 1 | Counting extensions of incidence posets of bipartite graphs is hard under Turing reductions, recombining answers at many primes. | The incidence restriction is different. The present reduction allows four neighbors per lower vertex and makes no claim to a graph incidence representation. |

[Aires and Kahn](https://arxiv.org/abs/2509.11549) study how closely a poset can approach perfect balance for some pair of elements. The decision problem here specifies two maximal elements in advance and tests for an exact tie or a strict inequality. An asymptotic guarantee that a pair is nearly balanced can hold without a tie.

## Why the reduction works for equality

The study uses the classical [order polytope volume identity](https://doi.org/10.1007/BF02187680). The proposed new step is to realize a signed difference of witness counts by taking the difference of two volumes. A chain of triples of pairs assigns signs to orientations. The six lower vertices for each ordinary literal give an alternating sum that vanishes on an unsatisfied clause. The exact-one encoding makes all valid assignments contribute the same positive weight before the designated sign bit is taken into account.

The multiplier can depend on the input. Its strict positivity is sufficient for comparison. The reduction never has to compute it and does not give a procedure to recover an arbitrary witness count from one oracle value. It leaves open the separate question of which integers occur as extension counts at height two.

## Search and limitations

The review considered coincidence, equality and strict comparison of counts, topological orderings, linear extensions, order polytopes, relative-order probabilities, balanced pairs, signed counts and counting gaps. It checked arXiv, journal and conference literature, author publication lists, forward citations in OpenAlex, DataCite records, HAL, GitHub repositories and formalizations.

For example, [Senellart’s Lean development on height two](https://github.com/PierreSenellart/descriptive-complexity/blob/7241dddb3ac469105d1061f3c118939b496423e1/DescriptiveComplexity/Problems/LinearExtensions/HeightTwo.lean) describes a truth-table reduction with one query per prime. Those queries are fixed in advance, but the result still relies on multiple counts.

The explicit conjecture, the different conclusions of the earlier reductions and the sign identity in Section 6 of the paper support the proposed advance. No earlier matching proof was identified. A search can miss recent or differently formulated results. Independent review of the proof and priority is still needed.
