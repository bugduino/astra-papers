# What Lean checks

[Study 015](../README.md) · [Paper](../paper.pdf) · [Source](SignRank.lean) · [Axiom report](axioms.txt)

**The general strict-sign moment inequality in Theorem 2.1 is proved in Lean in an equivalent integral-power formulation.** This includes the existence of the rescaling for a real matrix with no zero entries. The application to pattern matrices in Theorem 1.2 needs an additional moment calculation. That calculation has two supporting estimates in Lean and a complete written proof.

## Reading the theorem

In [the source](SignRank.lean), $M$ and $m$ are the cardinalities of the two finite index types. The quantity called $K$ in Lean bounds $K_p(B)^2$ from the paper. The predicate `Moment B p K` says for **every** real vector $z$ that

$$
\sum_x\left(\sum_j B_{jx}z_j\right)^{2p}
\le m\left(K\sum_j z_j^2\right)^p .
$$

Even powers absorb absolute values. For $p\ge1$, homogeneity gives this for $K=K_p(B)^2$ by normalizing each nonzero $z$ and handling $z=0$ separately. For any matrix $A$ of rank $r$ with nonzero entries and $g|A_{ix}|\le A_{ix} B_{ix}$, the conclusion of `strict_moment` is

$$
(Mg^2)^p\le r(Kr)^p.
$$

Taking the positive $p$th root for $p\ge1$ and dividing by $K>0$ recovers Theorem 2.1 with $g=\gamma$. The file works with ordinary matrix rank. A separate definition and minimization of sign-rank is unnecessary because the estimate holds for each strict representative. The translation to the supremum, root extraction and minimization are written mathematics.

## Statement map

| Paper | Lean names | Exact coverage |
|---|---|---|
| Theorem 1.1 | None directly | The support witnesses, tree argument, parity reduction, application of Amano’s vectors to blocks and asymptotic upper estimate are written proofs. |
| Theorem 1.2 | `lift_from_moment` | Given the homogeneous moment estimate with $K=M(a/T)^d$, derives $(g^2T^d)^p\le r^{p+1}(a^d)^p$. The paper supplies $a=2p-1$, the smooth witness, its moment bound, and the optimization in $p$. |
| Theorem 1.3 | None directly | Balancing the conditional means uses the result of Lemma 2.4. The degree interpolation, two moment estimates, their assembly and the matching order use written proofs. |
| Theorem 2.1 | `strict_moment` | Full integer-power inequality above for any finite strict representative. No supplied scaling or diagonal hypothesis. |
| Lemma 2.2 | `energy`, `small_diagonal` | Euclidean coordinate identity and the small diagonal entry via an orthonormal basis of the row space. |
| Lemma 2.3 | `quiet_column` | The case with no zero entries and absolute row sums exactly one, used for the strict theorem. The more general form for rows of mass at most one with zeros, used in Section 5, has a written proof. |
| Lemma 2.4 | `rank_positive`, `scaled_entry`, `scaled_rank`, `mass_pos`, `scaled_abs`, `scaled_sum`, `minimize`, `balance` | The rank is positive. Diagonal weights and denominators are positive, the normalized entries satisfy the cap, and rank does not increase. The written statement that invertible scalings preserve rank follows by applying the inverse scalings. Only the upper inequality is needed in Lean. |
| Proposition 2.5 | `weighted`, `row_moment`, `balanced_bound` | Weighted Jensen, dual row estimate and the full capped inequality, allowing zero entries. |
| Lemma 3.1 | None | The even-moment inequality on the cube is proved by induction in the paper. |
| Lemma 3.2 and use in Theorem 1.2 | `fiber_square`, `fiber_energy`, `weighted_level` | Cauchy–Schwarz over a fiber, the sum over fibers assuming their sizes, and the upper bound for a surviving Fourier level. The mask transform, coefficient identity, fiber cardinalities, Parseval and their assembly with Lemma 3.1 remain in writing. |
| Corollary 3.3 and Sections 4–5 | None directly | Interpolation, oracle and Hamming reductions, restricted columns, sparse balancing and the direct product are written proofs. Proposition 2.5 is reused in Section 5. |

Version 2 retains the same Lean source and axiom report as version 1. There are 19 named theorems. All axiom reports list only propositional extensionality, classical choice and quotient soundness. There are no admitted proofs or added axioms. The file imports mathlib. It imports no external project-specific developments.

## Reproduce

Use the pinned Lean and mathlib 4.19.0. With elan and Git installed, start here.

~~~sh
lake update
lake exe cache get
lake env lean SignRank.lean > run.txt && diff -u axioms.txt run.txt
~~~

With a matching mathlib build already on `LEAN_PATH`, the last line can instead use `lean -j 4 SignRank.lean > run.txt && diff -u axioms.txt run.txt`. The latter route was used to verify this draft. The first run of the Lake route needs network access. The Lean file does not run the examples or compile the paper.
