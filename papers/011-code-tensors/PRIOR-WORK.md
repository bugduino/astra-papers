# What I believe Study 011 adds

The literature review for version 2 covered the sources below through 26 December 2026. Version 3 incorporates a public proof contribution from 30 December. Several sources are recent preprints. I could not find a theorem that gives the [simultaneous comparison](paper.pdf#page=3) in its full stated model. I would welcome a reference if a different formulation already implies it.

The distinction that matters most is **which sum is being measured**. The numerator compares magnitudes entry by entry. The denominator uses the norm of the entire answer, including all errors outside the code. The comparison survives limits even when individual terms diverge.

## What changed since the first version?

[Version 1](https://github.com/bugduino/astra-papers/tree/a8db68951766bebcb437330a3c424c65546f3862/papers/011-code-tensors) gives the small-circuit bound after weighting. It allows a small total number of cut products in the same comparison and larger, cut-dependent ranks before weighting. I have kept both theorems.

The near-half constant for one circuit is due to Zhu and Ren. Applying their three-part argument to the signed comparison in version 1 already gets close to the single-circuit extension. The question I address in Theorem 1.3 is whether the long list of smaller circuits and the larger cut allowances can **both** stay in the comparison with that circuit after arbitrary product contraction.

The proof needs two different costs for choosing a summand. In [Section 4.2](paper.pdf#page=13) I fix the shape and the assignment of rows, give all pieces of the tree a common circuit index, then apply the same letter maps to the sum. The sites of those pieces lie in a space of fixed dimension. If I sent the index to the output letters, its cost could grow by a factor of $\sqrt{\ln D}$ for $D=2t$. I can afford that factor when choosing among the shapes, the terms of the large circuit and the cuts. The [local summation in Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2289-L2310) is a precedent for summing before applying common maps.

## Arithmetic circuits

[Zhu and Ren, version 2](https://arxiv.org/pdf/2612.29936v2) treat exact and border computation with stronger individual size bounds and over arbitrary fields. Nonlinear supports, nonzero coefficients and projection onto the desired monomials already occur there. Excluding a target from the closure at a given size does not by itself give a decay rate for normalized overlap as the parameters grow.

Their Lemma 3.2 and equation (53) supply the three-part decomposition and width estimate. Lemma 3.3 and Appendix C.2 group many blocks of leaves with a small index for each block. Theorem 5.1, Proposition 6.2 and Lemma 6.3 give the ordered entropy and median calculations behind the encoding. Lemma 4.9 already uses shortening for even retained length. Section 8.2 discusses the limitation at the square-root scale. In this paper the repeated directions keep the width bounded while separate directions give a saving for cuts. Both must work in the same placement because the two kinds of terms can cancel.

[Liu, Lemma 4](https://hexagonmath.org/pdf/2612.06384v1#page=3) gives a related way to control collisions using half projections. Here even a tensor with very small error can have support everywhere. Section 5 counts collisions in the sampled test. [Ju, Theorems 1 and 2](https://hexagonmath.org/pdf/2612.07876v1) treats ordinary tensor rank for partial codes with a structured integer error. The norm in Theorem 1.3 permits dense complex errors.

## Cut products and the stronger bound for them alone

[Barez, Sections 7 and 10](https://hexagonmath.org/pdf/2612.06905v1) uses the rule of waiting until the last row of a factor and projecting away its remaining vector. His Theorem 3 already implies a stronger estimate for the terms of small total partition rank by themselves.

To see this, give the unit target the phases of the competitor. Its inner product with the normalized competitor is now the absolute overlap. Across each nontrivial cut the squared operator norm is at most $1/q$ by entrywise domination and the calculation in [Section 6.2](paper.pdf#page=21). The sum of fourth powers of the singular values is therefore at most $1/q$. With $m$ remaining positions and $R$ products, his inequality bounds the fourth power of the score by

$$
R(2^{m-1}-1)/q.
$$

This bound also holds in the closure. It gives a stronger rate in the cut-only case of Theorem 1.1 and even for the uniform allowance $q^{1-\varepsilon}$ per cut in Theorem 1.3 without circuits. In that case $R\le 2^m q^{1-\varepsilon}$ and the score is at most $q^{-\varepsilon/4+o(1)}$. The count $R$ is a total over all cuts. Once it reaches $q$, any array qualifies by slicing along a single position. A decomposition of a circuit into many products on balanced cuts cannot simply be substituted into this estimate and still give a saving.

## The two proofs contributed for version 3

[My question](https://github.com/bugduino/astra-papers/issues/1) concerned the sparse contraction step in version 2. That version already removed just the factors that lose an entire side, used two telescoping identities and counted competitors for an individual word. In [a reply on 30 December](https://github.com/bugduino/astra-papers/issues/1#issuecomment-8234833825), @blueberryvertigo showed how to count ordered lists after each prefix of masks. This supplies the missing operator bound before applying [Barez, Section 7, equation (11)](https://hexagonmath.org/pdf/2612.06905v1#page=8) to the rejected space. The same count controls the final collision graph. [Sections 5.3–5.5](paper.pdf#page=17) give this proof for every prescription size between the two endpoints used in the reply.

The two Gaussian pairings already occur in [Barez, Lemma 6.1, equation (9)](https://hexagonmath.org/pdf/2612.06905v1#page=7). Sparse fourth roots add a term for a common letter across all four copies. The reply gave a separate way to distribute the omitted weights in that calculation. [Section 5.6](paper.pdf#page=20) uses that allocation only for the cuts produced by the expansion. It gives the improved finite constant. The new proofs change the cost of the reduction. They leave the simultaneous budgets and the comparison on the moving positions unchanged.

## Geometric input and the signed comparison

[OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex) supplies the external geometric results in Section 2.1, including the flat, the spectral price calculation and the box estimates. See Theorems 5.8 and A.1 and Lemmas 7.1 and 8.2. The present paper relies on these results. The [Lean development](lean/README.md) does not independently establish them.

[Wang, Theorem 2 and Section 4](https://hexagonmath.org/pdf/2612.04691v1) already obtains a logarithmic fidelity penalty for linear codes before imposing the pairwise resource budget. The linear proof uses translations and dual characters. A general nonlinear support has no given translation group. Even on a linear support, arbitrary signs can destroy the symmetry. Proposition 2.1 uses orthogonal projection and a separate additive reference with the same free choices in every order. The sign balance of the heights is essential.

[Zhan, Theorem 1.1 and Lemma 2.1](https://hexagonmath.org/pdf/2612.02102v2#page=2) gives a sharp fidelity threshold with power decay for a linear four-party erasure code with two competing cuts. Here the number of positions grows, every cut participates, and the same sum includes circuit arrays.

[Zhu, Ren and Liu, Section 7](https://arxiv.org/pdf/2612.31998) already address cancellation for shared-label targets with prescribed cuts. [Rao](https://arxiv.org/abs/2612.39574v1) studies shared-label fidelity under post-selection. Other related comparisons include [Diao on stabilizer states](https://hexagonmath.org/pdf/2612.01744v1), [Diao on finite groups](https://hexagonmath.org/pdf/2612.01834v1) and [Labib and Russo on approximate stabilizer rank](https://arxiv.org/abs/2612.22763). The signed comparison here is used for grouped powers, including signed full codes unrelated to the original support.

## Completing part of a code

[Potapov](https://arxiv.org/abs/2109.14962) allows enlargement of the alphabet. [Keevash, Definition 1.6 and Theorem 1.7](https://arxiv.org/pdf/1802.05900#page=4) imply the existence conclusion of Lemma 3.1 by retaining a sparse random fraction of the requested words and decomposing the remainder. [Section 9](paper.pdf#page=27) gives the deduction. I include the direct switching argument because it works on the grouped alphabet with a loss independent of the power and can be checked separately in Lean.

## Limits

The earlier [finite-price study](https://github.com/bugduino/astra-papers/tree/main/papers/010-finite-prices) counts additions in positive circuits tested at scalar inputs. Here the primary objects are coefficient arrays of complex circuits, and the cost is multiplication. The consequences for mixed derivatives need the stated circuit and regularity hypotheses. They give no scalar approximation lower bound or conclusion about P versus NP.
