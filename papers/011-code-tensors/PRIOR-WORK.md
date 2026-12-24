# What I believe Study 011 adds

I checked the following public versions through 24 December 2026. Some are very recent preprints. I could not find a theorem that gives the two [headline comparisons](paper.pdf#page=2) in their full stated models. I would welcome a reference if a different formulation already implies them.

The distinction that matters most is **which sum is being measured**. The numerator compares magnitudes entry by entry. The denominator uses the norm of the entire answer, including all errors outside the code. The comparison survives limits even when individual terms diverge.

## Arithmetic circuits

[Zhu and Ren, version 2](https://arxiv.org/pdf/2612.29936v2) treat exact and border computation with stronger individual size bounds and over arbitrary fields. Nonlinear supports, nonzero coefficients and projection onto the desired monomials already occur there. Excluding a target from the closure at a given size does not by itself give a decay rate for normalized overlap as the parameters grow.

Their Lemma 3.3 groups many blocks of leaves with a small index for each block. Theorem 5.1, Proposition 6.2 and Lemma 6.3 give the ordered entropy and median calculations behind the encoding. Lemma 4.9 already uses shortening for even retained length. Section 8.2 discusses the limitation at the square-root scale. In this paper the repeated directions keep the width bounded while separate directions give a saving for cuts. Both must work in the same placement because the two kinds of terms can cancel.

[Liu, Lemma 4](https://hexagonmath.org/pdf/2612.06384v1#page=3) gives a related way to control collisions using half projections. Here even a tensor with very small error can have support everywhere. Section 5 counts collisions in the sampled test.

## Cut products and the stronger bound for them alone

[Barez, Sections 7 and 10](https://hexagonmath.org/pdf/2612.06905v1) uses the rule of waiting until the last row of a factor and projecting away its remaining vector. His Theorem 3 already implies a stronger estimate for the terms of small total partition rank by themselves.

To see this, give the unit target the phases of the competitor. Its inner product with the normalized competitor is now the absolute overlap. Across each nontrivial cut the squared operator norm is at most $1/q$ by entrywise domination and the calculation in [Section 6.2](paper.pdf#page=17). The sum of fourth powers of the singular values is therefore at most $1/q$. With $m$ remaining positions and $R$ products, his inequality bounds the fourth power of the score by

$$
R(2^{m-1}-1)/q.
$$

This bound also holds in the closure. It gives a stronger rate in the cut-only case of Theorem 1.1. The count $R$ is a total over all cuts. Once it reaches $q$, any array qualifies by slicing along a single position. A decomposition of a circuit into many products on balanced cuts cannot simply be substituted into this estimate and still give a saving.

In Section 5 only factors that would lose a whole side need to be removed. The sparse fourth-moment calculation controls the cost of the projections while preserving a test against the remaining circuit and product sum. The second theorem also allows a separate, larger budget on each balanced cut.

## Geometric input and the signed comparison

[OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex) supplies the external geometric results in Section 2.1, including the flat, the spectral price calculation and the box estimates. See Theorems 5.8 and A.1 and Lemmas 7.1 and 8.2. The present paper relies on these results. The [Lean development](lean/README.md) does not independently establish them.

[Wang, Theorem 2 and Section 4](https://hexagonmath.org/pdf/2612.04691v1) already obtains a logarithmic fidelity penalty for linear codes before imposing the pairwise resource budget. The linear proof uses translations and dual characters. A general nonlinear support has no given translation group. Even on a linear support, arbitrary signs can destroy the symmetry. Proposition 2.1 uses orthogonal projection and a separate additive reference with the same free choices in every order. The sign balance of the heights is essential.

[Zhu, Ren and Liu, Section 7](https://arxiv.org/pdf/2612.31998) already address cancellation for shared-label targets with prescribed cuts. [Rao](https://arxiv.org/abs/2612.39574v1) studies shared-label fidelity under post-selection. Other related comparisons include [Diao on stabilizer states](https://hexagonmath.org/pdf/2612.01744v1), [Diao on finite groups](https://hexagonmath.org/pdf/2612.01834v1) and [Labib and Russo on approximate stabilizer rank](https://arxiv.org/abs/2612.22763). The signed comparison here is used for grouped powers, including signed full codes unrelated to the original support.

## Completing part of a code

[Potapov](https://arxiv.org/abs/2109.14962) allows enlargement of the alphabet. [Keevash, Definition 1.6 and Theorem 1.7](https://arxiv.org/pdf/1802.05900#page=4) imply the existence conclusion of Lemma 3.1 by retaining a sparse random fraction of the requested words and decomposing the remainder. [Section 9](paper.pdf#page=23) gives the deduction. I include the direct switching argument because it works on the grouped alphabet with a loss independent of the power and can be checked separately in Lean.

## Limits

The earlier [finite-price study](../010-finite-prices/README.md) counts additions in positive circuits tested at scalar inputs. Here the primary objects are coefficient arrays of complex circuits, and the cost is multiplication. The consequences for mixed derivatives need the stated circuit and regularity hypotheses. They give no scalar approximation lower bound or conclusion about P versus NP.
