# Lossless rank extractors over fixed finite fields

**William Bergamo** · Independent Researcher

Study 019 · 28 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.lossless-rank-extractors-finite-fields) · [DOI 10.83249/vz8r-f529](https://doi.org/10.83249/vz8r-f529) · [Hexagon v1](https://hexagonmath.org/2612.10411v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Finite checks](code/README.md) · [BibTeX](CITATION.bib)

For version 1 please cite [DOI 10.83249/vz8r-f529](https://doi.org/10.83249/vz8r-f529).

## How often can you keep all the information?

Imagine you have three binary coordinates and you can keep only two. If the third is the sum of the others, dropping any one works. If the third is always zero and the first two are independent, only dropping the third works. The three possible projections cover every plane, although they succeed at different rates.

In higher dimensions you could list every choice of coordinates. A space supported on a particular set of coordinates might then survive just one of exponentially many choices. I study how to build a much shorter list that succeeds often, before anyone tells you which space to preserve.

## What the paper proves

Fix a finite field and any constant $\gamma>0$. Given $1\le d\le m$, the algorithm writes a list of linear maps from $m$ coordinates to **exactly $d$ coordinates**. For every $d$-dimensional subspace, a fraction at least $c_\gamma d^{-\gamma}$ of the maps preserves its full dimension. The successful indices can depend on the space. The list depends on the field and the chosen exponent. It also works over all field extensions.

This gives the fraction asked for in [Guo, Raj, Shangguan and Zhang, Section 7, question 5](https://arxiv.org/pdf/2604.13431v2#page=37). Both the length and the deterministic construction time are polynomial in $m$ even as $d$ grows. Earlier work by [Goyal and Guruswami](https://doi.org/10.4230/LIPIcs.FSTTCS.2026.34) already gives short lists hitting every space with a rank-dependent cost. The new result concerns **success frequency and construction time together**. The constants are very large.

- **Theorems 2.3 and 2.4** give the exact number of rows and the success guarantee.
- **Theorem 8.1 and Corollary 8.5** reduce the length to linear in $m$ times a polynomial in $1+\min(d,m-d)$, even with distinct matrices.
- **Theorem 9.1** gives one common choice for a fixed number of spaces at the smallest possible binary output width. In particular two spaces can share a map with $d$ outputs. This is a separate list.

The binary matrices work in characteristic zero as well. The success guarantee counts indices that preserve the entire rank. It gives no constant lower bound on that fraction independent of $d$.

## How the proof works

A correction must see directions that the old matrix kills and send them to directions missing from its output. Section 6 shows how to reduce the remaining deficiency on both sides. A shorter observation can miss some old directions, so extra rows from that observation arrive later. The same random bits can be used in several overlapping intervals. The proof conditions on the information available before each interval starts, when the relevant test space is fixed. This is what makes the total list short enough to enumerate.

## Verification

[Lean](lean/README.md) checks local rank inequalities, the accounting of hidden directions and implications of numerical and probability bounds. The construction of the lists and proof that they satisfy the hypotheses are written arguments. [The Python tests](code/README.md) examine small cases and include examples where adding a correction decreases rank.

I set the research direction, designed and refined the prompts, redirected the investigations and requested independent challenges and improvements. OpenAI Astra produced the mathematical arguments, most of the text, code and formal proofs under my direction. This is a preprint without peer review.
