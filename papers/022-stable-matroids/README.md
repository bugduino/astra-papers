# Stable weighted basis counting and exponential formulation size for explicit matroids

**William Bergamo** · Study 022 · Research preprint · 30 December 2026 · Version 1 · Not peer reviewed

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.weighted-basis-counting-explicit-matroids) · [DOI](https://doi.org/10.83249/d7an-sj69) · [Hexagon v1](https://hexagonmath.org/2612.12213v1) · [LaTeX](paper.tex) · [Partial Lean verification](lean/README.md) · [Python checks](code/README.md) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## What can a small circuit tell us about optimization?

Suppose a rule says which groups of items you may choose. For the rules in this paper you can find a best group by taking the most valuable available item at each step. You can also approximate the sum of products of weights over all largest allowed groups, even if the arithmetic is slightly perturbed.

Can one fixed small system of inequalities handle every choice of values? **For these examples, even allowing semidefinite constraints and substantial approximation still requires exponential size.** The system has to represent all solutions before the objective is chosen. This distinction matters because optimizing a single objective remains easy.

## A calculation you can check

Choose four items from two groups of four. Forbid taking all four from either group. Give each item in the first group weight 10 and each in the other weight 1. The unrestricted sum is 10,000 + 16,000 + 3,600 + 160 + 1 = 29,761. Enforcing the first rule leaves 19,761. Enforcing both leaves 19,760.

If the first weight becomes huge, the first rule discards nearly everything. The second still removes only one unit. Lemma 4.1 controls the error **relative to what survives**. In each large block the proof finds at most one rule to keep by looking at average overlaps. If another rule fails, the overlap with the selected group must be far below its usual value even after imposing the first rule. A tail bound in that restricted distribution controls all the remaining failures together. At very high requested precision the algorithm can afford to list all rules in the block.

## What Theorem 1.1 says

- On one explicit sequence of matroids with $N$ elements, each fixed maximization factor below two for bases or independent sets and each fixed finite minimization factor for bases require $\exp(\Omega(N))$ linear inequalities or real semidefinite order. Zero-one additive objectives suffice. The rate depends on the factor.
- For minimum factors up to $K N^a$, with fixed $K>0$ and $0\le a<2/3$, the exponent is at least of order $N^{1-3a/2}$. The paper also treats two strictly positive integer costs at fixed factors.
- For the base polytope $C$, a lift between $C$ and $C+\lambda(C-C)$ costs exponential size for each fixed $0\le\lambda<1$. Linear size works at one and at maximization factor two for nonnegative weights. As either parameter approaches its endpoint from below, subexponential size suffices.
- A deterministic polynomial-time constructor gives a positive circuit using addition, multiplication and division. It approximates the log base two of the weighted basis sum to error $1/p$ at every positive weight vector, in size polynomial in $N+p$. Independent inverse-polynomial log errors are allowed at uses and gate outputs. Every gate has polynomial joint log sensitivity.

The construction uses enormous constants and unary precision. It concerns a nonbinary family and ordinary formulations. It gives no general algorithm for counting bases of arbitrary matroids and no resolution of P versus NP.

## What changed from earlier work

[Pelleriti and Pokutta](https://arxiv.org/abs/2612.35578v1) proved the rank theorem and introduced the matroid lower-bound approach used here. Their efficient family loses logarithmic factors in the exponent. The paper removes those losses using a fixed alphabet at each cutoff and constructs stable counting circuits for the same family. See [the comparison](PRIOR-WORK.md) for what carries over and how this differs from [Study 021](../021-binary-matroids/README.md).

## Checking and citing this version

Run `pdflatex -halt-on-error paper.tex` three times in a clean directory. The [Lean guide](lean/README.md) identifies 11 checked lemmas and lists the written steps still needed. The [finite tests](code/README.md) include decoding, series calculations, extremely small survival probabilities and price clipping. The main theorem has a written proof. Neither the finite tests nor the formal fragment certifies the whole theorem.

William Bergamo directed the investigation, designed and refined prompts and requested verification. OpenAI Astra developed the mathematical arguments, drafted most of the paper and wrote the code under his direction. A separate AI review tested the claims. No human proof check is reported. This is a preprint without peer review.

The [DOI](https://doi.org/10.83249/d7an-sj69) is the preferred identifier for this preprint. The [BibTeX entry](CITATION.bib) cites version 1.
