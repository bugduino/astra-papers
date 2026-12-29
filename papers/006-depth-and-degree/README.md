# Depth and degree at any finite factor

**William Bergamo** · Independent Researcher

Study 006 · 17 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.finite-factor-circuit-complexity) · [DOI](https://doi.org/10.83249/a1r6-y397) · [Hexagon v1](https://hexagonmath.org/2612.11210v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Python](code/verify.py) · [BibTeX](CITATION.bib)

## An easy count with difficult weighted versions

Consider a circuit that records a calculation, keeping both the input bits and the intermediate bits. If every input has one valid record, counting the records is easy. Giving each bit a price can make some records much more important than others.

I studied a family of formulas with precisely this feature. Each is a linear-size CNF with bounded clause width and a bounded number of occurrences per variable. Its number of solutions is a power of two that is easy to compute. We ask for a circuit that approximates the weighted sum on **every** strictly positive input. Its allowed multiplicative error can be any finite factor fixed for that dimension and circuit.

## Three different lower bounds

**Theorem 1.1** combines three constructions. Sections 2–4 give the geometric arguments for the depth and degree bounds independently of the companion paper. Sparse integer checks give the depth and degree bounds. A block recording the square of a Hamming weight gives the addition bound. A verifier block connects approximation to decision.

- Every positive rational circuit needs binary depth $\Omega(n)$ and $\Omega(n\log n)$ additions. Every formula without reuse has size $2^{\Omega(n)}$.
- The support function also needs linear depth with binary maximum and arbitrary binary affine gates, counting the affine gates toward depth.
- If the approximation is $P/Q$ and $P$ has a monotone polynomial circuit of size $s$, then for **each** of $D=\deg P$ and $D=\deg Q$,

$$
\log_2(s+2)\big(1+\log_2(1+D/n)\big)=\Omega(n).
$$

For example, linear degree forces exponential numerator size. The denominator may have signed coefficients. Cancelling common factors can change the monotone complexity of the numerator, so a small degree after cancellation alone does not give a general size lower bound.

For this same family, uniform polynomial-size factor-two approximation is equivalent to $\mathsf P=\mathsf{NP}$. The construction uses [005](../005-weighted-counts/README.md) for the implication from a decision algorithm to approximation. The lower bounds are independent of that implication. The common numerator in [Theorem 1.3 of Study 005](../005-weighted-counts/README.md) illustrates how a small circuit can have extremely large degree.

The expander parameters in Section 2 are asymptotic. Their fixed search spaces are far too large for a practical implementation.

## Related work on circuit width

[Study 017](../017-weighted-sat-treewidth/README.md) uses sparse constraints in an encoded SAT sum. Section 7 explains what the signed formula argument here already implies for that sum. The new separator proof allows shared gates of bounded treewidth.

## What is verified

Lean proves the finite survival and depth inequalities in Section 3, under explicit separation and support hypotheses. The CNF construction, the reduction from the circuit models, formula balancing, the width and degree bounds, and the complexity equivalence rely on written arguments.

The finite checks cover 144 circuit and weight combinations, 3,414 gate decompositions, 14,142 path decompositions, 540 layer restrictions and 500 coordinate steps. They test small instances and parameter inequalities.

## Reproduce the checks

Run these commands from this study directory. The Python checks use only the standard library and were tested with Python 3.10.12. Leave assertions enabled. Use [elan](https://github.com/leanprover/elan) for Lean, GNU Make and a TeX Live installation with pdfLaTeX and Latin Modern for the paper.

~~~sh
make check
make deps
make proof
make pdf
~~~

The first command compares the output of [verify.py](code/verify.py) with [expected.txt](code/expected.txt). The [Lean guide](lean/README.md) maps each checked declaration to the paper. The PDF builds from [paper.tex](paper.tex).
