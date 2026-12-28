# Two gate counts for weighted SAT at bounded treewidth

**William Bergamo** · Independent Researcher

Study 017 · 28 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.weighted-sat-gate-counts-treewidth) · [DOI 10.83249/yzyv-s774](https://doi.org/10.83249/yzyv-s774) · [Hexagon v1](https://hexagonmath.org/2612.09767v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Finite checks](code/check.py) · [BibTeX](CITATION.bib)

For version 1 please cite [DOI 10.83249/yzyv-s774](https://doi.org/10.83249/yzyv-s774).

## How much does sharing buy?

Imagine computing a large weighted sum. Every time you finish a calculation, you can reuse it as often as you like. Now suppose you can split the wiring into smaller pieces that communicate through just a few gates. Could unlimited multiplication and division make additions cheap? What about the reverse?

I use the same sum as in [Study 012](../012-weighted-sat/README.md). Each record contains a three-literal CNF formula and a satisfying assignment. The product of the weights at its one bits gives its contribution. The sum includes all valid records of the given length and one extra term of weight one.

For a binary positive circuit, draw edges only between operations that directly use one another. Leave input weights and constants out of the graph. Write $b$ for a bound on tree decomposition bag size, so the smallest such bound for a nonempty graph is treewidth plus one.

At every sufficiently large encoded length $N=5P+1$, a circuit within any fixed finite factor on **every positive input** must satisfy

$$
 b\log_2(1+M/b)\ge cN/\log_2 N
$$

for an absolute $c>0$. Use $M$ once for additions and again for products and quotients combined. The other count is free in each application, subject to that graph width. The factor can depend on the circuit and length.

- At fixed bag size, **both counts are at least exponential** in $N/\log N$. An exact formula matches this order for every fixed bag bound of at least two.
- Keeping either count polynomial forces $b=\Omega(N/\log^2 N)$. The exact tradeoff as the width grows is unresolved here.

## How the proof works

I choose prices so many records tie. The surviving bits form a code in which different words disagree in many positions. Each new price can break some of the ties. The useful information sits in combinations of gate equations that cancel every internal variable. The two sides of a separator lose this information in parallel. Once both are exhausted, the parent can retain only as much as the separator allows.

The upper bound uses a different idea. I split the literal occurrences by their median address. When several occurrences point to the same assignment bit, I charge that bit’s weight once. Section 6 shows why this produces each valid record exactly once.

[Study 010](../010-finite-prices/README.md) already gives a formula lower bound. [Study 012](../012-weighted-sat/README.md) covers unrestricted sharing with a polynomial lower bound. The advance here concerns separate counts with sharing and small separators in the original graph. The argument gives no separation of P and NP.

## Checks

Run `python3 code/check.py` from this folder with Python 3.9 or later and compare with [expected output](code/expected.txt). The code checks a small shared graph with a division and two repetition blocks, plus exact weighted sums with repeated addresses. These are tests of the proof mechanisms on small examples.

[Lean](lean/README.md) checks the general survival inequality from the rank assumptions. The circuit reduction, establishment of those hypotheses, graph argument and formula construction have written proofs.

I directed this project, designed the prompts and asked for independent attempts to improve the bounds. OpenAI Astra generated much of the mathematics, writing, tests and Lean code. This preprint has not been peer reviewed.
