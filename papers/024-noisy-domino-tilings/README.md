# Noisy domino tilings and the size of probabilistic circuits

**William Bergamo** · Study 024 · Research preprint · 1 January 2027 · Version 1 · Not peer reviewed

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2701.noisy-domino-tilings-probabilistic-circuits) · [DOI](https://doi.org/10.83249/f8w4-wa33) · [Hexagon v1](https://hexagonmath.org/2701.00985v1) · [LaTeX](paper.tex) · [Partial Lean verification](lean/README.md) · [Python and C++ checks](code/README.md) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## What happens if you mix up two boards?

Tile a square board uniformly at random. Record one bit for every possible domino position, then flip each bit independently with probability $1/4$. The result may look nothing like a tiling. In fact every string of bits is possible.

Imagine trying to reproduce those observations by choosing a recipe at random. Each recipe divides the bits into two groups, with at least a third on either side. It generates each group however it likes, but the two groups are independent. Different recipes can split the board in completely different ways.

**How many recipes do you need?** Theorem 1.1 gives an exponential answer in the side length $n$, even if you allow a fixed total variation error as high as 99%. With $2^{o(n)}$ recipes, the distance tends to one. The result holds for every fixed flip probability from zero up to, but excluding, one half. At one half a single recipe works.

The distinction matters for models that answer probability queries quickly. A determinant evaluates evidence on these boards in polynomial time. Yet every nonnegative decomposable probabilistic circuit with univariate leaves needs size $2^{\Theta(n)}$ for the same approximation task. That is exponential in the width, or $2^{\Theta(\sqrt N)}$ in the number of bits. Circuits with signed arithmetic can behave differently.

## How to read the proof

- **Sections 2 and 3.** Wherever the two groups meet, they have to agree about which side covered a square before noise. Even at the edge of the board, no prescribed list of those choices on a suitable set of squares is likely.
- **Section 4.** Take two independent boards and swap the second group of bits. The relationship between the observed counts on opposite sides changes sign in a statistic that compares the boards. This exposes dependence even when the noise hides all the exact constraints.
- **Sections 5 and 6.** A diagonal cut gives an exact construction. On a $4$ by $4$ board its six components contain $1,1,8,8,9,9$ tilings. Six is optimal for exact representation on that cut. The proof allows shared gates and overlapping sum branches in the circuit lower bound.
- **Section 7.** A signed determinant handles zero evidence factors. For positive inputs a weighted domino algorithm with division has a bound on output log error under perturbations.
- **Section 8.** The same swap test strengthens a classical lower bound on uniform spanning trees of complete graphs to every fixed total variation tolerance below one. This application concerns clean trees. With fixed positive noise, those trees approach a single independent product.

I explain the connection to earlier results in the [literature notes](PRIOR-WORK.md). This paper makes no claim about unrestricted Boolean circuits or P versus NP.

## Verification and attribution

[Lean 4](lean/README.md) checks parts of the lower-bound argument, including the swap and mixture inequalities. The grid estimates, the probability estimates that feed into those inequalities, the constructions and the tree result have written proofs. The [finite checks](code/README.md) include all balanced cuts of a 4 by 4 board up to exchanging sides. They give small examples you can reproduce.

I directed the project, developed the prompts and set the criteria for checking and publishing the work. OpenAI Astra in Codex developed the proofs, searched the literature and produced the manuscript, formalization and code. Separate AI reviewers challenged the arguments and contributed refinements. No human mathematical verification or peer review is reported.

To build the paper, run `pdflatex -halt-on-error paper.tex` three times from this directory. The source uses standard TeX Live packages.
