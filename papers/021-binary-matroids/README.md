# Strict nonnegative rank and the extension complexity of binary matroids

**William Bergamo** · Study 021 · Research preprint · 29 December 2026 · Version 1 · Not peer reviewed

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.strict-nonnegative-rank-binary-matroids) · [DOI](https://doi.org/10.83249/me3h-dn40) · [Hexagon v1](https://hexagonmath.org/2612.11143v1) · [LaTeX](paper.tex) · [Lean proofs](lean/README.md) · [Small examples](code/README.md) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## What changes when you subtract a tiny amount?

Take the seven nonzero binary triples. Mark a point if its first two coordinates differ. The basis `100, 010, 001` has two marked points. The basis `110, 001, 100` has one. Every basis has at least one, since the unmarked points lie in a plane.

Make a table of these counts for every basis and every choice of a nonzero binary linear test. Each point contributes one rectangle of ones. It contributes exactly where the basis contains the point and the test marks it.

The paper constructs larger examples in which **subtracting any positive amount from every entry makes the table superpolynomially more expensive to describe** as a sum of nonnegative products. The amount can be as small as you like. This is the step that connects three questions.

## What the proof gives

For a family of simple binary matroids on $N$ elements, Theorem 1.1 gives the lower bound

$$
2^{\Omega((\log N)^2/\log\log N)}
$$

in each of the following settings.

- **Strict rank.** The counting matrix has real rank and nonnegative rank exactly $N$. Requiring even one term positive at every entry forces the other nonnegative terms to meet the lower bound. This answers [Hrubeš, Problem 4](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=35).
- **Monotone separation.** A set spans precisely when it contains a basis. Testing this by a linear program whose output must lie below the input takes superpolynomially many inequalities, even with arbitrary real coefficients and free equations. This answers [Hrubeš, Problem 3](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=34). Ordinary Gaussian elimination still tests spanning efficiently.
- **Binary matroids.** Any linear extended formulation of the convex hull of basis indicators requires that many inequalities. This gives the lower-bound answer to [Aprile’s question](https://arxiv.org/pdf/2106.12453#page=2). Even an outer relaxation must be large if it keeps the total weight outside each indicated hyperplane strictly positive at every feasible point.

Section 9 applies the same argument to parity checks on a cube. Corollary 9.2 gives an explicit family of tautological DNFs whose satisfaction counts have superpolynomial nonnegative tensor rank after every admissible positive shift, as asked in [Part, Section 5, Question 1](https://arxiv.org/pdf/2611.01055#page=54).

These conclusions share one proof. The bounds concern specific models of representation. They leave the general Boolean circuit question and P versus NP open.

## How to check it

The [proof guide](lean/README.md) maps all numbered results to Lean statements, explains the definitions and identifies the written arguments. The key distinction is between the fixed public ground set, which contains all nonzero vectors on at most 17 blocks, and the sparse tests used to select a hard submatrix inside it. The public family requires no search for those tests. The [examples](code/README.md) check the small configurations independently.

I set the research direction, designed and refined the prompts, redirected the investigations and requested independent challenges and formal proofs. OpenAI Astra developed the mathematical arguments, drafted most of the text and wrote the code under my direction. I welcome corrections and references to earlier solutions.
