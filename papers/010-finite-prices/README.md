# Counting additions at random finite prices

**William Bergamo** · Independent Researcher

Study 010 · 21 December 2026 · Research preprint · No peer review · Full Lean proofs of the main mathematical results

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.counting-additions-at-random-finite-prices) · [DOI 10.83249/ydkp-j919](https://doi.org/10.83249/ydkp-j919) · [Hexagon v1](https://hexagonmath.org/2612.08422v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Running time](runtime/README.md) · [Statement guide](lean/STATEMENTS.md) · [Python](code/verify.py) · [BibTeX](CITATION.bib)

## What if I let the circuit get 99 out of 100 estimates wrong?

In [008](../008-additions-and-comparisons/README.md) I could choose any positive weights to test a circuit. In [009](../009-one-share/README.md) I fixed the fraction of the total contributed by the largest term. Both questions still required the circuit to get every test right.

Here I pick a distribution of tests first. You can see how I generate them before you design the circuit. You can reuse intermediate results, divide by them and choose positive constants of arbitrary precision. I only count an estimate as a success if it's within an agreed factor of the weighted sum. On a failure you can return anything.

**Even one success in a hundred becomes impossible in the long run** for circuits within the bounds below. The proof bounds the fraction of tests each circuit passes. Different circuits can pass different tests.

## What I tested

A word such as 101 earns the product of the first and third prices. Add up the earnings of all the allowed words. For example, if the only words are 101 and 011 and the prices are 2, 4 and 8, the answer is 48. A factor-two estimate can be anywhere from 24 to 96.

I use three families of allowed words. Let $N$ be the word length. Choose a size budget $B\ge N$. The sampler draws a string of fair bits and outputs integer exponents $x_i$ for prices $2^{x_i}$. It depends on the family, length and budget. A single distribution works for every approximation factor from 1 through $2^{2^B}$.

- **Checked tables.** On a family of words that can be checked in polynomial time, a circuit of size at most $B$ with at most $cN^{4/3}/\log_2^2 N$ additions succeeds with probability at most $\exp(-cN)$ for an absolute $c>0$. Given some prescribed bits, deciding whether any valid word completes them is NP-complete. A separate SAT field supplies this last property. The lower bound comes from the checks on the other fields.
- **Encoded SAT.** Here I use exactly the formulas and satisfying assignments from 008, including the flag bit. For $N=5L+1$, every fixed $\varepsilon>0$ and all sufficiently large $L$, a circuit of size at most $B$ satisfies

$$
 A\le N^{\log_{48}108-\varepsilon}
 \quad\Longrightarrow\quad
 \Pr[\text{success}]\le\exp\left(-N^{\log_{48}27-\varepsilon}\right).
$$

- **Local clauses.** A family described by linearly many clauses with bounded width and bounded occurrences gives a depth and formula bound. On this family and the tables, binary depth at most $cN$ or at most $2^{cN}$ formula leaves gives the same exponentially small success bound as for the tables. On encoded SAT replace $N$ in these depth, leaf and probability bounds by $N/\log_2 N$. These tests impose no total circuit size limit.

All bounds are asymptotic. The size budget counts leaves and operations. If an estimate has to work everywhere, I can choose the budget after seeing the circuit. That removes the size restriction on the addition lower bounds. The paper also proves bounds for exact maximization with signed linear operations.

## How the proof works

I pick a hidden word and record a few sums of its bits. Next I reveal positions, one at a time, sometimes visiting the same position twice. Each reading narrows the possible behavior of the circuit. The key step counts how many hidden words can still be recovered after some of the positions have been erased. The construction turns all those readings into one vector of finite prices.

Compared with [008](../008-additions-and-comparisons/README.md), I save a factor of $\log_2 N$ in the table bound using a different table layout. The SAT exponent increases from $\log_{100}256$ to $\log_{48}108$ on the same language.

The [statement guide](lean/STATEMENTS.md) gives the precise quantifiers, the construction changes and the checks on the SAT encoding. The sampler is uniform across lengths. Its fixed tables are enormous. Lean verifies the integer generators, the probability bounds and the resource estimates. The [running-time proofs](runtime/README.md) cover all three samplers, the three membership tests and the SAT reduction. I use a binary stack model that charges for arithmetic, scans and writing the complete output. I don't have a practical implementation of the full sampler. The result leaves P versus NP open.

## Related work on circuit width

[Study 017](../017-weighted-sat-treewidth/README.md) extends the global formula comparison for encoded SAT to circuits with sharing and small separators. It counts additions separately from products and quotients. The finite random tests in this paper address a different accuracy requirement.

## Reproducing the results

From this directory run `make check` with Python 3.9 or later for small exact cases and `make pdf` with pdfLaTeX to rebuild the paper. Use `make deps` and `make runtime` with the [pinned Lean toolchain](lean/README.md) and Study 008 in its original location. This runs `make proof` for the main results and then checks the binary running-time proofs. The examples exercise individual steps at small sizes. They cannot establish asymptotic lower bounds.

I set the research direction, wrote and refined the prompts, redirected the work when it stalled and brought the three questions together. I asked for one sampler across lengths and for the SAT encoding to stay fixed. I used OpenAI Astra to help develop the arguments, formalize them in Lean, check the literature and prepare the paper and code.
