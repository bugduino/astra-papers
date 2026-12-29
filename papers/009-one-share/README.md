# Counting additions when the largest share is fixed

**William Bergamo** · Independent Researcher

Study 009 · 20 December 2026 · Research preprint · No peer review · Full Lean proofs of the numbered results

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.addition-complexity-fixed-largest-share) · [DOI](https://doi.org/10.83249/1s9c-6c09) · [Hexagon v1](https://hexagonmath.org/2612.11213v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Statement guide](lean/STATEMENTS.md) · [Python](code/verify.py) · [BibTeX](CITATION.bib)

## How much can I leave out of the test?

In [Study 008](../008-additions-and-comparisons/README.md) I asked how many additions a circuit needs to estimate a weighted sum. It could multiply, divide and reuse results for free, but I could test it at any positive weights.

Here I give up almost all those tests. I pick one fraction in advance, say one eighth. I only check the circuit when the largest term accounts for **exactly one eighth** of the total. If several terms tie for first place, I count just one of them. The circuit sees the input weights. It has to work out the sum without being told which term is largest or how much it weighs.

### A small example where the fraction matters

Take the sum $Z=1+x+y+xy$ and keep just $C=1+y$.

* If the largest term contributes at most a third, the two omitted terms together account for at most two thirds. So $C$ is always within a factor of three.
* At exactly one half, try $x=16$ and $y=15/17$. The sum is 32 and the estimate is $32/17$. The ratio is 17. Replacing 16 by any $t>1$ and taking $y=(t-1)/(t+1)$ makes the ratio $t+1$. No fixed factor works.

## What I found

**There is an exact test for each fraction.** Give each bit a score and add up the scores at the positions occupied by a word. For the one-eighth promise, look only at scoring rules where at least eight words tie for first place. Replace the circuit's addition, multiplication and division gates with maximum, addition and subtraction, and its constants with zero. The original estimate works within some finite factor exactly when the transformed circuit gets the maximum score right on all those ties. The [general criterion](paper.pdf#page=2) also tells us what happens between reciprocal integers.

**One exponentially small fraction still forces a superlinear number of additions.** Use the same family of encoded formulas and satisfying assignments as in 008. With $N=5L+1$ bits, test only the fraction $2^{-3L}$. For every fixed $\varepsilon>0$ the lower bound is

$$
\left(5\lfloor L/3\rfloor+1\right)^{\alpha-\varepsilon},
\qquad \alpha=\log_{100}256 \simeq 1.20412
$$

for all sufficiently large $L$. The factor may grow arbitrarily with the input length, provided it stays finite and works for all the tested inputs at that length. The [proof](paper.pdf#page=5) recovers the exponent of 008 by exploiting the unused positions in the encoding. Each winning assignment has many equally good extensions.

**The ties also carry a yes or no answer.** One extra switch lets us encode a formula so that there are enough winners even on a no instance. A single evaluation of the transformed circuit using just the input values −2, 0, 1 and 2 then tells us whether the original formula was satisfiable. [Section 5](paper.pdf#page=7) explains the uniform consequence and why P versus NP remains open.

## Related work on circuit width

[Study 017](../017-weighted-sat-treewidth/README.md) studies the same flagged SAT sum with small separators in the circuit. It needs accuracy on every positive input. Its argument uses inputs beyond the single-share promise studied here.

## Verification

The [Lean proofs](lean/README.md) cover the numbered theorems, proposition, corollary and lemmas. They include existence of the promised inputs and a [second statement](code/CheckStatements.lean) using the maximum product divided by the sum. The asymptotic example after Corollary 4.4 and the complexity interpretation in Section 5 are written arguments. The [literature notes](PRIOR-WORK.md) explain the overlap with earlier work and what I believe is new.

Keep the [008 proof directory](../008-additions-and-comparisons/lean/README.md) alongside this study. From the directory containing this README run the following commands.

```sh
make check
make deps
make proof
make pdf
```

The [finite checks](code/verify.py) use Python 3.10 or later and the standard library. The other targets require Lean with Lake and a LaTeX installation with pdfLaTeX.

I developed the prompts, steered the investigation and set the questions for verification. I used OpenAI Astra to help develop the proofs, check the literature, write the paper and implement the formalization and examples.
