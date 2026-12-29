# The leading constant for explicit affine witness isolation

**William Bergamo** · Independent Researcher

Research draft · 16 December 2026 · [My contribution](#my-contribution)

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.affine-witness-isolation) · [DOI](https://doi.org/10.83249/9pfa-kz36) · [Hexagon v1](https://hexagonmath.org/2612.11208v1) · [LaTeX](paper.tex) · [Full Lean proof of the conditional theorem](lean/README.md) · [Statement guide](lean/STATEMENTS.md) · [Python checks](code/verify.py) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## How much does reading the circuit help?

Imagine a puzzle with several correct answers. You want to add parity checks until exactly one answer survives. Every answer is an $n$-bit string. The puzzle is given as a Boolean circuit that checks a proposed answer.

Random parity checks already work with probability of order $1/n$. What if you can read the entire circuit before choosing the checks? Could you guarantee, say, $1.01/n$ on every sufficiently large puzzle whose answers form a nonempty affine space?

In [Section 14, question 1](https://arxiv.org/html/2610.11432v1#S14), Sebastian Ben Daniel asked what would follow from a guarantee of $C/n$ for a fixed constant $C$.

## What I proved

**For every fixed $C>1$, such a guarantee implies $\mathrm{NP}\subseteq\mathrm{P/poly}$.** In other words, every problem whose positive answers have efficiently checkable witnesses would have a polynomial-size Boolean circuit for each input length.

The procedure can use a different circuit at each description length. Its size, number of random bits and output length must be polynomial in the description length. It must output the coefficients of one binary linear system. It receives no description of the solution space beyond the original circuit. The probability bound uses the number of witness bits.

The theorem is conditional. It leaves $C=1$ open as far as this implication is concerned. It gives no construction attaining $C>1$ and no resolution of P versus NP.

## The proof idea

I put many instances in one circuit. Each gets its own random region of extra coordinates, and they all share the same witness bits. This lets me increase the number of instances without increasing the number of witness bits.

When every instance has one solution, even a filter chosen after inspecting all the regions has limited average success. When I keep just one positive instance and replace the others with empty ones, the promised success guarantee applies. Somewhere along the way a single replacement makes a detectable difference. To measure it I only need the known witness of the instance that stays put.

The paper turns this difference into an exact circuit for distinguishing one witness from none. A final hashing argument removes that promise.

## Reproduce the results

Run these commands from this directory. The checked-in PDF needs no build tools.

| Command | Requirements and result |
| --- | --- |
| `make check` | Python 3.10+ and Make. Checks every nonempty affine set through dimension five against each possible next row, then compares the equation solver with exhaustive search on small systems. |
| `make deps` | Make, Git, curl and [elan](https://github.com/leanprover/elan). Fetches pinned dependencies and the relevant mathlib cache. |
| `make proof` | Lean 4.19.0 and Lake. Checks the complete conditional theorem and audits axiom dependencies. |
| `make pdf` | Make and pdfLaTeX. Rebuilds the paper and resolves references. |
| `make clean` | Removes local paper and test build products. |

## My contribution

I chose this question for a separate study, wrote and refined the research prompts and redirected the investigation when it started to repeat. I asked for a comparison with the original open question, an independent review of the formal statement and a wider search for earlier results.

I used OpenAI Astra (`gpt-6.3-astra`) in Codex to develop the argument, search the literature, write the Lean proofs and tests and prepare the manuscript.

## Citation

William Bergamo. *The leading constant for explicit affine witness isolation*. Astra Papers, study 004. Research draft, 16 December 2026.

[BibTeX](CITATION.bib) · [All studies](../../README.md)
