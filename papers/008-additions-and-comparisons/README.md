# Counting additions and comparisons at any finite factor

**William Bergamo** · Independent Researcher

Study 008 · 18 December 2026 · Research preprint · No peer review · Full Lean proofs of both main bounds and Corollary 8.1

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.addition-comparison-circuit-lower-bounds) · [DOI](https://doi.org/10.83249/q75p-1k58) · [Hexagon v1](https://hexagonmath.org/2612.11212v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Statement guide](lean/STATEMENTS.md) · [Python](code/verify.py) · [BibTeX](CITATION.bib)

## How many additions do you really need?

Suppose I let you multiply and divide for free. You can also keep any value and use it as many times as you like. I only charge you for addition. How cheaply can you estimate a sum if I let you be wrong by a factor of two?

I wanted to know what happens if I make the deal even more generous. Pick any finite factor in advance. It can grow with the size of the problem. The catch is that the same circuit has to work for **every** choice of positive weights.

Take a set of valid binary strings. Give each position a positive weight. A string contributes the product of the weights at its ones. For instance, if the only valid strings are `101` and `011`, the sum is $X_1 X_3 + X_2 X_3$. Sharing helps here because the circuit can pull out $X_3$. The problem is to prove that even very clever sharing has limits.

## Two results

| Family | What a valid string contains | Lower bound |
| --- | --- | --- |
| Theorem 1.1 | A binary table, instructions for checking it, the results of the checks and a separate SAT field | $\Omega(N^{4/3}/\log^3 N)$ |
| Theorem 1.2 | A three-literal formula, a satisfying assignment and a flag, with one additional all-zero word | $N^{\alpha-\varepsilon}$ for every fixed $\varepsilon>0$, where $\alpha=4/(1+\log_2 5)>1.204$ |

The bounds apply at all sufficiently large lengths of each format. They count actual binary additions. There is also a second interpretation. Give each position a real price and find the largest total price of a valid string. Even with signed affine operations for free, the same lower bounds apply to binary maxima and minima, or to scalar ReLUs. The result survives any bounded additive error on the whole real price space.

The first family has a fixed polynomial-time membership test. It is easy to check whether a proposed table has the reported sums. The proof shows that there are particularly hard choices of the instructions and sums. A verifier never has to search for those choices.

The second result took a different argument. A formula has to enforce the checks itself. That costs variables, clauses and bits to name the variables. Paying for all three explains why the exponent is smaller. **The larger exponent belongs to the table family.** Neither bound separates P and NP or gives a lower bound for ordinary Boolean circuits deciding SAT.

## What if subtraction is allowed?

[Problem 6 of Jukna, Seiwert and Sergeev](https://eccc.weizmann.ac.il/report/2020/178/download/#page=16) asks for a nontrivial lower bound for circuits built from minimum, addition and subtraction. The degree of the target matters. Huge exponents can force a circuit to be large just by making it double a value over and over.

I give each bit two nonnegative prices. Choosing a one costs $a_i$ and choosing a zero costs $b_i$. For the two strings above the cheapest valid string costs

$$
\min(a_1+b_2+a_3,\ b_1+a_2+a_3).
$$

[Corollary 8.1](paper.pdf#page=15) applies this rule to both families. The polynomial has degree $N$ on $2N$ inputs. Each monomial can be checked by reading one choice per pair and running the original word test. **The same bounds in the table apply to the minimum gates alone**, even if subtraction can use any intermediate result. The [Lean proof](lean/Tropical.lean) keeps the comparison count exact.

There is an important qualification for anyone following Problem 6. [Black, Hertrich, Kober and Loho, Corollary 1.5](https://arxiv.org/pdf/2610.15909#page=4) already imply exponential examples by a short reduction. I make no claim to a first solution. The point of this corollary is to get power bounds for **two specified families with efficient monomial tests**. The [prior-work notes](PRIOR-WORK.md#minimum-gates-and-problem-6) explain the reduction and how Study 006 fits in.

## The idea behind the proof

Imagine breaking ties in a ranking, one price at a time. When a comparison is settled by a price, every later use of that comparison can use the winning side. The difficult case is a group of comparisons that stay tied.

The proof arranges the table checks so that either one price settles many comparisons or the whole group depends on a small number of independent directions. In the second case we can clear the group while keeping many possible strings. Section 3 turns this into a count of the actual gates. Sections 4–6 build the checks. Section 7 shows how to share the arithmetic across many checks inside one formula.

[Study 006](../006-depth-and-degree/README.md) gives an $\Omega(N\log N)$ addition bound on a different family, along with depth and degree results. Here I wanted a larger exponent while allowing arbitrary depth and division. The [literature notes](PRIOR-WORK.md) explain the distinction from existing exponential examples.

## Related work on circuit width

[Study 017](../017-weighted-sat-treewidth/README.md) returns to the flagged SAT family. Under bounded internal treewidth it gives exponential lower bounds in $N/\log N$ for additions and separately for products and quotients together. Its parity argument uses integer slopes. The comparison model here permits more general operations.

## Verification

The [Lean development](lean/README.md) includes a [direct restatement](code/CheckStatements.lean) of the main theorems and Corollary 8.1. It proves both circuit bounds, the verifier's scan bound and the reduction from three-literal SAT. It includes the proof that the formula construction fits its bit budget. The paper explains how the scan model translates to ordinary polynomial time and uses the standard NP-completeness of three-literal SAT. The thresholds are very large. The small [Python checks](code/verify.py) illustrate parts of the construction and test the encoding. They also check the price identity on all 274 nonempty families of binary strings of lengths zero through three.

From this directory, with Lean 4.19.0, Python 3.10 or later and a LaTeX installation available, run

```sh
make deps
make proof
make check
make pdf
```

I shaped the research question and prompts, steered the investigation when an approach stalled and chose which results to bring together. I worked with OpenAI Astra on the arguments, literature review, code, formal proofs and writing. I would welcome a reference to earlier work on any of these bounds.
