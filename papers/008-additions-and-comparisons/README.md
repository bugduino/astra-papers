# Counting additions and comparisons at any finite factor

**William Bergamo** · Independent researcher · With **OpenAI Astra**

Study 008 · 18 December 2026 · Research preprint · No peer review · Full Lean proofs of both main bounds

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Statement guide](lean/STATEMENTS.md) · [Python](code/verify.py) · [BibTeX](CITATION.bib)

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

## The idea behind the proof

Imagine breaking ties in a ranking, one price at a time. When a comparison is settled by a price, every later use of that comparison can use the winning side. The difficult case is a group of comparisons that stay tied.

The proof arranges the table checks so that either one price settles many comparisons or the whole group depends on a small number of independent directions. In the second case we can clear the group while keeping many possible strings. Section 3 turns this into a count of the actual gates. Sections 4–6 build the checks. Section 7 shows how to share the arithmetic across many checks inside one formula.

[Study 006](../006-depth-and-degree/README.md) gives an $\Omega(N\log N)$ addition bound on a different family, along with depth and degree results. Here I wanted a larger exponent while allowing arbitrary depth and division. The [literature notes](PRIOR-WORK.md) explain the distinction from existing exponential examples.

## Verification

The [Lean development](lean/README.md) includes a [direct restatement](code/CheckStatements.lean) of both conclusions and proves both circuit bounds, the verifier's scan bound and the reduction from three-literal SAT. It includes the proof that the formula construction fits its bit budget. The paper explains how the scan model translates to ordinary polynomial time and uses the standard NP-completeness of three-literal SAT. The thresholds are very large. The small [Python checks](code/verify.py) illustrate parts of the construction and test the encoding.

From this directory, with Lean 4.19.0, Python 3.10 or later and a LaTeX installation available, run

```sh
make deps
make proof
make check
make pdf
```

I shaped the research question and prompts, steered the investigation when an approach stalled and chose which results to bring together. I worked with OpenAI Astra on the arguments, literature review, code, formal proofs and writing. I would welcome a reference to an earlier bound in either of these models.
