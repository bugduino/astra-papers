# From bits to arbitrary weights

**William Bergamo** · Independent researcher · With **OpenAI Astra**

Study 005 · 17 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Python](code/verify.py) · [BibTeX](CITATION.bib)

## How much of a very large input do we need?

Take two possible witnesses, 10 and 01. With weights 8 and 8, the largest contribution is 8 and the sum is 16. With weights 8 and 1, the largest contribution is still 8, but the sum is 9. A method that keeps only the best score loses the difference. I wanted to know whether a short description can also keep the relative weights of witnesses that nearly tie.

For a nonempty family $F\subseteq\{0,1\}^m$, write $Z_F(X)=\sum_{v\in F} X^v$. **Theorem 6.1** replaces an arbitrary log-weight vector by a short dyadic vector. On a strict majority of the trials it preserves two quantities to within $2^{-b-4}$.

- The logarithm of the sum after dividing by its largest term.
- The probability distribution on witnesses, in total variation distance.

The construction needs integer optimization over the family. It can leave the identity of the successful trials unknown.

The exact support calculation in Theorem 5.1 is [prior work](PRIOR-WORK.md). I use it to explain the face updates. Stopping those updates early is what lets me keep the contributions of many nearly optimal witnesses.

## What follows

**Theorem 1.1** gives an equivalence for any sequence of nonempty binary families. A digital algorithm approximating $\log_2 Z_F(2^y)$ on bounded dyadic inputs yields a positive arithmetic circuit for all positive real prices. One circuit works for the entire domain at a given dimension and precision. One final division suffices. The reverse conversion returns a digital evaluation. Both directions also hold with nonuniform circuits.

**Theorem 1.2** considers all nonempty families with polynomial-time membership. With log error $2^{-b}$, the uniform cost assumption changes the conclusion.

| Allowed cost for the real circuit constructor | Equivalent condition |
| --- | --- |
| Polynomial in $m,2^b$ | $\mathsf P=\mathsf{NP}$ |
| Polynomial in $m,b$ | $\#\mathsf P\subseteq\mathsf{FP}$ |

The proof of the first row uses approximate counting. The second row recovers an exact count by isolating the input with a large score gap and rounding. Neither equality nor separation follows without an additional argument.

[006](../006-depth-and-degree/README.md) studies what these circuits must cost in depth and degree. [007](../007-common-numerator/README.md) gives a second proof of the forward implication for binary families, with a common polynomial base chosen before the witness set.

## What is verified

Lean proves the bounded relations, scale cover and ambiguous-shift bound in Section 2, and the final total variation inequality of Section 6 given its mass and ratio estimates. The face algorithm, the estimates supplying those hypotheses, the conversion theorem and the complexity consequences rely on written arguments.

The integer tests check 31,875 combinations of a nonempty three-bit family and a small objective, then larger examples through six bits. They test the face updates, exact optimum, retention of ties, projection identities and contraction. They do not simulate the full approximation circuit.

## Reproduce the checks

Run these commands from this study directory. The Python checks use only the standard library and were tested with Python 3.10.12. Leave assertions enabled. Use [elan](https://github.com/leanprover/elan) for Lean, GNU Make and a TeX Live installation with pdfLaTeX and Latin Modern for the paper.

~~~sh
make check
make deps
make proof
make pdf
~~~

The first command compares the output of [verify.py](code/verify.py) with [expected.txt](code/expected.txt). The [Lean guide](lean/README.md) maps each checked declaration to the paper. The PDF builds from [paper.tex](paper.tex).
