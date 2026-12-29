# Weighted counting with positive circuits and a common numerator

**William Bergamo** · Independent Researcher

Study 005 · 17 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.weighted-counting-positive-circuits) · [DOI](https://doi.org/10.83249/cja3-v024) · [Hexagon v1](https://hexagonmath.org/2612.11209v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Face checks](code/verify.py) · [Numerator checks](code/verify_common.py) · [BibTeX](CITATION.bib)

## How much of a very large input do we need?

Take two possible witnesses, 10 and 01. With weights 8 and 8, the largest contribution is 8 and the sum is 16. With weights 8 and 1, the largest contribution is still 8, but the sum is 9. A method that keeps only the best score loses the difference. I wanted to know whether a short description can also keep the relative weights of witnesses that nearly tie.

For a nonempty family $`F\subseteq\{0,1\}^m`$, write $Z_F(X)=\sum_{v\in F} X^v$. **Theorem 6.1** replaces an arbitrary log-weight vector by a short dyadic vector. On a strict majority of the trials it preserves two quantities to within $2^{-b-4}$.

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
| Polynomial in $m,b$ | $`\#\mathsf P\subseteq\mathsf{FP}`$ |

The proof of the first row uses approximate counting. The second row recovers an exact count by isolating the input with a large score gap and rounding. Neither equality nor separation follows without an additional argument.

## Can we choose one numerator in advance?

The first construction uses an optimizer for a particular family. In the second construction the circuit reads the prices before it knows which witnesses are allowed. **Corollary 12.1** shows that one short objective works for all families on a valid trial.

**Theorem 1.3** constructs a positive polynomial $P_{m,b}$ with a polynomial-size monotone circuit. The order of choices matters.

1. Choose the dimension $m$ and the requested accuracy $b$. Construct the base polynomial.
2. Choose a program budget $s$ and any $r$ at least the explicit threshold in Section 14.1.
3. For each nonempty family $F$ with coordinate minima zero, choose its positive denominator $Q_F$.

The ratio $P_{m,b}^{2^r}/Q_F$ approximates $Z_F$ with absolute base-two log error at most $2^{-b}$ at every positive input. The base and denominator are coprime over the complex numbers. Each coordinate must be zero in at least one witness, possibly a different witness for each coordinate. For other families a coordinate monomial accounts for the minima.

**The denominator can be very large.** Small Boolean circuits for the specified integer optimizations and bounded log evaluations give a small monotone denominator circuit. For an arbitrary family the construction can use an exponential truth table.

**Corollary 15.1** and **Proposition 15.2** specialize the construction to an encoded SAT family. **Proposition 15.3** shows that every binary polytope in dimension $m$ is a Minkowski summand of the Newton polytope of the unpowered base at $b=1$. Adding a suitable lattice polytope to each binary polytope gives the same fixed polytope.

[Study 006](../006-depth-and-degree/README.md) gives lower bounds on the depth and degree required for a separate explicit family. The large degrees allowed in this paper are consistent with those bounds.

## Related work on circuit width

For a nonuniform lower bound, [Study 017](../017-weighted-sat-treewidth/README.md) looks at the wiring of positive circuits for encoded SAT. It bounds two gate counts separately when the internal graph has small separators. The uniform conversions above address a different question.

## What is verified

The [Lean guide](lean/README.md) maps the 12 checked declarations to the paper. These cover the scale and shift bounds, a conditional total variation inequality, local comparison penalties, AND errors, degree slack and a conditional prime-divisor lemma. The main conversion, uniform error estimates, application to coprimality, complexity implications and geometric conclusion rely on written arguments.

- [Face checks](code/verify.py) exercise all 31,875 combinations of a nonempty three-bit family and a small integer objective, plus further examples through six bits. They cover ties, updates, projections and contraction.
- [Common numerator checks](code/verify_common.py) include 44,574 shifted searches, 77,130 full or partial two-bit runs and 192 exact evaluations of the majority polynomial. They also test ties, variants of amplification and clearing, and perturbations that can introduce a common factor.

These finite checks do not build the full approximation circuits or establish the results in arbitrary dimension.

## Reproduce the checks

Run these commands from this study directory. The checks use Python's standard library and were tested with Python 3.10.12 with assertions enabled. Use [elan](https://github.com/leanprover/elan) for Lean, GNU Make and TeX Live with pdfLaTeX and Latin Modern for the paper.

~~~sh
make check
make deps
make proof
make pdf
~~~

Both scripts run under `make check`. Their output is compared with [expected.txt](code/expected.txt) and [expected_common.txt](code/expected_common.txt). The proof command builds both Lean modules. The PDF builds from [paper.tex](paper.tex).

## Earlier versions

I combined *From bits to arbitrary weights* and *One numerator for every witness set* into this paper. The two constructions have a shared forward implication. The [version history](../007-common-numerator/README.md) links to the original drafts and gives the new theorem numbers. Please use the [merged citation](CITATION.bib) for this version.
