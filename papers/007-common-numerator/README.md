# One numerator for every witness set

**William Bergamo** · Independent researcher · With **OpenAI Astra**

Study 007 · 17 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Python](code/verify.py) · [BibTeX](CITATION.bib)

## How much of a weighted count can be fixed in advance?

Take two different sets of binary witnesses. Usually their weighted sums have different terms. I wanted to know whether both sums could be approximated as fractions with the same numerator, even after common factors have been removed.

**Theorem 1.1** constructs a positive polynomial $P_{m,b}$ with a polynomial-size monotone circuit. The order of choices matters.

1. Choose the dimension $m$ and the requested accuracy $b$. Construct the base polynomial.
2. Choose a program budget $s$ and any $r$ at least the explicit threshold in Section 6.1.
3. For each nonempty family $F$ with coordinate minima zero, choose its positive denominator $Q_F$.

The ratio $P_{m,b}^{2^r}/Q_F$ approximates $Z_F$ with absolute base-two log error at most $2^{-b}$ at every positive input. The base and denominator are coprime over the complex numbers. Each coordinate must be zero in at least one witness, possibly a different witness for each coordinate. For other families a coordinate monomial accounts for the minima.

**The denominator can be very large.** Small Boolean circuits for the specified integer optimizations and bounded log evaluations give a small monotone denominator circuit. For an arbitrary family the construction can use an exponential truth table.

## Connection to the forward conversion

[Study 005](../005-weighted-counts/README.md) builds a circuit for one family from a digital evaluation. The efficient case here gives another proof of that implication. The [earlier optimization methods](PRIOR-WORK.md) already allow a shared sequence of directions. The additional guarantee is a common polynomial base for the weighted sums, with coprimality and a uniform error bound.

## Two consequences

- Section 7.2 shows that every binary polytope in dimension $m$ is a Minkowski summand of the Newton polytope of the unpowered base at $b=1$. In other words, adding some lattice polytope to it gives that same fixed Newton polytope.
- For the encoded SAT family in [005](../005-weighted-counts/README.md), Corollary 1.2 and Proposition 7.1 give equivalent forms of $\mathsf P=\mathsf{NP}$. The first asks for efficient monotone denominators. The second asks for exact monotone computation of a scaled support difference.

The large degrees allowed here are consistent with the [006 lower bound](../006-depth-and-degree/README.md). A common numerator of small circuit size does not settle the cost of the denominator.

## What is verified

Lean proves the local penalties in Section 3, the AND calculation in Section 5, and the strict degree inequality and conditional prime-divisor argument in Section 6. The staged reader, uniform error estimates, polynomial construction, application to coprimality and the consequences in Section 7 rely on written arguments.

The exact-rational checks include 44,574 shifted searches, 77,130 full or partial two-bit runs and 192 evaluations of the majority polynomial. They also test ties, a repeated majority-of-three variant, an example of clearing two factors and perturbations that can fail without the stated hypotheses. They do not build the universal circuit.

## Reproduce the checks

Run these commands from this study directory. The Python checks use only the standard library and were tested with Python 3.10.12. Leave assertions enabled. Use [elan](https://github.com/leanprover/elan) for Lean, GNU Make and a TeX Live installation with pdfLaTeX and Latin Modern for the paper.

~~~sh
make check
make deps
make proof
make pdf
~~~

The first command compares the output of [verify.py](code/verify.py) with [expected.txt](code/expected.txt). The [Lean guide](lean/README.md) maps each checked declaration to the paper. The PDF builds from [paper.tex](paper.tex).
