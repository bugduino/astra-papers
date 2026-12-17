# Fixed-parameter bounds for hazard-free Boolean circuits

**William Bergamo** · Independent Researcher

Research draft · 15 December 2026 · Lean supplement added 16 December 2026 · [My contribution](#my-contribution)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Full Lean proofs of Theorems 1 and 2](lean/README.md) · [Python checks](code/check_hazards.py) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## What happens when some inputs are unknown?

The expression `x OR (NOT x)` always gives 1 on a bit. If `x` is unknown, both inputs to the OR gate are unknown and the gate cannot tell that the answer must be 1. This is a **hazard** in the three-valued circuit model. A constant 1 circuit would give the correct stable answer.

For a general circuit, suppose that at most $k$ of its $n$ inputs are unstable. Their locations are unknown to the designer. We want a single circuit that gives the correct stable answer whenever all ways of filling those inputs agree. If the completions disagree, the circuit should leave the answer unknown.

In [Section 7 of their 2019 paper](https://doi.org/10.1145/3320123), Ikenmeyer and coauthors asked whether the cost could be bounded by a function of $k$ times a polynomial in the number of inputs and the original circuit size, **with a polynomial exponent independent of $k$**.

## What the paper shows

I give an affirmative answer with two constructions. Write $s$ for the original size, with shared gates counted once.

| Result | Size bound | Evidence |
| --- | --- | --- |
| Theorem 2, using overlapping sets of positions | $C(k)(s+1)(n+1)^2$ for an explicit function $C$ | Written proof and [Lean proof](lean/HazardFPT.lean) |
| Theorem 1, using a compressed coloring | $2^{O(k)}(n+1)^{O(1)}(s+1)$ | [Lean proof of the size and time bounds](lean/Construction.lean#L25) |

The paper gives a construction taking $2^{O(k)}(n+s+1)^{O(1)}$ time. In particular, if $k$ grows like $\log n$, the overhead stays polynomial. The earlier general guarantee grew like $(\mathrm e n/k)^{2k}$, which gives a much larger bound in this regime. This is an asymptotic improvement. The constants in the constructive proof are large.

**Why it works.** Consider two partial inputs forcing opposite answers. Guessing values for missing bits lets the original circuit locate a disagreement, but it may pick a bit that was missing. Parity checks move such a disagreement to stable positions. If a missing position is still unprotected, protect it and retry with a smaller budget. The main saving comes from reusing the same subcircuit for many different ways of reaching that point.

In the [Lean supplement](lean/README.md), I give one program that takes the circuit, $n$ and $k$. It builds the tables it needs, then writes the output gates. The time bound includes loading the input and traversing the output on a pointer machine. [The statement guide](lean/STATEMENTS.md) and Appendix A explain the model and the differences in padding and block sizes between the written and formal constructions.

The bounds concern circuits with shared gates. Formulas must copy reused subcircuits. The paper makes no claim to a similar improvement for formulas or to matching the earlier depth guarantee.

## Reproduce the results

Run from this directory. The checked-in PDF can be read without installing any tools.

| Command | Requirements and outcome |
| --- | --- |
| `make check` | Python 3.10+ and Make. Checks three-valued outputs against all completions and compares the run with [expected.txt](code/expected.txt). |
| `make deps` | Git, curl, Make and [elan](https://github.com/leanprover/elan). Fetches pinned Lean dependencies and the relevant mathlib cache. |
| `make proof` | Lean 4.19.0 with Lake after `make deps`. Checks both theorems, the machine time bound and the axiom dependencies of each theorem. |
| `make pdf` | Make and pdfLaTeX with the packages listed in [paper.tex](paper.tex). Builds twice to resolve cross-references. |
| `make clean` | Removes the local `.build/` directory and keeps the PDF and Lean packages. |

The Python program compares the construction with a truth-table oracle on every Boolean function of one through three variables, then samples 64 four-variable functions. For each it tests CNF and DNF and all budgets from 1 to the input length. It uses explicit colorings and a parity bisection test, and checks the interpolation step separately on 300 trials. It is a test harness. It does not implement the full asymptotically efficient compiler.

## My contribution

I guided this investigation through a series of prompts and changed direction when an approach stalled. I asked for a closer comparison with the question in Section 7 of the 2019 paper. The key distinction is whether the exponent of $n$ stays fixed as $k$ grows.

OpenAI Astra (`gpt-6.3-astra` in Codex) developed the constructions, searched the literature and drafted the paper, Lean proof and tests. I've collected the closest earlier bounds in the [literature notes](PRIOR-WORK.md).

## Citation

William Bergamo. *Fixed-parameter bounds for hazard-free Boolean circuits*. Astra Papers, study 002. Research draft, 15 December 2026.

[BibTeX](CITATION.bib) · [All studies](../../README.md)
