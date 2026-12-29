# Fixed-parameter bounds for hazard-free Boolean circuits

**William Bergamo** · Independent Researcher

Research draft · 15 December 2026 · Revised 23 December 2026 · Not peer reviewed · [My contribution](#my-contribution)

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.hazard-free-boolean-circuits) · [DOI](https://doi.org/10.83249/mxrw-tz75) · [Hexagon v1](https://hexagonmath.org/2612.11204v1) · [LaTeX](paper.tex) · [Full Lean proofs and scope](lean/README.md) · [Python checks](code/check_hazards.py) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## What happens when some inputs are unknown?

Try setting the first bit of `(x1 OR NOT x1) AND x2` to unknown and the second to 1. Both ways to fill the first bit give 1. The OR gate sees two unknowns, so the circuit gives an unknown answer. This is a **hazard**. In this example I can fix it by keeping just the wire for the second bit.

For a general circuit, suppose that at most $k$ of its $n$ inputs are unstable. Their locations are unknown to the designer. We want a single circuit that gives the correct stable answer whenever all ways of filling those inputs agree. If the completions disagree, the circuit should leave the answer unknown.

In [Section 7 of their 2019 paper](https://doi.org/10.1145/3320123), Ikenmeyer and coauthors asked whether the cost could be bounded by a function of $k$ times a polynomial in the number of inputs and the original circuit size, **with a polynomial exponent independent of $k$**.

## What the paper shows

I give an affirmative answer with two constructions. Write $s$ for the original size, with shared gates counted once.

| Result | Size bound | Evidence |
| --- | --- | --- |
| Theorem 2, using overlapping sets of positions | $C(k)(s+1)(n+1)^2$ for an explicit function $C$ | Written proof and [Lean proof](lean/HazardFPT.lean) |
| Theorem 1, using a compressed coloring | $2^{O(k)}(n+1)^{O(1)}(s+1)$ | [Lean proof of size and bit complexity](lean/StackTable.lean#L116) |

Theorem 1 gives deterministic construction time $2^{O(k)}(n+s+1)^{O(1)}$. If the input circuit has polynomial size, both size and construction time stay polynomial for $k=O(\log n)$. The constants in the proof are large.

## How can one circuit handle all the placements?

1. **Try a completion.** Compare $(\ast,1)$, which forces 1, with $(1,0)$, which forces 0. Fill the star with 0. The completed words disagree at the first bit, but reading that bit on the original input would give an unknown.
2. **Use parity.** Both completions have odd parity. Deleting their different first bits leaves opposite parities on known bits. Here the second wire suffices. Section 3 makes the argument work for a whole group of positions.
3. **Reuse a circuit.** If the star has no protected group yet, give it one and reduce its owner's remaining allowance. The next circuit works for all words satisfying the new conditions. It can forget the old reports. On [page 5](paper.pdf#page=5), two different reports use the same output wire.
4. **Count states.** For a fixed initial partition we keep two counters and one coloring per block. Each of $O(1+k/b)$ blocks offers $2^{O(b)}$ choices, for $b$ of order $1+\log\log(2n)$. This gives at most $(k+1)^2 2^{O(b+k)}$ states. [Section 7](paper.pdf#page=9) counts the gates added per state, including the $2^{2k}$ possible joint parity reports in the written construction.

## How does this compare with Ren?

[Jiachen Ren, Theorem 1 and Sections 5–6](https://doi.org/10.5281/zenodo.25390094) treats the same unknown positions with a shared circuit. His upper bounds for size and deterministic construction time have parameter factor $2^{O(k\log(k+2))}$. On page 8 he asks about $2^{O(k)}$. Theorem 1 here gives that dependence for both resources.

For example, at $k=\lceil\log_2 n\rceil$ and polynomial source size, his estimate gives $n^{O(\log\log n)}$ and ours gives $n^{O(1)}$. This comparison does not imply a lower bound for his algorithm. [Section 8](paper.pdf#page=11) and the [literature notes](PRIOR-WORK.md) explain where the factors come from.

## What Lean checks

The [main Lean statement](lean/StackTable.lean#L116) fixes one machine before it sees the number of inputs, the budget or the circuit. It returns the whole new circuit as bits. It proves the size and deterministic time bounds and checks the output for both forced values on every permitted input.

Why count individual bits? An address may get longer as the circuit grows. In [Appendix B](paper.pdf#page=14) a finite controller reads only the top symbols of eight binary stacks. Lean checks the scans, copies and complete input and output, including the cost of following a shared address several times. The simulation has at most cubic overhead in the [pointer-machine bound](lean/Construction.lean#L25). This preserves the single-exponential dependence on $k$.

The [proof guide](lean/README.md) and [statement guide](lean/STATEMENTS.md) describe both time models and the padding used in the formal construction. The proof establishes the existence of the compiler and its bounds. The small execution tests cover individual machine programs. I make no claim about practical performance.

The bounds concern circuits with shared gates. Formulas must copy reused subcircuits. The paper makes no claim to a similar improvement for formulas or to matching the earlier depth guarantee.

## Reproduce the results

Run from this directory. The checked-in PDF can be read without installing any tools.

| Command | Requirements and outcome |
| --- | --- |
| `make check` | Python 3.10+ and Make. Checks three-valued outputs against all completions and compares the run with [expected.txt](code/expected.txt). |
| `make deps` | Git, curl, Make and [elan](https://github.com/leanprover/elan). Fetches pinned Lean dependencies and the relevant mathlib cache. |
| `make proof` | Lean 4.19.0 with Lake after `make deps`. Checks both theorems, the pointer and bit time bounds and axiom dependencies. Also runs [12 machine examples](code/CheckBits.lean). |
| `make pdf` | Make and pdfLaTeX with the packages listed in [paper.tex](paper.tex). Builds twice to resolve cross-references. |
| `make clean` | Removes the local `.build/` directory and keeps the PDF and Lean packages. |

The Python program compares the construction with a truth-table oracle on every Boolean function of one through three variables, then samples 64 four-variable functions. For each it tests CNF and DNF and all budgets from 1 to the input length. It uses explicit colorings and a parity bisection test, and checks the interpolation step separately on 300 trials. It is a test harness. It does not implement the full asymptotically efficient compiler.

## My contribution

I guided this investigation through a series of prompts and changed direction when an approach stalled. I asked for a closer comparison with the question in Section 7 of the 2019 paper and for the construction time to be checked down to individual bit operations. The key distinction is whether the exponent of $n$ stays fixed as $k$ grows.

OpenAI Astra (`gpt-6.3-astra` in Codex) developed the constructions, searched the literature and drafted the paper, Lean proof and tests. I've collected the closest related bounds in the [literature notes](PRIOR-WORK.md).

## Citation

William Bergamo. *Fixed-parameter bounds for hazard-free Boolean circuits*. Astra Papers, study 002. Research draft, 15 December 2026, revised 23 December 2026.

[BibTeX](CITATION.bib) · [All studies](https://github.com/bugduino/astra-papers)
