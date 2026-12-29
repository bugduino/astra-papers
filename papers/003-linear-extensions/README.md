# Comparing linear extension counts at height two

**William Bergamo** · Independent Researcher

Research draft · 15 December 2026 · [My contribution](#my-contribution)

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.linear-extension-counts-height-two) · [DOI](https://doi.org/10.83249/52jf-qy22) · [Hexagon v1](https://hexagonmath.org/2612.11207v1) · [LaTeX](paper.tex) · [Full Lean proof of the main theorem](lean/README.md) · [Construction](code/reduction.py) · [Checks](code/verify.py) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## Can moving one prerequisite change the number of schedules?

Imagine a project where some tasks must come before others. A schedule is a list of all the tasks, one at a time, respecting those requirements. Mathematicians call such a list a **linear extension** of a partially ordered set, or poset.

Suppose task A must precede B and task C is independent. Add a new task D with just one requirement.

| Requirement for D | Valid schedules |
| --- | ---: |
| D must precede B | 8 |
| D must precede C | 6 |

In the first case B must come last among A, B and D, which happens in a third of the 24 orders. In the second case there are two independent pairs, each with a required order.

What if we only want to know whether the two totals are **equal**? We might hope to avoid most of the work of counting. This study shows that even this yes-or-no question can encode an arbitrary comparison for equality between two counts of efficiently checkable solutions.

## Main result

The [conjecture in Section 12.4 of Chan and Pak’s survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf#page=36) concerns deciding whether two posets have the same number of linear extensions. The paper gives a direct reduction to a single comparison. It also works when no chain has more than two elements and the two inputs differ only in where one new prerequisite is attached.

| Decision problem | Equality | Strictly greater |
| --- | --- | --- |
| Compare the numbers of schedules | $\mathsf{C}_{=}\mathsf P$-complete | $\mathsf{PP}$-complete |
| Compare the chance that one specified terminal task precedes another in a uniformly random valid schedule with $1/2$ | $\mathsf{C}_{=}\mathsf P$-complete | $\mathsf{PP}$-complete |

Both results use polynomial-time many-one reductions. They hold for connected orders with degrees bounded by 82, and by four on the lower level. The second question uses just one order, before adding the new prerequisite.

**How the proof works.** Assign each task a random value and sort the tasks. For a pair of tasks, which comes first can represent a bit. The proof arranges overlapping groups of these pairs so that an endpoint comparison cancels invalid assignments. All valid assignments contribute the same magnitude, and a designated bit decides the sign. This preserves even an exact tie.

The theorem concerns exact comparisons. It gives no promise about how far the probability is from one half in a non-tie. The [literature notes](PRIOR-WORK.md) explain the distinction between counting and comparing.

## Formal results

I formalized the four comparisons and the version that takes two order matrices of the same size. The [main theorem](lean/Completeness.lean) proves both membership and polynomial-time many-one hardness using fixed binary machines. The [statement guide](lean/STATEMENTS.md) explains the input formats, graph restrictions and clocks. The [proof guide](lean/README.md) traces the construction from the source machines to the two outputs.

## Reproduce the checks

From the study directory, run the following commands as needed.

| Command | Requirements and outcome |
| --- | --- |
| `make check` | Make and Python 3.10+ using only the standard library. Runs the checks and compares all results with [expected.txt](code/expected.txt). |
| `make deps` | Git, curl, Make and [elan](https://github.com/leanprover/elan). Fetches pinned dependencies for Lean. |
| `make proof` | Lean 4.19.0 with Lake after `make deps`. Builds the proofs, checks the axioms and runs the Lean examples. |
| `make pdf` | Make and pdfLaTeX with the packages listed in [paper.tex](paper.tex). Builds twice to resolve cross-references. |
| `make clean` | Removes the local `.build/` directory and keeps the PDF. |

The tests check the local identities, evaluate small signed examples, and count extensions exactly on two 59-element orders and their 60-element variants. The counter uses an exponential table indexed by subsets of the upper level. Its size is practical for the 20 upper elements in the examples. The construction itself uses only polynomial time.

To generate the first example in Section 7, run this from `code/` with Python.

```python
from reduction import build, normalize

lists, sign = normalize([(-1,)], sign=1)
order = build(lists, sign)
print(order.n_upper, len(order.lower()))  # 20 39
print(order.endpoints)
print(order.lower(0)[-1], order.lower(1)[-1])
```

A positive integer denotes a variable and a negative one its negation. Each list must have exactly one true literal. `normalize` handles list lengths one through four and bounds the occurrence count by making copies. Each tuple returned by `lower` describes a distinct lower vertex by its upper neighbors. Upper vertices are numbered from zero. The two optional arguments 0 and 1 choose the attachment point of the extra leaf.

## My contribution

I wrote and refined the prompts for this investigation and redirected the work when it started to repeat. I asked for a broader search of earlier results, particularly on the difference between computing a count and deciding whether two counts agree.

I used OpenAI Astra (`gpt-6.3-astra`) in Codex to develop the reduction, search the literature, draft the paper and write the Lean proofs and Python examples.

## Citation

William Bergamo. *Comparing linear extension counts at height two*. Astra Papers, study 003. Research draft, 15 December 2026.

[BibTeX](CITATION.bib) · [All studies](../../README.md)
