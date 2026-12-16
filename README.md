# Astra Papers

**William Bergamo** · Independent Researcher

This is my collection of research drafts in mathematics and theoretical computer science. I worked on these problems with OpenAI Astra. Each study includes a short explanation, a paper and code you can run to check the results.

I believe these results are new based on the literature I've found so far. I'm not a specialist in either field, so I'd especially appreciate pointers to earlier proofs.

## Research drafts

| Study | Main result | Materials |
| --- | --- | --- |
| 001 · 15 December 2026 | [Optimal storage and index coding on odd folded cubes](papers/001-folded-cubes/README.md) | [PDF](papers/001-folded-cubes/paper.pdf) · [LaTeX](papers/001-folded-cubes/paper.tex) · [Lean](papers/001-folded-cubes/lean/README.md) · [Python](papers/001-folded-cubes/code/verify.py) · [BibTeX](papers/001-folded-cubes/CITATION.bib) |
| 002 · 15 December 2026 | [Fixed-parameter bounds for hazard-free Boolean circuits](papers/002-hazard-free-circuits/README.md) | [PDF](papers/002-hazard-free-circuits/paper.pdf) · [LaTeX](papers/002-hazard-free-circuits/paper.tex) · [Lean](papers/002-hazard-free-circuits/lean/README.md) · [Python](papers/002-hazard-free-circuits/code/check_hazards.py) · [BibTeX](papers/002-hazard-free-circuits/CITATION.bib) |
| 003 · 15 December 2026 | [Comparing linear extension counts at height two](papers/003-linear-extensions/README.md) | [PDF](papers/003-linear-extensions/paper.pdf) · [LaTeX](papers/003-linear-extensions/paper.tex) · [Lean](papers/003-linear-extensions/lean/README.md) · [Python](papers/003-linear-extensions/code/reduction.py) · [Checks](papers/003-linear-extensions/code/verify.py) · [BibTeX](papers/003-linear-extensions/CITATION.bib) |
| 004 · 16 December 2026 | [The leading constant for explicit affine witness isolation](papers/004-witness-isolation/README.md) | [PDF](papers/004-witness-isolation/paper.pdf) · [LaTeX](papers/004-witness-isolation/paper.tex) · [Lean](papers/004-witness-isolation/lean/README.md) · [Python](papers/004-witness-isolation/code/verify.py) · [BibTeX](papers/004-witness-isolation/CITATION.bib) |

**How much information can 64 devices store?** Suppose each device holds one bit. If it loses that bit, it must recover it by reading seven particular neighbors. On the folded 7-cube, researchers already knew how to store 36 independent bits this way. The first paper shows that 36 is the maximum, even with arbitrary recovery rules. The same proof gives a formula for the entire family of odd folded cubes.

**When can a circuit give a definite answer with unknown inputs?** A bit OR its opposite is always 1. Yet a circuit evaluating that expression gate by gate can return “unknown” when the bit is missing. The second paper shows how to prevent failures like this without knowing which inputs will be missing. Even if the number of missing bits grows logarithmically with the input length, the circuit needs only polynomial overhead.

**Can moving one prerequisite change the number of schedules?** A new task has to precede either task B or task C. Do both choices allow the same number of valid schedules? The third paper shows how to turn any equality test between counts of efficiently checkable solutions into one such comparison. A related result classifies the difficulty of testing whether B precedes C in exactly half of all valid schedules.

**Can parity checks leave exactly one answer?** Consider a puzzle with $n$ bits whose solutions form a nonempty affine space. A procedure can read the entire circuit that checks answers before it chooses the parity checks. The fourth paper shows that even a success guarantee of $1.01/n$ on all sufficiently large puzzles would give polynomial-size circuits for every problem in NP. The implication holds for any fixed $C>1$ in place of $1.01$, provided the procedure uses polynomial-size circuits and outputs explicit equations.

## What's been checked

| Study | Evidence included here |
| --- | --- |
| [001 · Folded cubes](papers/001-folded-cubes/lean/README.md) | Lean proofs of the bounds and the constructions that attain them for binary blocks. The Python examples go up to 4,096 devices. |
| [002 · Hazard-free circuits](papers/002-hazard-free-circuits/lean/README.md) | Lean proofs of both size bounds and the time it takes one fixed program to construct the circuit on a pointer machine. |
| [003 · Linear extensions](papers/003-linear-extensions/lean/README.md) | Lean proofs of membership, polynomial-time hardness and the graph restrictions for the four comparisons. I also formalized the version with two explicit order matrices of the same size. |
| [004 · Witness isolation](papers/004-witness-isolation/lean/README.md) | Lean proof of the conditional implication, from explicit circuit descriptions to polynomial-size decision circuits. The [statement guide](papers/004-witness-isolation/lean/STATEMENTS.md) explains the model and quantifiers. |

## My role

I set the direction for each study. I wrote and refined the prompts, followed the arguments as they developed and steered the work in a different direction when it began to repeat. I also asked for broader literature searches to check which results were already known.

I used OpenAI Astra (`gpt-6.3-astra`) in Codex to develop the arguments, search the literature, draft the papers and write the code and Lean proofs.

## Feedback and citation

These drafts haven't been peer reviewed. If you spot a mistake or know of related work, please [open an issue](https://github.com/bugduino/astra-papers/issues).

The literature notes for [001](papers/001-folded-cubes/PRIOR-WORK.md), [002](papers/002-hazard-free-circuits/PRIOR-WORK.md), [003](papers/003-linear-extensions/PRIOR-WORK.md) and [004](papers/004-witness-isolation/PRIOR-WORK.md) explain what I believe each paper adds to the existing results.

Please cite the individual study using its BibTeX entry. The repository also includes [citation metadata](CITATION.cff).
