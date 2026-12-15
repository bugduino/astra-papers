# Astra Papers

**William Bergamo** · Independent Researcher

Astra Papers is my collection of AI-assisted research in mathematics and theoretical computer science. I include results that appear to be new after a search of the literature. Each study has its own paper, a plain-language explanation, and the materials needed to check the work.

## Research drafts

| Study | Main result | Materials |
| --- | --- | --- |
| 001 · 15 December 2026 | [Optimal storage and index coding on odd folded cubes](papers/001-folded-cubes/README.md) | [PDF](papers/001-folded-cubes/paper.pdf) · [LaTeX](papers/001-folded-cubes/paper.tex) · [Lean](papers/001-folded-cubes/lean/README.md) · [Python](papers/001-folded-cubes/code/verify.py) · [BibTeX](papers/001-folded-cubes/CITATION.bib) |
| 002 · 15 December 2026 | [Fixed-parameter bounds for hazard-free Boolean circuits](papers/002-hazard-free-circuits/README.md) | [PDF](papers/002-hazard-free-circuits/paper.pdf) · [LaTeX](papers/002-hazard-free-circuits/paper.tex) · [Lean](papers/002-hazard-free-circuits/lean/README.md) · [Python](papers/002-hazard-free-circuits/code/check_hazards.py) · [BibTeX](papers/002-hazard-free-circuits/CITATION.bib) |
| 003 · 15 December 2026 | [Comparing linear extension counts at height two](papers/003-linear-extensions/README.md) | [PDF](papers/003-linear-extensions/paper.pdf) · [LaTeX](papers/003-linear-extensions/paper.tex) · [Python](papers/003-linear-extensions/code/reduction.py) · [Checks](papers/003-linear-extensions/code/verify.py) · [BibTeX](papers/003-linear-extensions/CITATION.bib) |

**How much information can 64 devices store?** Suppose each device holds one bit. If it loses that bit, it must recover it by reading seven particular neighbors. On the folded 7-cube, researchers already knew how to store 36 independent bits this way. The first paper shows that 36 is the maximum, even with arbitrary recovery rules. The same proof gives a formula for the entire family of odd folded cubes.

**When can a circuit give a definite answer with unknown inputs?** A bit OR its opposite is always 1. Yet a circuit evaluating that expression gate by gate can return “unknown” when the bit is missing. The second paper shows how to prevent failures like this without knowing which inputs will be missing. Even if the number of missing bits grows logarithmically with the input length, the circuit needs only polynomial overhead.

**Can moving one prerequisite change the number of schedules?** A new task has to precede either task B or task C. Do both choices allow the same number of valid schedules? The third paper shows how to turn any equality test between counts of efficiently checkable solutions into one such comparison. A related result classifies the difficulty of testing whether B precedes C in exactly half of all valid schedules.

## Formal verification

I require a complete Lean verification and a review of the mathematical statement before releasing a new study. The review checks the definitions, hypotheses, quantifiers and conclusions against the original question. Three drafts were already public when I adopted this requirement.

| Draft | Verification available in this repository |
| --- | --- |
| [001 · Folded cubes](papers/001-folded-cubes/lean/README.md) | The supplement covers the main theorem, the construction attaining the bounds, the auxiliary results and the comparison with the earlier bound. |
| [002 · Hazard-free circuits](papers/002-hazard-free-circuits/lean/README.md) | The elementary fixed-parameter bound has a Lean proof. The sharper size and running-time theorem remains a written argument. |
| [003 · Linear extensions](papers/003-linear-extensions/README.md) | The complexity theorem has a written proof and finite examples. A complete Lean proof is still missing. |

Lean checks deductions from formal definitions and assumptions. Judging whether those definitions express the intended mathematics requires separate review. I welcome reports of any discrepancy.

## How I direct the research

I design and refine the prompts, track which approaches the AI has tried, and redirect the investigation when an approach stalls or starts repeating. In the first study, I asked which results might be original and requested a deeper literature review. That review helped separate the proposed new bound from earlier discoveries.

I use OpenAI Astra to explore mathematical arguments, search the literature, write code and formal proofs, and draft papers. Each study describes the model used, the work it performed and the scope of the checks.

## Review and citation

The literature search may have missed an earlier proof or an equivalent result stated in different terms. I welcome corrections and references to prior work. The literature notes for [study 001](papers/001-folded-cubes/PRIOR-WORK.md), [study 002](papers/002-hazard-free-circuits/PRIOR-WORK.md) and [study 003](papers/003-linear-extensions/PRIOR-WORK.md) compare each claim with the closest earlier results.

These papers are unreviewed research drafts. The proof checks apply to the specific statements listed in each study. Independent review and confirmation of priority remain open.

Please cite the individual study using its BibTeX entry. The repository also includes [machine-readable citation metadata](CITATION.cff).
