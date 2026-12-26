# Astra Papers

**William Bergamo** · Independent Researcher

This is my collection of research drafts in mathematics and theoretical computer science. I worked on these problems with OpenAI Astra. Each study includes a short explanation, a paper and code you can run to check the results.

Each paper builds on earlier results. I describe what I believe is new in the literature notes for each study. I'm not a specialist in either field, so I'd especially appreciate pointers to earlier proofs or stronger results.

## Studies

| Study | Main result | Materials |
| --- | --- | --- |
| 001 · 15 December 2026 | [Optimal storage and index coding on odd folded cubes](papers/001-folded-cubes/README.md) | [PDF](papers/001-folded-cubes/paper.pdf) · [LaTeX](papers/001-folded-cubes/paper.tex) · [Full Lean proof](papers/001-folded-cubes/lean/README.md) · [Python](papers/001-folded-cubes/code/verify.py) · [BibTeX](papers/001-folded-cubes/CITATION.bib) |
| 002 · 15 December 2026 | [Fixed-parameter bounds for hazard-free Boolean circuits](papers/002-hazard-free-circuits/README.md) | [PDF](papers/002-hazard-free-circuits/paper.pdf) · [LaTeX](papers/002-hazard-free-circuits/paper.tex) · [Full Lean proof](papers/002-hazard-free-circuits/lean/README.md) · [Python](papers/002-hazard-free-circuits/code/check_hazards.py) · [BibTeX](papers/002-hazard-free-circuits/CITATION.bib) |
| 003 · 15 December 2026 | [Comparing linear extension counts at height two](papers/003-linear-extensions/README.md) | [PDF](papers/003-linear-extensions/paper.pdf) · [LaTeX](papers/003-linear-extensions/paper.tex) · [Full Lean proof](papers/003-linear-extensions/lean/README.md) · [Python](papers/003-linear-extensions/code/reduction.py) · [Checks](papers/003-linear-extensions/code/verify.py) · [BibTeX](papers/003-linear-extensions/CITATION.bib) |
| 004 · 16 December 2026 | [The leading constant for explicit affine witness isolation](papers/004-witness-isolation/README.md) | [PDF](papers/004-witness-isolation/paper.pdf) · [LaTeX](papers/004-witness-isolation/paper.tex) · [Full Lean proof](papers/004-witness-isolation/lean/README.md) · [Python](papers/004-witness-isolation/code/verify.py) · [BibTeX](papers/004-witness-isolation/CITATION.bib) |
| 005 · 17 December 2026 | [Weighted counting with positive circuits and a common numerator](papers/005-weighted-counts/README.md) | [PDF](papers/005-weighted-counts/paper.pdf) · [LaTeX](papers/005-weighted-counts/paper.tex) · [Partial Lean verification](papers/005-weighted-counts/lean/README.md) · [Face checks](papers/005-weighted-counts/code/verify.py) · [Numerator checks](papers/005-weighted-counts/code/verify_common.py) · [BibTeX](papers/005-weighted-counts/CITATION.bib) |
| 006 · 17 December 2026 | [Depth and degree at any finite factor](papers/006-depth-and-degree/README.md) | [PDF](papers/006-depth-and-degree/paper.pdf) · [LaTeX](papers/006-depth-and-degree/paper.tex) · [Partial Lean verification](papers/006-depth-and-degree/lean/README.md) · [Python](papers/006-depth-and-degree/code/verify.py) · [BibTeX](papers/006-depth-and-degree/CITATION.bib) |
| 008 · 18 December 2026 | [Counting additions and comparisons at any finite factor](papers/008-additions-and-comparisons/README.md) | [PDF](papers/008-additions-and-comparisons/paper.pdf) · [LaTeX](papers/008-additions-and-comparisons/paper.tex) · [Full Lean proof](papers/008-additions-and-comparisons/lean/README.md) · [Python](papers/008-additions-and-comparisons/code/verify.py) · [BibTeX](papers/008-additions-and-comparisons/CITATION.bib) |
| 009 · 20 December 2026 | [Counting additions when the largest share is fixed](papers/009-one-share/README.md) | [PDF](papers/009-one-share/paper.pdf) · [LaTeX](papers/009-one-share/paper.tex) · [Full Lean proof](papers/009-one-share/lean/README.md) · [Python](papers/009-one-share/code/verify.py) · [BibTeX](papers/009-one-share/CITATION.bib) |
| 010 · 21 December 2026 | [Counting additions at random finite prices](papers/010-finite-prices/README.md) | [PDF](papers/010-finite-prices/paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.counting-additions-at-random-finite-prices) · [DOI 10.83249/ydkp-j919](https://doi.org/10.83249/ydkp-j919) · [Hexagon v1](https://hexagonmath.org/2612.08422v1) · [LaTeX](papers/010-finite-prices/paper.tex) · [Full Lean proof](papers/010-finite-prices/lean/README.md) · [Python](papers/010-finite-prices/code/verify.py) · [BibTeX](papers/010-finite-prices/CITATION.bib) |
| 011 · 26 December 2026 (v2) | [Code tensors after contraction](papers/011-code-tensors/README.md) | [PDF](papers/011-code-tensors/paper.pdf) · [LaTeX](papers/011-code-tensors/paper.tex) · [Partial Lean verification](papers/011-code-tensors/lean/README.md) · [Python](papers/011-code-tensors/code/check_paper.py) · [Extension checks](papers/011-code-tensors/code/check_extension.py) · [BibTeX](papers/011-code-tensors/CITATION.bib) |
| 012 · 26 December 2026 | [Two gate counts for weighted SAT](papers/012-weighted-sat/README.md) | [PDF](papers/012-weighted-sat/paper.pdf) · [LaTeX](papers/012-weighted-sat/paper.tex) · [Partial Lean verification](papers/012-weighted-sat/lean/README.md) · [Python](papers/012-weighted-sat/code/verify.py) · [BibTeX](papers/012-weighted-sat/CITATION.bib) |

**How much information can 64 devices store?** Suppose each device holds one bit. If it loses that bit, it must recover it by reading seven particular neighbors. On the folded 7-cube, researchers already knew how to store 36 independent bits this way. The first paper shows that 36 is the maximum, even with arbitrary recovery rules. The same proof gives a formula for the entire family of odd folded cubes.

**When can a circuit give a definite answer with unknown inputs?** A bit OR its opposite is always 1. Yet a circuit evaluating that expression gate by gate can return “unknown” when the bit is missing. The second paper shows how to prevent failures like this without knowing which inputs will be missing. Even if the number of missing bits grows logarithmically with the input length, the circuit needs only polynomial overhead.

**Can moving one prerequisite change the number of schedules?** A new task has to precede either task B or task C. Do both choices allow the same number of valid schedules? The third paper shows how to turn any equality test between counts of efficiently checkable solutions into one such comparison. A related result classifies the difficulty of testing whether B precedes C in exactly half of all valid schedules.

**Can parity checks leave exactly one answer?** Consider a puzzle with $n$ bits whose solutions form a nonempty affine space. A procedure can read the entire circuit that checks answers before it chooses the parity checks. The fourth paper shows that even a success guarantee of $1.01/n$ on all sufficiently large puzzles would give polynomial-size circuits for every problem in NP. The implication holds for any fixed $C>1$ in place of $1.01$, provided the procedure uses polynomial-size circuits and outputs explicit equations.

## How the weighted counting papers fit together

Suppose two solutions have weights 8 and 8. Now change the second weight to 1. The best solution still has weight 8, but the sum drops from 16 to 9. What information does a circuit need to keep about solutions that nearly tie?

**[005 · Weighted counting with positive circuits and a common numerator](papers/005-weighted-counts/README.md)** gives a two-way conversion between a digital calculation and a circuit for arbitrary positive prices. The paper gives two proofs of the forward direction. The second lets me choose the base of the numerator before I know the witness set. A power of this base works for all families with zero coordinate minima. Each family can require a different, potentially large denominator.

**[006 · Depth and degree at any finite factor](papers/006-depth-and-degree/README.md)** gives independent lower bounds. Even a loose approximation can require linear binary depth. For the family constructed here a small monotone numerator circuit forces very large degree, which the construction in 005 allows.

**[008 · Counting additions and comparisons at any finite factor](papers/008-additions-and-comparisons/README.md)** asks how many additions are unavoidable when multiplication and division are free. The paper gives a power above linear on a family of checked tables and a separate bound for satisfied formulas paired with their assignments. The same bounds count scalar comparisons when signed affine operations are free. [Corollary 8.1](papers/008-additions-and-comparisons/paper.pdf#page=15) applies them to minimum gates with unrestricted subtraction. The [literature notes](papers/008-additions-and-comparisons/PRIOR-WORK.md#minimum-gates-and-problem-6) explain what this adds to earlier work on Problem 6 of Jukna, Seiwert and Sergeev.

**[009 · Counting additions when the largest share is fixed](papers/009-one-share/README.md)** asks how much of the result survives if I only check the circuit when the largest term contributes one exact fraction of the total. Even when that fraction is exponentially small, the same superlinear addition bound holds for the formulas from 008. A general test explains which ties for first place matter.

**[010 · Counting additions at random finite prices](papers/010-finite-prices/README.md)** lets the circuit decide which tests it gets right. I choose a distribution of finite prices before I see the circuit. Even if it can fail on almost every input, there are limits on how often it can succeed with few additions. The paper improves the exponent for the SAT family in 008 and saves one logarithmic factor on a revised table family.

**[012 · Two gate counts for weighted SAT](papers/012-weighted-sat/README.md)** asks what happens if additions are free. The circuit still needs many multiplications and divisions. Counting additions with the other operations free gives the same global lower bound, at every power below $13/9$. The second theorem bounds the chance of success on one random input, with separate conditions on the two counts.

These six papers are research preprints. Studies 005, 006 and 012 have partial Lean verification. Study 008 includes Lean proofs of both main bounds and the minimum-gate corollary. Study 009 includes Lean proofs of all its numbered results. Study 010 includes Lean proofs of the finite-price and all-price bounds, the uniform constructions and their polynomial running time in a binary stack model. The complexity equivalences leave P versus NP open. I combined the earlier 005 and 007 drafts into Study 005. The [version history](papers/007-common-numerator/README.md) maps the old statements to the merged paper.

## Code tensors and arithmetic circuits

**[011 · Code tensors after contraction](papers/011-code-tensors/README.md)** starts with a code in which any half of the letters determine the whole word. I give some positions weights and sum them out. How closely can arithmetic circuits reproduce the remaining array? In version 2 I allow one larger circuit, a long list of smaller ones and a separate low-rank matrix for every split of the remaining positions. Within the bounds in Theorem 1.3, the overlap stays small even when large terms cancel.

## What's been checked

Studies 001–004 and 008–010 have **full Lean proofs of their main results**. Studies 005, 006, 011 and 012 have **partial Lean verification** of the steps listed below. Each proof guide gives the precise statements and assumptions. The Python checks test finite examples.

| Study | Evidence included here |
| --- | --- |
| [001 · Folded cubes](papers/001-folded-cubes/README.md) | [Full Lean proof](papers/001-folded-cubes/lean/README.md) of the storage and broadcast bounds for every finite alphabet of size at least two, with matching constructions for binary blocks. The Python examples go up to 4,096 devices. |
| [002 · Hazard-free circuits](papers/002-hazard-free-circuits/README.md) | [Full Lean proof](papers/002-hazard-free-circuits/lean/README.md) of both circuit size bounds and deterministic construction time, including the [finite controller and eight binary stacks](papers/002-hazard-free-circuits/lean/StackTable.lean#L116) that read the input and write the complete output. |
| [003 · Linear extensions](papers/003-linear-extensions/README.md) | [Full Lean proof](papers/003-linear-extensions/lean/README.md) of all four completeness results, including the degree and height restrictions. I also formalized the version with two explicit order matrices of the same size. |
| [004 · Witness isolation](papers/004-witness-isolation/README.md) | [Full Lean proof](papers/004-witness-isolation/lean/README.md) of the conditional implication, from explicit circuit descriptions to polynomial-size decision circuits. The [statement guide](papers/004-witness-isolation/lean/STATEMENTS.md) explains the model and quantifiers. |
| [005 · Weighted counting](papers/005-weighted-counts/README.md) | [Partial Lean verification](papers/005-weighted-counts/lean/README.md) covers shift and scale bounds, a conditional total variation estimate, local comparison and AND bounds, a degree inequality and a conditional prime-divisor lemma. The full constructions, complexity implications and geometric result have written proofs. |
| [006 · Depth and degree](papers/006-depth-and-degree/README.md) | [Partial Lean verification](papers/006-depth-and-degree/lean/README.md) covers the finite survival and depth inequalities under separation and support hypotheses. The circuit reductions, construction and degree bounds have written proofs. |
| [008 · Additions and comparisons](papers/008-additions-and-comparisons/README.md) | [Full Lean proof](papers/008-additions-and-comparisons/lean/README.md) of both circuit bounds and Corollary 8.1, including the verifier scan count, the reduction from three-literal SAT and the cost of the formula encoding. The [statement guide](papers/008-additions-and-comparisons/lean/STATEMENTS.md) gives the models and quantifiers. |
| [009 · Fixed largest share](papers/009-one-share/README.md) | [Full Lean proof](papers/009-one-share/lean/README.md) of the exact share criterion, separation of levels, SAT score test and addition bounds. The [statement guide](papers/009-one-share/lean/STATEMENTS.md) distinguishes the formal results from the written complexity discussion. |
| [010 · Random finite prices](papers/010-finite-prices/README.md) | [Full Lean proof](papers/010-finite-prices/lean/README.md) of the addition, comparison, depth and formula bounds, including the integer samplers and resource estimates. The [running-time proofs](papers/010-finite-prices/runtime/README.md) cover all three samplers, their membership tests and the SAT reduction in a binary stack model. |
| [011 · Code tensors](papers/011-code-tensors/README.md) | [Partial Lean verification](papers/011-code-tensors/lean/README.md) covers adaptive contraction and derives Theorems 1.1 and 1.2 from two signed estimates. For Theorem 1.3, Lean proves a conditional reduction for one circuit with uniform cut ranks. The geometric estimates and full simultaneous bound have written proofs. |
| [012 · Weighted SAT](papers/012-weighted-sat/README.md) | [Partial Lean verification](papers/012-weighted-sat/lean/README.md) covers 21 statements including a probability bound for adaptive trials. The circuit reduction, the sampler and both main theorems have written proofs. |

## My role

I set the direction for each study. I wrote and refined the prompts, followed the arguments as they developed and steered the work in a different direction when it began to repeat. I also asked for broader literature searches to check which results were already known.

I used OpenAI Astra (`gpt-6.3-astra`) in Codex to develop the arguments, search the literature, draft the papers and write the code and Lean proofs.

## Feedback and citation

These drafts haven't been peer reviewed. If you spot a mistake or know of related work, please [open an issue](https://github.com/bugduino/astra-papers/issues).

The literature notes for [001](papers/001-folded-cubes/PRIOR-WORK.md), [002](papers/002-hazard-free-circuits/PRIOR-WORK.md), [003](papers/003-linear-extensions/PRIOR-WORK.md), [004](papers/004-witness-isolation/PRIOR-WORK.md), [005](papers/005-weighted-counts/PRIOR-WORK.md), [006](papers/006-depth-and-degree/PRIOR-WORK.md), [008](papers/008-additions-and-comparisons/PRIOR-WORK.md), [009](papers/009-one-share/PRIOR-WORK.md), [010](papers/010-finite-prices/PRIOR-WORK.md), [011](papers/011-code-tensors/PRIOR-WORK.md) and [012](papers/012-weighted-sat/PRIOR-WORK.md) explain what I believe each paper adds to the existing results.

Please cite the individual study using its BibTeX entry. The repository also includes [citation metadata](CITATION.cff).
