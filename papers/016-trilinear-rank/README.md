# A sharp uniform bound for trilinear slice rank over finite fields

**William Bergamo** · Independent Researcher

Study 016 · Version 2 · 28 December 2026 · Research preprint · No peer review

[Paper](paper.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.trilinear-slice-rank-finite-fieldsv2) · [DOI](https://doi.org/10.83249/ckwg-kv44) · [Hexagon v2](https://hexagonmath.org/2612.09766v2) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Full Lean proof](lean/README.md) · [Finite checks](code/check.py) · [BibTeX](CITATION.bib)

**What changed in version 2?** All seven numbered results now have Lean proofs. I also rewrote the equality argument in Section 3.2. Starting with equality at a single point, repeatedly squaring that point reveals the smallest positive matrix rank and how often it occurs. The cost bound then forces those matrices to occupy disjoint blocks. The theorem statements and constants are unchanged.

To cite the current paper, use the [DOI](https://doi.org/10.83249/ckwg-kv44) and specify version 2. The [BibTeX file](CITATION.bib) has separate entries for both versions. The original paper remains available on [alphaXiv v1](https://www.alphaxiv.org/abs/2612.trilinear-slice-rank-finite-fieldsv1) and [Hexagon v1](https://hexagonmath.org/2612.09766v1).

## How much can three zeros tell us?

Multiply three bits. Of the four possible pairs of first and second bits, three force the product to be zero whatever the last bit is. That fraction, 3/4, also predicts a limit on the complexity of much larger trilinear forms.

A slice takes a linear function of one input and multiplies it by a bilinear function of the other two. If a fraction $p$ of input pairs kills the form over a field with $q$ elements, then $r=-\log_q p$ is its analytic rank. I show that at most $r/\log_2(4/3)$ slices suffice, about $2.40942r$. This is the best constant that works over **all** finite fields. For every nonzero form over a larger field the inequality is strict. The best constant separately for each larger field is a different question.

## What changes from the binary proof?

[wswaq’s public argument](https://opengoat.com/c/pnp/t/8a962d70293fb91c52f6b0058ea8497cb1a3518ec489871aad258927c8ba91b9) gives the sharp binary bound. [Yang](https://doi.org/10.5281/zenodo.25457843) proved a factor of three over every finite field. Both are central to this paper.

I extend the binary argument by rescaling the matrix ranks and the function used to bound their average. The two rescalings fit together even when the zero matrix occurs. The estimate allows a different price for each direction. Every separated linear factor can be obtained by fixing two inputs of the original form without increasing any of the counts. Section 3 sharpens the estimate when two prices differ and describes exactly when the basic moment bound is attained. Section 4 gives a different guarantee for one random decomposition. Each count is at most $r$ in expectation. Even the one-bit example rules out that guarantee for all three counts on a single deterministic choice.

## Checking the results

The [Lean guide](lean/README.md) maps each result to its formal statement and gives the build and audit commands. The proofs include the sharp constant, strictness over larger fields, the weighted bound and its Hölder improvement, both directions of the block classification, the common distribution and the sharp examples. They also show that the separated factors can be actual contractions of the original form.

Run `python3 code/check.py` from this folder with Python 3.9 or later and compare with [expected output](code/expected.txt). It enumerates every two-by-two-by-two form over the fields of orders two and three. It computes admissible costs by testing triples of common kernels of contraction equations. A decomposition vanishes on that product, and conversely expanding in bases adapted to those equations gives the slices. The finite-field calculations are exact. The moment comparisons use a tolerance of $10^{-12}$. The final check compares the unweighted equality set with the two binary block orbits.

I developed this study with OpenAI Astra. I set the questions and directed the challenges and literature checks. Astra generated much of the argument, text, code and formal proofs. This is a research preprint and I welcome corrections and earlier references.
