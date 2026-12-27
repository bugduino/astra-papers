# Matrix multiplication from partial agreement over finite fields

**William Bergamo** · Independent Researcher · Study 013 · Research preprint · Version 2 · 27 December 2026

[Read the paper](paper.pdf) · [alphaXiv v1](https://www.alphaxiv.org/abs/2612.matrix-multiplication-partial-agreement) · [DOI 10.83249/prgh-zt92](https://doi.org/10.83249/prgh-zt92) · [Hexagon v1](https://hexagonmath.org/2612.08710v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean proofs of all numbered results](lean/README.md) · [Python checks](code/verify.py) · [BibTeX](CITATION.bib)

**What changed in version 2?** The statements and constants of the main results are unchanged. The new Lean proofs cover both theorems, all three lemmas and all four corollaries. Section 5.4 now spells out the extension-field calculation and the one external input to that application.

The GitHub manuscript and proofs are version 2. The alphaXiv and Hexagon links and [DOI 10.83249/prgh-zt92](https://doi.org/10.83249/prgh-zt92) refer to version 1, dated 26 December 2026. The [BibTeX file](CITATION.bib) has separate entries for the two versions.

## How short can the two lists be?

Two machines want to multiply matrices. Each sees just one matrix. Each can spend as long as it likes preparing a list of numbers. A receiver multiplies matching entries from the two lists, then adds fixed multiples of those products to get the answer.

An exact bilinear algorithm makes its lists using linear formulas. The shortest such list has length $R_F(n)$, the ordinary tensor rank of multiplying two $n$ by $n$ matrices over the field $F$. Can the machines save substantially by using arbitrary formulas and getting the answer right only one time in ten?

**Theorem 1.1 rules out a saving by a growing factor.** It assumes independent uniform matrices over a finite field and asks for the whole answer at once. Even adding arbitrary functions of each matrix separately is free. If the receiver uses $w$ products and succeeds with probability at least $\rho$, write $a=\max(1,\log_q(4/\rho))$ for a field with $q$ elements. For $n\ge96$ and $a\le n^2/1024$, the paper proves

$$
w\ge n^2/4, \qquad R_F(n)\le 24{,}000\,a w.
$$

The main idea is to turn many correct answers into one exact identity. Keep a set of right inputs that gives a good tradeoff between probability and dimension. On that same set, many left inputs can only have low-rank errors. Repair those errors one basis element at a time, then recover the full product by changing coordinates.

## Why the output matters

* **Theorem 2.1** permits a fixed positive fraction of independent linear measurements of the answer, all correct together. It also covers a high-entropy input, under the separate conditions in the paper.
* **Corollaries 5.1 and 5.3** use the measurements result to handle extra nonlinear gates. For example, with binary arithmetic a receiver can have up to half as many downstream AND gates as there are output entries. At fixed success, the number of AND gates with no earlier AND on their input paths must still be at least a constant times ordinary rank. The senders can use arbitrary functions.
* **Corollary 5.4** applies to coded distributed multiplication. Workers multiply separately encoded blocks. For any prescribed responding set, the receiver may use a linear map chosen for that set. The lower bound charges each worker the ordinary rank of its block product. It permits nonlinear encoders and a probability of failure.

Individual entries can often be correct even when the complete answer is always wrong. An unrestricted nonlinear receiver could simply receive both matrices and multiply them itself. These are limits on the model. The paper does not compute a new value of the matrix multiplication exponent or settle the general Boolean preprocessing question.

## Reproduce the checks

Use Python 3.10 or later with the standard library, and pdfLaTeX with the packages listed in [the source](paper.tex). In this directory run

```sh
python3 -B code/verify.py > check.txt && diff -u code/expected.txt check.txt
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

## What Lean verifies

The [statement guide](lean/STATEMENTS.md) maps the paper to the proofs. In [CheckClaims.lean](lean/Agreement/CheckClaims.lean) you can read the main results directly in terms of successful pairs of matrices and exact lists of linear forms. The [build instructions](lean/README.md) use Lean and mathlib v4.19.0.

**Products over extensions, Section 5.4.** For degree $e$ over a field of $q$ elements, Lean proves the multiplication bound directly if $e\le18$ or $q\ge2e-1$. When $e>18$ and $q<2e-1$, Lean takes [Pieltant and Randriam's estimates](https://arxiv.org/abs/1305.5166) as an [explicit hypothesis](lean/Agreement/Extensions.lean). It checks the deduction of the $18e$ bound, the conversion of the encoders and the comparison of minimum costs. No numbered result uses this hypothesis.

### Finite checks

For small binary matrices the program tests perturbed encoders, weighted right inputs, projections, simultaneous rank bounds, linear sections, repairs, all 67 subspaces and changes of variables in the trace. It also checks arithmetic at sampled parameter values and decodes one product over the field of order 17 from all 136 sets of 15 workers. The graph examples deliberately use smaller penalties so the tradeoff is visible at this scale. The matrix sizes in those examples are below the hypotheses of the main theorems.

## Credit and status

William Bergamo directed the investigation, requested independent checks and selected this question for further work. OpenAI Astra in Codex developed the mathematical arguments, searched the literature, drafted the paper and wrote the code and Lean proofs under that direction. This preprint has not been peer reviewed.
