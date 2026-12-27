# Verifying real matrix products on finite grids

William Bergamo · Independent Researcher · Study 014 · Research preprint · Version 1 · 27 December 2026

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.real-matrix-products-finite-grids) · [DOI 10.83249/s7cy-8z93](https://doi.org/10.83249/s7cy-8z93) · [Hexagon v1](https://hexagonmath.org/2612.09218v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean coverage](lean/README.md) · [Python examples](code/verify.py) · [BibTeX](CITATION.bib)

For version 1 please cite [DOI 10.83249/s7cy-8z93](https://doi.org/10.83249/s7cy-8z93).

## Can a hint make exact checking easier?

Imagine you have two matrices. Each entry can take one of a specified list of values. Someone gives you the product and offers any number of extra real numbers to help you check it. You are allowed to combine numbers by fixed linear formulas for free. You can also add constants, impose affine equations and reuse intermediate answers.

Two strategies are easy to price. Compute the answer using a fast matrix multiplication algorithm. Or use a table, spending $2n^2b$ yes-or-no questions to identify two $n$ by $n$ inputs with $2^b$ choices at each entry. The table could be enormous. The model measures the cost of selecting the appropriate rule and the products it uses.

**Theorem 1.1 shows that these strategies give the right exponent.** Let $s$ count the maximum number of product equations in any rule and $P$ count the different equation systems. If a fraction $\rho$ of input pairs are covered, then

$$
s+\log_2(P/\rho)\ \ge\ \frac{1}{324}\min\big\{n^{\omega_{\mathbb R}},n^2b\big\}.
$$

Here $\omega_{\mathbb R}$ is the exponent of ordinary bilinear matrix multiplication over the reals. The number $b$ measures the logarithm of the number of choices. The choices themselves can be arbitrary real numbers, different at every position. No numerical value of the exponent is assumed.

For a fixed success fraction, $b$ of order $n^{\omega_{\mathbb R}-2}$ already forces the full exponent. An exact verifier on all real inputs with near-quadratic total cost in this model would therefore imply $\omega_{\mathbb R}=2$. The theorem does not prove a new numerical lower bound on that exponent.

## What counts as a correct answer?

The proposed answer can be **any real matrix**. A sound verifier on an input must rule out all wrong reports, even with malicious hints. The lower bound tolerates a weaker condition. At a covered input there need only be one rule and one solution with an open neighborhood in which every solution at that very input gives the right report. A completely different rule or witness can work at the next input. The covered set need not contain any open set.

An ordinary exact decision tree with at most $t$ ternary tests has at most $3^t$ leaves. Every multiplication or division contributes one product equation. A strict comparison stays true locally. The lower bound therefore applies with $s+t\log_2 3$ in place of $s+\log_2 P$ when the tree covers the promised inputs.

If the claimed product itself is restricted to a fixed finite set, a scalar test can suffice with just $n$ charged products. If a small nonzero error is allowed, strict inequalities alone can approximate binary multiplication. Both examples are in the paper. Neither ordinary randomized testing nor general Boolean algorithms are ruled out.

## How to read the proof

1. **Start with the binary example in Section 2.** On each fixed row of the multiplication table, one affine formula suffices. That formula alone does not capture how the answer changes as both inputs vary.
2. **Sections 3 and 4 count how many entries a system can cover.** The proof replaces a difficult choice of witness by a small system of quadratic equations. Cutting by a quadratic may double the degree. A proper cut also costs a dimension, which offsets that increase in the weighted count.
3. **Section 5 handles singular witnesses.** A derivative can blow up. Follow input and output directions together. If $h$ input directions disappear, at most $h$ output directions need to be discarded.
4. **Section 6 restores the full matrix product.** Three copies in each of three arguments suffice under the dimension bounds. Corollary 6.3 gives an alternative conclusion for any bilinear map on sufficiently large grids.
5. **Section 7 proves the binary endpoint separately.** Compare two correct answers with the same left matrix. Their difference must lie in a fixed affine space whose dimension is limited by the number of products.

## Reproduce

From the study directory with pdfLaTeX and Python 3.10 or later, run

~~~sh
python3 -B code/verify.py > check.txt && diff -u code/expected.txt check.txt
mkdir -p build
for run in 1 2 3; do
  pdflatex -halt-on-error -output-directory=build paper.tex || exit 1
done
~~~

The [Python file](code/verify.py) uses the standard library only. It tests a coupled quadratic system, a singular specialization, coordinate subspaces through side five, two-by-two binary pairs, the finite-report shortcut and small numerical inequalities. The [Lean guide](lean/README.md) explains how to rerun all 25 checked statements with Lean and mathlib 4.19.0. The principal geometric and tensor arguments remain written mathematics.

## Credit and status

William Bergamo directed the investigation and requested independent checks. OpenAI Astra in Codex developed the mathematical arguments, searched the literature and wrote the paper, code and Lean proofs under that direction. This preprint has not been peer reviewed. At submission the author was unaware of any part checked and understood by a human.
