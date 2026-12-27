# Higher moments and the sign-rank of pattern matrices

William Bergamo · Independent Researcher · Study 015 · Preprint v1 · 27 December 2026

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.higher-moments-sign-rank-pattern-matrices) · [DOI 10.83249/az2y-jv23](https://doi.org/10.83249/az2y-jv23) · [Hexagon v1](https://hexagonmath.org/2612.09473v1) · [LaTeX source](paper.tex) · [Prior work and novelty](PRIOR-WORK.md) · [Lean coverage](lean/README.md) · [Exact examples](code/verify.py) · [Citation](CITATION.bib)

For version 1 please cite [DOI 10.83249/az2y-jv23](https://doi.org/10.83249/az2y-jv23).

## How hard is it to give every yes answer the same sign?

You have two lists of plus and minus signs. A question names one position in each list and asks if those signs agree. Every question is a row of a table, and every possible pair of lists is a column.

Add the two signs. If they disagree, the sum is zero. If they agree it is either 2 or −2. This solves the problem when any nonzero answer means yes. But what if every yes must be positive and every no must be negative?

Multiplying the two signs works. The cost is a different product for each pair of positions. Theorem 1.1 asks whether an arbitrary choice of magnitudes can do much better. **If the lists have length $k$, the first convention needs exactly $2k-1$ dimensions. The second requires at least a constant times $k^2/\ln^2 k$.** Here the dimension is the smallest real matrix rank consistent with the chosen convention. Even reversing the question leaves the first cost at $2k-1$.

This pinpoints the power of a familiar conversion. One can always square the entries of a support representation and subtract a small constant to make the signs strict. That can square the rank. No fixed smaller power works in general. Whether the logarithmic gap can be closed for this example is unresolved here.

## The broader result

A pattern matrix asks a player to pick one bit from each of $n$ blocks of width $T$, optionally flip each bit, and evaluate a fixed Boolean rule. Theorem 1.2 improves the known sign-rank lower bound from smooth threshold degree. Under the same hypotheses as Sherstov and Wu, for every positive integer $p$ with $2p-1\le T$, the bound is

$$
\left[\gamma^2\left(\frac{T}{2p-1}\right)^d\right]^{p/(p+1)}.
$$

Here $d$ counts the low polynomial degrees cancelled by a signed weighting. Its probability distribution gives **every** input at least $\gamma$ times its uniform mass. The case $p=1$ gives the classical $\gamma T^{d/2}$. With fixed $\gamma>0$ and $d$, the new bound reaches order $(T/\ln T)^d$. For a fixed symmetric rule whose output changes $s$ times as the weight increases, the sign-rank has limiting exponent $s$.

## How to read the proof

1. **Start with the four-row example on page 7.** A change of magnitudes reduces rank from four to three, so counting independent rows of the literal sign table is insufficient.
2. **Follow the balancing step on page 4.** Scale rows and columns by positive factors. Each row then has total absolute mass one, with a cap on what any single column can receive. The signs remain unchanged.
3. **Compare the two estimates on pages 4–5.** The cap limits how strongly a row can exploit rare large values of a function. The cube inequality controls how often a linear combination of rows can become large. Combining these estimates replaces a second moment by a higher even moment.
4. **Read the applications on pages 6–9.** They include fixed symmetric rules, parity of oracle answers, a polynomial-size restriction for any fixed exponent below two, exact middle Hamming distance, and a product lower bound with prescribed zeros.

The product statement measures ordinary rank of a nonnegative realization. The factors may have either sign. Allowing negative entries at rejected positions can change the answer drastically for conjunctions. The paper does not establish a general circuit lower bound.

## Verification

The [Lean guide](lean/README.md) documents all 19 statements. Theorem 2.1, the general strict-sign moment inequality, is proved in equivalent integral-power form. The full Fourier calculation and applications remain written mathematics. The [prior-work comparison](PRIOR-WORK.md) records the source editions and distinguishes old ingredients from the proposed advance.

To rebuild the paper from this directory, use pdfLaTeX with the packages listed in the preamble. The examples require only Python 3.10 or later with assertions enabled.

~~~sh
set -e
mkdir -p build
python3 -B code/verify.py > build/check.txt
diff -u code/expected.txt build/check.txt
for run in 1 2 3; do
  pdflatex -halt-on-error -file-line-error -output-directory=build paper.tex
done
~~~

The [expected output](code/expected.txt) covers exact rational examples of signed normalization, masks and Fourier moments, coupled positive magnitudes, all symmetric profiles through eight bits, limited independence, Hamming padding and parity. The halving test uses twice the optimal cap. The exact strict-sign cap is proved in Lean by a separate compactness argument. Tests do not certify universal statements.

## Credit and status

William Bergamo directed the investigation. OpenAI Astra in Codex developed the mathematical arguments, searched the literature and prepared the draft, code and Lean proofs under that direction. This preprint has not been peer reviewed. No human proof check is asserted.
