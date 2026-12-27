# Higher moments and the sign-rank of pattern matrices

William Bergamo · Independent Researcher · Study 015 · Preprint v2 · 28 December 2026

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.higher-moments-sign-rank-pattern-matrices) · [DOI 10.83249/az2y-jv23](https://doi.org/10.83249/az2y-jv23) · [Hexagon (latest public version)](https://hexagonmath.org/2612.09473) · [LaTeX source](paper.tex) · [Prior work and novelty](PRIOR-WORK.md) · [Lean coverage](lean/README.md) · [Exact examples](code/verify.py) · [Citation](CITATION.bib) · [Changes](CHANGELOG.md)

**What changed?** Version 1 asked whether our two-list example needs a constant times $k^2$ dimensions. The answer is **no**. We apply [Kazuyuki Amano’s construction](https://hexagonmath.org/pdf/2612.00218v1#page=2) to short blocks of one list. We also prove a matching order of growth if the real entries have bounded polynomial degree in one list. The original lower bound remains valid. The spanning tree in the proof also gives $2k-1$ as a lower bound on strict sign-rank.

The preferred DOI for this preprint is [10.83249/az2y-jv23](https://doi.org/10.83249/az2y-jv23). It covers both versions. Cite version 2 with the first [BibTeX entry](CITATION.bib). The [version history](CHANGELOG.md) links to the original files and Hexagon v1.

## How hard is it to give every yes answer the same sign?

You have two lists of plus and minus signs. A question names one position in each list and asks if those signs agree. Every question is a row of a table, and every possible pair of lists is a column.

Add the two signs. If they disagree, the sum is zero. If they agree it is either 2 or −2. This solves the problem when any nonzero answer means yes. But what if every yes must be positive and every no must be negative?

Multiplying the two signs works. The cost is a different product for each pair of positions. Theorem 1.1 asks whether an arbitrary choice of magnitudes can do much better. **If the lists have length $k$, the first convention needs exactly $2k-1$ dimensions. The second requires at least a constant times $k^2/\ln^2 k$.** Here the dimension is the smallest real matrix rank consistent with the chosen convention. Even reversing the question leaves the first cost at $2k-1$.

### How a block saves dimensions

Take $k=16$. Keep just four positions of the second list at a time. Their signs give 16 patterns, or eight once we identify each pattern with its negative. For one block, group rows by the first position and columns by the normalized pattern. Inside a group the desired sign is a product of one row factor and one column factor. Amano’s theorem gives $16+8-1=23$ dimensions for the block. The four blocks use the same columns and together need at most **92 dimensions** for all 256 rows. The spanning tree argument in Section 4 also gives a lower bound of 31 in this case.

With block size just below $\log_2 k$ the argument gives the upper bound in Theorem 1.1.

$$
\max\left\{2k-1,\left(\frac{k}{e(2\lceil\ln k\rceil-1)}\right)^2\right\}\le \operatorname{sr}(E_k)\ \le\ (1+o(1))\,k^2/\log_2 k.
$$

One logarithmic factor separates the bounds. The construction is linear in the first list when the second is fixed. Theorem 1.3 shows that if the realizing entries have degree at most any fixed $d\ge1$ in the first list, the minimum rank is $\Theta_d(k^2/\ln k)$. The dependence on the second list may be arbitrary. The two lists may also exchange roles.

For general tables, squaring the entries of a support representation and subtracting a small constant gives a strict representation. This can square the rank. Our example rules out any fixed smaller power. The block upper bound relies on the structure of the example and gives no universal logarithmic saving.

## The broader result

A pattern matrix asks a player to pick one bit from each of $n$ blocks of width $T$, optionally flip each bit, and evaluate a fixed Boolean rule. Theorem 1.2 improves the known sign-rank lower bound from smooth threshold degree. Under the same hypotheses as Sherstov and Wu, for every positive integer $p$ with $2p-1\le T$, the bound is

$$
\left[\gamma^2\left(\frac{T}{2p-1}\right)^d\right]^{p/(p+1)}.
$$

Here $d$ counts the low polynomial degrees cancelled by a signed weighting. Its probability distribution gives **every** input at least $\gamma$ times its uniform mass. The case $p=1$ gives the classical $\gamma T^{d/2}$. With fixed $\gamma>0$ and $d$, the new bound reaches order $(T/\ln T)^d$. For a fixed symmetric rule whose output changes $s$ times as the weight increases, the sign-rank has limiting exponent $s$.

## How to read the proof

1. **Start with the four-row example in Section 4.** Changing magnitudes reduces rank from four to three. Then follow the construction for longer lists just above it.
2. **Follow the balancing step in Section 2.2.** Scale rows and columns by positive factors. Each row then has total absolute mass one, with a cap on what any single column can receive. The signs remain unchanged.
3. **Compare Sections 2.3 and 3.** The cap limits how strongly a row can exploit rare large values of a function. The cube inequality controls how often a linear combination of rows can become large. Combining these estimates replaces a second moment by a higher even moment.
4. **Read Section 4.1 for the fixed-degree result.** Averaging magnitudes over the first list before rescaling keeps the degree bound intact. We can then choose different moments for the two lists.
5. **See Sections 4.2–5 for applications.** These include parity of oracle answers, a polynomial-size restriction for any fixed exponent below two, exact middle Hamming distance and a product lower bound with prescribed zeros.

The product statement measures ordinary rank of a nonnegative realization. The factors may have either sign. Allowing negative entries at rejected positions can change the answer drastically for conjunctions. The paper does not establish a general circuit lower bound.

## Verification

The [Lean guide](lean/README.md) documents all 19 statements. Theorem 2.1, the general strict-sign moment inequality, is proved in equivalent integral-power form. The full Fourier calculation, the two-list block construction, the degree-restricted lower bound and the other applications rely on written proofs. No new Lean claims are made in version 2. The [prior-work comparison](PRIOR-WORK.md) records the source editions and distinguishes old ingredients from the proposed advance.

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

The [expected output](code/expected.txt) covers exact rational examples of signed normalization, masks and Fourier moments, coupled positive magnitudes, all symmetric profiles through eight bits, limited independence, Hamming padding and parity. The version 2 tests also check every sign in small stacked constructions, linearity, exact matrix ranks and instances of the one-list degree estimates. The halving test uses twice the optimal cap. The exact strict-sign cap is proved in Lean by a separate compactness argument. Tests do not certify universal statements.

## Credit and status

William Bergamo directed the investigation. OpenAI Astra in Codex developed the mathematical arguments, searched the literature and prepared the draft, code and Lean proofs under that direction. A separate AI review challenged the two-list bounds. This preprint has not been peer reviewed. No human proof check is asserted.
