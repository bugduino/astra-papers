# Sharp probe thresholds for binary matrix and tensor queries

**William Bergamo** · Study 023 · Research preprint · 31 December 2026 · Version 1 · Not peer reviewed

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.binary-matrix-tensor-probe-thresholds) · [DOI](https://doi.org/10.83249/sejf-1576) · [Hexagon v1](https://hexagonmath.org/2612.13405v1) · [LaTeX](paper.tex) · [Partial Lean verification](lean/README.md) · [Python checks](code/README.md) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## How much of a matrix must you read to answer one bit?

Imagine a table of zeros and ones. A query picks some rows and columns. Is the number of ones at their intersections odd? On a four-by-four table, picking rows 1 and 3 and columns 2 and 3 takes four entries to check directly. To give separate answers for all four rows using the same two columns takes eight entries.

For random large tables and random queries, these two fractions, **one quarter and one half**, are optimal in the following model. You can store any fixed invertible linear rearrangement of the bits over the binary field. You can add a cache of arbitrary functions of the table, computed before the query, and read the cache for free. Each new position read from primary storage costs one probe. The next probe may depend on all previous answers.

## What the bounds say

Theorem 1.1 uses an independent uniform matrix and query vectors, with arbitrary independent randomness. If the matrix has side $n$ and the cache contains $r=o(n)$ bits, a fixed gap below either threshold makes the following quantities exponentially small in $n$.

* For the single bit $u^\top Mv$, the absolute difference between the probabilities of right and wrong answers within budget. A fair guess still succeeds half the time.
* For the vector $Mv$, the probability of answering the whole vector correctly within budget.

These are cutoffs. With a target success rate of 75% for the bit, one may answer exactly on half the runs and guess on the rest. The expected cost is then one eighth of the table. Corollary 4.2 proves that this is asymptotically best.

For any fixed $0<\eta<1$ and $r\le(1-\eta)n^2$, constant advantage for the bit requires $\Omega_\eta(n^3/(n+r))$ expected probes. Theorem 1.2 extends the results to fixed-order tensors. Contracting $h$ factors gives a threshold of $2^{-h}$ when the cache is sublinear in the smallest side. The optimal cost for every larger cache size is undetermined by these bounds. Nonlinear primary encodings and general circuit lower bounds are outside the result.

## How to read the proof

Start with [Section 2](paper.pdf#page=3). If a reader sees the same cache and the same probed bits, it follows the same path. This makes its short answers easy to express in the Fourier basis. Testing multiple queries on one stored input lets the proof charge the cache only once. [Sections 3 and 4](paper.pdf#page=4) show that enough independent coefficients remain after contraction to give the sharp thresholds. Sections 5 and 6 handle larger caches. Appendix A proves the polynomial counting lemma, including what happens at singular points.

The log-free order was known for linear caches. This result gives that order for arbitrary caches in the specified storage model, with the sharp small-cache thresholds. See the [direct comparisons](PRIOR-WORK.md).

## Verification and attribution

Compile the single source with pdfLaTeX three times for settled references. The [Lean guide](lean/README.md) lists the 13 checked results and their assumptions. The main theorems rely on the written proofs. The [finite checks](code/README.md) are exhaustive in specified small dimensions only.

William Bergamo directed the investigation, designed and refined the prompts and requested verification. OpenAI Astra developed the mathematics, drafted the paper and wrote the code under his direction. A separate AI review challenged the arguments. No human proof check is reported. This preprint has not been peer reviewed.

The [DOI](https://doi.org/10.83249/sejf-1576) is the preferred identifier for this preprint. The [BibTeX entry](CITATION.bib) cites version 1.
