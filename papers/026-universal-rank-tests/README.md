# Nearly linear universal rank tests for complex matrix pencils

**William Bergamo** · Study 026 · Research preprint · 2 January 2027 · Version 1 · Not peer reviewed

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2701.universal-rank-tests-matrix-pencils) · [DOI](https://doi.org/10.83249/1pjq-gn11) · [Hexagon v1](https://hexagonmath.org/2701.01612v1) · [LaTeX](paper.tex) · [Partial Lean verification](lean/README.md) · [Python checks](code/README.md) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## Can you choose all the tests before seeing a single matrix?

Imagine you will be given $n$ matrices. You may add and subtract multiples of them to look for combinations of high rank. You have to choose every set of coefficients in advance, without knowing even the number of rows or columns. Someone may throw away half the results after seeing them.

The same short list works in every finite rectangular shape over the complex numbers. It uses integer coefficients. Even after the loss, the remaining ranks add up to at least a fixed positive fraction of the best possible rank times the **original** list length.

## The result

Write $A(x)=\sum x_i A_i$ and $q(A)=\min_U(\mathrm{codim}\,U+\dim\sum_i A_iU)$, the noncommutative rank. This can be larger than any evaluation rank. For all sufficiently large $n$, Theorem 1.1 constructs a list of $m$ probes deterministically in polynomial time. For every $J$ retaining at least half the positions,

$$
\frac1m\sum_{j\in J}\mathrm{rank}\,A(p_j)\ge c\,q(A),
\qquad m\le n\exp(O(\log\log n\,\log\log\log n)).
$$

The constant is absolute and extremely small. The bound also covers the number of additions and subtractions for jointly evaluating the linear forms per entry. All coefficients including intermediate ones have logarithmic bit length. This operation count excludes writing a dense table, constructing the circuit and computing ranks. The final fixed enumeration is far too large for practical use.

## How to read the proof

* Section 2 rescales the input without changing the ranks. Energy spread across singular values below a common cutoff forces rank.
* Sections 3 and 4 retain few signed sums while controlling two matrices at once. The second tracks how the unsigned supports overlap.
* Sections 5 and 6 vary block sizes, bound the accumulated error and spread the energy over every half. Shared integer convolutions evaluate all the forms.
* Section 7 applies Siyuan Li's trace criterion to obtain complete embeddings of row and column sums with a single distortion bound for all $1\le p<2$. The loss in dimension is subpolynomial. Proportional dimension remains beyond this proof.
* Section 8 proves existence for binary probes with the full average only. No efficient binary construction is claimed. A scalar obstruction rules out the half-erasure guarantee for every binary length.

The [literature comparison](PRIOR-WORK.md) explains what already follows from Li's construction and how the guarantee differs from approximation algorithms that use the input. This paper gives no exact test for invertibility and no general complexity class separation.

## Verification and authorship

Compile `paper.tex` with pdfLaTeX three times. It needs no separate bibliography or figures. The [Lean guide](lean/README.md) maps 23 supporting statements to the paper and lists the gaps. The main theorems rely on written proofs. The [finite checks](code/README.md) include numerical examples and exact arithmetic.

William Bergamo directed and prompted the project. OpenAI Astra developed the mathematical arguments, reviewed the literature, wrote the paper and prepared the code. A separate AI challenge helped improve the selection argument. No human mathematical check is known. The preprint has not been peer reviewed.

The [DOI](https://doi.org/10.83249/1pjq-gn11) is the preferred identifier for this preprint. The [BibTeX entry](CITATION.bib) cites version 1.
