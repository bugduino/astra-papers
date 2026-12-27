# Study 015 version history

The [alphaXiv record](https://www.alphaxiv.org/abs/2612.higher-moments-sign-rank-pattern-matrices) and [preferred DOI 10.83249/az2y-jv23](https://doi.org/10.83249/az2y-jv23) cover both versions. [Hexagon (latest public version)](https://hexagonmath.org/2612.09473).

## Version 2 · 28 December 2026

- Theorem 1.1 replaces the row-count upper bound for the two-list table with a block application of [Amano’s Theorem 2](https://hexagonmath.org/pdf/2612.00218v1#page=2). Its asymptotic upper bound of $(1+o(1))k^2/\log_2 k$ answers the specific question in version 1, Section 6, in the negative.
- The asymptotic lower bound is unchanged. We make the additional $2k-1$ lower bound from the spanning tree explicit for every $k\ge 2$. The two bounds differ by one logarithmic factor. The general support-rank conversion still requires exponent two.
- Theorem 1.3 and Section 4.1 give matching order $\Theta_d(k^2/\ln k)$ when the real entries have degree at most a fixed $d\ge1$ in one list. The other list is unrestricted. Theorem 1.2 and the numbering of the earlier results are unchanged.
- The new proofs are written mathematics. The Python examples now test the construction and degree estimates. The 19-statement Lean development is unchanged. No peer review.

## Version 1 · 27 December 2026

[Archived files](https://github.com/bugduino/astra-papers/tree/b527e62e7606bc47bbf0b7b9ea151e50a9fa081a/papers/015-sign-rank) · [Hexagon v1](https://hexagonmath.org/2612.09473v1)

First release of the higher-moment inequality, the pattern-matrix lift and the applications to support-rank, queries, Hamming distance and prescribed zeros. The two-list example used the upper bound $k^2$.
