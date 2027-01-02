# Where Study 026 fits

Literature checked through 2 January 2027. The closest preprints are recent. The comparisons below are narrower than a claim of priority over all possible formulations.

## The closest method

[**Siyuan Li, Propositions 3 and 7, Lemmas 2, 5 and 6**](https://hexagonmath.org/pdf/2612.04509v1) develops the signed sparse convolution, Gram overlap and singular-value cutoff method used here. His Proposition 3 gives at most $O_r(n^{1+3/r}\log^{r+1}(2n))$ rows for every fixed positive integer $r$. Its trace lower constant depends on $r$. The [author's repository](https://github.com/SatoriYoukai/pisier-sublinear-embeddings/tree/bf5829ae14e742e8c97d95b52d4c6081a7795040) also contains formal work. We do not count any of it toward the Lean coverage of Study 026.

**What already follows.** Restrict to a square minor attaining the maximum ordinary rank $s$. Scale to a limit with both Gram sums equal to the identity. Li's trace bound and Cauchy–Schwarz give mean rank at least $\gamma_r^2 s$ on his full list. Ranks cannot increase in the limit, and $s\ge q(A)/2$. Section 7 works out this implication. Thus every fixed power loss for the full average is already close prior work. Letting $r$ increase in the stated bound gives no absolute lower constant.

**What changes.** Study 026 uses varying widths, a summable clipping error and one final list. Each internal layer selects from all translates using a joint upper barrier and a lower barrier only on the signed part. Replication by grouped weight and rounding let the list have equally counted positions. The selection reduces the overhead from $\exp(O((\log\log n)^2))$ for keeping all translates at each step to $\exp(O(\log\log n\,\log\log\log n))$. Arbitrary half retention, an absolute constant, deterministic generation and a fast division-free joint circuit hold together.

[**Pisier, after Theorem 1.13**](https://arxiv.org/abs/0810.5705v2) asks about dimension in complete embeddings. Li already answered the fixed-power question. By Li's Proposition 7 the new lists yield dimension $N\exp(-O(\log\log N\,\log\log\log N))$ in $\ell_p^N$ at uniformly bounded complete distortion, including $p=1$. The proposition is an external input to Corollary 7.1 only. The construction falls short of a fixed positive fraction of $N$.

## Matrix-space algorithms and related tests

[**Lakhani and Mukhopadhyay, ECCC TR26-185, revision 1**](https://eccc.weizmann.ac.il/report/2026/185/revision/1/download/#page=14), Theorem 3.5, obtain a constant fraction of commutative rank at some point of a four-wise independent sign family for rational square pencils. Their moment method also controls an average. Such sign families require at least $1+n+\binom n2$ positions by orthogonality of square-free monomials of degree at most two. A coordinate difference vanishes on exactly half the mass. Their full algorithm and the [Bläser–Jindal–Pandey PTAS](https://www.theoryofcomputing.org/articles/v014a003/) obtain much better accuracy by using the particular input. Our small absolute factor is for a list fixed in advance. The change to noncommutative rank alone costs at most a factor two.

[Yifeng Li's rank uncertainty estimate](https://hexagonmath.org/pdf/2612.09566v1#page=3) can have baseline $q^2/\sum_i\mathrm{rank}\,A_i$ as low as $q/n$ for bounded orthogonal scalar functions. [Universal permutation substitutions](https://hexagonmath.org/2612.09313v1) use matrix substitutions. [Rank condensers](https://arxiv.org/abs/1411.7455) preserve subspaces under linear maps, as in the different setting of [Study 019](../019-rank-extractors/README.md). [Scalar erasure-robust frames](https://arxiv.org/abs/1403.5969) address energy survival. Here the same scalar probes must also control singular-value concentration in pencils of unbounded matrix size.

## Established tools

* [Franks, Soma and Goemans](https://arxiv.org/abs/2207.08311) treat operator scaling and shrunk subspaces. Section 2 gives the needed rectangular normalization argument using the subspace definition.
* [Batson, Spielman and Srivastava, Section 3](https://arxiv.org/abs/0808.0163) supply the two-barrier method. Section 3.2 adapts it to two different block requirements and tracks rational precision.
* [Björklund, Husfeldt, Kaski and Koivisto](https://arxiv.org/abs/cs/0611101) give the ranked subset transform. Section 6 uses subset sums after a change of basis to avoid repeated division in XOR convolution.

The binary existence argument uses Gaussian concentration, finite nets and sign rounding. The binary impossibility uses the classical pairwise distance count. We claim no new general distance bound, concentration inequality or near-optimal input-dependent approximation algorithm.
