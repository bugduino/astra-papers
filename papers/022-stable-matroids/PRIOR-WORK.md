# What Study 022 adds

Comparison checked on 30 December 2026. A separate AI challenge examined the proof, searched for competing bounds and tested the threshold claims. This is an assessment of priority from the sources located, with no claim to an exhaustive search or external peer review.

## The closest result

[Nico Pelleriti and Sebastian Pokutta, arXiv:2612.35578v1](https://arxiv.org/abs/2612.35578v1) supply the key rank lower bound in [Theorem 3.1](https://arxiv.org/pdf/2612.35578#page=14). Their [Appendix D](https://arxiv.org/pdf/2612.35578#page=53) already gives the cap construction, the approximation thresholds, a growing range of minimum factors, a fixed-cutoff result without an efficient oracle, and a nearly exponential result with one. Their Remark D.5 explicitly anticipates the direct test for short symbols. Their Remark D.10 identifies the missing efficient full exponent. The authors also maintain a [project page](https://lemmata.iol.berlin/bounded-independence-lower-bounds/).

| Assumptions for fixed factors | Lower bound on the exponent of formulation size |
| --- | --- |
| Their Theorem D.1, one efficient family | $\Omega(N/((\log N)^{5/2}(\log\log N)^3))$ |
| Their Theorem D.2, efficient family chosen for a fixed cutoff | $\Omega(N/(\log N)^{5/2})$ |
| Their Theorem D.2, fixed cutoff without the efficient-oracle requirement | $\Omega(N)$ |
| Study 022, one efficient family for all fixed factors | $\Omega(N)$ |

For growing minimum factors the analogous numerator is $N^{1-3a/2}$ at factors bounded by $K N^a$ for fixed $a<2/3$ and $a\ge0$. Section 3 applies their theorem to two code lists. For any one cutoff the alphabet remains fixed, allowing a linear amount of independence at linear cost in elements. Allocating a fixed positive fraction of the ground set to each fixed cutoff keeps that rate. It does not give a rate uniform in the cutoff. The explicit upper construction in Section 3.3 rules out that stronger interpretation.

## Earlier questions and limits

[Rothvoß](https://arxiv.org/abs/1105.0036) proved existence by counting. See [Aprile](https://arxiv.org/abs/2106.12453) on explicit matroids and [Ferroni and Schröter](https://arxiv.org/abs/2310.05487) on split matroid polytopes. This resolves the efficient full-exponent issue for general matroids. Their specific sparse paving candidate remains outside the argument. Each large block has a uniform rank-two minor on four elements, ruling out binary representation. [Study 021](../021-binary-matroids/README.md) concerns binary matroids, strict nonnegative rank and arbitrarily small positive shifts. Its different conclusion does not follow here.

The blocks are elementary split matroids as in [Bérczi, Király, Schwarcz, Yamaguchi and Yokoi](https://arxiv.org/abs/2202.04371). Standard [Garcia–Stichtenoth tower facts in Guruswami and Xing, Sections 4.1 and 4.4](https://eccc.weizmann.ac.il/report/2020/172/download/#page=17) give splitting, genus and the dimensions used. Their reference 28, Shum and coauthors, gives prior explicit construction. Appendix A supplies a direct uniform bound in the number of elements. No new tower, general decoding method or general rank inequality is claimed.

## Counting and stability

[Anari, Oveis Gharan and Vinzant](https://arxiv.org/abs/1807.00929) give deterministic exponential-factor approximation in general. [Anari, Liu, Oveis Gharan and Vinzant](https://arxiv.org/abs/1811.01816) give randomized approximation to prescribed accuracy. [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) study subtraction-free algorithms including exact spanning-tree computations. The claim here concerns deterministic relative accuracy for one specific family, implemented at all positive prices by circuits with division and polynomial log sensitivity even under simultaneous independent perturbations.

For this result it is important to choose few enough centers and to decode beyond the violation threshold. A bound on unconditional discarded probability alone would fail when almost all the mass is removed. Lemma 4.1 conditions first. Sections 5 and 6 then control unbounded prices and the propagation of derivatives at ties. The result excludes a general conversion from these circuits to small ordinary LP or SDP formulations in the stated regimes. It does not rule out more general optimization models.
