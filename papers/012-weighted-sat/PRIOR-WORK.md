# Prior work and scope of Study 012

The claims concern a specific flagged SAT polynomial, binary positive arithmetic circuits with sharing, and either pointwise approximation everywhere or success at one sampled positive input. The exponents below allow arbitrarily small fixed losses where indicated. This comparison records the closest results found through 26 December 2026. A priority claim is necessarily limited by the literature located.

## What changes on the same verifier

| Study | Cost and guarantee on the SAT encoding |
|---|---|
| [005, Weighted counting](../005-weighted-counts/README.md) | The uniform approximation framework and decision implications allow arbitrary polynomial sizes. A fixed power lower bound does not contradict those implications. |
| [008, Additions and comparisons](../008-additions-and-comparisons/paper.pdf) | Global addition power $4/(1+\log_2 5)$, about 1.20412. Also treats comparisons with real affine operations. Its larger table bound concerns a different verifier. |
| [009, Largest share](../009-one-share/README.md) | Restricts accuracy to weights with a prescribed exact share of the sum in the largest term. Neither theorem of 012 imposes that promise. |
| [010, Finite prices](https://doi.org/10.83249/ydkp-j919) | SAT addition and tail powers approaching $\log_{48}108$ and $\log_{48}27$ under a total budget, about 1.20948 and 0.85137. Already gives finite tests, and allows an error depending on that budget. Its stronger table result uses a different verifier. |
| [012, Theorems 1.1 and 1.2](paper.pdf#page=2) | Global power approaching 13/9 separately for each count. Finite powers approaching 4/3 and 8/9 on the same SAT polynomial. Unlimited additions are allowed when counting products and quotients. Counting additions in the finite experiment uses a polynomial ceiling on the other count. |

[011](../011-code-tensors/README.md) measures coefficient overlap of complex circuits after contraction. That measure does not imply the pointwise value comparisons with division here. In the opposite direction, 012 does not transfer its bounds to unrestricted real affine comparison circuits, arbitrary tolerance schedules or promises about the largest term.

## Tools and novelty

- [Pass, Corollary 4.4 and proof of Theorem 1.1](https://arxiv.org/pdf/2610.28627v2#page=19) supplies an exact rational product identity for each exponent strictly above 9/4. Section 3 accounts for the signs, wires, scaling and Boolean implementation inside the formula. We do not obtain an exponent for matrix multiplication.
- [Guruswami and Kopparty](https://www.math.utoronto.ca/swastik/subspace-designs.pdf) and [Forbes and Guruswami](https://arxiv.org/abs/1411.7455) precede the folded determinant and rank argument. Section 3 includes the binary descent and a separate distance guarantee. The code and the large-price limit are tools.
- [Jukna, Seiwert and Sergeev, Problems 4 and 6](https://web.vu.lt/mif/s.jukna/ftp/recip-eccc.pdf#page=16) distinguish reciprocal inputs from arbitrary subtraction in tropical calculations. [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) study exact subtraction-free computation. Allowing division by a computed sum is important even to the leading function. Study 008 already explains the paired-price consequence for minimum gates.
- [Black, Hertrich, Kober and Loho, Theorem 1.2 and Corollary 1.5](https://arxiv.org/pdf/2610.15909) obtain large bounds by counting over matroids. A result about almost all members of that family does not give the present fixed verifier or one-input distribution.

The advance claimed here is the shared argument in Section 4 and its two applications. A short list of corrections recovers a high-rank table of equations for a matrix still fresh at entry. Counting representative switches and randomizing the reference order charges a long list by the logarithm of its length. This permits free sums in the product and quotient bound. In the global application mutually exclusive alternatives share a single product inside the formula. For the one-input theorem the alternatives are replaced by simultaneous blocks, a separate estimate for arbitrary fixed offsets and a count of the possible hidden strings. The new powers do not follow from faster multiplication alone.
