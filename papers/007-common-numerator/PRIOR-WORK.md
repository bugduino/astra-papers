# Prior work on common numerators

[Study 007](README.md) · [Paper](paper.pdf) · 17 December 2026

## What is fixed in advance?

[Barez, Sections 3–6](https://hexagonmath.org/pdf/2611.01434v1#page=5) already uses short integer directions, projected residuals, lexicographic optimization and a majority over separated shifts. The directions can already be chosen without knowing the witness family. [Black et al.](https://hexagonmath.org/pdf/2612.00451v1#page=4) and [Kolman, Koreček and Tiwary](https://arxiv.org/abs/2612.21167v1) also obtain efficient exact representations of optimization problems.

Section 2 uses [Lenstra, Lenstra and Lovász, Proposition 1.39](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf#page=11) for simultaneous approximation. Sections 2–4 stop with a bounded residual and use a second projection to measure changes in score. Corollary 4.1 controls the whole distribution for every family on the same valid trial.

The precise extra requirement in Theorem 1.1 is to fix a **positive polynomial** before either the witness set or the Boolean program budget is known. Sections 5–6 control errors in the reciprocal sum, clear a common list of rational inputs, and remove common factors. This gives another route to the binary forward implication in [Study 005](../005-weighted-counts/README.md).

## Additive and multiplicative questions

[Hrubeš](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=4) studies how adding a small multiple of another polynomial to a universal one affects monotone complexity. [Jukna, Seiwert and Sergeev](https://web.vu.lt/mif/s.jukna/ftp/recip-eccc.pdf) compare reciprocal inputs and division in arithmetic and tropical circuits. [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) study exact subtraction-free evaluation of specific polynomial families.

Our question asks for a common power in a ratio, uniformly accurate over all positive real prices, with a coprime denominator. A separate efficiency implication applies when the digital calculations have small circuits. In the general existence statement the denominator can have exponential size.

## Geometric consequence

There are finitely many binary polytopes in a fixed dimension, so their Minkowski sum has every one as a summand. The extra content in Section 7.2 is a **polynomial-size uniform monotone circuit** for a single base with this property, without powering it. The wall-crossing argument uses the primitive differences between distinct binary words. It asserts no efficient circuit for an arbitrary complementary summand.

I found no prior proof with this order of choices, size bound and approximation guarantee. That assessment is provisional. The lower bounds in [Study 006](../006-depth-and-degree/README.md) leave room for the large degrees used here.
