# Prior work on one numerator for every witness set

[Study 007](README.md) · [Paper](paper.pdf) · 17 December 2026

## What is fixed in advance?

An important distinction is whether the witness set can affect the construction of the base. [Barez](https://hexagonmath.org/pdf/2611.01434v1#page=9), [Black et al.](https://hexagonmath.org/pdf/2612.00451v1#page=4) and [Kolman, Koreček and Tiwary](https://arxiv.org/abs/2612.21167v1) study exact optimization and its representations. These results allow the optimizing problem to enter the construction. Here the base is fixed before either the problem or the digital program budget is known.

The reader uses [Lenstra, Lenstra and Lovász, Proposition 1.39](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf#page=11) on short rational inputs. It also uses the separated shifts discussed in [Study 005](../005-weighted-counts/PRIOR-WORK.md). Corollary 4.1 makes the connection explicit. A single valid trial shortens an objective for all witness sets at once.

## Additive and multiplicative questions

[Hrubeš](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=4) studies how adding a small multiple of another polynomial to a universal one affects monotone complexity. [Jukna, Seiwert and Sergeev](https://web.vu.lt/mif/s.jukna/ftp/recip-eccc.pdf) compare reciprocal inputs and division in arithmetic and tropical circuits. [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) study exact subtraction-free evaluation of specific polynomial families.

Our question asks for a common power in a ratio, uniformly accurate over all positive real prices, with a coprime denominator. A separate efficiency implication applies when the digital calculations have small circuits. In the general existence statement the denominator can have exponential size.

## Geometric consequence

There are finitely many binary polytopes in a fixed dimension, so their Minkowski sum has every one as a summand. The extra content in Section 7.2 is a **polynomial-size uniform monotone circuit** for a single base with this property, without powering it. The wall-crossing argument uses the primitive differences between distinct binary words. It asserts no efficient circuit for an arbitrary complementary summand.

I found no prior proof with this order of choices, size bound and approximation guarantee. That assessment is provisional. The lower bounds in [Study 006](../006-depth-and-degree/README.md) leave room for the large degrees used here.
