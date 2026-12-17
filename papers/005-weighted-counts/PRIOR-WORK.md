# Prior work on optimization and weighted counting

[Study 005](README.md) · [Paper](paper.pdf) · 17 December 2026

## Where exact optimization ends

Theorem 5.1 is a known result. I included a proof because the same face updates, stopped early, also control the weights of nearly optimal words in Section 6.

- [Barez, Section 6, especially Lemma 6.1 and Proposition 6.2](https://hexagonmath.org/pdf/2611.01434v1#page=9) already groups positive values of bounded forms into scales, bounds ambiguous ratios and uses a majority of geometrically spaced trials. This is direct overlap with Section 2, including the quadratic count of exceptional shifts.
- [Black, Hertrich, Kober, Loho and Stargalla, Theorem 1.1 and Corollary 1.2](https://hexagonmath.org/pdf/2612.00451v1#page=4) convert integer evaluation of homogeneous continuous piecewise linear functions with bounded integral slopes to exact circuits. The support function here is a special case.
- [Kolman, Koreček and Tiwary, Theorems 1.1 and 5.1](https://arxiv.org/pdf/2612.21167v1) obtain virtual extended formulations from efficient optimization. Sections 3–5 give an alternative construction for the binary case using integer projections and ties.

## Where the weighted sum enters

[Calafiore, Gaubert and Possieri](https://arxiv.org/abs/1905.08503) give approximation by differences of log-sum-exp networks on compact domains. [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) give exact subtraction-free algorithms for particular polynomial families. Our question allows arbitrary nonempty binary families, requires one circuit on the whole positive orthant, and compares its size and construction cost to a bit algorithm at the same precision scale.

The part I believe is new is the use of an early stop with a controlled gap to all discarded points, together with a short residual that preserves the distribution on the remaining face. Theorem 6.1 controls both total variation and the log sum above the maximum. Section 7 uses the latter estimate to pass back to positive arithmetic. The reverse implication also handles arbitrary real constants in nonuniform circuits by normalizing each wire before approximating its local weights.

Section 8 applies the [Stockmeyer approximate counting method](https://doi.org/10.1137/0214060). The hashing argument is established machinery. The application here ties the two accuracy budgets to uniform positive arithmetic on all prices.

## Choosing the numerator before the family

Sections 10–12 use [Barez’s short directions, projected residuals and lexicographic optimization](https://hexagonmath.org/pdf/2611.01434v1#page=5), together with [Lenstra, Lenstra and Lovász, Proposition 1.39](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf#page=11). Barez’s directions can already be chosen without knowing the witness family. The extra step here is to stop with a bounded residual and use a second projection to measure score changes. Corollary 12.1 controls the whole distribution for every family on the same valid trial.

The precise extra requirement in Theorem 1.3 is to fix a positive polynomial before either the witness set or the Boolean program budget is known. Sections 13–14 control errors in the reciprocal sum, clear a common list of rational inputs, and remove common factors. This proves the binary forward implication of Theorem 1.1 with the additional restriction on the numerator.

[Hrubeš](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=4) studies how adding a small multiple of another polynomial to a universal one affects monotone complexity. [Jukna, Seiwert and Sergeev](https://web.vu.lt/mif/s.jukna/ftp/recip-eccc.pdf) compare reciprocal inputs and division in arithmetic and tropical circuits.

Our question asks for a common power in a ratio, uniformly accurate over all positive real prices, with a coprime denominator. A separate efficiency implication applies when the digital calculations have small circuits. In the general existence statement the denominator can have exponential size.

## Geometric consequence

There are finitely many binary polytopes in a fixed dimension, so their Minkowski sum has every one as a summand. The extra content in Proposition 15.3 is a **polynomial-size uniform monotone circuit** for a single base with this property, without powering it. The wall-crossing argument uses the primitive differences between distinct binary words. It asserts no efficient circuit for an arbitrary complementary summand.

I found no prior proof with this order of choices, size bound and approximation guarantee. That assessment is provisional. The lower bounds in [Study 006](../006-depth-and-degree/README.md) leave room for the large degrees used here.
