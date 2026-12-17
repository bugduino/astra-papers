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

Section 8 applies the [Stockmeyer approximate counting method](https://doi.org/10.1137/0214060). The hashing argument is established machinery. The application here ties the two accuracy budgets to uniform positive arithmetic on all prices. I found no earlier proof of this combination, and I welcome references to any I missed.

## How this overlaps with Study 007

[Study 007](../007-common-numerator/README.md) gives another proof of the forward conversion for binary families. The two versions have different uses. Here the face updates use integer optimization over the specified family. In 007 the short objective on each valid trial works for all families at once, and the numerator comes from a common base. The reverse conversion, the precision classifications and the extension to bounded integer exponents are developed here.
