# Prior work on depth and degree at any finite factor

[Study 006](README.md) · [Paper](paper.pdf) · 17 December 2026

## Comparing computational models

A depth bound depends on which gates count and how much work one gate can do.

- [Haase, Hertrich and Loho](https://arxiv.org/abs/2302.12553) study depth with integer weights and use lattice polytopes. Their maximum-function result counts neural network layers. Here the support computation permits arbitrary real coefficients and charges depth for each binary affine gate.
- [Bakaev, Brunck, Hertrich, Reichman and Yehudayoff](https://arxiv.org/abs/2505.06169) study monotone and input convex networks. [Hertrich and Stargalla](https://arxiv.org/abs/2607.11540) prove size lower bounds for tropical circuits with positive scaling. Signed affine operations are allowed in our depth theorem. The monotone hypothesis in the degree theorem is on the numerator circuit.
- [Krishnan and Mossel](https://arxiv.org/abs/2606.18540) study real-valued networks with binary inputs. Our support functions take arbitrary real vectors. The binary objects are the witnesses.
- [Jukna](https://eccc.weizmann.ac.il/report/2014/080/) studies lower bounds for tropical circuits and dynamic programs. Distinguishing semiring operations from signed operations is important when comparing size bounds.

## Ingredients and proposed contribution

The graph construction uses [Reingold, Vadhan and Wigderson](https://dash.harvard.edu/entities/publication/73120378-8053-6bd4-e053-0100007fdf3b) and the local-check approach of [Sipser and Spielman](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/expandersIT.pdf). The circuit decomposition adapts degree balancing in [Valiant, Skyum, Berkowitz and Rackoff](https://doi.org/10.1137/0212043).

The part I believe is new is the combination of a separated face with a binary Minkowski summand and successive coordinate restrictions chosen by majority. It gives a finite survival inequality even with an arbitrary second summand. Balancing by projected variation then bounds the degree required of a quotient at any finite distortion. The separate addition bound counts prefix faces. The decision application uses [Study 005](../005-weighted-counts/README.md).

The degree conclusion applies to the actual representation with a small monotone numerator. A low-degree reduced denominator can coexist with a large common factor before cancellation. I found no earlier theorem giving these bounds for this model and family. I welcome corrections to that assessment.
