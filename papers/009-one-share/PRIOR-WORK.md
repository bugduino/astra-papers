# Prior work on a fixed largest share

[Study 009](README.md) · [Paper](paper.pdf) · 20 December 2026

I wanted to separate two questions. How much of the geometry of the promise was already understood? And had anyone already proved the addition bound when the circuit only has to work at that one share?

## The closest geometric overlap

* [Purbhoo, A Nullstellensatz for amoebas](https://arxiv.org/abs/math/0603201) studies lopsidedness. One term outweighs the sum of all the others exactly when its share exceeds one half. At the reciprocal threshold two, the inequality domain in Theorem 1.2 is therefore a familiar set. Even the test by two or more maximizing terms is the usual tropical hypersurface in this unit-coefficient setting.
* [Avendaño, Kogan, Nisse and Rojas](https://arxiv.org/abs/1307.3681) give distance estimates for Archimedean amoebas and tropical hypersurfaces. The presence of complex phases in an amoeba matters. Failure of the one-term dominance test alone need not produce a zero of a particular polynomial. [Alessandrini](https://arxiv.org/abs/0707.0845) studies logarithmic limit sets of real semialgebraic sets and their polyhedral structure. Here we identify the directions and prove bounded displacement in both parts of the argument for the specific real share constraint.
* The bounded correction of small losses is an application of [Hoffman's error bound](https://nvlpubs.nist.gov/nistpubs/jres/049/4/v49.n04.a05.pdf). The paper and the [formal proof](lean/Gaps.lean) include an elementary version. I make no novelty claim for this part.
* [Pachter and Sturmfels](https://arxiv.org/abs/q-bio/0311009) connect tropical evaluation to inference in statistical models. [Borinsky, Section 3 and Theorem 8](https://arxiv.org/pdf/2008.12310#page=11) compares polynomials to tropical approximations. The basic logarithmic estimates used here are standard. The question is when a different circuit can give a bounded log error on one specified level.

For any real $\mu>1$, Theorem 1.2 identifies the exact equality domain, the domain with largest share at most $1/\mu$, and agreement with the support function on directions with at least $\lceil\mu\rceil$ maximizers, in terms of **which circuits succeed**. These are different sets of inputs. Proposition 2.3 gives an explicit separating polynomial whenever a realizable tie count lies between two thresholds. The argument for the separation is short once the criterion is in place.

## Circuits and optimization

[Hertrich and Loho](https://arxiv.org/abs/2411.03006) connect rectifier networks and virtual extended formulations. [Barez](https://hexagonmath.org/pdf/2611.01434v1) gives a constructive result for matching. [Black, Hertrich, Kober, Loho and Stargalla, Corollary 1.2](https://hexagonmath.org/pdf/2612.00451v1#page=4) and [Kolman, Koreček and Tiwary, Theorem 5.1](https://arxiv.org/pdf/2612.21167#page=18) give routes from efficient evaluation or optimization to exact computation over all objectives. The first of those two general results supplies the converse in Section 5. The reduction in Theorem 3.2 goes from a guarantee restricted to one share to an exact score for a decision problem.

Counting all arithmetic operations, counting additions and forbidding division lead to different comparisons. [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) study subtraction-free complexity. [Black, Hertrich, Kober and Loho](https://arxiv.org/abs/2610.15909) prove exponential lower bounds for almost all matroid base polytopes. The present bound concerns one fixed polynomial-time word test, allows arbitrary division by positive intermediates and charges only additions.

## What comes from the earlier studies

[Study 005](../005-weighted-counts/README.md) gives the conditional factor-two result on all positive prices. [Study 008](../008-additions-and-comparisons/README.md) already contains the family, the hard formulas, the exponent and the method for restricting a network to an exposed face. The exponent here is the same. A lower bound over all inputs can disappear under a promise. For instance, the four-term [example](README.md#a-small-example-where-the-fraction-matters) has a very short estimate at some shares which fails at others.

The new application uses both unused tails of the original format to keep enough maximizers while preserving an arbitrary objective on a smaller formula. Passing to the residual network then recovers its support function with no additional comparisons. This yields a bound even at a single exponentially small share, with no bound on total circuit size or on the finite factor. The SAT switch and the use of four score values are a separate finite reduction.

## Scope of the search

I checked sources under subtraction-free circuits and rational additive complexity, weighted counting under promises, maximum probability and min-entropy, tropical approximation, lopsidedness, logarithmic limit sets, support functions and virtual extended formulations. I found no earlier proof combining the arbitrary-share circuit characterization with this lower bound, or an earlier statement of the lower bound on this promise. The geometric steps have substantial precedents. An equivalent result phrased in a different model could still have escaped this search.
