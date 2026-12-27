# What changes when the circuit has small separators?

## The earlier SAT results

The precise object matters here. The circuit receives positive weights for bit positions. The polynomial sums over every accepted formula and assignment of that encoded length. The width is measured on the graph of arithmetic operations. It places no limit on the incidence graph of any CNF inside the sum.

- [005](../005-weighted-counts/README.md) considers uniform conversions and a common numerator. The present theorem is nonuniform and uses the signed limiting graph directly.
- [006](../006-depth-and-degree/README.md) uses sparse constraints and signed formula balancing. [010](../010-finite-prices/README.md) already gives an exponential formula bound on this SAT family. Section 7 explains how formula arguments also account for separate counts by collapsing regions with no charged gate. A circuit with sharing can reuse the same region many times.
- [008](../008-additions-and-comparisons/README.md) allows more general comparisons for a related bound. [009](../009-one-share/README.md) tests just one exact largest share. Here the factor must hold everywhere and the parity equations use integral slopes.
- [012, Theorem 1.1](../012-weighted-sat/paper.pdf) bounds both counts separately with arbitrary sharing. This paper obtains an exponential order at bounded width and a quantitative bound for growing width. It leaves 012’s unrestricted and random-input results in place.

## Graphs, codes and formulas

[Jansen and Sarma, Theorem 3.1](https://arxiv.org/pdf/0910.1427#page=4) simulate multiplicatively disjoint circuits with formulas. General sharing, internal division, controlling a single count and the dependence on bag size all matter here. [Gál and Jang](https://www.cs.utexas.edu/~panni/spira.pdf) treat Boolean separators. Their finite wire alphabet is important. [Hertrich and Stargalla](https://arxiv.org/abs/2607.11540) consider tropical circuits with scalar multiplication. Allowing an intermediate quotient introduces signed differences of computed values. [Mohamed’s matroid result](https://ruwad.io/papers/matroids-branch-width.pdf) measures the branch-width of a target matroid.

The local dimension charge appears in [Kashyap’s equations (4) and (5)](https://arxiv.org/pdf/0711.1383) for the shortened dependency code. See also [Kashyap, Theorem 4.2 and Proposition 6.8](https://arxiv.org/pdf/0805.2199). Here that code is defined on equations, then mapped to a different code on price coordinates. A single price may be used everywhere without contributing a graph vertex. The proof needs the same cut to work after every sequence of row deletions, with the two sets of marks paying for different gates.

The median construction in Section 6 has a close analogue in [Vassilevska Williams and Williams, Theorem 2.8 and Claim 2.9](https://theory.stanford.edu/~virgi/stoc09-full.pdf#page=6). Their rectangular permanent assigns distinct columns. Here repeated addresses are legal and must share the same assignment bit without multiplying its weight twice. [Björklund, Husfeldt and Koivisto](https://www.cs.helsinki.fi/u/mkhkoivi/publications/sicomp-2009.pdf) give algorithms for weighted set partitions using inclusion–exclusion. The formula here is positive and pays for all repeated subexpressions.

I found no prior theorem giving both single-count inequalities on the original internal graph in this model. I would especially welcome references on shared rational circuits with separators or code images under successive restrictions.
