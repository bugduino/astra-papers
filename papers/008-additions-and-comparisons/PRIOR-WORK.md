# Prior work on counting additions and comparisons

[Study 008](README.md) · [Paper](paper.pdf) · 18 December 2026

I looked for a result that already gave either lower bound in the paper. The key questions were which functions the circuit has to compute, which operations are free, and how the family is specified. The strongest comparison I found on the network side gives exponential examples by counting. The important extra property here is that one efficient membership test defines the family at every length.

## Support functions and signed networks

| Work | What carries over and where the models differ |
| --- | --- |
| [Hertrich and Loho, Neural Networks and (Virtual) Extended Formulations](https://arxiv.org/abs/2411.03006) | Their connection between optimization networks and polyhedral representations is central. Ordinary extension complexity is useful for restricted networks. For general networks they give a lower bound via virtual extension complexity. A large ordinary extension complexity alone does not give the bound needed here. |
| [Black, Hertrich, Kober and Loho, Two Linear Programs are Better than One](https://arxiv.org/abs/2610.15909) | Their counting argument yields exponential virtual extension complexity for almost all matroid base polytopes. It also shows why the distinction between ordinary and virtual extensions matters. The counting argument does not give a single polynomial-time word test for such a sequence. I make no claim of the first superlinear lower bound for general networks. |
| [Hertrich and Stargalla, Tropical Circuits with Scalar Multiplication Gates](https://arxiv.org/abs/2607.11540) | They give exponential bounds for directed spanning trees and bipartite perfect matchings using maximum, addition and multiplication by positive scalars. Negating an arbitrary computed intermediate is free in the signed model here. |
| [Kolman, Koreček and Tiwary, Theorem 5.1](https://arxiv.org/pdf/2612.21167#page=18) and [Black, Hertrich, Kober, Loho and Stargalla](https://hexagonmath.org/pdf/2612.00451v1) | These works give upper bounds from efficient optimization. Testing a proposed word asks less than finding the best word for each objective. A polynomial upper bound is also consistent with the exponents in Study 008. |
| [Hertrich, Kober and Loho, Arithmetic Circuits and Neural Networks for Regular Matroids](https://arxiv.org/abs/2511.02406) | This is an important constructive comparison for structured matroid families. Here the existence proof searches over short descriptions of measurements inside one binary language. |
| [Krishnan and Mossel, Depth Lower Bounds for ReLU Networks with Binary Inputs](https://arxiv.org/abs/2606.18540) | In Study 008 the feasible words are binary. The network input is a vector of arbitrary real prices. The cost is the number of scalar comparisons with no depth restriction. |

## Positive circuits and additive complexity

- [Kirkpatrick and Kedem, Addition Requirements for Rational Functions](https://doi.org/10.1137/0206015) study the number of additions for exact rational functions. In the present problem any positive rational function in the prescribed multiplicative band is a valid output. Substituting exponentially scaled inputs gives the same support function for all such outputs.
- [Rivest and Van De Wiele](https://people.csail.mit.edu/rivest/pubs/RVW79.pdf) investigate the additive cost of zero-one polynomials over integer polynomials. Here arbitrary positive real constants and intermediate quotients are allowed, as is multiplicative approximation.
- [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) study subtraction-free algorithms and separations. Counting total arithmetic cost alone does not bound how much of that cost must be addition.
- [Jukna, Seiwert and Sergeev](https://web.vu.lt/mif/s.jukna/ftp/recip-eccc.pdf) distinguish reciprocal inputs and restricted division models. An internal quotient can involve earlier sums on both sides. The signed proof allows both signs after any comparison.
- [Study 005](../005-weighted-counts/README.md) treats the relation between digital and weighted computation. [Study 006](../006-depth-and-degree/README.md) gives an $\Omega(N\log N)$ addition bound, together with independent conclusions for depth, formulas and degree. The larger exponent here uses a different family. In particular the bounded-occurrence CNF properties of Study 006 are not asserted for the table language.

## Sparse spans, rank and sampling

I compared the sparse condition in Section 3 with [Dvir, Golovnev and Weinstein on linear data structures and rigidity](https://arxiv.org/abs/1811.02725), [Kumar and Volk on matrix factorization](https://arxiv.org/abs/1904.01182) and [Hambardzumyan and coauthors on spiky rank](https://arxiv.org/abs/2602.23503). A lower bound against one matrix factorization, or against a fixed shallow circuit, would need another step to handle the choices made after successive restrictions. Here the generator matrix can be any short real matrix with few nonzeros per column. Its rows may lie outside the kernel. What has to be small is the dimension of the intersection of its row span with the kernel. The local estimate controls all these choices at once.

The folded rank estimate uses [Guruswami and Kopparty](https://www.math.utoronto.ca/swastik/subspace-designs.pdf) and [Forbes and Guruswami, Theorem 2.8](https://arxiv.org/pdf/1411.7455#page=15). The proof includes the transfer to a single integer array that works against all real subspaces. It proves the folded bound over extension fields, then reduces real subspaces using a valuation ring. The counting arguments use [Rónyai, Babai and Ganapathy](https://doi.org/10.1090/S0894-0347-01-00367-8) and polynomial interpolation. In the local count, a Gram matrix supplies a common denominator after choosing coordinates that detect the kernel.

The sampling argument is related to [Vapnik and Chervonenkis](https://doi.org/10.1137/1116025). It uses an auxiliary array and counts how many positions of a selector are forced. A polynomial zero-pattern bound makes one labeling work for all the quotient spaces. The singleton-neighbor argument for the row and column checks is familiar from coding theory. Compare [Sipser and Spielman](https://doi.org/10.1109/18.556667). I don't claim a new coding principle.

Related work on eliminating nonlinear gates includes [Braulov and coauthors on multiplicative complexity](https://arxiv.org/abs/2612.22834). They charge AND gates with free binary linear operations. A real rectifier can be eliminated by a direction in which its preactivation has a strict sign. This is the property used by the ordered restrictions here.

## The SAT construction

The integer Hankel calculation is evaluation and interpolation. Compare [Ju and Solomonik on bilinear convolution algorithms](https://arxiv.org/abs/1910.13367). The five-product rule is a zeta transform, product and inversion on the poset with a bottom element and four leaves. Related techniques appear in the [covering product of Björklund and coauthors](https://arxiv.org/abs/cs/0611101) and [poset inversion of Kaski, Kohonen and Westerbäck](https://arxiv.org/abs/1603.03889).

The application here uses distinct equal-sized supports and their complements. Different labels contribute zero to each other's outputs. Each label separately sees a full uniform grid of coefficients, even when different labels reuse a bank entry. The small failure fraction for one list lets all labels share the bank. This is the step that connects the rank argument to the formula length. The resulting exponent uses only the integer identities proved in the paper.

## Assessment

The contribution I see is the block removal argument together with short measurements that meet its hypotheses, and the way correlated measurements fit into the fixed flagged SAT language. The two results have separate quantifiers. One is for all sufficiently large binary lengths with a single verifier. The other is for every sufficiently large formula length with the stated loss in the exponent.

I searched arXiv, ECCC, Hexagon, conference and journal records and author manuscripts. I checked terminology around rational additive complexity, subtraction-free division, signed tropical circuits, support-function representation, unrestricted ReLU size, virtual extensions, linear decision trees, sparse dictionaries, rigidity, subspace designs, polynomial patterns, sampling, convolution and tensor packing. I followed comparisons across these areas because the same cost can have different names. I found no prior theorem giving either combination of family, model and quantitative bound. This is a literature assessment. An earlier proof in different terminology or an implication from a more general theorem could change it.
