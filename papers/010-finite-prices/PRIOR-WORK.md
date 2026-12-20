# Study 010 · What I believe is new

[Paper](paper.pdf) · [Study](README.md) · [Statement guide](lean/STATEMENTS.md)

Reviewed 20 December 2026.

## The question I compared

Can I choose a distribution of finite prices before I see the circuit and prove that every circuit within a given budget passes only an exponentially or stretched-exponentially small fraction of my tests? The distribution may depend on length and size budget. A separate bad input for each circuit would leave open the possibility that each one passes almost all tests.

I looked for the same conclusion for **one scalar weighted count**, arbitrary positive real constants, internal division, unrestricted sharing and a separate count of additions. I also checked depth and formula results, exact support functions with signed linear gates, and results on the ingredients of the construction. The price distribution is deliberately constructed. The theorem says nothing about typical market prices or about uniform draws from a box.

## The closest comparisons

| Earlier study | What changes here |
| --- | --- |
| [005](../005-weighted-counts/README.md) and [006](../006-depth-and-degree/README.md) | These concern global approximation, numerator representations and depth. Here the circuit has no accuracy requirement away from its own success set. The cost of the complete positive circuit matters. |
| [008](../008-additions-and-comparisons/README.md) | The logarithmic loss for checked tables drops from three powers to two on a **revised table family**. For **the identical flagged SAT family** the addition exponent improves from $\log_{100}256$ to $\log_{48}108$, with an arbitrarily small loss in each case. The finite distribution adds a success bound for each fixed circuit under a size budget. Requiring accuracy everywhere recovers size-independent lower bounds. |
| [009](../009-one-share/README.md) | There the circuit has to succeed at every point satisfying an exact promise on the largest share. Here the circuit can choose where it succeeds. These are different restrictions on the test. |

I regard the finite success theorem as the main contribution. The proof combines a count of the words still recoverable after a sequence of readings, repair of missing columns while controlling the **total** support, and short descriptions for the tests. The SAT construction makes two tests fit into one encoded formula, with a different probability exponent for each resource. Section 11 also counts the comparisons that cease to vary in disjoint intervals of lexicographic readings.

## Arithmetic and tropical circuits

- [Schnorr, A lower bound on the number of additions in monotone computations](https://web.vu.lt/mif/s.jukna/tropical/schnorr.pdf) studies addition and multiplication with positive rational constants. A proof for monotone polynomial computation has to overcome a further difficulty here. Division can make slopes subtract in logarithmic coordinates.
- [Kirkpatrick and Kedem, Addition Requirements for Rational Functions](https://epubs.siam.org/doi/abs/10.1137/0206015) use independence of rational functions to lower-bound addition and subtraction counts for exact computation. Our hypothesis permits even a very loose multiplicative estimate on just some inputs.
- [Fomin, Grigoriev and Koshevoy](https://arxiv.org/abs/1307.8425) study subtraction-free algorithms including division. [Hertrich, Kober and Loho](https://arxiv.org/abs/2511.02406) connect arithmetic circuits and signed tropicalization for regular matroids. The operation set and logarithmic limit are established tools. A limit along rays alone does not control how many **finite** tests a circuit passes.
- [Jukna, Seiwert and Sergeev](https://eccc.weizmann.ac.il/report/2020/178/) study reciprocal inputs. A quotient of two intermediate functions can do more than introduce a reciprocal variable. [Jukna and Seiwert](https://arxiv.org/abs/2012.12831) study approximation of optimization by pure dynamic programming. [Hertrich and Stargalla](https://arxiv.org/abs/2607.11540) count maxima with positive scalar gates. In our exact support bound arbitrary signed linear operations are free. Arguments requiring convexity at every gate lose that hypothesis.

## Comparisons, networks and depth

- [Hertrich and Loho](https://arxiv.org/abs/2411.03006) introduce virtual extension complexity in studying general networks. [Black, Hertrich, Kober and Loho](https://arxiv.org/abs/2610.15909), in particular Corollary 1.5, show the power of subtraction for the tropical permanent. [Barez](https://hexagonmath.org/pdf/2611.01434v1) constructs exact matching networks. Neither exact representability nor a polynomial upper bound rules out the superlinear lower bounds considered here.
- [Black, Hertrich, Kober, Loho and Stargalla](https://hexagonmath.org/pdf/2612.00451v1) give an evaluation-to-network simulation under hypotheses on the function. [Kolman, Koreček and Tiwary](https://arxiv.org/abs/2612.21167) study virtual extended formulations from efficient optimization. Testing the validity of one proposed word is a weaker requirement than optimizing over all valid words. The distinction matters for both families here.
- [Haase, Hertrich and Loho](https://arxiv.org/abs/2302.12553) study hidden-layer depth with integral weights. [Krishnan and Mossel](https://arxiv.org/abs/2606.18540) consider binary inputs, and [Myrisiotis](https://arxiv.org/abs/2610.38281) studies exact maximum computation. Our depth result counts every binary arithmetic operation. The inputs to that circuit are positive weights with integer logarithms. The signed comparison result concerns exact support on the full real space.
- [Brent, The parallel evaluation of general arithmetic expressions](https://maths-people.anu.edu.au/brent/pub/pub022.html) is a classical antecedent for logarithmic balancing. Here the specific step is to bound the number of leaves needed to express a translation and its two optional bounds after pushing signs through the transformed expression.

## Linear algebra, walks and encoding

- [Guruswami and Kopparty](https://www.math.utoronto.ca/swastik/subspace-designs.pdf) and [Forbes and Guruswami](https://arxiv.org/abs/1411.7455) supply the algebraic background for folded matrices and rank condensers. The real-field transfer and grid count for short descriptions build on 008. The additional condition here concerns total support after erasures.
- [Kumar and Volk](https://arxiv.org/abs/1904.01182) study products of sparse matrices. [Hambardzumyan and collaborators](https://arxiv.org/abs/2602.23503) relate spiky rank, rigidity and depth-two networks. Section 7 bounds the dimension of an intersection with a sparse span. Applying this bound to other matrix or network models would require a further reduction.
- [Reingold, Vadhan and Wigderson](https://arxiv.org/abs/math/0406038) give the zig-zag product. [Golowich](https://arxiv.org/abs/2306.07551) gives explicit constant-degree lossless expanders. Section 5 uses fixed local tables and products of walks to obtain small checks with a particular erasure-repair guarantee. The constants are impractical.
- [Hardt and Moitra](https://proceedings.mlr.press/v30/Hardt13.html) discuss radial isotropic position. [Garg, Lee, Song and Srivastava](https://arxiv.org/abs/1704.03864) give a matrix Chernoff bound on expander walks. Section 6 uses a coarse normalization for disjoint bases, a moment estimate within one vertex and a scalar walk estimate across vertices. The transform belongs to the analysis and need never be found by the sampler.
- For the extension problem I use the standard [NP-completeness of 3-SAT](https://theory.cs.princeton.edu/complexity/NPchap.pdf). The separate formula field of the table supports that reduction. The bound for the flagged SAT family has to pay for compiling the checks themselves, including assignment positions, clauses and the width of every literal index.

## Search coverage and limits

I searched general web indexes, arXiv titles, abstracts and full text, ECCC reports, author manuscripts and recent preprints. I followed related work under rational additive complexity, monotone and subtraction-free computation, reciprocal inputs, tropical approximation with subtraction, approximate weighted counting, average-case circuit lower bounds, partial success, support functions, ReLU size and depth, virtual extended formulations, sparse factorization, rigidity, subspace designs, expander walks and formula balancing.

I found no prior theorem giving the same guarantees after matching the family, operations, approximation event, quantifiers and uniformity. This is my assessment of the available literature. Another formulation or a recent manuscript could change it. I'd appreciate a pointer to any result I missed.
