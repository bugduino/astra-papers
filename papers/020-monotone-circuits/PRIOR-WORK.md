# What changes for clique and matching?

This comparison covers material I could locate through 28 December 2026. I welcome corrections, especially references to equivalent bounds under different names.

## Clique versus coloring

[Alon and Boppana](https://doi.org/10.1007/BF02579196), Lemma 3.13 and Theorem 3.16, already obtain the correct leading exponent for fixed exact Boolean clique. [Błasiok and Meierhöfer](https://doi.org/10.4230/LIPIcs.CCC.2025.4) study a random clique versus a random graph. A graph with no large clique may still need many colors.

The closest comparison for the promise is [de Rezende and Vinyals](https://derezende.github.io/index_files/colourful-sunflowers.pdf), Theorems 1.3 and 2.1 and Lemma 3.1. Their proof using triangle DAGs already works for monotone real gates. With table length $m$, alphabet size $b$ and query width $w$, their lower bound has the form $[m/(Abw\log(mk))]^w$ for $k$ tables. It already gives the leading logarithm for fixed parameters and when $c$ tends to infinity with $c=N^{o(1)}$. When the number of colors grows polynomially, the cost of width in the denominator can change that leading logarithm.

[Claude, Note 000153](https://github.com/anthropics/crypto-notes/blob/main/notes/000153-matching-monotone-exponential/matching-monotone-exponential.pdf), Corollary 5.1, gives $(N/k)^{\Theta(k)}$ for exact Boolean clique over a wider range. This does not specify the coefficient of $k\log(N/k)$ or guarantee that negative graphs are colorable with a prescribed number of colors. [Note 000176](https://github.com/anthropics/crypto-notes/tree/main/notes/000176-lovasz-schrijver-exponential-length), Theorem 7.2, also gives a route to coarse real bounds by grouping local constraints. I make no claim of a first exponential bound.

Theorem 1.1 gives the leading logarithm throughout $2\le c<k\le N^{1-\delta}$ for each fixed $0<\delta<1$. Two regimes need separate arguments.

* Section 2 adapts score compression from [Joshua Nunley, page 8](https://hexagonmath.org/pdf/2612.04373v1#page=8) and the classical approximation method. Deleting a vertex from every surviving large test recovers a factor of $k$ that matters when $c$ is fixed. Counting by union size gives the lower bound $\Omega_c(k(N/(k\log N))^{c+1})$ in this range. Nunley also treats randomization and half-clique. Both are outside the uniform theorem here.
* Sections 7–8 remove the width loss in the lifting exponent and use short lists that preserve nearly all of the pigeonhole width. The tight-set argument builds on [Bauwens and Zimand, Appendix A](https://arxiv.org/abs/2204.01936).

## Approximate matching

[Cavalar and coauthors](https://arxiv.org/abs/2507.16105v2) obtained exponential lower bounds for exact Boolean matching. Note 000153, Theorem 1.1, gives a **stronger** linear exponent for that exact Boolean problem even on a bounded-degree host. Its negative examples can have matching number just one below perfect. Section 6 discusses the limitation for approximation.

[Anup Rao, Theorem 1](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf), also [ECCC revision 5](https://eccc.weizmann.ac.il/report/2026/129/), gives a Boolean bound of $\exp(\Omega(q/\sqrt{k}))$ for matching size at least $k$ versus below $q$. Thus for every fixed fraction the exponent is already at least of order $\sqrt n$ with $n$ vertices per side.

Corollary 9.2 raises the exponent to $n^{1-o(1)}$ for every fixed fraction and permits arbitrary deterministic binary monotone real gates. A random vertex sample only has to hit with constant probability. The much smaller errors needed to handle many nodes come from preparing the row and column distributions separately. The negative tests by small vertex covers are equivalent for this purpose by König's theorem.

## Which lifting statement is used?

[Garg and coauthors](https://theoryofcomputing.org/articles/v016a013/) develop the communication framework. [Lovett and coauthors](https://iuuk.mff.cuni.cz/~iwmertz/papers/lmmpz22.lifting_with_sunflowers.pdf) and [Beame and Koroth](https://arxiv.org/abs/2211.17211) discuss large subcubes. Section 5 concerns Cartesian products of supports in the polynomial regime. It leaves the small logarithmic widths of the counterexamples alone.

A [recent written theorem for a constant partial gadget](https://github.com/napthats/depth-three-vs-monotone/blob/main/paper/Lifting.md) treats linear width. [McGuire's DAG lifting results](https://github.com/shmcg/lifting#dag-like-lifting) involve polynomial calculus degree and changes of gadget. Here the index lookup is total. Theorem 7.1 gives $m^{(1-\varepsilon)w}$ for each fixed loss and each fixed polynomial bound on the number of tables in terms of $m$. Query width counts simultaneously held answers, including a new answer before erasure. In Theorem 7.5 the permitted alphabet exponent depends on the chosen loss and polynomial bound. The leading coefficient tending to one applies to subpolynomial alphabets.

[Roughgarden and Weinstein, Theorem 5.5](https://eccc.weizmann.ac.il/report/2016/055/) state a multicolor simulation result. [Song, Section 4](https://arxiv.org/pdf/2608.01812#page=12) discusses the scope of the earlier proofs and proves a coefficient of $1/100$ for Boolean-valued functions when both $n$ and $b$ are at most $m^{1/1000}$. Our Theorem 7.5 treats total search relations. It allows $n\le m^d$ for each fixed $d\ge 1$ and gives a coefficient of $1-\varepsilon$ for both depth and the logarithm of DAG size, with a corresponding restriction on the alphabet.

## Related formal work

[Cslib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Communication/Lifting/DagLifting/Lifting.html) formalizes the DAG lifting theorem of Garg, Göös, Kamath and Sokolov for CNF search and Resolution width with a specific polynomial block size. The Lean project here proves the stated bounds for total relations over a range of block sizes and derives the circuit bounds. Its only package dependency is Mathlib and the packages Mathlib uses.
