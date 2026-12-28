# Monotone circuits for clique and approximate matching

**William Bergamo** · Independent Researcher

Study 020 · 28 December 2026 · Version 2 · Research preprint · No peer review

[Paper](paper.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.monotone-circuits-clique-matchingv2) · [DOI](https://doi.org/10.83249/4haa-t993) · [Hexagon v2](https://hexagonmath.org/2612.10415v2) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Full Lean proofs of main results](lean/README.md) · [Finite checks](code/README.md) · [BibTeX](CITATION.bib)

To cite the current paper, use the [DOI](https://doi.org/10.83249/4haa-t993) and specify version 2. The [BibTeX file](CITATION.bib) has separate entries for both versions. The original paper remains available on [alphaXiv v1](https://www.alphaxiv.org/abs/2612.monotone-circuits-clique-matchingv1) and [Hexagon v1](https://hexagonmath.org/2612.10415v1).

## How much does it help to leave a gap?

Suppose a graph is guaranteed either to contain five mutually adjacent vertices or to be bipartite. You can split the vertices into two nearly equal parts and look for a triangle inside either part. At least three of the five vertices must land together. A bipartite graph has no triangle anywhere. The promise has made the search easier.

I wanted to know how much better a circuit could do by reusing the results of smaller tests. Each gate can take two real numbers and apply any function that never decreases when either input increases. This includes Boolean AND and OR. Circuits are deterministic and the cost is the number of operation gates.

## What the two bounds say

**Clique versus coloring.** On $N$ vertices, accept graphs containing a clique of size $k$ and reject all graphs colorable with $c$ colors. For each fixed $0<\delta<1$ and $2\le c<k\le N^{1-\delta}$, Theorem 1.1 determines the logarithm of the minimum size uniformly.

$$
\log_2 s_{\min} = \log_2 k+(c+1)\log_2(N/k)+o((c+1)\log_2(N/k)).
$$

For two colors and $k$ of order $\sqrt N$, this gives $N^{2+o(1)}$ gates. For $c=k-1$, even deciding clique on every graph has the same leading exponent as listing every candidate clique. The estimate leaves room for multiplicative savings in circuit size.

**Approximate matching.** Take a bipartite graph with $n$ vertices on each side. Accept every graph with a perfect matching and reject every graph whose maximum matching has fewer than $\gamma n$ edges. For any fixed $0<\gamma<1$ and any fixed $\eta>0$, Corollary 9.2 gives at least $2^{n^{1-\eta}}$ gates for all sufficiently large $n$. This includes the half-size gap. The input has $n^2$ possible edges. A linear exponent in $n$ remains beyond this argument for the gap.

## How the proof works

Run the same circuit on a positive graph and a negative one. A strict difference at the output has to come from at least one child. Following such differences leads to an edge present only on the positive side. Shared gates make this search a directed acyclic graph. The key is to count each shared node once, even though many paths may reach it.

Section 2 gives the direct proof for a fixed number of colors. Sections 3–7 build the general search argument. Section 8 applies it to clique. Section 9 handles matching by sampling vertices and then avoiding forbidden edges. The proof only needs constant success in the sampling step.

The results concern monotone circuits. They give no lower bound for unrestricted Boolean circuits and do not resolve P versus NP.

## Verification and authorship

Version 2 keeps the circuit bounds unchanged. Lean 4 now proves every theorem, Proposition 2.1 and Corollary 9.2, from the sampling constructions through the two circuit bounds. The matching proof includes the full graph promise. The clique proof takes the minimum over circuits on simple graphs and covers both Boolean and real gates.

The [proof guide](lean/README.md) maps the numbered statements to Lean. The restoration proof in Lemma 6.7 uses a different schedule after the first step. For Lemma 7.2 the sharp query estimate is formalized with stronger starting assumptions and a spread law on the available rows. The uniform subset assertion has a written proof. The main lifting theorems use a separate, fully formalized argument with a weaker cost estimate.

Eleven Python scripts check finite examples. To build the [paper](paper.pdf), run pdfLaTeX on [paper.tex](paper.tex) three times.

I set the research direction, designed and refined the prompts, redirected the investigations and requested independent challenges and improvements. OpenAI Astra produced the mathematical arguments, most of the text and the code under my direction. This preprint has not been peer reviewed.
