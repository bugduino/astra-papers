# Two gate counts for weighted SAT

**Global approximation and one random input**

William Bergamo · Independent Researcher · 26 December 2026 · Version 1

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.two-gate-counts-for-weighted-sat) · [DOI 10.83249/mh6j-4525](https://doi.org/10.83249/mh6j-4525) · [Hexagon v1](https://hexagonmath.org/2612.08531v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean coverage](lean/README.md) · [Python examples](code/verify.py) · [BibTeX](CITATION.bib)

For version 1 please cite [DOI 10.83249/mh6j-4525](https://doi.org/10.83249/mh6j-4525).

## What happens if additions are free?

Give each bit position a positive weight. A satisfying formula and assignment earn the product of the weights at their one bits, including a flag. Sum over every such pair of this length and include one extra term of weight one. The circuit sees the weights. The formula is part of the sum.

A circuit may reuse a result, multiply by arbitrary positive constants or divide by a sum it has computed. Count an addition once even if many other gates use it. Count multiplications and divisions together in a second total.

- **Global approximation.** If the circuit stays within any fixed finite factor for that input length on all positive weights, each total must grow at least as fast as $N^{13/9-\varepsilon}$ for every fixed $\varepsilon>0$. Either lower bound holds with no limit on the other total.
- **One input.** There is a way to sample a single vector of integer log weights before seeing the circuit. With at most $N^{4/3-\varepsilon}$ products and quotients the probability of being within $2^N$ in base-two log units is at most $2^{-N^{8/9-\varepsilon}}$. The same holds for that many additions if the sampler is given a polynomial ceiling on products and quotients. Theorem 1.2 gives the full tradeoff.

The sampler writes log weights in polynomial time. The weights themselves can require vastly more bits. These fixed powers leave larger polynomial sizes open. The result gives no separation of P and NP.

## Related work on circuit width

[Study 017](../017-weighted-sat-treewidth/README.md) keeps exactly this encoding and the global accuracy condition. If the graph of internal gates has bounded treewidth, each count must be exponential in $N/\log N$. An exact formula matches that order. The unrestricted bounds and single-input test here need no such width hypothesis.

## Reading the argument

For the three words 00, 10 and 01, the sum is $1+x+y$. If $x=2^{7t}$ and $y=2^{3t}$ then the log sum divided by $t$ approaches 7, the score of word 10. Large prices let us read choices from approximate values.

Section 3 constructs a formula which hides data behind a matrix product. Section 4 shows that to keep several choices alive, a circuit typically has to discard many alternatives from its lists. Otherwise it would give a short description of independent equations for a random matrix. Section 5 keeps two possible winners alive for the global theorem. Sections 6 and 7 combine the tests into one actual input and bound the chance of guessing the hidden data.

## Reproduce the checks

Use a TeX Live installation with pdfLaTeX, Latin Modern, microtype, mathtools and the standard LaTeX packages. Run from this directory. The clean build used pdfTeX 1.40.22. Different TeX versions can change the PDF bytes.

```sh
mkdir -p build
cp paper.tex build/
(cd build && pdflatex -no-shell-escape -halt-on-error paper.tex && pdflatex -no-shell-escape -halt-on-error paper.tex && pdflatex -no-shell-escape -halt-on-error paper.tex)
cmp build/paper.pdf paper.pdf
python3 -B code/verify.py > build/check.txt
diff -u code/expected.txt build/check.txt
```

The Python checks use the standard library and Python 3.10.12 with assertions on. They test recovery of parity readings after switches, representative changes under permutations, a small sequential decoder, an adaptive probability bound, exact margins and all 4,096 ordered triples of binary checks on four bits. These are small examples. They do not generate the asymptotic SAT distribution.

The [Lean guide](lean/README.md) gives the commands, hypotheses and gaps for 21 individual statements. Lean proves an adaptive probability bound in a finite tree model. The link to the circuit and both main theorems rely on the written proofs.

## Authorship and review

William Bergamo directed the investigation and chose to combine the two questions. OpenAI Astra in Codex developed the arguments, conducted literature searches, wrote the manuscript and produced the code and partial Lean proofs. This is a research preprint. It has not been peer reviewed.
