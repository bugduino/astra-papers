# Certifying and computing binary matrix products under arbitrary storage

**William Bergamo** · Study 025 · Research preprint · 2 January 2027 · Version 1 · Not peer reviewed

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2701.binary-matrix-products-arbitrary-storage) · [DOI](https://doi.org/10.83249/ameg-za97) · [Hexagon v1](https://hexagonmath.org/2701.01609v1) · [LaTeX](paper.tex) · [Partial Lean verification](lean/README.md) · [Python checks](code/README.md) · [Prior work](PRIOR-WORK.md) · [BibTeX](CITATION.bib)

## How much of a matrix do you have to read?

Imagine a square grid of bits. You may store it in any lossless format before seeing a list of queries. Each query picks columns, and for each row you return the parity of the selected entries. Together these answers form a matrix product over the binary field.

Suppose someone who knows the entire grid points you to a set of stored bits. If every grid matching those bits gives the same answer, you have a *certificate*. A decoder must decide what to read using the query and the values it has already seen.

One extra number makes the difference visible. Store the number of ones. Showing where all the ones are proves the rest are zeros. Showing all the zeros works too. Choosing the smaller group takes at most half the grid, but a decoder has to find those positions.

## Results

Write $m=n^2$ for the number of matrix bits, $w$ for the batch width and $r$ for the extra storage. The matrix and query are independent and uniform. The storage rule can be nonlinear.

* **One or more queries.** Except with probability exponentially small in $nw$, even certificates require $\Omega(m \cdot nw/(r+nw))$ bits. At most $r$ preselected bits, capped at $m/16$, are free. In particular one query with $O(n)$ extra bits already costs a constant fraction of the grid.
* **Wider batches.** For any fixed small positive $\varepsilon$, once $w$ is sufficiently large and $r\le\gamma_\varepsilon nw$, the two lower bounds rise to $(1/2-\varepsilon)m$ for certificates and $(1-\varepsilon)m$ for everywhere-correct decoders, with exponentially small exceptions. All $r$ extra bits may be free. Width logarithmic in $1/\varepsilon$ suffices for decoders.
* **No extra bits.** Even certificates need nearly all the bits for sufficiently wide batches. A single additional flag can already prevent an exponential tail at half the grid.

[Study 023](../023-sharp-probe-bounds/README.md) handles prediction and scalar answers with an invertible linear primary basis. This paper allows arbitrary injective storage for exact whole answers. The proof does not give a bounded-error or scalar theorem in that model.

## Checking the argument

Section 2 tracks which vector inputs have a common answer across the remaining matrices. Section 3 converts that estimate into certificate costs. Section 4 explains why decoder paths give a stronger conclusion. The [Lean guide](lean/README.md) separates the 16 checked results from the written arguments. The main theorems have written proofs. Run the finite examples with `python3 -B code/check.py` from this folder. To rebuild the PDF, run `pdflatex -halt-on-error paper.tex` twice, then once more if references change.

I directed the research, wrote and refined the prompts and steered the investigation. OpenAI Astra developed the mathematical arguments, drafted the paper and wrote the code and partial formalization. Separate AI reviews checked the arguments. No human mathematical review is reported.
