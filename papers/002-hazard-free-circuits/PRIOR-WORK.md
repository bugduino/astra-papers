# How the hazard-free circuit bounds compare

[Paper](paper.pdf) · [Study overview](README.md) · Review of 16 December 2026 · Ren comparison added 23 December 2026

## The question

The designer receives a Boolean circuit and an integer $k$. The designer does **not** receive a list of positions that might be unstable. A single output circuit must work for all placements of up to $k$ unstable inputs. It must return a stable value whenever all Boolean completions agree.

Ikenmeyer, Komarath, Lenzen, Lysikov, Mokhov and Sreenivasaiah ask in [Section 7, page 17 of the 2019 journal paper](https://pure.mpg.de/rest/items/item_3156214_2/component/file_3339772/content?download=true#page=17) whether size can be bounded by a function of $k$ times a fixed polynomial in the input length and the original Boolean complexity. I use the [journal version](https://doi.org/10.1145/3320123) because it explicitly includes $L(f_n)$ in the polynomial. The [earlier preprint, page 17](https://arxiv.org/pdf/1711.01904#page=17) writes only $`\phi(k)\,\mathrm{poly}(n)`$. A bound independent of ordinary Boolean complexity cannot hold for arbitrary functions, even when every input is stable.

Theorem 2 gives such a bound. Starting with an optimal circuit and counting input nodes as well as gates adds at most $n+2$ nodes to the ordinary gate count. Expanding signed literals into inputs and negations adds at most $n$ more. These changes do not affect the required quantifiers. Theorem 1 further gives single-exponential dependence on $k$ and a deterministic generation algorithm.

## Ren and the single-exponential question

Jiachen Ren, [*Fixed-parameter hazard-free circuits*](https://doi.org/10.5281/zenodo.25390094), 18 December 2026, Theorem 1 and Sections 5–6, especially page 8, treats the same design problem. Both constructions allow the unstable bits to occur anywhere. Both use a single circuit with shared gates, and both give an affirmative answer to the fixed-parameter size question. For $k=0$ the original circuit suffices. For $1\le k\le n$ the bounds are as follows.

| Construction | Size | Deterministic construction time |
| --- | --- | --- |
| Ren, Theorem 1 | $2^{O(k\log(k+2))}(n+s+2)^{O(1)}$ | $2^{O(k\log(k+2))}(n+s+2)^{O(1)}$ |
| Study 002, Theorem 1 | $2^{O(k)}(n+1)^{O(1)}(s+1)$ | $2^{O(k)}(n+s+1)^{O(1)}$ |

Ren's equation (8) is linear in source size $s$ for fixed $n,k$. His Lemma 4 reuses tests of address bits within a block. For $d=1+\lfloor\log_2 n\rfloor$ each block extension uses $R=8d+1$ continuation copies. The two successive refinements have $B=1+(2k+1)d$ choices per step. The gate estimate contains $B^{2k}R^{2k+1}$. In Section 5 the exponent $q=4k+1$ of the logarithmic factor gives a cost of order $q^{O(q)}$ after extracting a polynomial in $n$. The same enumeration supports his deterministic bit-time estimate.

In our construction a branch repairs a covered disagreement by parity or goes to a state with a smaller remaining allowance. The state keeps the current coloring indices and counters. No copy of the earlier sequence of repairs is needed. The count in [Section 7](paper.pdf#page=9) multiplies the number of distinct states by the new work in one state. The restricted decoder bound in Ren's Section 6 assumes access only to the specified test replies, allowing adversarial answers where the promise is silent. The circuits here also use the input literals.

For polynomial-size source families, Ren's estimate is polynomial when $k\log(k+2)=O(\log n)$, for example $k=O(\log n/\log\log n)$ as $n$ grows. His page 8 asks whether the parameter factor can be reduced to $2^{O(k)}$. Theorem 1 here gives this factor, hence polynomial size and time throughout $k=O(\log n)$. To infer polynomial-time uniformity of the resulting family, assume a polynomial-time uniform source family and a polynomial-time computable budget. At $k=\Theta(\log n)$ the respective upper estimates are $n^{O(\log\log n)}$ and $n^{O(1)}$. The first estimate alone cannot establish that the construction needs superpolynomial cost.

Ren reports Lean checks of endpoint identities and an explicit gate bound on page 8. His printing time is a written argument. For Study 002, [the Lean proof](lean/STATEMENTS.md) covers the pointer machine of Appendix A and its [simulation on eight binary stacks](lean/StackTable.lean#L116) in Appendix B, including the complete input and output. Neither the comparison between papers nor the literature review is a Lean theorem.

## Other related work

| Source | What it establishes | Why the comparison matters |
| --- | --- | --- |
| [Ikenmeyer et al., JACM 2019](https://doi.org/10.1145/3320123), Corollary 1.10 and Theorem 5.3 | An upper bound of $(\mathrm e n/k)^{2k}(\lvert C\rvert+7)$ gates with a depth guarantee. | For each fixed $k$ this bound is polynomial. The exponent in this estimate grows with $k$. The present paper controls size without claiming the earlier depth guarantee. |
| [Jukna, SIAM Journal on Discrete Mathematics 2021](https://doi.org/10.1137/20M1355240) | A characterization of full hazard-freeness in De Morgan circuits by the production of prime implicants and prime implicates. | The characterization does not bound the cost of transforming an arbitrary circuit when only the number of unstable inputs is bounded. |
| [Bund, Lenzen and Medina, ITCS 2022](https://doi.org/10.4230/LIPIcs.ITCS.2022.32), Theorem 27 | Efficient implementations of finite-state transducers, including a bound with limited instability. | The authors [identify the general fixed-parameter question as open](https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.32/LIPIcs.ITCS.2022.32.pdf#page=7). Their construction depends on the state space and symbol width. A general circuit of small size need not be given as a small transducer. |
| [Ikenmeyer, Komarath and Saurabh, ITCS 2023](https://doi.org/10.4230/LIPIcs.ITCS.2023.74), Proposition 32 and Theorem 34 | A restricted hazard-free communication game and a formula construction with size factor $4^k(\sum_{i=0}^k\binom ni)^2$. | Their protocol communicates locations. The present construction can forget those locations by sharing a separator among several histories. This reuse matters for circuit size. |
| [London Arazi and Shpilka, ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.115) and [Obuchi, December 2026](https://doi.org/10.5281/zenodo.24968881) | Results on hazard-free formula complexity, including lower bounds and composition. | A bound in terms of formula size need not be polynomial in the original circuit size. Formula lower bounds do not directly rule out reuse of a subcircuit. |
| [Benson et al., Hazard-free Decision Trees](https://arxiv.org/abs/2501.00831) | Query and decision-tree complexity under uncertainty. | A procedure allowed to query an input for its value, including an unknown answer, uses a different computational resource. The circuits here have no gate testing whether a bit is unstable. |

For a concrete comparison take $k=\lceil\log_2 n\rceil$. The logarithm of the 2019 size factor grows on the order of $(\log n)^2$. The logarithm of the factor in Theorem 1 grows at most on the order of $\log n$. This compares two guarantees. It is not a lower bound against all other constructions.

## Formalizations also checked

- [KBitHazardFreeMuxCompiler.lean](https://github.com/joshlf/pnp/blob/df177985e432adca248f03cf32de1eb8bacbcdf9/PNP/KBitHazardFreeMuxCompiler.lean) treats the known-position case and the unrestricted-placement case separately. For positive $n,k$, the size estimate in `compileKBitHazardFree_spec` contains $n^{2k}$. The single list of possible positions in the known-position theorem cannot be supplied in the problem considered here.
- [LimitedHazard.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/other/lipics-itcs-2023-74/Papers/lipics_itcs_2023_74/LimitedHazard.lean) formalizes the limited-hazard formula theorem of ITCS 2023. The [Lean development in this study](lean/README.md) checks an independent circuit-size argument with different quantifiers and a fixed polynomial exponent.

## Search limits

The review searched arXiv, ECCC, proceedings, OpenAlex citation records, DataCite, Zenodo and public GitHub sources. Search terms included fixed-parameter tractability, bounded and limited hazard-freeness, Kleene circuits, unstable inputs, metastability containment and hazard-free Karchmer–Wigderson games. It checked the distinction between shared circuits and formulas and between known and unknown locations of unstable bits.

The original search also followed citations to the 2019 journal paper, the 2023 communication game and the 2025 formula paper. The comparison above refers to the [18 December record](https://doi.org/10.5281/zenodo.25390094). On 23 December the [DataCite version list](https://api.datacite.org/dois/10.5281/zenodo.25390093) linked that version alone. This was a targeted update. New or differently titled manuscripts may be missing from the indexes.
