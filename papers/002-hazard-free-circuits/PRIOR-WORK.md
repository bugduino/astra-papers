# Where the new bound enters

[Paper](paper.pdf) · [Study overview](README.md) · Literature review through 16 December 2026

## The question

The designer receives a Boolean circuit and an integer $k$. The designer does **not** receive a list of positions that might be unstable. A single output circuit must work for all placements of up to $k$ unstable inputs. It must return a stable value whenever all Boolean completions agree.

Ikenmeyer, Komarath, Lenzen, Lysikov, Mokhov and Sreenivasaiah ask in [Section 7, page 17 of the 2019 journal paper](https://pure.mpg.de/rest/items/item_3156214_2/component/file_3339772/content?download=true#page=17) whether size can be bounded by a function of $k$ times a fixed polynomial in the input length and the original Boolean complexity. I use the [journal version](https://doi.org/10.1145/3320123) because it explicitly includes $L(f_n)$ in the polynomial. The [earlier preprint, page 17](https://arxiv.org/pdf/1711.01904#page=17) writes only $`\phi(k)\,\mathrm{poly}(n)`$. A bound independent of ordinary Boolean complexity cannot hold for arbitrary functions, even when every input is stable.

Theorem 2 gives such a bound. Starting with an optimal circuit and counting input nodes as well as gates adds at most $n+2$ nodes to the ordinary gate count. Expanding signed literals into inputs and negations adds at most $n$ more. These changes do not affect the required quantifiers. Theorem 1 further gives single-exponential dependence on $k$ and a deterministic generation algorithm.

## Comparing the closest results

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

I also followed the OpenAlex citation records for the 2019 journal paper, the 2023 communication game and the 2025 formula paper. I checked the current statement of the public Lean compiler linked above. The closest unrestricted circuit construction I found still has an exponent of $n$ that depends on $k$.

I found no earlier proof of the general fixed-parameter circuit bound. The improvement I am proposing concerns the dependence on $n$ and $k$. Earlier work already formalizes important results on hazard-free computation. Citation indexes can miss recent or differently described work, and I welcome corrections.
