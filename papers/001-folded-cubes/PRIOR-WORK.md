# What appears to be new?

[Study overview](README.md) · [Paper](paper.pdf) · Literature check on 15 December 2026

**Candidate contribution.** For every odd folded cube of dimension $2k+1$ with $k\ge 1$, local recovery and unit singleton capacities imply

$$
2h(W)\le 4^k+2^k.
$$

Here $h$ can be any normalized, monotone, submodular set function on the vertices. In particular it can be the entropy of an arbitrary storage code, even when the recovery rules are nonlinear. The bound matches the established binary construction. The search found no earlier proof of this upper bound for the full family.

## What was already known?

| Source | Relevant result |
| --- | --- |
| [Arbabjolfaei and Kim, 2015](https://arxiv.org/abs/1511.01050) | Background on the connection between storage, guessing games and index coding. |
| [Cameron, Dang and Riis, Proposition 5.9 and Problem 5.11](https://arxiv.org/abs/1410.2405) | Bounds of 10 and 11 for the guessing number of the Clebsch graph, which is the folded 5-cube. |
| [Barg and Zémor, Proposition 4](https://arxiv.org/abs/2110.02378) | The binary storage construction for the higher-dimensional family. Its parity-check matrix is the identity plus the adjacency matrix. |
| [Barg, Schwartz and Yohananov, Proposition 13](https://arxiv.org/abs/2212.12117) | The binary rank formula that determines the size of the construction. |
| [HansBrende/papers, Corollary H4](https://github.com/HansBrende/papers/blob/81174b522cec957b19f0dcbf9a75b088ec647fce/Curved-Motion-Depth-Reduction-and-Storage-Codes-for-Matrix-Transposition-on-Tapes/paper/sections/codes.tex#L236-L252) · 23 October 2026 | A polymatroid bound and an exact value of 10 on the Clebsch graph. |
| [Oli-Research, folded 5-cube](https://github.com/skishore23/Oli-Research/blob/04588e71e3aec4d531db25192f886e4599f5724b/studies/folded-cube-storage/README.md) · 8 December 2026 | Another proof for the 16-vertex case, including a six-bit broadcast. |
| [Oli-Research, recovery certificates](https://github.com/skishore23/Oli-Research/blob/e6c2c66a4194962cc1c43466aceb56a5dc1b55d0/studies/recovery-entropy-certificates/README.md?plain=1#L22-L29) · 8 December 2026 | Lower and upper storage bounds of 36 and 38 on 64 vertices, and 136 and 146 on 256 vertices. |
| [Oli-Research, scalar recovery](https://github.com/skishore23/Oli-Research/blob/5a5414303ae9150cc05fdd45b4564196a164a9c8/conjectures/odd-folded-cube-storage/scalar/README.md) | Analysis of a restricted family of linear recovery rules with directional coefficients shared across vertices. This leaves general nonlinear recovery open. |

## Comparing the closest general result

An [8 December draft](https://github.com/skishore23/Oli-Research/blob/5a5414303ae9150cc05fdd45b4564196a164a9c8/conjectures/odd-folded-cube-storage/README.md) and the [15 December study](https://github.com/skishore23/Oli-Research/blob/b95ed0b86ebc4a34275a812cbf24dd4f5b8113ee/studies/odd-folded-cube-uniform/README.md?plain=1#L5-L21) use $s=\lfloor k/2\rfloor$ and $t=k-s$. They bound twice the storage by

$$
4^k+\binom{2s}{s}\binom{2t}{t}.
$$

Choosing one element from each of $r$ disjoint pairs produces $2^r$ distinct subsets of size $r$. Once $r\ge 2$, other subsets are possible, so $\binom{2r}{r}>2^r$. For $k\ge 3$ at least one of $s,t$ is at least two. The product in the earlier bound is then strictly larger than $2^k$.

For example, the [accompanying open question](https://github.com/skishore23/Oli-Research/blob/b95ed0b86ebc4a34275a812cbf24dd4f5b8113ee/conjectures/odd-folded-cube-storage/README.md) records a 36-bit construction and a 38-bit ceiling. The bound in this paper gives $(64+8)/2=36$. The same improvement holds in every larger odd dimension. The matching construction also shows why the new upper bound cannot be reduced further.

## Limits of this assessment

The search covered storage codes, folded cubes, coset graphs, guessing games, the Clebsch graph, index coding and recoverable entropy. It included arXiv, citation records, public manuscripts and proof repositories. The review compared graph definitions and recovery assumptions because the same problem appears under several names.

The repository links point to specific revisions. Their dates reflect repository history and may differ from when a result first became public. Searches can miss recent, private, unindexed or differently formulated work. An earlier open question only documents the state of that source. This note does not establish priority or claim a first formalization.
