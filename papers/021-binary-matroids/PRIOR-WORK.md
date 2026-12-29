# Which questions does Study 021 answer?

[Study](README.md) · [Paper](paper.pdf) · [Formal statements](lean/README.md)

I count the three conclusions of Theorem 1.1 as **one advance**. The common object is a matrix with a short nonnegative factorization. Requiring a single product that contributes positively everywhere changes the answer. A linear program separating the right two lists of inputs would supply exactly such a product.

## How the questions line up

| Original question | Required comparison | Result here |
| --- | --- | --- |
| [Hrubeš, Section 6, Problem 3](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=34) | Explicit monotone Boolean function, superpolynomial monotone separation complexity in the number of input bits | Testing whether a set of binary vectors spans, with arbitrary real LP coefficients, free equations and a free final dominance test |
| [Hrubeš, Section 6, Problem 4](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=35) | Explicit positive matrix, strict rank superpolynomial in nonnegative rank | The full counting matrix has real and nonnegative rank exactly $N$. Strict rank exceeds every fixed power of $N$ eventually. |
| [Aprile, page 2](https://arxiv.org/pdf/2106.12453#page=2) | Polynomial bound for binary matroid base polytopes or superpolynomial lower bound in ground-set size | Simple binary matroids with $N$ elements require at least $2^{\Omega((\log N)^2/\log\log N)}$ inequalities in a linear extension. |

For a fourth application, [Part, Section 5, Question 1](https://arxiv.org/pdf/2611.01055#page=54) asks for one explicit family of tautological DNFs with superpolynomial nonnegative tensor rank of the shifted coefficient tensor, minimized over every admissible positive shift. Section 9 uses a different set of parity checks. Corollary 9.2 proves the tensor statement directly. The translation to the depth-three algebraic monotone calculus uses [Part’s Corollary 2.9](https://arxiv.org/pdf/2611.01055#page=14).

## Why a tiny shift matters

[Hrubeš, Lemma 3.12 and Propositions 3.13–3.15](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=18) already relates strict factorizations to positive subtractions and gives a stronger quantitative gap by a nonconstructive argument. Section 3.4 connects the rank and separation problems. The issue here is producing explicit examples. The matrix can be accessed by ordinary binary addresses as explained in Section 8. The sparse sets in the proof never need to be found by the user of the matrix.

[Fleming, Göös, Grosser and Robere, ITCS 2022, Theorems 5 and 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.69/LIPIcs.ITCS.2022.69.pdf#page=9) distinguish query-level results for conical juntas from monotone separation in the communication setting. Their unit-shift lower bound for GEN coexists with small monotone separation complexity. A proof for one shift cannot be extrapolated to all shifts. Similarly, a lower bound valid above a prescribed positive threshold leaves open smaller subtractions at that same size.

[Part, Sections 3–5](https://arxiv.org/abs/2611.01055) obtains strong lower bounds in restricted regimes, including shifts down to an exponentially small threshold. The cube in Study 021 uses inner-product blocks and a distinct auxiliary variable per local violating assignment. Fixing those auxiliary bits gives exactly the shifted matrix for the same value of the shift. Each assignment satisfies as many terms as before the splitting step. This controls the number of terms relative to the number of variables without changing the flattening.

## Which matroids were already known to be hard?

[Rothvoß](https://arxiv.org/abs/1105.0036) proved existence by counting. [Pelleriti and Pokutta, Main Theorem 6](https://arxiv.org/abs/2612.35578) give explicit matroids with much larger lower bounds, going beyond linear formulations to semidefinite formulations and approximation. Their [Remark D.10 and Proposition D.11](https://arxiv.org/pdf/2612.35578#page=60) identify a $U_{2,4}$ minor and exclude binary representation. Their shift-dependent estimates do not supply a bound uniform down to every positive shift at a fixed size.

On the upper-bound side, [Aprile and Fiorini](https://arxiv.org/abs/1909.08539) and [Aprile](https://arxiv.org/abs/2612.23855) treat regular matroids. The full set of seven nonzero vectors on any three coordinates in Study 021 gives a Fano restriction, which rules out regularity. The distinction between facet hitting and extension complexity also matters. [Pokutta’s result on facet hitting](https://lemmata.iol.berlin/aprile-facet-hitting) addresses a sufficient condition for small extensions. Failure of that condition alone would leave the extension question open.

Theorem 1.1 gives a superpolynomial lower bound for **linear** formulations in the binary class. It includes outer relaxations that preserve strict positivity outside each displayed hyperplane. This condition is imposed everywhere in the relaxation. General additive approximations, semidefinite extensions and an exponential lower bound in $N$ remain outside the result.

## Where the proof draws on earlier techniques

The truncated rank calculation draws on [Pitassi and Robere’s lifting argument for span programs](https://doi.org/10.1145/3188745.3188914). Dense rectangles are also used in [nonnegative lifting](https://doi.org/10.4230/LIPIcs.ITCS.2022.69). Two steps here address the possibility that the positive summand is arbitrarily small. A single weighting works simultaneously for the other factors. After grouping by pinned positions and values, the discarded pieces have a provable ordinary-rank cost independent of the number of cells.

The separation definition uses the upward closure of an affine image. In [work on monotone LP gates](https://doi.org/10.4230/LIPIcs.CCC.2017.3) the placement of the inputs in the objective and constraints matters. Theorem 1.1 does not give a lower bound against arbitrary circuits of such gates. The paper makes no claim to resolve P versus NP.

I checked the original questions, related results and alternative formulations through 29 December 2026. I found no earlier proof of the same explicit bounds under these hypotheses. Recently circulated or unindexed work could change the priority assessment. I would appreciate pointers to any such work.
