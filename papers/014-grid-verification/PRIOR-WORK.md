# What the finite grid changes

[Paper](paper.pdf) · [Study guide](README.md) · [Lean coverage](lean/README.md)

## The contribution

Theorem 1.1 relates two prices for exact verification of a matrix product. A verifier may pay for multiplication or may choose from many affine descriptions of the correct answer. The lower bound charges the products plus the logarithm of the number of systems. It permits arbitrary real witnesses and local correctness at a different solution for each covered input. The inputs come from a Cartesian product with a known number of levels per coordinate. No condition is imposed at the other input pairs.

The principal advance is the finite-grid bound at the scale of $n^2\log_2 M$ up to the multiplication exponent. The main proof has two intermediate conclusions.

* After eliminating some witness coordinates, the remaining stationarity equations are quadratic in at most $3s$ dependent variables. The report can itself be quadratic. Its second differential and those of the equations together still require at most $4s$ simple terms. This gives a degree budget $8^s$ before the correct-report cuts.
* Suppose a limiting component has $k$ algebraically independent input coordinates out of $D$. Lemma 5.1 recovers the restricted second differential on a $k$-dimensional input space, modulo at most $D-k$ output directions. The normalizing minor and the map in equation (12) allow the inverse Jacobian to have poles. This conclusion can be used without the matrix product symmetries.

The exponent statement for a verifier correct on all reals follows by taking arbitrarily large grids. Corollary 6.3 records it in greater generality. It is a consequence of the same proof. The paired-input argument for the binary endpoint gives a separate, elementary bound.

## The closest comparisons

**Xiangle Chen.** [Theorem 1, Corollary 2 and Sections 4.1–4.4](https://arxiv.org/pdf/2611.34814v1#page=3) and [the author's repository description](https://github.com/critno/algorithm-research-notes/tree/main/matrix-product-verification) treat a deterministic decision tree on the full real graph. Theorem 1 bounds the real border rank by 30 times total tree cost. Chen's perturbation, selection of minimizers and differentiation of a shared computation motivate our approach. The open set in Section 4.1 and uniform approximation used in Section 4.3 cannot be assumed on a finite grid. A fixed row of a multiplication table can even have an affine rule giving the correct answer on that entire row while losing a complete input direction.

Our result measures products separately, charges for the collection of systems, permits hidden witnesses and recovers a **complex** border-rank bound. The numerical factors have different meanings. There is no claim that this paper improves Chen's real border-rank conclusion under identical hypotheses. Nor is the use of a perturbed minimum by itself a new method. A [companion verification project](https://github.com/lluiseriksson/det-matrix-product-verification-certificates) identifies Chen's v1 as its subject. Its checks are separate from the present proof.

**The verification question.** [Bürgisser, Karpinski and Lickteig, Example 1](https://theory.cs.uni-bonn.de/ftp/reports/cs-reports/1992/8580-CS.pdf) formulate the matrix graph question and contrast it with randomized testing. [Künnemann, page 2](https://arxiv.org/pdf/1806.09189#page=2) distinguishes guessing the product from providing auxiliary certificates. Our result addresses this latter distinction for nonuniform real systems with exact local correctness. A claim about unrestricted Boolean or word-RAM verification would require a separate simulation with the right costs.

**Older algebraic decision lower bounds.** [Ben-Or, Theorem 3](https://doi.org/10.1145/800061.808735) counts components of the set decided by the tree. [Yao's theorem for integer inputs](https://doi.org/10.1137/0220041) treats scale-invariant, rationally dispersed sets and uses positive-measure components. Our input promise does not specify a decided set between grid points. The ambient matrix graph is connected, has measure zero and fails ordinary simultaneous scale invariance. Applying these counts to the graph gives no multiplication exponent.

[Bürgisser and Lickteig](https://doi.org/10.1016/0022-4049(92)90059-O) study verification complexity for linear prime ideals. Their [Dagstuhl abstract, page 6](https://drops.dagstuhl.de/storage/15dagstuhl-seminar-reports/1991/DagSemRep.26/DagSemRep.26.pdf#page=6) describes the local algebraic motivation. [Bürgisser, Lemma 1.1 and Corollary 1.5](https://arxiv.org/pdf/1812.06828#page=5) connects the decision cost of a scalar polynomial graph to approximative computation with degree-dependent overhead. Computing $n^2$ scalar outputs this way may lose the sharing one wants to lower-bound. Replacing the list by the sum of squared residuals gives a real zero set of codimension $n^2$, so the real hypersurface premise cannot simply be assumed. The local verification considered here also allows singular real fibers and existential projection through hidden variables.

**Other promises.** [Korec and Wiedermann](https://doi.org/10.1007/978-3-319-04298-5_33) study integer verification. [Bennett, Gajulapalli, Golovnev and Warton](https://arxiv.org/abs/2309.16176) give coding-theoretic algorithms, including under sparse error promises. These are reasons to specify the domain of the proposed answer and what the verifier must reject. Section 1.2 explicitly shows the failure of the product lower bound if the claimed output too belongs to a known finite set. Arbitrary precision and arbitrary real coefficients matter to that example.

**Study 013.** [Matrix multiplication from partial agreement over finite fields](https://doi.org/10.83249/prgh-zt92) concerns a receiver fed by separate arbitrary encoders. Its output is computed, with errors allowed on input pairs. Its comparison is with ordinary bilinear rank over the original finite field. Here a joint system verifies a proposed real output with auxiliary witnesses, and the proof uses a characteristic-zero limit. Neither theorem follows from the other by changing the field.

## Established tools

The [affine Bézout inequality](https://doi.org/10.1016/0304-3975(83)90002-6) is used with the sum of degrees over all components. [Mittmann, Definition A.4.5 and Theorem A.4.7](https://d-nb.info/1045872121/34#page=148) gives the precise form. [Stacks, Tag 00PH](https://stacks.math.columbia.edu/tag/00PH) supplies the dominating discrete valuation ring. The paper constructs the coefficient section and parameter, proves the weighted cut and slicing counts, and explains the [Bini-type conversion](https://doi.org/10.1007/BF02575865) from limits to the exponent. These general tools, elementary tensor symmetries and the rank count by independent rows are established methods.

## Scope of the priority assessment

The comparison concerns sources available on 26 December 2026. Searches included deterministic and nondeterministic verification, algebraic computation trees over finite and integer domains, local verification complexity of ideals, scalar graph checking, tensor restrictions and matrix-product certificates. I found no matching finite-grid tradeoff with this witness model. This is a literature assessment. Specialized work with different terminology and unpublished revisions can change it.
