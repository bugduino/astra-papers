# Lean proofs for Study 021

[Paper](../paper.pdf) · [Study overview](../README.md) · [Imports](Study021.lean) · [Audit](Audit.lean) · [Recorded output](axioms.txt)

Every numbered theorem, lemma, proposition and corollary has a proof of its finite mathematical claim in this development. The public family is fixed for each integer $k\ge128$. The sparse tests that witness the lower bound are constructed existentially inside the proof. There is no assumption of an expander, a factorization gap or a lower bound from another paper.

## Checking the proofs

Use elan with [Lean 4.19.0](lean-toolchain) and the [pinned Mathlib revision](lake-manifest.json). From this directory run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > current.txt
diff -u axioms.txt current.txt
```

The audit walks all safe local declarations, including private proofs. It rejects local axioms and checks that every axiom dependency is one of `propext`, `Classical.choice` and `Quot.sound`. It also reports dependencies for selected results individually. The [small examples](../code/README.md) run separately.

## Check the definitions first

[Binary021.lean](Binary021.lean) represents a binary word by a function on block positions and bit positions. `Ground` consists of distinct nonzero words on at most 17 blocks. `IsBasis` says the words in the set can be listed as the rows of an invertible binary square matrix. All units occur. This is the ordinary vector matroid basis criterion, used directly. `containsBasis` quantifies over subsets. `basePoly` is the real convex hull of basis indicators. `base_iff` proves both directions of the dominance test.

The LP has real coefficients, any finite number of unrestricted variables, free equalities and an affine output. Only its inequalities are charged. In `separates` an accepted Boolean point need only dominate a projected point. [Outer021.lean](Outer021.lean) separately proves monotonicity and the weaker promise and relaxation statements.

[Applications021.lean](Applications021.lean) defines the table on **all bases** and **all nonzero columns**. `Nonnegative` and `Positive` specify the signs of both factors. `Reserved` sets aside one product with both factors strictly positive, in addition to the indexed nonnegative products. The theorem quantifies over arbitrary finite index types. Choosing `Fin r` gives any prescribed number of terms. Each shift is a positive real with no lower cutoff. Existence of a nonnegative factorization already implies admissibility.

## Statement map

| Paper | Formal proof |
| --- | --- |
| Theorem 1.1 | [`Applications021.family`](Applications021.lean) returns the fields of `Results`. [`Exact021.table_rank` and `nonnegative_lower`](Exact021.lean) complement `table_upper`. [`Results.promise` and `Results.outer`](Outer021.lean) give the LP extensions. [`Results.rate_lower`](Rate021.lean) proves the stated integer-log bound. [`table_strict_exists`](Finite021.lean) constructs positive factors. |
| Lemma 2.1 | [`Lift021.factor_free`](Lift021.lean) eliminates variables and accounts for free equations. `factor_count` counts the other terms. |
| Theorem 3.1 | [`StrictRank.obstruction`](Engine021.lean) uses [`Scales021.Size`](Scales021.lean), [`Groups021.Expansion`](Groups021.lean), affine twists, the two rectangle bounds and a decomposition. [`rectangularCost`](Core021.lean) handles rescaling, weights and the score contradiction. |
| Lemma 4.1 | [`StrictRank.score_bound`](Pairing021.lean) permits any upper bound on the maximum norm, via [`hadamardPairing`](Core021.lean) and [Walsh orthogonality](Walsh021.lean). |
| Lemma 4.2 | [`crossingRank` and `tableRank`](Ranks021.lean) with [`toggle`](Toggle021.lean) and [`block_rank`](Character021.lean) handle both ends of a cutoff crossing. |
| Lemma 5.1 | [`Features021.extract`](Features021.lean) and [`trim` and `extractCell`](Cells021.lean) use a finite feature space to control every small affine slice. |
| Lemma 5.2 | [`StrictRank.oneWeight`](Core021.lean) obtains a common weight from convex separation of two compact sets. |
| Lemma 6.1 | [`paysWindow`](Patterns021.lean) and [`compatible`](Parts021.lean) combine [local cancellation](Local021.lean) with the [signed marginal estimate](Pair021.lean). `pays` quantifies over every entry. |
| Proposition 7.1 | [`StrictRank.support`](Concentration021.lean) gives the full bound and common weights. [`support_deleted`](Delete021.lean) gives the stronger bound directly on the surviving support indicators. See also [`restore`](Restore021.lean). |
| Lemma 8.1 | [`Sparse021.exists_sparse_double`](Sparse021.lean) counts choices with too many repetitions. [Params021.lean](Params021.lean) verifies the scales and ground-set estimates. |
| Lemma 8.2 | [`injective_count`](Invert021.lean) and [`injectives_card` and `matroid_score`](Guard021.lean) give the row count and score inequality. [`subtable`](Applications021.lean) identifies the embedded table. |
| Theorem 9.1 | [Cube021.lean](Cube021.lean) proves parity and expansion with two directed copies. [Equations021.lean](Equations021.lean) encodes the Boolean test. [CubeCases021.lean](CubeCases021.lean) proves the factorization, shift, LP and growth bounds. |
| Corollary 9.2 | [DNF021.lean](DNF021.lean) proves the tautology, term and variable bounds, candidate enumeration bound, flattening and the uniform-shift tensor lower bound. `tensor_superpoly` compares directly to every power of the variable count. |

For a quick inspection in a Lean editor, start with

```lean
import Study021
#print Applications021.Results
#check Applications021.family
#check Applications021.Results.outer
#check Exact021.table_rank
#check StrictRank.obstruction
#check DNF021.tensor_superpoly
```

## Scope of verification

The explicit finite bounds imply the asymptotic statements by ordinary logarithm arithmetic. For example, each of the four `Results` superpolynomial corollaries proves the comparison with $N^a$ for every natural $a$ once $k\ge40004(a+1)$. The family proof uses explicit finite types and does not implement a bit machine. The enumeration and elimination running times, redundant binary addressing, padding between successive lengths, identification with standard matroid language, the face observation and the comparison with earlier results are written arguments. The Lean tensor statement counts satisfied terms on assignments. Its proof-system interpretation uses Part’s coefficient representation and Corollary 2.9 externally.

The audit checks logical dependencies. It cannot certify novelty, attribution, or that a definition matches a question in the literature. Those comparisons are explained in the [prior-work notes](../PRIOR-WORK.md).
