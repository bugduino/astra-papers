# Partial Lean verification of local comparison and sampling arguments

[Triangle.lean](Triangle.lean) contains seven short results in the namespace Comparison. From this directory with elan installed, use the pinned Lean 4.19.0 toolchain and Mathlib revision in the manifest.

    lake exe cache get
    lake build
    lake env lean Audit.lean > current.txt
    diff -u axioms.txt current.txt

[Audit.lean](Audit.lean) prints the axioms of every theorem in the file. The [recorded output](axioms.txt) uses only propext, Classical.choice and Quot.sound.

| Statements | Location and scope |
|---|---|
| positive, negative | Section 2. At a monotone binary gate, score inequalities pass in the required direction given the two child inequalities and the available supporting score. |
| median | Sections 7 and 9. On two sets already covered by the children, the indicated halves give a rectangle in one child. This is the pointwise implication, with the tie convention in the paper. |
| child | Section 8. A strict comparison at the output of one coordinatewise nondecreasing binary gate forces a strict comparison at an input. |
| mixture, bounds | Lemma 9.4. The complementary density restores the unit density and both densities are between zero and the claimed cap under the local assumptions. |
| joint | Section 9. The union inequality with marginals at least 0.1 and 0.95 gives joint mass at least 0.05. |

The existence of supporting sets, the mass retained by the median split, the construction of the joint law, the DAG strategy, all estimates on the number of nodes or gates, and all asymptotic results have written proofs. There is no end-to-end Lean verification.
