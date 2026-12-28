# Partial Lean verification

From this directory, with elan installed, run the commands below. The toolchain file pins Lean 4.19.0 and the manifest fixes Mathlib and its dependencies.

    lake exe cache get
    lake build
    lake env lean Audit.lean > current.txt
    diff -u axioms.txt current.txt

The [audit](Audit.lean) lists ten declarations. The [recorded output](axioms.txt) uses only propext, Classical.choice and Quot.sound.

| Part of the written proof | Formal statement and hypotheses |
|---|---|
| Section 2 | [ChowOrient](ChowOrient.lean) proves the sign identity and the bound of two for a bounded rival. It also checks injectivity of the oriented input, a scaled moment sum and grouping over an auxiliary variable. |
| Lemma 4.1 | [ChowEntropy](ChowEntropy.lean) proves that products of independent centered biases on different subsets are orthogonal. For a finite history law with weights summing to one and mean bias zero, the weighted second moment of the sum of products on all size-k subsets is the number of these subsets times the k-th power of the bias second moment. These are the diagonal and cancellation calculations after symmetrization. |
| Lemma 7.1 and Section 7.2 | [ChowBlock](ChowBlock.lean) proves the block elimination identities conditional on the displayed inverse and adjusted block identities, the bordering identity, multiplication along the shift, and normalization after sign changes. |

The Lean files do not derive the probabilistic model, Parseval step, entropy inequalities, Fourier or lattice estimates, determinant bounds, full inverse construction, label assignment or approximation results. No main theorem is claimed as a Lean theorem.
