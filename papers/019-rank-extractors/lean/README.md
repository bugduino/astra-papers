# Partial Lean verification of the matrix corrections

With elan installed, run these commands from this directory. The toolchain file pins Lean 4.19.0 and the manifest fixes Mathlib and its dependencies.

    lake exe cache get
    lake build
    lake env lean Audit.lean > current.txt
    diff -u axioms.txt current.txt

[DelayedRank.lean](DelayedRank.lean) contains the proofs. [Audit.lean](Audit.lean) checks all 16 named theorems. The [recorded output](axioms.txt) uses only propext, Classical.choice and Quot.sound.

## Where the statements enter Section 6

| Declarations in RankDelay | Scope |
|---|---|
| restricted, equal_kernel_dimensions, correction | Rank-nullity on a subspace, equality of left and right deficiencies for a square map, and the bound on deficiency after a factored addition. The paper restricts the map to the padded test space. |
| unchanged, unchanged_dual, nested, delayed_bound | Invariance on invisible directions and the bound obtained by grouping directions by their last observation. These use kernel and subspace hypotheses, with a common observation dimension allowed by padding. |
| contraction, two_quotas | Numerical implications of the one-step and two-step rank estimates given the losses and quotas. |
| one_sided, survival, geometric, dyadic_survival | Numerical bounds for a sequence satisfying the stated one-sided inequalities. Derivation of those inequalities from the overlapping random intervals is a written proof. |
| late_sum, tiny_hidden, trajectory | Bounds on the accumulated hidden dimensions and final injectivity of the padded single-quota map for a sequence of updates satisfying the displayed local assumptions, including the halving budget and delivery estimates. |

The file does not construct an extractor, generate the tape, verify its probability law or prove that the local assumptions are attainable. The expansion input, differentiation, specialization, tree, schedule, enumeration, bit complexity, change of field, shortening, distinctness, simultaneous theorem and lower bounds use written proofs. There is no end-to-end formal verification of the main result.
