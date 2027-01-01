# Lean coverage for Study 024

**Partial verification.** [Study024.lean](Study024.lean) contains 17 named results about finite sums, real inequalities and constants. In particular, the actual square-grid probability law and the complete theorem are outside this development.

| Manuscript | Checked in Lean | Written argument still needed |
| --- | --- | --- |
| Theorem 1.1 and Section 2 | `project`, `clean` bound affinity after grouping outcomes. The class mass products must be bounded by a common constant times two nonnegative lists of mass at most one. | Take tiling pattern classes and an extra class for all invalid strings. On that last class the clean law has mass zero, so both comparison lists can use zero. Complementary degrees and Lemma 2.1 supply the other class bounds. |
| Mixtures and total variation | `overlap`, `sqrt_sum`, `mixture`, `tv_mixture`, `cardinality_bound` give the passage from per-component affinity through a mixture to total variation and the final squaring step. | Each component must satisfy the bound on its own cut. Application to the models, limiting orders and upper bounds are in the paper. |
| Lemmas 2.1 and 3.1 | `row_slack`, `row_bound` check numerical slack given the inclusion and squared-tail estimates. | Vertex selection, the dimer formula, sine and inverse estimates, summing the tail and Hadamard's inequality. |
| Lemma 4.1 | `swap_bound` checks the fourth-power bound. `tilt` bounds the swap sum by a weighted second moment with a positive weight whose value on swapped arguments is its reciprocal. `noisy` combines these for a product law **assuming** the moment bound. | Instantiate the weight with the exponential of the observed statistic and prove the required expectation estimate. |
| Rest of Section 4 | `hamming_sum`, `hamming_moment` prove the finite Boolean sum at weight $1/128$ given the atom bound. `observed`, `contrast`, `noise_exponent` check the local mean difference, sign reversal and exponent arithmetic. | Distribution of the errors, conditional independence, interpolation, variance estimate, exponential weights and the small-noise comparison example. |
| Sections 5–8 | Only the reusable inequalities above, where applicable. | Diagonal feasibility and rank, both circuit models, evaluation, faults, coefficient argument and both spanning-tree conclusions. |

## Reproduce

Use the [pinned Lean 4.19.0 toolchain](lean-toolchain), Lake and the checked-in dependency manifest. From this directory with elan installed, run

```sh
set -eu
lake exe cache get
lake build Study024
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) traverses the dependencies of all safe local declarations and rejects local axioms or any dependency beyond `propext`, `Classical.choice` and `Quot.sound`. The [recorded report](axioms.txt) includes the individual theorem dependencies. The release check compiled the source with the pinned toolchain and a local Mathlib cache, then ran the audit. An axiom check does not validate how a hypothesis models a tiling or how the manuscript uses it.
