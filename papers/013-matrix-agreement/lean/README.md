# Which parts are checked in Lean?

[Paper](../paper.pdf) · [Lean source](Agreement.lean) · [Axiom report](axioms.txt)

Both main theorems have **partial verification**. The longest formal argument is the selection of one common space in Lemma 3.1. The proof works for a general lift into a finite-dimensional vector space and an arbitrary real loss on finite sets.

## Reproduce the check

Use Lean and mathlib v4.19.0, as pinned in this directory. With elan and Git installed, run here

```sh
lake update
lake exe cache get
lake env lean Agreement.lean > run.txt && diff -u axioms.txt run.txt
```

With a matching mathlib build already on LEAN_PATH, the last command can use `lean` directly. Check the exit status. The report lists only propositional extensionality, classical choice and quotient soundness. There are no admitted proofs or added axioms.

## Statement guide

All names below belong to the Agreement namespace. In the first four results the difference space means the linear span of all differences of lifted points, just as in Section 3.

| Statement | Passage | What it proves |
| --- | --- | --- |
| smaller | Lemma 3.1 | Inclusion of point sets implies inclusion of their difference spaces. |
| fiber_kernel | Lemma 3.1 | A linear map constant on the lifted points kills their differences and the space they span. |
| fiber_drop | Lemma 3.1 | For a subset on which the map is constant, the smaller dimension plus the rank on the larger space is bounded by the larger dimension. |
| select | Lemma 3.1 | For any finite nonempty initial set, real loss function and real penalty, a single nonempty subset has bounded penalized loss increase and controls all constant fibers of maps into a given target space. The application uses a positive penalty. |
| section_rank | Section 3.3 | Composition with any linear map into the selected space cannot increase the residual rank. No right-inverse hypothesis is needed here. |
| repair | Section 3.3 | Expands a sum of scalar multiples of linear errors in separate bases of their images, with coordinates evaluated on a common argument. |
| error_count | Section 3.3 | Sums the assumed image-rank bound over a finite family. |
| degree_mass | Section 3.2 | Derives the good mass lower bound from the two inequalities for the mean and nonnegative parameters. |
| rank_margin | Section 2.1 | Derives the negative exponent in the small-width contradiction from the entropy sum. |
| data_loss | Section 3.2 | Checks the upper bound on the loss from the allowed value of the logarithmic parameter. |
| first_translates | Section 4.2 | Verifies the first covering inequality when the product of the copy count and dimension parameter is between 3 and 4 and the two size lower bounds hold. |
| later_translates | Section 4.2 | Verifies the covering inequality at the smallest allowed remaining fraction for matrix side at least 96. |
| restoration_loss | Section 4.2 | Checks the bound on the last codimension fraction from the first two copy counts. |
| projected_exponent | Lemma 4.1 | Proves the exponent inequality using the feasible lower bound for the quotient rank. |
| aggregate_rank | Lemma 4.1 | Sums the assumed individual dimension bounds for the row filtration. |
| translate_power | Lemma 4.2 | Checks the final exponent after absorbing the prefactor in the expectation estimate. |
| restore_trace | Section 4.2 | Proves the trace identity for any given matrix decomposition as a sum of left and right translates. |
| mixed_gate | Corollary 5.3 | Expands one gate with two mixed inputs into the four terms over any field. |
| count_products | Sections 3.3 and 4.2 | Checks both product budgets after clearing denominators from the width, repair and copy bounds. |

The handwritten parts include the probability and counting arguments, the logarithmic specialization of the selection lemma, the section construction, the assembly of the rank decomposition, the rank-stratum bound including Hölder's inequality, the spanning argument, the translation from trace identities to rank inequalities, applications, and the invoked result about multiplication over extension fields. No claim is made that Lean derives Theorems 1.1 or 2.1, the corollaries, or a numerical exponent for matrix multiplication.
