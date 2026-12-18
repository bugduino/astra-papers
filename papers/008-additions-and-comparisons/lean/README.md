# Study 008 · Lean proofs for additions, comparisons and minimum gates

[Paper](../paper.pdf) · [Study](../README.md) · [Statements and quantifiers](STATEMENTS.md) · [Entry point](Study008.lean)

Both main lower bounds and Corollary 8.1 are proved in Lean. In particular the proof for flagged SAT includes the Boolean implementation and its size bound. It doesn't assume a fast matrix multiplication algorithm.

## Reproduce the build

The [toolchain](lean-toolchain) selects Lean 4.19.0. The [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) pin mathlib and its dependencies. Install Lean through elan, use a checkout with these files intact, and run from the study directory one level above this one.

```sh
make deps
make proof
cd lean
lake env lean Study008.lean
```

The first command fetches cached dependencies of the imported mathlib modules. The second builds the project and checks the [direct reformulation](../code/CheckStatements.lean) of the main results, including the separate two-price formulation. The last prints the dependencies of 36 statements. The [saved reports](checked.txt) include intermediate results as well. They use only `propext`, `Classical.choice` and `Quot.sound`. The build may print linter messages and warnings about leaving large powers unevaluated. Those powers are handled symbolically. To compare the Lean source files with the checked versions, run `sha256sum -c SHA256SUMS` from this directory.

## Where the proofs end

| Statement | File and theorem |
| --- | --- |
| Theorem 1.1, positive circuits and signed circuits | [Decision](Decision.lean) · `Astra.Study.addition_bound` and `Astra.Study.signed_bound` |
| Direct membership test and scan count for every bit string | [UniformTest](UniformTest.lean) · `Astra.Study.uniform_test` |
| Prescribed-bit reduction from three-literal SAT | [Decision](Decision.lean) · `Astra.Study.reduction` |
| Theorem 1.2, both circuit models and all positive losses in the exponent | [SAT](SAT.lean) · `Astra.Study.encoded_sat` and `Astra.Study.alpha_identity` |
| The actual sum and maximum, nonemptiness, exact signed cases and $\alpha>1.204$ | [Audit](Audit.lean) · `partition_eq`, `support_eq`, `inhabited`, `flagged_inhabited`, `exact_signed`, `exact_encoded_sat` and `alpha_lower` in `Astra.Study` |
| Corollary 8.1, degree, arity, both monomial tests and price identity | [Paired](Paired.lean) · `degree`, `arity`, `table_test`, `flagged_test`, `split_prices` and `ray_formula` in `Astra.JSS` |
| Corollary 8.1, unrestricted subtraction and the count of minimum gates | [Tropical](Tropical.lean) · `realizable`, `transfer`, `table_bound`, `superlinear` and `flagged_bound` in `Astra.JSS` |

## Following the argument

1. [Programs](Programs.lean) counts operations in two kinds of straight-line programs. [Growth](Growth.lean) and [FiniteBounds](FiniteBounds.lean) reduce the approximation questions to the homogeneous one.
2. [Gates](Gates.lean), [Faces](Faces.lean), [Rows](Rows.lean), [Block](Block.lean) and [Counting](Counting.lean) remove comparisons. [Projection](Projection.lean) and [Pinning](Pinning.lean) relate the result to the original coordinates. [PivotTail](PivotTail.lean) proves the separate distance estimate in Proposition 2.2.
3. [Transfer](Transfer.lean), [Condenser](Condenser.lean) and [Chirp](Chirp.lean) establish the real rank inequality. [Incidence](Incidence.lean), [Local](Local.lean) and [ShortMatrix](ShortMatrix.lean) give the quantitative bad-grid bound. [BlockIntersection](BlockIntersection.lean), [Trace](Trace.lean), [Sampling](Sampling.lean), [Routes](Routes.lean) and [Assemble](Assemble.lean) handle the lists and their interaction with the axis checks.
4. [Scale](Scale.lean), [Feasible](Feasible.lean), [Wire](Wire.lean), [Storage](Storage.lean) and [AllLengths](AllLengths.lean) instantiate the dimensions and verify the word size. [Verifier](Verifier.lean), [Work](Work.lean), [Measured](Measured.lean) and [Reader](Reader.lean) implement and count the scans.
5. [Parse](Parse.lean), [Flagged](Flagged.lean) and [Padding](Padding.lean) define the formula convention. [Certificates](Certificates.lean), [Compile](Compile.lean) and [Embedding](Embedding.lean) pass from local Boolean tests to pinned formulas.
6. [TensorCost](TensorCost.lean), [Hankel](Hankel.lean), [Packing](Packing.lean), [Bank](Bank.lean) and [CostBound](CostBound.lean) prove the two transformations and count the clauses. [AsymCost](AsymCost.lean), [GrowthRate](GrowthRate.lean) and [SAT](SAT.lean) turn the finite bounds into the claimed exponent. [PackedChecks](PackedChecks.lean) gives a separate additive-group version of the support separation. The five-product proof uses the direct identity in `Packing.lean`.

The verified cost unit for the membership test is an innermost iteration of a finite scan. The paper explains word sizes, random access and simulation by ordinary bit operations. The NP-completeness discussion uses the standard NP-completeness of three-literal SAT. The development does not formalize a Turing machine or prove the Cook–Levin theorem. Neither is an assumption of the circuit bounds.
