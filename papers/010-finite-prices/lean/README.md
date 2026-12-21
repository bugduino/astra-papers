# Study 010 · Lean proofs for random finite prices

[Paper](../paper.pdf) · [Study](../README.md) · [Statements and quantifiers](STATEMENTS.md) · [Entry point](Study010.lean) · [Running time](../runtime/README.md)

## Reproduce the proofs

Check out the repository with [Study 008](../../008-additions-and-comparisons/lean/README.md) in its original location. The [Lake file](lakefile.toml) imports it by relative path. The [manifest](lake-manifest.json) pins mathlib and its dependencies. Use [Lean 4.19.0](lean-toolchain) via elan. From `papers/010-finite-prices` run

```sh
make deps
make runtime
cd lean
lake env lean Study010.lean
sha256sum -c SHA256SUMS
```

The first target retrieves the mathlib cache. The second runs `make proof` to build both studies and check [three restatements](../code/CheckStatements.lean) against the original integer powers, products and success fractions. It then builds the [binary stack proofs](../runtime/README.md) in a fresh directory. The two commands in `lean` print the axiom dependencies and compare the files with their checked versions. The [saved report](checked.txt) lists 18 declarations. They and the three restatements use only `propext`, `Classical.choice` and `Quot.sound`. Large powers and unused arguments can produce linter messages.

## Where to start

The main namespace is `Astra.Finite`. The [statement guide](STATEMENTS.md) explains what the bounds count. The namespace `PriceTime` in the [running-time supplement](../runtime/README.md) covers the algorithms in Sections 8 and 10.

| Paper | Formal results |
| --- | --- |
| Theorem 1.1 | [Canonical](Canonical.lean) gives `Cubic.main` and `Packed.main`. [Third](Third.lean) gives `Fixed.main` for the local CNF. |
| Theorem 1.2 | [Unbounded](Unbounded.lean) gives `Cubic.unlimited` and `Packed.unlimited`. [LexBoth](LexBoth.lean) gives the two `comparisons` theorems. |
| Sections 2–3 | [Shared programs](CompilePrices.lean), [rank accounting](Debit.lean) and [adaptive readings](Adaptive.lean) give the gate count. [DepthTest](DepthTest.lean) and [Rebalance](Rebalance.lean) handle depth and leaf counts. |
| Section 4 | [Pinned10](Pinned10.lean) establishes `expose`. [Boxes](Boxes.lean), [TestLaw](TestLaw.lean) and [FiniteShared](FiniteShared.lean) give the probability estimates used by `Test.shared` and `Test.shallow` in [Models](Models.lean). |
| Section 5 | [FixedGraph](FixedGraph.lean) gives `Fixed.repair`. [RepairRank](RepairRank.lean) transfers sparse spans after erasure. [LocalCNF](LocalCNF.lean) checks width, size and occurrences. |
| Sections 6–7 | [Trajectory](Trajectory.lean) gives `Astra.Moment.explicit_lists`. [ShortTotal](ShortTotal.lean), [RandomChecks](RandomChecks.lean) and [Factory](Factory.lean) combine the estimates into `Factory.exceptions`. |
| Section 8 | [CubeFactory](CubeFactory.lean), [CubeSpace](CubeSpace.lean), [CheckWord](CheckWord.lean) and [ReductionSAT](ReductionSAT.lean) give the parameters, decoding test and `Cubic.reduction`. |
| Section 9 | [PackedPowers](PackedPowers.lean), [BlockCNF](BlockCNF.lean), [MakePair](MakePair.lean) and [DoubleAll](DoubleAll.lean) handle the fit, projection onto the report fibers and both tests on the same price vector. |
| Section 10 | [Radices](Radices.lean), [OrderPack](OrderPack.lean), [PricePrograms](PricePrograms.lean), [Third](Third.lean) and [Fair](Fair.lean) define the generators and prove their agreement with the analyzed laws. See also [SearchSizes](SearchSizes.lean), [WalkWork](WalkWork.lean), [IndexBound](IndexBound.lean), [Resources](Resources.lean) and [SeedLength](SeedLength.lean). |
| Section 11 | [LexTape](LexTape.lean) gives `Lex.issue`. [Removal](Removal.lean) and [Priorities](Priorities.lean) give `Interval.blocks` and `Cubic.histories` for Theorem 11.1. |

Some files also prove auxiliary estimates with other parameters. For the SAT success exponent read `Packed.beta` and `Packed.main`. The declarations in the entry point identify the results used in this paper.
