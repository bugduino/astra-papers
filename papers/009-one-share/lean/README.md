# Study 009 · Lean proofs for a fixed largest share

[Paper](../paper.pdf) · [Study](../README.md) · [Statements and quantifiers](STATEMENTS.md) · [Entry point](Study009.lean)

## Reproduce the proofs

Check out the repository with both `papers/008-additions-and-comparisons/lean` and `papers/009-one-share/lean`. The [Lake file](lakefile.toml) imports Study 008 by relative path. The [manifest](lake-manifest.json) pins mathlib and its dependencies. Use [Lean 4.19.0](lean-toolchain) via elan. From `papers/009-one-share` run

```sh
make deps
make proof
cd lean
lake env lean Study009.lean
sha256sum -c SHA256SUMS
```

The first target gets cached mathlib modules. The second builds the required modules from both studies and checks the [positive-price statement](../code/CheckStatements.lean). The last two commands print the axiom dependencies and compare the Lean sources with the checked versions. The [saved report](checked.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The imported study can emit linter warnings and notices about large powers.

## Proof map

All names below are in `Astra.Share`.

| Paper | Lean result |
| --- | --- |
| Theorem 1.1 | [Prices](Prices.lean) · `exponential`. See also [Review.result](../code/CheckStatements.lean). |
| Theorem 1.2 | [Level](Level.lean) · `criterion` and [Prices](Prices.lean) · `price_test` |
| Lemmas 2.1 and 2.2 | [Tilt](Tilt.lean) · `tilt` and [Near](Near.lean) · `near_ties`, using [Gaps](Gaps.lean) |
| Proposition 2.3 | [Strict](Strict.lean) · `distinguish` and [Thresholds](Thresholds.lean) · `separation` |
| Lemma 3.1 | [Copies](Copies.lean) · `many` and [Readout](Readout.lean) · `expose_at` |
| Theorem 3.2 | [Switch](Switch.lean) · `switch_iff`, [Readout](Readout.lean) · `decide_sat` and [Alphabet](Alphabet.lean) · `price_sat` and `alphabet` |
| Lemma 4.1 | [Shrink](Shrink.lean) · `transfer` and [Power](Power.lean) · `inhabited_level` |
| Lemma 4.2 | [HardFormula](HardFormula.lean) · `hard_formula` |
| Theorem 4.3 and Corollary 4.4 | [Power](Power.lean) · `one_share` and `dyadic` |

[Coupled](Coupled.lean) checks simultaneous evaluation of every wire of the circuit and its tropicalization. The main cost bound quantifies over the original [counted circuit grammar](../../008-additions-and-comparisons/lean/Programs.lean). The [statement guide](STATEMENTS.md) explains the connection between them and the scope of the written complexity discussion.
