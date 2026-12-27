# Lean proofs for Study 013

[Paper](../paper.pdf) · [Statement guide](STATEMENTS.md) · [Source index](Agreement.lean) · [Axiom checks](Audit.lean) · [Expected output](axioms.txt)

Both main theorems, all three lemmas and all four corollaries have Lean proofs. None assumes a multiplication bound over extension fields.

To check what the two theorems actually say, start with [CheckClaims.lean](Agreement/CheckClaims.lean). The first statement of interest, `Review.uniform`, counts pairs on which **every entry** is right. It concludes that there are two lists of linear forms and fixed matrices computing **every product**. The second, `Review.projected`, allows different point masses on each side and a fixed surjective linear map on the answer. These are new formulations of the same proofs.

**One external input in Section 5.4.** For extension degree $e$ and base field size $q$, Lean proves the needed multiplication bound directly if $e \le 18$ or $q \ge 2e-1$. Otherwise [Extensions.lean](Agreement/Extensions.lean) takes the published estimates of [Pieltant and Randriam, Theorems 4.1–4.3](https://arxiv.org/abs/1305.5166) as an explicit hypothesis. Lean checks the constants, the conversion to a base-field predictor and the minimum-cost comparison even when the extension can be chosen. See the [precise assumption](STATEMENTS.md#products-over-extensions).

## Run the proofs

Use elan and Git. From this directory run

```sh
set -e
lake exe cache get
lake build Agreement
lake env lean Audit.lean > run.txt
diff -u axioms.txt run.txt
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to v4.19.0. The first command retrieves mathlib's compiled dependencies. The build checks the proofs here. The last two commands print and compare the axiom dependencies of 211 declarations, including all numbered results. An empty diff means the reports agree.

The reports list only propositional extensionality, classical choice and quotient soundness. There are no admitted proofs or added axioms. An axiom report does **not** list ordinary hypotheses, so read the statement as well. In particular, see the argument `ext` in `cost18`, `extension_uniform`, `extension_projected` and [`minimum_price`](Agreement/Minimum.lean).

To inspect the types interactively, open a file importing `Agreement` in a Lean editor after the build.

```lean
import Agreement

#check Agreement.Review.uniform
#check Agreement.Review.projected
#print Agreement.CitedMultiplication
#check Agreement.minimum_price
```
