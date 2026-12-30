# Partial Lean verification of Study 022

The complete argument is in [the paper](../paper.pdf). Lean 4.19.0 checks 11 named lemmas in [Study022.lean](Study022.lean). **The main theorem is a written proof.** The following list distinguishes the proved implications from their inputs.

| Paper | Checked in Lean | Written arguments still required |
| --- | --- | --- |
| Theorem 1.1, parts 1–3 and Section 3 | No formal proof here | Sign encoding, the cited rank theorem, its application, affine certificates, transfer to each objective, exponent, positive costs and upper bounds |
| Section 2, cap constraints | `twoCaps` bounds the sum of two overlaps, `newElt` supplies a new element and `capExchange` proves augmentation given the pairwise intersection and size bounds | Code and tower construction, heredity, rank, nonbinary minor, parameters and direct sum |
| Lemma 2.1 and Appendix A | No formal proof here | Decoding including failures, evaluation matrices, trace duality, series algorithm and bit complexity |
| Lemma 4.1, tails | `rayLog` and `rayBound` propagate a local decrease along one ray from a mode. `meanMode` turns bounded range and a supplied tail bound into a mean estimate | The symmetric-sum inequality, the ratios for actual overlaps, both tails and their numerical parameters |
| Lemma 4.1, which cap | `uniqueCenter` proves uniqueness from a pointwise overlap bound. `hit` gives a threshold witness in a convex combination | Construction of the combination by intervals and recovery of the center |
| Lemma 4.1, surviving mass | `noneCost` gives the union estimate given modes and tails. `oneCost` assumes weights are already zero on violations of the selected cap, and uses the supplied separation, mode and tail estimates | Checking those hypotheses in the actual probability laws and deriving the stated relative error |
| Theorem 1.1, part 4, Sections 4.1 and 5–6 | `clipped` sums termwise inequalities with one reference term | Exact enumeration, greedy clipping hypotheses, log conversion, bit costs, grids, networks, averaging gadget, all fault and sensitivity bounds |

## Replay

From this directory with elan and Git installed, run the following in a fresh checkout. The manifest pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > current.txt
diff -u axioms.txt current.txt
```

[Audit.lean](Audit.lean) checks the safe declarations in the proof module and prints the dependencies of all 11 named results. [Expected output](axioms.txt) covers 25 safe declarations including auxiliary ones. The only axioms used are propositional extensionality, classical choice and quotient soundness. The release check compiled the source with the pinned Lean and a local mathlib cache, then audited the compiled module. The audit checks dependencies. It cannot certify that the written claims match the declarations.
