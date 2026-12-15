# Checking the formal proof

The [paper](../paper.pdf) uses two descriptions of the folded cube. The Lean files start with the one in which adjacent labels agree in at most one bit. Section 2.1 of the paper proves that the two descriptions give isomorphic graphs.

## Build

Use Lean 4.19.0 with Lake. The [toolchain](lean-toolchain), [project configuration](lakefile.toml) and [dependency manifest](lake-manifest.json) pin the versions. With [elan](https://github.com/leanprover/elan) installed, run the following from the study directory, one level above this folder.

```sh
make deps
make proof
```

The first command downloads dependencies and the mathlib binary cache for the imported modules. The second runs `lake build` in this folder. Both source files must compile. The `#print axioms` commands report only `propext`, `Classical.choice` and `Quot.sound` for the three main statements. There are no admitted proofs.

## Reading the declarations

All declarations below are in the `CubeBound` namespace.

| Paper | Lean declaration | Meaning |
| --- | --- | --- |
| Section 2.1 | [`Info`](HintLowerBound.lean#L28) | A normalized, monotone set function with diminishing returns. |
| Equation (1) | [`Half`](HintLowerBound.lean#L183) | An inequality for blocks of elements with a separate residual for each vertex. |
| Lemma 2 | [`extend_half`](HintLowerBound.lean#L253) | The graph extension preserves the inequality. |
| Lemma 3 | [`nodes_half`](HintLowerBound.lean#L312) and [`map_near`](HintLowerBound.lean#L421) | The recursive graph satisfies the inequality and contains the required edges between nonzero labels. |
| Theorem 4 | [`half_grouped`](HintLowerBound.lean#L471) and [`cube_bound`](HintLowerBound.lean#L538) | Grouping the vertices and isolating the exceptional fiber gives the information bound. |
| Theorem 1, storage upper bound | [`storage_bound`](Storage.lean#L64) | An injective storage encoder for a message set Ω over an alphabet of size $q$ satisfies $\lvert\Omega\rvert^2\le q^{4^k+2^k}$. |
| Theorem 1, broadcast lower bound | [`Decodes`](HintLowerBound.lean#L854) and [`hint_bound`](HintLowerBound.lean#L885) | An exact decoder with broadcast alphabet Γ satisfies $q^{4^k-2^k}\le\lvert\Gamma\rvert^2$ in the folded-cube specialization. |

A vertex in the paper corresponds to `Word Unit k`. The type stores `k` pairs of Boolean values and a final element of the one-element type `Unit`. The function `same` counts individual bit agreements across the pairs. The more general `cube_bound` and `hint_bound` allow any finite type in the last slot. Set it to `Unit` to recover the statements in the paper.

The broadcast theorem uses a finite alphabet Γ containing every possible broadcast. Taking Γ to be the image gives the paper's formulation. Lean proves the broadcast result via conditional information. The paper gives a shorter counting proof from the storage result.

## Scope

The coordinate transformation, the corollary for unequal capacities, and the matching binary construction and rank calculation are proved in the paper. These parts are outside the Lean files. The [Python checks](../code/verify.py) independently verify the transformation, binary ranks and decoding identities for $1\le k\le 6$.
