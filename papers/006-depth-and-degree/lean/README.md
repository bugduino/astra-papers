# Study 006 · Lean checks for the circuit depth bound

[Paper](../paper.pdf) · [Source](FaceDepth.lean) · Partial verification

## The finite depth inequality

[FaceDepth.lean](FaceDepth.lean) implements the finite statement behind Lemma 3.1. Here $n$ denotes the coordinate count of the projected sets, called $m$ in the paper. A tree has singleton leaves, finite unions and pairwise sums. Its support function is unchanged if each output set is replaced by its convex hull.

- `FaceDepth.survival_bound` sums an indicator of a nonsingleton exposed set over sequences of $t$ coordinates. The choice of sign may depend on the earlier choices and the new coordinate.
- `FaceDepth.depth_inequality` requires $d\le n$, at least $d$ differing coordinates for **every** distinct pair of root points, a binary set $F$, and a nonempty finite set $Q$. The two `covers` assumptions express equality of support values in every real direction between the root and $F+Q$.

If $2^t<|F|$ and $h$ is the tree depth, the verified conclusion is

$$
(2n)^t \le 4^h(2n-d)^t.
$$

The majority choice of signs and its lower bound on surviving witnesses are part of the proof. Supplying the separated sets from the CNFs, translating signed or rational circuits, unfolding shared gates, balancing formulas, and deriving the asymptotic and degree bounds are written arguments. The Lean file does not establish Theorem 1.1 as a whole.

## Reproduce the formal checks

From the study directory with [elan](https://github.com/leanprover/elan) and GNU Make installed, run

~~~sh
make deps
make proof
~~~

The project pins Lean 4.19.0 in [lean-toolchain](lean-toolchain) and Mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b) in [lakefile.toml](lakefile.toml). The first run needs network access to obtain the toolchain, dependencies and compiled imports. Lake builds the local file and prints the axioms of the listed results. The only axioms reported in the tested builds are propositional extensionality, classical choice and quotient soundness, or a subset of those three.
