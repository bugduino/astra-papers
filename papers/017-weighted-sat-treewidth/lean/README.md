# Verification of the tree argument

Use Lean 4.19.0 and the pinned mathlib revision in [lakefile.toml](lakefile.toml). With Lean managed by elan, run these commands here.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Compare with [axioms.txt](axioms.txt). The audited declarations use only propext, Classical.choice and Quot.sound.

## What the proof assumes

[ProbeTree.lean](ProbeTree.lean) uses an arbitrary state space and one nonempty finite set of uniformly sampled probes for all nodes. A state can contain the whole history. Each probe gives a next state. A rank is a natural number attached to a state.

- `RankLife` says rank never increases and a positive rank drops on at least a fraction $\delta$ of probes.
- `TreeOK` supplies these hypotheses at every node. The two child ranks vanish when their parent is zero. When both children vanish the parent is at most $w$. Leaves are at most $2w$. Its index $D$ is a height bound.
- `survives` requires the root to remain positive before each of $H$ probes for every possible history. It makes no demand on the terminal rank after the last probe.

## What follows

Theorems `rank_bill`, `leaf` and `node` establish the potential inequalities. `horizon` and `certificate` turn survival into a lower bound on initial potential. `TreeOK.witness` combines the inequalities on an arbitrary tree. Finally `width_certificate` proves Lemma 4.2 under the abstract hypotheses including $1-\delta/2\ge0$.

$$
 1\le (1-\delta/2)^H 2^{2w+(w+1)D}.
$$

The formal proof sums over possible next probes. The paper chooses one attaining the average or better. The conclusion is the same.

The reduction from circuits, SAT priorities, code construction, equation image, local cut, marks, tree decomposition and logarithmic deduction are written arguments. The exact formula upper bound is also a written proof. Neither main theorem has an end-to-end Lean proof.
