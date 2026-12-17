# Lean coverage for Study 005

[Paper](../paper.pdf) · [Source](ShiftGrid.lean) · Partial verification

## From integer rows to a simultaneous shift bound

[ShiftGrid.lean](ShiftGrid.lean) uses real inputs and integer coefficient rows of bounded height $B$. The code uses $n$ for the dimension called $r$ in Section 2.

- `ShiftGrid.bounded_relation` produces a nonzero bounded integer relation among $n+1$ rows with $n$ columns.
- `ShiftGrid.scale_cover` selects at most $n$ representatives covering the positive values of a finite set of such rows up to a multiplicative factor $(n+1)(2(n+1)B+1)^n$.
- `ShiftGrid.simultaneous` bounds the size of a finite separated set of ambiguous shifts by $n^2$. Every shift may use a different pair of bounded forms. For positive values $a,b$ the ambiguity condition is $\rho b\le 2a$ and $a\le 2\rho b$.

Lemma 2.2 uses this with the geometric list of $2n^2+1$ shifts. The explicit grid, its instantiation for each algorithm and the height estimates are in the written argument.

## Passing from conditional to full laws

`WitnessLaw.tv_transfer` works on a finite set. Write the two laws as $ap+r$ and $bq+s$, where $p,q$ have mass one and $r,s$ have masses $1-a,1-b$. Given nonnegative entries and $p_i\le(1+e)q_i$, $q_i\le(1+e)p_i$ with $e\ge0$, the theorem bounds half the sum of absolute differences by $(1-a)+(1-b)+e$.

In Section 6, $p,q$ are the laws conditional on the retained face, extended by zero. The discarded masses are each at most $2^{m-B_0}$ and $e=2^{4m/q_0}-1$. The argument establishing those estimates from the geometry, the log-sum estimate and Theorems 1.1 and 1.2 are outside this Lean file.

## Reproduce the formal checks

From the study directory with [elan](https://github.com/leanprover/elan) and GNU Make installed, run

~~~sh
make deps
make proof
~~~

The project pins Lean 4.19.0 in [lean-toolchain](lean-toolchain) and Mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b) in [lakefile.toml](lakefile.toml). The first run needs network access to obtain the toolchain, dependencies and compiled imports. Lake builds the local file and prints the axioms of the listed results. The only axioms reported in the tested builds are propositional extensionality, classical choice and quotient soundness, or a subset of those three.
