# Lean coverage for Study 007

[Paper](../paper.pdf) · [Source](Guards.lean) · Partial verification

## Local comparisons and Boolean arithmetic

[Guards.lean](Guards.lean) works over the reals for the clips and masses. The code names the amplitude $m$ in place of $M$.

- `Guards.rounding_fractional` and `Guards.continuing_fractional` prove that a strictly fractional comparison incurs the full amplitude as a penalty. The continuation lemma uses $z=D(M-T)$, $D\ge1$ and $T>0$.
- `Guards.rounding_clear` and `Guards.continuing_clear` prove zero penalty outside the two ambiguity bands, including the endpoints.
- `Guards.and_total` and `Guards.and_error` verify the sum of the two output masses and the bound on the wrong mass by the two input errors. The calculation does not assume independent random samples.

For the simultaneous bound used in Section 3.1, see [Study 005](../../005-weighted-counts/lean/README.md). Its new trial parameters and height estimates are justified in writing here.

## The coprimality argument

`Clearing.degree_slack` proves $2+N(H+1)<(N+2)(H+2)$ for natural numbers $N,H$. The identification of the left side as a degree bound for the cleared expression is a written argument.

`Clearing.exclude_prime` works in a commutative ring. Suppose a prime $c$ divides $ap^n$, divides neither $a$ nor $u$, and $p$ divides $q$. Then $c$ does not divide $q+u$. In Section 6.3, $p$ is the stripped base, $a$ is the coordinate monomial, $q$ is the denominator before perturbation and $u$ is the added term. The argument that these particular polynomials satisfy the hypotheses, the separate exclusion of coordinate factors and the alternative height proof are in the paper.

The stage invariants, amplification, global error budget, construction size, geometric result and both complexity implications remain outside the formalization.

## Reproduce the formal checks

From the study directory with [elan](https://github.com/leanprover/elan) and GNU Make installed, run

~~~sh
make deps
make proof
~~~

The project pins Lean 4.19.0 in [lean-toolchain](lean-toolchain) and Mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b) in [lakefile.toml](lakefile.toml). The first run needs network access to obtain the toolchain, dependencies and compiled imports. Lake builds the local file and prints the axioms of the listed results. The only axioms reported in the tested builds are propositional extensionality, classical choice and quotient soundness, or a subset of those three.
