# Scope of the formal proof

The accompanying Lean 4 development proves **Theorem 2** of the [paper](../paper.pdf), including the existence of a single overhead function that works for every finite input type. In the code the parameter is `d`, called $k$ in the paper.

Theorem 1, which gives a sharper single-exponential dependence on $k$ and a deterministic generation time, has a separate written proof. Its compressed coloring and interpolation argument are outside this Lean development.

## Check the theorem

Install [elan](https://github.com/leanprover/elan) and run `make deps` followed by `make proof` from the parent study directory. The [toolchain](lean-toolchain), [configuration](lakefile.toml) and [manifest](lake-manifest.json) pin the dependencies. From this folder, `lake build` rechecks changed sources after setup.

The two `#print axioms` commands at the end of [HazardFPT.lean](HazardFPT.lean) report which axioms the proofs use. The checked declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The proof uses classical choice to establish that suitable circuits exist.

## Reading the code

| Declaration | What to check |
| --- | --- |
| [`E.stable`](HazardFPT.lean#L66) | A controlling value at one input suffices. For the other value both inputs must be stable. |
| [`E.nodes`](HazardFPT.lean#L89) | Distinct subexpressions count once. Signed input literals count as terminals. |
| [`complete_and_run`](HazardFPT.lean#L300) | Substituting separators at literal leaves lets the ordinary circuit be reused. |
| [`selectors`](HazardFPT.lean#L447) | A small family isolates a specified input against the stars of one party. |
| [`promote`](HazardFPT.lean#L586) | An uncovered star moves into an owned mask and reduces one of the two counters. |
| [`covered`](HazardFPT.lean#L685) | Parity after deleting the covered star separates the two sets. |
| [`induct_cost`](HazardFPT.lean#L835) | The recursion pays for shared successors once. |
| [`factor`](HazardFPT.lean#L928) | The explicit numerical function is $C(k)/2$ in the paper's notation. |
| [`Correct` and `compile`](HazardFPT.lean#L1047) | All complete inputs agree, and stability on every allowed partial input is equivalent to agreement of all completions. |
| [`fixed_parameter`](HazardFPT.lean#L1080) | The existential function precedes the universal quantifiers over input type, budget and circuit. |

The formal argument includes $n=0$, $k=0$ and $k>n$. To count NOT gates on negative literals explicitly one can add at most one gate per input, preserving fixed-parameter size.
