# Hazard-free circuits in Lean

[Paper](../paper.pdf) · [Study overview](../README.md) · [Mathematical statements](STATEMENTS.md)

Can one circuit handle every placement of up to $k$ unknown bits without an exponent of $n$ that grows with $k$? The answer is yes. The construction also has polynomial overhead when $k$ is at most a fixed multiple of $\log n$.

## Where to start

| Question | Lean result |
| --- | --- |
| What does it mean for every completion to agree? | [Safe](Question.lean#L47) for circuits and [Correct](PairResult.lean#L8) for instruction lists |
| Does the bound answer Section 7 of the 2019 journal paper? | [journal_question](Question.lean#L66) and [network_bound](Network.lean#L131) |
| What is the explicit factor in Theorem 2? | [theorem_two](Question.lean#L53) and [factor_growth](Growth.lean#L23) |
| How large is the circuit in Theorem 1? | [strong_size](Strong.lean#L56), [strong_program](Addressed.lean#L12) and [logarithmic_size](Strong.lean#L89) |
| Can a single algorithm build it within the claimed time? | [uniform](Uniform.lean#L16) for the program and [construction](Construction.lean#L25) for its execution on a heap |
| Does the same bound hold when every bit operation is charged? | [circuit_compiler](StackTable.lean#L116) for a fixed finite controller and eight binary stacks |

## What the program does

I use a list of instructions so a gate can refer to an earlier result many times. A single program takes $n$, $k$ and this list. It builds a second list. If the source has $s$ instructions, two absolute constants $c,d$ give

$$
\text{output length}\le 2^{dk}(n+1)^d(s+1),\qquad
\text{time}\le 2^{ck}(n+s+1)^c.
$$

The main argument has four parts.

1. [Generate partitions](PairSchedule.lean). A family of hashes separates small sets of input positions. The program enumerates possible group sizes, then combines local hashes using the total budget. Every choice needed by either side occurs in a bounded list.
2. [Construct the colorings](PairGreedy.lean). The program builds the [finite field](PairField.lean), enumerates prescriptions and chooses maps that cover a guaranteed fraction of the remaining requests. It [evaluates the name of a position](PairName.lean) over this field.
3. [Resolve the messages](PairRespond.lean). The program builds both [lists of announcements](PairSend.lean), [interpolates](PairCurve.lean) and tests the candidates in order. Even fictitious messages have a specified response.
4. [Write the circuit](PairCompiler.lean). The program copies both signs of the input circuit, builds parity tests and reuses previously written gates. [Uniform.lean](Uniform.lean) supplies the concrete partition and color programs.

The [machine](PairMachine.lean) uses immutable pairs. [Heap.lean](Heap.lean) represents them by numeric addresses and [HeapTime.lean](HeapTime.lean#L60) proves that the address interpreter has the same clock. [Tape.lean](Tape.lean) bounds the size of the input and output encodings. The theorem includes loading the input and traversing the output.

Appendix A describes the small differences between the two constructions. The Lean result is a proof of existence of a single program in this model. The two examples in the introduction and Section 3 illustrate the proof. The counts in [Section 7](../paper.pdf#page=9) use unpadded parity reports. The checked construction uses the padding described in [the statement guide](STATEMENTS.md). The [Python examples](../code/check_hazards.py) are independent tests.

## From addresses to bits

[Appendix B](../paper.pdf#page=14) explains the simulation. These are the main steps in the Lean proof.

1. [StackControl](StackControl.lean) defines a deterministic transition and bounds the program counters. [StackWords](StackWords.lean) implements address transfers one bit at a time.
2. [StackHeap](StackHeap.lean) scans the heap and restores every record. [StackProgram](StackProgram.lean) translates pointer instructions. [StackFold](StackFold.lean#L45) proves the invariant for nested folds. [StackExecute](StackExecute.lean#L46) covers every instruction and reproduces the heap and result pointer.
3. [StackTape](StackTape.lean) proves unique parsing, input loading and output serialization. [StackConstruction](StackConstruction.lean#L44) combines these with the time bound, then applies the result to the compiler from Theorem 1.
4. [StackTable](StackTable.lean#L116) gives the finite transition table and states the circuit guarantees explicitly. Both the state space and the eight top symbols have finite ranges. The transition has no heap lookup or word-copy operation.

[CheckBits](../code/CheckBits.lean) runs 12 small programs and inputs against direct tree evaluation, including an empty fold, a nested fold and two references to the same value. These tests are separate from the theorem.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git, curl and Make. From the study directory run

```sh
make deps
make proof
make check
```

[Audit.lean](Audit.lean) checks the axiom dependencies of every theorem in the study modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [toolchain](lean-toolchain), [configuration](lakefile.toml) and [manifest](lake-manifest.json) pin Lean and its dependencies. The proof target also runs the bit-machine examples. The last command checks the Python output against [expected.txt](../code/expected.txt).
