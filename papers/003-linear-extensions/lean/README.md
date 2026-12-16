# Comparing linear extension counts in Lean

Suppose I add a task that has to come before $p_0$ and has no other constraints. Would I get the same number of schedules if I put it before $p_1$ instead? If the counts differ, which choice gives more schedules? The second question in the [paper](../paper.pdf) asks how often $p_0$ precedes $p_1$ in the original schedule.

The Lean development proves that a single construction preserves all four comparisons. Start with two fixed machines and count the binary witnesses each accepts on input $x$. Write $A$ and $B$ for those counts. The output encodes a partially ordered set $Q$ and two distinct maximal elements $p_0,p_1$. Let $Q_j$ add one new element below $p_j$ alone.

| On the original counts | After adding a leaf | In a uniform linear extension of $Q$ |
| --- | --- | --- |
| $A=B$ | $e(Q_1)=e(Q_0)$ | $\Pr[p_0\text{ precedes }p_1]=1/2$ |
| $A>B$ | $e(Q_1)>e(Q_0)$ | $\Pr[p_0\text{ precedes }p_1]>1/2$ |

Each row gives equivalences in both directions. In particular, the first row includes $A=B=0$. All three orders are connected, have height exactly two and have degree at most 82 overall and four on the lower level.

## Where to start

[theorem_one](Completeness.lean) proves membership and hardness for the two marked-order questions and for a pair of explicit posets. Each has an equality version and a strict version. [The statement guide](STATEMENTS.md) matches the hypotheses, conclusions and time bounds to their Lean definitions.

[ExactTests](Reduction.lean#L19) spells out the two order comparisons and the two probability comparisons. [HeightTwo](GraphOrder.lean#L19) includes strict transitivity, an edge, no chain of three elements, connectedness and both degree bounds. Every edge is therefore a cover. A linear extension in [Orders](Orders.lean) is a bijection from vertices to ranks that respects the strict relation.

[comparisons](Comparison.lean#L122) gives a binary output and bounds its length and the work charged by the compiler. [all_machines](Comparison.lean#L140) applies to any pair of the fixed polynomial-clock witness machines in [Families](Families.lean). [Uniform](Uniform.lean#L127) gives the four tests on a valid input matrix. The same verifier works for every numbering of its vertices.

## The four decision problems

I use a binary encoding with a unary vertex count, a separator, the strict relation in row-major order and two bit vectors marking the selected vertices. Each vector must contain exactly one 1. [accepts_iff](Domain.lean#L120) checks the length, the height and connectivity conditions and the two distinct maximal vertices. The input need not satisfy the degree bounds. Those bounds hold even for the hard instances produced by the reduction.

[yes](Languages.lean#L28) defines each problem directly in terms of orders and counts. All four reject malformed encodings. [all_strings](Languages.lean#L90) proves the count comparison for every string. [majority](Majority.lean#L63) uses one extra bit to turn the two counts into a single test for exactly half or more than half of the witnesses. On an invalid input the accepting count is one below half.

[balanced_reduction](Majority.lean#L160) starts from any fixed polynomial-clock machine using at least one random bit. It proves that the same output works for the leaf and ordering questions. [reductions](Languages.lean#L122) also allows a pair of machines whose witnesses have different lengths.

## How the proof fits together

| Part of the proof | Files |
| --- | --- |
| From witnesses to signed counts | [Programs](Programs.lean), [Tape](Tape.lean) and [Unroll](Unroll.lean) produce ordinary circuits. [Compiler](Compiler.lean), [Normalize](Normalize.lean) and [Deterministic](Deterministic.lean) preserve the difference of the counts, including unused inputs and repeated literals. |
| From signed counts to a graph | [Allocation](Allocation.lean) assigns fresh names. [GraphOrder](GraphOrder.lean) verifies the three posets. Two identical neighbor lists at different positions determine two distinct lower vertices. |
| Summing the pair orientations | [LinkAssembly](LinkAssembly.lean) calculates the signed factor. [Readout](Readout.lean) and [GraphSigns](GraphSigns.lean#L77) connect that calculation to the actual lists of neighbors. |
| Exact counts and ties | [Levels](Levels.lean), [Transfers](Transfers.lean) and [Endpoints](Endpoints.lean) bound the error from equal grid labels. [Density](Density.lean) constructs enough distinct labelings near a strictly positive example. [Agreement](Agreement.lean) proves both exact equality and strict comparison. |
| Output and input formats | [BinaryReduction](BinaryReduction.lean) gives a compact encoding of the marked adjacency lists. [MatrixOutput](MatrixOutput.lean#L98) gives a binary matrix and proves that it describes the same order and endpoints. |
| Counting in the other direction | [UniformWork](UniformWork.lean#L253) bounds the verifier on all binary inputs. For a valid encoding, its accepting witnesses count exactly the extensions in question. |

## A program for checking the witnesses

I use a small [language of bounded loops](Bounded.lean). A program contains three fixed formulas. One initializes a bit vector, another updates it once per vertex and the last checks the input and witness. The vector records the vertices reachable from vertex zero. The [header proof](Recognize.lean#L107) shows that the resulting test accepts precisely the intended inputs.

[clock](Rounds.lean#L100) bounds the operations of the interpreter for any fixed program. The program can read bits, do arithmetic on indices and loop over the vertices or witness positions. [agree](CheckCode.lean#L108) proves that each computed answer matches the witness predicate. [threshold](CheckCode.lean#L192) gives one program for each question and proves the exact half and majority tests on all binary strings.

I also implemented these checks with [binary stacks and unary counters](StackSyntax.lean). [Copying a stack](StackWires.lean) visits its symbols. [Multiplication](StackArith.lean) uses repeated addition. [Quantifiers](StackForms.lean) loop over the possible indices. The [verifier theorem](StackVerifier.lean) gives one fixed program for each question, with a polynomial bound on the number of steps. A single program handles both equality and strict majority by using the same acceptance count. It reads the instance and random bits from separate stacks.

I can group consecutive bits of the original tape into letters of a fixed width $k$. [TapeBlocks](TapeBlocks.lean) reads a letter, writes its replacement in reverse order and moves to the next position. [TapeSimulation](TapeSimulation.lean) shows that the binary machine uses exactly $3(k+1)$ steps per simulated step. The entire witness string is unchanged, so the two acceptance counts agree.

I use a [finite set of binary stacks](SweepStack.lean) with one column for each depth. At a step, the control looks at all the top symbols. It can copy, pop, push, clear or store a single bit on each stack. Two [passes](SweepRule.lean) over the [work tape](SweepTape.lean) make all these changes at once. I add a column even when all stacks shrink, so the duration depends only on the initial capacity and the step count.

[The binary simulation](SweepBinary.lean) uses one fixed machine. Starting with $h$ columns, it takes $(2h+t+2)t$ block steps to simulate $t$ stack steps. The [layout proof](SweepLayout.lean) shows that the initial binary tape determines the stack contents, including trailing zeros.

I compiled the [bounded programs](StackOps.lean) into [finite control](RegisterCode.lean) over named registers. The [wiring](RegisterBox.lean) keeps [unrelated stacks](RegisterFrame.lean) intact. A [conditional](RegisterCase.lean) reads a single bit. A [scan](RegisterScan.lean) pops one symbol and runs the body before [testing the stack](RegisterLoops.lean) again. The proofs for [primitives](StackAtoms.lean) and [composition](StackLink.lean) bound the number of register steps by five times the original operation count.

Once the machine has [recorded its answer](RegisterHalt.lean), extra steps preserve that bit. [The threshold proof](RegisterVerifier.lean) gives one binary machine per test with a polynomial clock and proves both comparisons, starting with the input and witness arranged in columns.

## Starting from the original tape

[BinaryMembership](BinaryMembership.lean) proves membership for the two equality tests and the two strict tests in the [binary machine model](Families.lean). For each question, I use the same fixed machine for both comparisons. On an input of length $n$ it reads $(n+1)^2+1$ witness bits. [RawThreshold](RawThreshold.lean) proves that each witness gives exactly the result of the counting experiment. This includes malformed inputs and witnesses ending in zeros.

The machine starts with the unary length, a zero, the instance and the witness. I [group consecutive bits](FeedInput.lean) and [reverse the order of the blocks](FeedTape.lean) to use the blank side for work. The [reader](FeedControl.lean) crosses only the blocks already consumed. A [bit read](FeedRead.lean) always returns to the same work row. [Register sweeps](FeedSweep.lean) preserve the unread input, and [the clock proof](FeedRun.lean) includes the return trips.

I use the [prefix](ReaderPrefix.lean) to count the instance bits and initialize [two counters](ReaderSquare.lean) for the witness. The [finite control](ReaderPlan.lean) pushes bits as it reads them. I reverse both stacks before the test so that each bit has its original position.

## Writing the reduction output

[OutputTrack](OutputTrack.lean) gives a binary machine for any string function I can implement in the bounded stack language. Each fixed-width block of the final tape represents one output bit or an empty slot. The proof checks every position, so it also identifies the end of the string.

I use [bounded searches](LayoutBits.lean) to [write the header, matrix and both marks](LayoutProgram.lean). [LayoutSlots](LayoutSlots.lean) distinguishes row numbers from upper vertex names. I keep the [last occurrence](LayoutCompress.lean) of each name, including when a name occurs in several rows. [LayoutTokens](LayoutTokens.lean) computes the distinct name count, incidence bits and marks given programs for the row count, token count, row of each token, equality and comparison with each endpoint.

I [locate a token](LayoutOffset.lean) by scanning the row lengths. This also handles empty rows. [LayoutRows](LayoutRows.lean) and [LayoutAddresses](LayoutAddresses.lean) reduce the two output formats to reading encoded vertex names and the two marks. I build the lists of rows by [concatenation](LayoutChunks.lean) and [bounded iteration](LayoutBatch.lean). [LayoutTemplates](LayoutTemplates.lean) gives programs for each fixed link and literal gadget.

Starting with signed rows of numbered variables, I [expand each row](LayoutExpand.lean) into [tickets](LayoutTicket.lean). Two [prefix sums](LayoutPrefix.lean) determine the path position and the next auxiliary name. [LayoutPlan](LayoutPlan.lean) proves that the two passes reproduce the schedule in [Emitter](Emitter.lean). The result in [LayoutEmit](LayoutEmit.lean) takes programs for reading the signed rows and produces both binary writers.

I number the variables in order of last occurrence, with the sign variable included at the start of the list before removing repeats. [LayoutIndex](LayoutIndex.lean) proves that counting the initial unequal entries gives the same index as the reference search. [LayoutNamed](LayoutNamed.lean) uses this to write both outputs given programs for the normalized row count, row arities, signs and equality of names.

I [count earlier occurrences](LayoutOccurrences.lean) of each name, including any earlier entries of the same row. This gives the [copy number](LayoutNumber.lean). I add the [chain of equalities](LayoutChains.lean) at the last occurrence. [LayoutRef](LayoutRef.lean) identifies each name by a source position and a copy number. [LayoutNormalize](LayoutNormalize.lean) proves that both binary writers can start from the rows before splitting.

I encode a [wire](GateNames.lean) by its side, kind, position and slot. The [row templates](GateRows.lean) give the same names and signs as the circuit compiler, including the slack variables. [GatePrograms](GatePrograms.lean) constructs both binary writers from programs that give the gate count, read one gate and return the final output index.

I compile each [formula](GateTree.lean) separately. The [offsets](GateLayer.lean) count gates above and below each register. Reading a witness bit directly costs no gate, which matters in the [initial layer](GateInitial.lean). A [transition](GateStep.lean) writes a fresh result for every register. I [renumber the inputs](GateRemap.lean) of each transition and [repeat it](GateClock.lean) for the prescribed clock. The theorem `Gate.writers` in [GateStep](GateStep.lean) gives both binary machines for every pair of source programs.

## Two explicit posets

[PairOrder](PairOrder.lean) accepts two separate strict relation matrices on the same number of vertices. I use a common unary vertex count followed by the two matrices in row-major order. The test compares the second count with the first. It checks both relations and rejects invalid strings. Empty and disconnected orders are permitted. The height and degree bounds apply to the outputs of the reduction. [PairLayout](PairLayout.lean) writes the two leaf orders with the new vertex numbered zero. The same relabeling works for both matrices. [PairTransfer](PairTransfer.lean) proves that both matrices preserve the degree, connectivity and height guarantees, as well as equality and strict comparison.

## Counting by upper subsets

I also count extensions by specifying the last upper vertex. Removing it can leave isolated lower vertices. [DeleteVertex](DeleteVertex.lean) and [IsolatedRanks](IsolatedRanks.lean) give the exact number of ways to insert them. [SubsetCounts](SubsetCounts.lean) proves the resulting recurrence. For the [marked count](SubsetOrder.lean), I give weight zero to a subset containing the second mark without the first. These proofs concern the recurrence itself. The Python program evaluates examples separately.

## Scope of the time bounds

The output machines in [EmitBound](EmitBound.lean) and [EmitBits](EmitBits.lean) have explicit step bounds. [SourceWork](SourceWork.lean), [StreamWork](StreamWork.lean) and [Comparison](Comparison.lean) account for operations including visits to gates, table probes, comparisons of names and matrix construction.

For the complexity result I use a separate machine bound. [uniform_reductions](Completeness.lean) fixes two binary writers before quantifying over the input. Each starts on the ordinary instance tape with no witness. A fixed finite decoder reads successive blocks after a polynomial number of steps. It returns one bit at every output position and an empty slot at every later position. The polynomial may depend on the source machines. It need not bound the execution time of Lean or the Python examples.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git, curl and Make. From the study directory run

```sh
make deps
make proof
make check
```

[Audit](Audit.lean) checks every theorem in the listed modules against `propext`, `Classical.choice` and `Quot.sound`. [Integration](Integration.lean) runs the full compiler on two identical machines and tests a three-vertex order, invalid encodings and witness padding. The Python examples independently compare exact counts on smaller orders. The [toolchain](lean-toolchain), [configuration](lakefile.toml) and [manifest](lake-manifest.json) pin the dependencies.
