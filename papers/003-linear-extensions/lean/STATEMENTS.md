# Theorem 1 and its Lean statement

[Theorem 1 in the paper](../paper.pdf#page=1) asks whether moving one leaf between two specified maximal vertices changes the extension count. The other question asks how often one of these vertices precedes the other. The Lean entry point is [`Study003.Language.theorem_one`](Completeness.lean). It gives both membership and hardness for equality and strict comparison.

## What is compared

A linear extension is a [bijection from vertices to ranks](Orders.lean) preserving every strict precedence. I use $e(R)$ for the number of such bijections. The probability uses the number of extensions placing the first mark before the second divided by the total. A valid input has at least one extension.

| Question | Lean predicate | Equality | Strict comparison |
| --- | --- | --- | --- |
| Move the leaf | [`Language.yes .leaf`](Languages.lean) | $e(Q_1)=e(Q_0)$ | $e(Q_1)>e(Q_0)$ |
| Compare the marks | [`Language.yes .order`](Languages.lean) | $\Pr_Q[p_0<p_1]=1/2$ | $\Pr_Q[p_0<p_1]>1/2$ |
| Supply both matrices | [`Paired.yes`](PairOrder.lean) | $e(R_1)=e(R_0)$ | $e(R_1)>e(R_0)$ |

Here $p_0<p_1$ inside the probability refers to their positions in a uniformly chosen extension. In Lean, `false` denotes index zero and `true` denotes index one. The new vertex of $Q_j$ precedes only $p_j$. The two questions on $Q$ have the same answer on every output of this reduction. An arbitrary marked input need not have this property.

## Inputs and guarantees

- [Domain.Instance](Domain.lean) requires a connected strict order with an edge and no chain of three elements, together with two distinct maximal marks. The encoding gives the vertex count in unary, a zero separator, one matrix and two vectors, each with a single set bit.
- [Paired.legal](PairOrder.lean) uses one unary count and two strict relation matrices of that size. The matrices may represent arbitrary strict partial orders, including empty or disconnected orders. Both input formats reject malformed strings.
- [HeightTwo](GraphOrder.lean) also gives the degree bounds on hard instances. Every relation is a cover. The undirected degree is at most 82 at every vertex and at most four at every lower vertex.
- [Related](Completeness.lean) holds on every output, including no instances. The same bijection identifies both explicit matrices with the two leaf orders. The common order and both leaf orders satisfy all three graph restrictions.
- [ExactTests](Reduction.lean) and [comparisons](Comparison.lean) give the equivalences for every input and both choices of test, including the case where both witness counts are zero.

## Quantifiers and time

I use a [fixed binary tape machine](Tape.lean) with a polynomial witness width and a polynomial clock. [Families](Families.lean) specifies the initial tape as the unary input length, a zero, the instance and the witness. The two machines in [source](Languages.lean) may use different polynomials. Their accepted witness counts determine a tie or a strict inequality. The equivalent tests used for membership compare one machine's accepted count with half the witness space. [to_source](Majority.lean) supplies a second machine accepting exactly half.

[Complete](Completeness.lean) includes membership in both formulations. For hardness it quantifies over every language defined by a pair of source machines. [uniform_reductions](Completeness.lean) gives one marked output function for both questions and a second function producing the two matrices. Each function is fixed before the input is chosen.

| Step | Where it is checked |
| --- | --- |
| Membership on arbitrary strings, including invalid encodings | [BinaryMembership](BinaryMembership.lean) and [PairOrder](PairOrder.lean) |
| The instance and witness projections, every transition and the output register | [GateInitial](GateInitial.lean), [GateClock](GateClock.lean), [GateStep](GateStep.lean) |
| Gate signs, count preservation and occurrences | [Compiler](Compiler.lean), [Normalize](Normalize.lean), [GateRows](GateRows.lean) and [LayoutNormalize](LayoutNormalize.lean) |
| Header, entries, marks and the second format | [LayoutProgram](LayoutProgram.lean), [PairLayout](PairLayout.lean) and [PairTransfer](PairTransfer.lean) |
| A fixed machine for the entire reduction | [Gate.writers](GateStep.lean) and [Feed.Writes](OutputTrack.lean) |

Each writer starts on the instance with no witness. After a polynomial number of local steps, a fixed finite decoder reads one block per output position. The result agrees with the output string at every index and is empty beyond the end. The time bound covers generating the gates and constructing the output. The proof uses this binary machine convention throughout. It does not formalize a comparison of all machine conventions.

## The counting argument

The [link signs](Link.lean) give the three positivity conditions in Lemma 2. [LinkWeights](LinkWeights.lean) and [LinkAssembly](LinkAssembly.lean) evaluate the clauses and sum over orientations. [GraphSigns](GraphSigns.lean) applies those identities to the generated graph. [Density](Density.lean) and [Agreement](Agreement.lean) prove the exact comparisons using finer finite grids. This is a separate proof of the result obtained by integration in the paper.

The recurrence in Section 7 is proved for [nonempty allowed subsets](SubsetCounts.lean), with [one forbidden pattern](SubsetOrder.lean) for a prescribed ordering. The Python examples evaluate this recurrence on concrete graphs. Their execution is separate from the Lean proof.
