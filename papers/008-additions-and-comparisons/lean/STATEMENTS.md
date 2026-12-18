# What the formal statements say

[Study](../README.md) · [Lean guide](README.md) · [Theorems](Study008.lean)

For a second formulation, [CheckStatements.lean](../code/CheckStatements.lean) states both bounds directly with coordinate products, dot products and finite maxima. It quantifies over each of the two program grammars and writes out both error guarantees. The same file states Corollary 8.1 with separate prices for zeros and ones. Lean derives these statements from the main proofs. The command `make proof` runs this check after building the library.

## Objects being computed

A bit string is a map from `Fin N` to `Bool`. The [word map](Pinning.lean) embeds it injectively in the real coordinate space. A family is a finite **set** of such vectors. Duplicate projected words never acquire extra weight. In [Audit](Audit.lean), `occupied` retains the coordinates with value one. For each binary family the conclusions of `partition_eq` and `support_eq` identify the formal objects with

$$
Z_F(X)=\sum_{y\in F}\prod_{i:y_i=1}X_i,\qquad
h_F(w)=\max_{y\in F}\sum_{i:y_i=1}w_i.
$$

The second identity uses nonemptiness. It is proved for both families. The support predicate requires an attained maximum at **every** real vector. It cannot be met by a loose upper bound.

## Operations, sharing and accuracy

Both inductive program types in [Programs](Programs.lean) retain every earlier wire in the set of available functions. A step has to use functions already present. Identifying two equal functions leaves all future uses available. The step count records each charged instruction even when it produces a function already in the set.

- `Positive` allows positive real constants, variables, multiplication, division and binary addition. Only addition increments the count. `Approximates` in [FiniteBounds](FiniteBounds.lean) requires $K\ge1$ and both inequalities for every input with every coordinate strictly positive. Lean's division is total. `Positive.pos` proves positivity on the entire domain, so a zero denominator cannot be used there.
- `Signed` allows arbitrary real constants, scalar multiples and sums for free. This generates every finite affine combination. Binary maximum and minimum each increment the count by one. A scalar ReLU is the maximum with zero. The error bound is a single real number for all prices, with no restriction on sign or magnitude of the prices.
- In both statements the tolerance is quantified with the circuit. It can vary with the dimension. The proof in [Growth](Growth.lean) allows the intermediate residual bound to depend on direction. The initial hypothesis still requires a uniform output guarantee. Lean uses natural logarithms and the exponential map. Changing the base consistently leaves the leading slope and the ratio of logarithms unchanged.

## The table family

[Decision](Decision.lean) defines `Astra.Study.words N` without any choice of a good matrix as an argument. For every $N$ at or above the explicit cutoff in [AllLengths](AllLengths.lean), any circuit satisfying the corresponding hypotheses obeys

$$
N^4\le (2^{103}s\lfloor\log_2 N\rfloor^3)^3.
$$

Here $s$ is the actual cost. The proof uses the largest fitting scale and checks the gap to the next cutoff. This covers all sufficiently large lengths, including the lengths between successive scales. The minimum scale $L=2^{51}$ makes the threshold impractical for direct experiments.

The header supplies four bucket maps, tuples of labels, two integer arrays and one mixing system. A reader re-encodes the fields after decoding, rejecting noncanonical header values. Reports use the specified low bits. The [table proof](Table.lean) finds a header for which the reports retain the exact sums. Only the lower bound chooses this header. A membership test uses whatever header is in the word.

[Measured](Measured.lean) defines a scan with an output and a tick count. It computes slot membership by testing candidate positions and counting earlier matches. [Reader](Reader.lean) checks the selected formula interval before visiting its clauses. [UniformTest](UniformTest.lean) proves both

- acceptance if and only if the given string's word is in the family, and
- at most $1+6N+12N^2+20N^5$ innermost iterations.

These statements include the branch below the first cutoff. A scan tick counts the inner test or summand. It is not the wall time of evaluating proof terms or enumerating the finite set of accepted words.

The separate tail can realize every valid tail word. For a formula with $n$ variables and $c$ clauses, `reduction` fixes its encoding and the flag in this tail at length $10(n+1024(c+1)^2)+2$. Completion is equivalent in both directions to satisfying the formula. This reduction supplies no lower bound for Boolean SAT circuits.

## The flagged family

[Flagged](Flagged.lean) defines `Astra.CNF.flagged P` on exactly $5P+1$ coordinates. Its special word has all bits zero. All other words must have a set flag. The [parser](Parse.lean) takes two most-significant-bit-first fields of width $\lceil\log_2(P+1)\rceil$ for the skip and count. An index is one-based, has width $\lceil\log_2(4P+1)\rceil$, and must be valid even when another literal has already satisfied the clause. A sign of one negates the variable. Repetition and unused bits are allowed. The table header's separate integer convention has no role in this parser.

`Astra.CNF.formula_face` fixes the flag and formula. Projection to the used assignment coordinates gives exactly the satisfying assignments. [Embedding](Embedding.lean) applies that equivalence to the Boolean construction. Every table with the prescribed report extends, and every satisfying extension projects to a table with that report. A particular formula may depend on the report. The resulting face is used to lower-bound circuits for the whole flagged family.

In [SAT](SAT.lean), for **every** real $\varepsilon>0$ there is a threshold for **all** $P$ beyond it. An integer lower bound $g$ can be chosen before either circuit and satisfies

$$
g\ge (5P+1)^{\alpha-\varepsilon},\qquad
\alpha=\frac{\log 256}{\log 100}=\frac4{1+\log_2 5}.
$$

`Required P g` is a conjunction of two universal circuit statements. The proof charges signed constant multiplication through low-bit arithmetic, gives an injective scaled report, pays for all pinned output bits, and bounds the clauses, assignment indices and actual formula bits. It uses no external matrix multiplication exponent. The logarithmic slack in passing to arbitrary lengths is why the theorem quantifies over positive $\varepsilon$.

## Corollary 8.1 and Problem 6

The reference is [Jukna, Seiwert and Sergeev, Problem 6](https://eccc.weizmann.ac.il/report/2020/178/download/#page=16). In the following statements the namespace is `Astra.JSS`. The answer here concerns the size needed to compute a tropical polynomial of modest degree.

| Mathematical requirement | What Lean checks |
| --- | --- |
| A genuine tropical polynomial | [Paired](Paired.lean) defines a minimum over a nonempty finite family. Each `term` sums a set of distinct variables with coefficient one. `arity` gives $2N$ inputs and `degree` gives exactly $N$ variables in each term. |
| An explicit monomial test | `term_test` checks both directions, including rejection of a set that omits a pair or selects both bits. `table_test` keeps the scan bound for the decoded word. `flagged_test` uses the actual flag and parser predicate. The linear work to read and compare incidence vectors is described in the paper, outside the scan count. |
| A circuit with unrestricted subtraction | [Tropical](Tropical.lean) defines `Circuit I m s A`. Input variables and arbitrary real constants are free. Binary addition and subtraction increment $s$. Minimum increments both $m$ and $s$. Each step retains every earlier wire in $A$. `Circuit.count` proves $m\le s$. `realizable` constructs a program containing the target, starting even from the empty program. |
| Semantic correctness | The hypotheses of `table_bound` and `flagged_bound` require only that the selected output agree on **all nonnegative inputs**. Intermediate wires can be negative. `transfer` needs only strictly positive prices. |
| A single circuit for all objectives | `Circuit.simulate` constructs one signed program with $m$ comparisons. In `Tracks`, the slope and residual function are fixed before the objective is chosen. Only the threshold for the common shift can depend on that objective. `transfer` identifies the output by comparing two shifts. |

`table_bound` gives $N^4\le(2^{103}m\lfloor\log_2 N\rfloor^3)^3$. In `superlinear`, for **every** natural number $C$, all sufficiently large $N$ and every such circuit, $C(2N)<m\le s$. In `flagged_bound`, for every real $\varepsilon>0$ and all sufficiently large $P$, $(5P+1)^{\alpha-\varepsilon}\le m\le s$. The number of inputs in that case is $2(5P+1)$.

For another way to read the exact hypotheses, see [CheckStatements](../code/CheckStatements.lean). `LiteralTest.min_table` and `LiteralTest.min_sat` quantify over two independent arrays of nonnegative prices and directly sum the chosen entries. They use the same circuit grammar. This checks the translation from the formula to the code, without assuming that the two price arrays come from a common shift. The discussion of prior work and priority is separate from the formal proof.
