# What the Lean statements say

[Proof guide](README.md) · [Paper](../paper.pdf) · [Earlier bounds](../PRIOR-WORK.md)

## Which size question?

I use the [2019 journal version, Section 7](https://pure.mpg.de/rest/items/item_3156214_2/component/file_3339772/content?download=true#page=17). Let $L(f)$ denote the minimum number of ordinary gates for $f$. A function of $k$ multiplying a fixed polynomial in $n$ and $L(f)$ is allowed.

[Question.lean](Question.lean#L66) gives one function $\phi$ such that for every $n,k$ and every Boolean function of $n$ inputs, there is a safe circuit with

$$
\operatorname{size}(c)\le\phi(k)(L(f)+n+3)(n+1)^2.
$$

Here $`\phi(k)=2\,\text{factor}(k)+1`$. The last summand pays for negated literals when implemented as ordinary gates. [Network.lean](Network.lean#L121) identifies the minimum with the cost of a shared network. The bound also covers $n=0$, $k=0$ and $k>n$.

## Which inputs are covered?

A word assigns each position either a Boolean value or an unknown. A completion agrees at every known position. For each partial word $w$ with at most $k$ unknown coordinates, the condition holds for **both** $v=0$ and $v=1$.

$$
\operatorname{signal}(\mathrm{out},w)=v
\quad\Longleftrightarrow\quad
\text{every completion of }w\text{ gives }v\text{ on the source}.
$$

If the completions disagree, neither bit satisfies the right side, so the output is unknown. A single output works for all locations of the unknowns. The [expression version](Question.lean#L47) and the [numbered version](PairResult.lean#L8) also require agreement with the Boolean function on every total input.

## Theorem 1

The [input](PairCompiler.lean#L8) consists of $n,k$ and a valid nonempty list of $s$ instructions with $1\le k\le n$. Each instruction is a constant, an input, a negation or a binary AND or OR. The first record gives the output. A gate may refer to a record in the remaining suffix by its zero-based position there. Evaluation runs from the end of the list. [Emit.lean](Emit.lean#L199) defines ready references and three-valued evaluation. Duplicate and unused records count toward $s$. [Tape.lean](Tape.lean#L98) relates the expression and list representations.

[Construction.lean](Construction.lean#L25) chooses one finite program and two natural numbers $c,d$ **before** the input. For every such list it produces a valid nonempty circuit satisfying the condition above with

$$
S\le 2^{dk}(n+1)^d(s+1),\qquad T\le 2^{ck}(n+s+1)^c.
$$

Here $S$ counts output records, including input and constant records. $T$ includes the cost of loading the input, executing the program and a full traversal of the output. [Strong.lean](Strong.lean#L89) spells out the polynomial size consequence for $k\le a\lfloor\log_2(n+1)\rfloor$ with $a$ fixed.

### Time model

The [instruction set](PairMachine.lean#L50) operates on immutable pairs and the empty value. A fold pays for each cell it visits and for the work of its body. The [heap interpreter](Heap.lean#L110) uses zero for the empty address and stores two smaller addresses at each occupied address. It uses constant-time indexed reads and allocation. [Simulation](HeapTime.lean#L60) proves that the two clocks agree and limits growth to one new cell per charged step.

The gate references on the tapes are unary. [Tape.lean](Tape.lean#L43) proves that the encoding is injective and bounds the size of the expanded representation, even when some heap cells are shared. The time bound on the address machine is the starting point for the bit bound below.

### Finite control and bit cost

[The final theorem](StackTable.lean#L116) chooses a finite type of states, a deterministic device and two absolute exponents. These choices precede $n,k$ and every valid nonempty input list. Each of the eight stack tops has three possibilities, empty, zero or one. A [transition](StackTable.lean#L29) changes state and can pop, push a single bit or leave each stack alone. No step sees the stack length. The time bound appears in the theorem as an upper bound on the number of transitions. The machine is never given a clock, output or certificate.

The [input](PairCompiler.lean#L19) contains unary $n,k$ and the [gate records](PairWriter.lean#L20). The serialization in [StackTape](StackTape.lean#L18) writes a zero for an empty cell and a one after the two children of each pair. A tree with $j$ cell occurrences uses exactly $j$ bits. The [injectivity proofs](StackConstruction.lean) cover both the compiler input and the list returned for fixed $n$. The final theorem requires an empty input stack and every bit of the result on the output stack.

Let $T$ now denote any upper bound on the pointer time including input and output. Internally an address $j$ occupies $j$ ones followed by zero. A scan moves previously read fields to an undo stack. The [read](StackHeap.lean#L182) restores them and the [allocation](StackHeap.lean#L152) restores them above a new record. The [simulation](StackConstruction.lean#L44) gives the following bound on the number of bit transitions.

$$
200T(T+1)(4T+16)+4.
$$

[Closure under sums and products](StackConstruction.lean#L82) absorbs the overhead in $2^{ck}(n+s+1)^c$ with a new absolute $c$. The circuit is the same one as in the pointer theorem. The bound is for this bit machine. It makes no claim about the running time of the Lean elaborator or a specific physical processor.

### Relation to the paper

The checked construction uses $b=\ell(\ell(n))$ with $\ell(t)=1+\lfloor\log_2(t+1)\rfloor$. The [interpolation](Public.lean#L18) uses the old public point and up to $b$ private slots from each side. The [parity reports](Steps.lean#L74) each have $2k$ bits including padding. These conventions affect intermediate counts and give the same asymptotic size and time conclusions. The bit machine simulates the program in [Uniform.lean](Uniform.lean#L16).

## Theorem 2

The [elementary construction](HazardFPT.lean#L1054) gives an equivalent circuit for every budget. Signed input literals count as terminals in this estimate. [Question.lean](Question.lean#L53) puts the result in the form $C(k)(s+1)(n+1)^2$. [Growth.lean](Growth.lean#L14) identifies the explicit $C(k)$ in Section 4 with twice the formal factor and proves

$$
C(k)\le 2^{28(k+1)^2(\lfloor\log_2(k+2)\rfloor+1)}.
$$
