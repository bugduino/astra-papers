# The open question and the formal statement

Sebastian Ben Daniel asks in [Section 14, question 1](https://arxiv.org/html/2610.11432v1#S14) what follows if the success guarantee in the explicit affine model reaches $C/n$ for a constant $C$. The [paper](../paper.pdf) proves the implication for **each fixed real $C>1$**. There is no assertion at $C=1$ or for an excess over one that vanishes with $n$.

## Input and output

The definitions below spell out [the published model](https://arxiv.org/html/2610.11432v1#S2) as used by [`Description.Isolator`](Encoded.lean#L57).

| Mathematical object | Representation |
| --- | --- |
| Witness register | `V I` is the set of bit vectors indexed by a finite type `I`. The number of witness bits is $n=$ `Fintype.card I`. |
| Circuit input | [`Program`](Syntax.lean) lists gates with two references and a Boolean truth table. [`encode`](Encoded.lean) includes the values in literal slots, every instruction and the output reference. |
| Nonuniform isolator | For a given shape, a single output circuit must work for every program and every assignment of the literal slots. One polynomial bounds all shapes. [`Net`](Circuit.lean) counts two-input gates, permits fan-out and allows fixed wiring and constants. |
| Random seed | [`D.avg`](Chance.lean) on `V (Fin s)` gives equal weight to all $2^s$ strings. The size of the seed is polynomial in the description length. |
| Affine promise | [`Flat`](Binary.lean#L11) is closure under $x+y+z$ over the binary field. Nonemptiness is a separate premise. Translating by any solution makes the set contain zero and closes it under addition. Conversely, every affine translate has this closure. |
| Explicit equations | Each row is an affine Boolean function $r$ whose equation is $r(z)=0$. [`coeff`](Question.lean#L37) lists $r(0)$ and $r(e_i)+r(0)$, the right-hand side and matrix entries. [`row_ext` and `dot`](Dots.lean) give uniqueness and evaluation from these bits. The network computes every coefficient jointly. |
| Variable output lengths | A fixed polynomial row capacity accommodates shorter systems by padding with $0=0$. Repeated and inconsistent equations are allowed. |
| Success | For every sufficiently large arity and every promised circuit, the probability of **exactly one** witness satisfying the original circuit and the output equations is at least $C/n$. There is no probability distribution on input circuits. No basis is provided. |

## Shape and length

The input shape is given by the number $a$ of parameter slots, the witness arity $n$ and a gate capacity $L$. There are $R=2+a+n+L$ possible references. Each instruction block uses one bit per possible operation and pair of references plus a bit for an unused position. Thus the array length is $D=a+R+L(16R^2+1)$. Unwritten references read zero. [`faithful`](Encoded.lean#L19) proves injectivity within a shape. [`room_bound`](Encoded.lean) proves a polynomial upper bound for the templates used in the reduction.

To relate these arrays to a conventional length-indexed circuit encoding, fix the index order and prepend the shape as a header. A length-indexed isolator specializes to the arrays by fixing the header. One can also translate the instruction blocks to ordinary gate records with padding to a common length, keeping every unused witness input. This costs polynomial size. The reverse convention permits multiplexing over at most $(D+1)^3$ possible shapes at a fixed length, with common padding for the seeds and outputs.

This correspondence between encoding conventions is a mathematical explanation. The Lean proof uses the concrete array format directly. Its implication needs only the direction from a length-indexed isolator to the shape-indexed premise. No assumption of equal behavior on different descriptions of the same predicate enters this argument.

## Where the promise is used

The compiled circuit in [Combine.lean](Combine.lean) shares one witness register across its source instances. The filter can depend on the complete list and all the chosen regions. A bound on the number of possible affine retained sets controls this dependence. There is no requirement that the internal behavior of the isolator be determined by its output.

The starting and intermediate lists can have nonaffine solution sets. [`final_pay`](Sources.lean) invokes the success guarantee only after all but the protected source are empty and its region is nonempty. The test in [Detect.lean](Detect.lean#L10) fixes the protected source's witness as advice while varying a different input. The final decision circuit stores only polynomially many selected tests.

## Conclusion

[Main.lean](Main.lean) treats a language as a predicate on binary strings at each length. Its NP verifier has fixed finite control and a two-way binary tape. The initial head is between the input and witness. Each is written outward in pairs $1b$ followed by a zero terminator. Witness length and clock are fixed polynomials. A verifier may ignore padding, and a halted decision can be preserved in the control while the clock runs out.

[Unroll.lean](Unroll.lean) proves the polynomial gate bound for this simulation. The stronger circuit-verifier result already allows arbitrary nonuniform polynomial-size verifiers. [`Ppoly`](Main.lean#L28) requires a concrete bounded list of Boolean gates for each input length, with $n$ actual input bits, no extra literal slots and a common polynomial size bound.

The theorem is an implication. Neither an isolator attaining the threshold nor a separation of complexity classes is assumed to have been found.
