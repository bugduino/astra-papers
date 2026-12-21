# Running time of the finite price generators

Study 010 · William Bergamo · Research preprint · No peer review

I wanted one sampler for each family that works across lengths. Choosing new check matrices separately at each length would leave open how to find them. Here a single finite program takes the two unary inputs, asks for a fixed number of fair bits determined by those inputs and writes the entire vector of integer log prices.

[Sampler and membership statements](lean/PaperCosts.lean) · [Extension reduction](lean/ReductionTime.lean) · [Bit machine](lean/BitDevice.lean) · [Build record](build.txt)

## What the proof says

For each family there is a program and a polynomial $P$, both fixed before the input. For every admitted length $N$, every budget $B\ge N$ and **every** bit string of the requested length, the program finishes within $P(N+B)$ ticks. Decoding the output gives $N$ signed integers in coordinate order. Each integer, viewed as a real number, is the log price specified by the corresponding probability law.

The main statements are in `PriceTime.Binary`. Read [`Produces` and `Recognizes`](lean/PaperCosts.lean) together with the following theorems.

| Family | Sampler | Membership test |
| --- | --- | --- |
| Checked tables | `tableUnary` produces `Cubic.draw` | `tableReader` checks the family of `Cubic.canonical` |
| Local clauses | `localUnary` produces `Fixed.roll` | `localReader` checks `Fixed.formula`, equivalent to membership by `Fixed.exact_cnf` |
| Flagged SAT | `satUnary` produces `Packed.draw` | `flagReader` checks `CNF.flagged` |

For the first two samplers and tests, $N\ge4096\,\mathrm{Cubic.M}(0)$. For SAT the sampler works for every sufficiently large $L$ with $N=5L+1$. The SAT reader works for every positive $L$. Each reader gets one bit string and has a polynomial bound in its length. [BitOrder](lean/BitOrder.lean) proves that each input tape of the required length represents exactly one word. Positions are read from the final radix coordinate to the first. [BitInput](lean/BitInput.lean) gives a bijection between the fair words and bit tapes, including high zeroes. The output uses a sign bit, a one before each magnitude bit in low-to-high order and a zero terminator. [BitSigned](lean/BitSigned.lean) proves the decoding identity.

The separate [`PriceTime.Extension.reduceSAT`](lean/ReductionTime.lean) reads positive variable and clause counts $n,c$ in unary and a signed array of three literals per clause. Each literal is a sign and a variable index in $0,\ldots,n-1$. The first literal is the most significant digit in base $2n$. The integer occupies $3c(n+1)$ bits, low bit first. Here the third tape is deterministic input. [ReductionTape](lean/ReductionTape.lean) checks that the encoding is injective and bounds time by a polynomial in $n+c$. The program writes every position of the partial table word, including its stars, encoded as 2. [ReductionProof](lean/ReductionProof.lean) identifies the completions with the pinned family in `Cubic.reduction`. A completion exists if and only if the input formula is satisfiable. Standard 3-SAT completeness and the usual nondeterministic guessing argument are used in the paper.

## Where the time goes

1. [Clock](lean/Clock.lean) defines finite programs, a register cost and a polynomial grammar using constants, the input size, addition and multiplication. [BitOrder](lean/BitOrder.lean) derives a bound of the form $C(s+1)^d$ from this grammar. [IndexClock](lean/IndexClock.lean) proves an exact logarithmic inverse for the inner SAT search. [FullWalk](lean/FullWalk.lean) and [SelectedSeeds](lean/SelectedSeeds.lean) handle walk computation and seed decoding.
2. [LiteralClock](lean/LiteralClock.lean) specifies access to both the sign and the variable index of each literal. [Climb](lean/Climb.lean) stores clauses and references between stages. [TransformTime](lean/TransformTime.lean) builds the tables for a transform one stage at a time. [WiredFormula](lean/WiredFormula.lean) and [SeedWires](lean/SeedWires.lean) connect them to the sampled formula. [CompletePins](lean/CompletePins.lean) proves `literalCost : LiteralCost`, `prefixCost : PrefixCost` and the unconditional `satLaw`. The premise in the earlier `conditionalSatLaw` is discharged here.
3. [BitStacks](lean/BitStacks.lean), [BitPass](lean/BitPass.lean), [BitLong](lean/BitLong.lean), [BitDiv](lean/BitDiv.lean) and [BitOps](lean/BitOps.lean) implement arithmetic on lists of bits. The proof checks carry and borrow cells, shift and add, long division, comparisons and counting bits. [BitBranch](lean/BitBranch.lean) simulates the register language, charging all four children of a recursive node. [BitWriter](lean/BitWriter.lean) provides an upper bound using time slots.
4. [BitAccess](lean/BitAccess.lean) and [BitDispatch](lean/BitDispatch.lean) give the final binary stack semantics. [BitTiming](lean/BitTiming.lean) and [BitDevice](lean/BitDevice.lean) show that the scan and arithmetic charges of the final execution fit within the earlier allowance. [BitFunctional](lean/BitFunctional.lean) proves uniqueness of the output for fixed inputs.

A tick is a local step in the stated model. Stacks are persistent lists with access to the top bit or end marker. A control frame holds a fixed number of stack references. Argument lookup pays for the words it scans. Equality probes stop at a difference or an end marker. Output is append-only. The cost is defined by the binary routines and controller rules. The final machine receives no time bound, width bound or table chosen for its input length.

The proof establishes existence of uniform programs in this model. It uses classical choices of enormous tables fixed across all lengths. It neither extracts a practical sampler nor verifies a compiler to a single-tape Turing machine. The output bound concerns log prices. Writing the prices themselves could take much longer.

## Reproduce the checks

Use Lean 4.19.0, GNU Make, Bash and the pinned dependencies of Studies 008 and 010. In `papers/010-finite-prices` run

```sh
make deps
make runtime
```

To rerun only this supplement after building both studies, run these commands from `runtime`.

```sh
sha256sum --quiet -c SHA256SUMS
./check.sh ../lean
```

For the standalone supplement, replace `../lean` with the path to the built `papers/010-finite-prices/lean` directory in [the base revision](https://github.com/bugduino/astra-papers/tree/6bb503c7c352524ddda6749facc36c87b3e2616c). An optional second argument specifies a prebuilt Lake packages directory. The script checks the hashes of both base developments, then compiles the supplement in a fresh directory. Set `RUNTIME_JOBS=1` for sequential compilation.

[AuditPrices](lean/AuditPrices.lean) checks the required declarations and traverses the dependencies of all theorems in `PriceTime`, including Lean-generated ones. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The number in the build record includes generated declarations.

I used OpenAI Astra to help develop and formalize the construction and check the correspondence between the programs and the price laws.
