# What the Lean statements say

[Study](../README.md) · [Paper](../paper.pdf) · [Proof map and build](README.md) · [Direct checks](../code/CheckStatements.lean)

## What is measured

Start with a fixed nonempty family of binary words. On a given test, a word earns the product of the prices at its ones. The target is the **sum over all words**, including every legal completion of the auxiliary bits. The maximum appears in the argument. Replacing the sum by the maximum in the success predicate would change the question.

[CheckStatements.lean](../code/CheckStatements.lean) starts over with integer powers of two, a product over selected positions, and both multiplicative inequalities. Its `chance` counts successful fair-bit strings and divides by the cardinality of the entire seed space. `translate` proves agreement with [Success](Response.lean) and the counting inequality used by the proof. The theorems `Review.table`, `Review.sat` and `Review.local_cnf` then apply to the integer generators themselves. They reuse the proofs and provide a separate check on the wording of the conclusions.

For each family, fix the length and any integer size budget $B\ge N$. The sampler receives those two parameters. Then quantify over the real factor $1\le K\le 2^{2^B}$ and the circuit. No circuit description, success set, choice of exponent loss or tolerance enters the sampler. For each fixed circuit the probability is over the coins. The theorem allows the circuit to depend on the distribution. It gives no guarantee that a single price defeats all circuits at once.

### Circuit conventions

- [Shared](CompilePrices.lean) starts with an empty set of available wires. Every leaf and operation increases the size index. Only addition increases the second index. Both references can be to the same earlier wire. Equal functions can share a value without refunding any gate. Constants can be arbitrary positive reals. All divisions have a positive divisor at positive prices.
- [Rational](Arithmetic.lean) records a depth bound and the number of leaves of a binary expression. Padding raises the depth bound without adding leaves. Unfolding a shared circuit at its output preserves depth. The bound on leaves applies to a formula. [Rebalance](Rebalance.lean) compiles the expression for that separate test. Neither test needs the size cap on shared programs.
- For estimates required at every positive price, [Unbounded](Unbounded.lean) uses the [Study 008 grammar](../../008-additions-and-comparisons/lean/Programs.lean) with no total-size index. The size and tolerance can be covered by choosing a sufficiently large budget. The signed circuit grammar charges binary maxima and minima and allows real scalar gates, constants and additions for free. [LexBoth](LexBoth.lean) requires exact support on the full real space.

## Matching the finite parameters to the bounds

**Table.** [Cubic.main](Canonical.lean) chooses the greatest fitting index and proves the ambient cardinality is $N$. It gives $N\le 2^{336}r$ and

$$
 N^4\le \left(2^{660}\lfloor\log_2 N\rfloor^2 E r\right)^3.
$$

Here $E$ is the paper's $\ell$. Thus the allowed addition count $Er$ covers a positive constant times $N^{4/3}/\log_2^2 N$. At depth $10r$ or at most $2^r$ leaves the same bound on success applies. The rate $\exp(-r/4)$ is exponentially small in $N$. The explicit cutoff is $4096M(0)$.

**SAT.** [Packed.main](Canonical.lean) allows **independent** real exponents $u<\log_{48}108$ and $z<\log_{48}27$. The latter uses [Packed.beta](PackedPowers.lean). A single threshold in $L$ suffices for both inequalities. The same largest fitting index works for every budget. The allowance is `Bank.n i * Bank.r i`, at least $N^u$. The success probability is at most $\exp(-N^z)$ with $N=5L+1$. Taking the same positive loss in both exponents gives the statement in the paper.

The second SAT group uses `Fixed.factor L`, equal to $2^{180}$ times the sum of the two integer widths and one. For the selected distance $h$ the checked inequalities give $F_L h\le L<2^{84} F_L h$. The group parameter $r'=h/1024$ is therefore of order $N/\log_2 N$. Depth $10r'$ and formulas with $2^{r'}$ leaves get the bound $\exp(-r'/4)$. Both groups use the same `Packed.generate`. Freezing the other group's raw draw in each argument is justified before the conversion to fair bits.

**Local CNF.** [Fixed.main](Third.lean) includes the exact membership equivalence and counts each forbidden local assignment as one clause. Width is at most 16,399, occurrences per variable at most $160\cdot 2^{16399}$ and total clauses at most $N2^{16399}$. The length estimate $N\le 2^{243}r$ gives the depth and formula rates. This assertion makes no superlinear addition claim for the local CNF.

## The SAT language and the two directions

The target in `Packed.main` is literally [Astra.CNF.flagged](../../008-additions-and-comparisons/lean/Flagged.lean) from 008. A word is the all-zero word or a prefix of $L$ bits, $4L$ assignment bits and a final one. The [parser](../../008-additions-and-comparisons/lean/Parse.lean) reads a skip and count, then three literals per clause. Each is a sign and a one-based index. Numbers are most significant bit first. Sign one negates the bit. Invalid used indices or intervals fail. Repetitions, unused assignment bits and an unused suffix are allowed.

[Astra.Build.matches_formula](BlockCNF.lean) proves an equivalence for every primary assignment. A correct report gives a satisfying completion by the internal gate evaluation. Any satisfying completion forces those report bits. The output clauses repeat a literal three times. [MakePair](MakePair.lean) fits both groups into the prefix and assignment budget. Pinning the prefix and flag one rules out the zero word. No assumption of unique internal assignments is needed.

The table's separate SAT field has another purpose. [Cubic.reduction](ReductionSAT.lean) gives an injective placement of the pins and an if-and-only-if from satisfiability to existence of an extension, at an explicit polynomial length. [Cubic.resources](Resources.lean) includes equivalence with the decoder on every word. The standard NP-completeness of 3-SAT and the interpretation of guessing and checking a word are used in the written argument. The proof library does not axiomatize a complexity class.

## What changed in combining the three arguments

The construction preserves the bounds and the flagged SAT language. The following choices matter for reproducing the statements.

- **Comparison histories.** Section 11 uses a fixed ordering of all check directions in place of a random generic combination. It considers every finite lexicographic refinement of that prefix. [Lex.issue](LexTape.lean) translates a network, and [Cubic.histories](Priorities.lean) fixes the face, projection and check directions before quantifying over the network. The random choices are a word of the projected face and positions drawn with replacement. A gate is removed once its correction stops varying over refinements. A strict numerical gap is unnecessary. The bound concerns this precise experiment.
- **Walk and reports.** Two walks built by graph products use fixed shift and incidence tables independent of length. There are 1,840 port bits per step in the list walk in place of four. Oversized lists split into bounded pieces and missing slots receive padding. The field prime and the powers defining the folded matrices are chosen deterministically. All table lists share one array of random coefficients.
- **Table format.** The fit condition changed from $16m\le N$ to $4096m\le N$. A mixed-radix header of $2048m$ bits replaces the leading tag and the serialized coefficient arrays. Group sums use 15 bits instead of 18. Report bits run from low to high. The main table has no separate zero-word exception at fitted lengths. The independent SAT field still accepts zero and can be left unpinned in the price test.
- **SAT implementation.** We choose $a=504i$ by checking the actual bit budget. The arithmetic uses base-256 digits, 512 interpolation points and ternary strings with a blank symbol. The sampler uses skip zero and repeated literals for the output test. Other legal prefixes remain in the family.
- **Prices.** We use $T=2^{8((B+2)(2N+1)+1)}$ for both tests and an explicit integer bound for the pin magnitude. We convert the joint raw product to fair bits once. The raw sample and the distribution after rounding can differ.

## What uniformity means here

[OrderPack](OrderPack.lean) defines the configurations used at all lengths. These select the [ordered routes](OrderRoutes.lean), [field parameters](OrderChirp.lean), packing and [mixed-radix order](Radices.lean). [SearchSizes](SearchSizes.lean) proves the safe cutoff before the inner SAT search. The only large arbitrary lookup tables needed for the walks and group design are fixed once at constant sizes. The construction samples the length-dependent header without searching for a good one. [Factory.exceptions](Factory.lean) charges the bad headers in the probability estimate.

[Fair](Fair.lean) bounds the loss from reducing a uniform bit string modulo the raw cardinality. [PricePrograms](PricePrograms.lean) and [Third](Third.lean) prove coordinatewise equality between the integer outputs and the analyzed prices for every seed. [Bounds10](Bounds10.lean) gives $|x_i|\le 2^{1024N^2B+1}$. These are exponents of prices. Writing out each price as a binary rational can cost much more.

[Resources](Resources.lean) bounds the table sizes, field searches, address spaces, rotation programs and SAT reference search for the selected parameters. [WalkWork](WalkWork.lean) counts rotations and wiring operations, including the walk used for the local family. [IndexBound](IndexBound.lean) bounds the structural search cost attached to the SAT block constructors. A local index map or arithmetic lookup has its own cost. Section 10 explains the scans and binary arithmetic implementing these operations in polynomial time on unary parameters.

The [running-time supplement](../runtime/README.md) formalizes the polynomial bounds on a binary stack machine. [PaperCosts](../runtime/lean/PaperCosts.lean) puts one program and polynomial before the lengths, budgets and tapes. Its conclusions refer directly to `Cubic.draw`, `Fixed.roll` and `Packed.draw`. [CompletePins](../runtime/lean/CompletePins.lean) supplies the literal and prefix costs for SAT. The implementation tabulates intermediate blocks. The structural search bound and the time bound for this implementation are separate estimates.

[ReductionTime](../runtime/lean/ReductionTime.lean) proves that a single program writes the complete partial word in polynomial time on the signed-clause representation of Section 8. The third input tape here contains the formula. Its symbols are deterministic. [BitDevice](../runtime/lean/BitDevice.lean) specifies the measured binary executions, and [BitFunctional](../runtime/lean/BitFunctional.lean) proves output uniqueness. The results use classical finite choices for fixed tables. They do not include an extracted full-size executable or a translation to a single-tape Turing machine.
