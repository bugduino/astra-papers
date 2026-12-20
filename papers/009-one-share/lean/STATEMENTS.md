# What the Lean statements say

[Study 009](../README.md) · [Proof map](README.md) · [Paper](../paper.pdf)

## Start with the price statement

[Review.result](../code/CheckStatements.lean) is a second formulation of Theorem 1.1. The proof derives it from [exponential](Prices.lean). It gives a short way to check the meaning of the formal result without following the internal reduction.

* A word is a binary vector. The function `productAt` multiplies precisely the coordinates with bit one, and `total` sums over the finite set of words.
* The numerator of `share` is the maximum of the individual products. Equal products at two different words contribute twice to the **sum**, and just one value to the maximum.
* The domain requires every coordinate to be strictly positive and the ratio to equal $1/2^{3L}$. Its nonemptiness is part of the conclusion for each sufficiently large $L$.
* For every positive $\varepsilon$, the theorem gives a threshold for $L$ before the circuit or factor is chosen. It then quantifies over each addition count, circuit state, output and real $K\ge1$. The same $K$ must give both inequalities at every price in the domain. The exponent is written as $4/(1+\log_2 5)-\varepsilon$.
* The integer division in `L/3` is taken before conversion to a real number. The dimension is $5L+1$. The lower bound uses $5\lfloor L/3\rfloor+1$ as the base.

Internally [AtShare](Prices.lean) asks for an attained largest weight $w$ with $Z=\mu w$. Positivity makes this equivalent to the ratio test. [share_iff](Prices.lean) connects this definition to `mass`, which is the **reciprocal** of the largest share in logarithmic coordinates. [works_iff](Prices.lean) uses $X_i=\exp(x_i)$ and $x_i=\log X_i$ in opposite directions.

## Which circuit and which directions?

[Program](Coupled.lean) keeps pairs of real functions on the same wires. An input remains an input, a positive constant becomes zero, and binary addition, multiplication and division become maximum, sum and difference. Previous wires remain available after each instruction. In [criterion](Level.lean) the actual output and the transformed output have to belong to the same pair.

[Rich](Tilt.lean) counts the words attaining the maximum score. Its comparison with a real $\mu$ means at least $\lceil\mu\rceil$ distinct words. [criterion](Level.lean) gives two equivalences with this same test. The factor may differ between equality and the inequality `mass ≥ μ`. If $\mu$ exceeds the number of words both domains are empty. In [separation](Thresholds.lean) the two reciprocal thresholds are ordered and feasible. The theorem characterizes a circuit working at the larger reciprocal threshold and failing at the smaller one. The reverse distinction is excluded by the nesting of the tie tests.

For the cost theorem, [Positive](../../008-additions-and-comparisons/lean/Programs.lean) counts only binary additions. It permits sharing, positive real constants, products and arbitrary quotients. [shadow](Shrink.lean) connects this grammar to a homogeneous rectifier network with the same count. The compiled network and a tracked log approximation agree since their positively homogeneous difference is bounded along every ray.

## The actual SAT encoding

[Flagged](../../008-additions-and-comparisons/lean/Flagged.lean) includes the all-zero word and the flagged words that pass [parse](../../008-additions-and-comparisons/lean/Parse.lean). The header gives a skip length and a clause count. Sign one means negation. Indices are one-based and most significant bit first. Only the specified interval is tested.

[agrees](Copies.lean) fixes the used prefix, leaving both unused tails free. [many](Copies.lean) injects the pair of tails into the set of completions. [expose_at](Readout.lean) proves the winning score and counts the winners for every real objective with a sufficiently large priority. [price_sat](Alphabet.lean) uses the guarded formula with $n+c+1$ variables and $2c$ clauses. The proof covers satisfiable and unsatisfiable inputs. The four allowed values apply to the **transformed** circuit's inputs.

## Where the bound comes from

[Needs](Shrink.lean) says the solution set is nonempty and every homogeneous network computing its maximum score has at least a stated number of rectifiers. [transfer](Shrink.lean) transports any such lower bound to the exact share. The proof explicitly constructs a residual network, restricts it to the active coordinates and compares its value at two large priorities. The priority never becomes a gate cost. [hard_formula](HardFormula.lean) obtains the required formula using the checked construction from Study 008 before the outer address is fixed. No complexity assumption or external hard instance is supplied to [one_share](Power.lean).

The [dyadic statement](Power.lean) uses $\mu=2^{5L+1-d}$, so the tested share is $2^{d-(5L+1)}$. In the headline theorem the substitution is $m=\lfloor L/3\rfloor$, $r=2$, $d=2L+1$. This gives exactly $2^{-3L}$.

The scaling example after Corollary 4.4 and Section 5 are written deductions. The Lean project does not define polynomial-time uniform generation, prove NP-completeness or import a theorem asserting a conditional upper bound for approximation. The numbered circuit statements stand independently of that discussion.
