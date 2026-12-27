# From the paper to the formal statements

[Paper](../paper.pdf) · [Build instructions](README.md) · [Axiom report](axioms.txt)

All declarations below are in `Agreement`. The proof uses real probabilities on finite sets and ordinary tensor rank over the original field. The output of the main conversion is an existence theorem. It gives no running time for finding a decomposition.

## The two main statements

[CheckClaims.lean](Agreement/CheckClaims.lean) gives direct versions of [Theorems 1.1 and 2.1](Agreement/Theorems.lean). These provide a second way to read the statements. They use the same underlying proofs.

* **Uniform inputs.** `Review.uniform` quantifies over arbitrary functions $f_i,g_i$ of a single matrix, arbitrary one-sided terms $b,c$ and fixed output matrices $C_i$. The numerator counts ordered pairs for which the entire predicted matrix equals the product. The denominator is the square of the number of matrices. There is no entrywise averaging or requirement that the functions be polynomials.
* **One smaller argument.** `Review.projected` starts with two nonnegative functions of total mass one. Each successful pair contributes the product of its two masses. The linear map on the answer is fixed and surjective. A single equality in its codomain tests all the requested coordinates together. The maximum atom of each law gives normalized min-entropy using the logarithm to base $q$. Zero-mass points are allowed.
* **Quantifiers.** Put $d=n^2$ and $a=\max(1,\log_q(4/\rho))$. In Theorem 2.1, $0<s\le1$ and $\rho>0$. Each entropy and the output dimension divided by $d$ must be at least $s$. All three possible choices of the pair at least $1-s^2/128$ appear explicitly. The size conditions are $n\ge96/s$ and $a\le s^2d/1024$. Theorem 1.1 takes $s=1$, uniform inputs and the identity map.
* **Conclusion.** Both statements bound the original width from below by $sd/4$. They produce a single list of at most $24{,}000aw/s^3$ pairs of linear forms and fixed matrices computing the full product for all inputs. In particular the conclusion of Theorem 2.1 has no projection. [OrdinaryRank.lean](Agreement/OrdinaryRank.lean) proves that the least length is attained. [Comparison.lean](Agreement/Comparison.lean) checks the minimum width and a size threshold independent of the field at fixed success.

## Proof map

| Passage | Main declarations | What to check |
| --- | --- | --- |
| Section 2.1 | [`width`](Agreement/Symmetry.lean), [`frequent_pair`](Agreement/Density.lean), [`oriented_width`](Agreement/Width.lean) | Transposition handles either choice of high-entropy input. A pair with small difference nullity and enough common successes forces the width bound. |
| Lemma 3.1 | [`select_all`](Agreement/Core.lean), [`weighted_selection`](Agreement/Selection.lean) | One nonempty subset is selected before the fiber, target space and linear map. The logarithmic specialization discards zero-mass atoms before minimizing. |
| Section 3.3 | [`Predictor.error_forms`](Agreement/Residual.lean), [`Predictor.assemble`](Agreement/Assembly.lean), [`section_three`](Agreement/Restricted.lean) | The section is shared. Each basis error uses its own image basis. The resulting restricted scheme costs at most $641aw/s^2$. |
| Lemma 4.1 | [`move_bound`](Agreement/Stratum.lean), [`rank_stratum`](Agreement/StratumLaw.lean) | The fraction of rank-$r$ matrices in a codimension-$h$ subspace is at most $64(r+1)q^{-rh/n}$ for $1\le r\le n$. |
| Lemma 4.2 | [`simultaneous`](Agreement/Moving.lean), [`covering`](Agreement/Cover.lean) | Under $(j\alpha-2)n-7j\ge3$, one family of invertible left and right changes works for every matrix. The summands are linear functions of the matrix. |
| Section 4.2 | [`to_trace`, `from_trace`](Agreement/Tensor.lean), [`Triple.restore`](Agreement/Restore.lean), [`three_spaces`, `final_price`](Agreement/Dimensions.lean) | Restoring the three arguments in cyclic order costs at most $9\lceil3/s\rceil$ times the restricted budget. Using $s\lceil3/s\rceil\le4$ gives the stated constant. |

### Where the formal argument differs

The conclusions are the same. In the width argument, [`large_kernels`](Agreement/KernelCount.lean) counts ordered independent tuples in kernels. Taking $t=\lceil sn/2\rceil$ bounds the number of bad differences by $q^{n^2-t(t-1)}$. A reference input then gives a pair with common success mass at least $q^{-3a}$. This suffices for the contradiction in [`upper_common`](Agreement/Width.lean).

For Lemma 4.1 the formal proof counts rectangular factors. It applies the arithmetic–geometric mean inequality to [normalized row counts](Agreement/RowAverage.lean), then bounds the cost of restricting both transformations to invertible ones. Averaging the resulting estimate over the full rank stratum gives the probability in the lemma. The [covering argument](Agreement/UnionBound.lean) can use the looser count $q^{2nr}$ and a finite geometric sum strictly below one.

## Receivers and workers

| Result | Lean declarations | Scope |
| --- | --- | --- |
| Corollary 5.1 | [`corrections`](Agreement/Receivers.lean), [`extra_gates`](Agreement/Applications.lean) | An arbitrary function of the pair takes values in a fixed subspace of dimension at most $(1-s)d$. A list of extra scalar values contributes through its coefficient span. |
| Corollary 5.2 | [`menu`](Agreement/Receivers.lean), [`corrected_menu`](Agreement/Applications.lean) | Each rule has width at most $w$. The union of the success events covers every successful choice. The loss is $\max(1,\log_q(4J/\rho))$ in both the size test and the conclusion. For uniform inputs each rule may have its own correction space. |
| Corollary 5.3 | [`Wiring.expand`](Agreement/Gates.lean), [`compile_gates`, `boolean_receiver`](Agreement/Boolean.lean) | Wires over the binary field read arbitrary separate messages. A first AND has two affine inputs and costs two separated products. Each later AND can be any function of the pair, which includes gates with arbitrary earlier dependencies. The conclusion uses $sd/8$ and $s^3R_F(n)/(48{,}000a)$. |
| Corollary 5.4 | [`workers`, `linear_workers`](Agreement/Applications.lean) | The list indexes an arbitrary prescribed responding set. The size of that list is called `w` in Lean and $t$ in the paper. Each block costs $R_F(b)$. The decoder and choice of fixed coins may depend on the responding set. No common success event across sets is imposed. |

The formal model records the values at gate outputs and expands the affine wires between them. The Boolean result allows arbitrary later values even if no circuit with the specified gates realizes them. The worker model uses a finite law for the shared coins. For given dimensions over a finite field there are only finitely many distinct tuples of encoding functions, readouts and corrections. One can group random seeds giving the same tuple.

The upper bounds are separate. [`exact_blocks`](Agreement/BlockRule.lean) preserves factor order over a possibly noncommutative algebra. In [`erasures`](Agreement/WorkerUpper.lean) the two encoders are chosen before the responding set. If $q\ge N\ge2r-1$, every list of at least $2r-1$ distinct workers has a linear decoder. The [rank limit](Agreement/Exponent.lean) follows from padding and recursion. [`growing_blocks`](Agreement/WorkerExponent.lean) proves the exponent comparison for any count between the two bounds when $n=mb$ and $\log b/\log n$ tends to $\beta$ with $0<\beta<1$. It does not equate $R_F(n)/R_F(b)$ with $R_F(m)$.

## Products over extensions

Section 5.4 is separate from Corollary 5.4. The following is the only external mathematical input to this application beyond the Lean libraries.

1. [`compile_list`](Agreement/Channels.lean) and [`extension_reduction`](Agreement/Applications.lean) convert a scalar bilinear scheme of cost $r$ into a predictor of width at most $rw$, with the same output on every pair. They allow arbitrary separate encoders into $K$ and an $F$-linear readout of the whole list.
2. For $e=[K:F]\le18$, [`small_extensions`](Agreement/Applications.lean) uses $e^2$ products. If $q\ge2e-1$, [`large_base`](Agreement/FieldInterpolation.lean) uses a power basis and interpolation. [`elementary_case`](Agreement/Comparison.lean) discharges the external premise in either range.
3. For $e>18$ and $q<2e-1$, [`CitedMultiplication`](Agreement/Extensions.lean) asks for a bilinear scheme over $F$ for multiplication in $K$ with the cost in `publishedCost`. [Pieltant and Randriam, Theorems 4.1, 4.2(c) and 4.3](https://arxiv.org/pdf/1305.5166#page=19) supply it. The respective costs for $q=2,3,4,5$ are $(189/22)e+18$, $6e$, $(87/19)e$ and $(9/2)e$. For $q>5$ the bound is $3(1+p/(q-2+(p-1)q/(q+1)))e$. Their $p$ is the characteristic. The proof of `published_arithmetic` only needs an integer with $2\le p\le q$. The existence of those schemes in this remaining range is **not proved here**.
4. [`cost18`, `extension_projected` and `extension_uniform`](Agreement/Extensions.lean) check the bound $18e$ and the substitution $w\mapsto18ew$. [`minimum_price`](Agreement/Minimum.lean) allows the extension itself to vary. It requires the cited input for the extensions under consideration and proves that the least price lies between $R_F(n)/(432{,}000a)$ and $R_F(n)$. The upper bound uses the base field and needs no external input.

## Examples and scope

[Illustrations.lean](Agreement/Illustrations.lean) proves the exact-agreement argument by evaluating at zero and extending from a basis. For the motivating example in Section 6 it proves injectivity under the stated degree and evaluation assumptions, the entropy of an injective encoding of $n^2/8$ uniform bits and compatibility of matrix products with reduction modulo two. Study 012 supplies the encoding. Its circuit bounds and the literature comparisons are outside these proofs.

These checks concern the mathematical statements. They do not establish priority or constitute peer review.
