# Lean proofs for Study 020

[Paper](../paper.pdf) · [Study overview](../README.md) · [Audit](Audit.lean) · [Recorded output](axioms.txt)

Version 2 proves every theorem, Proposition 2.1 and Corollary 9.2 in Lean 4. There is no assumed lifting theorem, coupling estimate or circuit lower bound. If you are checking the graph promises, start with [clique](SimplePromise.lean) and [matching](MatchingPromise.lean). The table below also identifies the differences between the formal and written arguments, particularly for Lemmas 6.7 and 7.2.

## Reproduce the checks

Use elan and the [pinned Lean 4.19.0 toolchain](lean-toolchain). Run the following in this directory. The first command retrieves the Mathlib cache for the [locked dependencies](lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > current.txt
diff -u axioms.txt current.txt
```

[Monotone.lean](Monotone.lean) imports the project. The audit visits the dependencies of all safe declarations in its local proof modules, including private proofs. It rejects local axioms and any dependency on axioms other than `propext`, `Classical.choice` and `Quot.sound`. It also prints separate axiom reports for the main statements and selected supporting results. The [Python examples](../code/README.md) run independently.

## Reading the statements

A [circuit](Circuit.lean) has real inputs and constants, a finite sequence of binary monotone operations and an output. The size counts operations. A gate can be used repeatedly. The [comparison DAG](Dag.lean) counts each node once. Its two children cover the parent, with no requirement that their regions be disjoint or nested. Following a strict gate comparison ends at an edge where the two graphs differ.

In [the width game](Width.lean), an answer has to work for **every** completion of the retained values. A query occupies a slot before any subsequent erasure. Asking again after erasure can produce a new reply. This differs from [deterministic depth](DepthProtocol.lean), which counts all queries and uses a fixed input. The communication protocol terminates at a common labeled leaf.

The names below use the prefix `Comparison.` for `Direct`, `Depth`, `Lifting`, `Lists`, `Matching` and `Edges`. The top-level namespaces `Frag` and `Sparse` have no such prefix. For instance, to inspect Theorem 1.1 in the Lean editor, use

```lean
import Monotone
#print Comparison.Direct.clique_limit
#print Comparison.Direct.simpleMinimum
#print Comparison.Direct.SolvesSimple
```

### Circuit bounds

| Paper | Proof and interpretation |
|---|---|
| 1.1 | [`Direct.clique_limit` and `clique_ratio`](CliqueMain.lean) use the minimum over symmetric loopless inputs. The two switches select Boolean or real gates and the promise or exact decision, with exact decision at $c=k-1$. For each fixed $\delta$ and error tolerance the threshold for $N$ precedes all admissible $k,c$. The absolute error is divided by $(c+1)\log(N/k)$, so the log base cancels. |
| 2.1 | [`Direct.direct_lower_bound`](DirectBound.lean) includes the factor $k/H^2$ under $2k\le N$. [`sharper_bound`](DirectSharp.lean) and [`bipartite_asymptotic`](DirectLoss.lean) give the refinement and the two-color example. |
| 8.1 | [`Direct.clique_leading`](CliqueMain.lean) uses the proved triangle bound. It needs only strict separation of the two extremal graph families. [`SolvesSimple.tests`](SimplePromise.lean) derives that separation from the graph promise. |
| 8.2 | [`Lists.short_lists`](ListSample.lean) uses an integer $d\ge4$. The width satisfies $dw\ge d(c+1)-3c$ and the alphabet size is at most $d+2+2d(2d+3)\lceil\log_2 k\rceil$. Taking $d$ large gives the desired loss. |
| 9.1 | [`Matching.matching`](MatchingMain.lean) works on arbitrary finite simple graphs. For fixed $b,c,\delta$ the eventual result is uniform over $N^c\le R\le N^2$, spread row distributions and column sets of uniform mass at least one half. |
| 9.2 | [`Matching.gap`](MatchingMain.lean) compares permutation graphs with the graphs defined by small vertex covers. [`Matching.matching_gap`](MatchingPromise.lean) proves the full statement for all bipartite input graphs, allowing extra edges. For each fixed $0<\gamma<1$ and $\eta>0$ the lower bound is $2^{n^{1-\eta}}$ eventually. The converse in König's theorem is unnecessary here. |
| 9.3 | [`Frag.Mixed.threshold`](FragThresholds.lean) gives a common threshold for the two sampling conditions. The counting argument uses a different finite encoding. |
| 9.4 | [`Edges.edge_couple`](EdgeKernel.lean) gives the product marginal before conditioning, avoidance and the conditional spread bound for each data atom. It does not assert a product law after conditioning. |
| 9.5 | [`Lifting.matching_rows`](RowMatch.lean) measures exceptional mass under the original row law. It allows up to $t^2$ forbidden edges, which covers all edges inside $t$ vertices. With $M=N^2$ and $D=\max(1,2/c)$ the hypothesis $R\le M\le R^D$ holds. The formal range $t\le kR^{2\alpha}$ covers each fixed multiple of $k\log N$ eventually. |

### Sampling and subcubes

| Paper | Proof and interpretation |
|---|---|
| 3.1 | [`Frag.spread_frag`](FragSpread.lean) uses integer lengths, the product law of density $s/2$ and an explicit sufficient constant $2^{25}$. It retains a spread subprobability of mass at least $3/4$ and supplies the support witness for each residual set. |
| 4.1 | [`Sparse.sharp`](SparseMain.lean) bounds the two suprema over actual laws, including the critical case $sw=1$. The entropy is in bits. [`Frag.Letters.alphabet_upper` and `alphabet_lower`](FragAlphabet.lean) give separate upper and lower bounds for fixed alphabets. |
| 4.2 | [`Frag.Mixture.core_mixture`](FragCore.lean) chooses one distribution on small cores before the tests. The estimate holds for every test with values in $[0,1]$, including event indicators. |
| 5.1 | [`Sparse.sharp_shattering`](SparseResults.lean) proves both exponents, distinguishing positive support from the specified minimum mass for every subpattern. |
| 5.2 | [`Sparse.Index.polynomial_widths`](SparseIndex.lean) supplies a single row and a single nonempty subset of columns with exactly the indicated subcube as image. The proof optimizes a deficiency expression over rectangles. |

### Lifting

| Paper | Proof and interpretation |
|---|---|
| 6.1 | [`Depth.binary_depth`](DepthTransport.lean) gives both inequalities for binary lookup, including zero queries. |
| 6.2 | [`Frag.weak_uniform`](FragWeak.lean) chooses the matching size before the small exponent and the eventual size threshold. |
| 6.3 | [`Frag.fixed_post`](FragFixed.lean) handles simultaneous requests, including the empty request, with the pointwise density bound. [`Lifting.post_uniform`](MaskPostCost.lean) handles the growing alphabet. |
| 6.4 | [`Frag.two_tags_full`](FragRetained.lean) distinguishes pointwise domination for the first tag from averaged domination for the second. |
| 6.5 | [`Frag.maskspread_exp`](FragThresholds.lean) gives the spread and exponential failure estimates. |
| 6.6 | [`Frag.adaptive_uniform`](FragAdaptiveUniform.lean) samples a full mask and intersects it with the requested set. Averaging over the unused coordinates gives a choice of completion for each restricted mask. |
| 6.7 | [`Depth.Schedule.gain`](DepthSeed.lean) and [`Lifting.frames`](MaskFrames.lean) control temporary queries and the density costs. See the schedule below. |
| 7.1 | [`Comparison.triangle_index`](CliqueMain.lean) specialized to the binary alphabet gives the triangle bound. For fixed $\tau>0$, $2\le m^\tau$ eventually. |
| 7.2 | [`Depth.sharp_switch`](DepthSwitchSharp.lean) proves a variant of the sharp query estimate. See the exact differences below. [`Depth.Scale.switch`](DepthSwitch.lean) is the separately proved estimate used for lifting. |
| 7.3 | [`Frag.ordered_tags_full`](FragLight.lean) retains the required ordering of the rows. |
| 7.4 | [`Lifting.dag_rows`](RowDag.lean) proves the row preparation bound with the integer cutoffs. |
| 7.5 | [`Comparison.index_lifting`](CliqueMain.lean) proves [`Lifting.JointIndex`](IndexJoint.lean). One alphabet exponent and threshold work for the depth and DAG statements at all permitted lengths, alphabet sizes and total relations. |

### Where the formal route differs

**Restoration in Lemma 6.7.** The proof takes an exact-size slice in place of a dyadic bin. With $x=m^{a/192}$, the [first length](MaskCost.lean) is $\lceil\max(x^{24},t_0/x^{96})\rceil$, exactly $L_1$ in the paper. [Later lengths](MaskPlan.lean) use recursive rounding, a different stopping rule and different entropy levels. The query cost is at most $(K+H)L_1$ including temporary queries, with $K,H$ independent of $m,n,b$. The deficiency and projection overheads are $O(L_1\log N)$.

**Switching in Lemma 7.2.** On the full grid the formal sharp estimate charges old common pointers to the initial budget $B_0$. It uses the stronger initial projection base $b/(1+m^{-a/32})$ and returns base $b/\exp(m^{-\nu})$ for a fixed positive $\nu$. The bounds are $O(B_0m^{-3a/8})$ queries and at most $2B_0$ final fixed cells. The returned row law has the required spread and support. This statement does not assert uniformity on a subset. That part and the exact printed hypotheses of the sharper lemma retain their written proof. The end theorems use the other switch, so they require no assumption of Lemma 7.2.

These are proofs of mathematical statements. Individual choices of constants in the exposition, examples, historical comparisons and the observation about König's theorem are outside the audit.
