# The question and the size of the list

[Guo, Raj, Shangguan and Zhang, version 2](https://arxiv.org/pdf/2604.13431v2#page=37) ask in Section 7, item 5, for explicit weak lossless rank extractors at constant field size with success at least $2^{-o(r)}$. In their Definition 1.1 the rank is $r$, the ambient dimension is $k$, the list length is $n$ and at most $L$ indices fail for a given input. Our $d,m$ are their $r,k$. The success fraction is $1-L/n$. Transposition turns one matrix convention into the other.

The question in [version 2](https://arxiv.org/abs/2604.13431) was added after the initial version. It sets no numerical list-size ceiling, and the explicitness convention permits time depending on the output length. Listing all matrices already supplies a constant fraction if exponential length is allowed. The substantive target here is **polynomial list size and polynomial construction time jointly in the dimensions**, including preprocessing, with exactly $d$ output rows.

## The closest constructions

[Goyal and Guruswami, FSTTCS 2026](https://doi.org/10.4230/LIPIcs.FSTTCS.2026.34) already give a length of $O(md^2)$ in Theorem 16. The construction time contains a factor depending on rank and field. In fact their Corollary 15 together with a small exhaustive search supports constant success for base-field spaces at that cost, as explained in Section 1 of Study 019. Their Theorem 20 gives another tradeoff with length $O(md^3)$. Their Theorem 21 has a field-size restriction. The two rounds of folded evaluation and the application to strong blocking sets are based on their work.

The contribution here is a uniform algorithm at growing rank that achieves at least $c_\gamma d^{-\gamma}$ success for every fixed $\gamma>0$. It works over arbitrary extensions, and the same binary matrices also work in characteristic zero. It need not improve the power of $d$ in the earlier length bound. The simultaneous construction concerns a fixed number of spaces. Its constants depend on the tuple length.

## Why other rank estimates matter

- [Forbes and Guruswami, Sections 6 and 8](https://arxiv.org/abs/1411.7455) connect rank condensers to dimension expansion. Simulating a larger field directly can increase the output width.
- [Cohen, Doron and Goldgraber, Corollaries 4.8 and 4.9](https://arxiv.org/abs/2609.32834) obtain strong subspace designs and condensers. At fixed field size, a proportional upper bound on the expected rank loss can allow even one lost dimension on every index. Their exact extraction result requires rank below the field size.
- [Chen, Cheraghchi and Shagrithaya](https://arxiv.org/abs/2504.03090) treat erasures and coordinate sources. The guarantee here applies to every subspace, even one chosen over a larger field.
- [Khare, Theorem 1.2](https://arxiv.org/pdf/0803.2746) gives the finite covering number underlying the obstruction for tuples. Tingley’s common complement theorem already covers two binary spaces, as recorded by [Gruica and Ravagnani, Remark 3.7](https://doi.org/10.1137/21M1428947). Study 019 gives a short, efficiently generated list with many successful indices at the sharp width.

## Inputs used in the proof

The construction uses [Bourgain and Yehudayoff’s monotone expansion](https://arxiv.org/pdf/1108.2555) with a rational search for a sufficient spectral gap. The linear length refinement uses [Kollár’s effective Nullstellensatz](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kollar/kollarnullstellen.pdf) only in the small-input search. [The valuation ring lemma](https://stacks.math.columbia.edu/tag/00IA) transfers the final binary matrices to characteristic zero. The paper gives the transfer argument.

I found no prior theorem with the same combination of exact width, success fraction, polynomial size and joint polynomial construction time at fixed field size in the sources checked through 28 December 2026. A constant success fraction at this cost would be stronger. I welcome corrections and references to other constructions.
