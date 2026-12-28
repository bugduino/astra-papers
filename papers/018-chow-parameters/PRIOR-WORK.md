# What changes in Study 018

The question is how much information can be lost when measuring the mean and first correlations of a threshold on the uniform sign cube. The norm on measurements is Euclidean, including the mean. The distance between functions is mean absolute difference.

## The benchmark

[De, Diakonikolas, Feldman and Servedio](https://arxiv.org/pdf/1206.0985) ask for the optimal bound in Theorem 7 in their concluding questions. Their Section 7.2 explains an obstruction from threshold weights. [Diakonikolas and Kane, Theorem 3 and Section 5](https://arxiv.org/pdf/1811.03491#page=22) ask for the best precision as a function of distance and degree. Study 018 treats degree one, with a threshold on one side and an arbitrary bounded function on the other. The difference between strict and weak cutoffs can be accommodated by changing the requested error by a factor of two. This preserves the leading term.

[O’Donnell and Servedio](https://www.cs.cmu.edu/~odonnell/papers/chow-params.pdf) give an earlier dimension-free bound for Boolean rivals. [Goldberg](https://www.cs.ox.ac.uk/people/paul.goldberg/papers/sidma42676.pdf) studies small scores, lattice structure and centroids with a dimension-dependent estimate.

## The closest result

[Bart Cortooms, *Sharp robustness of Chow parameters*, 16 December 2026](https://github.com/bartcortooms/math-papers/blob/d3eba3cf058d2aa858e55e90ad88121a3b9767e9/robust-chow/robust-chow.pdf) already gives the optimal order. Theorems 1 and 2 cover bounded rivals and Boolean examples. His Theorem 3 obtains the joint order for integer weights, including the factor of $\sqrt n$. The score compression principle, rescaling at a quantile and the majority construction for the joint lower bound are all present there. [Servedio, Section 3](https://doi.org/10.1007/s00037-007-0228-7) is the antecedent for the selector.

For $D=\log_2(1/\epsilon)$, Cortooms places the logarithm of reciprocal separation at order $D\log_2 D$. His explicit sufficient accuracy at error $8\cdot2^{-L}$ is $L^{-150L}$. Study 018 pins the logarithm down to $\frac12 D\log_2 D+O(D)$. This narrows the uncertainty in precision to a factor polynomial in $1/\epsilon$. Theorem 1.2 obtains the corresponding refinement for weights with $D$ replaced by $\min(n,D)$.

## Which direction needs the new argument?

[Alon and Vũ](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf) already supply inverse entries of size $n^{n/2}2^{-O(n)}$. Together with threshold weight obstructions this points to the coefficient ½ on the example side. [Samuel Schlesinger’s Lean construction](https://github.com/cslib-community/cslib-frontier/blob/bdf043a145ea030aae3e4a2908dd2466e9087d64/CslibFrontier/Foundations/BooleanAnalysis/PTFIntegerWeight/AntiHadamard.lean) uses a related three-dimensional block and shift. See also [Jianwei Li, Theorem 2](https://hexagonmath.org/pdf/2612.07964v1#page=5) for bounded integer matrices. Section 7 gives the mixed block sizes and an integral certificate directly. Balanced assignment of auxiliary words gives a single changed coordinate at the minimum positive Boolean distance, for each sufficiently large prescribed dimension.

The main advance is the guarantee for **every** threshold. Sections 4–6 bound a lattice index times a score norm, so that extending the score to the remaining directions cancels the index. The entropy estimate pays for the dimension deficit left after projection. The concentration argument uses all column bases, allowing overlaps. Compare the disjoint-bases estimates in [Ferber, Jain and Zhao, Theorem 1.11](https://arxiv.org/pdf/1808.07222) and [Kwan and Sauermann, Theorem 3.3](https://mkwn.github.io/RQLOP.pdf).

## Limits of the comparison

Results on reconstruction from partial correlations, learning from labeled examples and higher-degree thresholds have different inputs or different guarantees. For example, [Diakonikolas, Iakovidis and Ma](https://arxiv.org/abs/2612.31815) use information from examples beyond the Chow vector. I make no new running-time claim for reconstruction. The [higher-degree work of Cortooms](https://github.com/bartcortooms/math-papers/tree/main/chow-all-degrees) addresses a different degree range.

I found no earlier proof of the leading coefficient in the uniform guarantee in the sources checked through 28 December 2026. This is a literature assessment. I welcome corrections and references to other work.
