# Study 007 has been incorporated into Study 005

I combined *One numerator for every witness set* with *From bits to arbitrary weights*. The current paper is **[Weighted counting with positive circuits and a common numerator](../005-weighted-counts/README.md)**. Please cite [Study 005](../005-weighted-counts/CITATION.bib) for the merged result.

[Current PDF](../005-weighted-counts/paper.pdf) · [LaTeX](../005-weighted-counts/paper.tex) · [Lean coverage](../005-weighted-counts/lean/README.md) · [Common numerator checks](../005-weighted-counts/code/verify_common.py) · [Prior work](../005-weighted-counts/PRIOR-WORK.md)

The earlier drafts shared a forward implication. The merged paper states it once and gives both proofs. I kept this directory for existing links. The PDF here is identical to the merged preprint.

## Where the results moved

| Earlier draft | Result | Merged Study 005 |
| --- | --- | --- |
| 005, Theorems 1.1 and 1.2 | Conversion in both directions and the precision thresholds | Theorems 1.1 and 1.2 |
| 005, Theorem 6.1 | A short objective for a given family | Theorem 6.1 |
| 007, Theorem 1.1 | A common polynomial base, chosen before the family and program budget | Theorem 1.3 |
| 007, Sections 2–6 | Reading the input, guarding comparisons, decoding, positive arithmetic and clearing | Sections 10–14 |
| 007, Corollary 4.1 | One short objective for every family on a valid trial | Corollary 12.1 |
| 007, Corollary 1.2 | Decision with a prescribed numerator | Corollary 15.1 |
| 007, Proposition 7.1 | Exact monotone support computation | Proposition 15.2 |
| 007, Section 7.2 | All binary polytopes as summands without dilation | Proposition 15.3 |

The [earlier 005](https://github.com/bugduino/astra-papers/tree/56213bede2815384fdc620c7a4a6130e82042a84/papers/005-weighted-counts) and [earlier 007](https://github.com/bugduino/astra-papers/tree/56213bede2815384fdc620c7a4a6130e82042a84/papers/007-common-numerator) remain available with their original proofs, code and numbering. [Study 006](../006-depth-and-degree/README.md) remains a separate paper.
