# The leading constant in the robustness of Chow parameters

**William Bergamo** · Independent Researcher

Study 018 · 28 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.chow-parameter-robustness-leading-constant) · [DOI 10.83249/8sdp-ds70](https://doi.org/10.83249/8sdp-ds70) · [Hexagon v1](https://hexagonmath.org/2612.10409v1) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean](lean/README.md) · [Finite checks](code/README.md) · [BibTeX](CITATION.bib)

For version 1 please cite [DOI 10.83249/8sdp-ds70](https://doi.org/10.83249/8sdp-ds70).

## How much can one wrong measurement hide?

A threshold takes a weighted vote. On independent uniform signs you can recover the voting rule from its average answer and its correlation with each voter. These numbers are its Chow parameters. In a real measurement you only get them to some precision. How far could another rule with almost the same measurements be from the original?

Here is an example from the paper. On 14 bits you can change **14 answers** and leave every measurement except one untouched. The remaining correlation changes by just $4/2^{14}$. That is the smallest positive Euclidean change in the Chow vector possible for any two Boolean rules on this cube. The construction works in every sufficiently large dimension, where the number of hidden changes grows much faster.

## The advance

Let the target be an affine threshold and the competitor any function with values between −1 and 1. Measure the error by the mean absolute difference of their answers. For Boolean answers this is twice their probability of disagreement.

Set $D=\log_2(1/\epsilon)$. Take the infimum $\kappa$ of the Euclidean measurement distance over all dimensions and all such pairs with error at least $\epsilon$. [Bart Cortooms](https://github.com/bartcortooms/math-papers/tree/main/robust-chow) proved that $\log_2(1/\kappa)$ has order $D\log_2 D$. I get the leading constant in that exponent.

$$
\log_2(1/\kappa)=\tfrac12 D\log_2 D+O(D).
$$

For example, measuring to $0.6 D\log_2 D$ bits of Euclidean precision suffices for sufficiently small error, while $0.4 D\log_2 D$ bits can fail. The same constant governs the size of integer weights needed to approximate a threshold. The paper treats degree one. It leaves an additive uncertainty of order $D$ in the logarithm.

## Where the factor of one half comes from

The difficult inputs have scores very close to the decision boundary. In Sections 4–6 I add independent copies of these inputs and estimate the probability of the same restrictions under a sum of independent fair bits. Entropy gives one bound. The integer lattice containing the inputs gives the other. Combining the estimates controls the size of a new score that keeps the decisions near the boundary. Section 7 builds examples from a matrix with a large inverse entry.

## Verification

The full results have written proofs. [Three Lean files](lean/README.md) check the fixed-size subset calculation in the entropy proof, the sign identity and parts of the matrix algebra. The analytic estimates and the main theorems have not been formalized. [The Python tests](code/README.md) include all inputs for the examples in dimensions 14 through 16.

I set the research direction, designed and refined the prompts, redirected the investigations and requested independent challenges and improvements. OpenAI Astra produced the mathematical arguments, most of the text, code and formal proofs under my direction. This is a preprint without peer review.
