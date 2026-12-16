# Prior work on the $C/n$ question

**Literature review through 16 December 2026** · [Study 004](README.md) · [Statement guide](lean/STATEMENTS.md)

## The claim I looked for

I looked for a result that derives $\mathrm{NP}\subseteq\mathrm{P/poly}$, or a stronger conclusion implying it, from a guarantee of $C/n$ for any fixed $C>1$ in the following model. The isolator may inspect the entire circuit description, uses polynomial-size nonuniform Boolean circuits and outputs explicit binary linear equations. It must succeed on every sufficiently large input with a nonempty affine solution set. The denominator counts the original witness bits.

[Section 14, question 1 of Ben Daniel's October preprint](https://arxiv.org/html/2610.11432v1#S14) asks whether the constant scale has any consequence. I found no earlier proof of the implication above. I would welcome a reference to a result I missed.

## The closest results

| Source | Result and comparison |
| --- | --- |
| [Valiant and Vazirani, 1986](https://doi.org/10.1016/0304-3975(86)90135-0) | Random hashing reduces satisfiability to the zero-versus-one promise. The $\Omega(1/n)$ success bound by itself does not specify a leading constant greater than one. I use their hashing idea to remove the source promise. |
| [Dell, Kabanets, van Melkebeek and Watanabe, 2013](https://doi.org/10.1007/s00037-013-0059-7) | They give a nonuniform circuit consequence above $2/3$ and an $O(1/n)$ upper bound in a black-box setting. In 004 the procedure reads the full syntax and the output has an explicit affine form. |
| [Ben Daniel, ECCC TR26-201](https://eccc.weizmann.ac.il/report/2026/201/) | The results concerning general pruning at inverse-logarithmic success use obfuscation assumptions. The paper also treats presentation invariance and membership queries. The present implication allows syntax dependence without a cryptographic assumption. |
| [Ben Daniel, September 2026](https://arxiv.org/abs/2609.29302v1) · [ECCC TR26-246](https://eccc.weizmann.ac.il/report/2026/246/) | The paper establishes the collapse for any positive constant success and at $10/\log_2 L$ on a restricted range of solution counts, where $L$ is description length. A fixed $C/n$ is much smaller on ordinary polynomial-length circuits. |
| [Ben Daniel, October 2026](https://arxiv.org/abs/2610.11432v1) | This is the closest predecessor. It treats the same full-description, explicit-filter model. Success $\Omega(n^{-\delta})$ for fixed $\delta<1$ implies the collapse. Success $\omega(\log n/n)$ implies subexponential circuits in the stated witness-length regime. Neither hypothesis follows from a fixed $C/n$ guarantee. The conclusion explicitly identifies this case as open. |

## What changes in the proof

Ben Daniel's work already uses collections of source circuits and tests involving known witnesses. I do not claim these ideas or affine hashing as new. In [Section 2](paper.pdf#page=2) I use one common witness register, regardless of the number of sources. Only one positive instance survives at the end of each sequence of replacements. That is where the isolator must meet its promise.

For a fixed affine slice, [Section 3](paper.pdf#page=3) bounds the total singleton probability by tracking $2s/(2s-1)$ as random equations reduce its size $s$. [Sections 4–6](paper.pdf#page=4) use the short description of the output set to control the average over all protected entries, even after the procedure has inspected the whole input. Together these steps yield the implication for every fixed $C>1$.

## Other formalizations and adjacent problems

- Google DeepMind's [Formal Papers entry for arXiv:2609.29302](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.29302) covers Ben Daniel's September paper. Its scope includes constant and inverse-logarithmic success. This is a different implication from the October open question.
- I also checked the records for [a Lean formalization of Valiant–Vazirani hashing](https://doi.org/10.5281/zenodo.25197042) and [a four-point affine-dependence calculation](https://doi.org/10.5281/zenodo.25224539). Those statements concern the behavior of specified hashing procedures. The hypothesis here allows arbitrary input-dependent choices of the output coefficients.
- [Kawachi, Rossman and Watanabe](https://eccc.weizmann.ac.il/report/2012/002/revision/1/download/) study finding a witness from intersection queries to a hidden set. Recovering a point with oracle queries and selecting one explicit affine filter from a circuit description have different input and output requirements.

The scope of my claim is the mathematical implication. I make no priority claim for formalizing the classical hashing lemma, Boolean circuits or any general proof technique.

## Search coverage and limitations

I checked the primary papers, the [ECCC report index](https://eccc.weizmann.ac.il/year/2026/), arXiv title and full-text results, citation records, author searches and public formalization repositories. I searched for exact titles and identifiers, then combinations of *witness isolation*, *Valiant–Vazirani*, *affine filters*, *singleton probability*, *inverse linear*, *oblivious isolation*, *pruning*, *unique SAT*, *leading constant*, *nonuniform advice* and *circuit collapse*. I also checked variants with the denominator expressed as witness arity, description length or the logarithm of the number of solutions.

The [OpenAlex record](https://openalex.org/W7221079107) and [Semantic Scholar record](https://www.semanticscholar.org/paper/cb4b69486c62562ae118c49b8e9c0253cd56571f) returned no indexed citing papers for the October preprint on the review date. I checked the [DataCite record](https://doi.org/10.48550/arXiv.2610.11432) and searched OpenAlex separately for newer papers by topic. The arXiv record listed version 1. I checked bibliographic details of the journal papers against Crossref.

Recent preprints can take time to appear in citation indexes. Unpublished work and results stated in different terminology remain possible. A Lean proof checks the theorem under its definitions and hypotheses. It cannot establish priority.
