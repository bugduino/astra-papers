# Optimal storage and index coding on odd folded cubes

**William Bergamo** · Independent Researcher

Research draft · 15 December 2026 · [My contribution](#my-contribution)

[Read the paper](paper.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.storage-index-coding-odd-folded-cubes) · [DOI](https://doi.org/10.83249/2zwb-hs97) · [Hexagon v1](https://hexagonmath.org/2612.11198v1) · [LaTeX source](paper.tex) · [Full Lean proof of the main theorem](lean/README.md) · [Run the checks](#reproduce-the-results) · [Prior work](PRIOR-WORK.md) · [Cite this draft](#citation)

## How much information fits on 64 devices?

Label 64 devices with the six-bit strings from `000000` to `111111`. Each holds one bit. If a device loses its bit, it can read seven others. Six differ from its label in a single position, and the seventh has every position flipped. For instance, `000000` can read `000001`, `000010`, `000100`, `001000`, `010000`, `100000` and `111111`. This network is the **folded 7-cube**.

Some bits must carry redundancy so every device can recover from a single failure. A known scheme can represent $2^{36}$ different messages. Could a cleverer recovery rule fit more?

**The paper proves that 36 bits is the maximum.** An [earlier upper bound](https://github.com/skishore23/Oli-Research/blob/e6c2c66a4194962cc1c43466aceb56a5dc1b55d0/studies/recovery-entropy-certificates/README.md) allowed up to 38. The proof rules out every larger code, including ones that use nonlinear rules.

The same argument answers a broadcast question. Now the 64 bits are independent. Each receiver already sees its seven neighbors and wants its own bit. A sender who knows everything can broadcast one common message. **Exactly 28 broadcast bits are needed** to guarantee that every receiver succeeds on every input.

## The general result

For each integer $k\ge 1$, the folded $(2k+1)$-cube has $N=4^k$ vertices. Each vertex sees its $2k$ one-bit neighbors and its complement.

| Folded cube | Devices | Earlier storage upper bound | Maximum stored bits | Minimum broadcast bits |
| --- | ---: | ---: | ---: | ---: |
| 3 | 4 | 3 | 3 | 1 |
| 5 | 16 | 10 | 10 | 6 |
| 7 | 64 | 38 | 36 | 28 |
| 9 | 256 | 146 | 136 | 120 |
| 11 | 1,024 | 572 | 528 | 496 |
| 13 | 4,096 | 2,248 | 2,080 | 2,016 |

The formulas are $(N+\sqrt{N})/2$ bits of storage and $(N-\sqrt{N})/2$ bits of broadcast. For any common alphabet of size $q\ge 2$, the same numbers give an upper bound on storage and a lower bound on broadcast, measured in symbols from that alphabet. The paper proves equality for binary symbols and blocks of bits. Equality for every alphabet remains outside the claim.

The [earlier upper bound](https://github.com/skishore23/Oli-Research/blob/b95ed0b86ebc4a34275a812cbf24dd4f5b8113ee/studies/odd-folded-cube-uniform/README.md) agrees with the exact value in dimensions 3 and 5. From dimension 7 onward, the new bound closes the gap between that estimate and the known construction.

## Why the bound holds

1. **Relabel the devices.** Complement every label containing an odd number of ones. Now neighbors agree in at most one position.
2. **Group the labels.** Read each pair of bits as a sign. The pair `00` is negative, `11` is positive, and either mixed pair gives zero. Exactly $\sqrt N$ labels have only zero signs.
3. **Account for the remaining information.** Give away the all-zero group first. A recursive entropy inequality shows that the other groups together contribute at most half a bit per remaining device. This gives $\sqrt N + (N-\sqrt N)/2$.
4. **Turn storage into a broadcast bound.** For any fixed broadcast, the inputs that produce it must form a locally recoverable storage code. Count how many such sets are needed to cover all inputs. A known parity scheme meets both limits.

The proposed contribution is the **matching upper bound for the full family**. The binary construction and the exact 16-vertex case were known. The [literature notes](PRIOR-WORK.md) explain the comparison and its limits. This draft has not been peer reviewed, and priority has not been established.

## External verification

I shared the proof with Oli Research in [issue #46](https://github.com/skishore23/Oli-Research/issues/46). They compared our recovery rules and confirmed that the 36-bit limit answers their open question, even for nonlinear recovery. They also independently rebuilt the Lean proofs and replayed all 423 theorem declarations through Lean’s kernel. Their [verification note and scripts](https://github.com/skishore23/Oli-Research/blob/dca78510b0e8ac72088bb11d541c19e3fe9b360e/conjectures/odd-folded-cube-storage/BERGAMO.md) explain how to repeat the checks.

## My contribution

I wrote and refined the prompts that guided this study. I asked for a broader search across storage codes, guessing games and index coding. That search helped clarify what was new here. The binary construction was already known. The contribution is the matching upper bound, even for nonlinear recovery rules.

I used OpenAI Astra (`gpt-6.3-astra`) in Codex to develop the argument, search the literature, draft the paper and write the Lean proofs and Python checks.

## Reproduce the results

Run these commands from this study directory. You can read the [checked-in PDF](paper.pdf) without installing any tools.

| Command | Requirements | What it does |
| --- | --- | --- |
| `make check` | Python 3.10+ and Make | Recomputes the table, checks every graph difference and verifies the binary decoder at each vertex, then compares with [results.tsv](code/results.tsv). |
| `make deps` | Git, curl, Make and Lean via [elan](https://github.com/leanprover/elan) | Downloads the pinned Lean dependencies and the mathlib cache for the imported modules. Requires network access on first use. |
| `make proof` | Lean 4.19.0 with Lake, after `make deps` | Builds all proof modules and checks the axioms used by every theorem. |
| `make pdf` | Make and pdfLaTeX with the packages in [paper.tex](paper.tex) | Runs LaTeX twice to resolve cross-references and replaces `paper.pdf`. |
| `make clean` | Make | Removes the local `.build/` directory. Keeps the PDF and Lean packages. |

The [Lean supplement](lean/README.md) extends the verification described in the original PDF. [The main theorem](lean/Optimal.lean#L10-L20) checks both bounds for arbitrary finite alphabets and proves equality for binary blocks. It uses the actual broadcast image and the original graph. The supplement also checks the coordinate change, the signed graph lemma, unequal capacities, binary rank via image cardinality and the strict comparison with the earlier estimate. The [Python script](code/verify.py) independently checks examples through 4,096 vertices.

## Citation

William Bergamo. *Optimal storage and index coding on odd folded cubes*. Astra Papers, study 001. Research draft, 15 December 2026.

[BibTeX](CITATION.bib) · [All studies](../../README.md)
