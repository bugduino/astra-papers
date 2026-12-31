# Code tensors after contraction

**Arithmetic circuits and low-rank terms across many cuts**

**William Bergamo** · Independent Researcher

Study 011 · Version 3 · 30 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.code-tensors-after-contractionv2) · [DOI](https://doi.org/10.83249/swgz-rz76) · [Hexagon v2](https://hexagonmath.org/2612.08487v2) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean proofs and assumptions](lean/README.md) · [Examples](code/check_paper.py) · [Extension checks](code/check_extension.py) · [Mask checks](code/check_prefix.py) · [BibTeX](CITATION.bib)

The previous manuscript (v2) is preserved on [alphaXiv v1](https://www.alphaxiv.org/abs/2612.code-tensors-after-contractionv1) and [Hexagon v1](https://hexagonmath.org/2612.08487v1).

## How much of a code survives when I sum out some letters?

Take two numbers $a,b$ from 0 to 2. Write down $(a,b,a+b,a-b)$, doing the arithmetic modulo 3. There are nine words. Give me any two positions and their values and I can recover the whole word.

Now give the first position three weights, one for each possible value. I erase that position and record the weight of the missing letter beside each surviving triple. For example, $(2,1,0,1)$ leaves $(1,0,1)$ with weight $u_2$. Triples that never occur get zero. This weighted sum over one position is called a **contraction**.

Fix the first surviving letter to 1. The three possible completions carry $u_0,u_1,u_2$ once each. The same holds for any choice of one surviving letter and value. Even weights concentrated on a single missing letter leave the squared mass evenly spread in every surviving position.

## Can a small circuit reproduce that array?

The example illustrates the question. The bounds apply to much larger codes. I allow complex arithmetic, free affine combinations and reuse of earlier calculations. I count binary multiplications. From each circuit I take the coefficients of monomials that choose one letter in every remaining position.

I also allow a second kind of term. Split the positions into two nonempty groups, take an arbitrary function on each group and multiply them. Each term can split the positions differently. The functions themselves can be as complicated as you like.

**The hard case is cancellation.** Two large arrays can each point almost entirely away from the target while their sum points straight at it. So I compare the target with the final sum, using the norm of that sum. I even let the entries match in absolute value regardless of phase.

## The original bounds

Let $q=2^{2h}$ and $r=\lfloor\sqrt h\rfloor$. Take any code of length $2r$ in which each choice of $r$ positions displays every possible tuple exactly once. Sum out $r-t$ positions with arbitrary unit weight vectors, one per position. This leaves $r+t$ positions. For target $V$ and nonzero competitor $X$, the score is

$$
\frac{\sum_y |V(y)X(y)|}{\lVert V\rVert_2\lVert X\rVert_2}.
$$

For each fixed $A\ge 1$ there are constants $c>0$, $t_0$ and $h_0$ depending only on $A$. For $h\ge h_0$ and $t_0\le t\le r$, allow up to $q^{ct}$ circuits with at most $q^A$ multiplications **each**.

- **Circuits alone.** The score is at most $q^{-ct}$.
- **Circuits plus up to $q^c$ extra products in total.** The score is at most $q^{-c/\sqrt{\ln(2t)}}$.
- **When all positions remain.** A separate theorem gives a budget for each cut. With a possibly different $c$, allow $q^{2cr}$ circuits and rank up to $q^{c\sqrt a}$ on each oriented cut whose smaller side has $a$ positions. The squared score is at most $q^{-c/\sqrt{\ln(2r)}}$.

The bounds include limits of whole sums. The lower threshold on $t$ is essential. If I pin the missing letters and $t<A$ is fixed, listing the $q^t$ remaining words fits in one circuit for large $h$.

## What survives when I allow a larger circuit?

In [version 1](https://github.com/bugduino/astra-papers/tree/a8db68951766bebcb437330a3c424c65546f3862/papers/011-code-tensors) I put a separate limit on each circuit. One larger circuit can reuse the same multiplication in many places. Cutting the computation into small pieces need not give a sum of small circuits. I wanted to know how much reuse the result could tolerate.

[Theorem 1.3](paper.pdf#page=3) allows all three contributions **at once**. For fixed $A\ge1$ and $0<\varepsilon<1/2$, the constant $c>0$ and the thresholds on $h,t$ can now depend on both parameters. Put $D=2t$. The competitor can add

- up to $q^{ct}$ circuits of at most $q^A$ multiplications each,
- one more circuit of at most $q^{(1/2-\varepsilon)\sqrt D}$ multiplications,
- a separate matrix of rank at most $q^{1-\varepsilon}$ on every nonempty proper cut, counting both orientations.

The score of the whole sum, including nonzero limits, is at most $q^{-c/\sqrt{\ln D}}$. Some cuts allow more. Choose any one set of $D$ surviving positions and use it for all cuts. If a side contains $a$ of those positions, the rank exponent can be raised to

$$
(1-\varepsilon)\max\left(1,\sqrt{a(D-a)/D}\right).
$$

With all positions retained, $D$ is the original length. Each position I sum out reduces $D$ by two. This distinction matters. If I leave just a fixed $t$ positions beyond halfway and pin all the missing letters, listing the remaining words takes at most $(r+t-1)q^t$ multiplications. A budget whose exponent keeps growing with the original length would eventually buy an exact copy.

The paper also studies mixed derivatives and projection back onto the omitted letters. The results concern coefficient arrays and derivatives. They leave scalar approximation and P versus NP open.

## What changed in version 3?

I asked whether the projections in the proof of Theorem 1.3 could be handled more directly. [@blueberryvertigo's reply](https://github.com/bugduino/astra-papers/issues/1#issuecomment-8234833825) supplied two arguments. Both are now in [Section 5](paper.pdf#page=17). The theorem and the circuit budgets are unchanged.

The first argument counts how many words can still agree on specified letters after each random mask. Early in the calculation this count limits how much a projection can remove from the test. After the last mask, it lets us split **all** the surviving words into groups that we can test separately. The previous proof discarded some survivors at this point. Independent random signs suffice for the new argument.

The [second argument](paper.pdf#page=20) keeps fourth roots of unity and looks only at the ways the calculation actually splits the rows. At step $i$ it bounds the expected trace of the squared Gram matrix by $6^{i-1}/q$, improving the previous uniform bound $12^j/q$ for $j$ stationary rows.

## What I think this adds

[Zhu and Ren](https://arxiv.org/abs/2612.29936v2) obtained the leading constant $1/2$ for exact and border circuit lower bounds. The contribution I see here is a quantitative bound for the **combined sum** after arbitrary product weighting, even for nonlinear codes. A key step is to choose which small circuit to use while its pieces are still grouped together. That keeps the cost of making this choice low enough to allow the larger circuit too. The [literature notes](PRIOR-WORK.md) explain the overlap, including the derivation from Barez's theorem.

## How to check it

The [Lean guide](lean/README.md) describes **partial Lean verification**. Lean derives Theorems 1.1 and 1.2 from two signed estimates. For Theorem 1.3 it proves the contraction step from a partial-code estimate for one large circuit and a uniform rank budget, with no extra list of small circuits. The geometric estimates, the full simultaneous argument and parts of the applications have written proofs.

For the new proof, see the [verification map](lean/README.md#version-3). The finite checks include unequal support sizes, words that land in the same entry, and a projector chosen from earlier draws.

From this directory, run `make check` for the finite Python examples and `make pdf` to rebuild the paper with pdfLaTeX. For Lean, run `make deps` once and then `make proof`. The [Makefile](Makefile) keeps the proof build separate from the examples.

I set the research direction, designed and refined the prompts, redirected the search when it stalled and chose which results to present together. I used OpenAI Astra extensively for the mathematical arguments, literature review, writing and code.
