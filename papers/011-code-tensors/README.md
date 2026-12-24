# Code tensors after contraction

**Arithmetic circuits and low-rank terms across many cuts**

**William Bergamo** · Independent Researcher

Study 011 · 24 December 2026 · Research preprint · No peer review · Partial Lean verification

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Prior work](PRIOR-WORK.md) · [Lean proofs and assumptions](lean/README.md) · [Examples](code/check_paper.py) · [BibTeX](CITATION.bib)

## How much of a code survives when I sum out some letters?

Take two numbers $a,b$ from 0 to 2. Write down $(a,b,a+b,a-b)$, doing the arithmetic modulo 3. There are nine words. Give me any two positions and their values and I can recover the whole word.

Now give the first position three weights, one for each possible value. I erase that position and record the weight of the missing letter beside each surviving triple. For example, $(2,1,0,1)$ leaves $(1,0,1)$ with weight $u_2$. Triples that never occur get zero. This weighted sum over one position is called a **contraction**.

Fix the first surviving letter to 1. The three possible completions carry $u_0,u_1,u_2$ once each. The same holds for any choice of one surviving letter and value. Even weights concentrated on a single missing letter leave the squared mass evenly spread in every surviving position.

## Can a small circuit reproduce that array?

The example illustrates the question. The bounds apply to much larger codes. I allow complex arithmetic, free affine combinations and reuse of earlier calculations. I count binary multiplications. From each circuit I take the coefficients of monomials that choose one letter in every remaining position.

I also allow a second kind of term. Split the positions into two nonempty groups, take an arbitrary function on each group and multiply them. Each term can split the positions differently. The functions themselves can be as complicated as you like.

**The hard case is cancellation.** Two large arrays can each point almost entirely away from the target while their sum points straight at it. So I compare the target with the final sum, using the norm of that sum. I even let the entries match in absolute value regardless of phase.

## The bounds

Let $q=2^{2h}$ and $r=\lfloor\sqrt h\rfloor$. Take any code of length $2r$ in which each choice of $r$ positions displays every possible tuple exactly once. Sum out $r-t$ positions with arbitrary unit weight vectors, one per position. This leaves $r+t$ positions. For target $V$ and nonzero competitor $X$, the score is

$$
\frac{\sum_y |V(y)X(y)|}{\lVert V\rVert_2\lVert X\rVert_2}.
$$

For each fixed $A\ge 1$ there are constants $c>0$, $t_0$ and $h_0$ depending only on $A$. For $h\ge h_0$ and $t_0\le t\le r$, allow up to $q^{ct}$ circuits with at most $q^A$ multiplications **each**.

- **Circuits alone.** The score is at most $q^{-ct}$.
- **Circuits plus up to $q^c$ extra products in total.** The score is at most $q^{-c/\sqrt{\ln(2t)}}$.
- **When all positions remain.** A separate theorem gives a budget for each cut. With a possibly different $c$, allow $q^{2cr}$ circuits and rank up to $q^{c\sqrt a}$ on each oriented cut whose smaller side has $a$ positions. The squared score is at most $q^{-c/\sqrt{\ln(2r)}}$.

The bounds include limits of whole sums. The lower threshold on $t$ is essential. If I pin the missing letters and $t<A$ is fixed, listing the $q^t$ remaining words fits in one circuit for large $h$.

The paper also studies mixed derivatives and projection back onto the omitted letters. The results concern coefficient arrays and derivatives. They leave scalar approximation and P versus NP open.

## What I think this adds

Earlier work already gives strong exact circuit lower bounds, and a sharper estimate is available for the extra products alone. The contribution I see is a quantitative bound for the **combined sum** after arbitrary product weighting, even for nonlinear codes. The [literature notes](PRIOR-WORK.md) explain the overlap, including the derivation from Barez's theorem.

## How to check it

The [Lean guide](lean/README.md) identifies two signed estimates proved in writing in Sections 2–4. Lean derives both headline theorems from these hypotheses. It checks several ingredients separately, including the adaptive contraction estimate. The geometric comparison and parts of the applications have written proofs. This is **partial Lean verification**.

From this directory, run `make check` for the finite Python examples and `make pdf` to rebuild the paper with pdfLaTeX. For Lean, run `make deps` once and then `make proof`. The [Makefile](Makefile) keeps the proof build separate from the examples.

I set the research direction, designed and refined the prompts, redirected the search when it stalled and chose which results to present together. I used OpenAI Astra extensively for the mathematical arguments, literature review, writing and code.
