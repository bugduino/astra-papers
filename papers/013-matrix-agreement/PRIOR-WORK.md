# Where the rank comparison fits

[Paper](paper.pdf) · [Study guide](README.md) · [Lean coverage](lean/README.md)

## Main comparison

The question is how often an arbitrary pair of separate encoders, followed by componentwise multiplication and a fixed linear map, can compute a complete matrix product over a finite field. Theorem 1.1 converts partial success into a bound on **ordinary exact bilinear rank over the original field**. The cost overhead depends logarithmically on inverse success in the specified range. Theorem 2.1 also permits one smaller input or output under its entropy and dimension hypotheses.

The elementary exact-success case follows by subtraction and interpolation on bases, as shown in Section 1. The contribution for partial agreement is to obtain a common subspace for many residual maps, correct the errors by separate low-rank expansions on a basis, then restore unrestricted matrix multiplication. The proof makes no claim to a new lower value of the exponent of matrix multiplication.

## Preprocessing and the receiver

[Andrej Bogdanov, Krishnamoorthy Dinesh, Yuval Filmus, Yuval Ishai, Avi Kaplan and Sruthi Sekar, Bounded Simultaneous Messages](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2023.23), Theorem 13 and Section 6, also [full version, Theorem 3.1](https://arxiv.org/pdf/2310.00334v4#page=12). Their arithmetic theorem gives at least half the tensor rank in multiplication gates with separate polynomial preprocessing. The real polynomial identity lets them extract the bidegree-(1,1) component through many layers. Over a finite field the same function can have polynomial representations with different such components. Partial correctness also removes the identity. Our lower bound works for arbitrary separate functions at the price of a restriction on the receiver.

Section 6 of their paper asks whether preprocessing can improve matrix multiplication time for a Boolean receiver. Corollary 5.3 treats binary multiplication with free XORs and an upper bound on the number of AND gates having an earlier AND on an input path. It allows arbitrary depth within this additional budget. It does not answer their unrestricted question or count all Boolean operations.

## Distributed matrix multiplication

[Qian Yu, Mohammad Ali Maddah-Ali and A. Salman Avestimehr, Straggler Mitigation in Distributed Matrix Multiplication, v5](https://arxiv.org/pdf/1801.07487v5#page=5), Theorem 3 and [Section VI, especially Corollary 2](https://arxiv.org/pdf/1801.07487v5#page=10). For their exact linear block codes, bilinear rank on the block indices gives a lower bound and interpolation gives the familiar upper bound of twice that rank minus one in the appropriate field and worker regime. We reuse this upper construction with credit. Their nonlinear comparison is to the minimum number of workers permitting an exact computation without erasures. It does not substitute ordinary rank for that minimum.

Our Corollary 5.4 instead requires correct recovery on a prescribed fraction of input pairs for each required responder set. With blocks of side $b$ the rank lower bound scales as $R_F(n)/(aR_F(b))$. We permit arbitrary separate encoders, a linear receiver chosen for each responding set and a quantified allowance for extra nonlinear scalar gates. The ratio need not equal rank on the block indices. For scalar workers the bounds match to a constant at fixed success in the indicated regimes. For growing blocks we assert the exponent comparison in the stated fixed-field regime without erasures. This does not resolve optimal thresholds with arbitrary decoding.

[Jeong, Devulapalli, Cadambe and Calmon](https://arxiv.org/pdf/2105.01973) allow numerical error over the reals. Their recovery threshold addresses how accurately to recover real products. Our error parameter is a probability of failing to recover a finite-field answer exactly.

## Average-case reductions and tensors

* [Golovnev, Nagargoje, Shinkar, Singh and Stephens-Davidowitz, Theorem 1.2](https://arxiv.org/pdf/2612.21504#page=9) give a running-time reduction for constant-degree matrix polynomials with an inverse-success factor. Their reduction can manipulate and verify outputs. Here arbitrary time in each encoder is free. The object recovered is a single exact low-rank decomposition. Our proof gives no efficient black-box recovery algorithm.
* [Gola, Shinkar and Singh, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2404.08085#page=2) treat success on entries, including a one-sided model. An entry guarantee averaged over positions need not give simultaneous agreement on the output vector. Our measurement theorem requires all specified measurements to succeed on the same pair.
* [Probabilistic Tensors and Opportunistic Boolean Matrix Multiplication, Definition 1.2](https://acris.aalto.fi/ws/portalfiles/portal/40881045/1.9781611975482.31.pdf#page=5) uses probabilities on coefficient support. Here the probability concerns evaluations on random matrices. Entrywise probabilistic rank and border rank likewise have different quantifiers from exact rank after partial functional agreement.
* [Pieltant and Randriam, Theorems 4.1–4.3](https://arxiv.org/pdf/1305.5166#page=19), [journal article](https://doi.org/10.1090/S0025-5718-2015-02921-4), supply the external multiplication bound for extension symbols in Section 5.4. The reduction to a base-field predictor uses their bound before applying Theorem 2.1. The linear extension cost is their result.
* [Study 012, Section 3](https://github.com/bugduino/astra-papers/tree/main/papers/012-weighted-sat) supplies an example of a binary subspace of dimension one eighth of the ambient dimension. Only a joint computation of the low report bits with the specified readout is covered. No gate bound for weighted SAT follows here.

## Extent of the search

The comparison as of 26 December 2026 included simultaneous messages, one multiplication layer, average-case algebraic computation, probabilistic rank, restrictions of multiplication tensors, rank distributions of matrix subspaces, coded matrix multiplication, and nonlinear encoding with linear recovery. I checked the cited paper versions and searched recent preprints, public repositories and Hexagon. I found no equivalent conversion with these quantifiers and costs. This is a literature assessment. The counting and spanning lemmas are included with full proofs, without a separate claim to priority for them. The Boolean, coding and extension consequences rely on the same conversion and should be counted once.
