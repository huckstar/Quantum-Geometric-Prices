# Classical Incompressibility of Random Cubic IQP Output Distributions

**Kaixin Huang** · Research manuscript · December 24, 2026

[Paper (PDF)](iqp-compression.pdf) · [REVTeX source](iqp-compression.tex) · [Lean theorem](lean/NL/Publication.lean#L144) · [Verification guide](lean/) · [Audit transcript](lean/verification.txt) · [BibTeX](cite.bib)

## What changed on December 24

The [revised paper](iqp-compression.pdf) opens with the storage theorem and its implications for compilation. Section II relates the problem to rate-distortion theory, metric entropy, IQP sampling and the geometric price program. It contrasts the present nonlinear encoder with a fixed linear sketch and the fresh input queries of the companion paper.

| Quantity | December 23 | December 24 |
| --- | --- | --- |
| Sufficient mean TV guarantee | 1% | 10% |
| Remainder in the unconditional lower bound | $4.1\times10^6m^{8/3}$ | $22\,000m^{8/3}$ |
| Explicit range | $m\ge10^{24}$ | $m\ge2.5\times10^{17}$ |
| Compiled quantum gates | Order lower bound | Sharp leading constant for the gate library in Theorem 7 |
| Joint samples with randomized storage | Open question | Corollary 8 gives a lower bound for every batch length |

The proof of Theorem 1 uses a tighter cubic inequality, sharper moment estimates and a new choice of the sizes of the two control blocks. The error threshold is sufficient. Its optimal value is unknown.

## The question

Can a classical compiler read a random cubic IQP circuit once and replace it with a much shorter description of its output distribution?

It can identify circuits whose probabilities coincide. It can also choose an approximate distribution outside the circuit family. The compiler and decoder have unlimited time. The compiler pays only for the bits it stores, and the decoder receives no further input-dependent information.

## Theorem 1

Let $N=\binom m3$ and choose each of the $N$ cubic phase coefficients independently and uniformly. The linear and quadratic phases may be any publicly fixed binary terms. Write $P_X$ for the output law after the final Hadamards. If at most $2^k$ messages select laws $Q_z$, then for every $m\ge 2.5\times10^{17}$,

$$
\mathbb{E}_X\,\mathrm{TV}(P_X,Q_{C(X)})\le 0.10
\quad\Longrightarrow\quad
k\ge N-22\,000 m^{8/3}.
$$

The constants are conservative. The asymptotic conclusion is that the minimum fixed length is $(1-o(1))N$ bits. The optimal saving remains open.

**Why reuse matters.** For a randomized encoder we average the distance of each stored law to its target. If only the mixture must be accurate, an encoder can generate one sample and send its $m$ bits. Replaying those bits never generates a second independent sample from the target.

**Circuit size.** With at most $2^w$ choices per instruction, including parameters and addresses, a fixed interpreter running $g$ instructions obeys the same lower bound on $wg$. The paper also derives a continuous-gate result at any fixed error strictly below 10%, using the covering-number theorem and an approximation argument.

## Extensions and proof status

- **Theorem 7.** With $m^{1+o(1)}$ wires and a finite library of gates on at most three wires including H, Z, CZ, CNOT and CCZ, the minimum worst-case compiled length is $(1+o(1))N/(2\log_2 m)$ at mean TV error at most 10%. The proof counts layer descriptions and gives an exact ancilla-free circuit. This concerns an input-dependent compiled quantum circuit with fixed preparation and readout.
- **Corollary 8.** At mean joint TV error $\delta<0.05$, a batch of $t$ outcomes needs $k=\Omega_\delta(\min\{t,N\})$ bits. At 1% error, $t\ge434(N+1)$ already forces rate one. These claims assume private coins. Theorem 7 and Corollary 8 have written proofs. The Lean audit covers the finite-instruction theorem used earlier in the paper and does not include these two extensions.
- **Candidate improvement.** The [research supplement](iqp-square-root.pdf) and its [source](iqp-square-root.tex) propose $k\ge N-O(m^{5/2})$ at 10% error, using longer moments adapted to the rank of the phase difference. [SquareRoot.price_tv](lean/NL/SquareRoot.lean) proves the implication under the explicit hypothesis `SquareRoot.Coverage` and size conditions. The uniform estimate needed for that hypothesis is proposed in Lemma 5 of the supplement. It has no Lean proof in this release. The unconditional theorem in [Publication.lean](lean/NL/Publication.lean) does not invoke it.

## Finite checks

Run `python3 check_synthesis.py` to check the cubic phase identity on every basis input for all switch settings and block sizes through five wires and a deterministic collection of larger examples through twelve wires. It also round-trips the layer code for mixed gates. The [test transcript](finite-checks.txt) includes both scripts.

### An exact five-qubit test

Run `python3 five_qubits.py` with Python 3.10 or newer. No dependencies are required. At zero public phase, the 1,024 settings yield 708 distinct laws at minimum pairwise total variation distance 1/8. With nine bits, at most 512 representatives can lie strictly within 1/16 of a decoding center. The mean loss is at least 49/4096, above 1%. Ten bits are necessary and sufficient.

The script enumerates the laws using integers. The [packing argument](lean/NL/Packing.lean) proves the implication from those counts and distances. This is a separate finite calculation from the large-size theorem.

## Read or reproduce

- [The public Lean statements](lean/NL/Publication.lean) use an arbitrary finite set of qubit labels. The proof internally partitions the wires into main variables and two control blocks.
- [The verification guide](lean/README.md) gives the exact commands and maps the proof to its modules.
- To check the downloaded files against the [checksums](SHA256SUMS), run `sha256sum -c SHA256SUMS` from this directory before rebuilding.
- To compile the paper, use a TeX distribution with REVTeX 4.2, Latin Modern, TikZ, microtype and hyperref. Run `pdflatex iqp-compression.tex` three times. References and figure source are embedded. Run `pdflatex iqp-square-root.tex` twice for the supplement.
- The [companion query paper](https://github.com/huckstar/Quantum-Geometric-Prices/tree/a4a0ac27406ab402040637d79078f185fead4232) studies the number of coefficients inspected for a single sample. Its query result addresses a different access model.

The author and AI-use statement appear at the end of the manuscript.
