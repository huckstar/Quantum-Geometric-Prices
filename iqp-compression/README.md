# Classical Incompressibility of Random Cubic IQP Output Distributions

**Kaixin Huang** · Research manuscript · December 23, 2026

[Paper (PDF)](iqp-compression.pdf) · [REVTeX source](iqp-compression.tex) · [Lean theorem](lean/NL/Publication.lean#L144) · [Verification guide](lean/) · [Audit transcript](lean/verification.txt) · [BibTeX](cite.bib)

## The question

Can a classical compiler read a random cubic IQP circuit once and replace it with a much shorter description of its output distribution?

It can identify circuits whose probabilities coincide. It can also choose an approximate distribution outside the circuit family. The compiler and decoder have unlimited time. The compiler pays only for the bits it stores, and the decoder receives no further input-dependent information.

## Theorem 1

Let $N=\binom m3$ and choose each of the $N$ cubic phase coefficients independently and uniformly. The linear and quadratic phases may be any publicly fixed binary terms. Write $P_X$ for the output law after the final Hadamards. If at most $2^k$ messages select laws $Q_z$, then for every $m\ge 10^{24}$,

$$
\mathbb{E}_X\,\mathrm{TV}(P_X,Q_{C(X)})\le 0.01
\quad\Longrightarrow\quad
k\ge N-4.1\times10^6 m^{8/3}.
$$

The constants are conservative. The asymptotic conclusion is that the minimum fixed length is $(1-o(1))N$ bits. The optimal saving remains open.

**Why reuse matters.** For a randomized encoder we average the distance of each stored law to its target. If only the mixture must be accurate, an encoder can generate one sample and send its $m$ bits. Replaying those bits never generates a second independent sample from the target.

**Circuit size.** With at most $2^w$ choices per instruction, including parameters and addresses, a fixed interpreter running $g$ instructions obeys the same lower bound on $wg$. The paper also derives a continuous-gate result at any fixed error strictly below 1%, using the covering-number theorem and an approximation argument.

## An exact five-qubit test

Run `python3 five_qubits.py` with Python 3.10 or newer. No dependencies are required. At zero public phase, the 1,024 settings yield 708 distinct laws at minimum pairwise total variation distance 1/8. With nine bits, at most 512 representatives can lie strictly within 1/16 of a decoding center. The mean loss is at least 49/4096, above 1%. Ten bits are necessary and sufficient.

The script enumerates the laws using integers. The [packing argument](lean/NL/Packing.lean) proves the implication from those counts and distances. This is a separate finite calculation from the large-size theorem.

## Read or reproduce

- [The public Lean statements](lean/NL/Publication.lean) use an arbitrary finite set of qubit labels. The proof internally partitions the wires into main variables and two control blocks.
- [The verification guide](lean/README.md) gives the exact commands and maps the proof to its modules.
- To check the downloaded files against the [checksums](SHA256SUMS), run `sha256sum -c SHA256SUMS` from this directory before rebuilding.
- To compile the paper, use a TeX distribution with REVTeX 4.2, Latin Modern, TikZ, microtype and hyperref. Run `pdflatex iqp-compression.tex` three times. References and figure source are embedded.
- The [companion query paper](../Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/) studies the number of coefficients inspected for a single sample. Its query result addresses a different access model.

The author and AI-use statement appear at the end of the manuscript.
