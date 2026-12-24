# IQP sampling and classical compression

**Quantum Geometric Prices** · Kaixin Huang

How many bits must a classical sampler **store** to reproduce a random cubic IQP output distribution? How many coefficients must it **read** to draw one sample? These papers give unconditional lower bounds for approximate quantum sampling with unlimited classical computation.

## [Classical Incompressibility of Random Cubic IQP Output Distributions](iqp-compression/)

**[Read the paper](iqp-compression/iqp-compression.pdf)** · [Main theorem in Lean 4](iqp-compression/lean/NL/Publication.lean#L144) · [Reproduce the proof](iqp-compression/lean/) · [Five-qubit example](iqp-compression/five_qubits.py) · [Cite](iqp-compression/cite.bib)

A compiler sees all the coefficients of an instantaneous quantum polynomial-time (IQP) circuit and stores one message. A decoder uses that message to draw fresh samples after the input is discarded. How short can the message be if the compiler can use arbitrary nonlinear transformations?

For $m$ qubits, uniform independent CCZ switches and fixed public lower-degree phases, the minimum fixed length at up to 10% mean total variation error satisfies

$$
\binom{m}{3}-O(m^{8/3}) \le k_{\min} \le \binom{m}{3}.
$$

The fraction of bits that must be retained tends to one. Theorem 1 gives the explicit bound $k\ge\binom{m}{3}-22\,000m^{8/3}$ for $m\ge 2.5\times10^{17}$. It allows unlimited computation. The decoder receives no further information about the input.

**Compilation and repeated sampling.** Theorem 7 gives a sharp leading gate count for a finite library with native three-wire gates, including an exact construction without ancillas. Corollary 8 shows that a single batch of $434(\binom{m}{3}+1)$ outputs at 1% mean joint TV error already forces the same leading storage cost. Both arguments are in the manuscript.

**Verification status.** Lean verifies the $8/3$ bound unconditionally. The [research supplement](iqp-compression/iqp-square-root.pdf) proposes a smaller $O(m^{5/2})$ remainder. The [conditional Lean reduction](iqp-compression/lean/NL/SquareRoot.lean) assumes a uniform estimate for high-rank derivatives. The proof of that estimate remains outside the formalization.

## [Sharp Classical Query Bounds for Sampling from Random Cubic IQP Circuits](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/)

**[Read the paper](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/IQP_Sampling.pdf)** · [Lean 4 and verification scope](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/Lean/) · [Theorem index](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/Lean/theorems.tsv)

How many individual coefficients can a randomized sampler leave unread on every run? The paper gives a sharp two-term threshold at 1% mean error. Its fixed linear-sketch result gives a tighter remainder in that restricted model.

| If you are looking for… | Start here |
| --- | --- |
| Nonlinear encodings, reusable classical sketches, rate–distortion bounds | [Compression theorem](iqp-compression/) |
| Metric entropy and circuit-size lower bounds | [Corollaries 2 and 3, page 3](iqp-compression/iqp-compression.pdf#page=3) |
| Optimal leading gate count for compiled quantum circuits | [Theorem 7, page 5](iqp-compression/iqp-compression.pdf#page=5) |
| Finite batches with private randomness | [Corollary 8, page 6](iqp-compression/iqp-compression.pdf#page=6) |
| Adaptive versus nonadaptive classical query complexity | [One-shot sampling](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/) |
| Fixed linear sketches, parity queries or alternating layers | [Query paper, Theorem 3 and Appendix H](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/IQP_Sampling.pdf) |
| Formal proofs in Lean and Mathlib | [Compression audit](iqp-compression/lean/verification.txt) · [Query proof guide](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/Lean/) |

Both papers are research manuscripts. The verification guides identify the results covered by each formalization.
