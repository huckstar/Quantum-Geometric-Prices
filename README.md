# IQP sampling and classical compression

**Quantum Geometric Prices** · Kaixin Huang

How many bits must a classical sampler **store** to reproduce a random cubic IQP output distribution? How many coefficients must it **read** to draw one sample? These papers give unconditional lower bounds for approximate quantum sampling with unlimited classical computation.

## [Classical Incompressibility of Random Cubic IQP Output Distributions](iqp-compression/)

**[Read the paper](iqp-compression/iqp-compression.pdf)** · [Main theorem in Lean 4](iqp-compression/lean/NL/Publication.lean#L144) · [Reproduce the proof](iqp-compression/lean/) · [Five-qubit example](iqp-compression/five_qubits.py) · [Cite](iqp-compression/cite.bib)

A compiler sees all the coefficients of an instantaneous quantum polynomial-time (IQP) circuit and stores one message. A decoder uses that message to draw fresh samples after the input is discarded. How short can the message be if the compiler can use arbitrary nonlinear transformations?

For $m$ qubits, uniform independent CCZ switches and fixed public lower-degree phases, the minimum fixed length at 1% mean total variation error satisfies

$$
\binom{m}{3}-O(m^{8/3}) \le k_{\min} \le \binom{m}{3}.
$$

The fraction of bits that must be retained tends to one. Even a finite gate library with arbitrary rewiring needs $\Omega(m^3/\log m)$ instructions when each gate acts on a bounded number of wires and there are polynomially many wires. These bounds concern the compiled description. A sampler with fresh access to the input on every draw is a separate problem.

## [Sharp Classical Query Bounds for Sampling from Random Cubic IQP Circuits](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/)

**[Read the paper](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/IQP_Sampling.pdf)** · [Lean 4 and verification scope](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/Lean/) · [Theorem index](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/Lean/theorems.tsv)

How many individual coefficients can a randomized sampler leave unread on every run? The paper gives a sharp two-term threshold at 1% mean error. Its fixed linear-sketch result gives a tighter remainder in that restricted model.

| If you are looking for… | Start here |
| --- | --- |
| Nonlinear encodings, reusable classical sketches, rate–distortion bounds | [Compression theorem](iqp-compression/) |
| Metric entropy and circuit-size lower bounds | [Corollaries 2 and 3, page 2](iqp-compression/iqp-compression.pdf#page=2) |
| Adaptive versus nonadaptive classical query complexity | [One-shot sampling](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/) |
| Fixed linear sketches, parity queries or alternating layers | [Query paper, Theorem 3 and Appendix H](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/IQP_Sampling.pdf) |
| Formal proofs in Lean and Mathlib | [Compression audit](iqp-compression/lean/verification.txt) · [Query proof guide](Sharp%20Classical%20Query%20Bounds%20for%20Sampling%20from%20Random%20Cubic%20IQP%20Circuits/Lean/) |

Both papers are research manuscripts. The verification guides identify the results covered by each formalization.
