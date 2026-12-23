# Sharp Classical Query Bounds for Sampling from Random Cubic IQP Circuits

**Kaixin Huang** · December 22, 2026

[Paper (PDF)](IQP_Sampling.pdf) · [Lean 4 proofs and reproduction instructions](Lean/) · [Theorem index](Lean/theorems.tsv)

**Companion result** · [Classical Incompressibility of Random Cubic IQP Output Distributions](../iqp-compression/) allows arbitrary nonlinear preprocessing and asks how many bits a reusable sampler must store. The present paper measures queries for one sample. [Compare both results](../README.md).

How many input coefficients can a classical sampler leave unread on every run while producing one sample from a random cubic IQP circuit? At 1% mean total variation error, the optimal saving for a single layer is

$$
d_{0.01}(m) = \frac{h^3}{6} + \frac{h^2 \log_2 h}{2} + O(h^2), \qquad h = \log_2 \ln m.
$$

Here $m$ is the number of qubits. A randomized sampler that fixes its query list before seeing the input achieves the same two terms as an adaptive sampler. Computation after reading the coefficients is unrestricted.

## Formal verification

The accompanying Lean project verifies selected results, including the sharp threshold in Theorem 1, Eq. (5), and the error limits on either side of the first transition. Start with [the adaptive bound](Lean/GeometricPriceLean/IQPSharp.lean), [the nonadaptive construction](Lean/GeometricPriceLean/IQPNonadaptive.lean), or [the first plateau](Lean/GeometricPriceLean/IQPPlateauResult.lean). The [verification guide](Lean/README.md) describes the scope of the proofs and the remaining gaps.

The author credit and AI-use disclosure appear on the final page of the paper.
