# Lean 4 verification of the IQP compression theorem

Start at [Publication.price_tv](NL/Publication.lean#L144). The probability law, input coordinates and public phase are defined in the [same file](NL/Publication.lean). All names below use the namespace `GP.Nonlinear`.

## Rebuild and audit

Install elan and Git. In this directory use Python 3.10 or newer and run

```sh
lake update
lake exe cache get
lake env python3 recheck.py
```

The project pins Lean 4.19.0 and Mathlib v4.19.0. The first two commands need network access unless dependencies are already cached. For a conventional Lake build one can also run `lake build NL` followed by `lake env lean Audit.lean`.

The [checker](recheck.py) compiles every project module with warnings as errors into a new temporary directory before running [Audit.lean](Audit.lean). Use `JOBS=1` for a lower-memory run. It requires all 46 proof modules and checks the transitive axiom dependencies of every theorem declared in the imported project modules, including generated declarations. The only allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The [recorded run](verification.txt) rebuilt the project against a locally cached Mathlib release and checked 803 theorem declarations. It used the same checker with the compiler and cached dependencies on the search path. The count includes compiler-generated declarations. The transcript records the main theorem types, the individual axiom reports and the combined check.

## What is proved

| Paper | Declaration or source | Statement |
| --- | --- | --- |
| Eq. (3) | [pmf_normalized](NL/Publication.lean) | The squared Walsh sum is a probability law on measured binary words. |
| Theorem 1 | [price_tv](NL/Publication.lean#L144) | Unrestricted fixed-length encoding at 10% mean half-L1 loss. The cubed gap uses natural subtraction, truncated at zero. |
| Leading rate | [price_rate](NL/Publication.lean#L183) | Every target fraction A/(A+1) holds past an explicit size. |
| Corollary 2 | [price_net and price_cover](NL/Publication.lean#L219) | Finite covers of the fitted laws or an arbitrary model family, including infinite parameter sets. |
| Corollary 3 | [price_program](NL/Publication.lean#L171) | A program of g instructions from at most 2^w choices has the same bound on wg. |
| Randomized messages | [price_randomized](NL/Publication.lean#L159) | Distance is averaged over the stored message. |
| Variable lengths | [price_variable](NL/Publication.lean#L195) | A linear lower bound on expected length without a prefix condition. |
| Five qubits | [packing_ten_bits](NL/Packing.lean#L64) | Given 708 separated representatives among 1,024 inputs, nine bits cannot achieve 1% mean error. |

The [enumeration](../five_qubits.py) checks the finite example's hypotheses in Python. The proof of Theorem 1 uses **no enumeration**. The quantum circuit interpretation of the Walsh formula and the continuous-unitary discretization are given mathematically in the [paper](../iqp-compression.pdf). The latter applies the formal finite covering result. These physical interpretations are outside the Lean development.

## Conditional improvement

The file [NL/SquareRoot.lean](NL/SquareRoot.lean) imports the main proof and adds a separate statement in the namespace `GP.Nonlinear.SquareRoot`. Its theorem `price_tv` proves
$$
(\max\{\binom m3-k,0\})^2\le(4\cdot10^{20})^2m^5
$$
for $m=n+2p\ge2048$, $n\ge18$, $p\ge1$, $p^2\le(10^{11}+2)^2m$, mean half-L1 loss at most 10%, and **the additional hypothesis `Coverage b`**. This statement uses the internal split wire type. The extra assumption is explicit in the audit transcript.

`Coverage` requires a set of density at least 99%. Each retained input admits a family of correction matrices indexed by $p$ bits with zero correction at zero. For every input with the same side information and every direction whose derivative rank remains at least $10^9p$ after every correction, at most $1/100000$ of the offsets can have both a masked second moment at most $10^{10}$ and a positive mean above $1/256$. The [supplement](../iqp-square-root.pdf) proposes this estimate in Lemma 5 using the span of the core polar matrices. The proof of that event is the remaining formalization task.

A theorem with a named hypothesis can pass the axiom audit even when the hypothesis has no proof. The unconditional `Publication.price_tv` is independent of `SquareRoot.lean`. The [core transcript](core-verification.txt) records the build without that module. The [combined transcript](verification.txt) includes the conditional reduction. The full gate synthesis and the finite-batch result are mathematical proofs in the manuscript.

## Proof map

| Argument | Entry points |
| --- | --- |
| Relabel arbitrary wires, including their triples | [Publication](NL/Publication.lean) |
| Assemble the theorem and discharge all size conditions | [Main](NL/Main.lean), [Parameters](NL/Parameters.lean), [Extensions](NL/Extensions.lean) |
| Count tensor slices in each message class | [Price](NL/Price.lean), [ListBound](NL/ListBound.lean), [Polar](NL/Polar.lean), [VariableLength](NL/VariableLength.lean) |
| Convert mean TV loss into spectral overlap | [Score](NL/Score.lean), [SpectralWalsh](NL/SpectralWalsh.lean), [Encoder](NL/Encoder.lean) |
| Appendix A. Four- and six-column moments and alternating forms | [CubicMoments](NL/CubicMoments.lean), [SpectralBounds](NL/SpectralBounds.lean) |
| Appendix B. Freeze the derivative records and amplify offsets | [Guess](NL/Guess.lean), [Weight](NL/Weight.lean), [Uniform](NL/Uniform.lean), [Amplify](NL/Amplify.lean), [Coverage](NL/Coverage.lean) |
| Appendix C. Average over quadratic masks and row spaces | [Offset](NL/Offset.lean), [Contain](NL/Contain.lean), [Moment](NL/Moment.lean) |
| Appendix D. Cancel all high-rank pairs simultaneously | [BlockCases](NL/BlockCases.lean), [BlockTail](NL/BlockTail.lean), [BlockCancel](NL/BlockCancel.lean), [BlockUniform](NL/BlockUniform.lean) |

The two ingredients used by [Main](NL/Main.lean) to prove the uniform event are `offsets_good` and `drawCore_coverage`. They are proved internally. Neither appears as a hypothesis in `Publication.price_tv`.
