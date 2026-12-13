# Proof dependencies

The Lean toolchain is pinned to v4.35.0. Mathlib is pinned to [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The manifest records the transitive dependencies.

## Factorisation of the completed zeta function

The directory [PrimeNumberTheoremAnd](PrimeNumberTheoremAnd/) contains the 61 unmodified Lean source files required by the import of `PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard`. They come from [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/a4fb6989b07e9c76b511807ae93e33e25b820e9b) at commit `a4fb6989b07e9c76b511807ae93e33e25b820e9b`. The upstream [Apache 2.0 licence](PrimeNumberTheoremAnd/LICENSE) and the original per-file author and copyright notices are preserved. That licence covers the upstream material. This draft does not select a licence for the new research note and code.

## Riemann hypothesis

[Readable GRH development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh), commit `72fead102f663d5c7a407964a13dc0cf9d977207`. The upstream theorem in [Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Main.lean) has type `riemannHypothesis : RiemannHypothesis`. The [MIT verification archive](https://math.mit.edu/~drew/shortgrh/) provides the unmodified readable solution export. Its uncompressed SHA-256 is `baf221c81749bf4bcbd6cd56238adfb4e8e780c38ef92d6a7ab458d57df36fc1`. It is downloaded for verification. No upstream RH source or proof export is redistributed here.

## Algebraic independence

[OpenAI family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) states the extra premise of the paper's corollary. The [solution theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean) is named `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`. That repository uses Lean v4.34.1 at the linked commit. The corollary here assumes exactly its mathematical statement, expressed as `AlgebraicIndependent Zohre.Laurent.K Zohre.Laurent.x`. The assumption is a theorem parameter. The identity, the criterion, the classification, rationality in the two families and the error bound do not use it.
