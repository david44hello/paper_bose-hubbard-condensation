# Bose–Einstein Condensation Proved in the 3D Bose–Hubbard Model at Low Filling and Temperature for Every On-Site Repulsion

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v5  
**Permanent record:** https://mathpreprints.org/RVGWO.LOBMB  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25550277  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25382748  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04104

[Read the paper](paper/bose_hubbard_condensation_v5.pdf) · [LaTeX source](paper/bose_hubbard_condensation_v5.tex)

## Abstract

The Bose–Hubbard model is the basic lattice model of interacting bosons, and in three dimensions it is expected to be Bose-condensed at low filling and low temperature for every strength of the on-site repulsion. At positive temperature, condensation had been proved for hard-core bosons at half filling, where reflection positivity applies through the spin-½ XY model, and, in the grand-canonical ensemble, for weak on-site repulsion at small non-negative chemical potential. We prove Bose–Einstein condensation for the Bose–Hubbard model on ℤ³ with any fixed on-site repulsion U ∈ (0, ∞], hard-core bosons included, at every sufficiently small filling ρ and every temperature 0 ≤ T ≤ ρ/log(1/ρ), with constants uniform for U above any positive lower bound: in the canonical Gibbs state on periodic boxes, the zero-momentum mode carries a fraction of the particles that is bounded below uniformly in the volume and in the filling, and the one-particle density matrix averaged over any two distinct cells of a cubic grid of mesh of order ρ^{−1/2} is at least a constant times ρ, at every separation (off-diagonal long-range order). The zero-mode bound also holds at a fixed small chemical potential, in a corresponding window of positive temperatures, and for hard-core bosons it gives transverse long-range order of the spin-½ XY model in a longitudinal field near saturation, without any assumption on the equivalence of ensembles. The proof transfers a route-averaged comparison of Feynman–Kac path measures, recently developed for the continuum gas, to continuous-time lattice random walks; the new inputs are local estimates and a survival bound for a single bridge against all other particles, uniform for U above any positive lower bound, which replace the uses of Jensen's inequality in the continuum argument by a normalized particle insertion, deterministic packing bounds and monotone survival products. We also show that in two dimensions this second-moment argument, with a fixed positive cost per route encounter, cannot give a bound uniform in the volume.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bose-hubbard-condensation/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 8 of 12 checked statements are proved unconditionally (Remark 2.1 on the planar grid and on square tori, the identification with the XY model in Corollary C for side length at least 3, and steps of the proofs of Theorem A and Corollary 8.1), and 4 (the passage to hard core and to zero temperature in Theorems A and A', and the deduction of Corollary C from Theorem A) are proved from the case of Theorem A' with finite repulsion and positive temperature, which this paper proves by hand in Sections 4 and 5, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and A', Corollaries C and 8.1, and the lemmas and propositions of Sections 4 and 5 are not formalized as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (39 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:08:01 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:08:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
