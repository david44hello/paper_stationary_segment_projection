# Two Extra Generators Let Zonotopes Beat Stationary-Segment Projections in Normalized Covariance Determinant Linearly with Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/NBVRK.RJQBH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25690862  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25690861

## Abstract

For an $n$-dimensional convex body $K$ write $`\mathcal{I}(K)=12^n\det\operatorname{Cov}(U_K)/|K|^2`$, where $`U_K`$ is the uniform law. Suppose $K$ is origin-symmetric and stationary for $`\mathcal{I}`$ under changes of the length of a segment summand. Compare $`\mathcal{I}(K)`$ to $`\mathcal{I}(B)`$ for the quotient $B$ along the segment. We determine the order of the infimum of volume fractions remaining after segment deletion for which a nonprism can satisfy $`\mathcal{I}(K)\ge\mathcal{I}(B)`$. It is $`n^{-1/2}`$, with asymptotic lower and upper constants $2.064$ and $4.38$. A perturbed cube gives strict reversal even at a strict global maximum over the segment length. The supremum of the ratio $`\mathcal{I}(K)/\mathcal{I}(B)`$ has order $n$. Zonotopes with only two more generators than the dimension already achieve this order, and one extra generator cannot give strict reversal at a stationary length of a generator. We also give a covariance derivative estimate for symmetric sections that retains the variance of a quadratic form within the section.

## Contents

- `paper/stationary_segment_projection_v1.pdf`: the paper (v1, 12 pages).
- `paper/stationary_segment_projection_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of the paper's main theorems (see [lean/README.md](lean/README.md) for the statement table and verification instructions).
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_stationary_segment_projection/tree/main/lean (checked with lake comparator and nanoda). All 6 main theorems of version 1 of the paper (Proposition 6.1 unconditionally, and Theorems 1.1–1.2 and Propositions 2.1, 3.1, and 5.1 conditionally given two explicit published theorem hypotheses not proved in this repository: quadratic-form variance bound `Inputs.QuadraticVariance` (doi:10.5281/zenodo.25677927) and codimension-one projection volume bound `Inputs.ProjectionVolume` (doi:10.5281/zenodo.25681778); using only Lean's three standard axioms, with no custom axioms, computer checks, or own steps assumed) are formalized in `lean/`. See [`lean/README.md`](lean/README.md) for the statement table, explicit published inputs, and verification commands.

## License

- The paper (`paper/`) and new Lean 4 formalization files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Adapted third-party Lean files listed in [`lean/NOTICE`](lean/NOTICE) (`lean/Segments/Ext/PaperLib/` and `lean/Segments/Ext/TauCeti/`) retain their upstream Apache License 2.0 notices (license copies in `lean/licenses/`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 15:55:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981867** (`2026-12-27 16:12:26 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](timestamps/lean_v1/SHA256SUMS.txt) (163 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 03:09:11 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
