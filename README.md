# Density and equidistribution of minimal submanifolds in every codimension for almost every metric

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/TKFXK.JZDLQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25652973  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25530725

## Abstract

Almgren proved in 1965 that every closed Riemannian n-manifold contains a minimal submanifold of each dimension 1 <= m <= n-1, possibly with singularities. We prove that for almost every metric on a closed connected manifold, in the sense of prevalence, there are infinitely many in every dimension m, that they are dense, and that a sequence of them, counted with multiplicity, becomes equidistributed on average. Here a minimal submanifold is the support of a stationary integral varifold. For hypersurfaces and generic metrics this was known for 3 <= n <= 7 by work of Irie, Marques and Neves and of Marques, Neves and Song, and density for n = 8 by work of Li and Wang. Our theorem covers hypersurfaces in all dimensions n >= 3, with singular sets of dimension at most n - 8, and all higher codimensions. The equidistributed varifolds realize the min-max widths. The theorem also has a local form: if a path of metrics changes only inside an open set U, then for almost every parameter at which the total volume has nonzero derivative there are minimal submanifolds of every dimension that meet U. Earlier proofs use that minimal hypersurfaces are nondegenerate for generic metrics, and nothing of this kind is known for singular minimal submanifolds in general. We use instead an envelope theorem, which expresses the derivative of a width along a smooth path of metrics as an average over varifolds that realize it, and the Weyl law for the volume spectrum in every codimension, recently proved by Wu.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/tree/main/lean (see the [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md)). Lean 4 and `nanoda` 0.4.32 checked the 30 mapped declarations, and `lake comparator` checked 15 statements: six statements of results (Theorems 1.1, 1.4, 1.5, Corollary 1.3, and Theorem 1.6 in its local-path and constant-path forms, with the optimal hypersurface regularity of Theorem 1.2 for n ≥ 3 included in their conclusions) together with nine supporting lemmas used in the definitions. The library uses no custom axioms and no separate computer calculations taken on trust. Theorems 1.1, 1.2, 1.4, 1.5, 1.6 and Corollary 1.3 are conditional deductions from explicitly stated geometric and topological hypotheses, including cited theorems and preprints. For a closed connected smooth manifold M of dimension n ≥ 2 and each dimension 1 ≤ m ≤ n − 1, the statements fix a non-coboundary cocycle with positive first width and finite positive-index widths at every metric, with almost every metric (and conformal factor) meaning outside a shy Borel set. The explicit inputs are the chosen width generators and sweepout domain restriction, cell interpolation, Almgren extension, the flat homotopy threshold, Pitts tightening and varifold convergence, fixed-metric Allard compactness, rectifiability, stationary ball estimates, Federer cycle compactness, homotopy and coarea slicing, optimal regularity of locally mass-minimizing mod-two hypersurface cycles, local stable hypersurface compactness under smoothly varying metrics (allowing integer multiplicities), stable hypersurface regularity criteria, and—for Theorems 1.1, 1.4, 1.5 and Corollary 1.3—the Weyl law for the chosen family. Theorem 1.2’s standalone lemma reads optimal regularity for n ≥ 3 from membership in the admissible realizer set rather than mass equality alone. The cited results themselves, the external identification of the cycle definitions with classical integral currents modulo two (including lifting representatives and comparing flat distances), construction of the degree-one ball-collapse map and generator pullback identification, the external pushforward interpretation in Lemma 4.4, the external local perimeter interpretation, the auxiliary multiplicity-one comparison, and the alternative interpolation argument on an auxiliary sphere remain outside Lean.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_minimal-submanifolds-density-equidistribution/

## Contents

- `paper/minimal_submanifolds_density_equidistribution_v2.pdf`: the paper (v2, 16 pages).
- `paper/minimal_submanifolds_density_equidistribution_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 14:36:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 10:10:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981676** (`2026-12-26 10:21:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
