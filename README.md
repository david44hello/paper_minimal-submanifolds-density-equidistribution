# Density and equidistribution of minimal submanifolds in every codimension for almost every metric

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/TKFXK.JZDLQ](https://mathpreprints.org/TKFXK.JZDLQ)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25530726](https://doi.org/10.5281/zenodo.25530726) (all versions: [https://doi.org/10.5281/zenodo.25530725](https://doi.org/10.5281/zenodo.25530725))
**GitHub (v1):** [https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/tree/v1](https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/tree/v1)

## Abstract

Almgren proved in 1965 that every closed Riemannian n-manifold contains a minimal submanifold of each dimension 1 <= m <= n-1, possibly with singularities. We prove that for almost every metric on a closed connected manifold, in the sense of prevalence, there are infinitely many in every dimension m, that they are dense, and that a sequence of them, counted with multiplicity, becomes equidistributed on average. Here a minimal submanifold is the support of a stationary integral varifold. For hypersurfaces and generic metrics this was known for 3 <= n <= 7 by work of Irie, Marques and Neves and of Marques, Neves and Song, and density for n = 8 by work of Li and Wang. Our theorem covers hypersurfaces in all dimensions n >= 3, with singular sets of dimension at most n - 8, and all higher codimensions. The equidistributed varifolds realize the min-max widths. The theorem also has a local form: if a path of metrics changes only inside an open set U, then for almost every parameter at which the total volume has nonzero derivative there are minimal submanifolds of every dimension that meet U. Earlier proofs use that minimal hypersurfaces are nondegenerate for generic metrics, and nothing of this kind is known for singular minimal submanifolds in general. We use instead an envelope theorem, which expresses the derivative of a width along a smooth path of metrics as an average over varifolds that realize it, and the Weyl law for the volume spectrum in every codimension, recently proved by Wu.

## Contents

- `paper/minimal_submanifolds_density_equidistribution_v1.pdf`: compiled PDF (`16` pages, v1).
- `paper/minimal_submanifolds_density_equidistribution.tex`: standalone LaTeX source (self-contained bibliography, no external figures).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps) committed immediately upon publication.
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode minimal_submanifolds_density_equidistribution.tex
pdflatex -interaction=nonstopmode minimal_submanifolds_density_equidistribution.tex
pdflatex -interaction=nonstopmode minimal_submanifolds_density_equidistribution.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 14:36:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.
