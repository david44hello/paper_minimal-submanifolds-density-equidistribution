# Cryptographic Timestamp Proof — paper_minimal-submanifolds-density-equidistribution (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_minimal-submanifolds-density-equidistribution (v2)`
- **Proof Package Generated:** `2026-12-26 10:10:36 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fe0ef3f5bb539b80539e883bd7be9341fb6804eb5ab75120ad563248ea560bf6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 10:10:29 UTC** (signed by DigiCert, serial `0x35734AD8B15CDAF9C440E18ACEB69F9B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 10:10 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `minimal_submanifolds_density_equidistribution_v2.pdf` | 563,373 | `38f2069403a251c13e4c0b7fe08d0d2975351831afe85dff394971eca093a04b` |
| `minimal_submanifolds_density_equidistribution_v2.tex` | 71,047 | `1d51e5073d3f5e9cae91a7a173e478a355cc1762151951b4b562f3357108176f` |
| `minimal_submanifolds_density_equidistribution_v2_source.zip` | 23,990 | `d31294a4ff34daf70d4039ca6519bc183d5cecfcf69a3a47e15048b2d4f64994` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fe0ef3f5bb539b80539e883bd7be9341fb6804eb5ab75120ad563248ea560bf6`) at **`2026-12-26 10:10:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `minimal_submanifolds_density_equidistribution_v2.pdf.tsr` certifies `minimal_submanifolds_density_equidistribution_v2.pdf` (SHA-256 `38f2069403a251c13e4c0b7fe08d0d2975351831afe85dff394971eca093a04b`) at **`2026-12-26 10:10:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fe0ef3f5bb539b80539e883bd7be9341fb6804eb5ab75120ad563248ea560bf6`) — **Pending Bitcoin confirmation — submitted 2026-12-26 10:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `minimal_submanifolds_density_equidistribution_v2.pdf.ots` certifies `minimal_submanifolds_density_equidistribution_v2.pdf` (SHA-256 `38f2069403a251c13e4c0b7fe08d0d2975351831afe85dff394971eca093a04b`) — **Pending Bitcoin confirmation — submitted 2026-12-26 10:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25652973
- **GitHub:** https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25652973`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_minimal-submanifolds-density-equidistribution (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `minimal_submanifolds_density_equidistribution_v2.pdf` and `minimal_submanifolds_density_equidistribution_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
