# Cryptographic Timestamp Proof — paper_minimal-submanifolds-density-equidistribution (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_minimal-submanifolds-density-equidistribution (v1)`
- **Proof Package Generated:** `2026-12-22 14:36:55 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8371a6ec23fe411e735b18988e472afc7883ab657ed2821bac89176cb417de4e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 14:36:49 UTC** (signed by DigiCert, serial `0x5E20823F8C64B9899BF938E4F8DA0103`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 14:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `minimal_submanifolds_density_equidistribution_v1.pdf` | 558,170 | `f86b84a6cb1b78aef60d40476e442b945ff5989637bd36b86a681f96dc32bf48` |
| `minimal_submanifolds_density_equidistribution.tex` | 70,628 | `e80a4a13d3c308d69242494b2c823a48dd65e26e8fb9acf414f31da7c3af7a24` |
| `minimal_submanifolds_density_equidistribution_v1_source.zip` | 23,903 | `4de1a5e518e9d3cc621241c2ca5ab0f14baa726345d88e9da456f10f466dc058` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8371a6ec23fe411e735b18988e472afc7883ab657ed2821bac89176cb417de4e`) at **`2026-12-22 14:36:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `minimal_submanifolds_density_equidistribution_v1.pdf.tsr` certifies `minimal_submanifolds_density_equidistribution_v1.pdf` (SHA-256 `f86b84a6cb1b78aef60d40476e442b945ff5989637bd36b86a681f96dc32bf48`) at **`2026-12-22 14:36:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8371a6ec23fe411e735b18988e472afc7883ab657ed2821bac89176cb417de4e`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `minimal_submanifolds_density_equidistribution_v1.pdf.ots` certifies `minimal_submanifolds_density_equidistribution_v1.pdf` (SHA-256 `f86b84a6cb1b78aef60d40476e442b945ff5989637bd36b86a681f96dc32bf48`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25530726
- **GitHub:** https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25530726`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_minimal-submanifolds-density-equidistribution`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_minimal-submanifolds-density-equidistribution (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `minimal_submanifolds_density_equidistribution_v1.pdf` and `minimal_submanifolds_density_equidistribution_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
