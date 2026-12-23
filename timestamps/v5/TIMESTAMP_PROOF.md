# Cryptographic Timestamp Proof — paper_bose-hubbard-condensation (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bose-hubbard-condensation (v5)`
- **Proof Package Generated:** `2026-12-23 03:08:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ead31ba0109a02e32c601667fe71ec8603a5d67dc1a5e10daa59e755994365c3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:08:34 UTC** (signed by DigiCert, serial `0x8FFC45EBBCB0892555D1E40FCCE1D436`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:08 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bose_hubbard_condensation_v5_frozen.pdf` | 551,628 | `ac4eba4ce86d51a8cb05f02e811755bfe3468db646c2d52483d7fb6cf5e7115a` |
| `bose_hubbard_condensation_v5.tex` | 102,329 | `f906dc0fa6d82635d4c97ff9df1cd241b8833047521cbbcf9749882bb009c68e` |
| `bose_hubbard_condensation_v5_source.zip` | 37,087 | `5dc59dba832cc0603519100ac993f59b782c0aac4f049dae5f82ea810df343a4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ead31ba0109a02e32c601667fe71ec8603a5d67dc1a5e10daa59e755994365c3`) at **`2026-12-23 03:08:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bose_hubbard_condensation_v5_frozen.pdf.tsr` certifies `bose_hubbard_condensation_v5_frozen.pdf` (SHA-256 `ac4eba4ce86d51a8cb05f02e811755bfe3468db646c2d52483d7fb6cf5e7115a`) at **`2026-12-23 03:08:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ead31ba0109a02e32c601667fe71ec8603a5d67dc1a5e10daa59e755994365c3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bose_hubbard_condensation_v5_frozen.pdf.ots` certifies `bose_hubbard_condensation_v5_frozen.pdf` (SHA-256 `ac4eba4ce86d51a8cb05f02e811755bfe3468db646c2d52483d7fb6cf5e7115a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550277
- **GitHub:** https://github.com/david44hello/paper_bose-hubbard-condensation/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550277`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bose-hubbard-condensation/tree/v5`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bose-hubbard-condensation`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bose_hubbard_condensation_v5_frozen.pdf` and `bose_hubbard_condensation_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
