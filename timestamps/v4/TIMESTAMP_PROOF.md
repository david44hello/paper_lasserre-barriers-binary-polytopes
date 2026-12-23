# Cryptographic Timestamp Proof — paper_lasserre-barriers-binary-polytopes (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_lasserre-barriers-binary-polytopes (v4)`
- **Proof Package Generated:** `2026-12-23 04:23:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0817c4a767c343d922c1d6dd13459ced8d9f549f6c1aace580a4962cd2c1174c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:23:10 UTC** (signed by DigiCert, serial `0x150824E363820D2D7EA6099C213BCF3C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:23 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_frozen.pdf` | 649,640 | `62edf6cc63d5f2c7ac3b5d6a4977cd0bbd2b0f0ba55167fa0ba6e6676f68adc6` |
| `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4.tex` | 6,961 | `96f85891bc40bdb1b07a3a4a33561658c520b4be4de94c094d9ac829dc62328c` |
| `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_source.zip` | 34,514 | `5aa6a9fd3918d50f4d5bfb7fec49f18e367f7f23368b4119ed36b2274c0c4135` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0817c4a767c343d922c1d6dd13459ced8d9f549f6c1aace580a4962cd2c1174c`) at **`2026-12-23 04:23:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_frozen.pdf.tsr` certifies `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_frozen.pdf` (SHA-256 `62edf6cc63d5f2c7ac3b5d6a4977cd0bbd2b0f0ba55167fa0ba6e6676f68adc6`) at **`2026-12-23 04:23:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0817c4a767c343d922c1d6dd13459ced8d9f549f6c1aace580a4962cd2c1174c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_frozen.pdf.ots` certifies `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_frozen.pdf` (SHA-256 `62edf6cc63d5f2c7ac3b5d6a4977cd0bbd2b0f0ba55167fa0ba6e6676f68adc6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:23 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551590
- **GitHub:** https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551590`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_frozen.pdf` and `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
