# Cryptographic Timestamp Proof — paper_lasserre-barriers-binary-polytopes (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_lasserre-barriers-binary-polytopes (expanded-v3)`
- **Proof Package Generated:** `2026-12-23 15:28:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a465df47aa25bd21e3ab7a7e90111b96902d826fe98d7d2323c487e03585cfbf`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:28:06 UTC** (signed by DigiCert, serial `0x355E905EDA94EC19B81BCF4ECBA872B2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:28 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3.pdf` | 934,249 | `5802711e4602f59dadde36cebbb744e480b02d1a14158c73ef6806a83b69e55f` |
| `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3_source.zip` | 68,513 | `d243c3e066a282fea5834b93581f5196b575e84bacbdc990a9e5cc69930eae1c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a465df47aa25bd21e3ab7a7e90111b96902d826fe98d7d2323c487e03585cfbf`) at **`2026-12-23 15:28:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3.pdf.tsr` certifies `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3.pdf` (SHA-256 `5802711e4602f59dadde36cebbb744e480b02d1a14158c73ef6806a83b69e55f`) at **`2026-12-23 15:28:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a465df47aa25bd21e3ab7a7e90111b96902d826fe98d7d2323c487e03585cfbf`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3.pdf.ots` certifies `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3.pdf` (SHA-256 `5802711e4602f59dadde36cebbb744e480b02d1a14158c73ef6806a83b69e55f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3.pdf` and `Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
