# Exact Lasserre Barriers and Seven-Hierarchy Separations for Binary Polytopes

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v3, December 20, 2026):**
  - PDF: [paper/Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v3.pdf](paper/Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v3.pdf) (`17 pages`)
  - LaTeX source: [tex/short/Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v3.tex](tex/short/Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v3.tex)
  - Hexagon: https://hexagonmath.org/2612.00144
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24717371
  - Zenodo (v3): https://doi.org/10.5281/zenodo.25457731
  - Cryptographic timestamp proofs: [timestamps](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/main/timestamps)
  - Palomar Registry (`PALOMAR-2026-12-03-000086`): https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000086&version=1 (registered from tag [`v2.14`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v2.14/lean), covering 14 selected targets of Lemma 2.1 and Theorems 2.2, 3.1, and 3.2)
- **Expanded companion (v2.12, December 5, 2026):**
  - Hexagon: https://hexagonmath.org/2612.00145
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24717367

Version v3 standardizes the front-page Lean verification wording and public chronology of the focused paper; the mathematics and Lean 4 formalization are unchanged. All 25 compared declarations are preserved at immutable tag [`v2.00`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v2.00/lean), and the 14-target Palomar registration is anchored at immutable tag [`v2.14`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v2.14/lean).

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_v3.pdf`, v3, 17 pages) and expanded companion (`Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded.pdf`, v2.12, 35 pages).
- `tex/short/` — public LaTeX source for the focused paper (v3).
- `tex/expanded/` — public LaTeX source for the expanded companion (v2.12).
- [lean/](lean/) — Lean 4 formalization of all 25 declarations covering Section 2.1, Lemma 2.1, and Theorems 2.2, 3.1, and 3.2 from Lean's three standard axioms alone. Its README says what is proved and how to verify it.
- [comparator/](comparator/) — Independent statement challenge and configuration for checking the Lean proofs with `lake comparator`.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## How to verify

To verify the full Lean 4 formalization, check out tag [`v2.00`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v2.00/lean) (or [`v2.14`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v2.14/lean) for the Palomar-registered snapshot) and follow `lean/README.md` (Lean 4 + `lake comparator` with `nanoda 0.4.32`).

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (38 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:40:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
