# Exact Lasserre Barriers and Seven-Hierarchy Separations for Binary Polytopes

Author: Dave Goel

## Papers

- **Focused paper (v2.11, December 2, 2026):**
  - Hexagon: https://hexagonmath.org/2612.00144
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24717371
- **Expanded companion (v2.11, December 2, 2026):**
  - Hexagon: https://hexagonmath.org/2612.00145
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24717367

Version 2.11 is a presentation, abstract, and figure overhaul of v2.00 with zero theorem-statement changes; the verified Lean 4 formalization remains at immutable tag [`v2.00`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v2.00/lean).

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_Exact_Lasserre_Barriers_Seven_Hierarchy.pdf`, v2.11, 16 pages) and expanded companion (`Goel_Exact_Lasserre_Barriers_Seven_Hierarchy_Expanded.pdf`, v2.11, 35 pages).
- `tex/short/` — public LaTeX source for the focused paper (v2.11).
- `tex/expanded/` — public LaTeX source for the expanded companion (v2.11).
- [lean/](lean/) (pinned at immutable tag [`v2.00`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes/tree/v2.00/lean)) — Lean 4 formalization of all 25 declarations covering Section 2.1, Lemma 2.1, and Theorems 2.2, 3.1, and 3.2 from Lean's three standard axioms alone. Its README says what is proved and how to verify it.
- [comparator/](comparator/) — Independent statement challenge and configuration for checking the Lean proofs with `lake comparator`.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
