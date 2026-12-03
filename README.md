# Exact Lasserre Barriers and Seven-Hierarchy Separations for Binary Polytopes (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.13`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the Zenodo/Hexagon links below).

## Papers

- **Focused paper (v2.11, December 2, 2026):**
  - Hexagon: https://hexagonmath.org/2612.00144
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24717371 (v2.11: https://doi.org/10.5281/zenodo.24752296)
- **Expanded companion (v2.11, December 2, 2026):**
  - Hexagon: https://hexagonmath.org/2612.00145
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24717367 (v2.11: https://doi.org/10.5281/zenodo.24752295)

Version 2.11 is a presentation, abstract, and figure overhaul of v2.00 with zero theorem-statement changes; the verified Lean 4 proof tree remains byte-identical to immutable tag `v2.12`.

## Contents

- [lean/](lean/) — Lean 4.35.0 formalization of all 25 declarations covering Section 2.1, Lemma 2.1, and Theorems 2.2, 3.1, and 3.2 from Lean's three standard axioms alone, together with the Palomar Registry metadata (`formalization.yaml`), standalone 14-target challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator configuration (`comparator.json`). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — Independent 25-target statement challenge and configuration for checking the Lean proofs with `lake comparator`.

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
