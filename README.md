# The Genin–Khesin–Tabachnikov (2007) conjecture is true (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.02`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the Zenodo/Hexagon links below).

## Papers (v2.00)

- **Focused paper (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01481
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684158 (version 2.00: https://doi.org/10.5281/zenodo.24728993)
- **Expanded companion (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01480
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684156 (version 2.00: https://doi.org/10.5281/zenodo.24728982)

## Contents

- [lean/](lean/) — the Lean 4 formalization of *The Genin–Khesin–Tabachnikov (2007) conjecture is true* (34/34 focused results proved from Lean's three standard axioms alone; the expanded companion's own extensions are outside Lean scope), plus the Palomar Registry metadata (`formalization.yaml`), challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator config (`comparator.json`). Start with [lean/README.md](lean/README.md).
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
