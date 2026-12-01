# The Genin–Khesin–Tabachnikov (2007) conjecture is true

Author: Dave Goel

## Papers (Zenodo)

- Short paper (v1.03): https://doi.org/10.5281/zenodo.24684158
- Expanded version (v1.04): https://doi.org/10.5281/zenodo.24684156

## What is in this repository

- `paper/` — frozen PDFs of the short paper (`gkt_short_v1.03.pdf`) and expanded version (`gkt_expanded_v1.04.pdf`).
- `tex/short/` — public LaTeX source for the short paper.
- `tex/expanded/` — public LaTeX source for the expanded version.
- [lean/](lean/) - the Lean 4 formalization of *The Genin–Khesin–Tabachnikov (2007) conjecture is true*. Its README says what is proved and how to verify it.
- [comparator/](comparator/) - the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
