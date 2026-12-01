# The Genin–Khesin–Tabachnikov (2007) conjecture is true

Author: Dave Goel

## Papers (v2.00)

- **Focused paper (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01481
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684158 (version 2.00: https://doi.org/10.5281/zenodo.24728993)
- **Expanded companion (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01480
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684156 (version 2.00: https://doi.org/10.5281/zenodo.24728982)

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`gkt_short_v2.00.pdf`) and expanded companion (`gkt_expanded_v2.00.pdf`).
- `tex/short/` — public LaTeX source for the focused paper.
- `tex/expanded/` — public LaTeX source for the expanded companion.
- [lean/](lean/) — the Lean 4 formalization of *The Genin–Khesin–Tabachnikov (2007) conjecture is true* (pinned at tag [`v2.00`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.00/lean); 34/34 focused results proved from Lean's three standard axioms alone; the expanded companion's own extensions are outside Lean scope). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
