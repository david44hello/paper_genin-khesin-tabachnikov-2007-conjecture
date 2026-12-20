# The Genin–Khesin–Tabachnikov (2007) conjecture is true

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v3, December 20, 2026):**
  - PDF: [paper/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v3.pdf](paper/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v3.pdf) (`14 pages`)
  - LaTeX source: [tex/short/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v3.tex](tex/short/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v3.tex)
  - Hexagon: https://hexagonmath.org/2611.01481
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684158
  - Zenodo (v3): https://doi.org/10.5281/zenodo.25457734
  - Cryptographic timestamp proofs: [timestamps](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/main/timestamps)
- **Expanded companion (v2.11, December 4, 2026):**
  - Hexagon: https://hexagonmath.org/2611.01480
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684156
- **Palomar registry (formalization):**
  - https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000030&version=1 (anchored at tag [`v2.02`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.02/lean), covering 7 targets: Theorem 1.1, both forms of Corollary 1.2, both parts of Corollary 1.3, and two unit-circle witnesses)

Version v3 standardizes the front-page Lean verification wording and public chronology of the focused paper; the mathematics and Lean 4 formalization are unchanged. All 34 compared declarations are preserved at immutable tag [`v2.00`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.00/lean).

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v3.pdf`, v3, 14 pages) and expanded companion (`gkt_expanded_v2.11.pdf`, v2.11).
- `tex/short/` — public LaTeX source for the focused paper (v3).
- `tex/expanded/` — public LaTeX source for the expanded companion (v2.11).
- [lean/](lean/) — the Lean 4 formalization of *The Genin–Khesin–Tabachnikov (2007) conjecture is true* (pinned at tag [`v2.00`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.00/lean); 34/34 focused results proved from Lean's three standard axioms alone; the expanded companion's own extensions are outside Lean scope). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:40:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
