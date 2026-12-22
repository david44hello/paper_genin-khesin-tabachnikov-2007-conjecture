# The Genin–Khesin–Tabachnikov (2007) conjecture is true

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v4):**
  - PDF: [paper/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf](paper/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf) (`14 pages`)
  - LaTeX source: [tex/short/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.tex](tex/short/Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.tex)
  - Hexagon: https://hexagonmath.org/2611.01481
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684158
  - Zenodo (v4): https://doi.org/10.5281/zenodo.25532765
  - Permanent record: https://mathpreprints.org/KJHBI.JQUPK
  - Cryptographic timestamp proofs: [timestamps](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/main/timestamps)
- **Expanded version (v3):**
  - Hexagon: https://hexagonmath.org/2611.01480
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24684156
  - Zenodo (v3): https://doi.org/10.5281/zenodo.25542631
  - Permanent record: https://mathpreprints.org/GQFWT.ZKNPN
- **Palomar registry (formalization):**
  - https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000030&version=1 (anchored at tag [`v2.02`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.02/lean), covering 7 targets: Theorem 1.1, both forms of Corollary 1.2, both parts of Corollary 1.3, and two unit-circle witnesses)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000030` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000030&version=1 registers 7 selected statements, for Theorem 1.1, Corollaries 1.2 and 1.3, and the unit circle as an example, on tag https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.02/lean ). All 34 checked statements (Theorem 1.1, Corollaries 1.2 and 1.3, all numbered lemmas and propositions, three statements on two example curves, and 14 statements from the text) are proved unconditionally using only Lean's three standard axioms.

## What is in this repository

- `paper/` — frozen PDF of the focused paper (`Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf`, v4, 14 pages).
- `tex/short/` — public LaTeX source for the focused paper (v4).
- `paper/expanded/` — Expanded version (v3, 25 pages): `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf` and its LaTeX source `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.tex`. The Lean statements are in the focused paper. What this version adds is not covered.
- [lean/](lean/) — the Lean 4 formalization of *The Genin–Khesin–Tabachnikov (2007) conjecture is true* (pinned at tag [`v2.00`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v2.00/lean); 34/34 focused results proved from Lean's three standard axioms alone; the expanded companion's own extensions are outside Lean scope). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/blob/main/timestamps/v3/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:40:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:43:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
