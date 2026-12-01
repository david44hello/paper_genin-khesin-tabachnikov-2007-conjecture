# The Genin–Khesin–Tabachnikov (2007) conjecture is true: formalization in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture).

All 34 formalized declarations in `GKT.Paper` are proved unconditionally in Lean 4 from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms and zero external hypotheses:

- **Theorem 1.1 (`thm_1_1`):** every `C^5` strictly convex closed planar curve (with no a priori positive-curvature or central-symmetry assumption) whose conjugate parallel-chord involutions commute (`F_{u, v(u)}² = id` for every direction `u`) is an ellipse.
- **Corollary 1.2 (`cor_1_2`, `cor_1_2_smooth`):** every `C^5` (in particular, smooth) strictly convex closed planar curve for which every two-step parallel-chord map `F_{u,v}` is topologically (in particular, smoothly) conjugate to a circle rotation is an ellipse.
- **Corollaries 1.3(a)–(b) (`cor_1_3_a`, `cor_1_3_b`):** single-line projective pencil involution rigidity (forcing a projective conic) and 4-periodic Lorentz null-billiard rigidity (forcing an ellipse).
- All supporting results, coverage links, and non-vacuity witnesses: automatic positive curvature and support-function regularity under commuting conjugate involutions (Lemma 2.1), local `C^5` Taylor invariants and global `X³`-ODE (Lemmas 3.1–3.3), Radon symmetrization and Blaschke duality (Proposition 4.1(a)–(c)), `GL_+(2, ℝ)`-covariance and the global conservation law (Lemma 5.1, Proposition 5.2), global homothety normalization, real-analytic potential `Ṽ`, global energy integral, Radon invariance of `H(f)`, slope-gap contradiction, and ellipse closure (Propositions 6.1–6.2), all 14 running-text, proof-step, and caption claims, and 3 non-vacuity witnesses (including the unit circle satisfying the full hypotheses of Theorem 1.1 and Corollaries 1.2, 1.3(a), and 1.3(b), and the `C^5` superellipse `x^6 + y^6 = 1` with vanishing curvature at `(1, 0)` that fails conjugate commutativity and is not an ellipse).

The [reading guide](WHAT_TO_READ.md) lists each declaration, its proof file, any proof-method differences, and how the library was checked.

## How to verify

Install Git, Python 3, ripgrep (`rg`), and [elan](https://github.com/leanprover/elan). From the `lean/` directory, fetch prebuilt Mathlib artifacts once with `lake exe cache get` (if not already present) and run:

```sh
./scripts/check.sh
```

The command builds the project, runs the source-policy scan, and regenerates the axiom audit directly from Lean. Its last line is:

```text
PASS: project builds; source policy passes; all declarations proved from standard axioms alone.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
