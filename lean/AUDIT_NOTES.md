# Audit notes and paper alignment

The [audit report](AUDIT.md) and [claims inventory](CLAIMS.json) track the 34 formal declarations in `GKT/Paper/Statements.lean` against the focused article *The Genin–Khesin–Tabachnikov (2007) conjecture is true* (`v2.00`, dated December 1, 2026).

## Paper text alignment

The formalization covers every mathematical claim proved in the focused article (`v2.00`, 13 pages, concept DOI `10.5281/zenodo.24684158`). The additional extensions in the expanded companion *Expanded Version of "The Genin–Khesin–Tabachnikov (2007) conjecture is true"* (`v2.00`, 25 pages, concept DOI `10.5281/zenodo.24684156`) — specifically Expanded Theorems 1.1–1.2 (`C^3 ∩ H^{7/2}` and `C^2 ∩ H^{5/2}` Sobolev regularity thresholds), Corollary 1.3 (Sobolev projective and Lorentz endpoints), Theorem 1.4 and Proposition 1.5 (quantitative stability and extremal lower bound), Theorems 1.6–1.9 (`C^0` regularity, `C^0` rigidity, and propagation of singularities), Corollary 1.10 (`d ≥ 3` ellipsoid rigidity), and their supporting Lemmas/Propositions 2.1–6.1 — are outside the scope of this formalization.

- **Focused edition `v2.00` PDF (*The Genin–Khesin–Tabachnikov (2007) conjecture is true*, 13 pp.):**
  - MD5: `aafd20ac2b7f9afbbca9c4004dd8fbae`
  - SHA-256: `09e4048f6ba0f0e942b327ea0468b8261c89eda4f110831d9f565f6bc1b360f0`
- **Focused edition `v2.00` TeX:**
  - MD5: `72c121137fb82d5f7106c2c19da95786`
  - SHA-256: `8dda22c81df4a5e4b0d2d2448f8dc1b307a381f4144d3f6646d49956180b1bed`
- **Expanded companion `v2.00` PDF (context only; extensions outside scope):**
  - MD5: `94caaf08f1d842687ac7ef37375b87c0`
  - SHA-256: `fbc8d95c5b5ac616f745ddd01ba2293f82e30854bc460423553ce210068e3eda`
- **Expanded companion `v2.00` TeX (context only; extensions outside scope):**
  - MD5: `7017f1f661b689db677919396b7d2fb3`
  - SHA-256: `fa5775d85ea130a50b37045ce0a9762236806bf28f7efc53be6564e98c4057e7`

## Scope summary

- **34 `PROVED` declarations:** every numbered result (Theorem 1.1, Corollary 1.2 and its smooth specialization, Corollaries 1.3(a)–(b), Lemma 2.1 parts 1–2, Lemmas 3.1–3.3, Proposition 4.1(a)–(c), Lemma 5.1, Proposition 5.2, Propositions 6.1–6.2), all 14 running-text, proof-step, and caption coverage claims (`C01`–`C14`), and all 3 non-vacuity witnesses (`witness_unit_circle`, `witness_unit_circle_hypotheses`, `witness_superellipse_zero_curvature`) are proved unconditionally in Lean 4 from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone.
- **0 custom axioms / 0 cited axioms / 0 open proof holes:** `scripts/cited_inputs.json` is empty, no `axiom` declaration exists anywhere in `GKT/`, and zero `sorry` placeholders remain in `lean/`.
- **Non-counted items:** prior literature summaries (Abstract prior-work sentence, Section 1 prior-work paragraphs and Table 1 left column, Figure 1 prior-work panels, Section 7 opening paragraph), companion-paper summaries (Figure 1 companion panels, Section 7 second paragraph), open questions and the unnumbered Section 7 `Conjecture` (`C^0` conjugate-involution oval rigidity), and purely expository remarks or numerical figure illustrations (Figure 4 numerical curve at hypothetical `σ = 0.5`) are not claims proved in the focused article and are not counted as formalization targets.

## Route differences

1. **Lemma 3.1 (`LocalInvariants.lean`):** The printed proof introduces `Z = X √g_T`, shows `Q = g_B / g_T` is even, and derives `Y_B = ℓ₁ Y_T + ℓ₂ Y_T² + o(X⁵)`. [GKT/Proofs/LocalInvariants.lean](GKT/Proofs/LocalInvariants.lean) instead expands the local partner involution `φ(X) = -X + c₂ X² + c₃ X³ + c₄ X⁴ + o(X⁴)` and compares limits directly; the printed polynomial relation `Y_B = ℓ₁ Y_T + ℓ₂ Y_T² + o(X⁵)` is also proved explicitly as `claim_lem_3_1_polynomial_relation` in [GKT/Proofs/GeometricCoverage.lean](GKT/Proofs/GeometricCoverage.lean).
2. **Lemma 3.3 (`LocalInvariants.lean`):** The printed proof sets `ρ₀ = 1` and reverts the series `x(r)` to extract the Taylor coefficients `a_k`. [GKT/Proofs/LocalInvariants.lean](GKT/Proofs/LocalInvariants.lean) instead differentiates `Y'(x(r)) = tan r` repeatedly via Faà di Bruno's formula to obtain the identical expression for `I₅`.
3. **Regularity of `θ₂` (`Lemma21.lean`):** The printed proof invokes the implicit function theorem for `C¹`/`C⁴` regularity of the conjugate angle `θ₂(θ₁)`. [GKT/Proofs/Lemma21.lean](GKT/Proofs/Lemma21.lean) instead constructs `θ₂` explicitly via a local `arcsin` formula (avoiding the multivariate IFT) to obtain the identical regularity.
4. **Section 6 `f_min = 1` normalization (`EnergyContradiction.lean`, `HomothetyAndAnalyticity.lean`):** The paper applies a global homothety (scaling `f ↦ f / f_min`) to normalize `f_min = 1`. [GKT/Proofs/EnergyContradiction.lean](GKT/Proofs/EnergyContradiction.lean) obtains the normalized ODE in the main contradiction directly via the equivalent 1D time rescaling `s = √f_min · τ`, while [GKT/Proofs/HomothetyAndAnalyticity.lean](GKT/Proofs/HomothetyAndAnalyticity.lean) (`claim_sec6_homothety_bridge`) independently formalizes the explicit global homothety `Γ' = f_min^{-1/4} Γ` and proves (without using `q ≡ 0`) that `Γ'`'s own intrinsic-coordinate functions satisfy all ODE and Radon-duality hypotheses of Propositions 6.1 and 6.2.
5. **All other steps:** Automatic positive curvature (Lemma 2.1), global third-order relation (Lemma 3.2), Radon symmetrization and Blaschke duality (Proposition 4.1), `GL_+(2, ℝ)`-covariance (Lemma 5.1), global conservation law (Proposition 5.2), energy integral and Radon invariance of `H(f)` (Propositions 6.1–6.2), strict slope-gap contradiction (`q ≡ 0`), ellipse closure via `W'' + 4 W = 2 E`, and Corollaries 1.2 and 1.3(a)–(b) follow the paper's proof structure directly.

## Toolchain and comparator setup

- **Toolchain:** Lean `v4.35.0` with pinned Mathlib `v4.35.0` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- **Verification and comparator:** see [WHAT_TO_READ.md](WHAT_TO_READ.md#checking-the-proof-library) and [comparator/README.md](../comparator/README.md) for the minimal-mode comparison of all 34 declarations of `GKT.Paper` and full kernel replay details.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
