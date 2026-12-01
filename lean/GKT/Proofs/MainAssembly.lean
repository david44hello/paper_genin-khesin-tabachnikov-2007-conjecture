/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Proofs.Lemma21
public import GKT.Proofs.LocalInvariants
public import GKT.Proofs.RadonAndX3
public import GKT.Proofs.ConservationLaw
public import GKT.Proofs.EnergyContradiction

@[expose] public section

/-!
# Main-Chain Assembly Helpers

Wires the local `C^5` Taylor invariants (`LocalInvariants`), the global `X³`-ODE and
Radon symmetrization (`RadonAndX3`), the conservation law (`ConservationLaw`), and
the global energy contradiction (`EnergyContradiction`) to deduce `asymFn Γ ≡ 0`.
-/

namespace GKT.Proofs

theorem lem_3_1_order3_aux : GKT.Proofs.Lem31Order3Hyp :=
  fun hT hB hT0 hT1 hB0 hB1 ha2 hb2 hc =>
    (GKT.Proofs.lem_3_1_proved hT hB hT0 hT1 hB0 hB1 ha2 hb2 hc).1

theorem lem_3_1_order5_aux : GKT.Proofs.Lem31Order5Hyp :=
  fun hT hB hT0 hT1 hB0 hB1 ha2 hb2 hc =>
    (GKT.Proofs.lem_3_1_proved hT hB hT0 hT1 hB0 hB1 ha2 hb2 hc).2

theorem lem_3_3_aux : GKT.Proofs.Lem33Hyp :=
  fun hρ hρ0 hY hgraph =>
    GKT.Proofs.lem_3_3_proved hρ hρ0 hY hgraph

theorem asymFn_eq_zero_aux {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) :
    ∀ θ : ℝ, asymFn Γ θ = 0 := by
  have hsetup := GKT.Proofs.claim_sec2_setup_properties_proved hΓ hcomm
  have h32 := GKT.Proofs.lem_3_2_of_lem_3_1 lem_3_1_order3_aux hΓ hcomm
  have h4a := GKT.Proofs.prop_4_1_a_proved hΓ hcomm
  have h4b := GKT.Proofs.prop_4_1_b_proved hΓ hcomm
  have h4c := GKT.Proofs.prop_4_1_c_of_lem_3_2 hΓ hcomm h32
  have h52 := GKT.Proofs.prop_5_2_of_local_invariants
    lem_3_1_order3_aux lem_3_1_order5_aux lem_3_3_aux hΓ hcomm
  exact GKT.Proofs.asymFn_eq_zero_of_props
    hsetup.2.2.2.1
    hsetup.2.2.2.2.1
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hsetup.2.2.2.2.2.2.2.2.2.2.2.1
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.1
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h4c.1
    h4c.2.2
    h4a.1
    h4a.2.2.1
    ⟨det2 (symCurve Γ 0) (symCurve Γ (conjugateAngle Γ 0)), h4b.1, h4b.2⟩
    h52

end GKT.Proofs
