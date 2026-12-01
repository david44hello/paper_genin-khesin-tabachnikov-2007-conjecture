/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Basic
public import GKT.Defs.Support
public import GKT.Defs.Projective
public import GKT.Proofs.OvalGeometry
public import GKT.Proofs.AutoPositiveCurvature
public import GKT.Proofs.Lemma21
public import GKT.Proofs.LocalInvariants
public import GKT.Proofs.RadonAndX3
public import GKT.Proofs.ConservationLaw
public import GKT.Proofs.EnergyContradiction
public import GKT.Proofs.EllipseClosure
public import GKT.Proofs.ProjectiveLorentz
public import GKT.Proofs.MainAssembly
public import GKT.Proofs.GeometricCoverage
public import GKT.Proofs.HomothetyAndAnalyticity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
# Paper Statements for the Genin–Khesin–Tabachnikov (2007) Conjecture

Complete catalog of the numbered results (Theorem 1.1, Corollaries 1.2–1.3, Lemmas 2.1, 3.1–3.3,
5.1, Propositions 4.1, 5.2, 6.1–6.2), running-text / caption coverage claims, and non-vacuity
witnesses.
-/

open scoped ContDiff RealInnerProductSpace

namespace GKT.Paper

/-! ## Non-vacuity Witnesses -/

/-- Non-vacuity witness 1: the Euclidean unit circle is a `C^∞` (hence `C^5`) strictly convex
oval and an ellipse. -/
theorem witness_unit_circle :
    IsCkOval ∞ (Metric.sphere (0 : Plane) 1) ∧
    IsCkOval 5 (Metric.sphere (0 : Plane) 1) ∧
    IsEllipse (Metric.sphere (0 : Plane) 1) :=
  GKT.Proofs.witness_unit_circle_proved

/-- Non-vacuity witness 1b: the Euclidean unit circle satisfies the commutativity, rotation
conjugacy (both smooth and topological), projective pencil involution (including existence of
a projective conjugate point for every point on the outside line), and 4-periodic Lorentz
billiard hypotheses of Theorem 1.1 and Corollaries 1.2, 1.3(a), and 1.3(b). -/
theorem witness_unit_circle_hypotheses :
    let S := Metric.sphere (0 : Plane) 1
    let lam : Vec3 →ₗ[ℝ] ℝ := LinearMap.proj 2
    let γ : Set RP2 := stdAffineEmbed '' S
    HasConjugateCommutativity S ∧
    (∀ u v : RP1,
      IsSmoothlyConjugateToRotation ∞ S (chordMap S u v) ∧
      IsTopologicallyConjugateToRotation S (chordMap S u v)) ∧
    (IsProjectiveCkOval 5 lam γ ∧
      (∀ P : RP2, P ∈ projLine lam → ∃ Q : RP2, IsProjConjugatePoint γ (projLine lam) P Q) ∧
      (∀ P Q : RP2, P ∈ projLine lam → IsProjConjugatePoint γ (projLine lam) P Q →
        projChordInvolution γ P ∘ projChordInvolution γ Q =
          projChordInvolution γ Q ∘ projChordInvolution γ P)) ∧
    (∀ (u : RP1) (p₀ : S),
      OrbitAvoidsTangencies S u (conjugateDirection S u) p₀ →
      lorentzBilliardOrbit S u (conjugateDirection S u) p₀ 4 = p₀) := by
  intro S lam γ
  have hW := witness_unit_circle
  have hRot := (GKT.Proofs.claim_ellipse_Fuv_rotation_proved hW.2.2).1
  have hS1 : IsCkOval 1 S := ⟨hW.2.1.1, hW.2.1.2.map fun p =>
    ⟨p.L, p.hL, p.γ, p.periodic, p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩
  have hComm : HasConjugateCommutativity S := fun u =>
    (GKT.Proofs.claim_conjugate_2cycle_and_mutual_proved hS1 u).2.2.2.1
      (hRot u (conjugateDirection S u)).2
  refine ⟨hComm, hRot, GKT.Proofs.witness_unit_circle_cor_1_3_a_proved, fun u p₀ _ => ?_⟩
  have h4 : lorentzBilliardOrbit S u (conjugateDirection S u) p₀ 4 =
      (chordMap S u (conjugateDirection S u) ∘ chordMap S u (conjugateDirection S u)) p₀ := by
    simp [lorentzBilliardOrbit, chordMap, Function.comp_apply]
  rw [h4, hComm u, id_eq]

/-- Non-vacuity witness 2: the superellipse `{ (x, y) : x^6 + y^6 = 1 }` is a `C^5` strictly
convex oval whose curvature vanishes at `(1, 0)` (proving that `IsCkOval 5` does not smuggle
in a positive-curvature hypothesis), which fails conjugate commutativity and is not an
ellipse. -/
theorem witness_superellipse_zero_curvature :
    let Γ : Set Plane := { p : Plane | (p 0) ^ 6 + (p 1) ^ 6 = 1 }
    IsCkOval 5 Γ ∧
    (∃ (p : RegularParam 5 Γ) (t : ℝ), p.γ t = mkPlane 1 0 ∧ curvature p.γ t = 0) ∧
    ¬ HasConjugateCommutativity Γ ∧
    ¬ IsEllipse Γ :=
  ⟨GKT.Proofs.witness_superellipse_zero_curvature_proved.1,
   GKT.Proofs.witness_superellipse_zero_curvature_proved.2,
   GKT.Proofs.witness_superellipse_not_commuting_proved.1,
   GKT.Proofs.witness_superellipse_not_commuting_proved.2⟩

/-! ## Section 1: Main Results -/

/-- **Theorem 1.1 (Order-2 conjugate rigidity).**
Every `C^5` strictly convex closed curve (with no a priori assumption of positive curvature)
whose conjugate parallel-chord involutions commute (`F_{u, v(u)}² = id` for all `u ∈ ℝℙ¹`)
is an ellipse. -/
theorem thm_1_1 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    IsEllipse Γ := by
  have hreg := GKT.Proofs.lem_2_1_regularity_proved hΓ hcomm
  have hsetup := GKT.Proofs.claim_sec2_setup_properties_proved hΓ hcomm
  have h32 := GKT.Proofs.lem_3_2_of_lem_3_1 GKT.Proofs.lem_3_1_order3_aux hΓ hcomm
  have h4c := GKT.Proofs.prop_4_1_c_of_lem_3_2 hΓ hcomm h32
  have hq := GKT.Proofs.asymFn_eq_zero_aux hΓ hcomm
  exact (GKT.Proofs.claim_sec6_q_zero_ellipse_proved
    (GKT.Proofs.invGauss_range hΓ.1)
    hreg.1
    hreg.2.1
    hreg.2.2.2.2.2.2.1
    hreg.2.2.2.2.2.2.2.1
    hsetup.1
    hsetup.2.1
    h4c.1
    h4c.2.2
    hq).2.2

/-- **Corollary 1.2 (The Genin–Khesin–Tabachnikov conjecture).**
Every `C^5` (in particular, smooth) strictly convex closed curve such that `F_{u,v}` is
topologically (in particular, smoothly) conjugate to a circle rotation for every pair of
directions `(u, v)` is an ellipse. -/
theorem cor_1_2 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hrot : ∀ u v : RP1, IsTopologicallyConjugateToRotation Γ (chordMap Γ u v)) :
    IsEllipse Γ :=
  GKT.Proofs.cor_1_2_of_thm_1_1 (fun h1 h2 => thm_1_1 h1 h2) hΓ hrot

/-- Smooth specialization of Corollary 1.2 (`C^∞` oval, smooth conjugacy to a rotation). -/
theorem cor_1_2_smooth {Γ : Set Plane}
    (hΓ : IsCkOval ∞ Γ)
    (hrot : ∀ u v : RP1, IsSmoothlyConjugateToRotation ∞ Γ (chordMap Γ u v)) :
    IsEllipse Γ :=
  GKT.Proofs.cor_1_2_smooth_of_thm_1_1 (fun h1 h2 => thm_1_1 h1 h2) hΓ hrot

/-- **Corollary 1.3(a) (Projective pencil involutions).**
Let `ℓ ⊂ ℝℙ²` be a projective line and `γ ⊂ ℝℙ² \ ℓ` a `C^5` strictly convex oval in the
affine plane `ℝℙ² \ ℓ`. If `σ_P ∘ σ_{Q(P)} = σ_{Q(P)} ∘ σ_P` for all `P ∈ ℓ`, then `γ` is a
projective conic. -/
theorem cor_1_3_a {lam : Vec3 →ₗ[ℝ] ℝ} {γ : Set RP2}
    (hγ : IsProjectiveCkOval 5 lam γ)
    (hcomm : ∀ P Q : RP2, P ∈ projLine lam →
      IsProjConjugatePoint γ (projLine lam) P Q →
      projChordInvolution γ P ∘ projChordInvolution γ Q =
      projChordInvolution γ Q ∘ projChordInvolution γ P) :
    IsProjectiveConic γ :=
  GKT.Proofs.cor_1_3_a_of_thm_1_1 (fun h1 h2 => thm_1_1 h1 h2) hγ hcomm

/-- **Corollary 1.3(b) (Lorentz null billiards).**
Let `Γ ⊂ ℝ²` be a `C^5` strictly convex closed curve. If for every direction `u`, every
lightlike `(u, v(u))`-billiard orbit that never meets a `u`- or `v(u)`-tangency point is
4-periodic, then `Γ` is an ellipse. -/
theorem cor_1_3_b {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (h4 : ∀ (u : RP1) (p₀ : Γ),
      OrbitAvoidsTangencies Γ u (conjugateDirection Γ u) p₀ →
      lorentzBilliardOrbit Γ u (conjugateDirection Γ u) p₀ 4 = p₀) :
    IsEllipse Γ :=
  GKT.Proofs.cor_1_3_b_of_thm_1_1 (fun h1 h2 => thm_1_1 h1 h2) hΓ h4

/-! ## Section 2: Automatic Positive Curvature and Support-Function Setup -/

/-- **Lemma 2.1 (Automatic `κ > 0`, part 1).**
For any `C²` strictly convex closed curve with `F_{u, v(u)}² = id` for all `u`, the curvature
`κ` is strictly positive everywhere. -/
theorem lem_2_1_kappa_pos {Γ : Set Plane}
    (hΓ : IsCkOval 2 Γ)
    (hcomm : HasConjugateCommutativity Γ)
    (p : RegularParam 2 Γ) :
    ∀ t : ℝ, 0 < curvature p.γ t :=
  GKT.Proofs.lem_2_1_kappa_pos_proved hΓ hcomm p

/-- **Lemma 2.1 (Automatic `κ > 0`, part 2 — regularity of support function and curvature).**
If `Γ` is a `C^5` strictly convex oval whose conjugate parallel-chord involutions commute
(`F_{u, v(u)}² = id` for all `u`), then the inverse Gauss map `θ ↦ γ(θ)` is `C⁴`, the support
function `h(θ) = ⟨γ(θ), e(θ)⟩` is `C⁵`, and the radius of curvature
`R(θ) = h(θ) + h''(θ) = 1 / κ(γ(θ))` is `C³` with `R(θ) > 0` everywhere. -/
theorem lem_2_1_regularity {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    ContDiff ℝ 4 (invGauss Γ) ∧
    ContDiff ℝ 5 (supportFn Γ) ∧
    ContDiff ℝ 3 (radiusCurv Γ) ∧
    Function.Periodic (invGauss Γ) (2 * Real.pi) ∧
    Function.Periodic (supportFn Γ) (2 * Real.pi) ∧
    Function.Periodic (radiusCurv Γ) (2 * Real.pi) ∧
    (∀ θ : ℝ, supportFn Γ θ = ⟪invGauss Γ θ, eVec θ⟫) ∧
    (∀ θ : ℝ, 0 < radiusCurv Γ θ) ∧
    (∀ (p : RegularParam 5 Γ) (θ s : ℝ),
      p.γ s = invGauss Γ θ → radiusCurv Γ θ = (curvature p.γ s)⁻¹) :=
  GKT.Proofs.lem_2_1_regularity_proved hΓ hcomm

/-! ## Section 3: Local `C^5` Taylor Invariants -/

/-- **Lemma 3.1 (Order-`X³` and order-`X⁵` compatibility).**
For `C^5` functions `Y_T, Y_B` vanishing to second order at `0` with `a₂, b₂ > 0`, local
commutativity (`Y_T(X₁) = Y_T(X₂) → Y_B(X₁) = Y_B(X₂)` near `0`) forces `b₃ / b₂ = a₃ / a₂`
and `I₅(A) = I₅(B)`. -/
theorem lem_3_1 {Y_T Y_B : ℝ → ℝ}
    (hT : ContDiffAt ℝ 5 Y_T 0) (hB : ContDiffAt ℝ 5 Y_B 0)
    (hT0 : Y_T 0 = 0) (hT1 : deriv Y_T 0 = 0)
    (hB0 : Y_B 0 = 0) (hB1 : deriv Y_B 0 = 0)
    (ha2 : 0 < iteratedDeriv 2 Y_T 0 / 2)
    (hb2 : 0 < iteratedDeriv 2 Y_B 0 / 2)
    (hcomm : ∃ δ : ℝ, 0 < δ ∧ ∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ →
      Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) :
    let a₂ := iteratedDeriv 2 Y_T 0 / 2
    let a₃ := iteratedDeriv 3 Y_T 0 / 6
    let a₄ := iteratedDeriv 4 Y_T 0 / 24
    let a₅ := iteratedDeriv 5 Y_T 0 / 120
    let b₂ := iteratedDeriv 2 Y_B 0 / 2
    let b₃ := iteratedDeriv 3 Y_B 0 / 6
    let b₄ := iteratedDeriv 4 Y_B 0 / 24
    let b₅ := iteratedDeriv 5 Y_B 0 / 120
    b₃ / b₂ = a₃ / a₂ ∧ I5 a₂ a₃ a₄ a₅ = I5 b₂ b₃ b₄ b₅ :=
  GKT.Proofs.lem_3_1_proved hT hB hT0 hT1 hB0 hB1 ha2 hb2 hcomm

/-- **Lemma 3.2 (Global `X³`-ODE).**
There exists a constant `C > 0` such that `u_+(θ) + u_-(θ) = C w(θ)³` for all `θ ∈ ℝ`. -/
theorem lem_3_2 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, uPlus Γ θ + uMinus Γ θ = C * (widthFn Γ θ) ^ 3 :=
  GKT.Proofs.lem_3_2_of_lem_3_1 GKT.Proofs.lem_3_1_order3_aux hΓ hcomm

/-- **Lemma 3.3 (Unsheared curvature formula for `I₅`).**
For an arc `x(r) = ∫_0^r ρ(α) cos α dα`, `Y(r) = ∫_0^r ρ(α) sin α dα` with `ρ ∈ C³` near `0`,
`ρ(0) > 0`, and a `C^5` graph `Y_of_x` near `0` satisfying `Y_of_x (x r) = Y r` near `0`,
`Y_of_x` satisfies the explicit formula for `I₅` in terms of `ρ(0), ρ'(0), ρ''(0), ρ'''(0)`. -/
theorem lem_3_3 {ρ Y_of_x : ℝ → ℝ}
    (hρ : ContDiffAt ℝ 3 ρ 0)
    (hρ0 : 0 < ρ 0)
    (hY : ContDiffAt ℝ 5 Y_of_x 0)
    (hgraph : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      Y_of_x (∫ α in (0 : ℝ)..r, ρ α * Real.cos α) =
        ∫ α in (0 : ℝ)..r, ρ α * Real.sin α) :
    let ρ₀ := ρ 0
    let ρ₁ := iteratedDeriv 1 ρ 0
    let ρ₂ := iteratedDeriv 2 ρ 0
    let ρ₃ := iteratedDeriv 3 ρ 0
    let a₂ := iteratedDeriv 2 Y_of_x 0 / 2
    let a₃ := iteratedDeriv 3 Y_of_x 0 / 6
    let a₄ := iteratedDeriv 4 Y_of_x 0 / 24
    let a₅ := iteratedDeriv 5 Y_of_x 0 / 120
    I5 a₂ a₃ a₄ a₅ =
      (ρ₀ ^ 3)⁻¹ *
        (-(1 / 12) * (ρ₁ / ρ₀) ^ 3
         + (1 / 9) * (ρ₁ / ρ₀) * (ρ₂ / ρ₀)
         - (3 / 20) * (ρ₁ / ρ₀)
         - (1 / 60) * (ρ₃ / ρ₀)) :=
  GKT.Proofs.lem_3_3_proved hρ hρ0 hY hgraph

/-! ## Section 4: Radon Symmetrization and Curvature Duality -/

/-- **Proposition 4.1(a) (Radon symmetrization).**
The central symmetrization `γ̃` is a Radon curve: `θ₂ ∈ C⁴`, `θ₂(θ₁ + 2π) = θ₂(θ₁) + 2π`,
`θ₂(θ₁) ∈ (θ₁, θ₁ + π)`, `⟨γ̃(θ₁), e(θ₂)⟩ = 0` and `⟨γ̃(θ₂), e(θ₁)⟩ = 0`, and the parallelogram
area `K = det [γ̃(θ₁), γ̃(θ₂)] = h̃(θ₁) h̃(θ₂) / sin(θ₂ - θ₁) > 0` is constant. -/
theorem prop_4_1_a {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    ContDiff ℝ 4 (conjugateAngle Γ) ∧
    (∀ θ₁ : ℝ, conjugateAngle Γ (θ₁ + 2 * Real.pi) = conjugateAngle Γ θ₁ + 2 * Real.pi) ∧
    (∀ θ₁ : ℝ, θ₁ < conjugateAngle Γ θ₁ ∧ conjugateAngle Γ θ₁ < θ₁ + Real.pi) ∧
    (∀ θ₁ : ℝ, ⟪symCurve Γ θ₁, eVec (conjugateAngle Γ θ₁)⟫ = 0 ∧
               ⟪symCurve Γ (conjugateAngle Γ θ₁), eVec θ₁⟫ = 0) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ θ₁ : ℝ,
      det2 (symCurve Γ θ₁) (symCurve Γ (conjugateAngle Γ θ₁)) = K ∧
      halfWidth Γ θ₁ * halfWidth Γ (conjugateAngle Γ θ₁) /
        Real.sin (conjugateAngle Γ θ₁ - θ₁) = K :=
  GKT.Proofs.prop_4_1_a_proved hΓ hcomm

/-- **Proposition 4.1(b) (Conjugate Jacobian and Blaschke duality).**
In the intrinsic coordinate `dτ = dθ / w(θ)²`, `dτ₂/dτ₁ = f(θ₁) / K²` and
`f(θ₁) f(θ₂) = K⁴`. -/
theorem prop_4_1_b {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    let K := det2 (symCurve Γ 0) (symCurve Γ (conjugateAngle Γ 0))
    0 < K ∧ ∀ θ₁ : ℝ,
      deriv (fun θ => tauFn Γ (conjugateAngle Γ θ)) θ₁ / deriv (tauFn Γ) θ₁ =
        blaschkeFn Γ θ₁ / K ^ 2 ∧
      blaschkeFn Γ θ₁ * blaschkeFn Γ (conjugateAngle Γ θ₁) = K ^ 4 :=
  GKT.Proofs.prop_4_1_b_proved hΓ hcomm

/-- **Proposition 4.1(c) (Blaschke function in terms of `q`).**
`f_min > 0`, `1 / (4 C) = f_min`, and `f(θ) = f_min / (1 - q(θ)²)` for all `θ`. -/
theorem prop_4_1_c {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    0 < blaschkeMin Γ ∧
    (∀ C : ℝ, (∀ θ : ℝ, uPlus Γ θ + uMinus Γ θ = C * (widthFn Γ θ) ^ 3) →
      (4 * C)⁻¹ = blaschkeMin Γ) ∧
    (∀ θ : ℝ, blaschkeFn Γ θ = blaschkeMin Γ / (1 - (asymFn Γ θ) ^ 2)) :=
  GKT.Proofs.prop_4_1_c_of_lem_3_2 hΓ hcomm (lem_3_2 hΓ hcomm)

/-! ## Section 5: Affine-Covariant Derivation of the Global Conservation Law -/

/-- **Lemma 5.1 (`GL_+(2, ℝ)`-covariance of `dτ`, `q`, and `f`).**
Under any orientation-preserving linear automorphism `M` of `ℝ²` (`det M > 0`), the induced
outward normal angle `θ̂` satisfies `dτ̂ = (det M)⁻¹ dτ`, `q̂(θ̂) = q(θ)`, and
`f̂(θ̂) = (det M)² f(θ)`. -/
theorem lem_5_1 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hR : ContDiff ℝ 5 (supportFn Γ) ∧ ∀ θ : ℝ, 0 < radiusCurv Γ θ)
    (M : Plane ≃ₗ[ℝ] Plane)
    (hdet : 0 < LinearMap.det M.toLinearMap) :
    let Γ' : Set Plane := M '' Γ
    let d := LinearMap.det M.toLinearMap
    ∀ (θ θ' : ℝ) (θhat : ℝ → ℝ),
      ContDiffAt ℝ 1 θhat θ →
      θhat θ = θ' →
      (∀ φ, ∃ μ : ℝ, 0 < μ ∧ ∀ x : Plane, ⟪x, eVec φ⟫ = μ * ⟪M x, eVec (θhat φ)⟫) →
      deriv (fun φ => tauFn Γ' (θhat φ)) θ = d⁻¹ * deriv (tauFn Γ) θ ∧
      asymFn Γ' θ' = asymFn Γ θ ∧
      blaschkeFn Γ' θ' = d ^ 2 * blaschkeFn Γ θ :=
  GKT.Proofs.lem_5_1_proved hΓ hR M hdet

/-- **Proposition 5.2 (Global conservation law).**
`C(θ) := 3 q q̈ - q̇² + 288 f_min / (1 - q²)` is constant on `S¹`. -/
theorem prop_5_2 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    ∃ K₀ : ℝ, ∀ θ : ℝ, conservedC Γ θ = K₀ :=
  GKT.Proofs.prop_5_2_of_local_invariants
    GKT.Proofs.lem_3_1_order3_aux GKT.Proofs.lem_3_1_order5_aux GKT.Proofs.lem_3_3_aux hΓ hcomm

/-! ## Section 6: Global Energy Integral, Radon Invariance, and Contradiction -/

/-- **Proposition 6.1 (Global energy integral).**
For any `C³` antiperiodic function `q : ℝ → ℝ` (`q(τ + T) = -q(τ)`, `T > 0`) with `|q(τ)| < 1`,
not identically zero, satisfying the normalized conservation law
`3 q q'' - (q')² + 288 / (1 - q²) = K₀`, letting `σ := sSup (Set.range (fun τ => q τ ^ 2))`
and `f(τ) := (1 - q(τ)²)⁻¹`, we have `0 < σ < 1` and globally on `ℝ`:
`(q')² = Ṽ(σ) - Ṽ(q²)` and `(f')² / f³ = H(σ, f) = 4 (q² / (1 - q²)) (Ṽ(σ) - Ṽ(q²))`. -/
theorem prop_6_1 {q : ℝ → ℝ} {T K₀ : ℝ}
    (hT : 0 < T)
    (hq_reg : ContDiff ℝ 3 q)
    (hq_anti : ∀ τ : ℝ, q (τ + T) = -q τ)
    (hq_bd : ∀ τ : ℝ, |q τ| < 1)
    (hq_ne : ∃ τ : ℝ, q τ ≠ 0)
    (hlaw : ∀ τ : ℝ, 3 * q τ * deriv (deriv q) τ - (deriv q τ) ^ 2 +
      288 / (1 - (q τ) ^ 2) = K₀) :
    let σ := sSup (Set.range (fun τ : ℝ => (q τ) ^ 2))
    let f := fun τ : ℝ => (1 - (q τ) ^ 2)⁻¹
    0 < σ ∧ σ < 1 ∧ ∀ τ : ℝ,
      (deriv q τ) ^ 2 = Vtilde σ - Vtilde ((q τ) ^ 2) ∧
      (deriv f τ) ^ 2 / (f τ) ^ 3 = Hfn σ (f τ) ∧
      Hfn σ (f τ) = 4 * ((q τ) ^ 2 / (1 - (q τ) ^ 2)) * (Vtilde σ - Vtilde ((q τ) ^ 2)) :=
  GKT.Proofs.prop_6_1_proved hT hq_reg hq_anti hq_bd hq_ne hlaw

/-- **Proposition 6.2 (Radon invariance of `H(f)`).**
If `f, τ₂ : ℝ → ℝ` are `C¹` with `f > 0`, `K > 0`, `f(τ₂(τ₁)) = K⁴ / f(τ₁)`,
`τ₂'(τ₁) = f(τ₁) / K²`, and `(f')² / f³ = H(f)`, then `H(f(τ₂(τ₁))) = H(f(τ₁))`. -/
theorem prop_6_2 {f τ₂ : ℝ → ℝ} {K : ℝ} {H : ℝ → ℝ}
    (hK : 0 < K)
    (hf_pos : ∀ τ, 0 < f τ)
    (hf_diff : Differentiable ℝ f)
    (hτ₂_diff : Differentiable ℝ τ₂)
    (hdual : ∀ τ₁, f (τ₂ τ₁) = K ^ 4 / f τ₁)
    (hjac : ∀ τ₁, deriv τ₂ τ₁ = f τ₁ / K ^ 2)
    (hH : ∀ τ, (deriv f τ) ^ 2 / (f τ) ^ 3 = H (f τ)) :
    ∀ τ₁ : ℝ, H (f (τ₂ τ₁)) = H (f τ₁) :=
  GKT.Proofs.prop_6_2_proved hK hf_pos hf_diff hτ₂_diff hdual hjac hH

/-! ## Running-Text, Proof-Step, and Caption Coverage Links -/

/-- Coverage C01 (Abstract & Section 1): for any strictly convex oval `Γ` (no smoothness
assumed), `f_u` is an involution fixing exactly the two `u`-tangency points, and `F_{u,v}`
is an orientation-preserving circle homeomorphism. -/
theorem claim_fu_involution_and_Fuv_homeo {Γ : Set Plane} (hΓ : IsOval Γ) (u v : RP1) :
    (chordInvolution Γ u ∘ chordInvolution Γ u = id) ∧
    (∀ p : Γ, chordInvolution Γ u p = p ↔ IsTangencyPoint Γ u p.1) ∧
    (∃ A B : Plane, A ≠ B ∧ ∀ p : Plane, IsTangencyPoint Γ u p ↔ p = A ∨ p = B) ∧
    IsOrientationPreservingCircleHomeo Γ (chordMap Γ u v) :=
  GKT.Proofs.claim_fu_involution_and_Fuv_homeo_oval hΓ u v

/-- Coverage C02 (Abstract & Section 1): on an ellipse, an affine map sends `Γ` to the unit
circle and turns every `F_{u,v}` into a rigid rotation through twice the angle between the
transformed directions (hence smoothly and topologically conjugate to a rotation). -/
theorem claim_ellipse_Fuv_rotation {Γ : Set Plane} (hΓ : IsEllipse Γ) :
    (∀ u v : RP1,
      IsSmoothlyConjugateToRotation ∞ Γ (chordMap Γ u v) ∧
      IsTopologicallyConjugateToRotation Γ (chordMap Γ u v)) ∧
    ∃ T : Plane ≃ᵃ[ℝ] Plane,
      Γ = T '' Metric.sphere (0 : Plane) 1 ∧
      ∀ u v : RP1, ∀ α β : ℝ,
        (T.linear.symm u.rep ∈ Submodule.span ℝ {eVec α}) →
        (T.linear.symm v.rep ∈ Submodule.span ℝ {eVec β}) →
        ∀ (p : Γ) (θ : ℝ), p.1 = T (eVec θ) →
          (chordMap Γ u v p).1 = T (eVec (θ + 2 * (α - β))) :=
  GKT.Proofs.claim_ellipse_Fuv_rotation_proved hΓ

/-- Coverage C03 (Abstract & Section 1): `v(u) ≠ u`, unique conjugate direction, `F_{u,v(u)}`
swaps `A_u ↔ B_u` in a 2-cycle, rotation conjugacy forces `F_{u,v(u)}² = id` (`f_u` and
`f_{v(u)}` commute), and commutativity implies mutual conjugacy `v(v(u)) = u`. -/
theorem claim_conjugate_2cycle_and_mutual {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (u : RP1) :
    let v := conjugateDirection Γ u
    (∃! w : RP1, IsConjugateDirection Γ u w) ∧
    v ≠ u ∧
    (∀ A B : Plane, A ≠ B → ∀ (hA : IsTangencyPoint Γ u A) (hB : IsTangencyPoint Γ u B),
      (chordMap Γ u v ⟨A, hA.1⟩).1 = B ∧
      (chordMap Γ u v ⟨B, hB.1⟩).1 = A) ∧
    (IsTopologicallyConjugateToRotation Γ (chordMap Γ u v) →
      chordMap Γ u v ∘ chordMap Γ u v = id) ∧
    (chordMap Γ u v ∘ chordMap Γ u v = id ↔
      chordInvolution Γ u ∘ chordInvolution Γ v = chordInvolution Γ v ∘ chordInvolution Γ u) ∧
    (chordMap Γ u v ∘ chordMap Γ u v = id → conjugateDirection Γ v = u) :=
  GKT.Proofs.claim_conjugate_2cycle_and_mutual_proved hΓ u

/-- Coverage C04 (Section 1 remark): Corollary 1.2 holds assuming rotation conjugacy only for
conjugate pairs `(u, v(u))`. -/
theorem claim_cor_1_2_conjugate_pairs_only {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hrot : ∀ u : RP1,
      IsTopologicallyConjugateToRotation Γ (chordMap Γ u (conjugateDirection Γ u))) :
    IsEllipse Γ :=
  GKT.Proofs.claim_cor_1_2_conjugate_pairs_only_of_thm_1_1 (fun h1 h2 => thm_1_1 h1 h2) hΓ hrot

/-- Coverage C05 (Section 1, Corollary 1.3(b) proof helpers): distinct `(u, v)` form the null
cone of `α₁ ⊗ α₂ + α₂ ⊗ α₁`; no 2-periodic orbit exists; the set of points whose orbit hits a
`u`- or `v`-tangency point is countable. -/
theorem claim_lorentz_billiard_helpers {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (u v : RP1) (huv : u ≠ v) :
    (∃ α₁ α₂ : Plane →ₗ[ℝ] ℝ, α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      (∀ x : Plane, α₁ x = 0 ↔ x ∈ u.submodule) ∧
      (∀ x : Plane, α₂ x = 0 ↔ x ∈ v.submodule) ∧
      (∀ x : Plane, lorentzForm α₁ α₂ x x = 0 ↔ x ∈ u.submodule ∨ x ∈ v.submodule)) ∧
    (∀ p₀ : Γ, OrbitAvoidsTangencies Γ u v p₀ →
      lorentzBilliardOrbit Γ u v p₀ 2 ≠ p₀) ∧
    Set.Countable { p₀ : Γ | ¬ OrbitAvoidsTangencies Γ u v p₀ } :=
  GKT.Proofs.claim_lorentz_billiard_helpers_proved hΓ u v huv

/-- Coverage C06 (Section 2 setup properties): support-function reconstruction and regularity
of `w`, `m`, `u_±`, `f`, `q`, and `τ`. -/
theorem claim_sec2_setup_properties {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    (∀ θ : ℝ, invGauss Γ θ = supportFn Γ θ • eVec θ + deriv (supportFn Γ) θ • tVec θ) ∧
    (∀ θ : ℝ, deriv (invGauss Γ) θ = radiusCurv Γ θ • tVec θ) ∧
    ContDiff ℝ 5 (widthFn Γ) ∧
    (∀ θ : ℝ, 0 < widthFn Γ θ) ∧
    Function.Periodic (widthFn Γ) Real.pi ∧
    ContDiff ℝ 4 (shearFn Γ) ∧
    ContDiff ℝ 3 (uPlus Γ) ∧ ContDiff ℝ 3 (uMinus Γ) ∧
    ContDiff ℝ 3 (blaschkeFn Γ) ∧
    (∀ θ : ℝ, 0 < blaschkeFn Γ θ) ∧
    Function.Periodic (blaschkeFn Γ) Real.pi ∧
    ContDiff ℝ 3 (asymFn Γ) ∧
    (∀ θ : ℝ, -1 < asymFn Γ θ ∧ asymFn Γ θ < 1) ∧
    (∀ θ : ℝ, asymFn Γ (θ + Real.pi) = -asymFn Γ θ) ∧
    (∀ θ : ℝ, Rplus Γ θ = Rtilde Γ θ * (1 - asymFn Γ θ) ∧
              Rminus Γ θ = Rtilde Γ θ * (1 + asymFn Γ θ)) ∧
    ContDiff ℝ 6 (tauFn Γ) ∧ StrictMono (tauFn Γ) ∧
    (∀ θ : ℝ, deriv (tauFn Γ) θ = (widthFn Γ θ)⁻¹ ^ 2) :=
  GKT.Proofs.claim_sec2_setup_properties_proved hΓ hcomm

/-- Coverage C07 (Section 3 sheared coordinate setup): `A - B = 2 γ̃(θ₀) = w'(θ₀) t(θ₀) + w(θ₀) e(θ₀)`,
the conjugate direction `v(u)` of `u = [t(θ₀)]` is parallel to `m(θ₀) t(θ₀) + e(θ₀)`,
and local `C^5` sheared graph representation near `A` and `B`. -/
theorem claim_sec3_sheared_graphs {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₀ : ℝ) :
    let A := invGauss Γ θ₀
    let B := invGauss Γ (θ₀ + Real.pi)
    A - B = (2 : ℝ) • symCurve Γ θ₀ ∧
    A - B = deriv (widthFn Γ) θ₀ • tVec θ₀ + widthFn Γ θ₀ • eVec θ₀ ∧
    (∀ ht : tVec θ₀ ≠ 0, ∃ hne : shearFn Γ θ₀ • tVec θ₀ + eVec θ₀ ≠ 0,
      conjugateDirection Γ (Projectivization.mk ℝ (tVec θ₀) ht) =
        Projectivization.mk ℝ (shearFn Γ θ₀ • tVec θ₀ + eVec θ₀) hne) ∧
    ∃ (Y_T Y_B : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      ContDiffAt ℝ 5 Y_T 0 ∧ ContDiffAt ℝ 5 Y_B 0 ∧
      Y_T 0 = 0 ∧ deriv Y_T 0 = 0 ∧ deriv (deriv Y_T) 0 = uPlus Γ θ₀ ∧
      Y_B 0 = 0 ∧ deriv Y_B 0 = 0 ∧ deriv (deriv Y_B) 0 = uMinus Γ θ₀ ∧
      (∀ X : ℝ, |X| < δ →
        A + (X - shearFn Γ θ₀ * Y_T X) • tVec θ₀ + (-Y_T X) • eVec θ₀ ∈ Γ ∧
        A + (X + shearFn Γ θ₀ * (-widthFn Γ θ₀ + Y_B X)) • tVec θ₀ +
          (-widthFn Γ θ₀ + Y_B X) • eVec θ₀ ∈ Γ) ∧
      (∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ → Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) :=
  ⟨(GKT.Proofs.claim_sec3_sheared_graphs_proved hΓ hcomm θ₀).1,
   (GKT.Proofs.claim_sec3_sheared_graphs_proved hΓ hcomm θ₀).2.1,
   fun _ => GKT.Proofs.claim_sec3_conjugate_direction_proved hΓ hcomm θ₀,
   (GKT.Proofs.claim_sec3_sheared_graphs_proved hΓ hcomm θ₀).2.2⟩

/-- Coverage C08 (Section 6 setup): `Ṽ(z) = 192 ∑_{n=1}^∞ z^n / (2n - 2/3)` converges, is
real-analytic (`AnalyticOnNhd ℝ Vtilde (Set.Ioo (-1) 1)`), and is differentiable term-by-term
on `(-1, 1)`. -/
theorem claim_sec6_Vtilde_convergent (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)) ∧
    HasDerivAt Vtilde
      (192 * ∑' n : ℕ, ((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3)) z ∧
    AnalyticOnNhd ℝ Vtilde (Set.Ioo (-1) 1) :=
  ⟨(GKT.Proofs.claim_sec6_Vtilde_convergent_proved z hz).1,
   (GKT.Proofs.claim_sec6_Vtilde_convergent_proved z hz).2,
   GKT.Proofs.Vtilde_analyticOnNhd_proved⟩

/-- Coverage C09 (Section 6 & Figure 4 caption): strict slope-gap inequality for every
`σ ∈ (0, 1)`, forcing `q ≡ 0` under the hypotheses of Theorem 1.1. -/
theorem claim_sec6_slope_gap_and_q_zero :
    (∀ σ : ℝ, 0 < σ → σ < 1 →
      σ * deriv Vtilde σ - Vtilde σ =
        192 * ∑' n : ℕ, ((n + 1 : ℝ) * σ ^ (n + 2)) / (2 * (n + 2 : ℝ) - 2 / 3) ∧
      0 < σ * deriv Vtilde σ - Vtilde σ ∧
      4 * σ * deriv Vtilde σ - 4 * Vtilde σ =
        768 * ∑' n : ℕ, ((n + 1 : ℝ) * σ ^ (n + 2)) / (2 * (n + 2 : ℝ) - 2 / 3)) ∧
    (∀ {Γ : Set Plane}, IsCkOval 5 Γ → HasConjugateCommutativity Γ →
      ∀ θ : ℝ, asymFn Γ θ = 0) :=
  ⟨GKT.Proofs.slope_gap_proved, fun hΓ hcomm => GKT.Proofs.asymFn_eq_zero_aux hΓ hcomm⟩

/-- Coverage C10 (Section 1 Overview & Section 6 ellipse closure): under the hypotheses of
Theorem 1.1 (`IsCkOval 5 Γ` and `HasConjugateCommutativity Γ`), `q ≡ 0` forces central
symmetry, constant Blaschke function `f`, and `Γ` an ellipse. -/
theorem claim_sec6_q_zero_ellipse {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ)
    (hq : ∀ θ : ℝ, asymFn Γ θ = 0) :
    (∃ p₀ : Plane, ∀ θ : ℝ, invGauss Γ θ + invGauss Γ (θ + Real.pi) = (2 : ℝ) • p₀) ∧
    (∀ θ : ℝ, blaschkeFn Γ θ = blaschkeMin Γ) ∧
    IsEllipse Γ := by
  have hreg := lem_2_1_regularity hΓ hcomm
  have hsetup := claim_sec2_setup_properties hΓ hcomm
  have h4c := prop_4_1_c hΓ hcomm
  exact GKT.Proofs.claim_sec6_q_zero_ellipse_proved
    (GKT.Proofs.invGauss_range hΓ.1)
    hreg.1
    hreg.2.1
    hreg.2.2.2.2.2.2.1
    hreg.2.2.2.2.2.2.2.1
    hsetup.1
    hsetup.2.1
    h4c.1
    h4c.2.2
    hq

/-- Coverage C11 (Figure 2 caption): inscribed-parallelogram characterization of
`F_{u,v}² = id`. -/
theorem claim_fig2_parallelogram {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (u v : RP1) :
    (chordMap Γ u v ∘ chordMap Γ u v = id) ↔
    (∀ p : Γ,
      let q₁ := chordInvolution Γ u p
      let q₂ := chordInvolution Γ v p
      let q₃ := chordMap Γ u v p
      q₃.1 - q₂.1 ∈ u.submodule ∧ q₃.1 - q₁.1 ∈ v.submodule) :=
  GKT.Proofs.claim_fig2_parallelogram_proved hΓ u v

/-- Coverage C12 (Section 3, Lemma 3.1 printed polynomial relation): under the hypotheses of
Lemma 3.1, `Y_B(X) = ℓ₁ Y_T(X) + ℓ₂ Y_T(X)² + o(X⁵)` as `X → 0`, where `ℓ₁ = b₂ / a₂` and
`ℓ₂ = (b₄ - ℓ₁ a₄) / a₂²`. -/
theorem claim_lem_3_1_polynomial_relation {Y_T Y_B : ℝ → ℝ}
    (hT : ContDiffAt ℝ 5 Y_T 0) (hB : ContDiffAt ℝ 5 Y_B 0)
    (hT0 : Y_T 0 = 0) (hT1 : deriv Y_T 0 = 0)
    (hB0 : Y_B 0 = 0) (hB1 : deriv Y_B 0 = 0)
    (ha2 : 0 < iteratedDeriv 2 Y_T 0 / 2)
    (hb2 : 0 < iteratedDeriv 2 Y_B 0 / 2)
    (hcomm : ∃ δ : ℝ, 0 < δ ∧ ∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ →
      Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) :
    let a₂ := iteratedDeriv 2 Y_T 0 / 2
    let a₄ := iteratedDeriv 4 Y_T 0 / 24
    let b₂ := iteratedDeriv 2 Y_B 0 / 2
    let b₄ := iteratedDeriv 4 Y_B 0 / 24
    let ℓ₁ := b₂ / a₂
    let ℓ₂ := (b₄ - ℓ₁ * a₄) / a₂ ^ 2
    (fun X : ℝ => Y_B X - (ℓ₁ * Y_T X + ℓ₂ * (Y_T X) ^ 2)) =o[nhds 0] fun X : ℝ => X ^ 5 :=
  GKT.Proofs.claim_lem_3_1_polynomial_relation_proved hT hB hT0 hT1 hB0 hB1 ha2 hb2 hcomm

/-- Coverage C13 (Section 6 homothety normalization and bridge to Propositions 6.1–6.2):
for any `C^5` strictly convex oval `Γ` with commuting conjugate involutions, the global
homothety `Γ' = f_min^{-1/4} Γ` scales `f ↦ f / f_min` (normalizing `f_min = 1`), preserves
`q`, yields `f' = (1 - q'²)⁻¹`, and expresses `q'` and `f'` as functions of intrinsic time
`τ` satisfying the normalized conservation law and Radon duality hypotheses of
Propositions 6.1 and 6.2. -/
theorem claim_sec6_homothety_bridge {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) :
    let fmin := blaschkeMin Γ
    let α := (Real.sqrt (Real.sqrt fmin))⁻¹
    let Γ' : Set Plane := (fun x : Plane => α • x) '' Γ
    0 < fmin ∧
    IsCkOval 5 Γ' ∧
    HasConjugateCommutativity Γ' ∧
    blaschkeMin Γ' = 1 ∧
    (∀ θ : ℝ, blaschkeFn Γ' θ = blaschkeFn Γ θ / fmin ∧ asymFn Γ' θ = asymFn Γ θ) ∧
    (∀ θ : ℝ, blaschkeFn Γ' θ = (1 - (asymFn Γ' θ) ^ 2)⁻¹) ∧
    ∃ (θOfTau : ℝ → ℝ) (T K₀ K' : ℝ),
      (∀ θ : ℝ, θOfTau (tauFn Γ' θ) = θ) ∧
      (∀ τ : ℝ, tauFn Γ' (θOfTau τ) = τ) ∧
      0 < T ∧
      ContDiff ℝ 3 (asymFn Γ' ∘ θOfTau) ∧
      (∀ τ : ℝ, (asymFn Γ' ∘ θOfTau) (τ + T) = -(asymFn Γ' ∘ θOfTau) τ) ∧
      (∀ τ : ℝ, |(asymFn Γ' ∘ θOfTau) τ| < 1) ∧
      (∀ τ : ℝ, (blaschkeFn Γ' ∘ θOfTau) τ = (1 - ((asymFn Γ' ∘ θOfTau) τ) ^ 2)⁻¹ ∧
        1 ≤ (blaschkeFn Γ' ∘ θOfTau) τ) ∧
      (∃ τ : ℝ, (blaschkeFn Γ' ∘ θOfTau) τ = 1) ∧
      (∀ τ : ℝ,
        3 * (asymFn Γ' ∘ θOfTau) τ * deriv (deriv (asymFn Γ' ∘ θOfTau)) τ -
          (deriv (asymFn Γ' ∘ θOfTau) τ) ^ 2 +
          288 / (1 - ((asymFn Γ' ∘ θOfTau) τ) ^ 2) = K₀) ∧
      0 < K' ∧
      ContDiff ℝ 1 (blaschkeFn Γ' ∘ θOfTau) ∧
      ContDiff ℝ 1 (fun τ => tauFn Γ' (conjugateAngle Γ' (θOfTau τ))) ∧
      (∀ τ₁ : ℝ,
        (blaschkeFn Γ' ∘ θOfTau) (tauFn Γ' (conjugateAngle Γ' (θOfTau τ₁))) =
          K' ^ 4 / (blaschkeFn Γ' ∘ θOfTau) τ₁) ∧
      (∀ τ₁ : ℝ,
        deriv (fun τ => tauFn Γ' (conjugateAngle Γ' (θOfTau τ))) τ₁ =
          (blaschkeFn Γ' ∘ θOfTau) τ₁ / K' ^ 2) :=
  GKT.Proofs.claim_sec6_homothety_bridge_proved hΓ hcomm

/-- Coverage C14 (Section 7 Discussion): if `P, Q ∉ γ` are distinct points whose projective
line `PQ` meets a projective oval `γ` at `X`, then `F_{P,Q} = σ_P ∘ σ_Q` fixes `X`. -/
theorem claim_sec7_intersecting_line_fixes_intersection
    {k : ℕ∞ω} {lam : Vec3 →ₗ[ℝ] ℝ} {γ : Set RP2}
    (hγ : IsProjectiveCkOval k lam γ)
    {P Q : RP2} (hPQ : P ≠ Q) (hP : P ∉ γ) (hQ : Q ∉ γ)
    (X : γ) (hX : X.1 ∈ projLineThrough P Q) :
    projChordInvolution γ P (projChordInvolution γ Q X) = X :=
  GKT.Proofs.claim_sec7_intersecting_line_fixes_intersection_proved hγ hPQ hP hQ X hX

end GKT.Paper
