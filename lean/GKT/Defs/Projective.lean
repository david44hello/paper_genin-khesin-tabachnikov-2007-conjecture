/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# Projective and Lorentz Null-Billiard Definitions

Definitions for Corollary 1.3(a) (projective pencil involutions along a single outside line
`ℓ ⊂ ℝℙ²` and non-degenerate projective conics) and Corollary 1.3(b) (flat Lorentzian
metrics and lightlike billiard orbits inside a planar oval).
-/

open scoped ContDiff

namespace GKT

/-- Homogeneous coordinate space `ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- The real projective plane `ℝℙ²`. -/
abbrev RP2 := Projectivization ℝ Vec3

/-- Projective line `ℓ = { [v] ∈ ℝℙ² : λ(v) = 0 }` defined by a nonzero linear functional `λ`. -/
def projLine (lam : Vec3 →ₗ[ℝ] ℝ) : Set RP2 :=
  { P : RP2 | lam P.rep = 0 }

/-- The standard line at infinity `{ [x : y : 0] } ⊂ ℝℙ²`. -/
def lineAtInfinity : Set RP2 :=
  { P : RP2 | P.rep 2 = 0 }

/-- Standard affine embedding `ℝ² ↪ ℝℙ² \ lineAtInfinity`, `(x, y) ↦ [x : y : 1]`. -/
noncomputable def stdAffineEmbed (p : Plane) : RP2 :=
  Projectivization.mk ℝ ![p 0, p 1, 1] (by
    intro h
    have h2 : (![p 0, p 1, 1] : Vec3) 2 = 0 := congrFun h 2
    simp at h2)

/-- Projective transformation induced by an invertible linear map `T : ℝ³ ≃ₗ[ℝ] ℝ³`. -/
noncomputable def projTransform (T : Vec3 ≃ₗ[ℝ] Vec3) : RP2 → RP2 :=
  Projectivization.map T.toLinearMap T.injective

/-- Projective line joining two points `P, Q ∈ ℝℙ²`. -/
def projLineThrough (P Q : RP2) : Set RP2 :=
  { R : RP2 | R.rep ∈ Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3) }

/-- `γ ⊂ ℝℙ² \ ℓ` is a `C^k` strictly convex oval in the affine plane `ℝℙ² \ ℓ` if a
projective transformation sending `ℓ` to the line at infinity maps `γ` to a `C^k` strictly
convex oval in `ℝ²`. -/
def IsProjectiveCkOval (k : ℕ∞ω) (lam : Vec3 →ₗ[ℝ] ℝ) (γ : Set RP2) : Prop :=
  lam ≠ 0 ∧
  Disjoint γ (projLine lam) ∧
  ∃ (T : Vec3 ≃ₗ[ℝ] Vec3) (Γ : Set Plane),
    (∀ v : Vec3, lam v = 0 ↔ T v 2 = 0) ∧
    IsCkOval k Γ ∧
    projTransform T '' γ = stdAffineEmbed '' Γ

/-- A point `X ∈ γ` is a tangency point from `P ∈ ℓ` to `γ` if the projective line `PX`
meets `γ` only at `X`. -/
def IsProjTangencyPoint (γ : Set RP2) (P X : RP2) : Prop :=
  X ∈ γ ∧ ∀ Y ∈ γ, Y ∈ projLineThrough P X → Y = X

/-- The projective chord involution `σ_P : γ → γ` through `P ∈ ℝℙ²`: swaps the two points
of `γ` on each projective line through `P`, fixing tangency points. -/
noncomputable def projChordInvolution (γ : Set RP2) (P : RP2) (X : γ) : γ := by
  classical
  exact if h : ∃ Y ∈ γ, Y ≠ X.1 ∧ Y ∈ projLineThrough P X.1 then
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  else
    X

/-- `Q ∈ ℓ` is the projective conjugate point `Q(P)` of `P ∈ ℓ` if `Q` lies on `ℓ` and on
the projective line joining the two tangency points from `P` to `γ`. -/
def IsProjConjugatePoint (γ ℓ : Set RP2) (P Q : RP2) : Prop :=
  Q ∈ ℓ ∧ ∃ A B : RP2, A ≠ B ∧
    IsProjTangencyPoint γ P A ∧ IsProjTangencyPoint γ P B ∧
    Q ∈ projLineThrough A B

/-- A subset `γ ⊆ ℝℙ²` is a (non-degenerate) projective conic if it is the zero locus of a
non-degenerate symmetric bilinear form on `ℝ³`. -/
def IsProjectiveConic (γ : Set RP2) : Prop :=
  ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
    M.IsSymm ∧ M.det ≠ 0 ∧
    ∀ P : RP2, P ∈ γ ↔ dotProduct P.rep (M.mulVec P.rep) = 0

/-- The symmetric bilinear form `g(x, y) = α₁(x) α₂(y) + α₂(x) α₁(y)` associated to two
linear functionals `α₁, α₂ : ℝ² →ₗ[ℝ] ℝ`. -/
def lorentzForm (α₁ α₂ : Plane →ₗ[ℝ] ℝ) (x y : Plane) : ℝ :=
  α₁ x * α₂ y + α₂ x * α₁ y

/-- The polygonal lightlike billiard orbit inside `Γ` for null directions `(u, v)` starting
at `p₀ ∈ Γ`: segments are alternately parallel to `v` and to `u`, so
`p_{2k+1} = f_v(p_{2k})` and `p_{2k+2} = f_u(p_{2k+1})`. -/
noncomputable def lorentzBilliardOrbit (Γ : Set Plane) (u v : RP1) (p₀ : Γ) : ℕ → Γ
  | 0 => p₀
  | n + 1 =>
    if n % 2 = 0 then
      chordInvolution Γ v (lorentzBilliardOrbit Γ u v p₀ n)
    else
      chordInvolution Γ u (lorentzBilliardOrbit Γ u v p₀ n)

/-- A billiard orbit avoids `u`- and `v`-tangency points if none of its vertices is a
`u`-tangency point or a `v`-tangency point. -/
def OrbitAvoidsTangencies (Γ : Set Plane) (u v : RP1) (p₀ : Γ) : Prop :=
  ∀ n : ℕ,
    ¬ IsTangencyPoint Γ u (lorentzBilliardOrbit Γ u v p₀ n).1 ∧
    ¬ IsTangencyPoint Γ v (lorentzBilliardOrbit Γ u v p₀ n).1

end GKT
