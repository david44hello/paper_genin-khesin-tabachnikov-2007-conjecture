/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

/-!
# Core Definitions for the Genin–Khesin–Tabachnikov Conjecture

Intrinsic, parametrization-free definitions of strictly convex planar ovals, `C^k` regular
closed curves (with no a priori positive-curvature or central-symmetry assumption),
parallel-chord involutions `f_u`, two-step chord maps `F_{u,v} = f_u ∘ f_v`, conjugate
directions `v(u)`, topological/smooth conjugacy to a circle rotation, and ellipses.
-/

open scoped ContDiff RealInnerProductSpace

namespace GKT

/-- The Euclidean plane `ℝ²` equipped with its standard inner product and Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The real projective line `ℝℙ¹` of directions in the plane. -/
abbrev RP1 := Projectivization ℝ Plane

/-- Standard constructor for a point `(x, y)` in `Plane`. -/
def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- Outward unit normal vector `e(θ) = (cos θ, sin θ)`. -/
noncomputable def eVec (θ : ℝ) : Plane :=
  mkPlane (Real.cos θ) (Real.sin θ)

/-- Unit tangent vector `t(θ) = e'(θ) = (-sin θ, cos θ)`. -/
noncomputable def tVec (θ : ℝ) : Plane :=
  mkPlane (-Real.sin θ) (Real.cos θ)

/-- Planar `2 × 2` determinant `det [a, b] = a₀ b₁ - a₁ b₀`. -/
def det2 (a b : Plane) : ℝ :=
  a 0 * b 1 - a 1 * b 0

/-- A subset `Γ ⊆ ℝ²` is a strictly convex oval if it is the boundary (frontier) of a
compact strictly convex body with nonempty interior. -/
def IsOval (Γ : Set Plane) : Prop :=
  ∃ K : Set Plane, IsCompact K ∧ (interior K).Nonempty ∧ StrictConvex ℝ K ∧ Γ = frontier K

/-- A regular `C^k` periodic parametrization of a closed curve `Γ ⊆ ℝ²` (no curvature,
speed, or orientation assumption). -/
structure RegularParam (k : ℕ∞ω) (Γ : Set Plane) where
  L : ℝ
  hL : 0 < L
  γ : ℝ → Plane
  periodic : Function.Periodic γ L
  contDiff : ContDiff ℝ k γ
  regular : ∀ s, deriv γ s ≠ 0
  range_eq : Set.range γ = Γ
  injOn : Set.InjOn γ (Set.Ico 0 L)

/-- A `C^k` strictly convex closed curve (oval) in `ℝ²`, with no a priori assumption
of positive curvature, central symmetry, or fixed parametrization. -/
def IsCkOval (k : ℕ∞ω) (Γ : Set Plane) : Prop :=
  IsOval Γ ∧ Nonempty (RegularParam k Γ)

/-- Unsigned curvature `κ(t) = |det(γ'(t), γ''(t))| / ‖γ'(t)‖³` of a regular `C²` curve. -/
noncomputable def curvature (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  |det2 (deriv γ t) (deriv (deriv γ) t)| / ‖deriv γ t‖ ^ 3

/-- A subset `Γ ⊆ ℝ²` is an ellipse if it is the image of the Euclidean unit circle
under an invertible affine transformation of `ℝ²`. -/
def IsEllipse (Γ : Set Plane) : Prop :=
  ∃ T : Plane ≃ᵃ[ℝ] Plane, Γ = T '' Metric.sphere (0 : Plane) 1

/-- A point `p ∈ Γ` is a `u`-tangency point of `Γ` if the line through `p` parallel to `u`
meets `Γ` only at `p`. For a strictly convex oval, these are precisely the two points with
supporting lines parallel to `u`. -/
def IsTangencyPoint (Γ : Set Plane) (u : RP1) (p : Plane) : Prop :=
  p ∈ Γ ∧ ∀ q ∈ Γ, q - p ∈ u.submodule → q = p

/-- The parallel-chord involution `f_u : Γ → Γ` in direction `u ∈ ℝℙ¹`: sends `p ∈ Γ` to the
other point of `Γ` on the line through `p` parallel to `u` when one exists, and fixes `p`
at the two `u`-tangency points. -/
noncomputable def chordInvolution (Γ : Set Plane) (u : RP1) (p : Γ) : Γ := by
  classical
  exact if h : ∃ q ∈ Γ, q ≠ p.1 ∧ q - p.1 ∈ u.submodule then
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  else
    p

/-- The two-step parallel-chord map `F_{u,v} := f_u ∘ f_v : Γ → Γ`. -/
noncomputable def chordMap (Γ : Set Plane) (u v : RP1) : Γ → Γ :=
  chordInvolution Γ u ∘ chordInvolution Γ v

/-- `v ∈ ℝℙ¹` is the direction conjugate to `u ∈ ℝℙ¹` for `Γ`: the direction of the affine
diameter joining the two distinct `u`-tangency points of `Γ`. -/
def IsConjugateDirection (Γ : Set Plane) (u v : RP1) : Prop :=
  ∃ (A B : Plane) (hAB : A ≠ B),
    IsTangencyPoint Γ u A ∧ IsTangencyPoint Γ u B ∧
    v = Projectivization.mk ℝ (A - B) (sub_ne_zero.mpr hAB)

/-- The canonical conjugate direction `v(u) ∈ ℝℙ¹` (defined uniquely for every strictly convex
oval `Γ`). -/
noncomputable def conjugateDirection (Γ : Set Plane) (u : RP1) : RP1 := by
  classical
  exact if h : ∃ v : RP1, IsConjugateDirection Γ u v then Classical.choose h else u

/-- Order-2 conjugate rigidity hypothesis: for every direction `u ∈ ℝℙ¹` and its conjugate
direction `v = v(u)`, the chord involutions `f_u` and `f_v` commute (`F_{u,v}² = id`). -/
def HasConjugateCommutativity (Γ : Set Plane) : Prop :=
  ∀ u : RP1,
    let v := conjugateDirection Γ u
    chordMap Γ u v ∘ chordMap Γ u v = id

/-- A map `F : Γ → Γ` is topologically conjugate to a circle rotation if there exist a
homeomorphism `φ : Γ ≃ₜ Circle` and `rot ∈ Circle` with `φ (F p) = rot * φ p` for all `p`. -/
def IsTopologicallyConjugateToRotation (Γ : Set Plane) (F : Γ → Γ) : Prop :=
  ∃ (φ : Γ ≃ₜ Circle) (rot : Circle), ∀ p : Γ, φ (F p) = rot * φ p

/-- A map `F : Γ → Γ` on a `C^k` oval is smoothly (`C^k`) conjugate to a circle rotation
if there exists a `C^k` periodic parametrization `γ` of period `2π` (lifting a diffeomorphism
`ℝ / 2πℤ → Γ`) and a rotation angle `α ∈ ℝ` such that `F (γ t) = γ (t + α)` for all `t`. -/
def IsSmoothlyConjugateToRotation (k : ℕ∞ω) (Γ : Set Plane) (F : Γ → Γ) : Prop :=
  ∃ (γ : ℝ → Plane) (α : ℝ),
    Function.Periodic γ (2 * Real.pi) ∧
    ContDiff ℝ k γ ∧
    (∀ t, deriv γ t ≠ 0) ∧
    Set.range γ = Γ ∧
    Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
    ∀ t (ht : γ t ∈ Γ), (F ⟨γ t, ht⟩).1 = γ (t + α)

/-- A map `F : Γ → Γ` on an oval is an orientation-preserving circle homeomorphism if it is a
homeomorphism of `Γ` whose lift to a regular periodic parametrization `γ` of period `L > 0`
is a strictly increasing continuous map `g : ℝ → ℝ` satisfying `g (t + L) = g t + L`. -/
def IsOrientationPreservingCircleHomeo (Γ : Set Plane) (F : Γ → Γ) : Prop :=
  ∃ (e : Γ ≃ₜ Γ), (e : Γ → Γ) = F ∧
    ∃ (L : ℝ) (γ : ℝ → Plane) (g : ℝ → ℝ),
      0 < L ∧ Function.Periodic γ L ∧ Continuous γ ∧
      Set.range γ = Γ ∧ Set.InjOn γ (Set.Ico 0 L) ∧
      Continuous g ∧ StrictMono g ∧ (∀ t, g (t + L) = g t + L) ∧
      ∀ t (ht : γ t ∈ Γ), (F ⟨γ t, ht⟩).1 = γ (g t)

end GKT
