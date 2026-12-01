/-
The Genin–Khesin–Tabachnikov (2007) conjecture is true
Self-contained Palomar registry Challenge (Mathlib-only imports; Theorem 1.1, Corollaries 1.2,
1.2 smooth, 1.3(a), 1.3(b), and the two unit-circle non-vacuity witnesses).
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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

open scoped ContDiff RealInnerProductSpace

namespace GKT

/-! ## Core Definitions (byte-for-byte from `GKT.Defs.Basic` and `GKT.Defs.Projective`) -/

/-- The Euclidean plane `ℝ²` equipped with its standard inner product and Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The real projective line `ℝℙ¹` of directions in the plane. -/
abbrev RP1 := Projectivization ℝ Plane

/-- Standard constructor for a point `(x, y)` in `Plane`. -/
def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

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

namespace GKT.Paper

/-! ## Non-vacuity Witnesses -/

/-- Non-vacuity witness 1: the Euclidean unit circle is a `C^∞` (hence `C^5`) strictly convex
oval and an ellipse. -/
theorem witness_unit_circle :
    IsCkOval ∞ (Metric.sphere (0 : Plane) 1) ∧
    IsCkOval 5 (Metric.sphere (0 : Plane) 1) ∧
    IsEllipse (Metric.sphere (0 : Plane) 1) := by
  sorry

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
  sorry

/-! ## Section 1: Main Results -/

/-- **Theorem 1.1 (Order-2 conjugate rigidity).**
Every `C^5` strictly convex closed curve (with no a priori assumption of positive curvature)
whose conjugate parallel-chord involutions commute (`F_{u, v(u)}² = id` for all `u ∈ ℝℙ¹`)
is an ellipse. -/
theorem thm_1_1 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) :
    IsEllipse Γ := by
  sorry

/-- **Corollary 1.2 (The Genin–Khesin–Tabachnikov conjecture).**
Every `C^5` (in particular, smooth) strictly convex closed curve such that `F_{u,v}` is
topologically (in particular, smoothly) conjugate to a circle rotation for every pair of
directions `(u, v)` is an ellipse. -/
theorem cor_1_2 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hrot : ∀ u v : RP1, IsTopologicallyConjugateToRotation Γ (chordMap Γ u v)) :
    IsEllipse Γ := by
  sorry

/-- Smooth specialization of Corollary 1.2 (`C^∞` oval, smooth conjugacy to a rotation). -/
theorem cor_1_2_smooth {Γ : Set Plane}
    (hΓ : IsCkOval ∞ Γ)
    (hrot : ∀ u v : RP1, IsSmoothlyConjugateToRotation ∞ Γ (chordMap Γ u v)) :
    IsEllipse Γ := by
  sorry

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
    IsProjectiveConic γ := by
  sorry

/-- **Corollary 1.3(b) (Lorentz null billiards).**
Let `Γ ⊂ ℝ²` be a `C^5` strictly convex closed curve. If for every direction `u`, every
lightlike `(u, v(u))`-billiard orbit that never meets a `u`- or `v(u)`-tangency point is
4-periodic, then `Γ` is an ellipse. -/
theorem cor_1_3_b {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (h4 : ∀ (u : RP1) (p₀ : Γ),
      OrbitAvoidsTangencies Γ u (conjugateDirection Γ u) p₀ →
      lorentzBilliardOrbit Γ u (conjugateDirection Γ u) p₀ 4 = p₀) :
    IsEllipse Γ := by
  sorry

end GKT.Paper
