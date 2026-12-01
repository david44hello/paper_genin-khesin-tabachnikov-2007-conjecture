/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Support-Function, Radon Symmetrization, and Energy Definitions

Canonical, parametrization-free definitions of the support function `h(θ)`, inverse Gauss map
`γ(θ)`, radius of curvature `R(θ) = h(θ) + h''(θ)`, width `w(θ)`, shear `m(θ)`, antipodal
curvatures `u_±(θ)`, Blaschke function `f(θ) = R̃(θ) h̃(θ)³`, normalized asymmetry `q(θ)`,
intrinsic coordinate `τ(θ)`, conservation quantity `C(θ)`, conjugate angle `θ₂(θ₁)`,
potential `Ṽ(z)`, and energy invariant `H(s)`.
-/

open scoped RealInnerProductSpace

namespace GKT

/-- Support function `h(θ) := sup_{p ∈ Γ} ⟨p, e(θ)⟩`. -/
noncomputable def supportFn (Γ : Set Plane) (θ : ℝ) : ℝ :=
  sSup ((fun p : Plane => ⟪p, eVec θ⟫) '' Γ)

/-- Inverse Gauss map `θ ↦ γ(θ)`: the unique point of `Γ` attaining `⟨p, e(θ)⟩ = h(θ)`
(for any strictly convex oval `Γ`). -/
noncomputable def invGauss (Γ : Set Plane) (θ : ℝ) : Plane := by
  classical
  exact if h : ∃ p ∈ Γ, ⟪p, eVec θ⟫ = supportFn Γ θ then Classical.choose h else 0

/-- Radius of curvature `R(θ) := h(θ) + h''(θ)`. -/
noncomputable def radiusCurv (Γ : Set Plane) (θ : ℝ) : ℝ :=
  supportFn Γ θ + deriv (deriv (supportFn Γ)) θ

/-- Width function `w(θ) := h(θ) + h(θ + π)`. -/
noncomputable def widthFn (Γ : Set Plane) (θ : ℝ) : ℝ :=
  supportFn Γ θ + supportFn Γ (θ + Real.pi)

/-- Half-width `h̃(θ) := (1/2) (h(θ) + h(θ + π))`. -/
noncomputable def halfWidth (Γ : Set Plane) (θ : ℝ) : ℝ :=
  widthFn Γ θ / 2

/-- Central symmetrization `γ̃(θ) := (1/2) (γ(θ) - γ(θ + π))`. -/
noncomputable def symCurve (Γ : Set Plane) (θ : ℝ) : Plane :=
  ((1 : ℝ) / 2) • (invGauss Γ θ - invGauss Γ (θ + Real.pi))

/-- Shear function `m(θ) := w'(θ) / w(θ)`. -/
noncomputable def shearFn (Γ : Set Plane) (θ : ℝ) : ℝ :=
  deriv (widthFn Γ) θ / widthFn Γ θ

/-- Antipodal radii of curvature `R_+(θ) := R(θ)` and `R_-(θ) := R(θ + π)`. -/
noncomputable def Rplus (Γ : Set Plane) (θ : ℝ) : ℝ := radiusCurv Γ θ
noncomputable def Rminus (Γ : Set Plane) (θ : ℝ) : ℝ := radiusCurv Γ (θ + Real.pi)

/-- Reciprocal antipodal radii of curvature `u_+(θ) = 1 / R_+(θ)` and `u_-(θ) = 1 / R_-(θ)`. -/
noncomputable def uPlus (Γ : Set Plane) (θ : ℝ) : ℝ := (Rplus Γ θ)⁻¹
noncomputable def uMinus (Γ : Set Plane) (θ : ℝ) : ℝ := (Rminus Γ θ)⁻¹

/-- Symmetric radius of curvature `R̃(θ) := (1/2) (R_+(θ) + R_-(θ))`. -/
noncomputable def Rtilde (Γ : Set Plane) (θ : ℝ) : ℝ :=
  (Rplus Γ θ + Rminus Γ θ) / 2

/-- Blaschke function `f(θ) := R̃(θ) h̃(θ)³`. -/
noncomputable def blaschkeFn (Γ : Set Plane) (θ : ℝ) : ℝ :=
  Rtilde Γ θ * (halfWidth Γ θ) ^ 3

/-- Minimum value `f_min := inf_θ f(θ)` of the Blaschke function. -/
noncomputable def blaschkeMin (Γ : Set Plane) : ℝ :=
  sInf (Set.range (blaschkeFn Γ))

/-- Normalized curvature asymmetry `q(θ) := (R_-(θ) - R_+(θ)) / (R_-(θ) + R_+(θ))`. -/
noncomputable def asymFn (Γ : Set Plane) (θ : ℝ) : ℝ :=
  (Rminus Γ θ - Rplus Γ θ) / (Rminus Γ θ + Rplus Γ θ)

/-- Intrinsic coordinate `τ(θ) := ∫_0^θ w(s)⁻² ds`, satisfying `dτ/dθ = 1 / w(θ)²`. -/
noncomputable def tauFn (Γ : Set Plane) (θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, (widthFn Γ s)⁻¹ ^ 2

/-- Intrinsic `τ`-derivative operator `ġ(θ) := w(θ)² g'(θ)`. -/
noncomputable def tauDeriv (Γ : Set Plane) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (widthFn Γ θ) ^ 2 * deriv g θ

/-- Second intrinsic `τ`-derivative `g̈ := d/dτ (dg/dτ)`. -/
noncomputable def tauDeriv2 (Γ : Set Plane) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  tauDeriv Γ (tauDeriv Γ g) θ

/-- Conserved quantity `C(θ) := 3 q q̈ - q̇² + 288 f_min / (1 - q²)`. -/
noncomputable def conservedC (Γ : Set Plane) (θ : ℝ) : ℝ :=
  3 * asymFn Γ θ * tauDeriv2 Γ (asymFn Γ) θ
    - (tauDeriv Γ (asymFn Γ) θ) ^ 2
    + 288 * blaschkeMin Γ / (1 - (asymFn Γ θ) ^ 2)

/-- Conjugate angle `θ₂(θ₁) ∈ (θ₁, θ₁ + π)` determined by `⟨γ̃(θ₁), e(θ₂)⟩ = 0`. -/
noncomputable def conjugateAngle (Γ : Set Plane) (θ₁ : ℝ) : ℝ := by
  classical
  exact if h : ∃ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + Real.pi ∧ ⟪symCurve Γ θ₁, eVec θ₂⟫ = 0 then
    Classical.choose h
  else
    θ₁ + Real.pi / 2

/-- Real-analytic potential `Ṽ(z) := 192 ∑_{n=1}^∞ z^n / (2n - 2/3)` on `(-1, 1)`. -/
noncomputable def Vtilde (z : ℝ) : ℝ :=
  192 * ∑' n : ℕ, z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)

/-- Energy invariant `H(σ, s) := 4 (s - 1) (Ṽ(σ) - Ṽ(1 - s⁻¹))`. -/
noncomputable def Hfn (σ s : ℝ) : ℝ :=
  4 * (s - 1) * (Vtilde σ - Vtilde (1 - s⁻¹))

/-- The fifth-order local invariant `I₅ = a₅ / a₂ - 2 a₃ a₄ / a₂²`. -/
noncomputable def I5 (a₂ a₃ a₄ a₅ : ℝ) : ℝ :=
  a₅ / a₂ - 2 * a₃ * a₄ / a₂ ^ 2

end GKT
