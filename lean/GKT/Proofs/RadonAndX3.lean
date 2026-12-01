/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Proofs.Lemma21
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-!
# Section 3 Sheared Graphs, Global `X³`-ODE (Lemma 3.2), and Radon Symmetrization (Proposition 4.1)

Proves:
- Coverage C07 (`claim_sec3_sheared_graphs_proved`): local `C^5` sheared graph representation
  `Y_T, Y_B` near antipodal points `A = γ(θ₀)`, `B = γ(θ₀ + π)` with local commutativity.
- Lemma 3.2 (`lem_3_2_of_lem_3_1`): global `X³`-ODE `u_+ + u_- = C w³` (parametrized on
  Lemma 3.1's `b₃ / b₂ = a₃ / a₂` compatibility).
- Proposition 4.1(a) (`prop_4_1_a_proved`): `θ₂ ∈ C⁴`, `θ₂(θ₁ + 2π) = θ₂(θ₁) + 2π`, constant
  parallelogram area `K = det[γ̃(θ₁), γ̃(θ₂)] = h̃(θ₁) h̃(θ₂) / sin(θ₂ - θ₁) > 0`.
- Proposition 4.1(b) (`prop_4_1_b_proved`): `dτ₂/dτ₁ = f(θ₁) / K²` and `f(θ₁) f(θ₂) = K⁴`.
- Proposition 4.1(c) (`prop_4_1_c_of_lem_3_2`): `f_min = (4 C)⁻¹ > 0` and
  `f(θ) = f_min / (1 - q(θ)²)`.
-/

open scoped ContDiff RealInnerProductSpace Topology

namespace GKT.Proofs

/-! ## Section 1: Calculus Helpers for Composed Derivatives -/

lemma deriv_plane_inner_const {f : ℝ → Plane} {v : Plane} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s => ⟪f s, v⟫) ⟪deriv f t, v⟫ t := by
  simpa using hf.hasDerivAt.inner ℝ (hasDerivAt_const t v)

lemma contDiff_plane_inner_const {k : ℕ∞ω} {f : ℝ → Plane} (hf : ContDiff ℝ k f) (v : Plane) :
    ContDiff ℝ k (fun s => ⟪f s, v⟫) :=
  hf.inner ℝ contDiff_const

lemma contDiffAt_deriv_of_contDiffAt {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f x) :
    ContDiffAt ℝ (n : ℕ) (deriv f) x := by
  have heq : deriv f = fun y => fderiv ℝ f y 1 := rfl
  rw [heq]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

/-- Second and third derivatives of `f ∘ g` at `0` when `g 0 = 0` and `deriv f 0 = 0`. -/
lemma deriv2_deriv3_comp_at_zero {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0)
    (hg0 : g 0 = 0) (hf1 : deriv f 0 = 0) :
    deriv (deriv (f ∘ g)) 0 = deriv (deriv f) 0 * (deriv g 0) ^ 2 ∧
    deriv (deriv (deriv (f ∘ g))) 0 =
      deriv (deriv (deriv f)) 0 * (deriv g 0) ^ 3 +
        3 * deriv (deriv f) 0 * deriv g 0 * deriv (deriv g) 0 := by
  -- Extract `C^2` and `C^1` regularity near `0`
  have hf_ev : ∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 f y := hf.eventually (by norm_num)
  have hg_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 g x := hg.eventually (by norm_num)
  have hg_cont : ContinuousAt g 0 := hg.continuousAt
  have hfg_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 f (g x) := by
    have : { y | ContDiffAt ℝ 3 f y } ∈ 𝓝 (g 0) := by rw [hg0]; exact hf_ev
    exact hg_cont.eventually this
  -- First derivative identity near `0`
  have hd1_ev : deriv (f ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun x => deriv f (g x) * deriv g x := by
    filter_upwards [hg_ev, hfg_ev] with x hgx hfgx
    have h1 := (hfgx.differentiableAt (by norm_num)).hasDerivAt
    have h2 := (hgx.differentiableAt (by norm_num)).hasDerivAt
    exact (h1.comp x h2).deriv
  -- Second derivative identity near `0`
  have hcd_f1 : ContDiffAt ℝ 2 (deriv f) 0 := contDiffAt_deriv_of_contDiffAt (n := 2) hf
  have hcd_g1 : ContDiffAt ℝ 2 (deriv g) 0 := contDiffAt_deriv_of_contDiffAt (n := 2) hg
  have hcd_f2 : ContDiffAt ℝ 1 (deriv (deriv f)) 0 := contDiffAt_deriv_of_contDiffAt (n := 1) hcd_f1
  have hcd_g2 : ContDiffAt ℝ 1 (deriv (deriv g)) 0 := contDiffAt_deriv_of_contDiffAt (n := 1) hcd_g1
  have hf1_ev : ∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (deriv f) y := hcd_f1.eventually (by norm_num)
  have hg1_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (deriv g) x := hcd_g1.eventually (by norm_num)
  have hfg1_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (deriv f) (g x) := by
    have : { y | ContDiffAt ℝ 2 (deriv f) y } ∈ 𝓝 (g 0) := by rw [hg0]; exact hf1_ev
    exact hg_cont.eventually this
  have hd2_ev : deriv (deriv (f ∘ g)) =ᶠ[𝓝 (0 : ℝ)]
      fun x => deriv (deriv f) (g x) * (deriv g x) ^ 2 + deriv f (g x) * deriv (deriv g) x := by
    have hd1_congr : deriv (deriv (f ∘ g)) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun x => deriv f (g x) * deriv g x) :=
      Filter.EventuallyEq.deriv hd1_ev
    filter_upwards [hd1_congr, hg_ev, hg1_ev, hfg1_ev] with x hcongr hgx hg1x hfg1x
    rw [hcongr]
    have h1 : HasDerivAt (fun y => deriv f (g y)) (deriv (deriv f) (g x) * deriv g x) x :=
      (hfg1x.differentiableAt (by norm_num)).hasDerivAt.comp x
        (hgx.differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
      (hg1x.differentiableAt (by norm_num)).hasDerivAt
    have hmul : HasDerivAt (fun y => deriv f (g y) * deriv g y)
        (deriv (deriv f) (g x) * deriv g x * deriv g x + deriv f (g x) * deriv (deriv g) x) x :=
      h1.mul h2
    rw [hmul.deriv]
    ring
  have hd2_0 : deriv (deriv (f ∘ g)) 0 = deriv (deriv f) 0 * (deriv g 0) ^ 2 := by
    rw [hd2_ev.eq_of_nhds, hg0, hf1]
    ring
  -- Third derivative at `0`
  have hd3_0 : deriv (deriv (deriv (f ∘ g))) 0 =
      deriv (deriv (deriv f)) 0 * (deriv g 0) ^ 3 +
        3 * deriv (deriv f) 0 * deriv g 0 * deriv (deriv g) 0 := by
    have h_f2g : HasDerivAt (fun x => deriv (deriv f) (g x))
        (deriv (deriv (deriv f)) 0 * deriv g 0) 0 := by
      have h1 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) 0) (g 0) := by
        rw [hg0]; exact (hcd_f2.differentiableAt (by norm_num)).hasDerivAt
      exact h1.comp 0 (hg.differentiableAt (by norm_num)).hasDerivAt
    have h_g1sq : HasDerivAt (fun x => (deriv g x) ^ 2)
        (2 * deriv g 0 * deriv (deriv g) 0) 0 := by
      have h1 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
        (hcd_g1.differentiableAt (by norm_num)).hasDerivAt
      have hpow := h1.pow 2
      convert hpow using 1
      ring
    have h_term1 := h_f2g.mul h_g1sq
    have h_f1g : HasDerivAt (fun x => deriv f (g x)) (deriv (deriv f) 0 * deriv g 0) 0 := by
      have h1 : HasDerivAt (deriv f) (deriv (deriv f) 0) (g 0) := by
        rw [hg0]; exact (hcd_f1.differentiableAt (by norm_num)).hasDerivAt
      exact h1.comp 0 (hg.differentiableAt (by norm_num)).hasDerivAt
    have h_g2 : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) 0) 0 :=
      (hcd_g2.differentiableAt (by norm_num)).hasDerivAt
    have h_term2 := h_f1g.mul h_g2
    have hsum := h_term1.add h_term2
    have hd3_has := hsum.congr_of_eventuallyEq hd2_ev
    rw [hd3_has.deriv, hg0, hf1]
    ring
  exact ⟨hd2_0, hd3_0⟩

/-! ## Section 2: Coverage C07 — Local `C^5` Sheared Graph Representation -/

/-- Full sheared-graph data near `A = invGauss Γ θ₀` and `B = invGauss Γ (θ₀ + π)`, including
explicit `invGauss`-to-graph formulas near `φ = 0` for computing `a₃ / a₂` and `b₃ / b₂`. -/
lemma sheared_graphs_construction {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) (θ₀ : ℝ) :
    let A := invGauss Γ θ₀
    let B := invGauss Γ (θ₀ + Real.pi)
    let m₀ := shearFn Γ θ₀
    let w₀ := widthFn Γ θ₀
    A - B = (2 : ℝ) • symCurve Γ θ₀ ∧
    A - B = deriv (widthFn Γ) θ₀ • tVec θ₀ + w₀ • eVec θ₀ ∧
    ∃ (Y_T Y_B : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      ContDiffAt ℝ 5 Y_T 0 ∧ ContDiffAt ℝ 5 Y_B 0 ∧
      Y_T 0 = 0 ∧ deriv Y_T 0 = 0 ∧ deriv (deriv Y_T) 0 = uPlus Γ θ₀ ∧
      Y_B 0 = 0 ∧ deriv Y_B 0 = 0 ∧ deriv (deriv Y_B) 0 = uMinus Γ θ₀ ∧
      (∀ X : ℝ, |X| < δ →
        A + (X - m₀ * Y_T X) • tVec θ₀ + (-Y_T X) • eVec θ₀ ∈ Γ ∧
        A + (X + m₀ * (-w₀ + Y_B X)) • tVec θ₀ + (-w₀ + Y_B X) • eVec θ₀ ∈ Γ) ∧
      (∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ → Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) ∧
      (∀ᶠ φ in 𝓝 (0 : ℝ),
        Y_T (⟪invGauss Γ (θ₀ + φ) - A, tVec θ₀⟫ - m₀ * ⟪invGauss Γ (θ₀ + φ) - A, eVec θ₀⟫) =
          -⟪invGauss Γ (θ₀ + φ) - A, eVec θ₀⟫) ∧
      (∀ᶠ φ in 𝓝 (0 : ℝ),
        Y_B (⟪invGauss Γ (θ₀ + Real.pi + φ) - B, tVec θ₀⟫ -
              m₀ * ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫) =
          ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫) := by
  intro A B m₀ w₀
  rcases exists_oriented_arclength (n := 3) hΓ with ⟨O⟩
  have hpos := orientedArcLength_deriv_θ_pos hΓ.1 hcomm O
  rcases regularity_of_orientedArcLength hΓ.1 O hpos with
    ⟨_, _, hinvG_cd, _, hsupp_cd, hR_eq, _, _⟩
  -- Part 1: `A - B = 2 • symCurve Γ θ₀ = w'(θ₀) t(θ₀) + w(θ₀) e(θ₀)`
  have hAB_sym : A - B = (2 : ℝ) • symCurve Γ θ₀ := by
    simp only [A, B, symCurve, smul_smul]; norm_num
  have hAB_decomp : A - B = deriv (widthFn Γ) θ₀ • tVec θ₀ + w₀ • eVec θ₀ := by
    have hhw : symCurve Γ θ₀ = halfWidth Γ θ₀ • eVec θ₀ + deriv (halfWidth Γ) θ₀ • tVec θ₀ :=
      symCurve_eq_halfWidth_decomp hΓ.1 θ₀
    have hw_diff : DifferentiableAt ℝ (widthFn Γ) θ₀ :=
      ((claim_sec2_setup_properties_proved hΓ hcomm).2.2.1.differentiable (by norm_num)).differentiableAt
    have hdhw : deriv (halfWidth Γ) θ₀ = deriv (widthFn Γ) θ₀ / 2 := by
      have h1 : HasDerivAt (halfWidth Γ) (deriv (widthFn Γ) θ₀ / 2) θ₀ :=
        hw_diff.hasDerivAt.div_const 2
      exact h1.deriv
    rw [hAB_sym, hhw, hdhw, smul_add, smul_smul, smul_smul]
    have h1 : (2 : ℝ) * halfWidth Γ θ₀ = w₀ := by simp [w₀, halfWidth]; ring
    have h2 : (2 : ℝ) * (deriv (widthFn Γ) θ₀ / 2) = deriv (widthFn Γ) θ₀ := by ring
    rw [h1, h2, add_comm]
  -- Define `C^5` sheared coordinate functions along arc-length `O.param.γ`
  let γ : ℝ → Plane := O.param.γ
  have hγ_cd : ContDiff ℝ 5 γ := O.param.contDiff
  have hγ_mem : ∀ s, γ s ∈ Γ := fun s => O.param.range_eq.subset (Set.mem_range_self s)
  let dx : ℝ → ℝ := fun s => ⟪γ s - A, tVec θ₀⟫
  let dy : ℝ → ℝ := fun s => ⟪γ s - A, eVec θ₀⟫
  let Xf : ℝ → ℝ := fun s => dx s - m₀ * dy s
  have hdx_cd : ContDiff ℝ 5 dx := (hγ_cd.sub contDiff_const).inner ℝ contDiff_const
  have hdy_cd : ContDiff ℝ 5 dy := (hγ_cd.sub contDiff_const).inner ℝ contDiff_const
  have hXf_cd : ContDiff ℝ 5 Xf := hdx_cd.sub (contDiff_const.mul hdy_cd)
  -- First and second derivatives of `dx`, `dy`, `Xf` along `γ`
  have hdx_d1 : ∀ s, HasDerivAt dx ⟪tVec (O.θ s), tVec θ₀⟫ s := by
    intro s
    have h1 := ((hγ_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt.sub
      (hasDerivAt_const s A)).inner ℝ (hasDerivAt_const s (tVec θ₀))
    simp only [sub_zero, inner_zero_right, zero_add] at h1
    change HasDerivAt dx ⟪deriv O.param.γ s, tVec θ₀⟫ s at h1
    rwa [O.deriv_eq_tVec s] at h1
  have hdy_d1 : ∀ s, HasDerivAt dy ⟪tVec (O.θ s), eVec θ₀⟫ s := by
    intro s
    have h1 := ((hγ_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt.sub
      (hasDerivAt_const s A)).inner ℝ (hasDerivAt_const s (eVec θ₀))
    simp only [sub_zero, inner_zero_right, zero_add] at h1
    change HasDerivAt dy ⟪deriv O.param.γ s, eVec θ₀⟫ s at h1
    rwa [O.deriv_eq_tVec s] at h1
  have hdy_d2 : ∀ s, HasDerivAt (deriv dy) (-(deriv O.θ s * Real.cos (O.θ s - θ₀))) s := by
    intro s
    have hdy_eq : deriv dy = fun t => Real.sin (θ₀ - O.θ t) := by
      ext t; rw [(hdy_d1 t).deriv, tVec_inner_eVec']
    rw [hdy_eq]
    have hθ_d : HasDerivAt O.θ (deriv O.θ s) s :=
      (O.θ_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hsub_d : HasDerivAt (fun t => θ₀ - O.θ t) (-deriv O.θ s) s := by
      have h := (hasDerivAt_const s θ₀).sub hθ_d
      rw [zero_sub] at h
      exact h
    have hsin_d : HasDerivAt (fun t => Real.sin (θ₀ - O.θ t)) (Real.cos (θ₀ - O.θ s) * -deriv O.θ s) s :=
      hsub_d.sin
    have hcos_eq : Real.cos (θ₀ - O.θ s) * -deriv O.θ s = -(deriv O.θ s * Real.cos (O.θ s - θ₀)) := by
      rw [← Real.cos_neg (O.θ s - θ₀), show -(O.θ s - θ₀) = θ₀ - O.θ s by ring]; ring
    rwa [hcos_eq] at hsin_d
  -- Top arc around `s_T = O.ℓ θ₀`
  set s_T := O.ℓ θ₀
  have hγT : γ s_T = A := (O.invGauss_eq θ₀).symm
  have hθT : O.θ s_T = θ₀ := O.ℓ_right θ₀
  have hdxT : dx s_T = 0 := by simp [dx, hγT]
  have hdyT : dy s_T = 0 := by simp [dy, hγT]
  have hXT0 : Xf s_T = 0 := by simp [Xf, hdxT, hdyT]
  have hXfT_d : HasDerivAt Xf 1 s_T := by
    have h1 := (hdx_d1 s_T).sub ((hdy_d1 s_T).const_mul m₀)
    rw [hθT, tVec_inner_self, tVec_inner_eVec, mul_zero, sub_zero] at h1
    exact h1
  have hXfT_at : ContDiffAt ℝ 5 Xf s_T := hXf_cd.contDiffAt
  let fT' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hXfT_fd : HasFDerivAt Xf (fT' : ℝ →L[ℝ] ℝ) s_T := by
    convert hXfT_d.hasFDerivAt using 1; ext; simp [fT']
  have h5ne0 : (5 : ℕ∞ω) ≠ 0 := by norm_num
  let φT := hXfT_at.toOpenPartialHomeomorph Xf hXfT_fd h5ne0
  let sTop : ℝ → ℝ := hXfT_at.localInverse hXfT_fd h5ne0
  have hsTop_cd : ContDiffAt ℝ 5 sTop 0 := by
    rw [← hXT0]; exact hXfT_at.to_localInverse hXfT_fd h5ne0
  have hsTop0 : sTop 0 = s_T := by
    rw [← hXT0]
    exact φT.left_inv (hXfT_at.mem_toOpenPartialHomeomorph_source hXfT_fd h5ne0)
  have hsTop_right : ∀ᶠ x in 𝓝 (0 : ℝ), Xf (sTop x) = x := by
    have hmem : (0 : ℝ) ∈ φT.target := by
      rw [← hXT0]; exact hXfT_at.image_mem_toOpenPartialHomeomorph_target hXfT_fd h5ne0
    filter_upwards [φT.open_target.mem_nhds hmem] with x hx
    exact φT.right_inv hx
  have hsTop_left : ∀ᶠ s in 𝓝 s_T, sTop (Xf s) = s := by
    have hmem : s_T ∈ φT.source := hXfT_at.mem_toOpenPartialHomeomorph_source hXfT_fd h5ne0
    filter_upwards [φT.open_source.mem_nhds hmem] with s hs
    exact φT.left_inv hs
  have hsTop_d1 : HasDerivAt sTop 1 0 := by
    have h1 := HasDerivAt.of_local_left_inverse hsTop_cd.continuousAt
      (by rwa [hsTop0] : HasDerivAt Xf 1 (sTop 0)) one_ne_zero hsTop_right
    simpa using h1
  let Y_T : ℝ → ℝ := fun x => -dy (sTop x)
  have hYT_cd : ContDiffAt ℝ 5 Y_T 0 := (hdy_cd.contDiffAt.comp 0 hsTop_cd).neg
  have hYT0 : Y_T 0 = 0 := by simp [Y_T, hsTop0, hdyT]
  have hYT_d1 : HasDerivAt Y_T 0 0 := by
    have h1 : HasDerivAt dy 0 (sTop 0) := by
      rw [hsTop0]; simpa [hθT, tVec_inner_eVec] using hdy_d1 s_T
    have h2 : HasDerivAt Y_T (-(0 * 1)) 0 := (h1.comp 0 hsTop_d1).neg
    simpa only [mul_one, neg_zero] using h2
  have hYT_d2 : deriv (deriv Y_T) 0 = uPlus Γ θ₀ := by
    -- Differentiate `deriv Y_T x = -(deriv dy (sTop x) * deriv sTop x)` near `0`
    have hsTop_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 5 sTop x := hsTop_cd.eventually (by norm_num)
    have hderiv_ev : deriv Y_T =ᶠ[𝓝 (0 : ℝ)] fun x => -(deriv dy (sTop x) * deriv sTop x) := by
      filter_upwards [hsTop_ev] with x hx
      have hd_dy := (hdy_cd.differentiable (by norm_num)).differentiableAt (x := sTop x).hasDerivAt
      have hd_s := (hx.differentiableAt (by norm_num)).hasDerivAt
      exact ((hd_dy.comp x hd_s).neg).deriv
    have h1 : HasDerivAt (fun x => deriv dy (sTop x)) (-deriv O.θ s_T) 0 := by
      have ha : HasDerivAt (deriv dy) (-deriv O.θ s_T) (sTop 0) := by
        rw [hsTop0]; simpa [hθT] using hdy_d2 s_T
      have hc : HasDerivAt (fun x => deriv dy (sTop x)) (-deriv O.θ s_T * 1) 0 := ha.comp 0 hsTop_d1
      rwa [mul_one] at hc
    have h2 : HasDerivAt (deriv sTop) (deriv (deriv sTop) 0) 0 := by
      have hcd1 : ContDiffAt ℝ 4 (deriv sTop) 0 := contDiffAt_deriv_of_contDiffAt (n := 4) hsTop_cd
      exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
    have hmul := (h1.mul h2).neg
    have hdy_d1_0 : deriv dy (sTop 0) = 0 := by
      rw [hsTop0, (hdy_d1 s_T).deriv, hθT, tVec_inner_eVec]
    have hsTop_d1_0 : deriv sTop 0 = 1 := hsTop_d1.deriv
    have hd2_has := hmul.congr_of_eventuallyEq hderiv_ev
    rw [hd2_has.deriv, hdy_d1_0, hsTop_d1_0]
    simp only [zero_mul, add_zero, mul_one, neg_neg]
    unfold uPlus Rplus
    rw [hR_eq θ₀, inv_inv]
  -- Bottom arc around `s_B = O.ℓ (θ₀ + π)`
  set s_B := O.ℓ (θ₀ + Real.pi)
  have hγB : γ s_B = B := (O.invGauss_eq (θ₀ + Real.pi)).symm
  have hθB : O.θ s_B = θ₀ + Real.pi := O.ℓ_right (θ₀ + Real.pi)
  have hBA : B - A = -deriv (widthFn Γ) θ₀ • tVec θ₀ + (-w₀) • eVec θ₀ := by
    have h1 : B - A = -(A - B) := by abel
    rw [h1, hAB_decomp, neg_add, ← neg_smul, ← neg_smul]
  have hdxB : dx s_B = -deriv (widthFn Γ) θ₀ := by
    simp only [dx, hγB, hBA, inner_add_left, inner_smul_left, tVec_inner_self, eVec_inner_tVec,
      conj_trivial]
    ring
  have hdyB : dy s_B = -w₀ := by
    simp only [dy, hγB, hBA, inner_add_left, inner_smul_left, tVec_inner_eVec, eVec_inner_self,
      conj_trivial]
    ring
  have hw0_pos : 0 < w₀ := widthFn_pos hΓ.1 θ₀
  have hXB0 : Xf s_B = 0 := by
    have hwne : widthFn Γ θ₀ ≠ 0 := ne_of_gt hw0_pos
    simp only [Xf, hdxB, hdyB, m₀, shearFn, w₀]
    field_simp [hwne]
    ring
  have hXfB_d : HasDerivAt Xf (-1) s_B := by
    have h1 : HasDerivAt Xf (⟪tVec (O.θ s_B), tVec θ₀⟫ - m₀ * ⟪tVec (O.θ s_B), eVec θ₀⟫) s_B :=
      (hdx_d1 s_B).sub ((hdy_d1 s_B).const_mul m₀)
    have hval : ⟪tVec (O.θ s_B), tVec θ₀⟫ - m₀ * ⟪tVec (O.θ s_B), eVec θ₀⟫ = -1 := by
      rw [hθB, tVec_add_pi, inner_neg_left, inner_neg_left, tVec_inner_self, tVec_inner_eVec]; ring
    rwa [hval] at h1
  have hXfB_at : ContDiffAt ℝ 5 Xf s_B := hXf_cd.contDiffAt
  let fB' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  have hXfB_fd : HasFDerivAt Xf (fB' : ℝ →L[ℝ] ℝ) s_B := by
    convert hXfB_d.hasFDerivAt using 1; ext; simp [fB']
  let φB := hXfB_at.toOpenPartialHomeomorph Xf hXfB_fd h5ne0
  let sBot : ℝ → ℝ := hXfB_at.localInverse hXfB_fd h5ne0
  have hsBot_cd : ContDiffAt ℝ 5 sBot 0 := by
    rw [← hXB0]; exact hXfB_at.to_localInverse hXfB_fd h5ne0
  have hsBot0 : sBot 0 = s_B := by
    rw [← hXB0]
    exact φB.left_inv (hXfB_at.mem_toOpenPartialHomeomorph_source hXfB_fd h5ne0)
  have hsBot_right : ∀ᶠ x in 𝓝 (0 : ℝ), Xf (sBot x) = x := by
    have hmem : (0 : ℝ) ∈ φB.target := by
      rw [← hXB0]; exact hXfB_at.image_mem_toOpenPartialHomeomorph_target hXfB_fd h5ne0
    filter_upwards [φB.open_target.mem_nhds hmem] with x hx
    exact φB.right_inv hx
  have hsBot_left : ∀ᶠ s in 𝓝 s_B, sBot (Xf s) = s := by
    have hmem : s_B ∈ φB.source := hXfB_at.mem_toOpenPartialHomeomorph_source hXfB_fd h5ne0
    filter_upwards [φB.open_source.mem_nhds hmem] with s hs
    exact φB.left_inv hs
  have hsBot_d1 : HasDerivAt sBot (-1) 0 := by
    have h1 := HasDerivAt.of_local_left_inverse hsBot_cd.continuousAt
      (by rwa [hsBot0] : HasDerivAt Xf (-1) (sBot 0)) (by norm_num) hsBot_right
    simpa using h1
  let Y_B : ℝ → ℝ := fun x => dy (sBot x) + w₀
  have hYB_cd : ContDiffAt ℝ 5 Y_B 0 := (hdy_cd.contDiffAt.comp 0 hsBot_cd).add contDiffAt_const
  have hYB0 : Y_B 0 = 0 := by simp [Y_B, hsBot0, hdyB]
  have hYB_d1 : HasDerivAt Y_B 0 0 := by
    have h1 : HasDerivAt dy 0 (sBot 0) := by
      rw [hsBot0]; simpa [hθB, tVec_add_pi, inner_neg_left, tVec_inner_eVec] using hdy_d1 s_B
    have h2 := (h1.comp 0 hsBot_d1).add_const w₀
    simpa [Y_B] using h2
  have hYB_d2 : deriv (deriv Y_B) 0 = uMinus Γ θ₀ := by
    have hsBot_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 5 sBot x := hsBot_cd.eventually (by norm_num)
    have hderiv_ev : deriv Y_B =ᶠ[𝓝 (0 : ℝ)] fun x => deriv dy (sBot x) * deriv sBot x := by
      filter_upwards [hsBot_ev] with x hx
      have hd_dy := (hdy_cd.differentiable (by norm_num)).differentiableAt (x := sBot x).hasDerivAt
      have hd_s := (hx.differentiableAt (by norm_num)).hasDerivAt
      exact ((hd_dy.comp x hd_s).add_const w₀).deriv
    have h1 : HasDerivAt (fun x => deriv dy (sBot x)) (-deriv O.θ s_B) 0 := by
      have ha : HasDerivAt (deriv dy) (deriv O.θ s_B) (sBot 0) := by
        rw [hsBot0]
        have h := hdy_d2 s_B
        rw [hθB, show θ₀ + Real.pi - θ₀ = Real.pi by ring, Real.cos_pi] at h
        simpa using h
      have hc : HasDerivAt (fun x => deriv dy (sBot x)) (deriv O.θ s_B * -1) 0 := ha.comp 0 hsBot_d1
      rwa [mul_neg_one] at hc
    have h2 : HasDerivAt (deriv sBot) (deriv (deriv sBot) 0) 0 := by
      have hcd1 : ContDiffAt ℝ 4 (deriv sBot) 0 := contDiffAt_deriv_of_contDiffAt (n := 4) hsBot_cd
      exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
    have hmul := h1.mul h2
    have hdy_d1_0 : deriv dy (sBot 0) = 0 := by
      rw [hsBot0, (hdy_d1 s_B).deriv, hθB, tVec_add_pi, inner_neg_left, tVec_inner_eVec, neg_zero]
    have hsBot_d1_0 : deriv sBot 0 = -1 := hsBot_d1.deriv
    have hd2_has := hmul.congr_of_eventuallyEq hderiv_ev
    rw [hd2_has.deriv, hdy_d1_0, hsBot_d1_0]
    simp only [zero_mul, add_zero, mul_neg, mul_one, neg_neg]
    unfold uMinus Rminus
    rw [hR_eq (θ₀ + Real.pi), inv_inv]
  -- Choose `δ > 0` where `Xf (sTop x) = x`, `Xf (sBot x) = x`, and `Y_T x + Y_B x < w₀`
  have hev_sep : ∀ᶠ x in 𝓝 (0 : ℝ), Y_T x + Y_B x < w₀ := by
    have hcont : ContinuousAt (fun x => Y_T x + Y_B x) 0 :=
      hYT_cd.continuousAt.add hYB_cd.continuousAt
    have h0 : Y_T 0 + Y_B 0 < w₀ := by rw [hYT0, hYB0]; linarith
    exact hcont.eventually (Iio_mem_nhds h0)
  have hev_all : ∀ᶠ x in 𝓝 (0 : ℝ),
      Xf (sTop x) = x ∧ Xf (sBot x) = x ∧ Y_T x + Y_B x < w₀ :=
    hsTop_right.and (hsBot_right.and hev_sep)
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨δ, hδ_pos, hδ_prop⟩
  -- Point-on-curve formulas for `|X| < δ`
  have hpts_eq : ∀ X : ℝ, |X| < δ →
      γ (sTop X) = A + (X - m₀ * Y_T X) • tVec θ₀ + (-Y_T X) • eVec θ₀ ∧
      γ (sBot X) = A + (X + m₀ * (-w₀ + Y_B X)) • tVec θ₀ + (-w₀ + Y_B X) • eVec θ₀ := by
    intro X hX
    have hsp := hδ_prop (y := X) (by simpa [Real.dist_eq] using hX)
    constructor
    · have hdecomp := plane_decomp (γ (sTop X) - A) θ₀
      have hdy_eq : ⟪γ (sTop X) - A, eVec θ₀⟫ = -Y_T X := by simp [Y_T, dy]
      have hdx_eq : ⟪γ (sTop X) - A, tVec θ₀⟫ = X - m₀ * Y_T X := by
        have h1 : dx (sTop X) - m₀ * dy (sTop X) = X := hsp.1
        change dx (sTop X) = X - m₀ * (-dy (sTop X))
        linarith
      rw [hdy_eq, hdx_eq] at hdecomp
      calc γ (sTop X) = A + (γ (sTop X) - A) := by abel
        _ = A + ((-Y_T X) • eVec θ₀ + (X - m₀ * Y_T X) • tVec θ₀) := by rw [hdecomp]
        _ = A + (X - m₀ * Y_T X) • tVec θ₀ + (-Y_T X) • eVec θ₀ := by abel
    · have hdecomp := plane_decomp (γ (sBot X) - A) θ₀
      have hdy_eq : ⟪γ (sBot X) - A, eVec θ₀⟫ = -w₀ + Y_B X := by simp [Y_B, dy]
      have hdx_eq : ⟪γ (sBot X) - A, tVec θ₀⟫ = X + m₀ * (-w₀ + Y_B X) := by
        have h1 : dx (sBot X) - m₀ * dy (sBot X) = X := hsp.2.1
        change dx (sBot X) = X + m₀ * (-w₀ + (dy (sBot X) + w₀))
        linarith
      rw [hdy_eq, hdx_eq] at hdecomp
      calc γ (sBot X) = A + (γ (sBot X) - A) := by abel
        _ = A + ((-w₀ + Y_B X) • eVec θ₀ + (X + m₀ * (-w₀ + Y_B X)) • tVec θ₀) := by rw [hdecomp]
        _ = A + (X + m₀ * (-w₀ + Y_B X)) • tVec θ₀ + (-w₀ + Y_B X) • eVec θ₀ := by abel
  -- Commutativity implies `Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂` for `|X₁|, |X₂| < δ`
  have hcomm_Y : ∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ → Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂ := by
    intro X₁ X₂ hX1 hX2 hYT_eq
    by_cases hxeq : X₁ = X₂
    · rw [hxeq]
    · let u := Projectivization.mk ℝ (tVec θ₀) (tVec_ne_zero θ₀)
      let v := conjugateDirection Γ u
      have hv_eq : v = Projectivization.mk ℝ (A - B) (sub_ne_zero.mpr (invGauss_ne_antipodal hΓ.1 θ₀)) := by
        have h1 : v = Projectivization.mk ℝ (symCurve Γ θ₀) (symCurve_ne_zero hΓ.1 θ₀) :=
          conjugateDirection_tVec_eq hΓ.1 θ₀
        rw [h1, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 ((1 : ℝ) / 2) (by norm_num), ?_⟩
        simp only [Units.smul_def, Units.val_mk0, hAB_sym, smul_smul]; norm_num
      have hdir_v : m₀ • tVec θ₀ + eVec θ₀ ∈ v.submodule := by
        rw [hv_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton]
        refine ⟨w₀⁻¹, ?_⟩
        rw [hAB_decomp, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hw0_pos), one_smul]
        congr 1; simp [m₀, shearFn, w₀, div_eq_inv_mul]
      -- `f_v` maps `P_T X` to `P_B X` for every `|X| < δ`
      have hfv_pair : ∀ X (hX : |X| < δ),
          chordInvolution Γ v ⟨γ (sTop X), hγ_mem _⟩ = ⟨γ (sBot X), hγ_mem _⟩ := by
        intro X hX
        have hsp := hδ_prop (y := X) (by simpa [Real.dist_eq] using hX)
        have hp := hpts_eq X hX
        have hdiff : γ (sBot X) - γ (sTop X) =
            (-w₀ + Y_B X + Y_T X) • (m₀ • tVec θ₀ + eVec θ₀) := by
          rw [hp.1, hp.2]
          module
        have hsub : γ (sBot X) - γ (sTop X) ∈ v.submodule := by
          rw [hdiff]; exact v.submodule.smul_mem _ hdir_v
        have hne_pt : (⟨γ (sBot X), hγ_mem _⟩ : Γ) ≠ ⟨γ (sTop X), hγ_mem _⟩ := by
          intro h
          have heq := congrArg (fun p : Γ => ⟪p.1, eVec θ₀⟫) h
          simp only [hp.1, hp.2, inner_add_left, inner_smul_left, tVec_inner_eVec, eVec_inner_self,
            conj_trivial, mul_zero, add_zero, mul_one] at heq
          linarith [hsp.2.2]
        exact (chordInvolution_spec hΓ.1 v ⟨γ (sTop X), hγ_mem _⟩).2.2
          ⟨γ (sBot X), hγ_mem _⟩ hne_pt hsub
      -- `f_u` maps `P_T X₁` to `P_T X₂`
      have hfu_top : chordInvolution Γ u ⟨γ (sTop X₁), hγ_mem _⟩ = ⟨γ (sTop X₂), hγ_mem _⟩ := by
        have hp1 := (hpts_eq X₁ hX1).1
        have hp2 := (hpts_eq X₂ hX2).1
        have hdiff : γ (sTop X₂) - γ (sTop X₁) = (X₂ - X₁) • tVec θ₀ := by
          rw [hp1, hp2, hYT_eq]; module
        have hsub : γ (sTop X₂) - γ (sTop X₁) ∈ u.submodule := by
          rw [hdiff, Projectivization.submodule_mk, Submodule.mem_span_singleton]
          exact ⟨X₂ - X₁, rfl⟩
        have hne_pt : (⟨γ (sTop X₂), hγ_mem _⟩ : Γ) ≠ ⟨γ (sTop X₁), hγ_mem _⟩ := by
          intro h
          have heq := congrArg (fun p : Γ => ⟪p.1, tVec θ₀⟫) h
          simp only [hp1, hp2, hYT_eq, inner_add_left, inner_smul_left, tVec_inner_self,
            eVec_inner_tVec, conj_trivial, mul_zero, add_zero, mul_one] at heq
          exact hxeq (by linarith)
        exact (chordInvolution_spec hΓ.1 u ⟨γ (sTop X₁), hγ_mem _⟩).2.2
          ⟨γ (sTop X₂), hγ_mem _⟩ hne_pt hsub
      -- Commutativity `f_u (f_v P_T X₁) = f_v (f_u P_T X₁)` gives `f_u P_B X₁ = P_B X₂`
      have hcomm_u := (claim_conjugate_2cycle_and_mutual_proved
        ⟨hΓ.1, ⟨⟨O.param.L, O.param.hL, O.param.γ, O.param.periodic,
          O.param.contDiff.of_le (by norm_num), O.param.regular, O.param.range_eq,
          O.param.injOn⟩⟩⟩ u).2.2.2.2.1.mp (hcomm u)
      have hfu_bot : chordInvolution Γ u ⟨γ (sBot X₁), hγ_mem _⟩ = ⟨γ (sBot X₂), hγ_mem _⟩ := by
        have h1 := congrFun hcomm_u ⟨γ (sTop X₁), hγ_mem _⟩
        simp only [Function.comp_apply] at h1
        rw [hfv_pair X₁ hX1, hfu_top, hfv_pair X₂ hX2] at h1
        exact h1
      have hsub_bot : γ (sBot X₂) - γ (sBot X₁) ∈ u.submodule := by
        have hsp := (chordInvolution_spec hΓ.1 u ⟨γ (sBot X₁), hγ_mem _⟩).1
        rw [hfu_bot] at hsp
        exact hsp
      rw [mem_tVec_submodule_iff, inner_sub_left] at hsub_bot
      have hp1 := (hpts_eq X₁ hX1).2
      have hp2 := (hpts_eq X₂ hX2).2
      simp only [hp1, hp2, inner_add_left, inner_smul_left, tVec_inner_eVec, eVec_inner_self,
        conj_trivial, mul_zero, add_zero, mul_one] at hsub_bot
      linarith
  -- Local `invGauss`-to-graph identities near `φ = 0`
  have hinv_top : ∀ᶠ φ in 𝓝 (0 : ℝ),
      Y_T (⟪invGauss Γ (θ₀ + φ) - A, tVec θ₀⟫ - m₀ * ⟪invGauss Γ (θ₀ + φ) - A, eVec θ₀⟫) =
        -⟪invGauss Γ (θ₀ + φ) - A, eVec θ₀⟫ := by
    have hcont : ContinuousAt (fun φ => O.ℓ (θ₀ + φ)) 0 :=
      O.ℓ_cont.continuousAt.comp (continuous_const.add continuous_id).continuousAt
    have h0 : O.ℓ (θ₀ + 0) = s_T := by simp [s_T]
    have hev : ∀ᶠ φ in 𝓝 (0 : ℝ), sTop (Xf (O.ℓ (θ₀ + φ))) = O.ℓ (θ₀ + φ) := by
      have : { s | sTop (Xf s) = s } ∈ 𝓝 (O.ℓ (θ₀ + 0)) := by rw [h0]; exact hsTop_left
      exact hcont.eventually this
    filter_upwards [hev] with φ hφ
    have hγ_eq : γ (O.ℓ (θ₀ + φ)) = invGauss Γ (θ₀ + φ) := (O.invGauss_eq (θ₀ + φ)).symm
    simp only [Y_T, Xf, dx, dy] at hφ ⊢
    rw [← hγ_eq, hφ]
  have hinv_bot : ∀ᶠ φ in 𝓝 (0 : ℝ),
      Y_B (⟪invGauss Γ (θ₀ + Real.pi + φ) - B, tVec θ₀⟫ -
            m₀ * ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫) =
        ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫ := by
    have hcont : ContinuousAt (fun φ => O.ℓ (θ₀ + Real.pi + φ)) 0 :=
      O.ℓ_cont.continuousAt.comp (continuous_const.add continuous_id).continuousAt
    have h0 : O.ℓ (θ₀ + Real.pi + 0) = s_B := by simp [s_B]
    have hev : ∀ᶠ φ in 𝓝 (0 : ℝ), sBot (Xf (O.ℓ (θ₀ + Real.pi + φ))) = O.ℓ (θ₀ + Real.pi + φ) := by
      have : { s | sBot (Xf s) = s } ∈ 𝓝 (O.ℓ (θ₀ + Real.pi + 0)) := by rw [h0]; exact hsBot_left
      exact hcont.eventually this
    filter_upwards [hev] with φ hφ
    have hγ_eq : γ (O.ℓ (θ₀ + Real.pi + φ)) = invGauss Γ (θ₀ + Real.pi + φ) :=
      (O.invGauss_eq (θ₀ + Real.pi + φ)).symm
    -- Show `Xf (O.ℓ (θ₀ + π + φ))` equals the `B`-centered sheared coordinate
    have hXf_B : ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, tVec θ₀⟫ -
        m₀ * ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫ =
        Xf (O.ℓ (θ₀ + Real.pi + φ)) := by
      have hsplit : invGauss Γ (θ₀ + Real.pi + φ) - A =
          (invGauss Γ (θ₀ + Real.pi + φ) - B) + (B - A) := by abel
      simp only [Xf, dx, dy, hγ_eq, hsplit, inner_add_left]
      have hBA_t : ⟪B - A, tVec θ₀⟫ = -deriv (widthFn Γ) θ₀ := by rw [← hγB]; exact hdxB
      have hBA_e : ⟪B - A, eVec θ₀⟫ = -w₀ := by rw [← hγB]; exact hdyB
      rw [hBA_t, hBA_e]
      have hm_eq : m₀ * w₀ = deriv (widthFn Γ) θ₀ := by
        simp only [m₀, shearFn, w₀]; exact div_mul_cancel₀ _ (ne_of_gt hw0_pos)
      linarith
    have hy_B : dy (O.ℓ (θ₀ + Real.pi + φ)) + w₀ =
        ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫ := by
      have hsplit : invGauss Γ (θ₀ + Real.pi + φ) - A =
          (invGauss Γ (θ₀ + Real.pi + φ) - B) + (B - A) := by abel
      simp only [dy, hγ_eq, hsplit, inner_add_left]
      have hBA_e : ⟪B - A, eVec θ₀⟫ = -w₀ := by rw [← hγB]; exact hdyB
      rw [hBA_e]; ring
    rw [hXf_B]
    change dy (sBot (Xf (O.ℓ (θ₀ + Real.pi + φ)))) + w₀ =
      ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫
    rw [hφ, hy_B]
  refine ⟨hAB_sym, hAB_decomp, Y_T, Y_B, δ, hδ_pos, hYT_cd, hYB_cd,
    hYT0, hYT_d1.deriv, hYT_d2, hYB0, hYB_d1.deriv, hYB_d2, ?_, hcomm_Y, hinv_top, hinv_bot⟩
  intro X hX
  have hp := hpts_eq X hX
  exact ⟨by rw [← hp.1]; exact hγ_mem _, by rw [← hp.2]; exact hγ_mem _⟩

/-- **Coverage C07 (Section 3 sheared coordinate setup).** -/
theorem claim_sec3_sheared_graphs_proved {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₀ : ℝ) :
    let A := invGauss Γ θ₀
    let B := invGauss Γ (θ₀ + Real.pi)
    A - B = (2 : ℝ) • symCurve Γ θ₀ ∧
    A - B = deriv (widthFn Γ) θ₀ • tVec θ₀ + widthFn Γ θ₀ • eVec θ₀ ∧
    ∃ (Y_T Y_B : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      ContDiffAt ℝ 5 Y_T 0 ∧ ContDiffAt ℝ 5 Y_B 0 ∧
      Y_T 0 = 0 ∧ deriv Y_T 0 = 0 ∧ deriv (deriv Y_T) 0 = uPlus Γ θ₀ ∧
      Y_B 0 = 0 ∧ deriv Y_B 0 = 0 ∧ deriv (deriv Y_B) 0 = uMinus Γ θ₀ ∧
      (∀ X : ℝ, |X| < δ →
        A + (X - shearFn Γ θ₀ * Y_T X) • tVec θ₀ + (-Y_T X) • eVec θ₀ ∈ Γ ∧
        A + (X + shearFn Γ θ₀ * (-widthFn Γ θ₀ + Y_B X)) • tVec θ₀ +
          (-widthFn Γ θ₀ + Y_B X) • eVec θ₀ ∈ Γ) ∧
      (∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ → Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) := by
  rcases sheared_graphs_construction hΓ hcomm θ₀ with
    ⟨h1, h2, Y_T, Y_B, δ, hδ, hcdT, hcdB, hT0, hT1, hT2, hB0, hB1, hB2, hpts, hcommY, _, _⟩
  exact ⟨h1, h2, Y_T, Y_B, δ, hδ, hcdT, hcdB, hT0, hT1, hT2, hB0, hB1, hB2, hpts, hcommY⟩

/-! ## Section 3: Lemma 3.2 (Global `X³`-ODE) -/

/-- Type of Lemma 3.1's `b₃ / b₂ = a₃ / a₂` compatibility conclusion, used to keep
Track B modular until integration with Track A. -/
def Lem31Order3Hyp : Prop :=
  ∀ {Y_T Y_B : ℝ → ℝ},
    ContDiffAt ℝ 5 Y_T 0 → ContDiffAt ℝ 5 Y_B 0 →
    Y_T 0 = 0 → deriv Y_T 0 = 0 →
    Y_B 0 = 0 → deriv Y_B 0 = 0 →
    0 < iteratedDeriv 2 Y_T 0 / 2 →
    0 < iteratedDeriv 2 Y_B 0 / 2 →
    (∃ δ : ℝ, 0 < δ ∧ ∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ →
      Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) →
    (iteratedDeriv 3 Y_B 0 / 6) / (iteratedDeriv 2 Y_B 0 / 2) =
      (iteratedDeriv 3 Y_T 0 / 6) / (iteratedDeriv 2 Y_T 0 / 2)

/-- **Lemma 3.2 (Global `X³`-ODE):** from Lemma 3.1's order-`X³` compatibility,
there exists `C > 0` such that `u_+(θ) + u_-(θ) = C w(θ)³` for all `θ ∈ ℝ`. -/
theorem lem_3_2_of_lem_3_1 (h31 : Lem31Order3Hyp) {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, uPlus Γ θ + uMinus Γ θ = C * (widthFn Γ θ) ^ 3 := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  have hinvG_cd : ContDiff ℝ 4 (invGauss Γ) := hreg.1
  have hR_cd : ContDiff ℝ 3 (radiusCurv Γ) := hreg.2.2.1
  have hR_pos : ∀ θ, 0 < radiusCurv Γ θ := hreg.2.2.2.2.2.2.2.1
  have hinvG_deriv : ∀ θ, deriv (invGauss Γ) θ = radiusCurv Γ θ • tVec θ := hsetup.2.1
  have hw_cd : ContDiff ℝ 5 (widthFn Γ) := hsetup.2.2.1
  have hw_pos : ∀ θ, 0 < widthFn Γ θ := hsetup.2.2.2.1
  have hup_cd : ContDiff ℝ 3 (uPlus Γ) := hsetup.2.2.2.2.2.2.1
  have hum_cd : ContDiff ℝ 3 (uMinus Γ) := hsetup.2.2.2.2.2.2.2.1
  -- Pointwise ODE: `deriv (uPlus Γ) θ₀ + deriv (uMinus Γ) θ₀ = 3 * shearFn Γ θ₀ * (uPlus Γ θ₀ + uMinus Γ θ₀)`
  have hode : ∀ θ₀ : ℝ,
      deriv (uPlus Γ) θ₀ + deriv (uMinus Γ) θ₀ =
        3 * shearFn Γ θ₀ * (uPlus Γ θ₀ + uMinus Γ θ₀) := by
    intro θ₀
    rcases sheared_graphs_construction hΓ hcomm θ₀ with
      ⟨_, _, Y_T, Y_B, δ, hδ, hcdT, hcdB, hT0, hT1, hT2, hB0, hB1, hB2, _, hcommY, hinvT, hinvB⟩
    have hRp_pos : 0 < Rplus Γ θ₀ := hR_pos θ₀
    have hRm_pos : 0 < Rminus Γ θ₀ := hR_pos (θ₀ + Real.pi)
    have hup_pos : 0 < uPlus Γ θ₀ := inv_pos.mpr hRp_pos
    have hum_pos : 0 < uMinus Γ θ₀ := inv_pos.mpr hRm_pos
    have hit2T : iteratedDeriv 2 Y_T 0 = uPlus Γ θ₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hT2
    have hit2B : iteratedDeriv 2 Y_B 0 = uMinus Γ θ₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hB2
    have hcompat := h31 hcdT hcdB hT0 hT1 hB0 hB1
      (by rw [hit2T]; linarith) (by rw [hit2B]; linarith) ⟨δ, hδ, hcommY⟩
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hcompat
    rw [hT2, hB2] at hcompat
    -- Compute `deriv (deriv (deriv Y_T)) 0` via `Y_T ∘ XT = yT` near `0`
    set A := invGauss Γ θ₀
    set B := invGauss Γ (θ₀ + Real.pi)
    set m₀ := shearFn Γ θ₀
    let xT : ℝ → ℝ := fun φ => ⟪invGauss Γ (θ₀ + φ) - A, tVec θ₀⟫
    let yT : ℝ → ℝ := fun φ => -⟪invGauss Γ (θ₀ + φ) - A, eVec θ₀⟫
    let XT : ℝ → ℝ := fun φ => xT φ + m₀ * yT φ
    have hxT_cd : ContDiff ℝ 4 xT :=
      ((hinvG_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).inner ℝ contDiff_const
    have hyT_cd : ContDiff ℝ 4 yT :=
      (((hinvG_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).inner ℝ
        contDiff_const).neg
    have hXT_cd : ContDiff ℝ 4 XT := hxT_cd.add (contDiff_const.mul hyT_cd)
    have hxT_d1 : ∀ φ, deriv xT φ = radiusCurv Γ (θ₀ + φ) * Real.cos φ := by
      intro φ
      have h1 : HasDerivAt (fun t => invGauss Γ (θ₀ + t) - A)
          (radiusCurv Γ (θ₀ + φ) • tVec (θ₀ + φ)) φ := by
        have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + φ)).hasDerivAt.scomp
          φ ((hasDerivAt_id' φ).const_add θ₀)
        rw [one_smul, hinvG_deriv (θ₀ + φ)] at h
        have hsub : HasDerivAt (fun t => invGauss Γ (θ₀ + t) - A)
            (radiusCurv Γ (θ₀ + φ) • tVec (θ₀ + φ) - 0) φ := h.sub (hasDerivAt_const φ A)
        rwa [sub_zero] at hsub
      have h2 : HasDerivAt xT (0 + ⟪radiusCurv Γ (θ₀ + φ) • tVec (θ₀ + φ), tVec θ₀⟫) φ := by
        have h := h1.inner ℝ (hasDerivAt_const φ (tVec θ₀))
        simpa only [inner_zero_right] using h
      rw [zero_add, inner_smul_left, conj_trivial, tVec_inner_tVec',
        show θ₀ + φ - θ₀ = φ by ring] at h2
      exact h2.deriv
    have hyT_d1 : ∀ φ, deriv yT φ = radiusCurv Γ (θ₀ + φ) * Real.sin φ := by
      intro φ
      have h1 : HasDerivAt (fun t => invGauss Γ (θ₀ + t) - A)
          (radiusCurv Γ (θ₀ + φ) • tVec (θ₀ + φ)) φ := by
        have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + φ)).hasDerivAt.scomp
          φ ((hasDerivAt_id' φ).const_add θ₀)
        rw [one_smul, hinvG_deriv (θ₀ + φ)] at h
        have hsub : HasDerivAt (fun t => invGauss Γ (θ₀ + t) - A)
            (radiusCurv Γ (θ₀ + φ) • tVec (θ₀ + φ) - 0) φ := h.sub (hasDerivAt_const φ A)
        rwa [sub_zero] at hsub
      have h2 : HasDerivAt yT (-(0 + ⟪radiusCurv Γ (θ₀ + φ) • tVec (θ₀ + φ), eVec θ₀⟫)) φ := by
        have h := (h1.inner ℝ (hasDerivAt_const φ (eVec θ₀))).neg
        rw [inner_zero_right] at h
        exact h
      rw [h2.deriv, zero_add, inner_smul_left, conj_trivial, tVec_inner_eVec',
        show θ₀ - (θ₀ + φ) = -φ by ring, Real.sin_neg]
      ring
    have hR_d1 : HasDerivAt (fun φ => radiusCurv Γ (θ₀ + φ)) (deriv (radiusCurv Γ) θ₀) 0 := by
      have h : HasDerivAt (fun φ => radiusCurv Γ (θ₀ + φ)) (deriv (radiusCurv Γ) (θ₀ + 0) * 1) 0 :=
        HasDerivAt.comp (h₂ := radiusCurv Γ) 0
          ((hR_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + 0)).hasDerivAt
          ((hasDerivAt_id' (0 : ℝ)).const_add θ₀)
      simpa only [add_zero, mul_one] using h
    have hxT_d2_0 : deriv (deriv xT) 0 = deriv (radiusCurv Γ) θ₀ := by
      have heq : deriv xT = fun φ => radiusCurv Γ (θ₀ + φ) * Real.cos φ := funext hxT_d1
      rw [heq]
      have h : HasDerivAt (fun φ => radiusCurv Γ (θ₀ + φ) * Real.cos φ)
          (deriv (radiusCurv Γ) θ₀ * Real.cos 0 + radiusCurv Γ (θ₀ + 0) * -Real.sin 0) 0 :=
        hR_d1.mul (Real.hasDerivAt_cos 0)
      rw [h.deriv]; simp
    have hyT_d2_eq : ∀ φ, deriv (deriv yT) φ =
        deriv (radiusCurv Γ) (θ₀ + φ) * Real.sin φ + radiusCurv Γ (θ₀ + φ) * Real.cos φ := by
      intro φ
      have heq : deriv yT = fun t => radiusCurv Γ (θ₀ + t) * Real.sin t := funext hyT_d1
      rw [heq]
      have hRφ : HasDerivAt (fun t => radiusCurv Γ (θ₀ + t)) (deriv (radiusCurv Γ) (θ₀ + φ)) φ := by
        have h : HasDerivAt (fun t => radiusCurv Γ (θ₀ + t)) (deriv (radiusCurv Γ) (θ₀ + φ) * 1) φ :=
          HasDerivAt.comp (h₂ := radiusCurv Γ) φ
            ((hR_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + φ)).hasDerivAt
            ((hasDerivAt_id' φ).const_add θ₀)
        rwa [mul_one] at h
      have hm : HasDerivAt (fun t => radiusCurv Γ (θ₀ + t) * Real.sin t)
          (deriv (radiusCurv Γ) (θ₀ + φ) * Real.sin φ + radiusCurv Γ (θ₀ + φ) * Real.cos φ) φ :=
        hRφ.mul (Real.hasDerivAt_sin φ)
      exact hm.deriv
    have hyT_d2_0 : deriv (deriv yT) 0 = radiusCurv Γ θ₀ := by
      rw [hyT_d2_eq 0]; simp
    have hyT_d3_0 : deriv (deriv (deriv yT)) 0 = 2 * deriv (radiusCurv Γ) θ₀ := by
      have heq : deriv (deriv yT) = fun φ =>
          deriv (radiusCurv Γ) (θ₀ + φ) * Real.sin φ + radiusCurv Γ (θ₀ + φ) * Real.cos φ :=
        funext hyT_d2_eq
      rw [heq]
      have hR1_cd : ContDiff ℝ 2 (deriv (radiusCurv Γ)) := (contDiff_succ_iff_deriv.mp hR_cd).2.2
      have hR1_d : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + φ))
          (deriv (deriv (radiusCurv Γ)) θ₀) 0 := by
        have h : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + φ))
            (deriv (deriv (radiusCurv Γ)) (θ₀ + 0) * 1) 0 :=
          HasDerivAt.comp (h₂ := deriv (radiusCurv Γ)) 0
            ((hR1_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + 0)).hasDerivAt
            ((hasDerivAt_id' (0 : ℝ)).const_add θ₀)
        simpa only [add_zero, mul_one] using h
      have h1 : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + φ) * Real.sin φ)
          (deriv (deriv (radiusCurv Γ)) θ₀ * Real.sin 0 + deriv (radiusCurv Γ) (θ₀ + 0) * Real.cos 0) 0 :=
        hR1_d.mul (Real.hasDerivAt_sin 0)
      have h2 : HasDerivAt (fun φ => radiusCurv Γ (θ₀ + φ) * Real.cos φ)
          (deriv (radiusCurv Γ) θ₀ * Real.cos 0 + radiusCurv Γ (θ₀ + 0) * -Real.sin 0) 0 :=
        hR_d1.mul (Real.hasDerivAt_cos 0)
      have hsum : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + φ) * Real.sin φ +
          radiusCurv Γ (θ₀ + φ) * Real.cos φ) _ 0 := h1.add h2
      rw [hsum.deriv]
      simp; ring
    have hXT0 : XT 0 = 0 := by simp [XT, xT, yT, A]
    have hXT_d1_0 : deriv XT 0 = radiusCurv Γ θ₀ := by
      have h1 : HasDerivAt XT (deriv xT 0 + m₀ * deriv yT 0) 0 :=
        ((hxT_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.add
          (((hyT_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.const_mul m₀)
      rw [h1.deriv, hxT_d1 0, hyT_d1 0]; simp
    have hXT_d2_0 : deriv (deriv XT) 0 = deriv (radiusCurv Γ) θ₀ + m₀ * radiusCurv Γ θ₀ := by
      have heq : deriv XT = fun φ => deriv xT φ + m₀ * deriv yT φ := by
        ext φ
        have h1 : HasDerivAt XT (deriv xT φ + m₀ * deriv yT φ) φ :=
          ((hxT_cd.differentiable (by norm_num)).differentiableAt (x := φ)).hasDerivAt.add
            (((hyT_cd.differentiable (by norm_num)).differentiableAt (x := φ)).hasDerivAt.const_mul m₀)
        exact h1.deriv
      rw [heq]
      have hx1_cd : ContDiff ℝ 3 (deriv xT) := (contDiff_succ_iff_deriv.mp hxT_cd).2.2
      have hy1_cd : ContDiff ℝ 3 (deriv yT) := (contDiff_succ_iff_deriv.mp hyT_cd).2.2
      have h1 : HasDerivAt (fun φ => deriv xT φ + m₀ * deriv yT φ)
          (deriv (deriv xT) 0 + m₀ * deriv (deriv yT) 0) 0 :=
        ((hx1_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.add
          (((hy1_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.const_mul m₀)
      rw [h1.deriv, hxT_d2_0, hyT_d2_0]
    have hcompT_ev : Y_T ∘ XT =ᶠ[𝓝 (0 : ℝ)] yT := by
      filter_upwards [hinvT] with φ hφ
      change Y_T (xT φ + m₀ * yT φ) = yT φ
      simpa [xT, yT, sub_eq_add_neg, mul_neg] using hφ
    have hcompT_d3 : deriv (deriv (deriv (Y_T ∘ XT))) 0 = deriv (deriv (deriv yT)) 0 :=
      (Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv hcompT_ev))).eq_of_nhds
    have hYT_d3_eq := (deriv2_deriv3_comp_at_zero (hcdT.of_le (by norm_num))
      (hXT_cd.contDiffAt.of_le (by norm_num)) hXT0 hT1).2
    rw [hcompT_d3, hyT_d3_0, hT2, hXT_d1_0, hXT_d2_0] at hYT_d3_eq
    have hYT_ratio : (deriv (deriv (deriv Y_T)) 0 / 6) / (uPlus Γ θ₀ / 2) =
        -m₀ * uPlus Γ θ₀ + (1 / 3) * deriv (uPlus Γ) θ₀ := by
      have hup_d : deriv (uPlus Γ) θ₀ = -deriv (radiusCurv Γ) θ₀ / (radiusCurv Γ θ₀) ^ 2 := by
        have h1 := ((hR_cd.differentiable (by norm_num)).differentiableAt (x := θ₀)).hasDerivAt.inv
          (ne_of_gt hRp_pos)
        exact h1.deriv
      rw [hup_d]
      change (deriv (deriv (deriv Y_T)) 0 / 6) / ((radiusCurv Γ θ₀)⁻¹ / 2) =
        -m₀ * (radiusCurv Γ θ₀)⁻¹ + 1 / 3 * (-deriv (radiusCurv Γ) θ₀ / radiusCurv Γ θ₀ ^ 2)
      have hRne : radiusCurv Γ θ₀ ≠ 0 := ne_of_gt hRp_pos
      unfold uPlus Rplus at hYT_d3_eq
      field_simp [hRne] at hYT_d3_eq ⊢
      linarith
    -- Compute `deriv (deriv (deriv Y_B)) 0` via `Y_B ∘ XB = yB` near `0`
    let xB : ℝ → ℝ := fun φ => ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, tVec θ₀⟫
    let yB : ℝ → ℝ := fun φ => ⟪invGauss Γ (θ₀ + Real.pi + φ) - B, eVec θ₀⟫
    let XB : ℝ → ℝ := fun φ => xB φ - m₀ * yB φ
    have hxB_cd : ContDiff ℝ 4 xB :=
      ((hinvG_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).inner ℝ contDiff_const
    have hyB_cd : ContDiff ℝ 4 yB :=
      ((hinvG_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).inner ℝ contDiff_const
    have hXB_cd : ContDiff ℝ 4 XB := hxB_cd.sub (contDiff_const.mul hyB_cd)
    have hxB_d1 : ∀ φ, deriv xB φ = -radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ := by
      intro φ
      have h1 : HasDerivAt (fun t => invGauss Γ (θ₀ + Real.pi + t) - B)
          (radiusCurv Γ (θ₀ + Real.pi + φ) • tVec (θ₀ + Real.pi + φ)) φ := by
        have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt
          (x := θ₀ + Real.pi + φ)).hasDerivAt.scomp φ ((hasDerivAt_id' φ).const_add (θ₀ + Real.pi))
        rw [one_smul, hinvG_deriv (θ₀ + Real.pi + φ)] at h
        have hsub : HasDerivAt (fun t => invGauss Γ (θ₀ + Real.pi + t) - B)
            (radiusCurv Γ (θ₀ + Real.pi + φ) • tVec (θ₀ + Real.pi + φ) - 0) φ :=
          h.sub (hasDerivAt_const φ B)
        rwa [sub_zero] at hsub
      have h2 : HasDerivAt xB (0 + ⟪radiusCurv Γ (θ₀ + Real.pi + φ) • tVec (θ₀ + Real.pi + φ), tVec θ₀⟫) φ := by
        have h := h1.inner ℝ (hasDerivAt_const φ (tVec θ₀))
        simpa only [inner_zero_right] using h
      rw [h2.deriv, zero_add, inner_smul_left, conj_trivial, tVec_inner_tVec',
        show θ₀ + Real.pi + φ - θ₀ = φ + Real.pi by ring, Real.cos_add_pi]
      ring
    have hyB_d1 : ∀ φ, deriv yB φ = radiusCurv Γ (θ₀ + Real.pi + φ) * Real.sin φ := by
      intro φ
      have h1 : HasDerivAt (fun t => invGauss Γ (θ₀ + Real.pi + t) - B)
          (radiusCurv Γ (θ₀ + Real.pi + φ) • tVec (θ₀ + Real.pi + φ)) φ := by
        have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt
          (x := θ₀ + Real.pi + φ)).hasDerivAt.scomp φ ((hasDerivAt_id' φ).const_add (θ₀ + Real.pi))
        rw [one_smul, hinvG_deriv (θ₀ + Real.pi + φ)] at h
        have hsub : HasDerivAt (fun t => invGauss Γ (θ₀ + Real.pi + t) - B)
            (radiusCurv Γ (θ₀ + Real.pi + φ) • tVec (θ₀ + Real.pi + φ) - 0) φ :=
          h.sub (hasDerivAt_const φ B)
        rwa [sub_zero] at hsub
      have h2 : HasDerivAt yB (0 + ⟪radiusCurv Γ (θ₀ + Real.pi + φ) • tVec (θ₀ + Real.pi + φ), eVec θ₀⟫) φ := by
        have h := h1.inner ℝ (hasDerivAt_const φ (eVec θ₀))
        simpa only [inner_zero_right] using h
      rw [h2.deriv, zero_add, inner_smul_left, conj_trivial, tVec_inner_eVec',
        show θ₀ - (θ₀ + Real.pi + φ) = -(φ + Real.pi) by ring, Real.sin_neg,
        Real.sin_add_pi, neg_neg]
    have hRm_d1 : HasDerivAt (fun φ => radiusCurv Γ (θ₀ + Real.pi + φ))
        (deriv (radiusCurv Γ) (θ₀ + Real.pi)) 0 := by
      have h : HasDerivAt (fun φ => radiusCurv Γ (θ₀ + Real.pi + φ))
          (deriv (radiusCurv Γ) (θ₀ + Real.pi + 0) * 1) 0 :=
        HasDerivAt.comp (h₂ := radiusCurv Γ) 0
          ((hR_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + Real.pi + 0)).hasDerivAt
          ((hasDerivAt_id' (0 : ℝ)).const_add (θ₀ + Real.pi))
      simpa only [add_zero, mul_one] using h
    have hxB_d2_0 : deriv (deriv xB) 0 = -deriv (radiusCurv Γ) (θ₀ + Real.pi) := by
      have heq : deriv xB = fun φ => -radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ := funext hxB_d1
      rw [heq]
      have h : HasDerivAt (fun φ => -radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ)
          (-deriv (radiusCurv Γ) (θ₀ + Real.pi) * Real.cos 0 +
            -radiusCurv Γ (θ₀ + Real.pi + 0) * -Real.sin 0) 0 :=
        hRm_d1.neg.mul (Real.hasDerivAt_cos 0)
      rw [h.deriv]; simp
    have hyB_d2_eq : ∀ φ, deriv (deriv yB) φ =
        deriv (radiusCurv Γ) (θ₀ + Real.pi + φ) * Real.sin φ +
          radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ := by
      intro φ
      have heq : deriv yB = fun t => radiusCurv Γ (θ₀ + Real.pi + t) * Real.sin t := funext hyB_d1
      rw [heq]
      have hRφ : HasDerivAt (fun t => radiusCurv Γ (θ₀ + Real.pi + t))
          (deriv (radiusCurv Γ) (θ₀ + Real.pi + φ)) φ := by
        have h : HasDerivAt (fun t => radiusCurv Γ (θ₀ + Real.pi + t))
            (deriv (radiusCurv Γ) (θ₀ + Real.pi + φ) * 1) φ :=
          HasDerivAt.comp (h₂ := radiusCurv Γ) φ
            ((hR_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + Real.pi + φ)).hasDerivAt
            ((hasDerivAt_id' φ).const_add (θ₀ + Real.pi))
        rwa [mul_one] at h
      have hm : HasDerivAt (fun t => radiusCurv Γ (θ₀ + Real.pi + t) * Real.sin t)
          (deriv (radiusCurv Γ) (θ₀ + Real.pi + φ) * Real.sin φ +
            radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ) φ :=
        hRφ.mul (Real.hasDerivAt_sin φ)
      exact hm.deriv
    have hyB_d2_0 : deriv (deriv yB) 0 = radiusCurv Γ (θ₀ + Real.pi) := by
      rw [hyB_d2_eq 0]; simp
    have hyB_d3_0 : deriv (deriv (deriv yB)) 0 = 2 * deriv (radiusCurv Γ) (θ₀ + Real.pi) := by
      have heq : deriv (deriv yB) = fun φ =>
          deriv (radiusCurv Γ) (θ₀ + Real.pi + φ) * Real.sin φ +
            radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ :=
        funext hyB_d2_eq
      rw [heq]
      have hR1_cd : ContDiff ℝ 2 (deriv (radiusCurv Γ)) := (contDiff_succ_iff_deriv.mp hR_cd).2.2
      have hR1_d : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + Real.pi + φ))
          (deriv (deriv (radiusCurv Γ)) (θ₀ + Real.pi)) 0 := by
        have h : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + Real.pi + φ))
            (deriv (deriv (radiusCurv Γ)) (θ₀ + Real.pi + 0) * 1) 0 :=
          HasDerivAt.comp (h₂ := deriv (radiusCurv Γ)) 0
            ((hR1_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + Real.pi + 0)).hasDerivAt
            ((hasDerivAt_id' (0 : ℝ)).const_add (θ₀ + Real.pi))
        simpa only [add_zero, mul_one] using h
      have h1 : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + Real.pi + φ) * Real.sin φ) _ 0 :=
        hR1_d.mul (Real.hasDerivAt_sin 0)
      have h2 : HasDerivAt (fun φ => radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ) _ 0 :=
        hRm_d1.mul (Real.hasDerivAt_cos 0)
      have hsum : HasDerivAt (fun φ => deriv (radiusCurv Γ) (θ₀ + Real.pi + φ) * Real.sin φ +
          radiusCurv Γ (θ₀ + Real.pi + φ) * Real.cos φ) _ 0 := h1.add h2
      rw [hsum.deriv]; simp; ring
    have hXB0 : XB 0 = 0 := by simp [XB, xB, yB, B]
    have hXB_d1_0 : deriv XB 0 = -radiusCurv Γ (θ₀ + Real.pi) := by
      have h1 : HasDerivAt XB (deriv xB 0 - m₀ * deriv yB 0) 0 :=
        ((hxB_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.sub
          (((hyB_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.const_mul m₀)
      rw [h1.deriv, hxB_d1 0, hyB_d1 0]; simp
    have hXB_d2_0 : deriv (deriv XB) 0 =
        -deriv (radiusCurv Γ) (θ₀ + Real.pi) - m₀ * radiusCurv Γ (θ₀ + Real.pi) := by
      have heq : deriv XB = fun φ => deriv xB φ - m₀ * deriv yB φ := by
        ext φ
        have h1 : HasDerivAt XB (deriv xB φ - m₀ * deriv yB φ) φ :=
          ((hxB_cd.differentiable (by norm_num)).differentiableAt (x := φ)).hasDerivAt.sub
            (((hyB_cd.differentiable (by norm_num)).differentiableAt (x := φ)).hasDerivAt.const_mul m₀)
        exact h1.deriv
      rw [heq]
      have hx1_cd : ContDiff ℝ 3 (deriv xB) := (contDiff_succ_iff_deriv.mp hxB_cd).2.2
      have hy1_cd : ContDiff ℝ 3 (deriv yB) := (contDiff_succ_iff_deriv.mp hyB_cd).2.2
      have h1 : HasDerivAt (fun φ => deriv xB φ - m₀ * deriv yB φ)
          (deriv (deriv xB) 0 - m₀ * deriv (deriv yB) 0) 0 :=
        ((hx1_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.sub
          (((hy1_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.const_mul m₀)
      rw [h1.deriv, hxB_d2_0, hyB_d2_0]
    have hcompB_ev : Y_B ∘ XB =ᶠ[𝓝 (0 : ℝ)] yB := hinvB
    have hcompB_d3 : deriv (deriv (deriv (Y_B ∘ XB))) 0 = deriv (deriv (deriv yB)) 0 :=
      (Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv hcompB_ev))).eq_of_nhds
    have hYB_d3_eq := (deriv2_deriv3_comp_at_zero (hcdB.of_le (by norm_num))
      (hXB_cd.contDiffAt.of_le (by norm_num)) hXB0 hB1).2
    rw [hcompB_d3, hyB_d3_0, hB2, hXB_d1_0, hXB_d2_0] at hYB_d3_eq
    have hYB_ratio : (deriv (deriv (deriv Y_B)) 0 / 6) / (uMinus Γ θ₀ / 2) =
        m₀ * uMinus Γ θ₀ - (1 / 3) * deriv (uMinus Γ) θ₀ := by
      have hum_d : deriv (uMinus Γ) θ₀ =
          -deriv (radiusCurv Γ) (θ₀ + Real.pi) / (radiusCurv Γ (θ₀ + Real.pi)) ^ 2 := by
        have hRm_has : HasDerivAt (Rminus Γ) (deriv (radiusCurv Γ) (θ₀ + Real.pi)) θ₀ := by
          have h : HasDerivAt (Rminus Γ) (deriv (radiusCurv Γ) (θ₀ + Real.pi) * 1) θ₀ :=
            HasDerivAt.comp (h₂ := radiusCurv Γ) θ₀
              ((hR_cd.differentiable (by norm_num)).differentiableAt (x := θ₀ + Real.pi)).hasDerivAt
              ((hasDerivAt_id' θ₀).add_const Real.pi)
          rwa [mul_one] at h
        exact (hRm_has.inv (ne_of_gt hRm_pos)).deriv
      rw [hum_d]
      change (deriv (deriv (deriv Y_B)) 0 / 6) / ((radiusCurv Γ (θ₀ + Real.pi))⁻¹ / 2) =
        m₀ * (radiusCurv Γ (θ₀ + Real.pi))⁻¹ -
          1 / 3 * (-deriv (radiusCurv Γ) (θ₀ + Real.pi) / radiusCurv Γ (θ₀ + Real.pi) ^ 2)
      have hRne : radiusCurv Γ (θ₀ + Real.pi) ≠ 0 := ne_of_gt hRm_pos
      unfold uMinus Rminus at hYB_d3_eq
      field_simp [hRne] at hYB_d3_eq ⊢
      linarith
    rw [hYT_ratio, hYB_ratio] at hcompat
    linarith
  -- Integrate `(uPlus + uMinus) / widthFn^3 = const`
  let F : ℝ → ℝ := fun θ => (uPlus Γ θ + uMinus Γ θ) / (widthFn Γ θ) ^ 3
  have hF_deriv_zero : ∀ θ, deriv F θ = 0 := by
    intro θ
    have h1 : HasDerivAt (fun t => uPlus Γ t + uMinus Γ t)
        (deriv (uPlus Γ) θ + deriv (uMinus Γ) θ) θ :=
      ((hup_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt).add
        ((hum_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    have h2 : HasDerivAt (fun t => (widthFn Γ t) ^ 3)
        (3 * (widthFn Γ θ) ^ 2 * deriv (widthFn Γ) θ) θ := by
      have hw := ((hw_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt.pow 3
      convert hw using 1
    have hdiv : HasDerivAt F
        (((deriv (uPlus Γ) θ + deriv (uMinus Γ) θ) * (widthFn Γ θ) ^ 3 -
          (uPlus Γ θ + uMinus Γ θ) * (3 * (widthFn Γ θ) ^ 2 * deriv (widthFn Γ) θ)) /
          ((widthFn Γ θ) ^ 3) ^ 2) θ :=
      h1.div h2 (pow_ne_zero 3 (ne_of_gt (hw_pos θ)))
    rw [hdiv.deriv, hode θ]
    unfold shearFn
    have hw_ne : widthFn Γ θ ≠ 0 := ne_of_gt (hw_pos θ)
    field_simp [hw_ne]
    ring
  have hF_diff : Differentiable ℝ F :=
    (hup_cd.add hum_cd).differentiable (by norm_num) |>.div
      ((hw_cd.pow 3).differentiable (by norm_num)) (fun θ => pow_ne_zero 3 (ne_of_gt (hw_pos θ)))
  have hF_const : ∀ θ, F θ = F 0 := fun θ =>
    is_const_of_deriv_eq_zero hF_diff hF_deriv_zero θ 0
  refine ⟨F 0, div_pos (add_pos (inv_pos.mpr (hR_pos 0)) (inv_pos.mpr (hR_pos (0 + Real.pi))))
    (pow_pos (hw_pos 0) 3), fun θ => ?_⟩
  have hEq := hF_const θ
  simp only [F] at hEq
  exact (div_eq_iff (pow_ne_zero 3 (ne_of_gt (hw_pos θ)))).mp hEq

/-! ## Section 4: Proposition 4.1 (Radon Symmetrization and Curvature Duality) -/

/-- Derivative of `symCurve Γ` on a `C^5` commuting oval is `Rtilde Γ θ • tVec θ`. -/
lemma hasDerivAt_symCurve {Γ : Set Plane} (hΓ : IsCkOval 5 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ : ℝ) :
    HasDerivAt (symCurve Γ) (Rtilde Γ θ • tVec θ) θ := by
  have hinvG_cd := (lem_2_1_regularity_proved hΓ hcomm).1
  have hinvG_d := (claim_sec2_setup_properties_proved hΓ hcomm).2.1
  have hd1 : HasDerivAt (invGauss Γ) (radiusCurv Γ θ • tVec θ) θ := by
    have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt
    rwa [hinvG_d θ] at h
  have hd2 : HasDerivAt (fun t => invGauss Γ (t + Real.pi))
      (-(radiusCurv Γ (θ + Real.pi) • tVec θ)) θ := by
    have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt
      (x := θ + Real.pi)).hasDerivAt.scomp θ ((hasDerivAt_id' θ).add_const Real.pi)
    rw [one_smul, hinvG_d (θ + Real.pi), tVec_add_pi, smul_neg] at h
    exact h
  have hsmul := (hd1.sub hd2).const_smul ((1 : ℝ) / 2)
  have hvec : ((1 : ℝ) / 2) • (radiusCurv Γ θ • tVec θ - -(radiusCurv Γ (θ + Real.pi) • tVec θ)) =
      Rtilde Γ θ • tVec θ := by
    rw [sub_neg_eq_add, ← add_smul, smul_smul]
    congr 1; simp only [Rtilde, Rplus, Rminus]; ring
  rw [hvec] at hsmul
  exact hsmul

/-- **Proposition 4.1(a) (Radon symmetrization),** including the `2π`-shift identity
`conjugateAngle Γ (θ₁ + 2π) = conjugateAngle Γ θ₁ + 2π`. -/
theorem prop_4_1_a_proved {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) :
    ContDiff ℝ 4 (conjugateAngle Γ) ∧
    (∀ θ₁ : ℝ, conjugateAngle Γ (θ₁ + 2 * Real.pi) = conjugateAngle Γ θ₁ + 2 * Real.pi) ∧
    (∀ θ₁ : ℝ, θ₁ < conjugateAngle Γ θ₁ ∧ conjugateAngle Γ θ₁ < θ₁ + Real.pi) ∧
    (∀ θ₁ : ℝ, ⟪symCurve Γ θ₁, eVec (conjugateAngle Γ θ₁)⟫ = 0 ∧
               ⟪symCurve Γ (conjugateAngle Γ θ₁), eVec θ₁⟫ = 0) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ θ₁ : ℝ,
      det2 (symCurve Γ θ₁) (symCurve Γ (conjugateAngle Γ θ₁)) = K ∧
      halfWidth Γ θ₁ * halfWidth Γ (conjugateAngle Γ θ₁) /
        Real.sin (conjugateAngle Γ θ₁ - θ₁) = K := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hΓ1 : IsCkOval 1 Γ := ⟨hΓ.1, hΓ.2.map fun p =>
    ⟨p.L, p.hL, p.γ, p.periodic, p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩
  have hθ2_cd : ContDiff ℝ 4 (conjugateAngle Γ) :=
    contDiff_conjugateAngle_of_contDiff_invGauss hΓ.1 hreg.1
  let Kf : ℝ → ℝ := fun θ₁ => det2 (symCurve Γ θ₁) (symCurve Γ (conjugateAngle Γ θ₁))
  have hKf_deriv : ∀ θ₁, HasDerivAt Kf 0 θ₁ := by
    intro θ₁
    set θ₂ := conjugateAngle Γ θ₁
    have hd1 : HasDerivAt (symCurve Γ) (Rtilde Γ θ₁ • tVec θ₁) θ₁ :=
      hasDerivAt_symCurve hΓ hcomm θ₁
    have hdθ2 : HasDerivAt (conjugateAngle Γ) (deriv (conjugateAngle Γ) θ₁) θ₁ :=
      ((hθ2_cd.differentiable (by norm_num)).differentiableAt (x := θ₁)).hasDerivAt
    have hd2 : HasDerivAt (fun t => symCurve Γ (conjugateAngle Γ t))
        ((deriv (conjugateAngle Γ) θ₁ * Rtilde Γ θ₂) • tVec θ₂) θ₁ := by
      have h := (hasDerivAt_symCurve hΓ hcomm θ₂).scomp θ₁ hdθ2
      rwa [smul_smul] at h
    have hcoord := fun (f : ℝ → Plane) (v : Plane) (hf : HasDerivAt f v θ₁) (i : Fin 2) =>
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ₁ hf)
    have h0a := hcoord _ _ hd1 0
    have h1a := hcoord _ _ hd1 1
    have h0b := hcoord _ _ hd2 0
    have h1b := hcoord _ _ hd2 1
    have hdet_d : HasDerivAt Kf
        ((Rtilde Γ θ₁ • tVec θ₁) 0 * (symCurve Γ θ₂) 1 +
          (symCurve Γ θ₁) 0 * ((deriv (conjugateAngle Γ) θ₁ * Rtilde Γ θ₂) • tVec θ₂) 1 -
        ((Rtilde Γ θ₁ • tVec θ₁) 1 * (symCurve Γ θ₂) 0 +
          (symCurve Γ θ₁) 1 * ((deriv (conjugateAngle Γ) θ₁ * Rtilde Γ θ₂) • tVec θ₂) 0)) θ₁ :=
      (h0a.mul h1b).sub (h1a.mul h0b)
    have hzero :
        ((Rtilde Γ θ₁ • tVec θ₁) 0 * (symCurve Γ θ₂) 1 +
          (symCurve Γ θ₁) 0 * ((deriv (conjugateAngle Γ) θ₁ * Rtilde Γ θ₂) • tVec θ₂) 1) -
        ((Rtilde Γ θ₁ • tVec θ₁) 1 * (symCurve Γ θ₂) 0 +
          (symCurve Γ θ₁) 1 * ((deriv (conjugateAngle Γ) θ₁ * Rtilde Γ θ₂) • tVec θ₂) 0) = 0 := by
      have h1 : det2 (Rtilde Γ θ₁ • tVec θ₁) (symCurve Γ θ₂) = 0 := by
        rw [symCurve_conjugate_eq_smul_tVec hΓ1 hcomm θ₁, det2_smul_left, det2_smul_right,
          det2_self, mul_zero, mul_zero]
      have h2 : det2 (symCurve Γ θ₁) ((deriv (conjugateAngle Γ) θ₁ * Rtilde Γ θ₂) • tVec θ₂) = 0 := by
        rw [symCurve_eq_smul_tVec_conjugate hΓ.1 θ₁, det2_smul_left, det2_smul_right,
          det2_self, mul_zero, mul_zero]
      unfold det2 at h1 h2
      linarith
    rwa [hzero] at hdet_d
  have hKf_const : ∀ θ₁, Kf θ₁ = Kf 0 := fun θ₁ =>
    is_const_of_deriv_eq_zero (fun t => (hKf_deriv t).differentiableAt)
      (fun t => (hKf_deriv t).deriv) θ₁ 0
  refine ⟨hθ2_cd, conjugateAngle_add_two_pi hΓ.1,
    fun θ₁ => ⟨(conjugateAngle_spec hΓ.1 θ₁).1, (conjugateAngle_spec hΓ.1 θ₁).2.1⟩,
    fun θ₁ => ⟨(conjugateAngle_spec hΓ.1 θ₁).2.2, symCurve_conjugate_inner_eVec hΓ1 hcomm θ₁⟩,
    Kf 0, det2_symCurve_conjugate_pos hΓ1 hcomm 0, fun θ₁ => ?_⟩
  exact ⟨hKf_const θ₁, (det2_symCurve_conjugate hΓ1 hcomm θ₁).symm.trans (hKf_const θ₁)⟩

/-- **Proposition 4.1(b) (Conjugate Jacobian and Blaschke duality).** -/
theorem prop_4_1_b_proved {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) :
    let K := det2 (symCurve Γ 0) (symCurve Γ (conjugateAngle Γ 0))
    0 < K ∧ ∀ θ₁ : ℝ,
      deriv (fun θ => tauFn Γ (conjugateAngle Γ θ)) θ₁ / deriv (tauFn Γ) θ₁ =
        blaschkeFn Γ θ₁ / K ^ 2 ∧
      blaschkeFn Γ θ₁ * blaschkeFn Γ (conjugateAngle Γ θ₁) = K ^ 4 := by
  intro K
  have hΓ1 : IsCkOval 1 Γ := ⟨hΓ.1, hΓ.2.map fun p =>
    ⟨p.L, p.hL, p.γ, p.periodic, p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩
  have h4a := prop_4_1_a_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  rcases h4a.2.2.2.2 with ⟨K', hK'_pos, hK'_eq⟩
  have hKK' : K = K' := (hK'_eq 0).1
  have hK_pos : 0 < K := by rw [hKK']; exact hK'_pos
  have htau_cd : ContDiff ℝ 6 (tauFn Γ) := hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htau_d : ∀ θ, deriv (tauFn Γ) θ = (widthFn Γ θ)⁻¹ ^ 2 :=
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- First compute `dθ₂/dθ₁ = Rtilde(θ₁) sin²Δ / h̃(θ₁)` and rewrite in terms of `f(θ₁) / K²`
  have hθ2_d : ∀ θ₁, HasDerivAt (conjugateAngle Γ)
      (Rtilde Γ θ₁ * (Real.sin (conjugateAngle Γ θ₁ - θ₁)) ^ 2 / halfWidth Γ θ₁) θ₁ :=
    fun θ₁ => hasDerivAt_conjugateAngle_of_hasDerivAt_symCurve hΓ.1 (hasDerivAt_symCurve hΓ hcomm θ₁)
  have hdtau : ∀ θ₁,
      deriv (fun θ => tauFn Γ (conjugateAngle Γ θ)) θ₁ / deriv (tauFn Γ) θ₁ =
        blaschkeFn Γ θ₁ / K ^ 2 := by
    intro θ₁
    set θ₂ := conjugateAngle Γ θ₁
    have htau_at : HasDerivAt (tauFn Γ) ((widthFn Γ θ₂)⁻¹ ^ 2) θ₂ := by
      have h := ((htau_cd.differentiable (by norm_num)).differentiableAt (x := θ₂)).hasDerivAt
      rwa [htau_d θ₂] at h
    have hcomp : HasDerivAt (fun θ => tauFn Γ (conjugateAngle Γ θ))
        ((widthFn Γ θ₂)⁻¹ ^ 2 *
          (Rtilde Γ θ₁ * (Real.sin (conjugateAngle Γ θ₁ - θ₁)) ^ 2 / halfWidth Γ θ₁)) θ₁ :=
      HasDerivAt.comp (h₂ := tauFn Γ) θ₁ htau_at (hθ2_d θ₁)
    rw [hcomp.deriv, htau_d θ₁]
    have hK_sin : halfWidth Γ θ₁ * halfWidth Γ θ₂ / Real.sin (θ₂ - θ₁) = K := by
      rw [hKK']; exact (hK'_eq θ₁).2
    have hh1_ne : halfWidth Γ θ₁ ≠ 0 := ne_of_gt (halfWidth_pos hΓ.1 θ₁)
    have hh2_ne : halfWidth Γ θ₂ ≠ 0 := ne_of_gt (halfWidth_pos hΓ.1 θ₂)
    have hsin_ne : Real.sin (θ₂ - θ₁) ≠ 0 := ne_of_gt (sin_conjugateAngle_sub_pos hΓ.1 θ₁)
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    have hsin_eq : Real.sin (θ₂ - θ₁) = halfWidth Γ θ₁ * halfWidth Γ θ₂ / K := by
      field_simp [hsin_ne, hK_ne] at hK_sin ⊢; linarith
    have hw1 : widthFn Γ θ₁ = 2 * halfWidth Γ θ₁ := by simp [halfWidth]; ring
    have hw2 : widthFn Γ θ₂ = 2 * halfWidth Γ θ₂ := by simp [halfWidth]; ring
    rw [hsin_eq, hw1, hw2]
    unfold blaschkeFn
    field_simp [hh1_ne, hh2_ne, hK_ne]
  refine ⟨hK_pos, fun θ₁ => ⟨hdtau θ₁, ?_⟩⟩
  set θ₂ := conjugateAngle Γ θ₁
  have hd1 := hθ2_d θ₁
  have hd2 := hθ2_d θ₂
  have hcomp := hd2.comp θ₁ hd1
  have hcomp_eq : conjugateAngle Γ ∘ conjugateAngle Γ = fun ψ => ψ + Real.pi :=
    funext (conjugateAngle_involutive_shift hΓ1 hcomm)
  rw [hcomp_eq] at hcomp
  have hprod_one := hcomp.unique ((hasDerivAt_id θ₁).add_const Real.pi)
  have hsin2 : Real.sin (conjugateAngle Γ θ₂ - θ₂) = Real.sin (θ₂ - θ₁) := by
    rw [conjugateAngle_involutive_shift hΓ1 hcomm θ₁]
    have : θ₁ + Real.pi - θ₂ = Real.pi - (θ₂ - θ₁) := by ring
    rw [this, Real.sin_pi_sub]
  rw [hsin2] at hprod_one
  have hK_sin : halfWidth Γ θ₁ * halfWidth Γ θ₂ / Real.sin (θ₂ - θ₁) = K := by
    rw [hKK']; exact (hK'_eq θ₁).2
  have hh1_ne : halfWidth Γ θ₁ ≠ 0 := ne_of_gt (halfWidth_pos hΓ.1 θ₁)
  have hh2_ne : halfWidth Γ θ₂ ≠ 0 := ne_of_gt (halfWidth_pos hΓ.1 θ₂)
  have hsin_ne : Real.sin (θ₂ - θ₁) ≠ 0 := ne_of_gt (sin_conjugateAngle_sub_pos hΓ.1 θ₁)
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  have hsin_eq : Real.sin (θ₂ - θ₁) = halfWidth Γ θ₁ * halfWidth Γ θ₂ / K := by
    field_simp [hsin_ne, hK_ne] at hK_sin ⊢; linarith
  rw [hsin_eq] at hprod_one
  unfold blaschkeFn
  field_simp [hh1_ne, hh2_ne, hK_ne] at hprod_one ⊢
  nlinarith

/-- **Proposition 4.1(c) (Blaschke function in terms of `q`),** given the `X³`-ODE from Lemma 3.2. -/
theorem prop_4_1_c_of_lem_3_2 {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ)
    (h32 : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, uPlus Γ θ + uMinus Γ θ = C * (widthFn Γ θ) ^ 3) :
    0 < blaschkeMin Γ ∧
    (∀ C : ℝ, (∀ θ : ℝ, uPlus Γ θ + uMinus Γ θ = C * (widthFn Γ θ) ^ 3) →
      (4 * C)⁻¹ = blaschkeMin Γ) ∧
    (∀ θ : ℝ, blaschkeFn Γ θ = blaschkeMin Γ / (1 - (asymFn Γ θ) ^ 2)) := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  have hR_pos : ∀ θ, 0 < radiusCurv Γ θ := hreg.2.2.2.2.2.2.2.1
  have hq_cd : ContDiff ℝ 3 (asymFn Γ) := hsetup.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_bd : ∀ θ, -1 < asymFn Γ θ ∧ asymFn Γ θ < 1 := hsetup.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_anti : ∀ θ, asymFn Γ (θ + Real.pi) = -asymFn Γ θ :=
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR_pm : ∀ θ, Rplus Γ θ = Rtilde Γ θ * (1 - asymFn Γ θ) ∧
      Rminus Γ θ = Rtilde Γ θ * (1 + asymFn Γ θ) :=
    hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRt_pos : ∀ θ, 0 < Rtilde Γ θ := fun θ => by
    unfold Rtilde Rplus Rminus; linarith [hR_pos θ, hR_pos (θ + Real.pi)]
  -- By IVT on `[0, π]` using `q(π) = -q(0)`, there exists `θ_*` with `q(θ_*) = 0`
  have hq_zero : ∃ θs : ℝ, asymFn Γ θs = 0 := by
    by_cases h0 : asymFn Γ 0 = 0
    · exact ⟨0, h0⟩
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hpi : 0 < asymFn Γ Real.pi := by
          have := hq_anti 0; rw [zero_add] at this; linarith
        rcases intermediate_value_Icc (le_of_lt Real.pi_pos) hq_cd.continuous.continuousOn
          ⟨le_of_lt hlt, le_of_lt hpi⟩ with ⟨θs, _, hθs⟩
        exact ⟨θs, hθs⟩
      · have hpi : asymFn Γ Real.pi < 0 := by
          have := hq_anti 0; rw [zero_add] at this; linarith
        rcases intermediate_value_Icc' (le_of_lt Real.pi_pos) hq_cd.continuous.continuousOn
          ⟨le_of_lt hpi, le_of_lt hgt⟩ with ⟨θs, _, hθs⟩
        exact ⟨θs, hθs⟩
  -- For any `C` satisfying `u_+ + u_- = C w³`, prove `f(θ) (1 - q(θ)²) = (4 C)⁻¹` and `f_min = (4 C)⁻¹`
  have hC_rel : ∀ C : ℝ, (∀ θ : ℝ, uPlus Γ θ + uMinus Γ θ = C * (widthFn Γ θ) ^ 3) →
      (∀ θ : ℝ, blaschkeFn Γ θ * (1 - (asymFn Γ θ) ^ 2) = (4 * C)⁻¹) ∧
      (4 * C)⁻¹ = blaschkeMin Γ := by
    intro C hC
    have hC_pos : 0 < C := by
      have h0 := hC 0
      have hlhs : 0 < uPlus Γ 0 + uMinus Γ 0 :=
        add_pos (inv_pos.mpr (hR_pos 0)) (inv_pos.mpr (hR_pos (0 + Real.pi)))
      have hw0 : 0 < (widthFn Γ 0) ^ 3 := pow_pos (widthFn_pos hΓ.1 0) 3
      nlinarith
    have hprod : ∀ θ, blaschkeFn Γ θ * (1 - (asymFn Γ θ) ^ 2) = (4 * C)⁻¹ := by
      intro θ
      have hθ := hC θ
      have h1mq : 0 < 1 - (asymFn Γ θ) ^ 2 := by
        have hb := hq_bd θ; nlinarith
      have h1mq_ne : 1 - (asymFn Γ θ) ^ 2 ≠ 0 := ne_of_gt h1mq
      have hRp_eq : Rplus Γ θ = Rtilde Γ θ * (1 - asymFn Γ θ) := (hR_pm θ).1
      have hRm_eq : Rminus Γ θ = Rtilde Γ θ * (1 + asymFn Γ θ) := (hR_pm θ).2
      have hsum : uPlus Γ θ + uMinus Γ θ = 2 / (Rtilde Γ θ * (1 - (asymFn Γ θ) ^ 2)) := by
        unfold uPlus uMinus
        rw [hRp_eq, hRm_eq]
        have hRt_ne : Rtilde Γ θ ≠ 0 := ne_of_gt (hRt_pos θ)
        have h1m : 1 - asymFn Γ θ ≠ 0 := by linarith [(hq_bd θ).2]
        have h1p : 1 + asymFn Γ θ ≠ 0 := by linarith [(hq_bd θ).1]
        field_simp [hRt_ne, h1m, h1p]
        ring
      have hw : widthFn Γ θ = 2 * halfWidth Γ θ := by simp [halfWidth]; ring
      rw [hsum, hw] at hθ
      unfold blaschkeFn
      have hRt_ne : Rtilde Γ θ ≠ 0 := ne_of_gt (hRt_pos θ)
      have hh_ne : halfWidth Γ θ ≠ 0 := ne_of_gt (halfWidth_pos hΓ.1 θ)
      have hC_ne : C ≠ 0 := ne_of_gt hC_pos
      field_simp [hRt_ne, h1mq_ne, hC_ne] at hθ ⊢
      linarith
    have hmin_eq : (4 * C)⁻¹ = blaschkeMin Γ := by
      unfold blaschkeMin
      symm
      apply le_antisymm
      · rcases hq_zero with ⟨θs, hθs⟩
        have hf_val : blaschkeFn Γ θs = (4 * C)⁻¹ := by
          have := hprod θs; rw [hθs] at this; simpa using this
        rw [← hf_val]
        apply csInf_le
        · refine ⟨(4 * C)⁻¹, ?_⟩
          rintro y ⟨θ, rfl⟩
          have h1 : blaschkeFn Γ θ * (1 - (asymFn Γ θ) ^ 2) = (4 * C)⁻¹ := hprod θ
          have hle1 : 1 - (asymFn Γ θ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (asymFn Γ θ)]
          have hf_pos : 0 < blaschkeFn Γ θ :=
            mul_pos (hRt_pos θ) (pow_pos (halfWidth_pos hΓ.1 θ) 3)
          nlinarith
        · exact Set.mem_range_self θs
      · apply le_csInf (Set.range_nonempty _)
        rintro y ⟨θ, rfl⟩
        have h1 : blaschkeFn Γ θ * (1 - (asymFn Γ θ) ^ 2) = (4 * C)⁻¹ := hprod θ
        have hle1 : 1 - (asymFn Γ θ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (asymFn Γ θ)]
        have hf_pos : 0 < blaschkeFn Γ θ :=
          mul_pos (hRt_pos θ) (pow_pos (halfWidth_pos hΓ.1 θ) 3)
        nlinarith
    exact ⟨hprod, hmin_eq⟩
  rcases h32 with ⟨C₀, hC₀_pos, hC₀⟩
  rcases hC_rel C₀ hC₀ with ⟨hprod₀, hmin₀⟩
  refine ⟨by rw [← hmin₀]; exact inv_pos.mpr (by linarith),
    fun C hC => (hC_rel C hC).2, fun θ => ?_⟩
  have h1mq : 0 < 1 - (asymFn Γ θ) ^ 2 := by have hb := hq_bd θ; nlinarith
  rw [← hmin₀, ← hprod₀ θ, mul_div_cancel_right₀ _ (ne_of_gt h1mq)]

end GKT.Proofs
