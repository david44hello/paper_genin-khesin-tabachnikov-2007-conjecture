/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Basic
public import GKT.Defs.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Non-Vacuity Witnesses and Section 6 Ellipse Closure

Proves:
- `witness_unit_circle_proved`: the Euclidean unit circle is a `C^∞` and `C^5` oval and an ellipse.
- `witness_superellipse_zero_curvature_proved`: `{ (x, y) : x^6 + y^6 = 1 }` is a `C^5` strictly
  convex oval with vanishing curvature at `(1, 0)`.
- `claim_sec6_q_zero_ellipse_proved`: `q ≡ 0` forces central symmetry, constant Blaschke function,
  and `IsEllipse Γ`.
-/

open scoped ContDiff RealInnerProductSpace

namespace GKT.Proofs

/-! ## Helper Lemmas on `Plane = EuclideanSpace ℝ (Fin 2)` -/

private lemma mkPlane_apply_0 (x y : ℝ) : mkPlane x y 0 = x := rfl
private lemma mkPlane_apply_1 (x y : ℝ) : mkPlane x y 1 = y := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_plane (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_eVec (θ : ℝ) : ‖eVec θ‖ = 1 := by
  have h : ‖eVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane]
    simp [eVec, mkPlane_apply_0, mkPlane_apply_1]
  nlinarith [norm_nonneg (eVec θ)]

private lemma norm_tVec (θ : ℝ) : ‖tVec θ‖ = 1 := by
  have h : ‖tVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane]
    have hcs := Real.cos_sq_add_sin_sq θ
    simp only [tVec, mkPlane_apply_0, mkPlane_apply_1, neg_sq]
    linarith
  nlinarith [norm_nonneg (tVec θ)]

private lemma eVec_periodic : Function.Periodic eVec (2 * Real.pi) := by
  intro θ
  apply plane_ext <;> simp [eVec, mkPlane_apply_0, mkPlane_apply_1,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma eVec_add_pi (θ : ℝ) : eVec (θ + Real.pi) = -eVec θ := by
  apply plane_ext <;> simp [eVec, mkPlane_apply_0, mkPlane_apply_1,
    Real.cos_add_pi, Real.sin_add_pi]

private lemma tVec_add_pi (θ : ℝ) : tVec (θ + Real.pi) = -tVec θ := by
  apply plane_ext <;> simp [tVec, mkPlane_apply_0, mkPlane_apply_1,
    Real.cos_add_pi, Real.sin_add_pi]

private lemma mkPlane_eq_smul_add (x y : ℝ) :
    mkPlane x y = x • mkPlane 1 0 + y • mkPlane 0 1 := by
  apply plane_ext <;> simp [mkPlane_apply_0, mkPlane_apply_1]

private lemma contDiff_mkPlane {k : ℕ∞ω} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun t => mkPlane (f t) (g t)) := by
  have h : (fun t => mkPlane (f t) (g t)) =
      fun t => f t • mkPlane 1 0 + g t • mkPlane 0 1 :=
    funext fun t => mkPlane_eq_smul_add (f t) (g t)
  rw [h]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma hasDerivAt_mkPlane {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => mkPlane (f s) (g s)) (mkPlane f' g') t := by
  have h : (fun s => mkPlane (f s) (g s)) =
      fun s => f s • mkPlane 1 0 + g s • mkPlane 0 1 :=
    funext fun s => mkPlane_eq_smul_add (f s) (g s)
  rw [h, mkPlane_eq_smul_add f' g']
  exact (hf.smul_const (mkPlane 1 0)).add (hg.smul_const (mkPlane 0 1))

private lemma contDiff_eVec (k : ℕ∞ω) : ContDiff ℝ k eVec :=
  contDiff_mkPlane (Real.contDiff_cos.of_le le_top) (Real.contDiff_sin.of_le le_top)

private lemma hasDerivAt_eVec (θ : ℝ) : HasDerivAt eVec (tVec θ) θ :=
  hasDerivAt_mkPlane (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)

private lemma exists_eVec_eq_of_norm_one {p : Plane} (hp : ‖p‖ = 1) :
    ∃ θ : ℝ, eVec θ = p := by
  let z : ℂ := ⟨p 0, p 1⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq := norm_sq_plane p
    rw [hp, one_pow] at hsq
    have h : z.re * z.re + z.im * z.im = 1 := by
      dsimp [z]; nlinarith
    rw [h, Real.sqrt_one]
  refine ⟨Complex.arg z, ?_⟩
  apply plane_ext
  · simp only [eVec, mkPlane_apply_0]
    rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)]
    simp [z, hz_norm]
  · simp only [eVec, mkPlane_apply_1]
    rw [Complex.sin_arg]
    simp [z, hz_norm]

private lemma eVec_injOn_Ico : Set.InjOn eVec (Set.Ico 0 (2 * Real.pi)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hc : Real.cos s₁ = Real.cos s₂ := by
    have := congrArg (fun p : Plane => p 0) heq
    simpa [eVec, mkPlane_apply_0] using this
  have hs : Real.sin s₁ = Real.sin s₂ := by
    have := congrArg (fun p : Plane => p 1) heq
    simpa [eVec, mkPlane_apply_1] using this
  have hexp : Complex.exp (s₁ * Complex.I) = Complex.exp (s₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hm_real : s₁ = s₂ + m * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hm
    simp at h1
    linarith
  have hm0 : m = 0 := by
    by_contra hmne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hmne
      exact_mod_cast this
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdiff : |s₁ - s₂| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
    have heq_abs : |s₁ - s₂| = |(m : ℝ)| * (2 * Real.pi) := by
      rw [show s₁ - s₂ = (m : ℝ) * (2 * Real.pi) by linarith, abs_mul,
        abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  rw [hm0] at hm_real
  simp at hm_real
  exact hm_real

/-! ## Witness 1: Unit Circle -/

/-- Non-vacuity witness 1: the Euclidean unit circle is a `C^∞` (hence `C^5`) strictly convex
oval and an ellipse. -/
theorem witness_unit_circle_proved :
    IsCkOval ∞ (Metric.sphere (0 : Plane) 1) ∧
    IsCkOval 5 (Metric.sphere (0 : Plane) 1) ∧
    IsEllipse (Metric.sphere (0 : Plane) 1) := by
  have hOval : IsOval (Metric.sphere (0 : Plane) 1) := by
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, ?_, ?_,
      (frontier_closedBall (0 : Plane) one_ne_zero).symm⟩
    · refine ⟨0, ?_⟩
      rw [interior_closedBall (0 : Plane) one_ne_zero]
      simp
    · intro p hp q hq hpq a b ha hb hab
      rw [interior_closedBall (0 : Plane) one_ne_zero, Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hp hq
      have hp_sq : (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := by
        rw [← norm_sq_plane]; nlinarith [norm_nonneg p]
      have hq_sq : (q 0) ^ 2 + (q 1) ^ 2 ≤ 1 := by
        rw [← norm_sq_plane]; nlinarith [norm_nonneg q]
      have hdiff_pos : 0 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : p 0 = q 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
        have h1 : p 1 = q 1 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
        exact hpq (plane_ext h0 h1)
      have hsq : ‖a • p + b • q‖ ^ 2 < 1 := by
        rw [norm_sq_plane]
        change (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2 < 1
        have hid : (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2 =
            a * ((p 0) ^ 2 + (p 1) ^ 2) + b * ((q 0) ^ 2 + (q 1) ^ 2) -
            a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
          linear_combination ((p 0) ^ 2 + (p 1) ^ 2) * a * hab +
            ((q 0) ^ 2 + (q 1) ^ 2) * b * hab
        nlinarith [mul_pos (mul_pos ha hb) hdiff_pos]
      nlinarith [norm_nonneg (a • p + b • q)]
  have hparam_inf : RegularParam ∞ (Metric.sphere (0 : Plane) 1) :=
    { L := 2 * Real.pi
      hL := Real.two_pi_pos
      γ := eVec
      periodic := eVec_periodic
      contDiff := contDiff_eVec ∞
      regular := fun t => by
        rw [(hasDerivAt_eVec t).deriv]
        intro h0
        have := norm_tVec t
        rw [h0, norm_zero] at this
        norm_num at this
      range_eq := by
        ext p
        simp only [Set.mem_range, Metric.mem_sphere, dist_zero_right]
        constructor
        · rintro ⟨θ, rfl⟩; exact norm_eVec θ
        · exact exists_eVec_eq_of_norm_one
      injOn := eVec_injOn_Ico }
  have hparam_5 : RegularParam 5 (Metric.sphere (0 : Plane) 1) :=
    { hparam_inf with contDiff := hparam_inf.contDiff.of_le (by norm_num) }
  exact ⟨⟨hOval, ⟨hparam_inf⟩⟩, ⟨hOval, ⟨hparam_5⟩⟩, ⟨AffineEquiv.refl ℝ Plane, by simp⟩⟩

/-! ## Witness 2: Superellipse `x^6 + y^6 = 1` with Zero Curvature at `(1, 0)` -/

private lemma pow6_strictConvexOn : StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 6) :=
  Even.strictConvexOn_pow (by decide : Even 6) (by norm_num)

private lemma superellipse_denom_ge (t : ℝ) :
    (1 / 4 : ℝ) ≤ (Real.cos t) ^ 6 + (Real.sin t) ^ 6 := by
  have hcs : (Real.cos t) ^ 2 + (Real.sin t) ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  set u := (Real.cos t) ^ 2
  set v := (Real.sin t) ^ 2
  have hpow : (Real.cos t) ^ 6 + (Real.sin t) ^ 6 = u ^ 3 + v ^ 3 := by
    dsimp [u, v]; ring
  rw [hpow]
  have hv : v = 1 - u := by linarith
  rw [hv]
  nlinarith [sq_nonneg (u - 1 / 2)]

/-- Non-vacuity witness 2: `{ (x, y) : x^6 + y^6 = 1 }` is a `C^5` strictly convex oval with
curvature `0` at `(1, 0)`. -/
theorem witness_superellipse_zero_curvature_proved :
    let Γ : Set Plane := { p : Plane | (p 0) ^ 6 + (p 1) ^ 6 = 1 }
    IsCkOval 5 Γ ∧ ∃ (p : RegularParam 5 Γ) (t : ℝ), p.γ t = mkPlane 1 0 ∧ curvature p.γ t = 0 := by
  intro Γ
  let F : Plane → ℝ := fun p => (p 0) ^ 6 + (p 1) ^ 6
  have hF_cont : Continuous F := by
    have h0 : Continuous (fun p : Plane => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous (fun p : Plane => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (h0.pow 6).add (h1.pow 6)
  let K : Set Plane := { p : Plane | F p ≤ 1 }
  let U : Set Plane := { p : Plane | F p < 1 }
  have hK_closed : IsClosed K := isClosed_le hF_cont continuous_const
  have hU_open : IsOpen U := isOpen_lt hF_cont continuous_const
  have hK_compact : IsCompact K := by
    refine (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset hK_closed (fun p hp => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpF : (p 0) ^ 6 + (p 1) ^ 6 ≤ 1 := hp
    have hp0 : (p 0) ^ 6 ≤ 1 := by
      have : 0 ≤ (p 1) ^ 6 := by positivity
      linarith
    have hp1 : (p 1) ^ 6 ≤ 1 := by
      have : 0 ≤ (p 0) ^ 6 := by positivity
      linarith
    have h0_sq : (p 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg ((p 0) ^ 2 - 1)]
    have h1_sq : (p 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1), sq_nonneg ((p 1) ^ 2 - 1)]
    have hnsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_sq_plane]
      linarith
    nlinarith [norm_nonneg p]
  have hint_eq : interior K = U := by
    apply subset_antisymm
    · intro p hp
      have hpK : p ∈ K := interior_subset hp
      have hpF : F p ≤ 1 := hpK
      by_contra hnotU
      have hFp : F p = 1 := le_antisymm hpF (not_lt.mp hnotU)
      rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
      have hF_ne0 : p ≠ 0 := by
        intro h0; rw [h0] at hFp; norm_num [F] at hFp
      have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hF_ne0
      let δ : ℝ := ε / (2 * ‖p‖)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hmem : (1 + δ) • p ∈ K := by
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, show (1 + δ) • p - p = δ • p by
          rw [add_smul, one_smul, add_sub_cancel_left], norm_smul, Real.norm_of_nonneg hδ.le]
        dsimp [δ]
        have : ε / (2 * ‖p‖) * ‖p‖ = ε / 2 := by field_simp [hp_norm.ne']
        linarith
      have hmemF : F ((1 + δ) • p) ≤ 1 := hmem
      have hF_scale : F ((1 + δ) • p) = (1 + δ) ^ 6 * F p := by
        dsimp [F]
        change ((1 + δ) * p 0) ^ 6 + ((1 + δ) * p 1) ^ 6 = (1 + δ) ^ 6 * ((p 0) ^ 6 + (p 1) ^ 6)
        ring
      rw [hFp, mul_one] at hF_scale
      have hgt : 1 < (1 + δ) ^ 6 := one_lt_pow₀ (by linarith) (by norm_num)
      linarith
    · exact interior_maximal (fun p (hp : F p < 1) => hp.le) hU_open
  have hOval : IsOval Γ := by
    refine ⟨K, hK_compact, ⟨0, by rw [hint_eq]; norm_num [U, F]⟩, ?_, ?_⟩
    · intro p hp q hq hpq a b ha hb hab
      rw [hint_eq]
      have h0 : (a * p 0 + b * q 0) ^ 6 ≤ a * (p 0) ^ 6 + b * (q 0) ^ 6 :=
        pow6_strictConvexOn.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
      have h1 : (a * p 1 + b * q 1) ^ 6 ≤ a * (p 1) ^ 6 + b * (q 1) ^ 6 :=
        pow6_strictConvexOn.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
      have hlt : (a * p 0 + b * q 0) ^ 6 + (a * p 1 + b * q 1) ^ 6 <
          a * F p + b * F q := by
        by_cases hne0 : p 0 ≠ q 0
        · have hs0 : (a * p 0 + b * q 0) ^ 6 < a * (p 0) ^ 6 + b * (q 0) ^ 6 :=
            pow6_strictConvexOn.2 (Set.mem_univ _) (Set.mem_univ _) hne0 ha hb hab
          dsimp [F]; linarith
        · push Not at hne0
          have hne1 : p 1 ≠ q 1 := fun h => hpq (plane_ext hne0 h)
          have hs1 : (a * p 1 + b * q 1) ^ 6 < a * (p 1) ^ 6 + b * (q 1) ^ 6 :=
            pow6_strictConvexOn.2 (Set.mem_univ _) (Set.mem_univ _) hne1 ha hb hab
          dsimp [F]; linarith
      have hle1 : a * F p + b * F q ≤ 1 := by
        have hp' : F p ≤ 1 := hp
        have hq' : F q ≤ 1 := hq
        nlinarith
      show F (a • p + b • q) < 1
      change (a * p 0 + b * q 0) ^ 6 + (a * p 1 + b * q 1) ^ 6 < 1
      linarith
    · rw [frontier, hK_closed.closure_eq, hint_eq]
      ext p
      change (p 0) ^ 6 + (p 1) ^ 6 = 1 ↔ F p ≤ 1 ∧ ¬ F p < 1
      dsimp [F]
      rw [not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  -- Define `C^5` regular `2π`-periodic parametrization `γ(t) = (cos⁶ t + sin⁶ t)^(-1/6) • eVec t`.
  let s : ℝ → ℝ := fun t => (Real.cos t) ^ 6 + (Real.sin t) ^ 6
  let r : ℝ → ℝ := fun t => (s t) ^ (-(1 : ℝ) / 6)
  let γ : ℝ → Plane := fun t => r t • eVec t
  have hs_pos : ∀ t, 0 < s t := fun t => lt_of_lt_of_le (by norm_num) (superellipse_denom_ge t)
  have hr_pos : ∀ t, 0 < r t := fun t => Real.rpow_pos_of_pos (hs_pos t) _
  have hs_contDiff : ContDiff ℝ 5 s :=
    ((Real.contDiff_cos.of_le le_top).pow 6).add ((Real.contDiff_sin.of_le le_top).pow 6)
  have hr_contDiff : ContDiff ℝ 5 r :=
    hs_contDiff.rpow_const_of_ne (fun t => (hs_pos t).ne')
  have hγ_contDiff : ContDiff ℝ 5 γ := hr_contDiff.smul (contDiff_eVec 5)
  have hr_pow6 : ∀ t, (r t) ^ 6 * s t = 1 := by
    intro t
    dsimp [r]
    rw [← Real.rpow_natCast ((s t) ^ (-(1 : ℝ) / 6)) 6, ← Real.rpow_mul (hs_pos t).le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ (hs_pos t).ne']
  have hγ_mem : ∀ t, γ t ∈ Γ := by
    intro t
    change (r t * Real.cos t) ^ 6 + (r t * Real.sin t) ^ 6 = 1
    calc
      (r t * Real.cos t) ^ 6 + (r t * Real.sin t) ^ 6
          = (r t) ^ 6 * s t := by dsimp [s]; ring
      _ = 1 := hr_pow6 t
  have hγ_reg : ∀ t, deriv γ t ≠ 0 := by
    intro t
    have hdr : HasDerivAt r (deriv r t) t := (hr_contDiff.differentiable (by norm_num) t).hasDerivAt
    have hdγ : HasDerivAt γ (deriv r t • eVec t + r t • tVec t) t := by
      have h := hdr.smul (hasDerivAt_eVec t)
      rwa [add_comm] at h
    rw [hdγ.deriv]
    intro h0
    have hdet : det2 (γ t) (deriv r t • eVec t + r t • tVec t) = (r t) ^ 2 := by
      dsimp [det2]
      change (r t * Real.cos t) * (deriv r t * Real.sin t + r t * Real.cos t) -
          (r t * Real.sin t) * (deriv r t * Real.cos t + r t * (-Real.sin t)) = (r t) ^ 2
      have hcs := Real.cos_sq_add_sin_sq t
      nlinarith
    rw [h0] at hdet
    have hdet0 : det2 (γ t) 0 = 0 := by
      dsimp [det2]; simp
    rw [hdet0] at hdet
    exact (sq_pos_of_pos (hr_pos t)).ne' hdet.symm
  have hγ_range : Set.range γ = Γ := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩; exact hγ_mem t
    · intro hp
      have hp_ne : p ≠ 0 := by
        intro h0; rw [h0] at hp; norm_num [Γ] at hp
      have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
      have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpn.le), inv_mul_cancel₀ hpn.ne']
      obtain ⟨t, ht⟩ := exists_eVec_eq_of_norm_one hunit
      refine ⟨t, ?_⟩
      have hp_eq : p = ‖p‖ • eVec t := by
        rw [ht, smul_smul, mul_inv_cancel₀ hpn.ne', one_smul]
      have hnorm6 : ‖p‖ ^ 6 * s t = 1 := by
        have hp' : (p 0) ^ 6 + (p 1) ^ 6 = 1 := hp
        rw [hp_eq] at hp'
        change (‖p‖ * Real.cos t) ^ 6 + (‖p‖ * Real.sin t) ^ 6 = 1 at hp'
        dsimp [s]
        linarith [show (‖p‖ * Real.cos t) ^ 6 + (‖p‖ * Real.sin t) ^ 6 =
          ‖p‖ ^ 6 * ((Real.cos t) ^ 6 + (Real.sin t) ^ 6) by ring]
      have hrt : r t = ‖p‖ := by
        have h6 : (r t) ^ 6 = ‖p‖ ^ 6 := by
          have h1 := hr_pow6 t
          have hmul : ((r t) ^ 6 - ‖p‖ ^ 6) * s t = 0 := by linarith
          have hsub := (mul_eq_zero.mp hmul).resolve_right (hs_pos t).ne'
          linarith
        have hfac : (r t - ‖p‖) * ((r t + ‖p‖) * ((r t) ^ 4 + (r t) ^ 2 * ‖p‖ ^ 2 + ‖p‖ ^ 4)) = 0 := by
          linarith [show (r t) ^ 6 - ‖p‖ ^ 6 =
            (r t - ‖p‖) * ((r t + ‖p‖) * ((r t) ^ 4 + (r t) ^ 2 * ‖p‖ ^ 2 + ‖p‖ ^ 4)) by ring]
        have hpos_fac : 0 < (r t + ‖p‖) * ((r t) ^ 4 + (r t) ^ 2 * ‖p‖ ^ 2 + ‖p‖ ^ 4) := by
          have h1 : 0 < r t + ‖p‖ := add_pos (hr_pos t) hpn
          have h2 : 0 < (r t) ^ 4 + (r t) ^ 2 * ‖p‖ ^ 2 + ‖p‖ ^ 4 := by positivity
          exact mul_pos h1 h2
        linarith [(mul_eq_zero.mp hfac).resolve_right hpos_fac.ne']
      rw [hp_eq, ← hrt]
  have hγ_inj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hnorm : r t₁ = r t₂ := by
      have h1 := congrArg (fun p : Plane => ‖p‖) heq
      simpa [γ, norm_smul, Real.norm_of_nonneg (hr_pos _).le, norm_eVec] using h1
    have hev : eVec t₁ = eVec t₂ := by
      have h1 : r t₁ • eVec t₁ = r t₁ • eVec t₂ := by simpa [γ, hnorm] using heq
      exact smul_right_injective Plane (hr_pos t₁).ne' h1
    exact eVec_injOn_Ico ht₁ ht₂ hev
  let param : RegularParam 5 Γ :=
    { L := 2 * Real.pi
      hL := Real.two_pi_pos
      γ := γ
      periodic := fun t => by
        dsimp [γ, r, s]
        rw [Real.cos_add_two_pi, Real.sin_add_two_pi, eVec_periodic]
      contDiff := hγ_contDiff
      regular := hγ_reg
      range_eq := hγ_range
      injOn := hγ_inj }
  refine ⟨⟨hOval, ⟨param⟩⟩, param, 0, ?_, ?_⟩
  · dsimp [param, γ, r, s]
    simp [eVec]
  · -- Compute `curvature γ 0 = 0`: `γ'(0) = (0, 1)` and `(γ'' 0) 0 = 0`.
    have hs'_0 : deriv s 0 = 0 := by
      have h1 : HasDerivAt (fun t => (Real.cos t) ^ 6) (6 * (Real.cos 0) ^ 5 * (-Real.sin 0)) 0 := by
        have h := (Real.hasDerivAt_cos 0).pow 6
        convert h using 1
      have h2 : HasDerivAt (fun t => (Real.sin t) ^ 6) (6 * (Real.sin 0) ^ 5 * Real.cos 0) 0 := by
        have h := (Real.hasDerivAt_sin 0).pow 6
        convert h using 1
      have hd : HasDerivAt s
          (6 * (Real.cos 0) ^ 5 * (-Real.sin 0) + 6 * (Real.sin 0) ^ 5 * Real.cos 0) 0 :=
        h1.add h2
      rw [hd.deriv]; simp
    have hr'_0 : deriv r 0 = 0 := by
      have hd : HasDerivAt r ((-(1 : ℝ) / 6) * (s 0) ^ (-(1 : ℝ) / 6 - 1) * deriv s 0) 0 := by
        have h := (hs_contDiff.differentiable (by norm_num) 0).hasDerivAt.rpow_const
          (p := -(1 : ℝ) / 6) (Or.inl (hs_pos 0).ne')
        convert h using 1; ring
      rw [hd.deriv, hs'_0, mul_zero]
    have hγ'_0 : deriv γ 0 = mkPlane 0 1 := by
      have hdr : HasDerivAt r (deriv r 0) 0 := (hr_contDiff.differentiable (by norm_num) 0).hasDerivAt
      have hdγ : HasDerivAt γ (deriv r 0 • eVec 0 + r 0 • tVec 0) 0 := by
        have h := hdr.smul (hasDerivAt_eVec 0)
        rwa [add_comm] at h
      rw [hdγ.deriv, hr'_0, zero_smul, zero_add]
      have hr0 : r 0 = 1 := by simp [r, s]
      rw [hr0, one_smul]
      apply plane_ext <;> simp [tVec, mkPlane_apply_0, mkPlane_apply_1]
    let x : ℝ → ℝ := fun t => γ t 0
    let y : ℝ → ℝ := fun t => γ t 1
    have hx_cd : ContDiff ℝ 5 x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hγ_contDiff
    have hy_cd : ContDiff ℝ 5 y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hγ_contDiff
    have hx_d1 : ∀ t, deriv x t = (deriv γ t) 0 := fun t => by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (hγ_contDiff.differentiable (by norm_num) t).hasDerivAt)
      exact h.deriv
    have hx_d2 : deriv (deriv x) 0 = (deriv (deriv γ) 0) 0 := by
      have hγ'_diff : DifferentiableAt ℝ (deriv γ) 0 :=
        ((hγ_contDiff.of_le (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)).deriv').differentiable (by norm_num) 0
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hγ'_diff.hasDerivAt
      have heq : deriv x = fun t => (deriv γ t) 0 := funext hx_d1
      rw [heq]
      exact h.deriv
    have hxy_const : ∀ t, (x t) ^ 6 + (y t) ^ 6 = 1 := hγ_mem
    have hxy_d1 : ∀ t, 6 * (x t) ^ 5 * deriv x t + 6 * (y t) ^ 5 * deriv y t = 0 := by
      intro t
      have hx' := (hx_cd.differentiable (by norm_num) t).hasDerivAt
      have hy' := (hy_cd.differentiable (by norm_num) t).hasDerivAt
      have hsum : HasDerivAt (fun s => (x s) ^ 6 + (y s) ^ 6)
          (6 * (x t) ^ 5 * deriv x t + 6 * (y t) ^ 5 * deriv y t) t := by
        have h := (hx'.pow 6).add (hy'.pow 6)
        convert h using 1
      have h0 : HasDerivAt (fun s => (x s) ^ 6 + (y s) ^ 6) 0 t := by
        have hfun : (fun s => (x s) ^ 6 + (y s) ^ 6) = fun _ => (1 : ℝ) := funext hxy_const
        rw [hfun]; exact hasDerivAt_const t (1 : ℝ)
      exact hsum.unique h0
    have hx0 : x 0 = 1 := by simp [x, γ, r, s, eVec, mkPlane_apply_0]
    have hy0 : y 0 = 0 := by simp [y, γ, r, s, eVec, mkPlane_apply_1]
    have hx'0 : deriv x 0 = 0 := by rw [hx_d1, hγ'_0]; simp [mkPlane_apply_0]
    have hx''0 : deriv (deriv x) 0 = 0 := by
      have hx' := (hx_cd.differentiable (by norm_num) 0).hasDerivAt
      have hy' := (hy_cd.differentiable (by norm_num) 0).hasDerivAt
      have hx'' := (((hx_cd.of_le (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)).deriv').differentiable
        (by norm_num) 0).hasDerivAt
      have hy'' := (((hy_cd.of_le (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)).deriv').differentiable
        (by norm_num) 0).hasDerivAt
      have ht1 : HasDerivAt (fun t => 6 * (x t) ^ 5 * deriv x t)
          ((6 * (5 * (x 0) ^ 4 * deriv x 0)) * deriv x 0 + 6 * (x 0) ^ 5 * deriv (deriv x) 0) 0 := by
        have h5 : HasDerivAt (fun t => 6 * (x t) ^ 5) (6 * (5 * (x 0) ^ 4 * deriv x 0)) 0 := by
          have h := (hx'.pow 5).const_mul 6
          convert h using 1
        exact h5.mul hx''
      have ht2 : HasDerivAt (fun t => 6 * (y t) ^ 5 * deriv y t)
          ((6 * (5 * (y 0) ^ 4 * deriv y 0)) * deriv y 0 + 6 * (y 0) ^ 5 * deriv (deriv y) 0) 0 := by
        have h5 : HasDerivAt (fun t => 6 * (y t) ^ 5) (6 * (5 * (y 0) ^ 4 * deriv y 0)) 0 := by
          have h := (hy'.pow 5).const_mul 6
          convert h using 1
        exact h5.mul hy''
      have hsum := ht1.add ht2
      have h0 : HasDerivAt (fun t => 6 * (x t) ^ 5 * deriv x t + 6 * (y t) ^ 5 * deriv y t) 0 0 := by
        have hfun : (fun t => 6 * (x t) ^ 5 * deriv x t + 6 * (y t) ^ 5 * deriv y t) =
            fun _ => (0 : ℝ) := funext hxy_d1
        rw [hfun]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have heq := hsum.unique h0
      rw [hx0, hy0, hx'0] at heq
      norm_num at heq
      exact heq
    have hγ''0_0 : (deriv (deriv γ) 0) 0 = 0 := by rw [← hx_d2, hx''0]
    dsimp [param, curvature, det2]
    rw [hγ'_0, hγ''0_0]
    simp [mkPlane_apply_0, mkPlane_apply_1]

/-! ## Section 6: Modular Helpers for Ellipse Closure -/

private lemma harmonic_ode_solution {u : ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 u)
    (hode : ∀ θ, deriv (deriv u) θ + 4 * u θ = 0) :
    ∃ c₁ c₂ : ℝ, ∀ θ, u θ = c₁ * Real.cos (2 * θ) + c₂ * Real.sin (2 * θ) := by
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by norm_num)
  have hu'_diff : Differentiable ℝ (deriv u) :=
    ((hu_cd.of_le (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).deriv').differentiable (by norm_num)
  let A : ℝ → ℝ := fun θ => u θ * Real.cos (2 * θ) - (deriv u θ / 2) * Real.sin (2 * θ)
  let B : ℝ → ℝ := fun θ => u θ * Real.sin (2 * θ) + (deriv u θ / 2) * Real.cos (2 * θ)
  have hA_deriv : ∀ θ, HasDerivAt A 0 θ := by
    intro θ
    have h2 : HasDerivAt (fun t => 2 * t) 2 θ := by
      have h := (hasDerivAt_id' θ).const_mul 2
      rwa [mul_one] at h
    have hc : HasDerivAt (fun t => Real.cos (2 * t)) (-Real.sin (2 * θ) * 2) θ :=
      HasDerivAt.comp (h₂ := Real.cos) θ (Real.hasDerivAt_cos (2 * θ)) h2
    have hs : HasDerivAt (fun t => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      HasDerivAt.comp (h₂ := Real.sin) θ (Real.hasDerivAt_sin (2 * θ)) h2
    have ht1 := (hu_diff θ).hasDerivAt.mul hc
    have ht2 := ((hu'_diff θ).hasDerivAt.div_const 2).mul hs
    convert ht1.sub ht2 using 1
    linear_combination (Real.sin (2 * θ) / 2) * hode θ
  have hB_deriv : ∀ θ, HasDerivAt B 0 θ := by
    intro θ
    have h2 : HasDerivAt (fun t => 2 * t) 2 θ := by
      have h := (hasDerivAt_id' θ).const_mul 2
      rwa [mul_one] at h
    have hc : HasDerivAt (fun t => Real.cos (2 * t)) (-Real.sin (2 * θ) * 2) θ :=
      HasDerivAt.comp (h₂ := Real.cos) θ (Real.hasDerivAt_cos (2 * θ)) h2
    have hs : HasDerivAt (fun t => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      HasDerivAt.comp (h₂ := Real.sin) θ (Real.hasDerivAt_sin (2 * θ)) h2
    have ht1 := (hu_diff θ).hasDerivAt.mul hs
    have ht2 := ((hu'_diff θ).hasDerivAt.div_const 2).mul hc
    convert ht1.add ht2 using 1
    linear_combination -(Real.cos (2 * θ) / 2) * hode θ
  have hA_const := is_const_of_deriv_eq_zero (fun θ => (hA_deriv θ).differentiableAt)
    (fun θ => (hA_deriv θ).deriv)
  have hB_const := is_const_of_deriv_eq_zero (fun θ => (hB_deriv θ).differentiableAt)
    (fun θ => (hB_deriv θ).deriv)
  refine ⟨A 0, B 0, fun θ => ?_⟩
  have hA : u θ * Real.cos (2 * θ) - (deriv u θ / 2) * Real.sin (2 * θ) = A 0 := hA_const θ 0
  have hB : u θ * Real.sin (2 * θ) + (deriv u θ / 2) * Real.cos (2 * θ) = B 0 := hB_const θ 0
  have hcs := Real.cos_sq_add_sin_sq (2 * θ)
  linear_combination Real.cos (2 * θ) * hA + Real.sin (2 * θ) * hB - u θ * hcs

/-- From `h_n'' + h_n = h_n⁻³` with `h_n > 0` and `h_n ∈ C⁵`, deduce `h_n(θ)² = e(θ)ᵀ Q e(θ)`
for a symmetric positive-definite `2 × 2` matrix `Q = [[q₀₀, q₀₁], [q₀₁, q₁₁]]`. -/
private lemma support_ode_quadratic_form {h_n : ℝ → ℝ}
    (h_n_cd : ContDiff ℝ 5 h_n)
    (h_n_pos : ∀ θ, 0 < h_n θ)
    (h_n_ode : ∀ θ, deriv (deriv h_n) θ + h_n θ = (h_n θ)⁻¹ ^ 3) :
    ∃ q₀₀ q₀₁ q₁₁ : ℝ,
      0 < q₀₀ * q₁₁ - q₀₁ ^ 2 ∧
      0 < q₀₀ + q₁₁ ∧
      (∀ θ, q₀₀ * (Real.cos θ) ^ 2 + 2 * q₀₁ * Real.cos θ * Real.sin θ +
        q₁₁ * (Real.sin θ) ^ 2 = (h_n θ) ^ 2) ∧
      (∀ θ, -q₀₀ * Real.cos θ * Real.sin θ + q₀₁ * ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) +
        q₁₁ * Real.sin θ * Real.cos θ = h_n θ * deriv h_n θ) := by
  let Eng : ℝ → ℝ := fun θ => (deriv h_n θ) ^ 2 + (h_n θ) ^ 2 + (h_n θ)⁻¹ ^ 2
  have hEng_deriv : ∀ θ, HasDerivAt Eng 0 θ := by
    intro θ
    have h1 := (h_n_cd.differentiable (by norm_num) θ).hasDerivAt
    have h2 := (((h_n_cd.of_le (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)).deriv').differentiable
      (by norm_num) θ).hasDerivAt
    have ht1 : HasDerivAt (fun t => (deriv h_n t) ^ 2) (2 * deriv h_n θ * deriv (deriv h_n) θ) θ := by
      have h := h2.pow 2; convert h using 1; ring
    have ht2 : HasDerivAt (fun t => (h_n t) ^ 2) (2 * h_n θ * deriv h_n θ) θ := by
      have h := h1.pow 2; convert h using 1; ring
    have ht3 : HasDerivAt (fun t => (h_n t)⁻¹ ^ 2) (-2 * (h_n θ)⁻¹ ^ 3 * deriv h_n θ) θ := by
      have hsq : HasDerivAt (fun t => (h_n t)⁻¹ ^ 2)
          ((2 : ℕ) * (h_n θ)⁻¹ ^ (2 - 1) * (-deriv h_n θ / (h_n θ) ^ 2)) θ :=
        (h1.inv (h_n_pos θ).ne').pow 2
      have hne : h_n θ ≠ 0 := (h_n_pos θ).ne'
      have heq : (2 : ℕ) * (h_n θ)⁻¹ ^ (2 - 1) * (-deriv h_n θ / (h_n θ) ^ 2) =
          -2 * (h_n θ)⁻¹ ^ 3 * deriv h_n θ := by
        norm_num
        field_simp [hne]
      rwa [heq] at hsq
    convert (ht1.add ht2).add ht3 using 1
    linear_combination -2 * deriv h_n θ * h_n_ode θ
  have hEng_const := is_const_of_deriv_eq_zero
    (fun θ => (hEng_deriv θ).differentiableAt) (fun θ => (hEng_deriv θ).deriv)
  set E : ℝ := Eng 0
  have hEng_eq : ∀ θ, (deriv h_n θ) ^ 2 + (h_n θ) ^ 2 + (h_n θ)⁻¹ ^ 2 = E :=
    fun θ => hEng_const θ 0
  let W : ℝ → ℝ := fun θ => (h_n θ) ^ 2
  have hW_cd : ContDiff ℝ 5 W := h_n_cd.pow 2
  have hW_d1 : ∀ θ, deriv W θ = 2 * h_n θ * deriv h_n θ := fun θ => by
    have h : HasDerivAt W (2 * h_n θ * deriv h_n θ) θ := by
      have h0 := (h_n_cd.differentiable (by norm_num) θ).hasDerivAt.pow 2
      convert h0 using 1; ring
    exact h.deriv
  have hW_d2 : ∀ θ, deriv (deriv W) θ + 4 * W θ = 2 * E := by
    intro θ
    have hfun : deriv W = fun t => 2 * h_n t * deriv h_n t := funext hW_d1
    rw [hfun]
    have h1 := (h_n_cd.differentiable (by norm_num) θ).hasDerivAt
    have h2 := (((h_n_cd.of_le (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)).deriv').differentiable
      (by norm_num) θ).hasDerivAt
    have hd : HasDerivAt (fun t => 2 * h_n t * deriv h_n t)
        (2 * deriv h_n θ * deriv h_n θ + 2 * h_n θ * deriv (deriv h_n) θ) θ :=
      (h1.const_mul 2).mul h2
    rw [hd.deriv]
    have hode := h_n_ode θ
    have heng := hEng_eq θ
    have hhne : h_n θ ≠ 0 := (h_n_pos θ).ne'
    have hmul : h_n θ * (h_n θ)⁻¹ ^ 3 = (h_n θ)⁻¹ ^ 2 := by field_simp [hhne]
    dsimp only [W]
    linear_combination 2 * h_n θ * hode + 2 * heng + 2 * hmul
  let u : ℝ → ℝ := fun θ => W θ - E / 2
  have hu_cd : ContDiff ℝ 2 u := (hW_cd.of_le (by norm_num)).sub contDiff_const
  have hu_ode : ∀ θ, deriv (deriv u) θ + 4 * u θ = 0 := by
    intro θ
    have hd1 : deriv u = deriv W := funext fun t => deriv_sub_const (E / 2)
    rw [hd1]
    dsimp only [u]
    linarith [hW_d2 θ]
  obtain ⟨c₁, c₂, hu_sol⟩ := harmonic_ode_solution hu_cd hu_ode
  have hW_sol : ∀ θ, W θ = E / 2 + c₁ * Real.cos (2 * θ) + c₂ * Real.sin (2 * θ) := fun θ => by
    have := hu_sol θ; dsimp only [u] at this; linarith
  let q₀₀ : ℝ := E / 2 + c₁
  let q₀₁ : ℝ := c₂
  let q₁₁ : ℝ := E / 2 - c₁
  have hQ_eval : ∀ θ, q₀₀ * (Real.cos θ) ^ 2 + 2 * q₀₁ * Real.cos θ * Real.sin θ +
      q₁₁ * (Real.sin θ) ^ 2 = (h_n θ) ^ 2 := by
    intro θ
    rw [show (h_n θ) ^ 2 = W θ from rfl, hW_sol θ, Real.cos_two_mul, Real.sin_two_mul]
    have hcs := Real.cos_sq_add_sin_sq θ
    dsimp [q₀₀, q₀₁, q₁₁]
    linear_combination (E / 2 - c₁) * hcs
  have hQ_deriv : ∀ θ, -q₀₀ * Real.cos θ * Real.sin θ + q₀₁ * ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) +
      q₁₁ * Real.sin θ * Real.cos θ = h_n θ * deriv h_n θ := by
    intro θ
    have hW1 := hW_d1 θ
    have hfun : W = fun t => E / 2 + c₁ * Real.cos (2 * t) + c₂ * Real.sin (2 * t) := funext hW_sol
    rw [hfun] at hW1
    have h2 : HasDerivAt (fun t => 2 * t) 2 θ := by
      have h := (hasDerivAt_id' θ).const_mul 2; rwa [mul_one] at h
    have hc := (HasDerivAt.comp (h₂ := Real.cos) θ (Real.hasDerivAt_cos (2 * θ)) h2).const_mul c₁
    have hs := (HasDerivAt.comp (h₂ := Real.sin) θ (Real.hasDerivAt_sin (2 * θ)) h2).const_mul c₂
    have htot : HasDerivAt (fun t => E / 2 + c₁ * Real.cos (2 * t) + c₂ * Real.sin (2 * t))
        (0 + c₁ * (-Real.sin (2 * θ) * 2) + c₂ * (Real.cos (2 * θ) * 2)) θ :=
      ((hasDerivAt_const θ (E / 2)).add hc).add hs
    rw [htot.deriv, Real.sin_two_mul, Real.cos_two_mul] at hW1
    have hcs := Real.cos_sq_add_sin_sq θ
    dsimp [q₀₀, q₀₁, q₁₁]
    linear_combination (1 / 2 : ℝ) * hW1 - c₂ * hcs
  have hdetQ_pos : 0 < q₀₀ * q₁₁ - q₀₁ ^ 2 := by
    have hdet_eq : q₀₀ * q₁₁ - q₀₁ ^ 2 = (E / 2) ^ 2 - (c₁ ^ 2 + c₂ ^ 2) := by
      dsimp [q₀₀, q₀₁, q₁₁]; ring
    rw [hdet_eq]
    by_cases hc0 : c₁ ^ 2 + c₂ ^ 2 = 0
    · have hW0 : 0 < E / 2 := by
        have h := hW_sol 0
        have hc10 : c₁ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
        have hpos : 0 < W 0 := sq_pos_of_pos (h_n_pos 0)
        rw [hc10] at h; simp at h; linarith
      nlinarith
    · let ρ := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hc0))
      have hρ_sq : ρ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := Real.sq_sqrt (by positivity)
      have hunit : ‖mkPlane (-c₁ / ρ) (-c₂ / ρ)‖ = 1 := by
        have hsq : ‖mkPlane (-c₁ / ρ) (-c₂ / ρ)‖ ^ 2 = 1 := by
          rw [norm_sq_plane, mkPlane_apply_0, mkPlane_apply_1]
          field_simp [hρ_pos.ne']
          linarith [hρ_sq]
        nlinarith [norm_nonneg (mkPlane (-c₁ / ρ) (-c₂ / ρ))]
      obtain ⟨φ, hφ⟩ := exists_eVec_eq_of_norm_one hunit
      have hcos : Real.cos φ = -c₁ / ρ := by
        have := congrArg (fun p : Plane => p 0) hφ
        simpa [eVec, mkPlane_apply_0] using this
      have hsin : Real.sin φ = -c₂ / ρ := by
        have := congrArg (fun p : Plane => p 1) hφ
        simpa [eVec, mkPlane_apply_1] using this
      have hW_min := hW_sol (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring, hcos, hsin] at hW_min
      have hpos : 0 < W (φ / 2) := sq_pos_of_pos (h_n_pos (φ / 2))
      have hval : c₁ * (-c₁ / ρ) + c₂ * (-c₂ / ρ) = -ρ := by
        field_simp [hρ_pos.ne']
        linarith [hρ_sq]
      have hE_gt : ρ < E / 2 := by linarith
      nlinarith [hρ_sq]
  have htrQ_pos : 0 < q₀₀ + q₁₁ := by
    have h0 : 0 < q₀₀ := by
      have := hQ_eval 0; simp at this; linarith [sq_pos_of_pos (h_n_pos 0)]
    have h1 : 0 < q₁₁ := by
      have := hQ_eval (Real.pi / 2); simp at this; linarith [sq_pos_of_pos (h_n_pos (Real.pi / 2))]
    linarith
  exact ⟨q₀₀, q₀₁, q₁₁, hdetQ_pos, htrQ_pos, hQ_eval, hQ_deriv⟩

/-- Explicit `2 × 2` SPD square root `A = (Q + √(det Q) I) / √(tr Q + 2 √(det Q))` turns a
support-function quadratic form into `IsEllipse Γ`. -/
private lemma ellipse_of_spd_quadratic_form {Γ : Set Plane} {h_n : ℝ → ℝ}
    {p₀ : Plane} {s q₀₀ q₀₁ q₁₁ : ℝ}
    (hs_pos : 0 < s)
    (h_n_pos : ∀ θ, 0 < h_n θ)
    (hdetQ_pos : 0 < q₀₀ * q₁₁ - q₀₁ ^ 2)
    (htrQ_pos : 0 < q₀₀ + q₁₁)
    (hQ_eval : ∀ θ, q₀₀ * (Real.cos θ) ^ 2 + 2 * q₀₁ * Real.cos θ * Real.sin θ +
      q₁₁ * (Real.sin θ) ^ 2 = (h_n θ) ^ 2)
    (hQ_deriv : ∀ θ, -q₀₀ * Real.cos θ * Real.sin θ + q₀₁ * ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) +
      q₁₁ * Real.sin θ * Real.cos θ = h_n θ * deriv h_n θ)
    (h_diff_eq : ∀ θ, invGauss Γ θ - p₀ = s⁻¹ • (h_n θ • eVec θ + deriv h_n θ • tVec θ))
    (h_range : Set.range (invGauss Γ) = Γ) :
    IsEllipse Γ := by
  let δ : ℝ := Real.sqrt (q₀₀ * q₁₁ - q₀₁ ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdetQ_pos
  have hδ_sq : δ ^ 2 = q₀₀ * q₁₁ - q₀₁ ^ 2 := Real.sq_sqrt hdetQ_pos.le
  let σ_tr : ℝ := Real.sqrt (q₀₀ + q₁₁ + 2 * δ)
  have hσ_pos : 0 < σ_tr := Real.sqrt_pos.mpr (by linarith)
  have hσ_sq : σ_tr ^ 2 = q₀₀ + q₁₁ + 2 * δ := Real.sq_sqrt (by linarith)
  let a₀₀ : ℝ := (q₀₀ + δ) / σ_tr
  let a₀₁ : ℝ := q₀₁ / σ_tr
  let a₁₁ : ℝ := (q₁₁ + δ) / σ_tr
  have hA2_00 : a₀₀ ^ 2 + a₀₁ ^ 2 = q₀₀ := by
    dsimp [a₀₀, a₀₁]; field_simp [hσ_pos.ne']
    linear_combination hδ_sq - q₀₀ * hσ_sq
  have hA2_01 : a₀₀ * a₀₁ + a₀₁ * a₁₁ = q₀₁ := by
    dsimp [a₀₀, a₀₁, a₁₁]; field_simp [hσ_pos.ne']
    linear_combination -q₀₁ * hσ_sq
  have hA2_11 : a₀₁ ^ 2 + a₁₁ ^ 2 = q₁₁ := by
    dsimp [a₀₁, a₁₁]; field_simp [hσ_pos.ne']
    linear_combination hδ_sq - q₁₁ * hσ_sq
  have hdetA : a₀₀ * a₁₁ - a₀₁ ^ 2 = δ := by
    dsimp [a₀₀, a₀₁, a₁₁]; field_simp [hσ_pos.ne']
    linear_combination -hδ_sq - δ * hσ_sq
  let Alin : Plane →ₗ[ℝ] Plane :=
    { toFun := fun v => mkPlane (a₀₀ * v 0 + a₀₁ * v 1) (a₀₁ * v 0 + a₁₁ * v 1)
      map_add' := fun u v => by
        apply plane_ext <;> simp [mkPlane_apply_0, mkPlane_apply_1] <;> ring
      map_smul' := fun c v => by
        apply plane_ext <;> simp [mkPlane_apply_0, mkPlane_apply_1] <;> ring }
  let Ainv : Plane →ₗ[ℝ] Plane :=
    { toFun := fun v => mkPlane ((a₁₁ * v 0 - a₀₁ * v 1) / δ) ((-a₀₁ * v 0 + a₀₀ * v 1) / δ)
      map_add' := fun u v => by
        apply plane_ext <;> simp [mkPlane_apply_0, mkPlane_apply_1] <;> ring
      map_smul' := fun c v => by
        apply plane_ext <;> simp [mkPlane_apply_0, mkPlane_apply_1] <;> ring }
  let A : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofLinearMap Alin Ainv
    (by
      ext v i
      fin_cases i
      · simp [Alin, Ainv, mkPlane_apply_0, mkPlane_apply_1]
        field_simp [hδ_pos.ne']; linear_combination v 0 * hdetA
      · simp [Alin, Ainv, mkPlane_apply_0, mkPlane_apply_1]
        field_simp [hδ_pos.ne']; linear_combination v 1 * hdetA)
    (by
      ext v i
      fin_cases i
      · simp [Alin, Ainv, mkPlane_apply_0, mkPlane_apply_1]
        field_simp [hδ_pos.ne']; linear_combination v 0 * hdetA
      · simp [Alin, Ainv, mkPlane_apply_0, mkPlane_apply_1]
        field_simp [hδ_pos.ne']; linear_combination v 1 * hdetA)
  let scaleEquiv : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofLinearMap
    (s⁻¹ • (LinearMap.id : Plane →ₗ[ℝ] Plane))
    (s • (LinearMap.id : Plane →ₗ[ℝ] Plane))
    (by ext v i; simp [smul_smul, inv_mul_cancel₀ hs_pos.ne'])
    (by ext v i; simp [smul_smul, mul_inv_cancel₀ hs_pos.ne'])
  let Tlin : Plane ≃ₗ[ℝ] Plane := A.trans scaleEquiv
  let T : Plane ≃ᵃ[ℝ] Plane := Tlin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ p₀)
  have hA_norm : ∀ θ, ‖A (eVec θ)‖ = h_n θ := by
    intro θ
    have hsq : ‖A (eVec θ)‖ ^ 2 = (h_n θ) ^ 2 := by
      rw [norm_sq_plane]
      change (a₀₀ * Real.cos θ + a₀₁ * Real.sin θ) ^ 2 +
          (a₀₁ * Real.cos θ + a₁₁ * Real.sin θ) ^ 2 = (h_n θ) ^ 2
      linear_combination (Real.cos θ) ^ 2 * hA2_00 + 2 * Real.cos θ * Real.sin θ * hA2_01 +
        (Real.sin θ) ^ 2 * hA2_11 + hQ_eval θ
    nlinarith [norm_nonneg (A (eVec θ)), h_n_pos θ]
  have hγ_eq_T : ∀ θ, invGauss Γ θ = T ((h_n θ)⁻¹ • A (eVec θ)) := by
    intro θ
    have hAA : A ((h_n θ)⁻¹ • A (eVec θ)) = h_n θ • eVec θ + deriv h_n θ • tVec θ := by
      rw [map_smul]
      have hhn : h_n θ ≠ 0 := (h_n_pos θ).ne'
      apply plane_ext
      · change (h_n θ)⁻¹ * (a₀₀ * (a₀₀ * Real.cos θ + a₀₁ * Real.sin θ) +
            a₀₁ * (a₀₁ * Real.cos θ + a₁₁ * Real.sin θ)) =
            h_n θ * Real.cos θ + deriv h_n θ * (-Real.sin θ)
        have hQ1 : a₀₀ * (a₀₀ * Real.cos θ + a₀₁ * Real.sin θ) +
            a₀₁ * (a₀₁ * Real.cos θ + a₁₁ * Real.sin θ) =
            q₀₀ * Real.cos θ + q₀₁ * Real.sin θ := by
          linear_combination Real.cos θ * hA2_00 + Real.sin θ * hA2_01
        rw [hQ1]
        field_simp [hhn]
        linear_combination Real.cos θ * hQ_eval θ - Real.sin θ * hQ_deriv θ -
          (q₀₀ * Real.cos θ + q₀₁ * Real.sin θ) * Real.cos_sq_add_sin_sq θ
      · change (h_n θ)⁻¹ * (a₀₁ * (a₀₀ * Real.cos θ + a₀₁ * Real.sin θ) +
            a₁₁ * (a₀₁ * Real.cos θ + a₁₁ * Real.sin θ)) =
            h_n θ * Real.sin θ + deriv h_n θ * Real.cos θ
        have hQ2 : a₀₁ * (a₀₀ * Real.cos θ + a₀₁ * Real.sin θ) +
            a₁₁ * (a₀₁ * Real.cos θ + a₁₁ * Real.sin θ) =
            q₀₁ * Real.cos θ + q₁₁ * Real.sin θ := by
          linear_combination Real.cos θ * hA2_01 + Real.sin θ * hA2_11
        rw [hQ2]
        field_simp [hhn]
        linear_combination Real.sin θ * hQ_eval θ + Real.cos θ * hQ_deriv θ -
          (q₀₁ * Real.cos θ + q₁₁ * Real.sin θ) * Real.cos_sq_add_sin_sq θ
    have hT_eval : T ((h_n θ)⁻¹ • A (eVec θ)) = s⁻¹ • A ((h_n θ)⁻¹ • A (eVec θ)) + p₀ := by
      change s⁻¹ • A ((h_n θ)⁻¹ • A (eVec θ)) + p₀ = s⁻¹ • A ((h_n θ)⁻¹ • A (eVec θ)) + p₀
      rfl
    rw [hT_eval, hAA, ← h_diff_eq θ, sub_add_cancel]
  refine ⟨T, ?_⟩
  rw [← h_range]
  ext p
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨(h_n θ)⁻¹ • A (eVec θ), ?_, (hγ_eq_T θ).symm⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (h_n_pos θ).le),
      hA_norm θ, inv_mul_cancel₀ (h_n_pos θ).ne']
  · rintro ⟨u, hu, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hu
    let v : Plane := A.symm u
    have hv_ne : v ≠ 0 := by
      intro h0
      have : u = 0 := by simpa [v] using congrArg A h0
      rw [this, norm_zero] at hu
      norm_num at hu
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    obtain ⟨θ, hθ⟩ := exists_eVec_eq_of_norm_one hunit
    refine ⟨θ, ?_⟩
    rw [hγ_eq_T θ]
    congr 1
    have hAe : A (eVec θ) = ‖v‖⁻¹ • u := by
      rw [hθ, map_smul]; simp [v]
    have hhn_eq : h_n θ = ‖v‖⁻¹ := by
      rw [← hA_norm θ, hAe, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), hu, mul_one]
    rw [hAe, hhn_eq, inv_inv, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]

/-- Coverage C10 (Section 6 ellipse closure, hypothesis-parametrized): `q ≡ 0` forces central
symmetry, constant Blaschke function `f`, and `Γ` an ellipse. -/
theorem claim_sec6_q_zero_ellipse_proved {Γ : Set Plane}
    (h_range : Set.range (invGauss Γ) = Γ)
    (h_inv_reg : ContDiff ℝ 4 (invGauss Γ))
    (h_supp_reg : ContDiff ℝ 5 (supportFn Γ))
    (h_supp_eq : ∀ θ : ℝ, supportFn Γ θ = ⟪invGauss Γ θ, eVec θ⟫)
    (h_Rpos : ∀ θ : ℝ, 0 < radiusCurv Γ θ)
    (h_recon : ∀ θ : ℝ, invGauss Γ θ = supportFn Γ θ • eVec θ + deriv (supportFn Γ) θ • tVec θ)
    (h_deriv : ∀ θ : ℝ, deriv (invGauss Γ) θ = radiusCurv Γ θ • tVec θ)
    (h_fmin : 0 < blaschkeMin Γ)
    (h_feq : ∀ θ : ℝ, blaschkeFn Γ θ = blaschkeMin Γ / (1 - (asymFn Γ θ) ^ 2))
    (hq : ∀ θ : ℝ, asymFn Γ θ = 0) :
    (∃ p₀ : Plane, ∀ θ : ℝ, invGauss Γ θ + invGauss Γ (θ + Real.pi) = (2 : ℝ) • p₀) ∧
    (∀ θ : ℝ, blaschkeFn Γ θ = blaschkeMin Γ) ∧
    IsEllipse Γ := by
  -- 1. Constant Blaschke function `f(θ) = f_min`.
  have hf_const : ∀ θ : ℝ, blaschkeFn Γ θ = blaschkeMin Γ := fun θ => by
    rw [h_feq θ, hq θ]; norm_num
  -- 2. `q ≡ 0` implies `R(θ + π) = R(θ)`, hence `γ(θ) + γ(θ + π) = 2 p₀` is constant.
  have hR_per : ∀ θ : ℝ, radiusCurv Γ (θ + Real.pi) = radiusCurv Γ θ := by
    intro θ
    have h0 := hq θ
    unfold asymFn Rminus Rplus at h0
    have hsum : radiusCurv Γ (θ + Real.pi) + radiusCurv Γ θ ≠ 0 :=
      (add_pos (h_Rpos (θ + Real.pi)) (h_Rpos θ)).ne'
    have hsub : radiusCurv Γ (θ + Real.pi) - radiusCurv Γ θ = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hsum
    linarith
  have hsum_deriv : ∀ θ : ℝ,
      HasDerivAt (fun t => invGauss Γ t + invGauss Γ (t + Real.pi)) 0 θ := by
    intro θ
    have h1 : HasDerivAt (invGauss Γ) (radiusCurv Γ θ • tVec θ) θ := by
      rw [← h_deriv θ]
      exact (h_inv_reg.differentiable (by norm_num) θ).hasDerivAt
    have h2 : HasDerivAt (fun t => invGauss Γ (t + Real.pi))
        (radiusCurv Γ (θ + Real.pi) • tVec (θ + Real.pi)) θ := by
      have hcomp := (h_inv_reg.differentiable (by norm_num) (θ + Real.pi)).hasDerivAt.scomp θ
        ((hasDerivAt_id' θ).add_const Real.pi)
      rw [h_deriv (θ + Real.pi), one_smul] at hcomp
      exact hcomp
    convert h1.add h2 using 1
    rw [hR_per θ, tVec_add_pi, smul_neg, add_neg_cancel]
  have hsum_const := is_const_of_deriv_eq_zero
    (fun θ => (hsum_deriv θ).differentiableAt) (fun θ => (hsum_deriv θ).deriv)
  let p₀ : Plane := ((1 : ℝ) / 2) • (invGauss Γ 0 + invGauss Γ Real.pi)
  have hsym : ∀ θ : ℝ, invGauss Γ θ + invGauss Γ (θ + Real.pi) = (2 : ℝ) • p₀ := by
    intro θ
    have h := hsum_const θ 0
    rw [zero_add] at h
    rw [h]
    dsimp [p₀]
    rw [smul_smul]
    norm_num
  refine ⟨⟨p₀, hsym⟩, hf_const, ?_⟩
  -- 3. Translate by `-p₀` and rescale by `s = f_min^(-1/4)` so `h_n'' + h_n = h_n^(-3)`.
  let s : ℝ := (blaschkeMin Γ) ^ (-(1 : ℝ) / 4)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos h_fmin _
  have hs_pow4 : s ^ 4 * blaschkeMin Γ = 1 := by
    dsimp [s]
    rw [← Real.rpow_natCast ((blaschkeMin Γ) ^ (-(1 : ℝ) / 4)) 4,
      ← Real.rpow_mul h_fmin.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ h_fmin.ne']
  let h_n : ℝ → ℝ := fun θ => s * (supportFn Γ θ - ⟪p₀, eVec θ⟫)
  have h_n_eq_halfWidth : ∀ θ, h_n θ = s * halfWidth Γ θ := by
    intro θ
    have hd : ⟪invGauss Γ θ + invGauss Γ (θ + Real.pi), eVec θ⟫ = ⟪(2 : ℝ) • p₀, eVec θ⟫ :=
      congrArg (fun v => ⟪v, eVec θ⟫) (hsym θ)
    rw [inner_add_left, real_inner_smul_left, ← h_supp_eq θ] at hd
    have hd2 : ⟪invGauss Γ (θ + Real.pi), eVec θ⟫ = -supportFn Γ (θ + Real.pi) := by
      have h1 : eVec θ = -eVec (θ + Real.pi) := by rw [eVec_add_pi θ, neg_neg]
      rw [h1, inner_neg_right, ← h_supp_eq (θ + Real.pi)]
    rw [hd2] at hd
    dsimp only [h_n, halfWidth, widthFn]
    have hdiff : supportFn Γ θ - ⟪p₀, eVec θ⟫ = (supportFn Γ θ + supportFn Γ (θ + Real.pi)) / 2 := by
      linarith
    rw [hdiff]
  have h_n_pos : ∀ θ, 0 < h_n θ := by
    intro θ
    rw [h_n_eq_halfWidth θ]
    have hhw : 0 < halfWidth Γ θ := by
      have hfpos : 0 < blaschkeFn Γ θ := by rw [hf_const θ]; exact h_fmin
      have hRtilde_pos : 0 < Rtilde Γ θ := by
        unfold Rtilde Rplus Rminus
        linarith [h_Rpos θ, h_Rpos (θ + Real.pi)]
      unfold blaschkeFn at hfpos
      have h3 : 0 < (halfWidth Γ θ) ^ 3 := pos_of_mul_pos_right hfpos hRtilde_pos.le
      nlinarith [sq_nonneg (halfWidth Γ θ)]
    exact mul_pos hs_pos hhw
  have h_n_cd : ContDiff ℝ 5 h_n := by
    have hinner : ContDiff ℝ 5 (fun θ => ⟪p₀, eVec θ⟫) := by
      have h : (fun θ => ⟪p₀, eVec θ⟫) = fun θ => p₀ 0 * Real.cos θ + p₀ 1 * Real.sin θ :=
        funext fun θ => by rw [inner_plane]; simp [eVec, mkPlane_apply_0, mkPlane_apply_1]
      rw [h]
      exact (contDiff_const.mul (Real.contDiff_cos.of_le le_top)).add
        (contDiff_const.mul (Real.contDiff_sin.of_le le_top))
    exact contDiff_const.mul (h_supp_reg.sub hinner)
  have h_n_d1 : ∀ θ, deriv h_n θ = s * (deriv (supportFn Γ) θ - ⟪p₀, tVec θ⟫) := by
    intro θ
    have hinner : HasDerivAt (fun t => ⟪p₀, eVec t⟫) ⟪p₀, tVec θ⟫ θ := by
      have h : (fun t => ⟪p₀, eVec t⟫) = fun t => p₀ 0 * Real.cos t + p₀ 1 * Real.sin t :=
        funext fun t => by rw [inner_plane]; simp [eVec, mkPlane_apply_0, mkPlane_apply_1]
      rw [h, inner_plane]
      simp only [tVec, mkPlane_apply_0, mkPlane_apply_1]
      have hd := ((Real.hasDerivAt_cos θ).const_mul (p₀ 0)).add
        ((Real.hasDerivAt_sin θ).const_mul (p₀ 1))
      convert hd using 1
    have hd := ((h_supp_reg.differentiable (by norm_num) θ).hasDerivAt.sub hinner).const_mul s
    exact hd.deriv
  have h_n_d2 : ∀ θ, deriv (deriv h_n) θ + h_n θ = s * radiusCurv Γ θ := by
    intro θ
    have hfun : deriv h_n = fun t => s * (deriv (supportFn Γ) t - ⟪p₀, tVec t⟫) := funext h_n_d1
    rw [hfun]
    have hinner : HasDerivAt (fun t => ⟪p₀, tVec t⟫) (-⟪p₀, eVec θ⟫) θ := by
      have h : (fun t => ⟪p₀, tVec t⟫) = fun t => p₀ 0 * (-Real.sin t) + p₀ 1 * Real.cos t :=
        funext fun t => by rw [inner_plane]; simp [tVec, mkPlane_apply_0, mkPlane_apply_1]
      rw [h, inner_plane]
      simp only [eVec, mkPlane_apply_0, mkPlane_apply_1]
      have hd := (((Real.hasDerivAt_sin θ).neg).const_mul (p₀ 0)).add
        ((Real.hasDerivAt_cos θ).const_mul (p₀ 1))
      convert hd using 1; ring
    have hsupp'_diff : DifferentiableAt ℝ (deriv (supportFn Γ)) θ :=
      ((h_supp_reg.of_le (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)).deriv').differentiable (by norm_num) θ
    have hd : HasDerivAt (fun t => s * (deriv (supportFn Γ) t - ⟪p₀, tVec t⟫))
        (s * (deriv (deriv (supportFn Γ)) θ - (-⟪p₀, eVec θ⟫))) θ :=
      (hsupp'_diff.hasDerivAt.sub hinner).const_mul s
    rw [hd.deriv]
    dsimp only [h_n, radiusCurv]
    ring
  have h_n_ode : ∀ θ, deriv (deriv h_n) θ + h_n θ = (h_n θ)⁻¹ ^ 3 := by
    intro θ
    rw [h_n_d2 θ, h_n_eq_halfWidth θ]
    have hf := hf_const θ
    unfold blaschkeFn Rtilde Rplus Rminus at hf
    rw [hR_per θ] at hf
    have hR : radiusCurv Γ θ * (halfWidth Γ θ) ^ 3 = blaschkeMin Γ := by linarith
    have hhw_ne : halfWidth Γ θ ≠ 0 := by
      have := h_n_pos θ
      rw [h_n_eq_halfWidth θ] at this
      exact (pos_of_mul_pos_right this hs_pos.le).ne'
    field_simp [hs_pos.ne', hhw_ne]
    nlinarith [hs_pow4, hR]
  have h_diff_eq : ∀ θ, invGauss Γ θ - p₀ = s⁻¹ • (h_n θ • eVec θ + deriv h_n θ • tVec θ) := by
    intro θ
    have hrec := h_recon θ
    have hp0_decomp : p₀ = ⟪p₀, eVec θ⟫ • eVec θ + ⟪p₀, tVec θ⟫ • tVec θ := by
      apply plane_ext
      · rw [inner_plane, inner_plane]
        change p₀ 0 = (p₀ 0 * Real.cos θ + p₀ 1 * Real.sin θ) * Real.cos θ +
            (p₀ 0 * (-Real.sin θ) + p₀ 1 * Real.cos θ) * (-Real.sin θ)
        linear_combination -(p₀ 0) * Real.cos_sq_add_sin_sq θ
      · rw [inner_plane, inner_plane]
        change p₀ 1 = (p₀ 0 * Real.cos θ + p₀ 1 * Real.sin θ) * Real.sin θ +
            (p₀ 0 * (-Real.sin θ) + p₀ 1 * Real.cos θ) * Real.cos θ
        linear_combination -(p₀ 1) * Real.cos_sq_add_sin_sq θ
    rw [hrec, hp0_decomp, h_n_d1 θ]
    dsimp only [h_n]
    apply plane_ext
    · change (supportFn Γ θ * Real.cos θ + deriv (supportFn Γ) θ * (-Real.sin θ)) -
          (⟪p₀, eVec θ⟫ * Real.cos θ + ⟪p₀, tVec θ⟫ * (-Real.sin θ)) =
          s⁻¹ * (s * (supportFn Γ θ - ⟪p₀, eVec θ⟫) * Real.cos θ +
            s * (deriv (supportFn Γ) θ - ⟪p₀, tVec θ⟫) * (-Real.sin θ))
      field_simp [hs_pos.ne']
      ring
    · change (supportFn Γ θ * Real.sin θ + deriv (supportFn Γ) θ * Real.cos θ) -
          (⟪p₀, eVec θ⟫ * Real.sin θ + ⟪p₀, tVec θ⟫ * Real.cos θ) =
          s⁻¹ * (s * (supportFn Γ θ - ⟪p₀, eVec θ⟫) * Real.sin θ +
            s * (deriv (supportFn Γ) θ - ⟪p₀, tVec θ⟫) * Real.cos θ)
      field_simp [hs_pos.ne']
      ring
  obtain ⟨q₀₀, q₀₁, q₁₁, hdetQ_pos, htrQ_pos, hQ_eval, hQ_deriv⟩ :=
    support_ode_quadratic_form h_n_cd h_n_pos h_n_ode
  exact ellipse_of_spd_quadratic_form hs_pos h_n_pos hdetQ_pos htrQ_pos hQ_eval hQ_deriv
    h_diff_eq h_range

end GKT.Proofs
