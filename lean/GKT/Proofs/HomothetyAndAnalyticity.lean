/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Proofs.MainAssembly
public import GKT.Proofs.EllipseClosure
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section

/-!
# Additional Coverage and Non-Vacuity Proofs

Proves three supplementary results strengthening paper coverage and non-vacuity:
1. `Vtilde_analyticOnNhd_proved`: `Vtilde` is real-analytic (`AnalyticOnNhd ℝ`) on `(-1, 1)`.
2. `claim_sec6_homothety_bridge_proved`: global homothety normalization `M = f_min^{-1/4} I`
   producing a normalized `C^5` commuting oval `Γ' = M '' Γ` with `blaschkeMin Γ' = 1`,
   `f' = (1 - q'^2)⁻¹`, and intrinsic-coordinate functions `(q_τ, f_τ, τ₂)` satisfying all
   analytic and Radon-duality hypotheses of Propositions 6.1 and 6.2.
3. `witness_superellipse_not_commuting_proved`: the `C^5` superellipse `x^6 + y^6 = 1`
   fails conjugate commutativity and is not an ellipse.
-/

open scoped ContDiff RealInnerProductSpace Topology

namespace GKT.Proofs

/-! ## 1. Real-Analyticity of `Vtilde` on `(-1, 1)` -/

/-- Power-series coefficients of `Vtilde(z) = 192 ∑_{n ≥ 1} z^n / (2n - 2/3)`. -/
private noncomputable def vtildeCoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 => 192 / (2 * (n + 1 : ℝ) - 2 / 3)

private lemma vtildeCoeff_bound (n : ℕ) : |vtildeCoeff n| ≤ 192 := by
  cases n with
  | zero =>
    simp [vtildeCoeff]
  | succ k =>
    have hden : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) - 2 / 3 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) - 2 / 3 := by linarith
    simp only [vtildeCoeff]
    rw [abs_of_pos (div_pos (by norm_num) hpos)]
    exact div_le_self (by norm_num) hden

/-- `Vtilde` admits a convergent real power series on the open unit ball `(-1, 1)`. -/
private lemma hasFPowerSeriesOnBall_Vtilde :
    HasFPowerSeriesOnBall Vtilde (FormalMultilinearSeries.ofScalars ℝ vtildeCoeff) 0 1 where
  r_le := by
    apply FormalMultilinearSeries.le_radius_of_bound (C := 192) (r := (1 : NNReal))
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    simpa using vtildeCoeff_bound n
  r_pos := zero_lt_one
  hasSum := by
    intro y hy
    rw [Metric.mem_eball, edist_zero_right] at hy
    have hy' : |y| < 1 := by
      have h1 : ‖y‖ₑ < ((1 : NNReal) : ENNReal) := hy
      rw [enorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs] at h1
      exact h1
    have hsum := (claim_sec6_Vtilde_convergent_proved y hy').1.hasSum.mul_left 192
    rw [zero_add, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq,
      vtildeCoeff, zero_smul, sub_zero]
    convert hsum using 1
    · ext n
      simp only [smul_eq_mul]
      ring
    · simp [Vtilde]

/-- The potential `Vtilde(z) = 192 ∑_{n=1}^∞ z^n / (2n - 2/3)` is real-analytic on `(-1, 1)`. -/
theorem Vtilde_analyticOnNhd_proved : AnalyticOnNhd ℝ Vtilde (Set.Ioo (-1) 1) := by
  have h := hasFPowerSeriesOnBall_Vtilde.analyticOnNhd
  have hball : Set.Ioo (-1 : ℝ) 1 = Metric.eball (0 : ℝ) 1 := by
    ext z
    rw [Set.mem_Ioo, Metric.mem_eball, edist_zero_right]
    change -1 < z ∧ z < 1 ↔ ‖z‖ₑ < ((1 : NNReal) : ENNReal)
    rw [enorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, abs_lt]
  rwa [hball]

/-! ## 2. Global Homothety Normalization and Section 6 Bridge -/

private lemma isCkOval_homothety {k : ℕ∞ω} {Γ : Set Plane} (hΓ : IsCkOval k Γ)
    {α : ℝ} (hα : 0 < α) :
    IsCkOval k ((fun x : Plane => α • x) '' Γ) := by
  let M : Plane ≃ₗ[ℝ] Plane := LinearEquiv.smulOfNeZero ℝ Plane α hα.ne'
  have hImg : (fun x : Plane => α • x) '' Γ = M '' Γ := rfl
  rw [hImg]
  refine ⟨isOval_affine_image hΓ.1 M.toAffineEquiv, ?_⟩
  rcases hΓ.2 with ⟨p⟩
  refine ⟨⟨p.L, p.hL, fun s => α • p.γ s, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s
    simp [p.periodic s]
  · exact (contDiff_const (c := α)).smul p.contDiff
  · intro s
    have hcd : DifferentiableAt ℝ p.γ s := by
      have hd := p.regular s
      by_contra hnd
      exact hd (deriv_zero_of_not_differentiableAt hnd)
    have hd : HasDerivAt (fun t => α • p.γ t) (α • deriv p.γ s) s :=
      hcd.hasDerivAt.const_smul α
    rw [hd.deriv]
    exact smul_ne_zero hα.ne' (p.regular s)
  · ext q
    simp only [Set.mem_range, Set.mem_image, M, LinearEquiv.smulOfNeZero_apply]
    constructor
    · rintro ⟨s, rfl⟩
      have hmem : p.γ s ∈ Set.range p.γ := ⟨s, rfl⟩
      rw [p.range_eq] at hmem
      exact ⟨p.γ s, hmem, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← p.range_eq] at hx
      rcases hx with ⟨s, rfl⟩
      exact ⟨s, rfl⟩
  · intro s₁ hs₁ s₂ hs₂ h
    exact p.injOn hs₁ hs₂ (smul_right_injective Plane hα.ne' h)

private lemma hasConjugateCommutativity_homothety {Γ : Set Plane}
    (hOval : IsOval Γ) (hcomm : HasConjugateCommutativity Γ) {α : ℝ} (hα : 0 < α) :
    HasConjugateCommutativity ((fun x : Plane => α • x) '' Γ) := by
  let M : Plane ≃ₗ[ℝ] Plane := LinearEquiv.smulOfNeZero ℝ Plane α hα.ne'
  let T : Plane ≃ᵃ[ℝ] Plane := M.toAffineEquiv
  have hImg : (fun x : Plane => α • x) '' Γ = T '' Γ := rfl
  rw [hImg]
  have hOval' : IsOval (T '' Γ) := isOval_affine_image hOval T
  have hdir_fix : ∀ w : RP1,
      Projectivization.mk ℝ (T.linear.symm w.rep)
        (T.linear.symm.map_ne_zero_iff.mpr w.rep_nonzero) = w := by
    intro w
    conv_rhs => rw [← w.mk_rep]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 α⁻¹ (inv_ne_zero hα.ne'), rfl⟩
  have hT_sub : ∀ (w : RP1) (x : Plane), T x - T 0 ∈ w.submodule ↔ x ∈ w.submodule := by
    intro w x
    change α • x - α • 0 ∈ w.submodule ↔ x ∈ w.submodule
    rw [smul_zero, sub_zero]
    exact ⟨fun h => by
      have h' := w.submodule.smul_mem α⁻¹ h
      rwa [inv_smul_smul₀ hα.ne'] at h',
      fun h => w.submodule.smul_mem α h⟩
  have htang_iff : ∀ (u : RP1) (p : Plane),
      IsTangencyPoint (T '' Γ) u (T p) ↔ IsTangencyPoint Γ u p := by
    intro u p
    constructor
    · rintro ⟨hp', huniq⟩
      have hp : p ∈ Γ := by
        rcases hp' with ⟨x, hx, hxp⟩
        rwa [T.injective hxp] at hx
      refine ⟨hp, fun q hq hqp => ?_⟩
      have hmem : T q ∈ T '' Γ := ⟨q, hq, rfl⟩
      have hdiff : T q - T p ∈ u.submodule := by
        change α • q - α • p ∈ u.submodule
        rw [← smul_sub]
        exact u.submodule.smul_mem α hqp
      exact T.injective (huniq (T q) hmem hdiff)
    · rintro ⟨hp, huniq⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro q' ⟨q, hq, rfl⟩ hdiff
      have hqp : q - p ∈ u.submodule := by
        change α • q - α • p ∈ u.submodule at hdiff
        have h1 : α • (q - p) ∈ u.submodule := by
          simpa [smul_sub] using hdiff
        have h2 := u.submodule.smul_mem α⁻¹ h1
        rwa [inv_smul_smul₀ hα.ne'] at h2
      rw [huniq q hq hqp]
  have hconj_eq : ∀ u : RP1, conjugateDirection (T '' Γ) u = conjugateDirection Γ u := by
    intro u
    symm
    rw [← conjugateDirection_eq_iff hOval' u (conjugateDirection Γ u)]
    rcases conjugateDirection_spec hOval u with ⟨A, B, hAB, hA, hB, hmem⟩
    refine ⟨T A, T B, fun h => hAB (T.injective h),
      (htang_iff u A).mpr hA, (htang_iff u B).mpr hB, ?_⟩
    rw [hmem, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 α⁻¹ (inv_ne_zero hα.ne'), ?_⟩
    change α⁻¹ • (α • A - α • B) = A - B
    rw [← smul_sub, inv_smul_smul₀ hα.ne']
  have hinv_eq : ∀ (w : RP1) (x : Γ),
      (chordInvolution (T '' Γ) w ⟨T x.1, ⟨x.1, x.2, rfl⟩⟩).1 =
        T (chordInvolution Γ w x).1 := by
    intro w x
    have h := chordInvolution_affine_image hOval T w x
    rw [hdir_fix w] at h
    exact h
  intro u
  rw [hconj_eq u]
  set v := conjugateDirection Γ u
  funext y
  apply Subtype.ext
  rcases y.2 with ⟨x, hx, hxy⟩
  have hstep1 : ∀ (z : Γ),
      (chordMap (T '' Γ) u v ⟨T z.1, ⟨z.1, z.2, rfl⟩⟩).1 = T (chordMap Γ u v z).1 := by
    intro z
    simp only [chordMap, Function.comp_apply]
    have h1 := hinv_eq v z
    have h2 := hinv_eq u (chordInvolution Γ v z)
    have heq : chordInvolution (T '' Γ) v ⟨T z.1, ⟨z.1, z.2, rfl⟩⟩ =
        ⟨T (chordInvolution Γ v z).1, ⟨(chordInvolution Γ v z).1, (chordInvolution Γ v z).2, rfl⟩⟩ :=
      Subtype.ext h1
    rw [heq, h2]
  have hy_eq : y = ⟨T x, ⟨x, hx, rfl⟩⟩ := Subtype.ext hxy.symm
  rw [hy_eq]
  simp only [Function.comp_apply, id_eq]
  have h1 := hstep1 ⟨x, hx⟩
  have h2 := hstep1 (chordMap Γ u v ⟨x, hx⟩)
  have heq : chordMap (T '' Γ) u v ⟨T x, ⟨x, hx, rfl⟩⟩ =
      ⟨T (chordMap Γ u v ⟨x, hx⟩).1, ⟨(chordMap Γ u v ⟨x, hx⟩).1, (chordMap Γ u v ⟨x, hx⟩).2, rfl⟩⟩ :=
    Subtype.ext h1
  rw [heq, h2]
  have hc := congrFun (hcomm u) ⟨x, hx⟩
  simp only [Function.comp_apply, id_eq] at hc
  rw [hc]

private lemma det_smulOfNeZero_plane {α : ℝ} (hα : α ≠ 0) :
    LinearMap.det (LinearEquiv.smulOfNeZero ℝ Plane α hα).toLinearMap = α ^ 2 := by
  have hlin : (LinearEquiv.smulOfNeZero ℝ Plane α hα).toLinearMap =
      α • (LinearMap.id : Plane →ₗ[ℝ] Plane) := by
    ext v i; simp
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  simp [Plane]

/-- Global homothety normalization and bridge from an oval `Γ` to the Section 6 normalized ODE
and Radon-duality system (Propositions 6.1 and 6.2).

Under `IsCkOval 5 Γ` and `HasConjugateCommutativity Γ`, applying the global homothety
`Γ' = α • Γ` with `α = f_min^{-1/4}` produces a `C^5` commuting oval with `blaschkeMin Γ' = 1`,
`f'(θ) = f(θ) / f_min = (1 - q'(θ)²)⁻¹`, and intrinsic-coordinate functions `q_τ, f_τ, τ₂`
satisfying all regularity, antiperiodicity, conservation-law, and Radon-duality hypotheses
of Propositions 6.1 and 6.2. -/
theorem claim_sec6_homothety_bridge_proved {Γ : Set Plane}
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
          (blaschkeFn Γ' ∘ θOfTau) τ₁ / K' ^ 2) := by
  intro fmin α Γ'
  have h32 := lem_3_2_of_lem_3_1 lem_3_1_order3_aux hΓ hcomm
  have h4c := prop_4_1_c_of_lem_3_2 hΓ hcomm h32
  have hfmin_pos : 0 < fmin := h4c.1
  have hsq1 : 0 < Real.sqrt fmin := Real.sqrt_pos.mpr hfmin_pos
  have hsq2 : 0 < Real.sqrt (Real.sqrt fmin) := Real.sqrt_pos.mpr hsq1
  have hα_pos : 0 < α := inv_pos.mpr hsq2
  have hα4 : α ^ 4 = fmin⁻¹ := by
    dsimp only [α]
    rw [inv_pow]
    congr 1
    calc (Real.sqrt (Real.sqrt fmin)) ^ 4
        = ((Real.sqrt (Real.sqrt fmin)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt fmin) ^ 2 := by rw [Real.sq_sqrt hsq1.le]
      _ = fmin := Real.sq_sqrt hfmin_pos.le
  have hΓ' : IsCkOval 5 Γ' := isCkOval_homothety hΓ hα_pos
  have hcomm' : HasConjugateCommutativity Γ' :=
    hasConjugateCommutativity_homothety hΓ.1 hcomm hα_pos
  -- Apply Lemma 5.1 to `M = α • id` with `θhat = id`.
  let M : Plane ≃ₗ[ℝ] Plane := LinearEquiv.smulOfNeZero ℝ Plane α hα_pos.ne'
  have hdet : LinearMap.det M.toLinearMap = α ^ 2 := det_smulOfNeZero_plane hα_pos.ne'
  have hdet_pos : 0 < LinearMap.det M.toLinearMap := by
    rw [hdet]; exact sq_pos_of_pos hα_pos
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hfq_scale : ∀ θ : ℝ, blaschkeFn Γ' θ = blaschkeFn Γ θ / fmin ∧ asymFn Γ' θ = asymFn Γ θ := by
    intro θ
    have h51 := lem_5_1_proved hΓ ⟨hreg.2.1, hreg.2.2.2.2.2.2.2.1⟩ M hdet_pos θ θ id
      contDiffAt_id rfl (fun φ => ⟨α⁻¹, inv_pos.mpr hα_pos, fun x => by
        change ⟪x, eVec φ⟫ = α⁻¹ * ⟪α • x, eVec φ⟫
        rw [inner_smul_left]
        simp only [conj_trivial]
        field_simp [hα_pos.ne']⟩)
    have hΓ'_eq : M '' Γ = Γ' := rfl
    rw [hΓ'_eq] at h51
    refine ⟨?_, h51.2.1⟩
    rw [h51.2.2, hdet]
    have h4 : (α ^ 2) ^ 2 = fmin⁻¹ := by
      calc (α ^ 2) ^ 2 = α ^ 4 := by ring
        _ = fmin⁻¹ := hα4
    rw [h4, inv_mul_eq_div]
  have hfmin'_eq : blaschkeMin Γ' = 1 := by
    have h32' := lem_3_2_of_lem_3_1 lem_3_1_order3_aux hΓ' hcomm'
    have h4c' := prop_4_1_c_of_lem_3_2 hΓ' hcomm' h32'
    -- `blaschkeFn Γ' θ = blaschkeMin Γ' / (1 - q(θ)²)` and also `= f(θ) / fmin = 1 / (1 - q(θ)²)`.
    have h0 := h4c'.2.2 0
    have h1 := (hfq_scale 0).1
    have h2 := h4c.2.2 0
    have hq_eq := (hfq_scale 0).2
    have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
    have h1q : 1 - (asymFn Γ 0) ^ 2 ≠ 0 := by
      have hb := hsetup.2.2.2.2.2.2.2.2.2.2.2.2.1 0
      nlinarith
    rw [h1, h2, hq_eq] at h0
    have hdiv : blaschkeMin Γ' / (1 - (asymFn Γ 0) ^ 2) = 1 / (1 - (asymFn Γ 0) ^ 2) := by
      rw [← h0, div_div, mul_comm, ← div_div, div_self hfmin_pos.ne']
    exact (div_left_inj' h1q).mp hdiv
  have hf'_inv : ∀ θ : ℝ, blaschkeFn Γ' θ = (1 - (asymFn Γ' θ) ^ 2)⁻¹ := by
    intro θ
    have h32' := lem_3_2_of_lem_3_1 lem_3_1_order3_aux hΓ' hcomm'
    have h4c' := prop_4_1_c_of_lem_3_2 hΓ' hcomm' h32'
    rw [h4c'.2.2 θ, hfmin'_eq, one_div]
  -- Extract Section 2, 4, 5 properties of the normalized oval `Γ'`.
  have hsetup' := claim_sec2_setup_properties_proved hΓ' hcomm'
  have hw'_pos : ∀ θ, 0 < widthFn Γ' θ := hsetup'.2.2.2.1
  have hw'_per : Function.Periodic (widthFn Γ') Real.pi := hsetup'.2.2.2.2.1
  have hq'_reg : ContDiff ℝ 3 (asymFn Γ') := hsetup'.2.2.2.2.2.2.2.2.2.2.2.1
  have hq'_bd : ∀ θ, -1 < asymFn Γ' θ ∧ asymFn Γ' θ < 1 :=
    hsetup'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq'_anti : ∀ θ, asymFn Γ' (θ + Real.pi) = -asymFn Γ' θ :=
    hsetup'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ'_reg : ContDiff ℝ 6 (tauFn Γ') :=
    hsetup'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ'_mono : StrictMono (tauFn Γ') :=
    hsetup'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ'_deriv : ∀ θ, deriv (tauFn Γ') θ = (widthFn Γ' θ)⁻¹ ^ 2 :=
    hsetup'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h4a' := prop_4_1_a_proved hΓ' hcomm'
  have h4b' := prop_4_1_b_proved hΓ' hcomm'
  have h52' := prop_5_2_of_local_invariants
    lem_3_1_order3_aux lem_3_1_order5_aux lem_3_3_aux hΓ' hcomm'
  rcases h52' with ⟨K₀, hcons'⟩
  set K' : ℝ := det2 (symCurve Γ' 0) (symCurve Γ' (conjugateAngle Γ' 0))
  have hK'_pos : 0 < K' := h4b'.1
  have hradon' := h4b'.2
  -- Build global `C⁶` inverse `θOfTau` of `tauFn Γ'`.
  set T : ℝ := tauFn Γ' Real.pi
  have hτ'_zero : tauFn Γ' 0 = 0 := by simp [tauFn]
  have hT_pos : 0 < T := by
    have := hτ'_mono Real.pi_pos
    simpa [T, hτ'_zero] using this
  have hτ'_shift : ∀ θ : ℝ, tauFn Γ' (θ + Real.pi) = tauFn Γ' θ + T := by
    have hdiff : ∀ θ : ℝ, HasDerivAt (fun t => tauFn Γ' (t + Real.pi) - tauFn Γ' t) 0 θ := by
      intro θ
      have h1 : HasDerivAt (fun t => tauFn Γ' (t + Real.pi)) (deriv (tauFn Γ') (θ + Real.pi)) θ := by
        have h := HasDerivAt.comp (h₂ := tauFn Γ') θ
          (hτ'_reg.differentiable (by norm_num) (θ + Real.pi)).hasDerivAt
          ((hasDerivAt_id' θ).add_const Real.pi)
        rwa [mul_one] at h
      have h2 : HasDerivAt (tauFn Γ') (deriv (tauFn Γ') θ) θ :=
        (hτ'_reg.differentiable (by norm_num) θ).hasDerivAt
      convert h1.sub h2 using 1
      rw [hτ'_deriv (θ + Real.pi), hτ'_deriv θ, hw'_per θ, sub_self]
    have hconst := is_const_of_deriv_eq_zero
      (fun θ => (hdiff θ).differentiableAt) (fun θ => (hdiff θ).deriv)
    intro θ
    have h := hconst θ 0
    simp only [zero_add, hτ'_zero, sub_zero] at h
    dsimp [T]
    linarith
  have hτ'_nat : ∀ n : ℕ, tauFn Γ' ((n : ℝ) * Real.pi) = (n : ℝ) * T := by
    intro n
    induction n with
    | zero => simp [hτ'_zero]
    | succ k ih =>
      push_cast
      rw [show ((k : ℝ) + 1) * Real.pi = (k : ℝ) * Real.pi + Real.pi by ring, hτ'_shift, ih]
      ring
  have hτ'_neg_nat : ∀ n : ℕ, tauFn Γ' (-((n : ℝ) * Real.pi)) = -((n : ℝ) * T) := by
    intro n
    induction n with
    | zero => simp [hτ'_zero]
    | succ k ih =>
      push_cast
      have h1 := hτ'_shift (-(((k : ℝ) + 1) * Real.pi))
      rw [show -(((k : ℝ) + 1) * Real.pi) + Real.pi = -((k : ℝ) * Real.pi) by ring, ih] at h1
      linarith
  have hτ'_surj : Function.Surjective (tauFn Γ') := by
    intro y
    have hcont : Continuous (tauFn Γ') := hτ'_reg.continuous
    obtain ⟨n, hn⟩ := exists_nat_gt (|y| / T)
    have hyn : |y| < (n : ℝ) * T := (div_lt_iff₀ hT_pos).mp hn
    have hlow : tauFn Γ' (-((n : ℝ) * Real.pi)) ≤ y := by
      rw [hτ'_neg_nat n]; linarith [neg_abs_le y]
    have hhigh : y ≤ tauFn Γ' ((n : ℝ) * Real.pi) := by
      rw [hτ'_nat n]; linarith [le_abs_self y]
    have hle : -((n : ℝ) * Real.pi) ≤ (n : ℝ) * Real.pi := by
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨θ, hθ⟩
  let eτ : ℝ ≃ ℝ := Equiv.ofBijective (tauFn Γ') ⟨hτ'_mono.injective, hτ'_surj⟩
  let θOfTau : ℝ → ℝ := eτ.symm
  have h_right : ∀ τ, tauFn Γ' (θOfTau τ) = τ := eτ.apply_symm_apply
  have h_left : ∀ θ, θOfTau (tauFn Γ' θ) = θ := eτ.symm_apply_apply
  have hθOfTau_shift : ∀ τ, θOfTau (τ + T) = θOfTau τ + Real.pi := by
    intro τ
    apply hτ'_mono.injective
    rw [h_right, hτ'_shift, h_right]
  have hθOfTau_reg : ContDiff ℝ 6 θOfTau := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    set θ := θOfTau τ
    have hτ_at : ContDiffAt ℝ 6 (tauFn Γ') θ := hτ'_reg.contDiffAt
    have hd_pos : 0 < (widthFn Γ' θ)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (hw'_pos θ))
    have hderiv_at : HasDerivAt (tauFn Γ') ((widthFn Γ' θ)⁻¹ ^ 2) θ := by
      rw [← hτ'_deriv θ]
      exact (hτ'_reg.differentiable (by norm_num) θ).hasDerivAt
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 ((widthFn Γ' θ)⁻¹ ^ 2) hd_pos.ne')
    have hfderiv : HasFDerivAt (tauFn Γ') (f' : ℝ →L[ℝ] ℝ) θ := by
      convert hderiv_at.hasFDerivAt using 1
      ext; simp [f', ContinuousLinearEquiv.unitsEquivAut]
    have hloc := hτ_at.to_localInverse hfderiv (by norm_num)
    have hloc_eq : θOfTau =ᶠ[𝓝 τ] hτ_at.localInverse hfderiv (by norm_num) := by
      have hopen : (hτ_at.toOpenPartialHomeomorph (tauFn Γ') hfderiv (by norm_num)).target ∈ 𝓝 τ := by
        have hmem := hτ_at.image_mem_toOpenPartialHomeomorph_target hfderiv (by norm_num)
        rw [show tauFn Γ' θ = τ from h_right τ] at hmem
        exact (hτ_at.toOpenPartialHomeomorph (tauFn Γ') hfderiv (by norm_num)).open_target.mem_nhds hmem
      filter_upwards [hopen] with t ht
      have hmap := (hτ_at.toOpenPartialHomeomorph (tauFn Γ') hfderiv (by norm_num)).right_inv ht
      have hcoe : (hτ_at.toOpenPartialHomeomorph (tauFn Γ') hfderiv (by norm_num)).symm t =
          hτ_at.localInverse hfderiv (by norm_num) t := rfl
      rw [hcoe] at hmap
      have hcoe2 : (hτ_at.toOpenPartialHomeomorph (tauFn Γ') hfderiv (by norm_num))
          (hτ_at.localInverse hfderiv (by norm_num) t) =
          tauFn Γ' (hτ_at.localInverse hfderiv (by norm_num) t) := rfl
      rw [hcoe2] at hmap
      apply hτ'_mono.injective
      rw [h_right t, hmap]
    rw [show tauFn Γ' θ = τ from h_right τ] at hloc
    exact hloc.congr_of_eventuallyEq hloc_eq
  have hθOfTau_deriv : ∀ τ, deriv θOfTau τ = (widthFn Γ' (θOfTau τ)) ^ 2 := by
    intro τ
    have h1 : HasDerivAt (fun t => tauFn Γ' (θOfTau t))
        (deriv (tauFn Γ') (θOfTau τ) * deriv θOfTau τ) τ :=
      (hτ'_reg.differentiable (by norm_num) (θOfTau τ)).hasDerivAt.comp τ
        (hθOfTau_reg.differentiable (by norm_num) τ).hasDerivAt
    have h2 : HasDerivAt (fun t => tauFn Γ' (θOfTau t)) 1 τ := by
      have heq : (fun t => tauFn Γ' (θOfTau t)) = id := funext h_right
      rw [heq]; exact hasDerivAt_id' τ
    have heq := h1.unique h2
    rw [hτ'_deriv (θOfTau τ)] at heq
    have hw_ne : widthFn Γ' (θOfTau τ) ≠ 0 := (hw'_pos (θOfTau τ)).ne'
    field_simp [hw_ne] at heq ⊢
    linarith
  have hqτ_reg : ContDiff ℝ 3 (asymFn Γ' ∘ θOfTau) :=
    hq'_reg.comp (hθOfTau_reg.of_le (by norm_num))
  have hqτ_deriv1 : ∀ τ, deriv (asymFn Γ' ∘ θOfTau) τ = tauDeriv Γ' (asymFn Γ') (θOfTau τ) := by
    intro τ
    have h := HasDerivAt.comp (h₂ := asymFn Γ') τ
      (hq'_reg.differentiable (by norm_num) (θOfTau τ)).hasDerivAt
      (hθOfTau_reg.differentiable (by norm_num) τ).hasDerivAt
    rw [h.deriv, hθOfTau_deriv]
    simp [tauDeriv, mul_comm]
  have hqτ_deriv2 : ∀ τ,
      deriv (deriv (asymFn Γ' ∘ θOfTau)) τ = tauDeriv2 Γ' (asymFn Γ') (θOfTau τ) := by
    intro τ
    have hfn : deriv (asymFn Γ' ∘ θOfTau) = fun t => tauDeriv Γ' (asymFn Γ') (θOfTau t) :=
      funext hqτ_deriv1
    rw [hfn]
    have htd_diff : Differentiable ℝ (tauDeriv Γ' (asymFn Γ')) := by
      have h1 : Differentiable ℝ (fun θ => (widthFn Γ' θ) ^ 2) :=
        (hsetup'.2.2.1.differentiable (by norm_num)).pow 2
      have h2 : Differentiable ℝ (deriv (asymFn Γ')) :=
        ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hq'_reg).2.2.differentiable (by norm_num)
      exact h1.mul h2
    have h := HasDerivAt.comp (h₂ := tauDeriv Γ' (asymFn Γ')) τ
      (htd_diff (θOfTau τ)).hasDerivAt
      (hθOfTau_reg.differentiable (by norm_num) τ).hasDerivAt
    change deriv (tauDeriv Γ' (asymFn Γ') ∘ θOfTau) τ = tauDeriv2 Γ' (asymFn Γ') (θOfTau τ)
    rw [h.deriv, hθOfTau_deriv]
    simp [tauDeriv2, tauDeriv, mul_comm]
  have hqτ_law : ∀ τ,
      3 * (asymFn Γ' ∘ θOfTau) τ * deriv (deriv (asymFn Γ' ∘ θOfTau)) τ -
        (deriv (asymFn Γ' ∘ θOfTau) τ) ^ 2 +
        288 / (1 - ((asymFn Γ' ∘ θOfTau) τ) ^ 2) = K₀ := by
    intro τ
    rw [hqτ_deriv1 τ, hqτ_deriv2 τ]
    have h := hcons' (θOfTau τ)
    unfold conservedC at h
    rw [hfmin'_eq, mul_one] at h
    exact h
  have hfτ_cd1 : ContDiff ℝ 1 (blaschkeFn Γ' ∘ θOfTau) :=
    (hsetup'.2.2.2.2.2.2.2.2.1.of_le (by norm_num)).comp (hθOfTau_reg.of_le (by norm_num))
  have hτ2_cd1 : ContDiff ℝ 1 (fun τ => tauFn Γ' (conjugateAngle Γ' (θOfTau τ))) :=
    (hτ'_reg.of_le (by norm_num)).comp
      ((h4a'.1.of_le (by norm_num)).comp (hθOfTau_reg.of_le (by norm_num)))
  have hfτ_ge1 : ∀ τ, 1 ≤ (blaschkeFn Γ' ∘ θOfTau) τ := by
    intro τ
    simp only [Function.comp_apply, hf'_inv (θOfTau τ)]
    have hb := hq'_bd (θOfTau τ)
    have hpos : 0 < 1 - (asymFn Γ' (θOfTau τ)) ^ 2 := by nlinarith
    have hle : 1 - (asymFn Γ' (θOfTau τ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (asymFn Γ' (θOfTau τ))]
    exact (one_le_inv₀ hpos).mpr hle
  have hfτ_attains_one : ∃ τ : ℝ, (blaschkeFn Γ' ∘ θOfTau) τ = 1 := by
    have hq_cont : Continuous (asymFn Γ' ∘ θOfTau) := hqτ_reg.continuous
    have hanti0 : (asymFn Γ' ∘ θOfTau) (0 + T) = -(asymFn Γ' ∘ θOfTau) 0 := by
      simp only [Function.comp_apply, hθOfTau_shift, hq'_anti]
    rw [zero_add] at hanti0
    obtain ⟨τ₀, _, hτ₀⟩ : ∃ τ₀ ∈ Set.Icc 0 T, (asymFn Γ' ∘ θOfTau) τ₀ = 0 := by
      rcases le_total ((asymFn Γ' ∘ θOfTau) 0) 0 with hle | hge
      · exact intermediate_value_Icc hT_pos.le hq_cont.continuousOn ⟨hle, by linarith⟩
      · exact intermediate_value_Icc' hT_pos.le hq_cont.continuousOn ⟨by linarith, hge⟩
    refine ⟨τ₀, ?_⟩
    simp only [Function.comp_apply, hf'_inv (θOfTau τ₀)]
    simp only [Function.comp_apply] at hτ₀
    rw [hτ₀]
    norm_num
  have hτ2_dual : ∀ τ₁,
      (blaschkeFn Γ' ∘ θOfTau) (tauFn Γ' (conjugateAngle Γ' (θOfTau τ₁))) =
        K' ^ 4 / (blaschkeFn Γ' ∘ θOfTau) τ₁ := by
    intro τ₁
    simp only [Function.comp_apply, h_left]
    have hmul := (hradon' (θOfTau τ₁)).2
    have hf_pos : 0 < blaschkeFn Γ' (θOfTau τ₁) :=
      hsetup'.2.2.2.2.2.2.2.2.2.1 (θOfTau τ₁)
    field_simp [hf_pos.ne']
    linarith
  have hτ2_jac : ∀ τ₁,
      deriv (fun τ => tauFn Γ' (conjugateAngle Γ' (θOfTau τ))) τ₁ =
        (blaschkeFn Γ' ∘ θOfTau) τ₁ / K' ^ 2 := by
    intro τ₁
    set θ₁ := θOfTau τ₁
    have hτθ2_diff : Differentiable ℝ (fun θ => tauFn Γ' (conjugateAngle Γ' θ)) :=
      (hτ'_reg.differentiable (by norm_num)).comp (h4a'.1.differentiable (by norm_num))
    have h := HasDerivAt.comp (h₂ := fun θ => tauFn Γ' (conjugateAngle Γ' θ)) τ₁
      (hτθ2_diff θ₁).hasDerivAt
      (hθOfTau_reg.differentiable (by norm_num) τ₁).hasDerivAt
    change deriv ((fun θ => tauFn Γ' (conjugateAngle Γ' θ)) ∘ θOfTau) τ₁ = _
    rw [h.deriv, hθOfTau_deriv]
    have hjac := (hradon' θ₁).1
    rw [hτ'_deriv θ₁] at hjac
    have hw_ne : widthFn Γ' θ₁ ≠ 0 := (hw'_pos θ₁).ne'
    have hK_ne : K' ≠ 0 := hK'_pos.ne'
    simp only [Function.comp_apply, show θOfTau τ₁ = θ₁ from rfl]
    field_simp [hw_ne, hK_ne] at hjac ⊢
    linarith
  refine ⟨hfmin_pos, hΓ', hcomm', hfmin'_eq, hfq_scale, hf'_inv,
    θOfTau, T, K₀, K', h_left, h_right, hT_pos, hqτ_reg,
    fun τ => by simp only [Function.comp_apply, hθOfTau_shift, hq'_anti],
    fun τ => abs_lt.mpr (hq'_bd (θOfTau τ)),
    fun τ => ⟨hf'_inv (θOfTau τ), hfτ_ge1 τ⟩,
    hfτ_attains_one,
    hqτ_law, hK'_pos, hfτ_cd1, hτ2_cd1, hτ2_dual, hτ2_jac⟩

/-! ## 3. Non-Vacuity Witness: Superellipse Fails Commutation and Is Not an Ellipse -/

/-- The `C^5` strictly convex superellipse `{ (x, y) : x^6 + y^6 = 1 }` fails conjugate
commutativity and is not an ellipse. -/
theorem witness_superellipse_not_commuting_proved :
    let Γ : Set Plane := { p : Plane | (p 0) ^ 6 + (p 1) ^ 6 = 1 }
    ¬ HasConjugateCommutativity Γ ∧ ¬ IsEllipse Γ := by
  intro Γ
  rcases witness_superellipse_zero_curvature_proved with ⟨hΓ5, p, t, _, hκ0⟩
  have hΓ2 : IsCkOval 2 Γ := ⟨hΓ5.1, ⟨⟨p.L, p.hL, p.γ, p.periodic,
    p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩⟩
  let p2 : RegularParam 2 Γ := ⟨p.L, p.hL, p.γ, p.periodic,
    p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩
  have hnot_comm : ¬ HasConjugateCommutativity Γ := by
    intro hcomm
    have hpos : 0 < curvature p.γ t := lem_2_1_kappa_pos_proved hΓ2 hcomm p2 t
    linarith
  have hnot_ell : ¬ IsEllipse Γ := by
    intro hell
    have hΓ1 : IsCkOval 1 Γ := ⟨hΓ5.1, ⟨⟨p.L, p.hL, p.γ, p.periodic,
      p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩⟩
    have hrot := (claim_ellipse_Fuv_rotation_proved hell).1
    apply hnot_comm
    intro u
    exact (claim_conjugate_2cycle_and_mutual_proved hΓ1 u).2.2.2.1
      (hrot u (conjugateDirection Γ u)).2
  exact ⟨hnot_comm, hnot_ell⟩

end GKT.Proofs
