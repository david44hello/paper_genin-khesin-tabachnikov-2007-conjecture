/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Proofs.AutoPositiveCurvature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Lemma 2.1 (Automatic Positive Curvature), Regularity Setup, and Chord-Map Lifts

Proves:
- Basic properties, mutual conjugacy, continuity, homeomorphism, local `arcsin` representation,
  and derivative/regularity of `conjugateAngle Γ`.
- Lemma 2.1, part 1 (`lem_2_1_kappa_pos_proved`): every `C²` strictly convex oval satisfying
  `HasConjugateCommutativity Γ` has strictly positive curvature everywhere.
- Lemma 2.1, part 2 (`lem_2_1_regularity_proved`): `C⁴` inverse Gauss map, `C⁵` support function,
  `C³` positive radius of curvature `R = h + h'' = 1/κ`.
- Section 2 setup properties (`claim_sec2_setup_properties_proved`): regularity and identities for
  `w`, `m`, `u_±`, `f`, `q`, and `τ`.
- Chord-map orientation-preserving circle homeomorphism lift
  (`claim_fu_involution_and_Fuv_homeo_proved`).
-/

open scoped ContDiff RealInnerProductSpace Topology

namespace GKT.Proofs

/-! ## Section 1: Symmetrization and Conjugate Angle Basics -/

lemma symCurve_add_pi {Γ : Set Plane} (θ : ℝ) :
    symCurve Γ (θ + Real.pi) = -symCurve Γ θ := by
  have h2pi : invGauss Γ (θ + Real.pi + Real.pi) = invGauss Γ θ := by
    have : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
    rw [this, invGauss_periodic]
  simp only [symCurve, h2pi]
  rw [← smul_neg, neg_sub]

lemma symCurve_periodic {Γ : Set Plane} : Function.Periodic (symCurve Γ) (2 * Real.pi) := by
  intro θ
  have h1 : θ + 2 * Real.pi = (θ + Real.pi) + Real.pi := by ring
  rw [h1, symCurve_add_pi, symCurve_add_pi, neg_neg]

lemma halfWidth_add_pi {Γ : Set Plane} (θ : ℝ) :
    halfWidth Γ (θ + Real.pi) = halfWidth Γ θ := by
  simp only [halfWidth, widthFn_periodic θ]

lemma halfWidth_periodic {Γ : Set Plane} : Function.Periodic (halfWidth Γ) Real.pi :=
  halfWidth_add_pi

lemma continuous_symCurve {Γ : Set Plane} (hΓ : IsOval Γ) : Continuous (symCurve Γ) := by
  unfold symCurve
  exact (continuous_const (y := (1 : ℝ) / 2)).smul
    ((continuous_invGauss hΓ).sub ((continuous_invGauss hΓ).comp (continuous_id.add continuous_const)))

lemma continuous_supportFn {Γ : Set Plane} (hΓ : IsOval Γ) : Continuous (supportFn Γ) := by
  have heq : supportFn Γ = fun θ => ⟪invGauss Γ θ, eVec θ⟫ :=
    funext (supportFn_eq_inner hΓ)
  rw [heq]
  exact (continuous_invGauss hΓ).inner continuous_eVec

lemma continuous_widthFn {Γ : Set Plane} (hΓ : IsOval Γ) : Continuous (widthFn Γ) := by
  unfold widthFn
  exact (continuous_supportFn hΓ).add
    ((continuous_supportFn hΓ).comp (continuous_id.add continuous_const))

lemma continuous_halfWidth {Γ : Set Plane} (hΓ : IsOval Γ) : Continuous (halfWidth Γ) :=
  (continuous_widthFn hΓ).div_const 2

lemma det2_eq_zero_of_orth {v a b : Plane} (hv : v ≠ 0)
    (ha : ⟪v, a⟫ = 0) (hb : ⟪v, b⟫ = 0) : det2 a b = 0 := by
  rw [inner_plane_eq] at ha hb
  have h0 : v 0 * det2 a b = 0 := by
    unfold det2
    linear_combination b 1 * ha - a 1 * hb
  have h1 : v 1 * det2 a b = 0 := by
    unfold det2
    linear_combination -b 0 * ha + a 0 * hb
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h
      exact hv (plane_ext_iff.mpr ⟨hv0, h⟩)
    exact (mul_eq_zero.mp h1).resolve_left hv1
  · exact (mul_eq_zero.mp h0).resolve_left hv0

lemma exists_conjugateAngle {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    ∃ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + Real.pi ∧ ⟪symCurve Γ θ₁, eVec θ₂⟫ = 0 := by
  let g : ℝ → ℝ := fun φ => ⟪symCurve Γ θ₁, eVec φ⟫
  have hg_cont : Continuous g := continuous_const.inner continuous_eVec
  have hg1 : 0 < g θ₁ := by
    change 0 < ⟪symCurve Γ θ₁, eVec θ₁⟫
    rw [symCurve_inner_eVec hΓ]
    exact halfWidth_pos hΓ θ₁
  have hg2 : g (θ₁ + Real.pi) < 0 := by
    change ⟪symCurve Γ θ₁, eVec (θ₁ + Real.pi)⟫ < 0
    rw [eVec_add_pi, inner_neg_right, symCurve_inner_eVec hΓ]
    linarith [halfWidth_pos hΓ θ₁]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g (θ₁ + Real.pi)) (g θ₁) := ⟨le_of_lt hg2, le_of_lt hg1⟩
  have hle : θ₁ ≤ θ₁ + Real.pi := by linarith [Real.pi_pos]
  rcases intermediate_value_Icc' hle hg_cont.continuousOn h0_mem with ⟨θ₂, hθ₂_mem, hθ₂_eq⟩
  have hlt1 : θ₁ < θ₂ := lt_of_le_of_ne hθ₂_mem.1 (by
    intro heq; rw [← heq] at hθ₂_eq; linarith)
  have hlt2 : θ₂ < θ₁ + Real.pi := lt_of_le_of_ne hθ₂_mem.2 (by
    intro heq; rw [heq] at hθ₂_eq; linarith)
  exact ⟨θ₂, hlt1, hlt2, hθ₂_eq⟩

lemma conjugateAngle_spec {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    θ₁ < conjugateAngle Γ θ₁ ∧
    conjugateAngle Γ θ₁ < θ₁ + Real.pi ∧
    ⟪symCurve Γ θ₁, eVec (conjugateAngle Γ θ₁)⟫ = 0 := by
  have hex := exists_conjugateAngle hΓ θ₁
  unfold conjugateAngle
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

lemma conjugateAngle_unique {Γ : Set Plane} (hΓ : IsOval Γ) {θ₁ φ : ℝ}
    (h1 : θ₁ < φ) (h2 : φ < θ₁ + Real.pi) (h3 : ⟪symCurve Γ θ₁, eVec φ⟫ = 0) :
    φ = conjugateAngle Γ θ₁ := by
  have hspec := conjugateAngle_spec hΓ θ₁
  set θ₂ := conjugateAngle Γ θ₁
  have hdet : det2 (eVec θ₂) (eVec φ) = 0 :=
    det2_eq_zero_of_orth (symCurve_ne_zero hΓ θ₁) hspec.2.2 h3
  rw [det2_eVec_eVec] at hdet
  have hlt_pi : φ - θ₂ < Real.pi := by linarith [hspec.1, h2]
  have hgt_mpi : -Real.pi < φ - θ₂ := by linarith [hspec.2.1, h1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < Real.sin (θ₂ - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : Real.sin (φ - θ₂) = -Real.sin (θ₂ - φ) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  · have hpos : 0 < Real.sin (φ - θ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith

lemma conjugateAngle_add_pi {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    conjugateAngle Γ (θ₁ + Real.pi) = conjugateAngle Γ θ₁ + Real.pi := by
  have hspec := conjugateAngle_spec hΓ θ₁
  symm
  apply conjugateAngle_unique hΓ
  · linarith [hspec.1]
  · linarith [hspec.2.1]
  · rw [symCurve_add_pi, eVec_add_pi, inner_neg_left, inner_neg_right, neg_neg, hspec.2.2]

lemma conjugateAngle_add_two_pi {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    conjugateAngle Γ (θ₁ + 2 * Real.pi) = conjugateAngle Γ θ₁ + 2 * Real.pi := by
  have h1 : θ₁ + 2 * Real.pi = (θ₁ + Real.pi) + Real.pi := by ring
  rw [h1, conjugateAngle_add_pi hΓ, conjugateAngle_add_pi hΓ]
  ring

lemma sin_conjugateAngle_sub_pos {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    0 < Real.sin (conjugateAngle Γ θ₁ - θ₁) := by
  have hspec := conjugateAngle_spec hΓ θ₁
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hspec.1]) (by linarith [hspec.2.1])

lemma symCurve_eq_smul_tVec_conjugate {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    symCurve Γ θ₁ =
      -(halfWidth Γ θ₁ / Real.sin (conjugateAngle Γ θ₁ - θ₁)) • tVec (conjugateAngle Γ θ₁) := by
  set θ₂ := conjugateAngle Γ θ₁
  have hspec := conjugateAngle_spec hΓ θ₁
  have hdecomp := plane_decomp (symCurve Γ θ₁) θ₂
  rw [hspec.2.2, zero_smul, zero_add] at hdecomp
  have hinner : ⟪symCurve Γ θ₁, eVec θ₁⟫ = ⟪symCurve Γ θ₁, tVec θ₂⟫ * ⟪tVec θ₂, eVec θ₁⟫ := by
    conv_lhs => rw [hdecomp]
    rw [inner_smul_left]
    simp
  rw [symCurve_inner_eVec hΓ, tVec_inner_eVec'] at hinner
  have hsin_eq : Real.sin (θ₁ - θ₂) = -Real.sin (θ₂ - θ₁) := by
    rw [← Real.sin_neg]; congr 1; ring
  rw [hsin_eq] at hinner
  have hsin_ne : Real.sin (θ₂ - θ₁) ≠ 0 := ne_of_gt (sin_conjugateAngle_sub_pos hΓ θ₁)
  have hc : ⟪symCurve Γ θ₁, tVec θ₂⟫ = -(halfWidth Γ θ₁ / Real.sin (θ₂ - θ₁)) := by
    field_simp [hsin_ne] at hinner ⊢
    linarith
  rw [hdecomp, hc]

lemma norm_symCurve_eq {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    ‖symCurve Γ θ₁‖ = halfWidth Γ θ₁ / Real.sin (conjugateAngle Γ θ₁ - θ₁) := by
  rw [symCurve_eq_smul_tVec_conjugate hΓ θ₁, norm_smul, norm_tVec, mul_one, Real.norm_eq_abs, abs_neg]
  exact abs_of_pos (div_pos (halfWidth_pos hΓ θ₁) (sin_conjugateAngle_sub_pos hΓ θ₁))

lemma conjugateDirection_tVec_eq_conjugateAngle {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    conjugateDirection Γ (Projectivization.mk ℝ (tVec θ₁) (tVec_ne_zero θ₁)) =
      Projectivization.mk ℝ (tVec (conjugateAngle Γ θ₁)) (tVec_ne_zero (conjugateAngle Γ θ₁)) := by
  rw [conjugateDirection_tVec_eq hΓ θ₁, Projectivization.mk_eq_mk_iff]
  set c := -(halfWidth Γ θ₁ / Real.sin (conjugateAngle Γ θ₁ - θ₁))
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr
    (ne_of_gt (div_pos (halfWidth_pos hΓ θ₁) (sin_conjugateAngle_sub_pos hΓ θ₁)))
  refine ⟨Units.mk0 c hc_ne, ?_⟩
  simp only [Units.smul_def, Units.val_mk0]
  exact (symCurve_eq_smul_tVec_conjugate hΓ θ₁).symm

lemma conjugateAngle_involutive_shift {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₁ : ℝ) :
    conjugateAngle Γ (conjugateAngle Γ θ₁) = θ₁ + Real.pi := by
  set θ₂ := conjugateAngle Γ θ₁
  have hspec := conjugateAngle_spec hΓ.1 θ₁
  let u := Projectivization.mk ℝ (tVec θ₁) (tVec_ne_zero θ₁)
  let v := Projectivization.mk ℝ (tVec θ₂) (tVec_ne_zero θ₂)
  have hv : conjugateDirection Γ u = v := conjugateDirection_tVec_eq_conjugateAngle hΓ.1 θ₁
  have hmut : conjugateDirection Γ v = u := by
    have hc := (claim_conjugate_2cycle_and_mutual_proved hΓ u).2.2.2.2.2 (hcomm u)
    rwa [hv] at hc
  have hconj2 : conjugateDirection Γ v =
      Projectivization.mk ℝ (symCurve Γ θ₂) (symCurve_ne_zero hΓ.1 θ₂) :=
    conjugateDirection_tVec_eq hΓ.1 θ₂
  rw [hmut] at hconj2
  have hpar : symCurve Γ θ₂ ∈ u.submodule := by
    have h1 : symCurve Γ θ₂ ∈
        (Projectivization.mk ℝ (symCurve Γ θ₂) (symCurve_ne_zero hΓ.1 θ₂)).submodule := by
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _
    rwa [← hconj2] at h1
  rw [mem_tVec_submodule_iff] at hpar
  symm
  apply conjugateAngle_unique hΓ.1
  · exact hspec.2.1
  · linarith [hspec.1]
  · rw [eVec_add_pi, inner_neg_right, hpar, neg_zero]

lemma symCurve_conjugate_inner_eVec {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₁ : ℝ) :
    ⟪symCurve Γ (conjugateAngle Γ θ₁), eVec θ₁⟫ = 0 := by
  have h1 := (conjugateAngle_spec hΓ.1 (conjugateAngle Γ θ₁)).2.2
  rw [conjugateAngle_involutive_shift hΓ hcomm θ₁, eVec_add_pi, inner_neg_right, neg_eq_zero] at h1
  exact h1

lemma symCurve_conjugate_eq_smul_tVec {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₁ : ℝ) :
    symCurve Γ (conjugateAngle Γ θ₁) =
      (halfWidth Γ (conjugateAngle Γ θ₁) / Real.sin (conjugateAngle Γ θ₁ - θ₁)) • tVec θ₁ := by
  have h1 := symCurve_eq_smul_tVec_conjugate hΓ.1 (conjugateAngle Γ θ₁)
  rw [conjugateAngle_involutive_shift hΓ hcomm θ₁, tVec_add_pi, smul_neg, neg_smul, neg_neg] at h1
  have hsin : Real.sin (θ₁ + Real.pi - conjugateAngle Γ θ₁) =
      Real.sin (conjugateAngle Γ θ₁ - θ₁) := by
    have : θ₁ + Real.pi - conjugateAngle Γ θ₁ = Real.pi - (conjugateAngle Γ θ₁ - θ₁) := by ring
    rw [this, Real.sin_pi_sub]
  rwa [hsin] at h1

lemma det2_symCurve_conjugate {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₁ : ℝ) :
    det2 (symCurve Γ θ₁) (symCurve Γ (conjugateAngle Γ θ₁)) =
      halfWidth Γ θ₁ * halfWidth Γ (conjugateAngle Γ θ₁) /
        Real.sin (conjugateAngle Γ θ₁ - θ₁) := by
  rw [symCurve_eq_smul_tVec_conjugate hΓ.1 θ₁, symCurve_conjugate_eq_smul_tVec hΓ hcomm θ₁,
    det2_smul_left, det2_smul_right, det2_tVec_tVec]
  have hsin_eq : Real.sin (θ₁ - conjugateAngle Γ θ₁) = -Real.sin (conjugateAngle Γ θ₁ - θ₁) := by
    rw [← Real.sin_neg]; congr 1; ring
  rw [hsin_eq]
  have hsin_ne : Real.sin (conjugateAngle Γ θ₁ - θ₁) ≠ 0 :=
    ne_of_gt (sin_conjugateAngle_sub_pos hΓ.1 θ₁)
  field_simp [hsin_ne]

lemma det2_symCurve_conjugate_pos {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₁ : ℝ) :
    0 < det2 (symCurve Γ θ₁) (symCurve Γ (conjugateAngle Γ θ₁)) := by
  rw [det2_symCurve_conjugate hΓ hcomm θ₁]
  exact div_pos (mul_pos (halfWidth_pos hΓ.1 θ₁) (halfWidth_pos hΓ.1 _))
    (sin_conjugateAngle_sub_pos hΓ.1 θ₁)

lemma det2_symCurve_conjugate_symm {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (hcomm : HasConjugateCommutativity Γ) (θ₁ : ℝ) :
    det2 (symCurve Γ (conjugateAngle Γ θ₁))
      (symCurve Γ (conjugateAngle Γ (conjugateAngle Γ θ₁))) =
    det2 (symCurve Γ θ₁) (symCurve Γ (conjugateAngle Γ θ₁)) := by
  rw [conjugateAngle_involutive_shift hΓ hcomm θ₁, symCurve_add_pi]
  have hneg : det2 (symCurve Γ (conjugateAngle Γ θ₁)) (-symCurve Γ θ₁) =
      -det2 (symCurve Γ (conjugateAngle Γ θ₁)) (symCurve Γ θ₁) := by
    simpa using det2_smul_right (-1 : ℝ) (symCurve Γ (conjugateAngle Γ θ₁)) (symCurve Γ θ₁)
  rw [hneg, det2_antisymm (symCurve Γ (conjugateAngle Γ θ₁)) (symCurve Γ θ₁), neg_neg]

lemma det2_symCurve_conjugate_add_pi {Γ : Set Plane} (hΓ : IsOval Γ) (θ₁ : ℝ) :
    det2 (symCurve Γ (θ₁ + Real.pi)) (symCurve Γ (conjugateAngle Γ (θ₁ + Real.pi))) =
      det2 (symCurve Γ θ₁) (symCurve Γ (conjugateAngle Γ θ₁)) := by
  rw [conjugateAngle_add_pi hΓ, symCurve_add_pi, symCurve_add_pi]
  unfold det2
  simp only [PiLp.neg_apply]
  ring

/-! ## Section 2: Local `arcsin` Representation, Continuity, and Derivative of `conjugateAngle` -/

lemma eVec_add (α δ : ℝ) : eVec (α + δ) = Real.cos δ • eVec α + Real.sin δ • tVec α := by
  apply plane_ext_iff.mpr
  constructor
  · simp [eVec_apply_zero, tVec_apply_zero, Real.cos_add]
    ring
  · simp [eVec_apply_one, tVec_apply_one, Real.sin_add]
    ring

/-- Local explicit formula for `conjugateAngle Γ` near any `θ₀`:
`conjugateAngle Γ φ = α₀ + arcsin (⟪symCurve Γ φ, eVec α₀⟫ / ‖symCurve Γ φ‖)`
where `α₀ = conjugateAngle Γ θ₀`. This avoids multivariate IFT and yields continuity,
pointwise differentiability, and `C^4` smoothness directly. -/
lemma conjugateAngle_eventuallyEq_arcsin {Γ : Set Plane} (hΓ : IsOval Γ) (θ₀ : ℝ) :
    conjugateAngle Γ =ᶠ[𝓝 θ₀]
      fun φ => conjugateAngle Γ θ₀ +
        Real.arcsin (⟪symCurve Γ φ, eVec (conjugateAngle Γ θ₀)⟫ / ‖symCurve Γ φ‖) := by
  set α₀ := conjugateAngle Γ θ₀
  have hspec0 := conjugateAngle_spec hΓ θ₀
  let f : ℝ → ℝ := fun φ => α₀ + Real.arcsin (⟪symCurve Γ φ, eVec α₀⟫ / ‖symCurve Γ φ‖)
  have hsym_cont : Continuous (symCurve Γ) := continuous_symCurve hΓ
  have hnorm_pos : ∀ φ, 0 < ‖symCurve Γ φ‖ := fun φ => norm_pos_iff.mpr (symCurve_ne_zero hΓ φ)
  have ht_cont : Continuous (fun φ => ⟪symCurve Γ φ, tVec α₀⟫) :=
    hsym_cont.inner continuous_const
  have ht0 : ⟪symCurve Γ θ₀, tVec α₀⟫ < 0 := by
    rw [symCurve_eq_smul_tVec_conjugate hΓ θ₀, inner_smul_left, tVec_inner_self]
    simp only [conj_trivial, mul_one]
    exact neg_lt_zero.mpr (div_pos (halfWidth_pos hΓ θ₀) (sin_conjugateAngle_sub_pos hΓ θ₀))
  have hf_cont : Continuous f := by
    refine continuous_const.add (Real.continuous_arcsin.comp ?_)
    exact (hsym_cont.inner continuous_const).div hsym_cont.norm (fun φ => ne_of_gt (hnorm_pos φ))
  have hf0 : f θ₀ = α₀ := by
    have h0 : ⟪symCurve Γ θ₀, eVec α₀⟫ = 0 := hspec0.2.2
    simp [f, h0]
  have hev_t : ∀ᶠ φ in 𝓝 θ₀, ⟪symCurve Γ φ, tVec α₀⟫ < 0 :=
    ht_cont.continuousAt.eventually (Iio_mem_nhds ht0)
  have hev_lt1 : ∀ᶠ φ in 𝓝 θ₀, φ < f φ := by
    have hcont : Continuous (fun φ => f φ - φ) := hf_cont.sub continuous_id
    have hpos : 0 < f θ₀ - θ₀ := by rw [hf0]; linarith [hspec0.1]
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hpos)] with φ hφ
    linarith
  have hev_lt2 : ∀ᶠ φ in 𝓝 θ₀, f φ < φ + Real.pi := by
    have hcont : Continuous (fun φ => φ + Real.pi - f φ) :=
      (continuous_id.add continuous_const).sub hf_cont
    have hpos : 0 < θ₀ + Real.pi - f θ₀ := by rw [hf0]; linarith [hspec0.2.1]
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hpos)] with φ hφ
    linarith
  filter_upwards [hev_t, hev_lt1, hev_lt2] with φ hφ_t hφ_lt1 hφ_lt2
  symm
  apply conjugateAngle_unique hΓ hφ_lt1 hφ_lt2
  set v := symCurve Γ φ
  set a := ⟪v, eVec α₀⟫
  set b := ⟪v, tVec α₀⟫
  set r := ‖v‖
  have hr_pos : 0 < r := hnorm_pos φ
  have hpyth : a ^ 2 + b ^ 2 = r ^ 2 := by
    have hv_decomp : v = a • eVec α₀ + b • tVec α₀ := plane_decomp v α₀
    have hns : r ^ 2 = ⟪v, v⟫ := by
      rw [real_inner_self_eq_norm_sq]
    rw [hns]
    conv_rhs => rw [hv_decomp]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      eVec_inner_self, tVec_inner_self, eVec_inner_tVec, tVec_inner_eVec]
    simp only [conj_trivial]
    ring
  have habs_le : |a / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    have ha_sq : a ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b]
    have := Real.sqrt_le_sqrt ha_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hr_pos)] at this
  have hsin_eq : Real.sin (Real.arcsin (a / r)) = a / r :=
    Real.sin_arcsin (abs_le.mp habs_le).1 (abs_le.mp habs_le).2
  have hcos_eq : Real.cos (Real.arcsin (a / r)) = -b / r := by
    rw [Real.cos_arcsin]
    have hsub : 1 - (a / r) ^ 2 = (-b / r) ^ 2 := by
      field_simp [ne_of_gt hr_pos]
      nlinarith
    rw [hsub, Real.sqrt_sq (div_nonneg (by linarith) (le_of_lt hr_pos))]
  change ⟪v, eVec (α₀ + Real.arcsin (a / r))⟫ = 0
  rw [eVec_add, inner_add_right, inner_smul_right, inner_smul_right, hcos_eq, hsin_eq]
  change (-b / r) * a + (a / r) * b = 0
  ring

lemma continuous_conjugateAngle {Γ : Set Plane} (hΓ : IsOval Γ) :
    Continuous (conjugateAngle Γ) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  have hev := conjugateAngle_eventuallyEq_arcsin hΓ θ₀
  have hcont : ContinuousAt
      (fun φ => conjugateAngle Γ θ₀ +
        Real.arcsin (⟪symCurve Γ φ, eVec (conjugateAngle Γ θ₀)⟫ / ‖symCurve Γ φ‖)) θ₀ := by
    have hsym := continuous_symCurve hΓ
    exact (continuous_const.add (Real.continuous_arcsin.comp
      ((hsym.inner continuous_const).div hsym.norm
        (fun φ => norm_ne_zero_iff.mpr (symCurve_ne_zero hΓ φ))))).continuousAt
  exact hcont.congr hev.symm

noncomputable def conjugateAngleHomeo {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (hcomm : HasConjugateCommutativity Γ) : ℝ ≃ₜ ℝ where
  toFun := conjugateAngle Γ
  invFun := fun φ => conjugateAngle Γ φ - Real.pi
  left_inv := fun θ => by
    dsimp only
    rw [conjugateAngle_involutive_shift hΓ hcomm θ]
    ring
  right_inv := fun φ => by
    dsimp only
    have h1 : φ - Real.pi + Real.pi = φ := by ring
    have h2 : conjugateAngle Γ (φ - Real.pi) + Real.pi = conjugateAngle Γ φ := by
      have := conjugateAngle_add_pi hΓ.1 (φ - Real.pi)
      rw [h1] at this
      exact this.symm
    have h3 : conjugateAngle Γ (conjugateAngle Γ φ - Real.pi) =
        conjugateAngle Γ (conjugateAngle Γ (φ - Real.pi)) := by
      congr 1; linarith
    rw [h3, conjugateAngle_involutive_shift hΓ hcomm (φ - Real.pi), h1]
  continuous_toFun := continuous_conjugateAngle hΓ.1
  continuous_invFun := (continuous_conjugateAngle hΓ.1).sub continuous_const

lemma hasDerivAt_conjugateAngle_of_hasDerivAt_symCurve {Γ : Set Plane} (hΓ : IsOval Γ)
    {θ₀ Rtilde0 : ℝ} (hderiv : HasDerivAt (symCurve Γ) (Rtilde0 • tVec θ₀) θ₀) :
    HasDerivAt (conjugateAngle Γ)
      (Rtilde0 * (Real.sin (conjugateAngle Γ θ₀ - θ₀)) ^ 2 / halfWidth Γ θ₀) θ₀ := by
  set α₀ := conjugateAngle Γ θ₀
  have hspec0 := conjugateAngle_spec hΓ θ₀
  have hev := conjugateAngle_eventuallyEq_arcsin hΓ θ₀
  apply HasDerivAt.congr_of_eventuallyEq _ hev
  -- Differentiate `φ ↦ α₀ + arcsin (g φ / r φ)` at `θ₀`
  let g : ℝ → ℝ := fun φ => ⟪symCurve Γ φ, eVec α₀⟫
  let r : ℝ → ℝ := fun φ => ‖symCurve Γ φ‖
  have hg0 : g θ₀ = 0 := hspec0.2.2
  have hg_deriv : HasDerivAt g (Rtilde0 * Real.sin (α₀ - θ₀)) θ₀ := by
    have h1 := hderiv.inner ℝ (hasDerivAt_const θ₀ (eVec α₀))
    simp only [inner_zero_right, zero_add, inner_smul_left, conj_trivial, tVec_inner_eVec'] at h1
    exact h1
  have hr_pos : 0 < r θ₀ := norm_pos_iff.mpr (symCurve_ne_zero hΓ θ₀)
  have hr_eq_norm : r θ₀ = halfWidth Γ θ₀ / Real.sin (α₀ - θ₀) := norm_symCurve_eq hΓ θ₀
  have hr_sq_deriv : HasDerivAt (fun φ => ⟪symCurve Γ φ, symCurve Γ φ⟫)
      (⟪symCurve Γ θ₀, Rtilde0 • tVec θ₀⟫ + ⟪Rtilde0 • tVec θ₀, symCurve Γ θ₀⟫) θ₀ :=
    hderiv.inner ℝ hderiv
  have hr_eq_sqrt : r = fun φ => Real.sqrt ⟪symCurve Γ φ, symCurve Γ φ⟫ := by
    ext φ
    change ‖symCurve Γ φ‖ = Real.sqrt ⟪symCurve Γ φ, symCurve Γ φ⟫
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hinner0_ne : ⟪symCurve Γ θ₀, symCurve Γ θ₀⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (ne_of_gt hr_pos)
  have hr_deriv : HasDerivAt r
      ((⟪symCurve Γ θ₀, Rtilde0 • tVec θ₀⟫ + ⟪Rtilde0 • tVec θ₀, symCurve Γ θ₀⟫) /
        (2 * Real.sqrt ⟪symCurve Γ θ₀, symCurve Γ θ₀⟫)) θ₀ := by
    rw [hr_eq_sqrt]
    exact hr_sq_deriv.sqrt hinner0_ne
  have hdiv_deriv : HasDerivAt (fun φ => g φ / r φ)
      ((Rtilde0 * Real.sin (α₀ - θ₀) * r θ₀ - g θ₀ * _) / (r θ₀) ^ 2) θ₀ :=
    hg_deriv.div hr_deriv (ne_of_gt hr_pos)
  have hdiv_simp : (Rtilde0 * Real.sin (α₀ - θ₀) * r θ₀ - g θ₀ *
      ((⟪symCurve Γ θ₀, Rtilde0 • tVec θ₀⟫ + ⟪Rtilde0 • tVec θ₀, symCurve Γ θ₀⟫) /
        (2 * Real.sqrt ⟪symCurve Γ θ₀, symCurve Γ θ₀⟫))) / (r θ₀) ^ 2 =
      Rtilde0 * (Real.sin (α₀ - θ₀)) ^ 2 / halfWidth Γ θ₀ := by
    rw [hg0, zero_mul, sub_zero, hr_eq_norm]
    have hh_ne : halfWidth Γ θ₀ ≠ 0 := ne_of_gt (halfWidth_pos hΓ θ₀)
    have hs_ne : Real.sin (α₀ - θ₀) ≠ 0 := ne_of_gt (sin_conjugateAngle_sub_pos hΓ θ₀)
    field_simp [hh_ne, hs_ne]
  rw [hdiv_simp] at hdiv_deriv
  have harcsin0 : HasDerivAt Real.arcsin 1 (g θ₀ / r θ₀) := by
    rw [hg0, zero_div]
    simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
  have hcomp := harcsin0.comp θ₀ hdiv_deriv
  rw [one_mul] at hcomp
  have hadd := (hasDerivAt_const θ₀ α₀).add hcomp
  rw [zero_add] at hadd
  exact hadd

/-- Smoothness of `Real.arcsin` at `0` (as local inverse of `Real.sin`). -/
lemma contDiffAt_arcsin_zero {k : ℕ} : ContDiffAt ℝ (k : ℕ) Real.arcsin 0 := by
  have hsin_cd : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) Real.sin 0 :=
    Real.contDiff_sin.contDiffAt.of_le le_top
  have hsin_deriv : HasDerivAt Real.sin 1 0 := by
    simpa using Real.hasDerivAt_sin 0
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hfderiv : HasFDerivAt Real.sin (f' : ℝ →L[ℝ] ℝ) 0 := by
    have h1 := hsin_deriv.hasFDerivAt
    convert h1 using 1
    ext; simp [f']
  have hne0 : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
  let φ := hsin_cd.toOpenPartialHomeomorph Real.sin hfderiv hne0
  let loc := hsin_cd.localInverse hfderiv hne0
  have hloc_cd : ContDiffAt ℝ (k : ℕ) loc 0 := by
    have h1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) loc (Real.sin 0) :=
      hsin_cd.to_localInverse hfderiv hne0
    rw [Real.sin_zero] at h1
    exact h1.of_le (by norm_cast; omega)
  have hmem_src : (0 : ℝ) ∈ φ.source :=
    hsin_cd.mem_toOpenPartialHomeomorph_source hfderiv hne0
  have hmem_tgt : (0 : ℝ) ∈ φ.target := by
    have := hsin_cd.image_mem_toOpenPartialHomeomorph_target hfderiv hne0
    rwa [Real.sin_zero] at this
  have hev_eq : Real.arcsin =ᶠ[𝓝 (0 : ℝ)] loc := by
    have hcont_arcsin : ContinuousAt Real.arcsin 0 := Real.continuous_arcsin.continuousAt
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), Real.arcsin y ∈ φ.source := by
      have : φ.source ∈ 𝓝 (Real.arcsin 0) := by
        rw [Real.arcsin_zero]; exact φ.open_source.mem_nhds hmem_src
      exact hcont_arcsin.eventually this
    have h2 : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ Set.Icc (-1 : ℝ) 1 :=
      Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [h1, h2] with y hy_src hy_Icc
    have hsin_y : Real.sin (Real.arcsin y) = y := Real.sin_arcsin hy_Icc.1 hy_Icc.2
    calc Real.arcsin y = φ.symm (φ (Real.arcsin y)) := (φ.left_inv hy_src).symm
      _ = loc (Real.sin (Real.arcsin y)) := rfl
      _ = loc y := by rw [hsin_y]
  exact hloc_cd.congr_of_eventuallyEq hev_eq

/-- If `invGauss Γ` is `C^k`, then `conjugateAngle Γ` is `C^k`. -/
lemma contDiff_conjugateAngle_of_contDiff_invGauss {Γ : Set Plane} (hΓ : IsOval Γ)
    {k : ℕ} (hcd : ContDiff ℝ (k : ℕ) (invGauss Γ)) :
    ContDiff ℝ (k : ℕ) (conjugateAngle Γ) := by
  have hsym_cd : ContDiff ℝ (k : ℕ) (symCurve Γ) := by
    unfold symCurve
    exact (contDiff_const (c := (1 : ℝ) / 2)).smul (hcd.sub (hcd.comp (contDiff_id.add contDiff_const)))
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  set α₀ := conjugateAngle Γ θ₀
  have hspec0 := conjugateAngle_spec hΓ θ₀
  have hev := conjugateAngle_eventuallyEq_arcsin hΓ θ₀
  apply ContDiffAt.congr_of_eventuallyEq _ hev
  have hg_cd : ContDiffAt ℝ (k : ℕ) (fun φ => ⟪symCurve Γ φ, eVec α₀⟫) θ₀ :=
    hsym_cd.contDiffAt.inner ℝ contDiffAt_const
  have hr_eq : (fun φ => ‖symCurve Γ φ‖) = fun φ => Real.sqrt ⟪symCurve Γ φ, symCurve Γ φ⟫ := by
    ext φ; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hr_cd : ContDiffAt ℝ (k : ℕ) (fun φ => ‖symCurve Γ φ‖) θ₀ := by
    rw [hr_eq]
    have hinner_ne : ⟪symCurve Γ θ₀, symCurve Γ θ₀⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (symCurve_ne_zero hΓ θ₀))
    exact (hsym_cd.contDiffAt.inner ℝ hsym_cd.contDiffAt).sqrt hinner_ne
  have hdiv_cd : ContDiffAt ℝ (k : ℕ)
      (fun φ => ⟪symCurve Γ φ, eVec α₀⟫ / ‖symCurve Γ φ‖) θ₀ :=
    hg_cd.div hr_cd (norm_ne_zero_iff.mpr (symCurve_ne_zero hΓ θ₀))
  have hval0 : ⟪symCurve Γ θ₀, eVec α₀⟫ / ‖symCurve Γ θ₀‖ = 0 := by
    rw [hspec0.2.2, zero_div]
  have harc : ContDiffAt ℝ (k : ℕ) Real.arcsin (⟪symCurve Γ θ₀, eVec α₀⟫ / ‖symCurve Γ θ₀‖) := by
    rw [hval0]; exact contDiffAt_arcsin_zero
  exact contDiffAt_const.add (ContDiffAt.comp (g := Real.arcsin) θ₀ harc hdiv_cd)

/-! ## Section 3: Lemma 2.1, Part 1 (Automatic Positive Curvature) -/

/-- Helper: a continuous `T`-periodic function (`T > 0`) is bounded above on `ℝ`. -/
lemma periodic_continuous_bddAbove {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : Continuous f) (hper : Function.Periodic f T) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, f x ≤ M := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, le_of_lt hT⟩
  rcases isCompact_Icc.exists_isMaxOn hne hcont.continuousOn with ⟨x₀, _, hx₀⟩
  refine ⟨max 1 (f x₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
  let k : ℤ := ⌊x / T⌋
  have hmem : x - k * T ∈ Set.Icc (0 : ℝ) T := by
    constructor
    · have := Int.floor_le (x / T)
      have h1 : (k : ℝ) * T ≤ x := by
        have := mul_le_mul_of_nonneg_right this (le_of_lt hT)
        rwa [div_mul_cancel₀ _ (ne_of_gt hT)] at this
      linarith
    · have := Int.lt_floor_add_one (x / T)
      have h1 : x < ((k : ℝ) + 1) * T := by
        have := mul_lt_mul_of_pos_right this hT
        rwa [div_mul_cancel₀ _ (ne_of_gt hT)] at this
      linarith
  have hfx : f x = f (x - k * T) := by
    have hshift := hper.int_mul k (x - k * T)
    have : x - (k : ℝ) * T + (k : ℝ) * T = x := by ring
    rwa [this] at hshift
  rw [hfx]
  exact le_trans (hx₀ hmem) (le_max_right _ _)

/-- Helper: a strictly positive continuous `T`-periodic function (`T > 0`) has a positive
global lower bound. -/
lemma periodic_continuous_pos_bddBelow {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : Continuous f) (hper : Function.Periodic f T) (hpos : ∀ x, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, m ≤ f x := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, le_of_lt hT⟩
  rcases isCompact_Icc.exists_isMinOn hne hcont.continuousOn with ⟨x₀, _, hx₀⟩
  refine ⟨f x₀, hpos x₀, fun x => ?_⟩
  let k : ℤ := ⌊x / T⌋
  have hmem : x - k * T ∈ Set.Icc (0 : ℝ) T := by
    constructor
    · have := Int.floor_le (x / T)
      have h1 : (k : ℝ) * T ≤ x := by
        have := mul_le_mul_of_nonneg_right this (le_of_lt hT)
        rwa [div_mul_cancel₀ _ (ne_of_gt hT)] at this
      linarith
    · have := Int.lt_floor_add_one (x / T)
      have h1 : x < ((k : ℝ) + 1) * T := by
        have := mul_lt_mul_of_pos_right this hT
        rwa [div_mul_cancel₀ _ (ne_of_gt hT)] at this
      linarith
  have hfx : f x = f (x - k * T) := by
    have hshift := hper.int_mul k (x - k * T)
    have : x - (k : ℝ) * T + (k : ℝ) * T = x := by ring
    rwa [this] at hshift
  rw [hfx]
  exact hx₀ hmem

/-- Periodicity of `deriv O.θ` along the arc-length parameter. -/
lemma orientedArcLength_deriv_θ_periodic {n : ℕ} {Γ : Set Plane} (O : OrientedArcLength n Γ) :
    Function.Periodic (deriv O.θ) O.param.L := by
  have h1_fun : Function.Periodic (deriv O.param.γ) O.param.L := by
    intro t
    have hdiff : DifferentiableAt ℝ O.param.γ (t + O.param.L) :=
      (O.param.contDiff.differentiable (by norm_cast)).differentiableAt
    have hcomp := hdiff.hasDerivAt.scomp t ((hasDerivAt_id' t).add_const O.param.L)
    rw [one_smul] at hcomp
    have hcomp' : HasDerivAt O.param.γ (deriv O.param.γ (t + O.param.L)) t := by
      have heq : O.param.γ ∘ (fun u => u + O.param.L) = O.param.γ := funext O.param.periodic
      rwa [heq] at hcomp
    exact hcomp'.deriv.symm
  intro s
  have h2 : deriv (deriv O.param.γ) (s + O.param.L) = deriv (deriv O.param.γ) s := by
    have hcd1 : ContDiff ℝ (1 : ℕ) (deriv O.param.γ) := by
      have h2 := O.param.contDiff.of_le (by norm_cast; omega : (2 : ℕ∞ω) ≤ (n + 2 : ℕ))
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    have hdiff : DifferentiableAt ℝ (deriv O.param.γ) (s + O.param.L) :=
      (hcd1.differentiable (by norm_num)).differentiableAt
    have hcomp := hdiff.hasDerivAt.scomp s ((hasDerivAt_id' s).add_const O.param.L)
    rw [one_smul] at hcomp
    have hcomp' : HasDerivAt (deriv O.param.γ) (deriv (deriv O.param.γ) (s + O.param.L)) s := by
      have heq : deriv O.param.γ ∘ (fun u => u + O.param.L) = deriv O.param.γ := funext h1_fun
      rwa [heq] at hcomp
    exact hcomp'.deriv.symm
  rw [O.deriv_θ_eq, O.deriv_θ_eq, h1_fun s, h2]

/-- Shift relation `O.ℓ (φ + 2π) = O.ℓ φ + O.param.L`. -/
lemma orientedArcLength_ℓ_shift {n : ℕ} {Γ : Set Plane} (O : OrientedArcLength n Γ) (φ : ℝ) :
    O.ℓ (φ + 2 * Real.pi) = O.ℓ φ + O.param.L := by
  apply O.θ_strictMono.injective
  rw [O.ℓ_right, O.θ_shift, O.ℓ_right]

/-- **Lemma 2.1 (Automatic positive curvature, part 1):**
On any `C²` strictly convex oval with `HasConjugateCommutativity Γ`, every `OrientedArcLength`
has strictly positive curvature `deriv O.θ s > 0` everywhere. -/
lemma orientedArcLength_deriv_θ_pos {n : ℕ} {Γ : Set Plane}
    (hΓ : IsOval Γ) (hcomm : HasConjugateCommutativity Γ) (O : OrientedArcLength n Γ) :
    ∀ s : ℝ, 0 < deriv O.θ s := by
  have hΓ1 : IsCkOval 1 Γ := ⟨hΓ, ⟨⟨O.param.L, O.param.hL, O.param.γ, O.param.periodic,
    O.param.contDiff.of_le (by norm_cast; omega), O.param.regular, O.param.range_eq,
    O.param.injOn⟩⟩⟩
  let κ : ℝ → ℝ := fun φ => deriv O.θ (O.ℓ φ)
  have hderiv_θ_cont : Continuous (deriv O.θ) :=
    O.θ_cd.continuous_deriv (by norm_cast; omega)
  have hκ_cont : Continuous κ := hderiv_θ_cont.comp O.ℓ_cont
  have hκ_per : Function.Periodic κ (2 * Real.pi) := by
    intro φ
    change deriv O.θ (O.ℓ (φ + 2 * Real.pi)) = deriv O.θ (O.ℓ φ)
    rw [orientedArcLength_ℓ_shift, orientedArcLength_deriv_θ_periodic]
  have hκ_nonneg : ∀ φ, 0 ≤ κ φ := fun φ => O.deriv_θ_nonneg (O.ℓ φ)
  -- Global bounds `κ ≤ κ_max`, `h_min ≤ h̃`, `K ≤ K_max`
  rcases periodic_continuous_bddAbove Real.two_pi_pos hκ_cont hκ_per with ⟨κ_max, hκ_max_pos, hκ_le⟩
  rcases periodic_continuous_pos_bddBelow Real.pi_pos (continuous_halfWidth hΓ)
      halfWidth_periodic (halfWidth_pos hΓ) with ⟨h_min, hh_min_pos, hh_le⟩
  let Kf : ℝ → ℝ := fun φ => det2 (symCurve Γ φ) (symCurve Γ (conjugateAngle Γ φ))
  have hKf_cont : Continuous Kf := by
    have hs := continuous_symCurve hΓ
    have hc := hs.comp (continuous_conjugateAngle hΓ)
    have h0 : Continuous (fun φ => symCurve Γ φ 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp hs
    have h1 : Continuous (fun φ => symCurve Γ φ 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp hs
    have hc0 : Continuous (fun φ => symCurve Γ (conjugateAngle Γ φ) 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp hc
    have hc1 : Continuous (fun φ => symCurve Γ (conjugateAngle Γ φ) 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp hc
    exact (h0.mul hc1).sub (h1.mul hc0)
  have hKf_per : Function.Periodic Kf Real.pi := fun φ => det2_symCurve_conjugate_add_pi hΓ φ
  rcases periodic_continuous_bddAbove Real.pi_pos hKf_cont hKf_per with ⟨K_max, hK_max_pos, hK_le⟩
  -- Open dense sets `U_+`, `U = U_+ ∩ (U_+ - π)`, `W₁ = U ∩ θ₂⁻¹(U)`
  let Uplus : Set ℝ := { φ : ℝ | 0 < κ φ }
  have hUplus_open : IsOpen Uplus := isOpen_lt continuous_const hκ_cont
  have hUplus_dense : Dense Uplus := by
    rw [Metric.dense_iff]
    intro x r hr
    by_contra hnone
    push Not at hnone
    set a := x - r / 2
    set b := x + r / 2
    have hab : a < b := by dsimp only [a, b]; linarith
    have hla_lt_lb : O.ℓ a < O.ℓ b := O.ℓ_strictMono hab
    have hθ_diff : ∀ t ∈ Set.Ioo (O.ℓ a) (O.ℓ b), HasDerivAt O.θ (deriv O.θ t) t := fun t _ =>
      (O.θ_cd.differentiable (by norm_cast)).differentiableAt.hasDerivAt
    have hθ_cont : ContinuousOn O.θ (Set.Icc (O.ℓ a) (O.ℓ b)) :=
      (O.θ_cd.continuous).continuousOn
    rcases exists_hasDerivAt_eq_slope O.θ (fun t => deriv O.θ t) hla_lt_lb hθ_cont hθ_diff with
      ⟨c, hc_mem, hc_eq⟩
    have hθc_gt : a < O.θ c := by
      have := O.θ_strictMono hc_mem.1; rwa [O.ℓ_right] at this
    have hθc_lt : O.θ c < b := by
      have := O.θ_strictMono hc_mem.2; rwa [O.ℓ_right] at this
    have hball : O.θ c ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [a, b] at hθc_gt hθc_lt
      constructor <;> linarith
    have hnotU : O.θ c ∉ Uplus := fun hU => by
      have hmem : O.θ c ∈ Metric.ball x r ∩ Uplus := ⟨hball, hU⟩
      rw [hnone] at hmem
      exact hmem
    have hκ0 : deriv O.θ c ≤ 0 := by
      have : ¬ (0 < κ (O.θ c)) := hnotU
      have hk : κ (O.θ c) = deriv O.θ c := by simp [κ, O.ℓ_left]
      linarith
    have hslope_pos : 0 < (O.θ (O.ℓ b) - O.θ (O.ℓ a)) / (O.ℓ b - O.ℓ a) := by
      rw [O.ℓ_right, O.ℓ_right]
      exact div_pos (by linarith) (by linarith)
    linarith
  have dense_preimage_homeo : ∀ (e : ℝ ≃ₜ ℝ) {S : Set ℝ}, Dense S → Dense (e ⁻¹' S) := by
    intro e S hS
    rw [dense_iff_inter_open] at hS ⊢
    intro V hV hVne
    rcases hS (e '' V) (e.isOpenMap V hV) (hVne.image e) with ⟨y, ⟨z, hzV, rfl⟩, hyS⟩
    exact ⟨z, hzV, hyS⟩
  have dense_inter_open_dense : ∀ {A B : Set ℝ}, IsOpen A → Dense A → Dense B → Dense (A ∩ B) := by
    intro A B hAo hAd hBd
    rw [dense_iff_inter_open] at hAd hBd ⊢
    intro V hV hVne
    rcases hAd V hV hVne with ⟨x, hxV, hxA⟩
    rcases hBd (V ∩ A) (hV.inter hAo) ⟨x, hxV, hxA⟩ with ⟨y, ⟨hyV, hyA⟩, hyB⟩
    exact ⟨y, hyV, hyA, hyB⟩
  let shiftPi : ℝ ≃ₜ ℝ := Homeomorph.addRight Real.pi
  let U : Set ℝ := Uplus ∩ shiftPi ⁻¹' Uplus
  have hU_open : IsOpen U := hUplus_open.inter (hUplus_open.preimage shiftPi.continuous)
  have hU_dense : Dense U :=
    dense_inter_open_dense hUplus_open hUplus_dense (dense_preimage_homeo shiftPi hUplus_dense)
  let θ2Homeo : ℝ ≃ₜ ℝ := conjugateAngleHomeo hΓ1 hcomm
  let W1 : Set ℝ := U ∩ θ2Homeo ⁻¹' U
  have hW1_dense : Dense W1 :=
    dense_inter_open_dense hU_open hU_dense (dense_preimage_homeo θ2Homeo hU_dense)
  -- `W₁` is invariant under `conjugateAngle Γ`
  have hU_shift : ∀ φ, φ ∈ U → φ + Real.pi ∈ U := by
    intro φ ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    change 0 < κ (φ + Real.pi + Real.pi)
    have : φ + Real.pi + Real.pi = φ + 2 * Real.pi := by ring
    rw [this, hκ_per]
    exact h1
  have hW1_inv : ∀ φ ∈ W1, conjugateAngle Γ φ ∈ W1 := by
    intro φ ⟨hφU, hθ2U⟩
    refine ⟨hθ2U, ?_⟩
    change conjugateAngle Γ (conjugateAngle Γ φ) ∈ U
    rw [conjugateAngle_involutive_shift hΓ1 hcomm φ]
    exact hU_shift φ hφU
  -- Pointwise derivative of `invGauss Γ` on `U_+`
  have hinvGauss_deriv : ∀ φ ∈ Uplus,
      HasDerivAt (invGauss Γ) ((κ φ)⁻¹ • tVec φ) φ := by
    intro φ hφ
    have hθ_deriv : HasDerivAt O.θ (κ φ) (O.ℓ φ) :=
      (O.θ_cd.differentiable (by norm_cast)).differentiableAt.hasDerivAt
    have hℓ_deriv : HasDerivAt O.ℓ (κ φ)⁻¹ φ :=
      HasDerivAt.of_local_left_inverse O.ℓ_cont.continuousAt hθ_deriv (ne_of_gt hφ)
        (Filter.Eventually.of_forall O.ℓ_right)
    have hγ_deriv : HasDerivAt O.param.γ (tVec φ) (O.ℓ φ) := by
      have h1 := ((O.param.contDiff.differentiable (by norm_cast)).differentiableAt (x := O.ℓ φ)).hasDerivAt
      rwa [O.deriv_eq_tVec, O.ℓ_right] at h1
    have hcomp := hγ_deriv.scomp φ hℓ_deriv
    have heq : O.param.γ ∘ O.ℓ = invGauss Γ := funext fun ψ => (O.invGauss_eq ψ).symm
    rwa [heq] at hcomp
  -- Pointwise derivative of `symCurve Γ` on `U`
  let RtildeLoc : ℝ → ℝ := fun φ => ((κ φ)⁻¹ + (κ (φ + Real.pi))⁻¹) / 2
  have hsym_deriv : ∀ φ ∈ U, HasDerivAt (symCurve Γ) (RtildeLoc φ • tVec φ) φ := by
    intro φ ⟨hφ1, hφ2⟩
    have hd1 := hinvGauss_deriv φ hφ1
    have hd2_raw := (hinvGauss_deriv (φ + Real.pi) hφ2).scomp φ ((hasDerivAt_id' φ).add_const Real.pi)
    rw [one_smul, tVec_add_pi, smul_neg] at hd2_raw
    have hsub := hd1.sub hd2_raw
    have hsmul := hsub.const_smul ((1 : ℝ) / 2)
    have hvec : ((1 : ℝ) / 2) • ((κ φ)⁻¹ • tVec φ - -((κ (φ + Real.pi))⁻¹ • tVec φ)) =
        RtildeLoc φ • tVec φ := by
      rw [sub_neg_eq_add, ← add_smul, smul_smul]
      congr 1
      simp only [RtildeLoc]; ring
    rw [hvec] at hsmul
    exact hsmul
  -- Pointwise lower bound on `W₁`
  let c0 : ℝ := h_min ^ 6 / (2 * K_max ^ 4 * κ_max)
  have hc0_pos : 0 < c0 := div_pos (pow_pos hh_min_pos 6)
    (mul_pos (mul_pos (by norm_num) (pow_pos hK_max_pos 4)) hκ_max_pos)
  have hbound_W1 : ∀ φ ∈ W1, c0 ≤ κ φ := by
    intro φ hφW
    set θ₂ := conjugateAngle Γ φ
    have hθ2W : θ₂ ∈ W1 := hW1_inv φ hφW
    have hd1 := hasDerivAt_conjugateAngle_of_hasDerivAt_symCurve hΓ (hsym_deriv φ hφW.1)
    have hd2 := hasDerivAt_conjugateAngle_of_hasDerivAt_symCurve hΓ (hsym_deriv θ₂ hθ2W.1)
    have hsin2 : Real.sin (conjugateAngle Γ θ₂ - θ₂) = Real.sin (θ₂ - φ) := by
      rw [conjugateAngle_involutive_shift hΓ1 hcomm φ]
      have : φ + Real.pi - θ₂ = Real.pi - (θ₂ - φ) := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsin2] at hd2
    have hcomp := hd2.comp φ hd1
    have hcomp_eq : conjugateAngle Γ ∘ conjugateAngle Γ = fun ψ => ψ + Real.pi :=
      funext (conjugateAngle_involutive_shift hΓ1 hcomm)
    rw [hcomp_eq] at hcomp
    have hprod_one :
        (RtildeLoc θ₂ * (Real.sin (θ₂ - φ)) ^ 2 / halfWidth Γ θ₂) *
        (RtildeLoc φ * (Real.sin (θ₂ - φ)) ^ 2 / halfWidth Γ φ) = 1 :=
      hcomp.unique ((hasDerivAt_id φ).add_const Real.pi)
    -- Rewrite in terms of `fLoc ψ = RtildeLoc ψ * h̃(ψ)^3` and `Kf φ = h̃(φ) h̃(θ₂) / sin(θ₂ - φ)`
    have hKf_eq : Kf φ = halfWidth Γ φ * halfWidth Γ θ₂ / Real.sin (θ₂ - φ) :=
      det2_symCurve_conjugate hΓ1 hcomm φ
    have hh1_pos : 0 < halfWidth Γ φ := halfWidth_pos hΓ φ
    have hh2_pos : 0 < halfWidth Γ θ₂ := halfWidth_pos hΓ θ₂
    have hsin_pos : 0 < Real.sin (θ₂ - φ) := sin_conjugateAngle_sub_pos hΓ φ
    have hf_prod : (RtildeLoc φ * (halfWidth Γ φ) ^ 3) * (RtildeLoc θ₂ * (halfWidth Γ θ₂) ^ 3) =
        (Kf φ) ^ 4 := by
      rw [hKf_eq]
      have hh1_ne := ne_of_gt hh1_pos
      have hh2_ne := ne_of_gt hh2_pos
      have hs_ne := ne_of_gt hsin_pos
      field_simp [hh1_ne, hh2_ne, hs_ne] at hprod_one ⊢
      nlinarith
    have hR2_lb : κ_max⁻¹ ≤ RtildeLoc θ₂ := by
      have hk2a : 0 < κ θ₂ := hθ2W.1.1
      have hk2b : 0 < κ (θ₂ + Real.pi) := hθ2W.1.2
      have ha : κ_max⁻¹ ≤ (κ θ₂)⁻¹ := inv_anti₀ hk2a (hκ_le θ₂)
      have hb : κ_max⁻¹ ≤ (κ (θ₂ + Real.pi))⁻¹ := inv_anti₀ hk2b (hκ_le (θ₂ + Real.pi))
      simp only [RtildeLoc]; linarith
    have hf2_lb : h_min ^ 3 / κ_max ≤ RtildeLoc θ₂ * (halfWidth Γ θ₂) ^ 3 := by
      have hh2_pow : h_min ^ 3 ≤ (halfWidth Γ θ₂) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hh_min_pos) (hh_le θ₂) 3
      calc h_min ^ 3 / κ_max = κ_max⁻¹ * h_min ^ 3 := by ring
        _ ≤ RtildeLoc θ₂ * (halfWidth Γ θ₂) ^ 3 :=
          mul_le_mul hR2_lb hh2_pow (pow_nonneg (le_of_lt hh_min_pos) 3)
            (le_trans (inv_nonneg.mpr (le_of_lt hκ_max_pos)) hR2_lb)
    have hKf_pos : 0 < Kf φ := det2_symCurve_conjugate_pos hΓ1 hcomm φ
    have hKf4_le : (Kf φ) ^ 4 ≤ K_max ^ 4 :=
      pow_le_pow_left₀ (le_of_lt hKf_pos) (hK_le φ) 4
    have hR1_lb : (2 * κ φ)⁻¹ ≤ RtildeLoc φ := by
      have hk1b : 0 < κ (φ + Real.pi) := hφW.1.2
      have hinvb : 0 < (κ (φ + Real.pi))⁻¹ := inv_pos.mpr hk1b
      have : (2 * κ φ)⁻¹ = (κ φ)⁻¹ / 2 := by ring
      rw [this]; simp only [RtildeLoc]; linarith
    have hh1_pow : h_min ^ 3 ≤ (halfWidth Γ φ) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hh_min_pos) (hh_le φ) 3
    have hf1_lb : (2 * κ φ)⁻¹ * h_min ^ 3 ≤ RtildeLoc φ * (halfWidth Γ φ) ^ 3 :=
      mul_le_mul hR1_lb hh1_pow (pow_nonneg (le_of_lt hh_min_pos) 3)
        (le_trans (inv_nonneg.mpr (mul_nonneg (by norm_num) (le_of_lt hφW.1.1))) hR1_lb)
    have hprod_lb : ((2 * κ φ)⁻¹ * h_min ^ 3) * (h_min ^ 3 / κ_max) ≤ K_max ^ 4 := by
      calc ((2 * κ φ)⁻¹ * h_min ^ 3) * (h_min ^ 3 / κ_max)
          ≤ (RtildeLoc φ * (halfWidth Γ φ) ^ 3) * (RtildeLoc θ₂ * (halfWidth Γ θ₂) ^ 3) :=
            mul_le_mul hf1_lb hf2_lb
              (div_nonneg (pow_nonneg (le_of_lt hh_min_pos) 3) (le_of_lt hκ_max_pos))
              (le_trans (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (le_of_lt hφW.1.1)))
                (pow_nonneg (le_of_lt hh_min_pos) 3)) hf1_lb)
        _ = (Kf φ) ^ 4 := hf_prod
        _ ≤ K_max ^ 4 := hKf4_le
    have hκ_pos : 0 < κ φ := hφW.1.1
    have hmul : h_min ^ 6 ≤ K_max ^ 4 * (2 * κ φ * κ_max) := by
      have hden : 0 < 2 * κ φ * κ_max := mul_pos (mul_pos (by norm_num) hκ_pos) hκ_max_pos
      have hlhs : ((2 * κ φ)⁻¹ * h_min ^ 3) * (h_min ^ 3 / κ_max) =
          h_min ^ 6 / (2 * κ φ * κ_max) := by
        field_simp [ne_of_gt hκ_pos, ne_of_gt hκ_max_pos]
      rw [hlhs, div_le_iff₀ hden] at hprod_lb
      exact hprod_lb
    show h_min ^ 6 / (2 * K_max ^ 4 * κ_max) ≤ κ φ
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos hK_max_pos 4)) hκ_max_pos)]
    linarith
  -- Extend from dense `W₁` to all `φ : ℝ` by continuity
  have hclosed : IsClosed { φ : ℝ | c0 ≤ κ φ } := isClosed_le continuous_const hκ_cont
  have huniv : { φ : ℝ | c0 ≤ κ φ } = Set.univ := by
    rw [← hclosed.closure_eq]
    exact Set.eq_univ_of_subset (closure_mono hbound_W1) hW1_dense.closure_eq
  intro s
  have hmem : O.θ s ∈ ({ φ : ℝ | c0 ≤ κ φ } : Set ℝ) := by rw [huniv]; trivial
  change c0 ≤ deriv O.θ (O.ℓ (O.θ s)) at hmem
  rw [O.ℓ_left] at hmem
  exact lt_of_lt_of_le hc0_pos hmem

/-- **Lemma 2.1 (Automatic `κ > 0`, part 1).** -/
theorem lem_2_1_kappa_pos_proved {Γ : Set Plane}
    (hΓ : IsCkOval 2 Γ)
    (hcomm : HasConjugateCommutativity Γ)
    (p : RegularParam 2 Γ) :
    ∀ t : ℝ, 0 < curvature p.γ t := by
  rcases exists_oriented_arclength_of_param (n := 0) hΓ.1 p with ⟨O, hO⟩
  have hpos := orientedArcLength_deriv_θ_pos hΓ.1 hcomm O
  intro t
  rcases hO t with ⟨s, _, hcurv⟩
  rw [hcurv]
  exact hpos s

/-! ## Section 4: Lemma 2.1, Part 2 (Regularity) and Section 2 Setup Properties -/

/-- Exact regularity and radius-of-curvature identity from any `OrientedArcLength 3 Γ`
with strictly positive curvature. -/
lemma regularity_of_orientedArcLength {Γ : Set Plane} (hOval : IsOval Γ)
    (O : OrientedArcLength 3 Γ) (hpos : ∀ s, 0 < deriv O.θ s) :
    ContDiff ℝ 4 O.ℓ ∧
    (∀ θ, HasDerivAt O.ℓ (deriv O.θ (O.ℓ θ))⁻¹ θ) ∧
    ContDiff ℝ 4 (invGauss Γ) ∧
    (∀ θ, HasDerivAt (invGauss Γ) ((deriv O.θ (O.ℓ θ))⁻¹ • tVec θ) θ) ∧
    ContDiff ℝ 5 (supportFn Γ) ∧
    (∀ θ, radiusCurv Γ θ = (deriv O.θ (O.ℓ θ))⁻¹) ∧
    (∀ θ, deriv (invGauss Γ) θ = radiusCurv Γ θ • tVec θ) ∧
    ContDiff ℝ 3 (radiusCurv Γ) := by
  have hinv := contDiff_global_inverse (n := 3) O.θ_cd hpos O.ℓ_left O.ℓ_right
  have hℓ_cd : ContDiff ℝ 4 O.ℓ := hinv.1
  have hℓ_deriv : ∀ θ, HasDerivAt O.ℓ (deriv O.θ (O.ℓ θ))⁻¹ θ := hinv.2
  have hinvG_eq : invGauss Γ = O.param.γ ∘ O.ℓ := funext fun θ => O.invGauss_eq θ
  have hinvG_cd : ContDiff ℝ 4 (invGauss Γ) := by
    rw [hinvG_eq]
    exact (O.param.contDiff.of_le (by norm_cast : (4 : ℕ∞ω) ≤ (5 : ℕ))).comp hℓ_cd
  have hinvG_deriv : ∀ θ, HasDerivAt (invGauss Γ) ((deriv O.θ (O.ℓ θ))⁻¹ • tVec θ) θ := by
    intro θ
    have hγ_d : HasDerivAt O.param.γ (tVec θ) (O.ℓ θ) := by
      have h1 := ((O.param.contDiff.differentiable (by norm_cast)).differentiableAt (x := O.ℓ θ)).hasDerivAt
      rwa [O.deriv_eq_tVec, O.ℓ_right] at h1
    rw [hinvG_eq]
    exact hγ_d.scomp θ (hℓ_deriv θ)
  have htVec_cd : ContDiff ℝ 4 tVec := by
    have h0 : ContDiff ℝ 4 (fun θ => -Real.sin θ) := (Real.contDiff_sin.of_le le_top).neg
    have h1 : ContDiff ℝ 4 (fun θ => Real.cos θ) := Real.contDiff_cos.of_le le_top
    have hcomb : tVec = fun θ => (-Real.sin θ) • mkPlane 1 0 + (Real.cos θ) • mkPlane 0 1 := by
      ext θ i; fin_cases i <;> simp [tVec, mkPlane]
    rw [hcomb]
    exact (h0.smul contDiff_const).add (h1.smul contDiff_const)
  have hsupp_d1_eq : deriv (supportFn Γ) = fun θ => ⟪invGauss Γ θ, tVec θ⟫ :=
    funext (deriv_supportFn hOval)
  have hsupp_cd : ContDiff ℝ 5 (supportFn Γ) := by
    have hdiff : Differentiable ℝ (supportFn Γ) := fun θ => (hasDerivAt_supportFn hOval θ).differentiableAt
    have hd_cd : ContDiff ℝ 4 (deriv (supportFn Γ)) := by
      rw [hsupp_d1_eq]
      exact hinvG_cd.inner ℝ htVec_cd
    exact contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hd_cd⟩
  have hR_eq : ∀ θ, radiusCurv Γ θ = (deriv O.θ (O.ℓ θ))⁻¹ := by
    intro θ
    have h2 : HasDerivAt (deriv (supportFn Γ))
        (⟪invGauss Γ θ, -eVec θ⟫ + ⟪(deriv O.θ (O.ℓ θ))⁻¹ • tVec θ, tVec θ⟫) θ := by
      rw [hsupp_d1_eq]
      exact (hinvG_deriv θ).inner ℝ (hasDerivAt_tVec θ)
    have h2' : deriv (deriv (supportFn Γ)) θ = (deriv O.θ (O.ℓ θ))⁻¹ - supportFn Γ θ := by
      rw [h2.deriv, inner_neg_right, ← supportFn_eq_inner hOval θ, inner_smul_left,
        tVec_inner_self]
      simp only [conj_trivial, mul_one]
      ring
    unfold radiusCurv
    linarith
  have hinvG_deriv_R : ∀ θ, deriv (invGauss Γ) θ = radiusCurv Γ θ • tVec θ := by
    intro θ
    rw [(hinvG_deriv θ).deriv, hR_eq θ]
  have hR_cd : ContDiff ℝ 3 (radiusCurv Γ) := by
    have hd1 : ContDiff ℝ 4 (deriv (supportFn Γ)) := (contDiff_succ_iff_deriv.mp hsupp_cd).2.2
    have hd2 : ContDiff ℝ 3 (deriv (deriv (supportFn Γ))) := (contDiff_succ_iff_deriv.mp hd1).2.2
    exact (hsupp_cd.of_le (by norm_cast)).add hd2
  exact ⟨hℓ_cd, hℓ_deriv, hinvG_cd, hinvG_deriv, hsupp_cd, hR_eq, hinvG_deriv_R, hR_cd⟩

/-- Helper: if `p.γ s₁ = p.γ s₂` for a periodic `RegularParam` injective on `[0, L)`, then
`s₁ - s₂` is an integer multiple of `p.L`. -/
lemma regularParam_eq_exists_int_mul {k : ℕ∞ω} {Γ : Set Plane} (p : RegularParam k Γ)
    {s₁ s₂ : ℝ} (h : p.γ s₁ = p.γ s₂) : ∃ m : ℤ, s₁ = s₂ + m * p.L := by
  let k₁ : ℤ := ⌊s₁ / p.L⌋
  let k₂ : ℤ := ⌊s₂ / p.L⌋
  have hmem : ∀ s : ℝ, s - (⌊s / p.L⌋ : ℝ) * p.L ∈ Set.Ico (0 : ℝ) p.L := fun s => by
    constructor
    · have := mul_le_mul_of_nonneg_right (Int.floor_le (s / p.L)) (le_of_lt p.hL)
      rw [div_mul_cancel₀ _ (ne_of_gt p.hL)] at this
      linarith
    · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (s / p.L)) p.hL
      rw [div_mul_cancel₀ _ (ne_of_gt p.hL)] at this
      linarith
  have hsh : ∀ s : ℝ, p.γ (s - (⌊s / p.L⌋ : ℝ) * p.L) = p.γ s := fun s => by
    have := p.periodic.int_mul ⌊s / p.L⌋ (s - (⌊s / p.L⌋ : ℝ) * p.L)
    have hEq : s - (⌊s / p.L⌋ : ℝ) * p.L + (⌊s / p.L⌋ : ℝ) * p.L = s := by ring
    rw [hEq] at this
    exact this.symm
  have heq : s₁ - (k₁ : ℝ) * p.L = s₂ - (k₂ : ℝ) * p.L :=
    p.injOn (hmem s₁) (hmem s₂) (by rw [hsh, hsh, h])
  refine ⟨k₁ - k₂, ?_⟩
  push_cast
  linarith

/-- **Lemma 2.1 (Automatic `κ > 0`, part 2 — regularity of support function and curvature).** -/
theorem lem_2_1_regularity_proved {Γ : Set Plane}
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
      p.γ s = invGauss Γ θ → radiusCurv Γ θ = (curvature p.γ s)⁻¹) := by
  rcases exists_oriented_arclength (n := 3) hΓ with ⟨O⟩
  have hpos := orientedArcLength_deriv_θ_pos hΓ.1 hcomm O
  rcases regularity_of_orientedArcLength hΓ.1 O hpos with
    ⟨_, _, hinvG_cd, _, hsupp_cd, hR_eq, _, hR_cd⟩
  have hR_per : Function.Periodic (radiusCurv Γ) (2 * Real.pi) := by
    intro θ
    have hd1_per : Function.Periodic (deriv (supportFn Γ)) (2 * Real.pi) := by
      intro φ
      rw [deriv_supportFn hΓ.1, deriv_supportFn hΓ.1, invGauss_periodic, tVec_periodic]
    have hd2_per : Function.Periodic (deriv (deriv (supportFn Γ))) (2 * Real.pi) := by
      intro φ
      have hcd1 : ContDiff ℝ 4 (deriv (supportFn Γ)) := (contDiff_succ_iff_deriv.mp hsupp_cd).2.2
      have hdiff : DifferentiableAt ℝ (deriv (supportFn Γ)) (φ + 2 * Real.pi) :=
        (hcd1.differentiable (by norm_num)).differentiableAt
      have hcomp := hdiff.hasDerivAt.comp φ ((hasDerivAt_id' φ).add_const (2 * Real.pi))
      rw [mul_one] at hcomp
      have hcomp' : HasDerivAt (deriv (supportFn Γ))
          (deriv (deriv (supportFn Γ)) (φ + 2 * Real.pi)) φ := by
        have heq : (deriv (supportFn Γ) ∘ fun x => x + 2 * Real.pi) = deriv (supportFn Γ) :=
          funext hd1_per
        rwa [heq] at hcomp
      exact hcomp'.deriv.symm
    unfold radiusCurv
    rw [supportFn_periodic, hd2_per]
  refine ⟨hinvG_cd, hsupp_cd, hR_cd, invGauss_periodic, supportFn_periodic, hR_per,
    supportFn_eq_inner hΓ.1, fun θ => by rw [hR_eq θ]; exact inv_pos.mpr (hpos (O.ℓ θ)), ?_⟩
  intro p θ s hp
  rcases exists_oriented_arclength_of_param (n := 3) hΓ.1 p with ⟨Op, hOp⟩
  have hpos_p := orientedArcLength_deriv_θ_pos hΓ.1 hcomm Op
  have hRp := (regularity_of_orientedArcLength hΓ.1 Op hpos_p).2.2.2.2.2.1 θ
  rcases hOp s with ⟨s', hs'_eq, hcurv_eq⟩
  have hsame : Op.param.γ s' = Op.param.γ (Op.ℓ θ) := by
    rw [← hs'_eq, hp, Op.invGauss_eq]
  rcases regularParam_eq_exists_int_mul Op.param hsame with ⟨m, hm⟩
  have hper_d := (orientedArcLength_deriv_θ_periodic Op).int_mul m (Op.ℓ θ)
  rw [← hm] at hper_d
  rw [hRp, hcurv_eq, hper_d]

/-- **Coverage C06 (Section 2 setup properties):** support-function reconstruction and
regularity of `w`, `m`, `u_±`, `f`, `q`, and `τ`. -/
theorem claim_sec2_setup_properties_proved {Γ : Set Plane}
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
    (∀ θ : ℝ, deriv (tauFn Γ) θ = (widthFn Γ θ)⁻¹ ^ 2) := by
  rcases exists_oriented_arclength (n := 3) hΓ with ⟨O⟩
  have hpos := orientedArcLength_deriv_θ_pos hΓ.1 hcomm O
  rcases regularity_of_orientedArcLength hΓ.1 O hpos with
    ⟨_, _, _, _, hsupp_cd, hR_eq, hinvG_deriv_R, hR_cd⟩
  have hR_pos : ∀ θ, 0 < radiusCurv Γ θ := fun θ => by
    rw [hR_eq θ]; exact inv_pos.mpr (hpos (O.ℓ θ))
  have hR_per : Function.Periodic (radiusCurv Γ) (2 * Real.pi) :=
    (lem_2_1_regularity_proved hΓ hcomm).2.2.2.2.2.1
  have hw_cd : ContDiff ℝ 5 (widthFn Γ) :=
    hsupp_cd.add (hsupp_cd.comp (contDiff_id.add contDiff_const))
  have hw_pos : ∀ θ, 0 < widthFn Γ θ := widthFn_pos hΓ.1
  have hm_cd : ContDiff ℝ 4 (shearFn Γ) := by
    have hdw_cd : ContDiff ℝ 4 (deriv (widthFn Γ)) := (contDiff_succ_iff_deriv.mp hw_cd).2.2
    exact hdw_cd.div (hw_cd.of_le (by norm_cast)) (fun θ => ne_of_gt (hw_pos θ))
  have hRp_cd : ContDiff ℝ 3 (Rplus Γ) := hR_cd
  have hRm_cd : ContDiff ℝ 3 (Rminus Γ) := hR_cd.comp (contDiff_id.add contDiff_const)
  have hup_cd : ContDiff ℝ 3 (uPlus Γ) := hRp_cd.inv (fun θ => ne_of_gt (hR_pos θ))
  have hum_cd : ContDiff ℝ 3 (uMinus Γ) := hRm_cd.inv (fun θ => ne_of_gt (hR_pos (θ + Real.pi)))
  have hRt_cd : ContDiff ℝ 3 (Rtilde Γ) := (hRp_cd.add hRm_cd).div_const 2
  have hhw_cd : ContDiff ℝ 3 (halfWidth Γ) :=
    (hw_cd.of_le (by norm_cast)).div_const 2
  have hf_cd : ContDiff ℝ 3 (blaschkeFn Γ) := hRt_cd.mul (hhw_cd.pow 3)
  have hRt_pos : ∀ θ, 0 < Rtilde Γ θ := fun θ => by
    unfold Rtilde Rplus Rminus; linarith [hR_pos θ, hR_pos (θ + Real.pi)]
  have hf_pos : ∀ θ, 0 < blaschkeFn Γ θ := fun θ =>
    mul_pos (hRt_pos θ) (pow_pos (halfWidth_pos hΓ.1 θ) 3)
  have hRt_per : Function.Periodic (Rtilde Γ) Real.pi := by
    intro θ
    unfold Rtilde Rplus Rminus
    have h2 : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
    rw [h2, hR_per]
    ring
  have hf_per : Function.Periodic (blaschkeFn Γ) Real.pi := fun θ => by
    unfold blaschkeFn
    rw [hRt_per, halfWidth_periodic]
  have hq_cd : ContDiff ℝ 3 (asymFn Γ) := by
    unfold asymFn
    exact (hRm_cd.sub hRp_cd).div (hRm_cd.add hRp_cd)
      (fun θ => ne_of_gt (by unfold Rplus Rminus; linarith [hR_pos θ, hR_pos (θ + Real.pi)]))
  have hq_bd : ∀ θ, -1 < asymFn Γ θ ∧ asymFn Γ θ < 1 := by
    intro θ
    have h1 := hR_pos θ
    have h2 := hR_pos (θ + Real.pi)
    unfold asymFn Rplus Rminus
    have hsum : 0 < radiusCurv Γ (θ + Real.pi) + radiusCurv Γ θ := by linarith
    constructor
    · rw [lt_div_iff₀ hsum]; linarith
    · rw [div_lt_iff₀ hsum]; linarith
  have hq_anti : ∀ θ, asymFn Γ (θ + Real.pi) = -asymFn Γ θ := by
    intro θ
    unfold asymFn Rplus Rminus
    have h2 : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
    rw [h2, hR_per]
    ring
  have hR_pm : ∀ θ, Rplus Γ θ = Rtilde Γ θ * (1 - asymFn Γ θ) ∧
      Rminus Γ θ = Rtilde Γ θ * (1 + asymFn Γ θ) := by
    intro θ
    have hsum : Rminus Γ θ + Rplus Γ θ ≠ 0 :=
      ne_of_gt (by unfold Rplus Rminus; linarith [hR_pos θ, hR_pos (θ + Real.pi)])
    unfold Rtilde asymFn
    constructor <;> field_simp [hsum] <;> ring
  have hint_cd : ContDiff ℝ 5 (fun s => (widthFn Γ s)⁻¹ ^ 2) :=
    (hw_cd.inv (fun s => ne_of_gt (hw_pos s))).pow 2
  have htau_hasDeriv : ∀ θ, HasDerivAt (tauFn Γ) ((widthFn Γ θ)⁻¹ ^ 2) θ := by
    intro θ
    exact intervalIntegral.integral_hasDerivAt_right
      (hint_cd.continuous.intervalIntegrable 0 θ)
      (hint_cd.continuous.stronglyMeasurableAtFilter _ _)
      hint_cd.continuous.continuousAt
  have htau_deriv : ∀ θ, deriv (tauFn Γ) θ = (widthFn Γ θ)⁻¹ ^ 2 :=
    fun θ => (htau_hasDeriv θ).deriv
  have htau_cd : ContDiff ℝ 6 (tauFn Γ) := by
    have hdiff : Differentiable ℝ (tauFn Γ) := fun θ => (htau_hasDeriv θ).differentiableAt
    have hd_cd : ContDiff ℝ 5 (deriv (tauFn Γ)) := by
      have : deriv (tauFn Γ) = fun s => (widthFn Γ s)⁻¹ ^ 2 := funext htau_deriv
      rw [this]; exact hint_cd
    exact contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hd_cd⟩
  have htau_mono : StrictMono (tauFn Γ) :=
    strictMono_of_deriv_pos fun θ => by
      rw [htau_deriv θ]; exact pow_pos (inv_pos.mpr (hw_pos θ)) 2
  exact ⟨invGauss_eq_support_decomp hΓ.1, hinvG_deriv_R, hw_cd, hw_pos, widthFn_periodic,
    hm_cd, hup_cd, hum_cd, hf_cd, hf_pos, hf_per, hq_cd, hq_bd, hq_anti, hR_pm,
    htau_cd, htau_mono, htau_deriv⟩

/-! ## Section 5: Coverage C01 — Chord-Involution Lift and `F_{u,v}` Homeomorphism -/

/-- On a `C¹` strictly convex oval, `invGauss Γ` is injective on `[0, 2π)`. -/
lemma invGauss_injOn_Ico {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) :
    Set.InjOn (invGauss Γ) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h1 θ₂ h2 heq
  have ht1 : IsTangencyPoint Γ (Projectivization.mk ℝ (tVec θ₁) (tVec_ne_zero θ₁))
      (invGauss Γ θ₁) := (isTangencyPoint_tVec_iff hΓ.1 θ₁ _).mpr (Or.inl rfl)
  have ht2 : IsTangencyPoint Γ (Projectivization.mk ℝ (tVec θ₂) (tVec_ne_zero θ₂))
      (invGauss Γ θ₁) := by
    rw [heq]; exact (isTangencyPoint_tVec_iff hΓ.1 θ₂ _).mpr (Or.inl rfl)
  have hdir : Projectivization.mk ℝ (tVec θ₁) (tVec_ne_zero θ₁) =
      Projectivization.mk ℝ (tVec θ₂) (tVec_ne_zero θ₂) :=
    tangencyPoint_unique_dir hΓ ht1 ht2
  have hmem : tVec θ₂ ∈ (Projectivization.mk ℝ (tVec θ₁) (tVec_ne_zero θ₁)).submodule := by
    rw [hdir, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  rw [mem_tVec_submodule_iff, tVec_inner_eVec'] at hmem
  -- `sin (θ₁ - θ₂) = 0` with `|θ₁ - θ₂| < 2π` forces `θ₁ = θ₂` or `|θ₁ - θ₂| = π`
  have hcos_sq : Real.cos (θ₁ - θ₂) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ₁ - θ₂)]
  rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcosm1
  · -- `eVec θ₁ = eVec θ₂` with `θ₁, θ₂ ∈ [0, 2π)` forces `θ₁ = θ₂`
    have he : eVec θ₁ = eVec θ₂ := by
      have hd := plane_decomp (eVec θ₁) θ₂
      rw [eVec_inner_eVec, eVec_inner_tVec', hcos1] at hd
      have hsin0 : Real.sin (θ₁ - θ₂) = 0 := hmem
      rw [hsin0] at hd
      simpa using hd
    have hcos_eq : Real.cos (θ₁ - θ₂) = 1 := hcos1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : 0 < θ₂ - θ₁ := by linarith
      have h2pi : θ₂ - θ₁ < 2 * Real.pi := by linarith [h1.1, h2.2]
      have hcos_lt : Real.cos (θ₂ - θ₁) < 1 := by
        have hsq : Real.sin ((θ₂ - θ₁) / 2) ≠ 0 :=
          ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        have hhalf : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
          have := Real.cos_two_mul ((θ₂ - θ₁) / 2)
          have h2x : 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ := by ring
          rw [h2x] at this
          nlinarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)]
        nlinarith [sq_pos_of_ne_zero hsq]
      rw [← Real.cos_neg, show -(θ₂ - θ₁) = θ₁ - θ₂ by ring] at hcos_lt
      linarith
    · have h0 : 0 < θ₁ - θ₂ := by linarith
      have h2pi : θ₁ - θ₂ < 2 * Real.pi := by linarith [h2.1, h1.2]
      have hsq : Real.sin ((θ₁ - θ₂) / 2) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      have hhalf : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
        have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
        have h2x : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
        rw [h2x] at this
        nlinarith [Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)]
      nlinarith [sq_pos_of_ne_zero hsq]
  · -- `eVec θ₂ = -eVec θ₁ = eVec (θ₁ + π)`, so `invGauss Γ θ₂ = invGauss Γ (θ₁ + π)`, contradiction
    have he : eVec θ₂ = eVec (θ₁ + Real.pi) := by
      have hd := plane_decomp (eVec θ₂) θ₁
      have hsin2 : Real.sin (θ₂ - θ₁) = 0 := by
        have : θ₂ - θ₁ = -(θ₁ - θ₂) := by ring
        rw [this, Real.sin_neg, hmem, neg_zero]
      have hcos2 : Real.cos (θ₂ - θ₁) = -1 := by
        have : θ₂ - θ₁ = -(θ₁ - θ₂) := by ring
        rw [this, Real.cos_neg, hcosm1]
      rw [eVec_inner_eVec, eVec_inner_tVec', hcos2, hsin2, zero_smul, add_zero, neg_one_smul,
        ← eVec_add_pi] at hd
      exact hd
    have hs_eq : supportFn Γ θ₂ = supportFn Γ (θ₁ + Real.pi) := by simp [supportFn, he]
    have hinv_eq : invGauss Γ θ₂ = invGauss Γ (θ₁ + Real.pi) := by
      apply eq_invGauss_of_inner_eq hΓ.1 (invGauss_mem hΓ.1 θ₂)
      rw [← he, ← hs_eq, ← supportFn_eq_inner hΓ.1 θ₂]
    exact False.elim (invGauss_ne_antipodal hΓ.1 θ₁ (heq.trans hinv_eq))

/-- Key trigonometric identity for monotonicity of the projection onto `eVec α`. -/
lemma sin_smul_eVec_decomp (α θ₁ θ₂ : ℝ) :
    Real.sin (θ₂ - θ₁) • eVec α =
      Real.sin (θ₂ - α) • eVec θ₁ - Real.sin (θ₁ - α) • eVec θ₂ := by
  apply plane_ext_iff.mpr
  constructor
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, eVec_apply_zero, Real.sin_sub]
    ring
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, eVec_apply_one, Real.sin_sub]
    ring

/-- On a `C¹` strictly convex oval, `θ ↦ ⟪invGauss Γ θ, eVec α⟫` is strictly decreasing on
`[α, α + π]`. -/
lemma invGauss_inner_strictAntiOn {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (α : ℝ) :
    StrictAntiOn (fun θ => ⟪invGauss Γ θ, eVec α⟫) (Set.Icc α (α + Real.pi)) := by
  intro θ₁ h1 θ₂ h2 hlt
  have hne : invGauss Γ θ₁ ≠ invGauss Γ θ₂ := by
    intro heq
    have hmod : ∀ θ, ∃ θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ k : ℤ, θ = θ' + k * (2 * Real.pi) := by
      intro θ
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      refine ⟨θ - k * (2 * Real.pi), ⟨?_, ?_⟩, k, by ring⟩
      · have := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) (le_of_lt Real.two_pi_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
      · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) Real.two_pi_pos
        rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
    rcases hmod θ₁ with ⟨φ₁, hφ1, k₁, hk1⟩
    rcases hmod θ₂ with ⟨φ₂, hφ2, k₂, hk2⟩
    have hφ_eq : invGauss Γ φ₁ = invGauss Γ φ₂ := by
      have h1' := invGauss_periodic (Γ := Γ).int_mul k₁ φ₁
      have h2' := invGauss_periodic (Γ := Γ).int_mul k₂ φ₂
      rw [← hk1] at h1'; rw [← hk2] at h2'
      rw [← h1', ← h2', heq]
    have hφ : φ₁ = φ₂ := invGauss_injOn_Ico hΓ hφ1 hφ2 hφ_eq
    have hdiff : θ₂ - θ₁ = ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hk1, hk2, hφ]; push_cast; ring
    have hgt0 : (0 : ℝ) < θ₂ - θ₁ := by linarith
    have hlepi : θ₂ - θ₁ ≤ Real.pi := by linarith [h1.1, h2.2]
    have hk_pos : (0 : ℤ) < k₂ - k₁ := by
      by_contra hle; push Not at hle
      have : ((k₂ - k₁ : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
      nlinarith [Real.two_pi_pos]
    have hk_ge1 : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hk_pos
    nlinarith [Real.pi_pos]
  by_cases hpi : θ₂ - θ₁ = Real.pi
  · have hθ1 : θ₁ = α := by linarith [h1.1, h2.2]
    have hθ2 : θ₂ = α + Real.pi := by linarith [h1.1, h2.2]
    rw [hθ1, hθ2]
    have hpos := widthFn_pos hΓ.1 α
    unfold widthFn at hpos
    rw [supportFn_eq_inner hΓ.1 α, supportFn_eq_inner hΓ.1 (α + Real.pi),
      eVec_add_pi, inner_neg_right] at hpos
    linarith
  · have hlt_pi : θ₂ - θ₁ < Real.pi := lt_of_le_of_ne (by linarith [h1.1, h2.2]) hpi
    have hsin_pos : 0 < Real.sin (θ₂ - θ₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi
    have hd1 : 0 < ⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec θ₁⟫ := by
      rw [inner_sub_left, ← supportFn_eq_inner hΓ.1 θ₁]
      linarith [inner_lt_supportFn_of_ne hΓ.1 (invGauss_mem hΓ.1 θ₂) hne.symm]
    have hd2 : 0 < -⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec θ₂⟫ := by
      rw [inner_sub_left, ← supportFn_eq_inner hΓ.1 θ₂]
      linarith [inner_lt_supportFn_of_ne hΓ.1 (invGauss_mem hΓ.1 θ₁) hne]
    have hdecomp := sin_smul_eVec_decomp α θ₁ θ₂
    have hmul : Real.sin (θ₂ - θ₁) * ⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec α⟫ =
        Real.sin (θ₂ - α) * ⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec θ₁⟫ +
        Real.sin (θ₁ - α) * (-⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec θ₂⟫) := by
      have hinner := congrArg (fun w => ⟪invGauss Γ θ₁ - invGauss Γ θ₂, w⟫) hdecomp
      simp only [inner_smul_right, inner_sub_right] at hinner
      linarith
    have hs1 : 0 ≤ Real.sin (θ₁ - α) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h1.1]) (by linarith [h1.2])
    have hs2 : 0 ≤ Real.sin (θ₂ - α) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h2.1]) (by linarith [h2.2])
    have hstrict : 0 < Real.sin (θ₂ - α) * ⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec θ₁⟫ +
        Real.sin (θ₁ - α) * (-⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec θ₂⟫) := by
      by_cases hθ2_end : θ₂ < α + Real.pi
      · have hs2_pos : 0 < Real.sin (θ₂ - α) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1]) (by linarith)
        nlinarith [mul_pos hs2_pos hd1, mul_nonneg hs1 (le_of_lt hd2)]
      · have hθ1_gt : α < θ₁ := by linarith [h2.2, hlt_pi]
        have hs1_pos : 0 < Real.sin (θ₁ - α) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h2.2])
        nlinarith [mul_nonneg hs2 (le_of_lt hd1), mul_pos hs1_pos hd2]
    have hdiff_pos : 0 < ⟪invGauss Γ θ₁ - invGauss Γ θ₂, eVec α⟫ := by nlinarith
    rw [inner_sub_left] at hdiff_pos
    linarith

/-- Every chord involution `f_u` on a `C¹` strictly convex oval admits an orientation-reversing
continuous strictly decreasing lift `g : ℝ → ℝ` with `g(θ + 2π) = g(θ) - 2π` relative to
`invGauss Γ`. -/
lemma exists_chordInvolution_lift {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (u : RP1) :
    ∃ g : ℝ → ℝ,
      Continuous g ∧ StrictAnti g ∧
      (∀ θ, g (θ + 2 * Real.pi) = g θ - 2 * Real.pi) ∧
      (∀ θ (hθ : invGauss Γ θ ∈ Γ),
        (chordInvolution Γ u ⟨invGauss Γ θ, hθ⟩).1 = invGauss Γ (g θ)) := by
  rcases exists_angle_tVec u with ⟨α, rfl⟩
  let P : ℝ → ℝ := fun θ => ⟪invGauss Γ θ, eVec α⟫
  have hP_cont : Continuous P := (continuous_invGauss hΓ.1).inner continuous_const
  have hP_per : Function.Periodic P (2 * Real.pi) := fun θ => by
    change ⟪invGauss Γ (θ + 2 * Real.pi), eVec α⟫ = ⟪invGauss Γ θ, eVec α⟫
    rw [invGauss_periodic]
  have hP_anti : StrictAntiOn P (Set.Icc α (α + Real.pi)) :=
    invGauss_inner_strictAntiOn hΓ α
  have hP_mono : StrictMonoOn P (Set.Icc (α + Real.pi) (α + 2 * Real.pi)) := by
    have hanti := invGauss_inner_strictAntiOn hΓ (α + Real.pi)
    intro x hx y hy hxy
    have hx' : x ∈ Set.Icc (α + Real.pi) ((α + Real.pi) + Real.pi) := by
      constructor; exact hx.1; linarith [hx.2]
    have hy' : y ∈ Set.Icc (α + Real.pi) ((α + Real.pi) + Real.pi) := by
      constructor; exact hy.1; linarith [hy.2]
    have hlt := hanti hx' hy' hxy
    simp only [eVec_add_pi, inner_neg_right] at hlt
    change ⟪invGauss Γ x, eVec α⟫ < ⟪invGauss Γ y, eVec α⟫
    linarith
  have hPa : P α = supportFn Γ α := (supportFn_eq_inner hΓ.1 α).symm
  have hPa2 : P (α + 2 * Real.pi) = supportFn Γ α := by rw [hP_per, hPa]
  have hPapi : P (α + Real.pi) = -supportFn Γ (α + Real.pi) := by
    change ⟪invGauss Γ (α + Real.pi), eVec α⟫ = -supportFn Γ (α + Real.pi)
    rw [supportFn_eq_inner hΓ.1 (α + Real.pi), eVec_add_pi, inner_neg_right, neg_neg]
  -- Existence and uniqueness of partner in `[α + π, α + 2π]` for `θ ∈ [α, α + π]`
  have hpartner1 : ∀ θ ∈ Set.Icc α (α + Real.pi),
      ∃! φ ∈ Set.Icc (α + Real.pi) (α + 2 * Real.pi), P φ = P θ := by
    intro θ hθ
    have hmem : P θ ∈ Set.Icc (P (α + Real.pi)) (P (α + 2 * Real.pi)) := by
      rw [hPa2, ← hPa]
      exact ⟨hP_anti.antitoneOn hθ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2,
        hP_anti.antitoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ hθ hθ.1⟩
    rcases intermediate_value_Icc (by linarith [Real.pi_pos]) hP_cont.continuousOn hmem with
      ⟨φ, hφ_mem, hφ_eq⟩
    refine ⟨φ, ⟨hφ_mem, hφ_eq⟩, fun φ' ⟨hφ'_mem, hφ'_eq⟩ => ?_⟩
    exact hP_mono.injOn hφ'_mem hφ_mem (hφ'_eq.trans hφ_eq.symm)
  -- Existence and uniqueness of partner in `[α, α + π]` for `θ ∈ [α + π, α + 2π]`
  have hpartner2 : ∀ θ ∈ Set.Icc (α + Real.pi) (α + 2 * Real.pi),
      ∃! φ ∈ Set.Icc α (α + Real.pi), P φ = P θ := by
    intro θ hθ
    have hmem : P θ ∈ Set.Icc (P (α + Real.pi)) (P α) := by
      rw [hPa, ← hPa2]
      exact ⟨hP_mono.monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ hθ hθ.1,
        hP_mono.monotoneOn hθ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2⟩
    rcases intermediate_value_Icc' (by linarith [Real.pi_pos]) hP_cont.continuousOn hmem with
      ⟨φ, hφ_mem, hφ_eq⟩
    refine ⟨φ, ⟨hφ_mem, hφ_eq⟩, fun φ' ⟨hφ'_mem, hφ'_eq⟩ => ?_⟩
    exact hP_anti.injOn hφ'_mem hφ_mem (hφ'_eq.trans hφ_eq.symm)
  -- Define `g0` on `[α, α + 2π]` mapping `[α, α + 2π]` strictly anti-monotonically onto `[α, α + 2π]`
  classical
  let g0 : ℝ → ℝ := fun θ =>
    if h1 : θ ∈ Set.Icc α (α + Real.pi) then
      Classical.choose (hpartner1 θ h1)
    else if h2 : θ ∈ Set.Icc (α + Real.pi) (α + 2 * Real.pi) then
      Classical.choose (hpartner2 θ h2)
    else
      α + Real.pi
  have hg0_spec1 : ∀ θ (h1 : θ ∈ Set.Icc α (α + Real.pi)),
      g0 θ ∈ Set.Icc (α + Real.pi) (α + 2 * Real.pi) ∧ P (g0 θ) = P θ := by
    intro θ h1
    simp only [g0, dite_eq_left h1]
    exact (Classical.choose_spec (hpartner1 θ h1)).1
  have hg0_spec2 : ∀ θ (h2 : θ ∈ Set.Icc (α + Real.pi) (α + 2 * Real.pi)),
      g0 θ ∈ Set.Icc α (α + Real.pi) ∧ P (g0 θ) = P θ := by
    intro θ h2
    by_cases h1 : θ ∈ Set.Icc α (α + Real.pi)
    · have hθeq : θ = α + Real.pi := le_antisymm h1.2 h2.1
      subst hθeq
      have hsp := hg0_spec1 (α + Real.pi) h1
      have huniq : g0 (α + Real.pi) = α + Real.pi :=
        hP_mono.injOn hsp.1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ hsp.2
      rw [huniq]
      exact ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩
    · simp only [g0, dite_eq_right h1, dite_eq_left h2]
      exact (Classical.choose_spec (hpartner2 θ h2)).1
  have hg0_at_a : g0 α = α + 2 * Real.pi := by
    have hsp := hg0_spec1 α ⟨le_rfl, by linarith [Real.pi_pos]⟩
    exact hP_mono.injOn hsp.1 ⟨by linarith [Real.pi_pos], le_rfl⟩ (hsp.2.trans (hP_per α).symm)
  have hg0_at_api : g0 (α + Real.pi) = α + Real.pi := by
    have hsp := hg0_spec1 (α + Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩
    exact hP_mono.injOn hsp.1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ hsp.2
  have hg0_at_a2pi : g0 (α + 2 * Real.pi) = α := by
    have hsp := hg0_spec2 (α + 2 * Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩
    exact hP_anti.injOn hsp.1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ (hsp.2.trans (hP_per α))
  have hg0_anti : StrictAntiOn g0 (Set.Icc α (α + 2 * Real.pi)) := by
    intro x hx y hy hxy
    by_cases hx1 : x ≤ α + Real.pi
    · by_cases hy1 : y ≤ α + Real.pi
      · have hsx := hg0_spec1 x ⟨hx.1, hx1⟩
        have hsy := hg0_spec1 y ⟨hy.1, hy1⟩
        have hPxy : P y < P x := hP_anti ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy
        rw [← hsx.2, ← hsy.2] at hPxy
        by_contra hle; push Not at hle
        exact not_lt_of_ge (hP_mono.monotoneOn hsx.1 hsy.1 hle) hPxy
      · push Not at hy1
        have hsx := hg0_spec1 x ⟨hx.1, hx1⟩
        have hsy := hg0_spec2 y ⟨le_of_lt hy1, hy.2⟩
        have hy_lt : g0 y < α + Real.pi := by
          refine lt_of_le_of_ne hsy.1.2 fun heq => ?_
          have hPeq : P y = P (α + Real.pi) := by rw [← hsy.2, heq]
          have := hP_mono.injOn ⟨le_of_lt hy1, hy.2⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩ hPeq
          linarith
        linarith [hsx.1.1]
    · push Not at hx1
      have hsx := hg0_spec2 x ⟨le_of_lt hx1, hx.2⟩
      have hsy := hg0_spec2 y ⟨by linarith, hy.2⟩
      have hPxy : P x < P y := hP_mono ⟨le_of_lt hx1, hx.2⟩ ⟨by linarith, hy.2⟩ hxy
      rw [← hsx.2, ← hsy.2] at hPxy
      by_contra hle; push Not at hle
      exact not_lt_of_ge (hP_anti.antitoneOn hsx.1 hsy.1 hle) hPxy
  have hg0_range : ∀ θ ∈ Set.Icc α (α + 2 * Real.pi), g0 θ ∈ Set.Icc α (α + 2 * Real.pi) := by
    intro θ hθ
    by_cases h1 : θ ≤ α + Real.pi
    · have hs := hg0_spec1 θ ⟨hθ.1, h1⟩
      exact ⟨by linarith [hs.1.1, Real.pi_pos], hs.1.2⟩
    · have hs := hg0_spec2 θ ⟨by linarith, hθ.2⟩
      exact ⟨hs.1.1, by linarith [hs.1.2, Real.pi_pos]⟩
  have hg0_inv : ∀ θ ∈ Set.Icc α (α + 2 * Real.pi), g0 (g0 θ) = θ := by
    intro θ hθ
    by_cases h1 : θ ≤ α + Real.pi
    · have hs1 := hg0_spec1 θ ⟨hθ.1, h1⟩
      have hs2 := hg0_spec2 (g0 θ) hs1.1
      exact hP_anti.injOn hs2.1 ⟨hθ.1, h1⟩ (hs2.2.trans hs1.2)
    · have hs1 := hg0_spec2 θ ⟨by linarith, hθ.2⟩
      have hs2 := hg0_spec1 (g0 θ) hs1.1
      exact hP_mono.injOn hs2.1 ⟨by linarith, hθ.2⟩ (hs2.2.trans hs1.2)
  have hg0_chord : ∀ θ ∈ Set.Icc α (α + 2 * Real.pi), ∀ (hθ : invGauss Γ θ ∈ Γ),
      (chordInvolution Γ (Projectivization.mk ℝ (tVec α) (tVec_ne_zero α))
        ⟨invGauss Γ θ, hθ⟩).1 = invGauss Γ (g0 θ) := by
    intro θ hθ hθ_mem
    have hPeq : P (g0 θ) = P θ := by
      by_cases h1 : θ ≤ α + Real.pi
      · exact (hg0_spec1 θ ⟨hθ.1, h1⟩).2
      · exact (hg0_spec2 θ ⟨by linarith, hθ.2⟩).2
    have hsub : invGauss Γ (g0 θ) - invGauss Γ θ ∈
        (Projectivization.mk ℝ (tVec α) (tVec_ne_zero α)).submodule := by
      rw [mem_tVec_submodule_iff, inner_sub_left]
      exact sub_eq_zero.mpr hPeq
    by_cases hfix : invGauss Γ (g0 θ) = invGauss Γ θ
    · -- Only possible at the tangency points `θ = α`, `α + π`, `α + 2π`
      have htang : IsTangencyPoint Γ (Projectivization.mk ℝ (tVec α) (tVec_ne_zero α))
          (invGauss Γ θ) := by
        by_cases h1 : θ ≤ α + Real.pi
        · have hs := hg0_spec1 θ ⟨hθ.1, h1⟩
          -- `θ ∈ [α, α + π]` and `g0 θ ∈ [α + π, α + 2π]` with same `invGauss`
          have hmod_eq : g0 θ = θ ∨ g0 θ = θ + 2 * Real.pi := by
            by_contra hneither
            push Not at hneither
            have hlt_2pi : g0 θ - θ < 2 * Real.pi := by
              have hle : g0 θ - θ ≤ 2 * Real.pi := by linarith [hs.1.2, hθ.1]
              exact lt_of_le_of_ne hle (fun h => hneither.2 (by linarith))
            have hpos : 0 < g0 θ - θ := by
              have hge : 0 ≤ g0 θ - θ := by linarith [hs.1.1, h1]
              exact lt_of_le_of_ne hge (fun h => hneither.1 (by linarith))
            -- Shift both into `[0, 2π)` to contradict `invGauss_injOn_Ico`
            have hmod : ∀ t, ∃ t' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ k : ℤ,
                t = t' + k * (2 * Real.pi) := fun t => by
              let k : ℤ := ⌊t / (2 * Real.pi)⌋
              refine ⟨t - k * (2 * Real.pi), ⟨?_, ?_⟩, k, by ring⟩
              · have := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi)))
                  (le_of_lt Real.two_pi_pos)
                rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
              · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi)))
                  Real.two_pi_pos
                rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
            rcases hmod θ with ⟨φ₁, hφ1, k₁, hk1⟩
            rcases hmod (g0 θ) with ⟨φ₂, hφ2, k₂, hk2⟩
            have hφ_eq : invGauss Γ φ₁ = invGauss Γ φ₂ := by
              have h1' := invGauss_periodic (Γ := Γ).int_mul k₁ φ₁
              have h2' := invGauss_periodic (Γ := Γ).int_mul k₂ φ₂
              rw [← hk1] at h1'; rw [← hk2] at h2'
              rw [← h1', ← h2', hfix]
            have hφ : φ₁ = φ₂ := invGauss_injOn_Ico hΓ hφ1 hφ2 hφ_eq
            have hd : g0 θ - θ = ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
              rw [hk2, hk1, hφ]; push_cast; ring
            have hk_pos : (0 : ℤ) < k₂ - k₁ := by
              by_contra hle; push Not at hle
              have : ((k₂ - k₁ : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
              nlinarith [Real.two_pi_pos]
            have hk_ge1 : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hk_pos
            nlinarith [Real.two_pi_pos]
          rcases hmod_eq with heq | heq
          · have hθ_pi : θ = α + Real.pi := le_antisymm h1 (by linarith [hs.1.1])
            rw [hθ_pi]; exact (isTangencyPoint_tVec_iff hΓ.1 α _).mpr (Or.inr rfl)
          · have hθ_a : θ = α := by linarith [hθ.1, hs.1.2]
            rw [hθ_a]; exact (isTangencyPoint_tVec_iff hΓ.1 α _).mpr (Or.inl rfl)
        · push Not at h1
          have hs := hg0_spec2 θ ⟨le_of_lt h1, hθ.2⟩
          have hmod_eq : θ = g0 θ + 2 * Real.pi := by
            by_contra hne
            have hlt_2pi : θ - g0 θ < 2 * Real.pi := by
              have hle : θ - g0 θ ≤ 2 * Real.pi := by linarith [hs.1.1, hθ.2]
              exact lt_of_le_of_ne hle (fun h => hne (by linarith))
            have hpos : 0 < θ - g0 θ := by linarith [hs.1.2]
            have hmod : ∀ t, ∃ t' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ k : ℤ,
                t = t' + k * (2 * Real.pi) := fun t => by
              let k : ℤ := ⌊t / (2 * Real.pi)⌋
              refine ⟨t - k * (2 * Real.pi), ⟨?_, ?_⟩, k, by ring⟩
              · have := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi)))
                  (le_of_lt Real.two_pi_pos)
                rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
              · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi)))
                  Real.two_pi_pos
                rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
            rcases hmod (g0 θ) with ⟨φ₁, hφ1, k₁, hk1⟩
            rcases hmod θ with ⟨φ₂, hφ2, k₂, hk2⟩
            have hφ_eq : invGauss Γ φ₁ = invGauss Γ φ₂ := by
              have h1' := invGauss_periodic (Γ := Γ).int_mul k₁ φ₁
              have h2' := invGauss_periodic (Γ := Γ).int_mul k₂ φ₂
              rw [← hk1] at h1'; rw [← hk2] at h2'
              rw [← h1', ← h2', hfix]
            have hφ : φ₁ = φ₂ := invGauss_injOn_Ico hΓ hφ1 hφ2 hφ_eq
            have hd : θ - g0 θ = ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
              rw [hk1, hk2, hφ]; push_cast; ring
            have hk_pos : (0 : ℤ) < k₂ - k₁ := by
              by_contra hle; push Not at hle
              have : ((k₂ - k₁ : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
              nlinarith [Real.two_pi_pos]
            have hk_ge1 : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hk_pos
            nlinarith [Real.two_pi_pos]
          have hθ_a2 : θ = α + 2 * Real.pi := by linarith [hθ.2, hs.1.1]
          rw [hθ_a2, invGauss_periodic]
          exact (isTangencyPoint_tVec_iff hΓ.1 α _).mpr (Or.inl rfl)
      have hfix_ch := (chordInvolution_fix_iff hΓ.1 _ ⟨invGauss Γ θ, hθ_mem⟩).mpr htang
      exact (congrArg Subtype.val hfix_ch).trans hfix.symm
    · have hspec := (chordInvolution_spec hΓ.1
        (Projectivization.mk ℝ (tVec α) (tVec_ne_zero α)) ⟨invGauss Γ θ, hθ_mem⟩).2.2
        ⟨invGauss Γ (g0 θ), invGauss_mem hΓ.1 _⟩ (fun h => hfix (congrArg Subtype.val h)) hsub
      exact congrArg Subtype.val hspec
  -- Extend `g0` to all of `ℝ` by `g(θ) = g0(θ - k*2π) - k*2π` where `k = ⌊(θ - α)/(2π)⌋`
  let kOf : ℝ → ℤ := fun θ => ⌊(θ - α) / (2 * Real.pi)⌋
  let rem : ℝ → ℝ := fun θ => θ - (kOf θ : ℝ) * (2 * Real.pi)
  have hrem_mem : ∀ θ, rem θ ∈ Set.Ico α (α + 2 * Real.pi) := fun θ => by
    constructor
    · have := mul_le_mul_of_nonneg_right (Int.floor_le ((θ - α) / (2 * Real.pi)))
        (le_of_lt Real.two_pi_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this
      simp only [rem, kOf]; linarith
    · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((θ - α) / (2 * Real.pi)))
        Real.two_pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this
      simp only [rem, kOf]; linarith
  let g : ℝ → ℝ := fun θ => g0 (rem θ) - (kOf θ : ℝ) * (2 * Real.pi)
  have hg_shift : ∀ θ, g (θ + 2 * Real.pi) = g θ - 2 * Real.pi := by
    intro θ
    have hk : kOf (θ + 2 * Real.pi) = kOf θ + 1 := by
      simp only [kOf]
      have h1 : (θ + 2 * Real.pi - α) / (2 * Real.pi) = (θ - α) / (2 * Real.pi) + 1 := by
        field_simp [ne_of_gt Real.two_pi_pos]; ring
      rw [h1, Int.floor_add_one]
    have hr : rem (θ + 2 * Real.pi) = rem θ := by
      simp only [rem, hk]; push_cast; ring
    simp only [g, hk, hr]; push_cast; ring
  have hg_on_Icc : ∀ θ ∈ Set.Icc α (α + 2 * Real.pi), g θ = g0 θ := by
    intro θ hθ
    by_cases hlt : θ < α + 2 * Real.pi
    · have hk0 : kOf θ = 0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by linarith [hθ.1])
        (le_of_lt Real.two_pi_pos), (div_lt_one Real.two_pi_pos).mpr (by linarith)⟩
      simp [g, rem, hk0]
    · have heq : θ = α + 2 * Real.pi := le_antisymm hθ.2 (by linarith)
      rw [heq, hg_shift α]
      have hk0 : kOf α = 0 := Int.floor_eq_zero_iff.mpr ⟨by simp, by simp⟩
      have hga : g α = g0 α := by simp [g, rem, hk0]
      rw [hga, hg0_at_a, hg0_at_a2pi]; ring
  have hg_anti : StrictAnti g := by
    intro x y hxy
    have hk_le : kOf x ≤ kOf y := Int.floor_mono (div_le_div_of_nonneg_right (by linarith)
      (le_of_lt Real.two_pi_pos))
    by_cases hkeq : kOf x = kOf y
    · have hrx_lt : rem x < rem y := by simp only [rem, hkeq]; linarith
      have hx_mem : rem x ∈ Set.Icc α (α + 2 * Real.pi) := Set.Ico_subset_Icc_self (hrem_mem x)
      have hy_mem : rem y ∈ Set.Icc α (α + 2 * Real.pi) := Set.Ico_subset_Icc_self (hrem_mem y)
      have := hg0_anti hx_mem hy_mem hrx_lt
      simp only [g, hkeq]; linarith
    · have hk_lt : kOf x + 1 ≤ kOf y := by omega
      have hrx_mem := hrem_mem x
      have hry_mem := hrem_mem y
      have hg0x_gt : α < g0 (rem x) := by
        have hlt := hg0_anti (Set.Ico_subset_Icc_self hrx_mem)
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hrx_mem.2
        rwa [hg0_at_a2pi] at hlt
      have hg0y_le : g0 (rem y) ≤ α + 2 * Real.pi :=
        (hg0_range (rem y) (Set.Ico_subset_Icc_self hry_mem)).2
      have hk_real : (kOf x : ℝ) + 1 ≤ (kOf y : ℝ) := by exact_mod_cast hk_lt
      simp only [g]
      nlinarith [Real.two_pi_pos]
  have hg_surj : Function.Surjective g := by
    intro z
    -- Find `m : ℤ` so `z + m * 2π ∈ [α, α + 2π]`
    let m : ℤ := -⌊(z - α) / (2 * Real.pi)⌋
    have hz_mem : z + (m : ℝ) * (2 * Real.pi) ∈ Set.Icc α (α + 2 * Real.pi) := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((z - α) / (2 * Real.pi)))
        (le_of_lt Real.two_pi_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((z - α) / (2 * Real.pi)))
        Real.two_pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h2
      simp only [m]; push_cast; constructor <;> linarith
    let θ0 := g0 (z + (m : ℝ) * (2 * Real.pi))
    have hθ0_mem : θ0 ∈ Set.Icc α (α + 2 * Real.pi) := hg0_range _ hz_mem
    refine ⟨θ0 + (m : ℝ) * (2 * Real.pi), ?_⟩
    have hshift_int : ∀ (k : ℤ) (t : ℝ), g (t + (k : ℝ) * (2 * Real.pi)) =
        g t - (k : ℝ) * (2 * Real.pi) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro t; simp
      | succ n ih =>
        intro t
        have h1 : t + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
            (t + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [h1, hg_shift, ih]; push_cast; ring
      | pred n ih =>
        intro t
        have h1 : g ((t + ((-n : ℤ) - 1 : ℤ) * (2 * Real.pi)) + 2 * Real.pi) =
            g (t + ((-n : ℤ) - 1 : ℤ) * (2 * Real.pi)) - 2 * Real.pi := hg_shift _
        have h2 : (t + ((-n : ℤ) - 1 : ℤ) * (2 * Real.pi)) + 2 * Real.pi =
            t + (-n : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [h2, ih] at h1
        push_cast at h1 ⊢; linarith
    rw [hshift_int m θ0, hg_on_Icc θ0 hθ0_mem, hg0_inv _ hz_mem]
    ring
  -- A strictly anti-monotone surjective map `ℝ → ℝ` is automatically continuous!
  have hg_cont : Continuous g := by
    have hmono_neg : StrictMono (fun θ => -g θ) := fun x y hxy => neg_lt_neg (hg_anti hxy)
    have hsurj_neg : Function.Surjective (fun θ => -g θ) := fun y => by
      rcases hg_surj (-y) with ⟨x, hx⟩; exact ⟨x, by dsimp only; rw [hx, neg_neg]⟩
    let he : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun θ => -g θ) hmono_neg hsurj_neg
    have hcont_neg : Continuous (fun θ => -g θ) := he.continuous
    have hcont_g : Continuous (fun θ => -(-g θ)) := hcont_neg.neg
    simpa only [neg_neg] using hcont_g
  have hg_chord : ∀ θ (hθ : invGauss Γ θ ∈ Γ),
      (chordInvolution Γ (Projectivization.mk ℝ (tVec α) (tVec_ne_zero α))
        ⟨invGauss Γ θ, hθ⟩).1 = invGauss Γ (g θ) := by
    intro θ hθ
    have hr_mem : rem θ ∈ Set.Icc α (α + 2 * Real.pi) := Set.Ico_subset_Icc_self (hrem_mem θ)
    have hinv_rem : invGauss Γ (rem θ) = invGauss Γ θ := by
      have h1 := invGauss_periodic (Γ := Γ).int_mul (kOf θ) (rem θ)
      have h2 : rem θ + (kOf θ : ℝ) * (2 * Real.pi) = θ := by simp [rem]
      rw [h2] at h1
      exact h1.symm
    have hinv_g : invGauss Γ (g θ) = invGauss Γ (g0 (rem θ)) := by
      have h1 := invGauss_periodic (Γ := Γ).int_mul (-kOf θ) (g0 (rem θ))
      have h2 : g0 (rem θ) + ((-kOf θ : ℤ) : ℝ) * (2 * Real.pi) = g θ := by
        simp [g]; ring
      rwa [h2] at h1
    have hsub_eq : (⟨invGauss Γ θ, hθ⟩ : Γ) = ⟨invGauss Γ (rem θ), invGauss_mem hΓ.1 _⟩ :=
      Subtype.ext hinv_rem.symm
    rw [hsub_eq, hg0_chord (rem θ) hr_mem (invGauss_mem hΓ.1 _), ← hinv_g]
  exact ⟨g, hg_cont, hg_anti, hg_shift, hg_chord⟩

/-- **Coverage C01 (Abstract & Section 1):** `f_u` is an involution fixing exactly the two
`u`-tangency points, and `F_{u,v}` is an orientation-preserving circle homeomorphism. -/
theorem claim_fu_involution_and_Fuv_homeo_proved {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (u v : RP1) :
    (chordInvolution Γ u ∘ chordInvolution Γ u = id) ∧
    (∀ p : Γ, chordInvolution Γ u p = p ↔ IsTangencyPoint Γ u p.1) ∧
    (∃ A B : Plane, A ≠ B ∧ ∀ p : Plane, IsTangencyPoint Γ u p ↔ p = A ∨ p = B) ∧
    IsOrientationPreservingCircleHomeo Γ (chordMap Γ u v) := by
  refine ⟨chordInvolution_involutive hΓ.1 u, chordInvolution_fix_iff hΓ.1 u,
    exists_two_tangencyPoints hΓ.1 u, ?_⟩
  let eu := chordInvolutionHomeo hΓ.1 u
  let ev := chordInvolutionHomeo hΓ.1 v
  let e : Γ ≃ₜ Γ := ev.trans eu
  have he_eq : (e : Γ → Γ) = chordMap Γ u v := rfl
  rcases exists_chordInvolution_lift hΓ u with ⟨gu, hgu_cont, hgu_anti, hgu_shift, hgu_eq⟩
  rcases exists_chordInvolution_lift hΓ v with ⟨gv, hgv_cont, hgv_anti, hgv_shift, hgv_eq⟩
  refine ⟨e, he_eq, 2 * Real.pi, invGauss Γ, gu ∘ gv,
    Real.two_pi_pos, invGauss_periodic, continuous_invGauss hΓ.1,
    invGauss_range hΓ.1, invGauss_injOn_Ico hΓ,
    hgu_cont.comp hgv_cont, hgu_anti.comp hgv_anti, ?_, ?_⟩
  · intro θ
    change gu (gv (θ + 2 * Real.pi)) = gu (gv θ) + 2 * Real.pi
    rw [hgv_shift θ]
    have h := hgu_shift (gv θ - 2 * Real.pi)
    have h1 : gv θ - 2 * Real.pi + 2 * Real.pi = gv θ := by ring
    rw [h1] at h
    linarith
  · intro θ hθ
    change (chordInvolution Γ u (chordInvolution Γ v ⟨invGauss Γ θ, hθ⟩)).1 =
      invGauss Γ (gu (gv θ))
    have hv_pt : chordInvolution Γ v ⟨invGauss Γ θ, hθ⟩ =
        ⟨invGauss Γ (gv θ), invGauss_mem hΓ.1 (gv θ)⟩ :=
      Subtype.ext (hgv_eq θ hθ)
    rw [hv_pt]
    exact hgu_eq (gv θ) (invGauss_mem hΓ.1 (gv θ))

end GKT.Proofs
