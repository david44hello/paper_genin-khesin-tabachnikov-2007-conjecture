/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Proofs.RadonAndX3
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Affine Covariance (Lemma 5.1) and Global Conservation Law (Proposition 5.2)

Proves:
- Lemma 5.1 (`lem_5_1_proved`): `GL_+(2, ℝ)`-covariance of `dτ`, `q`, and `f`.
- Proposition 5.2 (`prop_5_2_of_local_invariants`): global conservation law
  `C(θ) := 3 q q̈ - q̇² + 288 f_min / (1 - q²) = K₀`, parametrized on Lemmas 3.1 and 3.3.
-/

open scoped ContDiff RealInnerProductSpace Topology

namespace GKT.Proofs

/-! ## Section 1: Planar Linear Algebra (`det2` and Inverse Transpose) -/

/-- `det2 (A u) (A v) = det A * det2 u v` for every linear endomorphism `A` of `Plane`. -/
lemma det2_linearMap_apply (A : Plane →ₗ[ℝ] Plane) (u v : Plane) :
    det2 (A u) (A v) = LinearMap.det A * det2 u v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = mkPlane 1 0 := by
    apply plane_ext_iff.mpr; simp [b, mkPlane]
  have hb1 : b 1 = mkPlane 0 1 := by
    apply plane_ext_iff.mpr; simp [b, mkPlane]
  have hdet_eq : LinearMap.det A = det2 (A (mkPlane 1 0)) (A (mkPlane 0 1)) := by
    rw [← LinearMap.det_toMatrix b A, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, hb0, hb1, det2]
    change (A (mkPlane 1 0)) 0 * (A (mkPlane 0 1)) 1 -
        (A (mkPlane 0 1)) 0 * (A (mkPlane 1 0)) 1 =
      (A (mkPlane 1 0)) 0 * (A (mkPlane 0 1)) 1 -
        (A (mkPlane 1 0)) 1 * (A (mkPlane 0 1)) 0
    ring
  have hu : u = u 0 • mkPlane 1 0 + u 1 • mkPlane 0 1 := by
    apply plane_ext_iff.mpr; simp [mkPlane]
  have hv : v = v 0 • mkPlane 1 0 + v 1 • mkPlane 0 1 := by
    apply plane_ext_iff.mpr; simp [mkPlane]
  rw [hdet_eq]
  conv_lhs => rw [hu, hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    det2_add_left, det2_add_right, det2_add_right,
    det2_smul_left, det2_smul_left, det2_smul_left, det2_smul_left,
    det2_smul_right, det2_smul_right, det2_smul_right, det2_smul_right,
    det2_self, det2_self, det2_antisymm (A (mkPlane 0 1)) (A (mkPlane 1 0))]
  unfold det2
  ring

/-- Explicit inverse-transpose linear map `M⁻ᵀ : Plane →ₗ[ℝ] Plane` for `M : Plane ≃ₗ[ℝ] Plane`. -/
noncomputable def invTranspose (M : Plane ≃ₗ[ℝ] Plane) : Plane →ₗ[ℝ] Plane where
  toFun v := mkPlane ⟪M.symm (mkPlane 1 0), v⟫ ⟪M.symm (mkPlane 0 1), v⟫
  map_add' u v := by
    apply plane_ext_iff.mpr
    simp [mkPlane, inner_add_right]
  map_smul' c v := by
    apply plane_ext_iff.mpr
    simp [mkPlane, inner_smul_right]

lemma inner_map_invTranspose (M : Plane ≃ₗ[ℝ] Plane) (x v : Plane) :
    ⟪M x, invTranspose M v⟫ = ⟪x, v⟫ := by
  have hy : M x = (M x 0) • mkPlane 1 0 + (M x 1) • mkPlane 0 1 := by
    apply plane_ext_iff.mpr; simp [mkPlane]
  have h1 : ⟪M x, invTranspose M v⟫ =
      (M x 0) * ⟪M.symm (mkPlane 1 0), v⟫ + (M x 1) * ⟪M.symm (mkPlane 0 1), v⟫ := by
    rw [inner_plane_eq]; simp [invTranspose, mkPlane]
  rw [h1]
  have h2 : M.symm (M x) = (M x 0) • M.symm (mkPlane 1 0) + (M x 1) • M.symm (mkPlane 0 1) := by
    conv_lhs => rw [hy]
    rw [map_add, map_smul, map_smul]
  rw [M.symm_apply_apply] at h2
  conv_rhs => rw [h2]
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]

lemma invTranspose_injective (M : Plane ≃ₗ[ℝ] Plane) : Function.Injective (invTranspose M) := by
  intro u v huv
  have h : ∀ x, ⟪x, u - v⟫ = 0 := fun x => by
    rw [inner_sub_right, ← inner_map_invTranspose M x u, ← inner_map_invTranspose M x v, huv, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (h (u - v)))

lemma invTranspose_ne_zero (M : Plane ≃ₗ[ℝ] Plane) {v : Plane} (hv : v ≠ 0) :
    invTranspose M v ≠ 0 := by
  intro h0
  exact hv (invTranspose_injective M (h0.trans (map_zero (invTranspose M)).symm))

lemma det2_invTranspose (M : Plane ≃ₗ[ℝ] Plane) (u v : Plane) :
    det2 (invTranspose M u) (invTranspose M v) = (LinearMap.det M.toLinearMap)⁻¹ * det2 u v := by
  have hd_ne : LinearMap.det M.toLinearMap ≠ 0 := by
    intro h0
    have h1 := det2_linearMap_apply M.toLinearMap (M.symm (mkPlane 1 0)) (M.symm (mkPlane 0 1))
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, h0, zero_mul] at h1
    have : det2 (mkPlane 1 0) (mkPlane 0 1) = 1 := by unfold det2; simp [mkPlane]
    linarith
  have hdet_symm : LinearMap.det M.symm.toLinearMap = (LinearMap.det M.toLinearMap)⁻¹ := by
    have hmul : LinearMap.det M.toLinearMap * LinearMap.det M.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : M.toLinearMap.comp M.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [hcomp, LinearMap.det_id]
    exact eq_inv_of_mul_eq_one_right hmul
  have hdet_it : LinearMap.det (invTranspose M) = LinearMap.det M.symm.toLinearMap := by
    have h1 := det2_linearMap_apply (invTranspose M) (mkPlane 1 0) (mkPlane 0 1)
    have h2 := det2_linearMap_apply M.symm.toLinearMap (mkPlane 1 0) (mkPlane 0 1)
    have hunit : det2 (mkPlane 1 0) (mkPlane 0 1) = 1 := by unfold det2; simp [mkPlane]
    rw [hunit, mul_one] at h1 h2
    rw [← h1, ← h2]
    unfold det2 invTranspose
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mkPlane, inner_plane_eq,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, LinearEquiv.coe_toLinearMap]
    ring
  rw [det2_linearMap_apply (invTranspose M) u v, hdet_it, hdet_symm]

lemma map_rot90_eq_det_smul_rot90_invTranspose (M : Plane ≃ₗ[ℝ] Plane) (u : Plane) :
    M (rot90 u) = LinearMap.det M.toLinearMap • rot90 (invTranspose M u) := by
  have hd_ne : LinearMap.det M.toLinearMap ≠ 0 := by
    intro h0
    have h1 := det2_linearMap_apply M.toLinearMap (M.symm (mkPlane 1 0)) (M.symm (mkPlane 0 1))
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, h0, zero_mul] at h1
    have : det2 (mkPlane 1 0) (mkPlane 0 1) = 1 := by unfold det2; simp [mkPlane]
    linarith
  have hall : ∀ y : Plane,
      ⟪M (rot90 u) - LinearMap.det M.toLinearMap • rot90 (invTranspose M u), invTranspose M y⟫ = 0 := by
    intro y
    rw [inner_sub_left, inner_map_invTranspose, inner_smul_left, conj_trivial,
      ← det2_eq_inner_rot90, ← det2_eq_inner_rot90, det2_invTranspose,
      ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul, sub_self]
  have hsurj : Function.Surjective (invTranspose M) :=
    LinearMap.injective_iff_surjective.mp (invTranspose_injective M)
  set w := M (rot90 u) - LinearMap.det M.toLinearMap • rot90 (invTranspose M u)
  rcases hsurj w with ⟨y, hy⟩
  have h0 : ⟪w, w⟫ = 0 := by
    calc ⟪w, w⟫ = ⟪w, invTranspose M y⟫ := by rw [hy]
      _ = 0 := hall y
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

lemma invTranspose_eVec_eq_smul (M : Plane ≃ₗ[ℝ] Plane) {φ ψ μ : ℝ} (hμ : 0 < μ)
    (h : ∀ x : Plane, ⟪x, eVec φ⟫ = μ * ⟪M x, eVec ψ⟫) :
    invTranspose M (eVec φ) = μ • eVec ψ ∧ μ = ‖invTranspose M (eVec φ)‖ := by
  have heq : invTranspose M (eVec φ) = μ • eVec ψ := by
    have hall : ∀ y : Plane, ⟪y, invTranspose M (eVec φ) - μ • eVec ψ⟫ = 0 := by
      intro y
      rw [inner_sub_right, inner_smul_right]
      have hx := h (M.symm y)
      rw [M.apply_symm_apply, ← inner_map_invTranspose M (M.symm y) (eVec φ),
        M.apply_symm_apply] at hx
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  refine ⟨heq, ?_⟩
  rw [heq, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs, abs_of_pos hμ]

/-! ## Section 2: Lemma 5.1 (`GL_+(2, ℝ)`-Covariance) -/

/-- Support-function derivative formula `deriv (invGauss Γ) θ = radiusCurv Γ θ • tVec θ`
requiring only `IsOval Γ` and `ContDiff ℝ 2 (supportFn Γ)`. -/
lemma hasDerivAt_invGauss_of_contDiff_supportFn {Γ : Set Plane} (hΓ : IsOval Γ)
    (hcd : ContDiff ℝ 2 (supportFn Γ)) (θ : ℝ) :
    HasDerivAt (invGauss Γ) (radiusCurv Γ θ • tVec θ) θ := by
  have heq : invGauss Γ = fun φ => supportFn Γ φ • eVec φ + deriv (supportFn Γ) φ • tVec φ :=
    funext (invGauss_eq_support_decomp hΓ)
  rw [heq]
  have hd0 : HasDerivAt (supportFn Γ) (deriv (supportFn Γ) θ) θ :=
    (hcd.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hd1_cd : ContDiff ℝ 1 (deriv (supportFn Γ)) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hd1 : HasDerivAt (deriv (supportFn Γ)) (deriv (deriv (supportFn Γ)) θ) θ :=
    (hd1_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h1 := hd0.smul (hasDerivAt_eVec θ)
  have h2 := hd1.smul (hasDerivAt_tVec θ)
  have hsum : HasDerivAt (fun φ => supportFn Γ φ • eVec φ + deriv (supportFn Γ) φ • tVec φ) _ θ :=
    h1.add h2
  convert hsum using 1
  unfold radiusCurv
  module

/-- Core pointwise transformation under `M ∈ GL_+(2, ℝ)` for `supportFn`, `invGauss`, `widthFn`,
`halfWidth`, and `radiusCurv`. -/
lemma linear_image_geometry {Γ : Set Plane} (hOval : IsOval Γ)
    (hcd : ContDiff ℝ 2 (supportFn Γ))
    (M : Plane ≃ₗ[ℝ] Plane) (hdet : 0 < LinearMap.det M.toLinearMap) :
    IsOval (M '' Γ) ∧
    (∀ φ, 0 < ‖invTranspose M (eVec φ)‖) ∧
    (∀ φ, ‖invTranspose M (eVec (φ + Real.pi))‖ = ‖invTranspose M (eVec φ)‖) ∧
    (∀ φ ψ, invTranspose M (eVec φ) = ‖invTranspose M (eVec φ)‖ • eVec ψ →
      supportFn (M '' Γ) ψ = supportFn Γ φ / ‖invTranspose M (eVec φ)‖ ∧
      invGauss (M '' Γ) ψ = M (invGauss Γ φ) ∧
      widthFn (M '' Γ) ψ = widthFn Γ φ / ‖invTranspose M (eVec φ)‖ ∧
      halfWidth (M '' Γ) ψ = halfWidth Γ φ / ‖invTranspose M (eVec φ)‖ ∧
      radiusCurv (M '' Γ) ψ =
        (LinearMap.det M.toLinearMap) ^ 2 * ‖invTranspose M (eVec φ)‖ ^ 3 * radiusCurv Γ φ) := by
  set Γ' : Set Plane := M '' Γ
  set d : ℝ := LinearMap.det M.toLinearMap
  let μ : ℝ → ℝ := fun φ => ‖invTranspose M (eVec φ)‖
  have hOval' : IsOval Γ' := isOval_affine_image hOval M.toAffineEquiv
  have hμ_pos : ∀ φ, 0 < μ φ := fun φ =>
    norm_pos_iff.mpr (invTranspose_ne_zero M (eVec_ne_zero φ))
  have hμ_pi : ∀ φ, μ (φ + Real.pi) = μ φ := fun φ => by
    simp only [μ, eVec_add_pi, map_neg, norm_neg]
  have hsupp_invG : ∀ φ ψ, invTranspose M (eVec φ) = μ φ • eVec ψ →
      supportFn Γ' ψ = supportFn Γ φ / μ φ ∧ invGauss Γ' ψ = M (invGauss Γ φ) := by
    intro φ ψ hξ
    have hμne : μ φ ≠ 0 := ne_of_gt (hμ_pos φ)
    have hinner : ∀ x : Plane, ⟪M x, eVec ψ⟫ = (μ φ)⁻¹ * ⟪x, eVec φ⟫ := by
      intro x
      have h1 := inner_map_invTranspose M x (eVec φ)
      rw [hξ, inner_smul_right] at h1
      field_simp [hμne] at h1 ⊢
      linarith
    have hmem' : M (invGauss Γ φ) ∈ Γ' := ⟨invGauss Γ φ, invGauss_mem hOval φ, rfl⟩
    have hle : ∀ q ∈ Γ', ⟪q, eVec ψ⟫ ≤ (μ φ)⁻¹ * supportFn Γ φ := by
      rintro q ⟨x, hx, rfl⟩
      rw [hinner x]
      exact mul_le_mul_of_nonneg_left (inner_le_supportFn hOval hx φ) (inv_nonneg.mpr (le_of_lt (hμ_pos φ)))
    have hval : ⟪M (invGauss Γ φ), eVec ψ⟫ = (μ φ)⁻¹ * supportFn Γ φ := by
      rw [hinner, ← supportFn_eq_inner hOval φ]
    have hsupp' : supportFn Γ' ψ = supportFn Γ φ / μ φ := by
      change sSup ((fun p : Plane => ⟪p, eVec ψ⟫) '' Γ') = supportFn Γ φ / μ φ
      rw [div_eq_inv_mul]
      apply le_antisymm
      · apply csSup_le (Set.Nonempty.image _ ⟨M (invGauss Γ φ), hmem'⟩)
        rintro _ ⟨q, hq, rfl⟩
        exact hle q hq
      · rw [← hval]
        apply le_csSup
        · exact ⟨(μ φ)⁻¹ * supportFn Γ φ, by rintro _ ⟨q, hq, rfl⟩; exact hle q hq⟩
        · exact ⟨M (invGauss Γ φ), hmem', rfl⟩
    have hinvG' : invGauss Γ' ψ = M (invGauss Γ φ) := by
      symm
      apply eq_invGauss_of_inner_eq hOval' hmem'
      rw [hsupp', div_eq_inv_mul, hval]
    exact ⟨hsupp', hinvG'⟩
  refine ⟨hOval', hμ_pos, hμ_pi, fun φ ψ hξ => ?_⟩
  have h1 := hsupp_invG φ ψ hξ
  have hξ_pi : invTranspose M (eVec (φ + Real.pi)) = μ (φ + Real.pi) • eVec (ψ + Real.pi) := by
    rw [eVec_add_pi, map_neg, hξ, hμ_pi, eVec_add_pi, smul_neg]
  have h1_pi := hsupp_invG (φ + Real.pi) (ψ + Real.pi) hξ_pi
  have hw' : widthFn Γ' ψ = widthFn Γ φ / μ φ := by
    unfold widthFn
    rw [h1.1, h1_pi.1, hμ_pi, add_div]
  have hhw' : halfWidth Γ' ψ = halfWidth Γ φ / μ φ := by
    unfold halfWidth; rw [hw']; ring
  -- Local `C^2` angle lift `θcan` near `φ` via `arcsin` to differentiate `invGauss Γ'` at `ψ`
  let ξ : ℝ → Plane := fun t => (μ t)⁻¹ • invTranspose M (eVec t)
  have hL_cd : ContDiff ℝ 2 (fun t => invTranspose M (eVec t)) := by
    have he_cd : ContDiff ℝ 2 eVec := by
      have hcomb : eVec = fun t => Real.cos t • mkPlane 1 0 + Real.sin t • mkPlane 0 1 := by
        ext t i; fin_cases i <;> simp [eVec, mkPlane]
      rw [hcomb]
      exact ((Real.contDiff_cos.of_le le_top).smul contDiff_const).add
        ((Real.contDiff_sin.of_le le_top).smul contDiff_const)
    exact (invTranspose M).toContinuousLinearMap.contDiff.comp he_cd
  have hμ_cd : ContDiff ℝ 2 μ := by
    have heq : μ = fun t => Real.sqrt ⟪invTranspose M (eVec t), invTranspose M (eVec t)⟫ := by
      ext t; simp [μ, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact (hL_cd.inner ℝ hL_cd).sqrt fun t => by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (ne_of_gt (hμ_pos t))
  have hξ_cd : ContDiff ℝ 2 ξ := (hμ_cd.inv (fun t => ne_of_gt (hμ_pos t))).smul hL_cd
  have hξ_norm : ∀ t, ‖ξ t‖ = 1 := fun t => by
    simp only [ξ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hμ_pos t)]
    exact inv_mul_cancel₀ (ne_of_gt (hμ_pos t))
  have hξ_at : ξ φ = eVec ψ := by
    calc ξ φ = (μ φ)⁻¹ • invTranspose M (eVec φ) := rfl
      _ = (μ φ)⁻¹ • (μ φ • eVec ψ) := by rw [hξ]
      _ = eVec ψ := inv_smul_smul₀ (ne_of_gt (hμ_pos φ)) _
  let θcan : ℝ → ℝ := fun t => ψ + Real.arcsin ⟪ξ t, tVec ψ⟫
  have hθcan0 : θcan φ = ψ := by
    simp [θcan, hξ_at, eVec_inner_tVec]
  have hθcan_eVec : ∀ᶠ t in 𝓝 φ, eVec (θcan t) = ξ t := by
    have hcont : ContinuousAt (fun t => ⟪ξ t, eVec ψ⟫) φ :=
      (hξ_cd.continuous.inner continuous_const).continuousAt
    have hpos0 : 0 < ⟪ξ φ, eVec ψ⟫ := by rw [hξ_at, eVec_inner_self]; norm_num
    filter_upwards [hcont.eventually (Ioi_mem_nhds hpos0)] with t ht
    set a := ⟪ξ t, eVec ψ⟫
    set b := ⟪ξ t, tVec ψ⟫
    have hpyth : a ^ 2 + b ^ 2 = 1 := by
      have hdecomp : ξ t = a • eVec ψ + b • tVec ψ := plane_decomp (ξ t) ψ
      have h1 : (1 : ℝ) = ⟪ξ t, ξ t⟫ := by rw [real_inner_self_eq_norm_sq, hξ_norm t]; norm_num
      rw [h1]
      conv_rhs => rw [hdecomp]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        eVec_inner_self, tVec_inner_self, eVec_inner_tVec, tVec_inner_eVec]
      simp only [conj_trivial]; ring
    have hb_le : |b| ≤ 1 := by
      have : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
    have hsin : Real.sin (Real.arcsin b) = b := Real.sin_arcsin (abs_le.mp hb_le).1 (abs_le.mp hb_le).2
    have hcos : Real.cos (Real.arcsin b) = a := by
      rw [Real.cos_arcsin]
      have hsub : 1 - b ^ 2 = a ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq (le_of_lt ht)]
    change eVec (ψ + Real.arcsin b) = ξ t
    rw [eVec_add, hcos, hsin]
    exact (plane_decomp (ξ t) ψ).symm
  have hθcan_cd : ContDiffAt ℝ 2 θcan φ := by
    have hg_cd : ContDiffAt ℝ 2 (fun t => ⟪ξ t, tVec ψ⟫) φ :=
      hξ_cd.contDiffAt.inner ℝ contDiffAt_const
    have h0 : ⟪ξ φ, tVec ψ⟫ = 0 := by rw [hξ_at, eVec_inner_tVec]
    have harc : ContDiffAt ℝ 2 Real.arcsin ⟪ξ φ, tVec ψ⟫ := by
      rw [h0]; exact contDiffAt_arcsin_zero
    exact contDiffAt_const.add (ContDiffAt.comp (g := Real.arcsin) φ harc hg_cd)
  have hθcan_deriv : HasDerivAt θcan (d⁻¹ / (μ φ) ^ 2) φ := by
    have hd_lhs : HasDerivAt (fun t => eVec (θcan t)) (deriv θcan φ • tVec ψ) φ := by
      have h1 := (hasDerivAt_eVec (θcan φ)).scomp φ
        ((hθcan_cd.differentiableAt (by norm_num)).hasDerivAt)
      rwa [hθcan0] at h1
    have hd_ξ : HasDerivAt ξ ((μ φ)⁻¹ • invTranspose M (tVec φ) +
        deriv (fun t => (μ t)⁻¹) φ • invTranspose M (eVec φ)) φ := by
      have hL_d : HasDerivAt (fun t => invTranspose M (eVec t)) (invTranspose M (tVec φ)) φ :=
        (invTranspose M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_eVec φ)
      have hμ_inv_d : DifferentiableAt ℝ (fun t => (μ t)⁻¹) φ :=
        ((hμ_cd.inv (fun t => ne_of_gt (hμ_pos t))).differentiable (by norm_num)).differentiableAt
      exact hμ_inv_d.hasDerivAt.smul hL_d
    have hsame_v := (hd_lhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm hθcan_eVec)).unique hd_ξ
    have hdet_eq := congrArg (fun w => det2 (eVec ψ) w) hsame_v
    rw [det2_smul_right, det2_eVec_tVec, mul_one, det2_add_right, det2_smul_right, det2_smul_right] at hdet_eq
    have hev_repr : eVec ψ = (μ φ)⁻¹ • invTranspose M (eVec φ) := hξ_at.symm
    rw [hev_repr, det2_smul_left, det2_smul_left, det2_self, mul_zero, mul_zero, add_zero,
      det2_invTranspose, det2_eVec_tVec, mul_one] at hdet_eq
    have hval : deriv θcan φ = d⁻¹ / (μ φ) ^ 2 := by rw [hdet_eq]; ring
    have hd := (hθcan_cd.differentiableAt (by norm_num)).hasDerivAt
    rwa [hval] at hd
  have hd_pos : 0 < d⁻¹ / (μ φ) ^ 2 := div_pos (inv_pos.mpr hdet) (pow_pos (hμ_pos φ) 2)
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (d⁻¹ / (μ φ) ^ 2) (ne_of_gt hd_pos))
  have hfd : HasFDerivAt θcan (f' : ℝ →L[ℝ] ℝ) φ := by
    convert hθcan_deriv.hasFDerivAt using 1
    ext; simp [f', ContinuousLinearEquiv.unitsEquivAut]
  have h2ne0 : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let ph := hθcan_cd.toOpenPartialHomeomorph θcan hfd h2ne0
  let φinv : ℝ → ℝ := hθcan_cd.localInverse hfd h2ne0
  have hφinv_cd : ContDiffAt ℝ 2 φinv ψ := by
    rw [← hθcan0]; exact hθcan_cd.to_localInverse hfd h2ne0
  have hφinv0 : φinv ψ = φ := by
    rw [← hθcan0]; exact ph.left_inv (hθcan_cd.mem_toOpenPartialHomeomorph_source hfd h2ne0)
  have hφinv_right : ∀ᶠ y in 𝓝 ψ, θcan (φinv y) = y := by
    have hmem : ψ ∈ ph.target := by
      rw [← hθcan0]; exact hθcan_cd.image_mem_toOpenPartialHomeomorph_target hfd h2ne0
    filter_upwards [ph.open_target.mem_nhds hmem] with y hy
    exact ph.right_inv hy
  have hφinv_deriv : HasDerivAt φinv (d * (μ φ) ^ 2) ψ := by
    have h1 := HasDerivAt.of_local_left_inverse hφinv_cd.continuousAt
      (by rw [hφinv0]; exact hθcan_deriv) (ne_of_gt hd_pos) hφinv_right
    have hinv : (d⁻¹ / (μ φ) ^ 2)⁻¹ = d * (μ φ) ^ 2 := by field_simp [ne_of_gt hdet, ne_of_gt (hμ_pos φ)]
    rwa [hinv] at h1
  have hinvG'_ev : invGauss Γ' =ᶠ[𝓝 ψ] fun y => M (invGauss Γ (φinv y)) := by
    have hcont : ContinuousAt φinv ψ := hφinv_cd.continuousAt
    have hev1 : ∀ᶠ y in 𝓝 ψ, eVec (θcan (φinv y)) = ξ (φinv y) := by
      have : { t | eVec (θcan t) = ξ t } ∈ 𝓝 (φinv ψ) := by rw [hφinv0]; exact hθcan_eVec
      exact hcont.eventually this
    filter_upwards [hφinv_right, hev1] with y hy1 hy2
    rw [hy1] at hy2
    have hξy : invTranspose M (eVec (φinv y)) = μ (φinv y) • eVec y := by
      simp only [ξ] at hy2
      rw [hy2, smul_inv_smul₀ (ne_of_gt (hμ_pos (φinv y)))]
    exact (hsupp_invG (φinv y) y hξy).2
  have hinvG'_deriv : HasDerivAt (invGauss Γ') ((d ^ 2 * (μ φ) ^ 3 * radiusCurv Γ φ) • tVec ψ) ψ := by
    have hd_inner := hasDerivAt_invGauss_of_contDiff_supportFn hOval hcd φ
    have hd_M : HasDerivAt (fun t => M (invGauss Γ t)) (M (radiusCurv Γ φ • tVec φ)) φ :=
      M.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ hd_inner
    have hd_M' : HasDerivAt (fun t => M (invGauss Γ t)) (M (radiusCurv Γ φ • tVec φ)) (φinv ψ) := by
      rw [hφinv0]; exact hd_M
    have hd_comp : HasDerivAt (fun y => M (invGauss Γ (φinv y)))
        ((d * (μ φ) ^ 2) • M (radiusCurv Γ φ • tVec φ)) ψ :=
      hd_M'.scomp ψ hφinv_deriv
    have hMt : M (tVec φ) = (d * μ φ) • tVec ψ := by
      rw [← rot90_eVec φ, map_rot90_eq_det_smul_rot90_invTranspose, hξ]
      have hrot_smul : rot90 (μ φ • eVec ψ) = μ φ • rot90 (eVec ψ) := by
        apply plane_ext_iff.mpr; simp [rot90, mkPlane]
      rw [hrot_smul, rot90_eVec, smul_smul]
    have hvec : (d * (μ φ) ^ 2) • M (radiusCurv Γ φ • tVec φ) =
        (d ^ 2 * (μ φ) ^ 3 * radiusCurv Γ φ) • tVec ψ := by
      rw [map_smul, hMt, smul_smul, smul_smul]
      congr 1; ring
    rw [hvec] at hd_comp
    exact hd_comp.congr_of_eventuallyEq hinvG'_ev
  have hR' : radiusCurv Γ' ψ = d ^ 2 * (μ φ) ^ 3 * radiusCurv Γ φ := by
    have hd1_eq : deriv (supportFn Γ') = fun y => ⟪invGauss Γ' y, tVec y⟫ :=
      funext (deriv_supportFn hOval')
    have hd2 : HasDerivAt (deriv (supportFn Γ'))
        (⟪invGauss Γ' ψ, -eVec ψ⟫ + ⟪(d ^ 2 * (μ φ) ^ 3 * radiusCurv Γ φ) • tVec ψ, tVec ψ⟫) ψ := by
      rw [hd1_eq]
      exact hinvG'_deriv.inner ℝ (hasDerivAt_tVec ψ)
    have hd2_val : deriv (deriv (supportFn Γ')) ψ =
        d ^ 2 * (μ φ) ^ 3 * radiusCurv Γ φ - supportFn Γ' ψ := by
      rw [hd2.deriv, inner_neg_right, ← supportFn_eq_inner hOval' ψ, inner_smul_left,
        tVec_inner_self, conj_trivial, mul_one]
      ring
    change supportFn Γ' ψ + deriv (deriv (supportFn Γ')) ψ = d ^ 2 * (μ φ) ^ 3 * radiusCurv Γ φ
    rw [hd2_val]
    ring
  exact ⟨h1.1, h1.2, hw', hhw', hR'⟩

/-- **Lemma 5.1 (`GL_+(2, ℝ)`-covariance of `dτ`, `q`, and `f`).** -/
theorem lem_5_1_proved {Γ : Set Plane}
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
      blaschkeFn Γ' θ' = d ^ 2 * blaschkeFn Γ θ := by
  intro Γ' d θ θ' θhat hθhat_cd hθhat_eq hcompat
  rcases linear_image_geometry hΓ.1 (hR.1.of_le (by norm_num)) M hdet with
    ⟨hOval', hμ_pos, hμ_pi, hpoint⟩
  have hξ_all : ∀ φ, invTranspose M (eVec φ) = ‖invTranspose M (eVec φ)‖ • eVec (θhat φ) := by
    intro φ
    rcases hcompat φ with ⟨μ₀, hμ₀_pos, hμ₀_eq⟩
    have hsp := invTranspose_eVec_eq_smul M hμ₀_pos hμ₀_eq
    rw [← hsp.2]; exact hsp.1
  have hξ_θ : invTranspose M (eVec θ) = ‖invTranspose M (eVec θ)‖ • eVec θ' := by
    rw [← hθhat_eq]; exact hξ_all θ
  have hpt := hpoint θ θ' hξ_θ
  have hξ_θpi : invTranspose M (eVec (θ + Real.pi)) =
      ‖invTranspose M (eVec (θ + Real.pi))‖ • eVec (θ' + Real.pi) := by
    rw [hμ_pi θ, eVec_add_pi, eVec_add_pi, map_neg, smul_neg]
    congr 1
  have hpt_pi := hpoint (θ + Real.pi) (θ' + Real.pi) hξ_θpi
  have hθhat_deriv : deriv θhat θ = d⁻¹ / ‖invTranspose M (eVec θ)‖ ^ 2 := by
    have hev_eq : (fun φ => eVec (θhat φ)) = fun φ => ‖invTranspose M (eVec φ)‖⁻¹ • invTranspose M (eVec φ) := by
      funext φ
      calc eVec (θhat φ) = ‖invTranspose M (eVec φ)‖⁻¹ • (‖invTranspose M (eVec φ)‖ • eVec (θhat φ)) :=
            (inv_smul_smul₀ (ne_of_gt (hμ_pos φ)) _).symm
        _ = ‖invTranspose M (eVec φ)‖⁻¹ • invTranspose M (eVec φ) := by rw [← hξ_all φ]
    have hd_lhs : HasDerivAt (fun φ => eVec (θhat φ)) (deriv θhat θ • tVec θ') θ := by
      have h := (hasDerivAt_eVec (θhat θ)).scomp θ
        ((hθhat_cd.differentiableAt (by norm_num)).hasDerivAt)
      rwa [hθhat_eq] at h
    have hL_cd : ContDiff ℝ 2 (fun t => invTranspose M (eVec t)) := by
      have he_cd : ContDiff ℝ 2 eVec := by
        have hcomb : eVec = fun t => Real.cos t • mkPlane 1 0 + Real.sin t • mkPlane 0 1 := by
          ext t i; fin_cases i <;> simp [eVec, mkPlane]
        rw [hcomb]
        exact ((Real.contDiff_cos.of_le le_top).smul contDiff_const).add
          ((Real.contDiff_sin.of_le le_top).smul contDiff_const)
      exact (invTranspose M).toContinuousLinearMap.contDiff.comp he_cd
    have hμ_cd : ContDiff ℝ 2 (fun t => ‖invTranspose M (eVec t)‖) := by
      have heq : (fun t => ‖invTranspose M (eVec t)‖) =
          fun t => Real.sqrt ⟪invTranspose M (eVec t), invTranspose M (eVec t)⟫ := by
        ext t; simp [Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      exact (hL_cd.inner ℝ hL_cd).sqrt fun t => by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (ne_of_gt (hμ_pos t))
    have hd_rhs : HasDerivAt (fun φ => ‖invTranspose M (eVec φ)‖⁻¹ • invTranspose M (eVec φ))
        (‖invTranspose M (eVec θ)‖⁻¹ • invTranspose M (tVec θ) +
          deriv (fun t => ‖invTranspose M (eVec t)‖⁻¹) θ • invTranspose M (eVec θ)) θ := by
      have h1 := ((hμ_cd.inv (fun t => ne_of_gt (hμ_pos t))).differentiable (by norm_num)).differentiableAt (x := θ) |>.hasDerivAt
      have h2 := (invTranspose M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_eVec θ)
      exact h1.smul h2
    rw [hev_eq] at hd_lhs
    have hsame := hd_lhs.unique hd_rhs
    have hdet_eq := congrArg (fun w => det2 (eVec θ') w) hsame
    rw [det2_smul_right, det2_eVec_tVec, mul_one, det2_add_right, det2_smul_right, det2_smul_right] at hdet_eq
    have hev_repr : eVec θ' = ‖invTranspose M (eVec θ)‖⁻¹ • invTranspose M (eVec θ) := by
      calc eVec θ' = ‖invTranspose M (eVec θ)‖⁻¹ • (‖invTranspose M (eVec θ)‖ • eVec θ') :=
            (inv_smul_smul₀ (ne_of_gt (hμ_pos θ)) _).symm
        _ = ‖invTranspose M (eVec θ)‖⁻¹ • invTranspose M (eVec θ) := by rw [← hξ_θ]
    rw [hev_repr, det2_smul_left, det2_smul_left, det2_self, mul_zero, mul_zero, add_zero,
      det2_invTranspose, det2_eVec_tVec, mul_one] at hdet_eq
    rw [hdet_eq]; ring
  have htau_d : HasDerivAt (tauFn Γ) ((widthFn Γ θ)⁻¹ ^ 2) θ := by
    have hcont : Continuous (fun s => (widthFn Γ s)⁻¹ ^ 2) :=
      ((continuous_widthFn hΓ.1).inv₀ (fun s => ne_of_gt (widthFn_pos hΓ.1 s))).pow 2
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 θ) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have htau'_d : HasDerivAt (tauFn Γ') ((widthFn Γ' θ')⁻¹ ^ 2) θ' := by
    have hcont : Continuous (fun s => (widthFn Γ' s)⁻¹ ^ 2) :=
      ((continuous_widthFn hOval').inv₀ (fun s => ne_of_gt (widthFn_pos hOval' s))).pow 2
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 θ') (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hdtau : deriv (fun φ => tauFn Γ' (θhat φ)) θ = d⁻¹ * deriv (tauFn Γ) θ := by
    have htau'_d' : HasDerivAt (tauFn Γ') ((widthFn Γ' θ')⁻¹ ^ 2) (θhat θ) := by
      rw [hθhat_eq]; exact htau'_d
    have hcomp : HasDerivAt (fun φ => tauFn Γ' (θhat φ))
        ((widthFn Γ' θ')⁻¹ ^ 2 * deriv θhat θ) θ :=
      HasDerivAt.comp (h₂ := tauFn Γ') θ htau'_d' ((hθhat_cd.differentiableAt (by norm_num)).hasDerivAt)
    rw [hcomp.deriv, htau_d.deriv, hθhat_deriv, hpt.2.2.1]
    have hw_ne : widthFn Γ θ ≠ 0 := ne_of_gt (widthFn_pos hΓ.1 θ)
    have hμ_ne : ‖invTranspose M (eVec θ)‖ ≠ 0 := ne_of_gt (hμ_pos θ)
    have hd_ne : d ≠ 0 := ne_of_gt hdet
    field_simp [hw_ne, hμ_ne, hd_ne]
  have hq : asymFn Γ' θ' = asymFn Γ θ := by
    unfold asymFn Rplus Rminus
    rw [hpt.2.2.2.2, hpt_pi.2.2.2.2, hμ_pi θ]
    have hμ_ne : ‖invTranspose M (eVec θ)‖ ≠ 0 := ne_of_gt (hμ_pos θ)
    have hd_ne : d ≠ 0 := ne_of_gt hdet
    have hsum_ne : radiusCurv Γ (θ + Real.pi) + radiusCurv Γ θ ≠ 0 :=
      ne_of_gt (add_pos (hR.2 (θ + Real.pi)) (hR.2 θ))
    have hden_ne : d ^ 2 * ‖invTranspose M (eVec θ)‖ ^ 3 * radiusCurv Γ (θ + Real.pi) +
        d ^ 2 * ‖invTranspose M (eVec θ)‖ ^ 3 * radiusCurv Γ θ ≠ 0 := by
      have : d ^ 2 * ‖invTranspose M (eVec θ)‖ ^ 3 * radiusCurv Γ (θ + Real.pi) +
          d ^ 2 * ‖invTranspose M (eVec θ)‖ ^ 3 * radiusCurv Γ θ =
          d ^ 2 * ‖invTranspose M (eVec θ)‖ ^ 3 * (radiusCurv Γ (θ + Real.pi) + radiusCurv Γ θ) := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_ne) (pow_ne_zero 3 hμ_ne)) hsum_ne
    rw [div_eq_div_iff hden_ne hsum_ne]
    ring
  have hf : blaschkeFn Γ' θ' = d ^ 2 * blaschkeFn Γ θ := by
    unfold blaschkeFn Rtilde Rplus Rminus
    rw [hpt.2.2.2.2, hpt_pi.2.2.2.2, hμ_pi θ, hpt.2.2.2.1]
    have hμ_ne : ‖invTranspose M (eVec θ)‖ ≠ 0 := ne_of_gt (hμ_pos θ)
    field_simp [hμ_ne]
    ring
  exact ⟨hdtau, hq, hf⟩

/-! ## Section 3: Proposition 5.2 (Global Conservation Law) -/

/-- Type of Lemma 3.1's `I₅(A) = I₅(B)` compatibility conclusion. -/
def Lem31Order5Hyp : Prop :=
  ∀ {Y_T Y_B : ℝ → ℝ},
    ContDiffAt ℝ 5 Y_T 0 → ContDiffAt ℝ 5 Y_B 0 →
    Y_T 0 = 0 → deriv Y_T 0 = 0 →
    Y_B 0 = 0 → deriv Y_B 0 = 0 →
    0 < iteratedDeriv 2 Y_T 0 / 2 →
    0 < iteratedDeriv 2 Y_B 0 / 2 →
    (∃ δ : ℝ, 0 < δ ∧ ∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ →
      Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) →
    I5 (iteratedDeriv 2 Y_T 0 / 2) (iteratedDeriv 3 Y_T 0 / 6)
       (iteratedDeriv 4 Y_T 0 / 24) (iteratedDeriv 5 Y_T 0 / 120) =
    I5 (iteratedDeriv 2 Y_B 0 / 2) (iteratedDeriv 3 Y_B 0 / 6)
       (iteratedDeriv 4 Y_B 0 / 24) (iteratedDeriv 5 Y_B 0 / 120)

/-- Type of Lemma 3.3's unsheared curvature formula for `I₅`. -/
def Lem33Hyp : Prop :=
  ∀ {ρ Y_of_x : ℝ → ℝ},
    ContDiffAt ℝ 3 ρ 0 →
    0 < ρ 0 →
    ContDiffAt ℝ 5 Y_of_x 0 →
    (∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      Y_of_x (∫ α in (0 : ℝ)..r, ρ α * Real.cos α) =
        ∫ α in (0 : ℝ)..r, ρ α * Real.sin α) →
    I5 (iteratedDeriv 2 Y_of_x 0 / 2) (iteratedDeriv 3 Y_of_x 0 / 6)
       (iteratedDeriv 4 Y_of_x 0 / 24) (iteratedDeriv 5 Y_of_x 0 / 120) =
      ((ρ 0) ^ 3)⁻¹ *
        (-(1 / 12) * (iteratedDeriv 1 ρ 0 / ρ 0) ^ 3
         + (1 / 9) * (iteratedDeriv 1 ρ 0 / ρ 0) * (iteratedDeriv 2 ρ 0 / ρ 0)
         - (3 / 20) * (iteratedDeriv 1 ρ 0 / ρ 0)
         - (1 / 60) * (iteratedDeriv 3 ρ 0 / ρ 0))

/-- Helper: `iteratedDeriv` of `f (-·)` at `0` for orders `1, 2, 3`. -/
lemma iteratedDeriv_comp_neg_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    iteratedDeriv 1 (fun t => f (-t)) 0 = -iteratedDeriv 1 f 0 ∧
    iteratedDeriv 2 (fun t => f (-t)) 0 = iteratedDeriv 2 f 0 ∧
    iteratedDeriv 3 (fun t => f (-t)) 0 = -iteratedDeriv 3 f 0 := by
  have hd1 : ∀ t, deriv (fun s => f (-s)) t = -deriv f (-t) := by
    intro t
    have h : HasDerivAt (fun s => f (-s)) (deriv f (-t) * -1) t :=
      HasDerivAt.comp (h₂ := f) t ((hf.differentiable (by norm_num)).differentiableAt (x := -t)).hasDerivAt
        (hasDerivAt_neg t)
    rw [h.deriv]; ring
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hd2 : ∀ t, deriv (deriv (fun s => f (-s))) t = deriv (deriv f) (-t) := by
    intro t
    have heq : deriv (fun s => f (-s)) = fun s => -deriv f (-s) := funext hd1
    rw [heq]
    have h : HasDerivAt (fun s => -deriv f (-s)) (-(deriv (deriv f) (-t) * -1)) t :=
      (HasDerivAt.comp (h₂ := deriv f) t
        ((hf1.differentiable (by norm_num)).differentiableAt (x := -t)).hasDerivAt
        (hasDerivAt_neg t)).neg
    rw [h.deriv]; ring
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf1).2.2
  have hd3 : deriv (deriv (deriv (fun s => f (-s)))) 0 = -deriv (deriv (deriv f)) 0 := by
    have heq : deriv (deriv (fun s => f (-s))) = fun s => deriv (deriv f) (-s) := funext hd2
    rw [heq]
    have h : HasDerivAt (fun s => deriv (deriv f) (-s)) (deriv (deriv (deriv f)) (-0) * -1) 0 :=
      HasDerivAt.comp (h₂ := deriv (deriv f)) 0
        ((hf2.differentiable (by norm_num)).differentiableAt (x := -(0 : ℝ))).hasDerivAt
        (hasDerivAt_neg 0)
    rw [h.deriv]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1 0, neg_zero]
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd2 0, neg_zero]
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd3]

/-- Helper: derivatives of `u = R⁻¹` in terms of `R`, `R'`, `R''`, `R'''` at `0`. -/
lemma inv_derivs_at_zero {R : ℝ → ℝ} (hcd : ContDiff ℝ 3 R) (hpos : ∀ t, 0 < R t) :
    let u := fun t => (R t)⁻¹
    let r0 := R 0
    let r1 := deriv R 0
    let r2 := deriv (deriv R) 0
    let r3 := deriv (deriv (deriv R)) 0
    let u0 := u 0
    let u1 := deriv u 0
    let u2 := deriv (deriv u) 0
    let u3 := deriv (deriv (deriv u)) 0
    u1 = -r1 / r0 ^ 2 ∧
    r2 / r0 ^ 3 = -u0 * u2 + 2 * (r1 / r0 ^ 2) ^ 2 ∧
    r3 / r0 ^ 4 = -u0 ^ 2 * u3 - 6 * (r1 / r0 ^ 2) * u0 * u2 + 6 * (r1 / r0 ^ 2) ^ 3 := by
  intro u r0 r1 r2 r3 u0 u1 u2 u3
  have hrne : ∀ t, R t ≠ 0 := fun t => ne_of_gt (hpos t)
  have hR1_cd : ContDiff ℝ 2 (deriv R) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hR2_cd : ContDiff ℝ 1 (deriv (deriv R)) := (contDiff_succ_iff_deriv.mp hR1_cd).2.2
  have hu1_eq : deriv u = fun t => -deriv R t / (R t) ^ 2 := by
    ext t
    exact (((hcd.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.inv (hrne t)).deriv
  have hu1_0 : u1 = -r1 / r0 ^ 2 := congrFun hu1_eq 0
  have hu2_eq : deriv (deriv u) = fun t =>
      (-deriv (deriv R) t * (R t) ^ 2 - (-deriv R t) * (2 * R t * deriv R t)) / (R t) ^ 4 := by
    ext t
    rw [hu1_eq]
    have hnum : HasDerivAt (fun s => -deriv R s) (-deriv (deriv R) t) t :=
      ((hR1_cd.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.neg
    have hden : HasDerivAt (fun s => (R s) ^ 2) (2 * R t * deriv R t) t := by
      have h := ((hcd.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.pow 2
      convert h using 1; ring
    have hdiv : HasDerivAt (fun s => -deriv R s / (R s) ^ 2)
        ((-deriv (deriv R) t * (R t) ^ 2 - (-deriv R t) * (2 * R t * deriv R t)) / ((R t) ^ 2) ^ 2) t :=
      hnum.div hden (pow_ne_zero 2 (hrne t))
    rw [hdiv.deriv]; ring
  have hu2_0 : u2 = (-r2 * r0 ^ 2 + 2 * r0 * r1 ^ 2) / r0 ^ 4 := by
    have h := congrFun hu2_eq 0; change u2 = _ at h; rw [h]; ring
  have hu2_simp : deriv (deriv u) = fun t => -deriv (deriv R) t / (R t) ^ 2 + 2 * (deriv R t) ^ 2 / (R t) ^ 3 := by
    ext t; rw [hu2_eq]; field_simp [hrne t]; ring
  have hu3_0 : u3 = (-r3 * r0 ^ 2 - (-r2) * (2 * r0 * r1)) / r0 ^ 4 +
      (4 * r1 * r2 * r0 ^ 3 - 2 * r1 ^ 2 * (3 * r0 ^ 2 * r1)) / r0 ^ 6 := by
    change deriv (deriv (deriv u)) 0 = _
    rw [hu2_simp]
    have h1n : HasDerivAt (fun s => -deriv (deriv R) s) (-r3) 0 :=
      ((hR2_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.neg
    have h1d : HasDerivAt (fun s => (R s) ^ 2) (2 * r0 * r1) 0 := by
      have h := ((hcd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.pow 2
      convert h using 1; ring
    have h1 : HasDerivAt (fun s => -deriv (deriv R) s / (R s) ^ 2)
        ((-r3 * r0 ^ 2 - -r2 * (2 * r0 * r1)) / (r0 ^ 2) ^ 2) 0 :=
      h1n.div h1d (pow_ne_zero 2 (hrne 0))
    have h2n : HasDerivAt (fun s => 2 * (deriv R s) ^ 2) (4 * r1 * r2) 0 := by
      have h := (((hR1_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.pow 2).const_mul 2
      convert h using 1; ring
    have h2d : HasDerivAt (fun s => (R s) ^ 3) (3 * r0 ^ 2 * r1) 0 := by
      have h := ((hcd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.pow 3
      convert h using 1
    have h2 : HasDerivAt (fun s => 2 * (deriv R s) ^ 2 / (R s) ^ 3)
        ((4 * r1 * r2 * r0 ^ 3 - 2 * r1 ^ 2 * (3 * r0 ^ 2 * r1)) / (r0 ^ 3) ^ 2) 0 :=
      h2n.div h2d (pow_ne_zero 3 (hrne 0))
    have hsum : HasDerivAt (fun s => -deriv (deriv R) s / (R s) ^ 2 + 2 * (deriv R s) ^ 2 / (R s) ^ 3) _ 0 :=
      h1.add h2
    rw [hsum.deriv]; ring
  have hr0_ne : r0 ≠ 0 := hrne 0
  refine ⟨hu1_0, ?_, ?_⟩
  · change r2 / r0 ^ 3 = -r0⁻¹ * u2 + 2 * (r1 / r0 ^ 2) ^ 2
    rw [hu2_0]; field_simp [hr0_ne]; ring
  · change r3 / r0 ^ 4 = -(r0⁻¹) ^ 2 * u3 - 6 * (r1 / r0 ^ 2) * r0⁻¹ * u2 + 6 * (r1 / r0 ^ 2) ^ 3
    rw [hu2_0, hu3_0]; field_simp [hr0_ne]; ring

/-- Pure scalar polynomial elimination for the normalized conservation law at `θ = 0`. -/
lemma conservedC_algebra_core {P0 q0 q1 q2 q3 : ℝ}
    (hP0 : P0 ≠ 0) (h1mq : 1 - q0 ^ 2 ≠ 0)
    (hI5 :
      let P3 := P0 * (6 * q0 * q1 / (1 - q0 ^ 2))
      let Q0 := P0 * q0
      let Q1 := P0 * q1
      let Q2 := P0 * q2
      let Q3 := P3 * q0 + P0 * q3
      let up0 := P0 + Q0
      let um0 := P0 - Q0
      let up2 := Q2
      let um2 := -Q2
      let up3 := P3 + Q3
      let um3 := P3 - Q3
      (-(1 / 12) * (-Q1) ^ 3
        + (1 / 9) * (-Q1) * (-up0 * up2 + 2 * (-Q1) ^ 2)
        - (3 / 20) * (-Q1) * up0 ^ 2
        - (1 / 60) * (-up0 ^ 2 * up3 - 6 * (-Q1) * up0 * up2 + 6 * (-Q1) ^ 3))
      -
      ((1 / 12) * Q1 ^ 3
        - (1 / 9) * Q1 * (-um0 * um2 + 2 * Q1 ^ 2)
        + (3 / 20) * Q1 * um0 ^ 2
        + (1 / 60) * (-um0 ^ 2 * um3 - 6 * Q1 * um0 * um2 + 6 * Q1 ^ 3)) = 0) :
    q0 * q3 + (1 / 3) * q1 * q2 + 12 * q0 * q1 / (1 - q0 ^ 2) = 0 := by
  dsimp only at hI5
  have hpoly : (1 / 30 : ℝ) * P0 ^ 3 * (q0 * q3 + (1 / 3) * q1 * q2 + 12 * q0 * q1 / (1 - q0 ^ 2)) = 0 := by
    field_simp [h1mq] at hI5 ⊢
    linarith
  exact (mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hP0))

/-- When `shearFn Γ 0 = 0`, Lemmas 3.1 and 3.3 yield the exact 5th-order curvature identity
between `Rplus Γ` and `Rminus Γ` at `θ = 0`. -/
lemma unsheared_I5_eq_at_zero (h31_5 : Lem31Order5Hyp) (h33 : Lem33Hyp)
    {Γ : Set Plane} (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ)
    (hm0 : shearFn Γ 0 = 0) :
    ((Rplus Γ 0) ^ 3)⁻¹ *
      (-(1 / 12) * (deriv (Rplus Γ) 0 / Rplus Γ 0) ^ 3
       + (1 / 9) * (deriv (Rplus Γ) 0 / Rplus Γ 0) * (deriv (deriv (Rplus Γ)) 0 / Rplus Γ 0)
       - (3 / 20) * (deriv (Rplus Γ) 0 / Rplus Γ 0)
       - (1 / 60) * (deriv (deriv (deriv (Rplus Γ))) 0 / Rplus Γ 0)) -
    ((Rminus Γ 0) ^ 3)⁻¹ *
      (-(1 / 12) * (-deriv (Rminus Γ) 0 / Rminus Γ 0) ^ 3
       + (1 / 9) * (-deriv (Rminus Γ) 0 / Rminus Γ 0) * (deriv (deriv (Rminus Γ)) 0 / Rminus Γ 0)
       - (3 / 20) * (-deriv (Rminus Γ) 0 / Rminus Γ 0)
       - (1 / 60) * (-deriv (deriv (deriv (Rminus Γ))) 0 / Rminus Γ 0)) = 0 := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  have hR_cd : ContDiff ℝ 3 (radiusCurv Γ) := hreg.2.2.1
  have hR_pos : ∀ θ, 0 < radiusCurv Γ θ := hreg.2.2.2.2.2.2.2.1
  have hinvG_d := hsetup.2.1
  have hinvG_cd := hreg.1
  rcases sheared_graphs_construction hΓ hcomm 0 with
    ⟨_, _, Y_T, Y_B, δ, hδ, hcdT, hcdB, hT0, hT1, hT2, hB0, hB1, hB2, _, hcommY, hinvT, hinvB⟩
  have hit2T : iteratedDeriv 2 Y_T 0 = uPlus Γ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hT2
  have hit2B : iteratedDeriv 2 Y_B 0 = uMinus Γ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hB2
  have hI5_eq := h31_5 hcdT hcdB hT0 hT1 hB0 hB1
    (by rw [hit2T]; exact div_pos (inv_pos.mpr (hR_pos 0)) (by norm_num))
    (by rw [hit2B]; exact div_pos (inv_pos.mpr (hR_pos (0 + Real.pi))) (by norm_num))
    ⟨δ, hδ, hcommY⟩
  have hI5_T : I5 (iteratedDeriv 2 Y_T 0 / 2) (iteratedDeriv 3 Y_T 0 / 6)
      (iteratedDeriv 4 Y_T 0 / 24) (iteratedDeriv 5 Y_T 0 / 120) =
      ((Rplus Γ 0) ^ 3)⁻¹ *
        (-(1 / 12) * (iteratedDeriv 1 (Rplus Γ) 0 / Rplus Γ 0) ^ 3
         + (1 / 9) * (iteratedDeriv 1 (Rplus Γ) 0 / Rplus Γ 0) * (iteratedDeriv 2 (Rplus Γ) 0 / Rplus Γ 0)
         - (3 / 20) * (iteratedDeriv 1 (Rplus Γ) 0 / Rplus Γ 0)
         - (1 / 60) * (iteratedDeriv 3 (Rplus Γ) 0 / Rplus Γ 0)) := by
    apply h33 (ρ := Rplus Γ) hR_cd.contDiffAt (hR_pos 0) hcdT
    rw [Metric.eventually_nhds_iff] at hinvT
    rcases hinvT with ⟨δT, hδT, hδT_prop⟩
    refine ⟨δT, hδT, fun r hr => ?_⟩
    have hr' := hδT_prop (y := r) (by simpa [Real.dist_eq] using hr)
    rw [hm0, zero_mul, sub_zero, zero_add] at hr'
    have hx_int : ∫ α in (0 : ℝ)..r, Rplus Γ α * Real.cos α =
        ⟪invGauss Γ r - invGauss Γ 0, tVec 0⟫ := by
      have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun t => ⟪invGauss Γ t - invGauss Γ 0, tVec 0⟫) (Rplus Γ α * Real.cos α) α := by
        intro α _
        have hsub : HasDerivAt (fun t => invGauss Γ t - invGauss Γ 0) (radiusCurv Γ α • tVec α) α := by
          have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt (x := α)).hasDerivAt.sub
            (hasDerivAt_const α (invGauss Γ 0))
          rw [sub_zero, hinvG_d α] at h; exact h
        have h1 : HasDerivAt (fun t => ⟪invGauss Γ t - invGauss Γ 0, tVec 0⟫)
            (0 + ⟪radiusCurv Γ α • tVec α, tVec 0⟫) α := by
          have h := hsub.inner ℝ (hasDerivAt_const α (tVec 0))
          simpa only [inner_zero_right] using h
        rw [zero_add, inner_smul_left, conj_trivial, tVec_inner_tVec', sub_zero] at h1
        exact h1
      have hcont : Continuous (fun α => Rplus Γ α * Real.cos α) := hR_cd.continuous.mul Real.continuous_cos
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)
    have hy_int : ∫ α in (0 : ℝ)..r, Rplus Γ α * Real.sin α =
        -⟪invGauss Γ r - invGauss Γ 0, eVec 0⟫ := by
      have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun t => -⟪invGauss Γ t - invGauss Γ 0, eVec 0⟫) (Rplus Γ α * Real.sin α) α := by
        intro α _
        have hsub : HasDerivAt (fun t => invGauss Γ t - invGauss Γ 0) (radiusCurv Γ α • tVec α) α := by
          have h := ((hinvG_cd.differentiable (by norm_num)).differentiableAt (x := α)).hasDerivAt.sub
            (hasDerivAt_const α (invGauss Γ 0))
          rw [sub_zero, hinvG_d α] at h; exact h
        have h1 : HasDerivAt (fun t => -⟪invGauss Γ t - invGauss Γ 0, eVec 0⟫)
            (-(0 + ⟪radiusCurv Γ α • tVec α, eVec 0⟫)) α := by
          have h := (hsub.inner ℝ (hasDerivAt_const α (eVec 0))).neg
          rw [inner_zero_right] at h; exact h
        rw [zero_add, inner_smul_left, conj_trivial, tVec_inner_eVec', zero_sub,
          Real.sin_neg, mul_neg, neg_neg] at h1
        exact h1
      have hcont : Continuous (fun α => Rplus Γ α * Real.sin α) := hR_cd.continuous.mul Real.continuous_sin
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)
    rw [hx_int, hy_int]; exact hr'
  let ρB : ℝ → ℝ := fun α => Rminus Γ (-α)
  have hRm_cd : ContDiff ℝ 3 (Rminus Γ) := hR_cd.comp (contDiff_id.add contDiff_const)
  have hρB_cd : ContDiff ℝ 3 ρB := hRm_cd.comp contDiff_neg
  have hI5_B : I5 (iteratedDeriv 2 Y_B 0 / 2) (iteratedDeriv 3 Y_B 0 / 6)
      (iteratedDeriv 4 Y_B 0 / 24) (iteratedDeriv 5 Y_B 0 / 120) =
      ((ρB 0) ^ 3)⁻¹ *
        (-(1 / 12) * (iteratedDeriv 1 ρB 0 / ρB 0) ^ 3
         + (1 / 9) * (iteratedDeriv 1 ρB 0 / ρB 0) * (iteratedDeriv 2 ρB 0 / ρB 0)
         - (3 / 20) * (iteratedDeriv 1 ρB 0 / ρB 0)
         - (1 / 60) * (iteratedDeriv 3 ρB 0 / ρB 0)) := by
    apply h33 hρB_cd.contDiffAt (by simp [ρB, Rminus]; exact hR_pos Real.pi) hcdB
    rw [Metric.eventually_nhds_iff] at hinvB
    rcases hinvB with ⟨δB, hδB, hδB_prop⟩
    refine ⟨δB, hδB, fun r hr => ?_⟩
    have hr' := hδB_prop (y := -r) (by simpa [Real.dist_eq, abs_neg] using hr)
    rw [hm0, zero_mul, sub_zero, zero_add] at hr'
    have hcomp_d : ∀ α : ℝ, HasDerivAt (fun t => invGauss Γ (Real.pi + -t) - invGauss Γ Real.pi)
        (-(radiusCurv Γ (Real.pi + -α) • tVec (Real.pi + -α))) α := by
      intro α
      have h1 : HasDerivAt (fun t => Real.pi + -t) (-1) α := by
        have h := (hasDerivAt_const α Real.pi).add (hasDerivAt_neg α)
        rw [zero_add] at h; exact h
      have h2 := ((hinvG_cd.differentiable (by norm_num)).differentiableAt
        (x := Real.pi + -α)).hasDerivAt.scomp α h1
      rw [neg_one_smul, hinvG_d (Real.pi + -α)] at h2
      have hsub : HasDerivAt (fun t => invGauss Γ (Real.pi + -t) - invGauss Γ Real.pi)
          (-(radiusCurv Γ (Real.pi + -α) • tVec (Real.pi + -α)) - 0) α :=
        h2.sub (hasDerivAt_const α (invGauss Γ Real.pi))
      rwa [sub_zero] at hsub
    have hx_int : ∫ α in (0 : ℝ)..r, ρB α * Real.cos α =
        ⟪invGauss Γ (Real.pi + -r) - invGauss Γ Real.pi, tVec 0⟫ := by
      have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun t => ⟪invGauss Γ (Real.pi + -t) - invGauss Γ Real.pi, tVec 0⟫)
            (ρB α * Real.cos α) α := by
        intro α _
        have h1 : HasDerivAt (fun t => ⟪invGauss Γ (Real.pi + -t) - invGauss Γ Real.pi, tVec 0⟫)
            (0 + ⟪-(radiusCurv Γ (Real.pi + -α) • tVec (Real.pi + -α)), tVec 0⟫) α := by
          have h := (hcomp_d α).inner ℝ (hasDerivAt_const α (tVec 0))
          simpa only [inner_zero_right] using h
        have hval : 0 + ⟪-(radiusCurv Γ (Real.pi + -α) • tVec (Real.pi + -α)), tVec 0⟫ =
            ρB α * Real.cos α := by
          rw [zero_add, inner_neg_left, inner_smul_left, conj_trivial, tVec_inner_tVec', sub_zero]
          have hcos : Real.cos (Real.pi + -α) = -Real.cos α := by
            rw [show Real.pi + -α = (-α) + Real.pi by ring, Real.cos_add_pi, Real.cos_neg]
          have heq_r : radiusCurv Γ (Real.pi + -α) = ρB α := by
            simp only [ρB, Rminus]; congr 1; ring
          rw [hcos, heq_r]; ring
        rwa [hval] at h1
      have hcont : Continuous (fun α => ρB α * Real.cos α) := hρB_cd.continuous.mul Real.continuous_cos
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)
    have hy_int : ∫ α in (0 : ℝ)..r, ρB α * Real.sin α =
        ⟪invGauss Γ (Real.pi + -r) - invGauss Γ Real.pi, eVec 0⟫ := by
      have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun t => ⟪invGauss Γ (Real.pi + -t) - invGauss Γ Real.pi, eVec 0⟫)
            (ρB α * Real.sin α) α := by
        intro α _
        have h1 : HasDerivAt (fun t => ⟪invGauss Γ (Real.pi + -t) - invGauss Γ Real.pi, eVec 0⟫)
            (0 + ⟪-(radiusCurv Γ (Real.pi + -α) • tVec (Real.pi + -α)), eVec 0⟫) α := by
          have h := (hcomp_d α).inner ℝ (hasDerivAt_const α (eVec 0))
          simpa only [inner_zero_right] using h
        have hval : 0 + ⟪-(radiusCurv Γ (Real.pi + -α) • tVec (Real.pi + -α)), eVec 0⟫ =
            ρB α * Real.sin α := by
          rw [zero_add, inner_neg_left, inner_smul_left, conj_trivial, tVec_inner_eVec', zero_sub]
          have hsin : Real.sin (-(Real.pi + -α)) = -Real.sin α := by
            rw [show -(Real.pi + -α) = α - Real.pi by ring, Real.sin_sub_pi]
          have heq_r : radiusCurv Γ (Real.pi + -α) = ρB α := by
            simp only [ρB, Rminus]; congr 1; ring
          rw [hsin, heq_r]; ring
        rwa [hval] at h1
      have hcont : Continuous (fun α => ρB α * Real.sin α) := hρB_cd.continuous.mul Real.continuous_sin
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)
    rw [hx_int, hy_int]; exact hr'
  have hρB_d := iteratedDeriv_comp_neg_zero hRm_cd
  have hI5_diff : I5 (iteratedDeriv 2 Y_T 0 / 2) (iteratedDeriv 3 Y_T 0 / 6)
      (iteratedDeriv 4 Y_T 0 / 24) (iteratedDeriv 5 Y_T 0 / 120) -
    I5 (iteratedDeriv 2 Y_B 0 / 2) (iteratedDeriv 3 Y_B 0 / 6)
      (iteratedDeriv 4 Y_B 0 / 24) (iteratedDeriv 5 Y_B 0 / 120) = 0 := sub_eq_zero.mpr hI5_eq
  rw [hI5_T, hI5_B, hρB_d.1, hρB_d.2.1, hρB_d.2.2] at hI5_diff
  simp only [ρB, neg_zero, iteratedDeriv_succ, iteratedDeriv_zero] at hI5_diff
  exact hI5_diff

/-- At a normalized point `θ = 0` where `h̃(0) = 1`, `h̃'(0) = 0`, `R̃(0) = 1`, the third-order
ODE `q q''' + (1/3) q' q'' + 12 q q' / (1 - q²) = 0` holds at `0`. -/
lemma normalized_q_ode_at_zero
    (h31_3 : Lem31Order3Hyp) (h31_5 : Lem31Order5Hyp) (h33 : Lem33Hyp)
    {Γ : Set Plane} (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ)
    (hh0 : halfWidth Γ 0 = 1) (hdh0 : deriv (halfWidth Γ) 0 = 0) (hRt0 : Rtilde Γ 0 = 1) :
    asymFn Γ 0 * deriv (deriv (deriv (asymFn Γ))) 0 +
      (1 / 3) * deriv (asymFn Γ) 0 * deriv (deriv (asymFn Γ)) 0 +
      12 * asymFn Γ 0 * deriv (asymFn Γ) 0 / (1 - (asymFn Γ 0) ^ 2) = 0 := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  have h32 := lem_3_2_of_lem_3_1 h31_3 hΓ hcomm
  have hR_cd : ContDiff ℝ 3 (radiusCurv Γ) := hreg.2.2.1
  have hR_pos : ∀ θ, 0 < radiusCurv Γ θ := hreg.2.2.2.2.2.2.2.1
  have hw_cd : ContDiff ℝ 5 (widthFn Γ) := hsetup.2.2.1
  have hup_cd : ContDiff ℝ 3 (uPlus Γ) := hsetup.2.2.2.2.2.2.1
  have hum_cd : ContDiff ℝ 3 (uMinus Γ) := hsetup.2.2.2.2.2.2.2.1
  have hq_cd : ContDiff ℝ 3 (asymFn Γ) := hsetup.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_bd : ∀ θ, -1 < asymFn Γ θ ∧ asymFn Γ θ < 1 := hsetup.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR_pm := hsetup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw0 : widthFn Γ 0 = 2 := by unfold halfWidth at hh0; linarith
  have hdw0 : deriv (widthFn Γ) 0 = 0 := by
    have h : HasDerivAt (halfWidth Γ) (deriv (widthFn Γ) 0 / 2) 0 :=
      ((hw_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.div_const 2
    rw [h.deriv] at hdh0; linarith
  have hm0 : shearFn Γ 0 = 0 := by unfold shearFn; rw [hdw0, zero_div]
  have hRt_eq_w : Rtilde Γ = fun θ => (widthFn Γ θ + deriv (deriv (widthFn Γ)) θ) / 2 := by
    have hsupp_cd : ContDiff ℝ 5 (supportFn Γ) := hreg.2.1
    have hd1_cd : ContDiff ℝ 4 (deriv (supportFn Γ)) := (contDiff_succ_iff_deriv.mp hsupp_cd).2.2
    have h1 : deriv (widthFn Γ) = fun t => deriv (supportFn Γ) t + deriv (supportFn Γ) (t + Real.pi) := by
      ext t
      have ha := ((hsupp_cd.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      have hb : HasDerivAt (fun s => supportFn Γ (s + Real.pi)) (deriv (supportFn Γ) (t + Real.pi)) t := by
        have h := HasDerivAt.comp (h₂ := supportFn Γ) t
          ((hsupp_cd.differentiable (by norm_num)).differentiableAt (x := t + Real.pi)).hasDerivAt
          ((hasDerivAt_id' t).add_const Real.pi)
        rwa [mul_one] at h
      have hsum : HasDerivAt (widthFn Γ) (deriv (supportFn Γ) t + deriv (supportFn Γ) (t + Real.pi)) t :=
        ha.add hb
      exact hsum.deriv
    ext θ
    have h2 : deriv (deriv (widthFn Γ)) θ =
        deriv (deriv (supportFn Γ)) θ + deriv (deriv (supportFn Γ)) (θ + Real.pi) := by
      rw [h1]
      have ha := ((hd1_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt
      have hb : HasDerivAt (fun s => deriv (supportFn Γ) (s + Real.pi))
          (deriv (deriv (supportFn Γ)) (θ + Real.pi)) θ := by
        have h := HasDerivAt.comp (h₂ := deriv (supportFn Γ)) θ
          ((hd1_cd.differentiable (by norm_num)).differentiableAt (x := θ + Real.pi)).hasDerivAt
          ((hasDerivAt_id' θ).add_const Real.pi)
        rwa [mul_one] at h
      have hsum : HasDerivAt (fun t => deriv (supportFn Γ) t + deriv (supportFn Γ) (t + Real.pi)) _ θ :=
        ha.add hb
      exact hsum.deriv
    rw [h2]
    unfold Rtilde Rplus Rminus radiusCurv widthFn
    ring
  have hdw2_0 : deriv (deriv (widthFn Γ)) 0 = 0 := by
    have h := congrFun hRt_eq_w 0; linarith
  have hRm_cd : ContDiff ℝ 3 (Rminus Γ) := hR_cd.comp (contDiff_id.add contDiff_const)
  have hI5_diff := unsheared_I5_eq_at_zero h31_5 h33 hΓ hcomm hm0
  have hup_inv := inv_derivs_at_zero hR_cd hR_pos
  have hum_inv := inv_derivs_at_zero hRm_cd (fun t => hR_pos (t + Real.pi))
  rcases h32 with ⟨C, _, hC_eq⟩
  let P0 : ℝ → ℝ := fun θ => (uPlus Γ θ + uMinus Γ θ) / 2
  let Q0 : ℝ → ℝ := fun θ => (uPlus Γ θ - uMinus Γ θ) / 2
  have hP0_eq : P0 = fun θ => (C / 2) * (widthFn Γ θ) ^ 3 := by
    ext θ; simp only [P0, hC_eq θ]; ring
  have hP0_cd : ContDiff ℝ 3 P0 := (hup_cd.add hum_cd).div_const 2
  have hQ0_cd : ContDiff ℝ 3 Q0 := (hup_cd.sub hum_cd).div_const 2
  have hP0_d1 : ∀ θ, deriv P0 θ = (3 * C / 2) * (widthFn Γ θ) ^ 2 * deriv (widthFn Γ) θ := by
    intro θ
    rw [hP0_eq]
    have h : HasDerivAt (fun t => (C / 2) * (widthFn Γ t) ^ 3)
        ((C / 2) * (3 * (widthFn Γ θ) ^ 2 * deriv (widthFn Γ) θ)) θ :=
      (((hw_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt.pow 3).const_mul (C / 2)
    rw [h.deriv]; ring
  have hP0_d1_0 : deriv P0 0 = 0 := by rw [hP0_d1 0, hdw0]; ring
  have hP0_d2 : ∀ θ, deriv (deriv P0) θ =
      (3 * C) * widthFn Γ θ * (deriv (widthFn Γ) θ) ^ 2 +
        (3 * C / 2) * (widthFn Γ θ) ^ 2 * deriv (deriv (widthFn Γ)) θ := by
    intro θ
    have heq : deriv P0 = fun t => (3 * C / 2) * (widthFn Γ t) ^ 2 * deriv (widthFn Γ) t :=
      funext hP0_d1
    rw [heq]
    have hw1_cd : ContDiff ℝ 4 (deriv (widthFn Γ)) := (contDiff_succ_iff_deriv.mp hw_cd).2.2
    have h1 : HasDerivAt (fun t => (3 * C / 2) * (widthFn Γ t) ^ 2)
        (3 * C * widthFn Γ θ * deriv (widthFn Γ) θ) θ := by
      have h := (((hw_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt.pow 2).const_mul (3 * C / 2)
      convert h using 1; ring
    have h2 : HasDerivAt (deriv (widthFn Γ)) (deriv (deriv (widthFn Γ)) θ) θ :=
      (hw1_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hm : HasDerivAt (fun t => (3 * C / 2) * (widthFn Γ t) ^ 2 * deriv (widthFn Γ) t) _ θ := h1.mul h2
    rw [hm.deriv]; ring
  have hP0_d2_0 : deriv (deriv P0) 0 = 0 := by rw [hP0_d2 0, hdw0, hdw2_0]; ring
  have hP0_d3_0 : deriv (deriv (deriv P0)) 0 =
      (3 * C / 2) * (widthFn Γ 0) ^ 2 * deriv (deriv (deriv (widthFn Γ))) 0 := by
    have heq : deriv (deriv P0) = fun t =>
        (3 * C) * widthFn Γ t * (deriv (widthFn Γ) t) ^ 2 +
          (3 * C / 2) * (widthFn Γ t) ^ 2 * deriv (deriv (widthFn Γ)) t :=
      funext hP0_d2
    rw [heq]
    have hw1_cd : ContDiff ℝ 4 (deriv (widthFn Γ)) := (contDiff_succ_iff_deriv.mp hw_cd).2.2
    have hw2_cd : ContDiff ℝ 3 (deriv (deriv (widthFn Γ))) := (contDiff_succ_iff_deriv.mp hw1_cd).2.2
    have ha : HasDerivAt (fun t => (3 * C) * widthFn Γ t * (deriv (widthFn Γ) t) ^ 2) 0 0 := by
      have h1 : HasDerivAt (fun t => (3 * C) * widthFn Γ t) (3 * C * deriv (widthFn Γ) 0) 0 :=
        ((hw_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.const_mul (3 * C)
      have h2 : HasDerivAt (fun t => (deriv (widthFn Γ) t) ^ 2) (2 * deriv (widthFn Γ) 0 * deriv (deriv (widthFn Γ)) 0) 0 := by
        have h := ((hw1_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.pow 2
        convert h using 1; ring
      have hm : HasDerivAt (fun t => (3 * C) * widthFn Γ t * (deriv (widthFn Γ) t) ^ 2) _ 0 := h1.mul h2
      rw [hdw0] at hm; simpa only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] using hm
    have hb : HasDerivAt (fun t => (3 * C / 2) * (widthFn Γ t) ^ 2 * deriv (deriv (widthFn Γ)) t)
        ((3 * C / 2) * (widthFn Γ 0) ^ 2 * deriv (deriv (deriv (widthFn Γ))) 0) 0 := by
      have h1 : HasDerivAt (fun t => (3 * C / 2) * (widthFn Γ t) ^ 2)
          ((3 * C / 2) * (2 * widthFn Γ 0 * deriv (widthFn Γ) 0)) 0 := by
        have h := (((hw_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.pow 2).const_mul (3 * C / 2)
        convert h using 1; ring
      have h2 : HasDerivAt (deriv (deriv (widthFn Γ))) (deriv (deriv (deriv (widthFn Γ))) 0) 0 :=
        (hw2_cd.differentiable (by norm_num)).differentiableAt (x := 0).hasDerivAt
      have hm : HasDerivAt (fun t => (3 * C / 2) * (widthFn Γ t) ^ 2 * deriv (deriv (widthFn Γ)) t) _ 0 :=
        h1.mul h2
      rw [hdw0, hdw2_0] at hm
      simpa only [mul_zero, zero_mul, zero_add] using hm
    have hsum : HasDerivAt (fun t => (3 * C) * widthFn Γ t * (deriv (widthFn Γ) t) ^ 2 +
        (3 * C / 2) * (widthFn Γ t) ^ 2 * deriv (deriv (widthFn Γ)) t) _ 0 := ha.add hb
    rw [hsum.deriv, zero_add]
  have hRt_cd : ContDiff ℝ 3 (Rtilde Γ) := (hR_cd.add hRm_cd).div_const 2
  have hRt_d1_0 : deriv (Rtilde Γ) 0 = deriv (deriv (deriv (widthFn Γ))) 0 / 2 := by
    rw [hRt_eq_w]
    have hw2_cd : ContDiff ℝ 3 (deriv (deriv (widthFn Γ))) :=
      (contDiff_succ_iff_deriv.mp (contDiff_succ_iff_deriv.mp hw_cd).2.2).2.2
    have ha := ((hw_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
    have hb := (hw2_cd.differentiable (by norm_num)).differentiableAt (x := 0).hasDerivAt
    have hsum : HasDerivAt (fun θ => (widthFn Γ θ + deriv (deriv (widthFn Γ)) θ) / 2) _ 0 :=
      (ha.add hb).div_const 2
    rw [hsum.deriv, hdw0, zero_add]
  have hP0_val0 : P0 0 = (1 - (asymFn Γ 0) ^ 2)⁻¹ := by
    have h0 : P0 0 * Rtilde Γ 0 = (1 - (asymFn Γ 0) ^ 2)⁻¹ := by
      simp only [P0, uPlus, uMinus, (hR_pm 0).1, (hR_pm 0).2]
      have hRt_ne : Rtilde Γ 0 ≠ 0 := by rw [hRt0]; norm_num
      have h1m : 1 - asymFn Γ 0 ≠ 0 := by linarith [(hq_bd 0).2]
      have h1p : 1 + asymFn Γ 0 ≠ 0 := by linarith [(hq_bd 0).1]
      have h1mq : 1 - (asymFn Γ 0) ^ 2 ≠ 0 := by have hb := hq_bd 0; nlinarith
      field_simp [hRt_ne, h1m, h1p, h1mq]; ring
    rwa [hRt0, mul_one] at h0
  have hRt_d1_q : deriv (Rtilde Γ) 0 = 2 * asymFn Γ 0 * deriv (asymFn Γ) 0 / (1 - (asymFn Γ 0) ^ 2) := by
    have hprod_eq : (fun θ => P0 θ * Rtilde Γ θ * (1 - (asymFn Γ θ) ^ 2)) = fun _ => (1 : ℝ) := by
      ext θ
      have hRt_ne : Rtilde Γ θ ≠ 0 := ne_of_gt (by unfold Rtilde Rplus Rminus; linarith [hR_pos θ, hR_pos (θ + Real.pi)])
      have h1m : 1 - asymFn Γ θ ≠ 0 := by linarith [(hq_bd θ).2]
      have h1p : 1 + asymFn Γ θ ≠ 0 := by linarith [(hq_bd θ).1]
      simp only [P0, uPlus, uMinus, (hR_pm θ).1, (hR_pm θ).2]
      field_simp [hRt_ne, h1m, h1p]; ring
    have hd_lhs : HasDerivAt (fun θ => P0 θ * Rtilde Γ θ * (1 - (asymFn Γ θ) ^ 2))
        ((deriv P0 0 * Rtilde Γ 0 + P0 0 * deriv (Rtilde Γ) 0) * (1 - (asymFn Γ 0) ^ 2) +
          P0 0 * Rtilde Γ 0 * (-(2 * asymFn Γ 0 * deriv (asymFn Γ) 0))) 0 := by
      have h1 := ((hP0_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
      have h2 := ((hRt_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
      have h3 : HasDerivAt (fun θ => 1 - (asymFn Γ θ) ^ 2) (-(2 * asymFn Γ 0 * deriv (asymFn Γ) 0)) 0 := by
        have hq1 := ((hq_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.pow 2
        have hsub : HasDerivAt (fun θ => 1 - (asymFn Γ θ) ^ 2) (0 - (2 * asymFn Γ 0 ^ 1 * deriv (asymFn Γ) 0)) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hq1
        convert hsub using 1; ring
      exact (h1.mul h2).mul h3
    rw [hprod_eq] at hd_lhs
    have h0 := hd_lhs.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    rw [hP0_d1_0, hRt0, hP0_val0] at h0
    have h1mq_ne : 1 - (asymFn Γ 0) ^ 2 ≠ 0 := by have hb := hq_bd 0; nlinarith only [hb]
    field_simp [h1mq_ne] at h0 ⊢
    linarith only [h0]
  have hP0_d3_q : deriv (deriv (deriv P0)) 0 =
      P0 0 * (6 * asymFn Γ 0 * deriv (asymFn Γ) 0 / (1 - (asymFn Γ 0) ^ 2)) := by
    have hC_val : C * 4 = P0 0 := by
      have h := congrFun hP0_eq 0; simp only [hw0] at h; linarith only [h]
    rw [hP0_d3_0, hw0]
    have hdw3 : deriv (deriv (deriv (widthFn Γ))) 0 = 2 * deriv (Rtilde Γ) 0 := by linarith only [hRt_d1_0]
    rw [hdw3, hRt_d1_q]
    have h1mq_ne : 1 - (asymFn Γ 0) ^ 2 ≠ 0 := by have hb := hq_bd 0; nlinarith only [hb]
    field_simp [h1mq_ne]
    rw [← hC_val]; ring
  have hQ0_eq : Q0 = fun θ => P0 θ * asymFn Γ θ := by
    ext θ
    have hRt_ne : Rtilde Γ θ ≠ 0 := ne_of_gt (by unfold Rtilde Rplus Rminus; linarith [hR_pos θ, hR_pos (θ + Real.pi)])
    have h1m : 1 - asymFn Γ θ ≠ 0 := by linarith [(hq_bd θ).2]
    have h1p : 1 + asymFn Γ θ ≠ 0 := by linarith [(hq_bd θ).1]
    simp only [Q0, P0, uPlus, uMinus, (hR_pm θ).1, (hR_pm θ).2]
    field_simp [hRt_ne, h1m, h1p]; ring
  have hQ0_d1 : ∀ θ, deriv Q0 θ = deriv P0 θ * asymFn Γ θ + P0 θ * deriv (asymFn Γ) θ := by
    intro θ; rw [hQ0_eq]
    have hm : HasDerivAt (fun t => P0 t * asymFn Γ t) _ θ :=
      ((hP0_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt.mul
        ((hq_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt
    exact hm.deriv
  have hQ0_d2 : ∀ θ, deriv (deriv Q0) θ =
      deriv (deriv P0) θ * asymFn Γ θ + 2 * deriv P0 θ * deriv (asymFn Γ) θ +
        P0 θ * deriv (deriv (asymFn Γ)) θ := by
    intro θ
    have heq : deriv Q0 = fun t => deriv P0 t * asymFn Γ t + P0 t * deriv (asymFn Γ) t := funext hQ0_d1
    rw [heq]
    have hP1 : ContDiff ℝ 2 (deriv P0) := (contDiff_succ_iff_deriv.mp hP0_cd).2.2
    have hq1 : ContDiff ℝ 2 (deriv (asymFn Γ)) := (contDiff_succ_iff_deriv.mp hq_cd).2.2
    have ha : HasDerivAt (fun t => deriv P0 t * asymFn Γ t) _ θ :=
      ((hP1.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt.mul
        ((hq_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt
    have hb : HasDerivAt (fun t => P0 t * deriv (asymFn Γ) t) _ θ :=
      ((hP0_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt.mul
        ((hq1.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt
    have hsum : HasDerivAt (fun t => deriv P0 t * asymFn Γ t + P0 t * deriv (asymFn Γ) t) _ θ := ha.add hb
    rw [hsum.deriv]; ring
  have hQ0_d3_0 : deriv (deriv (deriv Q0)) 0 =
      deriv (deriv (deriv P0)) 0 * asymFn Γ 0 + P0 0 * deriv (deriv (deriv (asymFn Γ))) 0 := by
    have heq : deriv (deriv Q0) = fun t =>
        deriv (deriv P0) t * asymFn Γ t + 2 * deriv P0 t * deriv (asymFn Γ) t +
          P0 t * deriv (deriv (asymFn Γ)) t := funext hQ0_d2
    rw [heq]
    have hP1 : ContDiff ℝ 2 (deriv P0) := (contDiff_succ_iff_deriv.mp hP0_cd).2.2
    have hP2 : ContDiff ℝ 1 (deriv (deriv P0)) := (contDiff_succ_iff_deriv.mp hP1).2.2
    have hq1 : ContDiff ℝ 2 (deriv (asymFn Γ)) := (contDiff_succ_iff_deriv.mp hq_cd).2.2
    have hq2 : ContDiff ℝ 1 (deriv (deriv (asymFn Γ))) := (contDiff_succ_iff_deriv.mp hq1).2.2
    have ha : HasDerivAt (fun t => deriv (deriv P0) t * asymFn Γ t) _ 0 :=
      ((hP2.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.mul
        ((hq_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
    have hb : HasDerivAt (fun t => 2 * deriv P0 t * deriv (asymFn Γ) t) _ 0 :=
      (((hP1.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.const_mul 2).mul
        ((hq1.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
    have hc : HasDerivAt (fun t => P0 t * deriv (deriv (asymFn Γ)) t) _ 0 :=
      ((hP0_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.mul
        ((hq2.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
    have hsum : HasDerivAt (fun t => deriv (deriv P0) t * asymFn Γ t +
        2 * deriv P0 t * deriv (asymFn Γ) t + P0 t * deriv (deriv (asymFn Γ)) t) _ 0 :=
      (ha.add hb).add hc
    rw [hsum.deriv, hP0_d1_0, hP0_d2_0]; ring
  have hu_add_d : ∀ (f g : ℝ → ℝ), ContDiff ℝ 3 f → ContDiff ℝ 3 g →
      deriv (fun t => f t + g t) 0 = deriv f 0 + deriv g 0 ∧
      deriv (deriv (fun t => f t + g t)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 ∧
      deriv (deriv (deriv (fun t => f t + g t))) 0 =
        deriv (deriv (deriv f)) 0 + deriv (deriv (deriv g)) 0 := by
    intro f g hf hg
    have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hg1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf1).2.2
    have hg2 : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv.mp hg1).2.2
    have h1 : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t := by
      ext t
      have h : HasDerivAt (fun s => f s + g s) (deriv f t + deriv g t) t :=
        ((hf.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.add
          ((hg.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      exact h.deriv
    have h2 : deriv (deriv (fun t => f t + g t)) = fun t => deriv (deriv f) t + deriv (deriv g) t := by
      ext t; rw [h1]
      have h : HasDerivAt (fun s => deriv f s + deriv g s) (deriv (deriv f) t + deriv (deriv g) t) t :=
        ((hf1.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.add
          ((hg1.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      exact h.deriv
    have h3 : deriv (deriv (deriv (fun t => f t + g t))) 0 =
        deriv (deriv (deriv f)) 0 + deriv (deriv (deriv g)) 0 := by
      rw [h2]
      have h : HasDerivAt (fun s => deriv (deriv f) s + deriv (deriv g) s) _ 0 :=
        ((hf2.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.add
          ((hg2.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
      exact h.deriv
    exact ⟨congrFun h1 0, congrFun h2 0, h3⟩
  have hu_sub_d : ∀ (f g : ℝ → ℝ), ContDiff ℝ 3 f → ContDiff ℝ 3 g →
      deriv (fun t => f t - g t) 0 = deriv f 0 - deriv g 0 ∧
      deriv (deriv (fun t => f t - g t)) 0 = deriv (deriv f) 0 - deriv (deriv g) 0 ∧
      deriv (deriv (deriv (fun t => f t - g t))) 0 =
        deriv (deriv (deriv f)) 0 - deriv (deriv (deriv g)) 0 := by
    intro f g hf hg
    have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hg1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf1).2.2
    have hg2 : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv.mp hg1).2.2
    have h1 : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t := by
      ext t
      have h : HasDerivAt (fun s => f s - g s) (deriv f t - deriv g t) t :=
        ((hf.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.sub
          ((hg.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      exact h.deriv
    have h2 : deriv (deriv (fun t => f t - g t)) = fun t => deriv (deriv f) t - deriv (deriv g) t := by
      ext t; rw [h1]
      have h : HasDerivAt (fun s => deriv f s - deriv g s) (deriv (deriv f) t - deriv (deriv g) t) t :=
        ((hf1.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.sub
          ((hg1.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      exact h.deriv
    have h3 : deriv (deriv (deriv (fun t => f t - g t))) 0 =
        deriv (deriv (deriv f)) 0 - deriv (deriv (deriv g)) 0 := by
      rw [h2]
      have h : HasDerivAt (fun s => deriv (deriv f) s - deriv (deriv g) s) _ 0 :=
        ((hf2.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.sub
          ((hg2.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
      exact h.deriv
    exact ⟨congrFun h1 0, congrFun h2 0, h3⟩
  have hup_PQ : uPlus Γ = fun t => P0 t + Q0 t := by ext t; simp [P0, Q0]; ring
  have hum_PQ : uMinus Γ = fun t => P0 t - Q0 t := by ext t; simp [P0, Q0]; ring
  have hup_d := hu_add_d P0 Q0 hP0_cd hQ0_cd
  have hum_d := hu_sub_d P0 Q0 hP0_cd hQ0_cd
  rw [← hup_PQ] at hup_d
  rw [← hum_PQ] at hum_d
  have h1mq_ne : 1 - (asymFn Γ 0) ^ 2 ≠ 0 := by have hb := hq_bd 0; nlinarith only [hb]
  have hP0_ne : P0 0 ≠ 0 := ne_of_gt (by rw [hP0_val0]; exact inv_pos.mpr (by have hb := hq_bd 0; nlinarith only [hb]))
  apply conservedC_algebra_core hP0_ne h1mq_ne
  have hk_p : deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2 = -deriv Q0 0 := by
    have h1 : deriv (uPlus Γ) 0 = -deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2 := hup_inv.1
    rw [hup_d.1, hP0_d1_0, zero_add, neg_div] at h1
    linarith only [h1]
  have hk_m : deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2 = deriv Q0 0 := by
    have h1 : deriv (uMinus Γ) 0 = -deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2 := hum_inv.1
    rw [hum_d.1, hP0_d1_0, zero_sub, neg_div] at h1
    linarith only [h1]
  have hRp_ne : Rplus Γ 0 ≠ 0 := ne_of_gt (hR_pos 0)
  have hRm_ne : Rminus Γ 0 ≠ 0 := ne_of_gt (hR_pos (0 + Real.pi))
  have hT_rewrite :
      ((Rplus Γ 0) ^ 3)⁻¹ *
        (-(1 / 12) * (deriv (Rplus Γ) 0 / Rplus Γ 0) ^ 3
         + (1 / 9) * (deriv (Rplus Γ) 0 / Rplus Γ 0) * (deriv (deriv (Rplus Γ)) 0 / Rplus Γ 0)
         - (3 / 20) * (deriv (Rplus Γ) 0 / Rplus Γ 0)
         - (1 / 60) * (deriv (deriv (deriv (Rplus Γ))) 0 / Rplus Γ 0)) =
      -(1 / 12) * (deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2) ^ 3
      + (1 / 9) * (deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2) * (deriv (deriv (Rplus Γ)) 0 / (Rplus Γ 0) ^ 3)
      - (3 / 20) * (deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2) * (uPlus Γ 0) ^ 2
      - (1 / 60) * (deriv (deriv (deriv (Rplus Γ))) 0 / (Rplus Γ 0) ^ 4) := by
    unfold uPlus; field_simp [hRp_ne]
  have hB_rewrite :
      ((Rminus Γ 0) ^ 3)⁻¹ *
        (-(1 / 12) * (-deriv (Rminus Γ) 0 / Rminus Γ 0) ^ 3
         + (1 / 9) * (-deriv (Rminus Γ) 0 / Rminus Γ 0) * (deriv (deriv (Rminus Γ)) 0 / Rminus Γ 0)
         - (3 / 20) * (-deriv (Rminus Γ) 0 / Rminus Γ 0)
         - (1 / 60) * (-deriv (deriv (deriv (Rminus Γ))) 0 / Rminus Γ 0)) =
      (1 / 12) * (deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2) ^ 3
      - (1 / 9) * (deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2) * (deriv (deriv (Rminus Γ)) 0 / (Rminus Γ 0) ^ 3)
      + (3 / 20) * (deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2) * (uMinus Γ 0) ^ 2
      + (1 / 60) * (deriv (deriv (deriv (Rminus Γ))) 0 / (Rminus Γ 0) ^ 4) := by
    unfold uMinus; field_simp [hRm_ne]; ring
  have hup2 : deriv (deriv (Rplus Γ)) 0 / (Rplus Γ 0) ^ 3 =
      -uPlus Γ 0 * deriv (deriv (uPlus Γ)) 0 + 2 * (deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2) ^ 2 :=
    hup_inv.2.1
  have hup3 : deriv (deriv (deriv (Rplus Γ))) 0 / (Rplus Γ 0) ^ 4 =
      -(uPlus Γ 0) ^ 2 * deriv (deriv (deriv (uPlus Γ))) 0 -
        6 * (deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2) * uPlus Γ 0 * deriv (deriv (uPlus Γ)) 0 +
        6 * (deriv (Rplus Γ) 0 / (Rplus Γ 0) ^ 2) ^ 3 := hup_inv.2.2
  have hum2 : deriv (deriv (Rminus Γ)) 0 / (Rminus Γ 0) ^ 3 =
      -uMinus Γ 0 * deriv (deriv (uMinus Γ)) 0 + 2 * (deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2) ^ 2 :=
    hum_inv.2.1
  have hum3 : deriv (deriv (deriv (Rminus Γ))) 0 / (Rminus Γ 0) ^ 4 =
      -(uMinus Γ 0) ^ 2 * deriv (deriv (deriv (uMinus Γ))) 0 -
        6 * (deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2) * uMinus Γ 0 * deriv (deriv (uMinus Γ)) 0 +
        6 * (deriv (Rminus Γ) 0 / (Rminus Γ 0) ^ 2) ^ 3 := hum_inv.2.2
  rw [hT_rewrite, hB_rewrite, hup2, hup3, hum2, hum3] at hI5_diff
  rw [hk_p, hk_m] at hI5_diff
  have hup0 : uPlus Γ 0 = P0 0 + Q0 0 := congrFun hup_PQ 0
  have hum0 : uMinus Γ 0 = P0 0 - Q0 0 := congrFun hum_PQ 0
  have hQ0_0 : Q0 0 = P0 0 * asymFn Γ 0 := congrFun hQ0_eq 0
  have hQ0_1 : deriv Q0 0 = P0 0 * deriv (asymFn Γ) 0 := by rw [hQ0_d1 0, hP0_d1_0]; ring
  have hQ0_2 : deriv (deriv Q0) 0 = P0 0 * deriv (deriv (asymFn Γ)) 0 := by
    rw [hQ0_d2 0, hP0_d1_0, hP0_d2_0]; ring
  rw [hup0, hum0, hup_d.2.1, hup_d.2.2, hum_d.2.1, hum_d.2.2,
    hP0_d2_0, hQ0_0, hQ0_1, hQ0_2, hQ0_d3_0, hP0_d3_q] at hI5_diff
  simpa only [zero_add, zero_sub] using hI5_diff

/-- At a normalized point `θ = 0` where `h̃(0) = 1`, `h̃'(0) = 0`, `R̃(0) = 1`,
`deriv (conservedC Γ) 0 = 0`. -/
lemma deriv_conservedC_zero_of_normalized
    (h31_3 : Lem31Order3Hyp) (h31_5 : Lem31Order5Hyp) (h33 : Lem33Hyp)
    {Γ : Set Plane} (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ)
    (hh0 : halfWidth Γ 0 = 1) (hdh0 : deriv (halfWidth Γ) 0 = 0) (hRt0 : Rtilde Γ 0 = 1) :
    deriv (conservedC Γ) 0 = 0 := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  have h32 := lem_3_2_of_lem_3_1 h31_3 hΓ hcomm
  have h4c := prop_4_1_c_of_lem_3_2 hΓ hcomm h32
  have hw_cd : ContDiff ℝ 5 (widthFn Γ) := hsetup.2.2.1
  have hq_cd : ContDiff ℝ 3 (asymFn Γ) := hsetup.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_bd : ∀ θ, -1 < asymFn Γ θ ∧ asymFn Γ θ < 1 := hsetup.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1mq_ne : 1 - (asymFn Γ 0) ^ 2 ≠ 0 := by have hb := hq_bd 0; nlinarith
  have hw0 : widthFn Γ 0 = 2 := by unfold halfWidth at hh0; linarith
  have hdw0 : deriv (widthFn Γ) 0 = 0 := by
    have h : HasDerivAt (halfWidth Γ) (deriv (widthFn Γ) 0 / 2) 0 :=
      ((hw_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.div_const 2
    rw [h.deriv] at hdh0; linarith
  have hdw2_0 : deriv (deriv (widthFn Γ)) 0 = 0 := by
    have hsupp_cd : ContDiff ℝ 5 (supportFn Γ) := hreg.2.1
    have hd1_cd : ContDiff ℝ 4 (deriv (supportFn Γ)) := (contDiff_succ_iff_deriv.mp hsupp_cd).2.2
    have h1 : deriv (widthFn Γ) = fun t => deriv (supportFn Γ) t + deriv (supportFn Γ) (t + Real.pi) := by
      ext t
      have ha := ((hsupp_cd.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      have hb : HasDerivAt (fun s => supportFn Γ (s + Real.pi)) (deriv (supportFn Γ) (t + Real.pi)) t := by
        have h := HasDerivAt.comp (h₂ := supportFn Γ) t
          ((hsupp_cd.differentiable (by norm_num)).differentiableAt (x := t + Real.pi)).hasDerivAt
          ((hasDerivAt_id' t).add_const Real.pi)
        rwa [mul_one] at h
      have hsum : HasDerivAt (widthFn Γ) (deriv (supportFn Γ) t + deriv (supportFn Γ) (t + Real.pi)) t :=
        ha.add hb
      exact hsum.deriv
    have h2 : deriv (deriv (widthFn Γ)) 0 =
        deriv (deriv (supportFn Γ)) 0 + deriv (deriv (supportFn Γ)) (0 + Real.pi) := by
      rw [h1]
      have ha := ((hd1_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
      have hb : HasDerivAt (fun s => deriv (supportFn Γ) (s + Real.pi))
          (deriv (deriv (supportFn Γ)) (0 + Real.pi)) 0 := by
        have h := HasDerivAt.comp (h₂ := deriv (supportFn Γ)) 0
          ((hd1_cd.differentiable (by norm_num)).differentiableAt (x := 0 + Real.pi)).hasDerivAt
          ((hasDerivAt_id' (0 : ℝ)).add_const Real.pi)
        rwa [mul_one] at h
      have hsum : HasDerivAt (fun t => deriv (supportFn Γ) t + deriv (supportFn Γ) (t + Real.pi)) _ 0 :=
        ha.add hb
      exact hsum.deriv
    have hRt_sum : Rtilde Γ 0 = (widthFn Γ 0 + deriv (deriv (widthFn Γ)) 0) / 2 := by
      rw [h2]; unfold Rtilde Rplus Rminus radiusCurv widthFn; ring
    linarith
  have hfmin_eq : blaschkeMin Γ = 1 - (asymFn Γ 0) ^ 2 := by
    have hf0 : blaschkeFn Γ 0 = 1 := by unfold blaschkeFn; rw [hRt0, hh0]; norm_num
    have h := h4c.2.2 0
    rw [hf0] at h
    have hmul := (div_eq_iff h1mq_ne).mp h.symm
    linarith
  have hq_ode := normalized_q_ode_at_zero h31_3 h31_5 h33 hΓ hcomm hh0 hdh0 hRt0
  -- Evaluate `deriv (conservedC Γ) 0` from `hq_ode`
  have hq1_cd : ContDiff ℝ 2 (deriv (asymFn Γ)) := (contDiff_succ_iff_deriv.mp hq_cd).2.2
  have hq2_cd : ContDiff ℝ 1 (deriv (deriv (asymFn Γ))) := (contDiff_succ_iff_deriv.mp hq1_cd).2.2
  have hw1_cd : ContDiff ℝ 4 (deriv (widthFn Γ)) := (contDiff_succ_iff_deriv.mp hw_cd).2.2
  have htau1_0 : tauDeriv Γ (asymFn Γ) 0 = 4 * deriv (asymFn Γ) 0 := by
    simp only [tauDeriv, hw0]; ring
  have htau1_d : ∀ θ, deriv (tauDeriv Γ (asymFn Γ)) θ =
      2 * widthFn Γ θ * deriv (widthFn Γ) θ * deriv (asymFn Γ) θ +
        (widthFn Γ θ) ^ 2 * deriv (deriv (asymFn Γ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun t => (widthFn Γ t) ^ 2) (2 * widthFn Γ θ * deriv (widthFn Γ) θ) θ := by
      have h := ((hw_cd.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt.pow 2
      convert h using 1; ring
    have h2 : HasDerivAt (deriv (asymFn Γ)) (deriv (deriv (asymFn Γ)) θ) θ :=
      (hq1_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hm : HasDerivAt (tauDeriv Γ (asymFn Γ)) _ θ := h1.mul h2
    exact hm.deriv
  have htau1_d0 : deriv (tauDeriv Γ (asymFn Γ)) 0 = 4 * deriv (deriv (asymFn Γ)) 0 := by
    rw [htau1_d 0, hw0, hdw0]; ring
  have htau2_0 : tauDeriv2 Γ (asymFn Γ) 0 = 16 * deriv (deriv (asymFn Γ)) 0 := by
    simp only [tauDeriv2, tauDeriv, hw0, htau1_d0]; ring
  have htau2_d0 : HasDerivAt (tauDeriv2 Γ (asymFn Γ)) (16 * deriv (deriv (deriv (asymFn Γ))) 0) 0 := by
    have heq : tauDeriv2 Γ (asymFn Γ) = fun θ =>
        (widthFn Γ θ) ^ 2 * (2 * widthFn Γ θ * deriv (widthFn Γ) θ * deriv (asymFn Γ) θ +
          (widthFn Γ θ) ^ 2 * deriv (deriv (asymFn Γ)) θ) := by
      ext θ; simp only [tauDeriv2, tauDeriv, htau1_d θ]
    rw [heq]
    have h1 : HasDerivAt (fun t => (widthFn Γ t) ^ 2) 0 0 := by
      have h : HasDerivAt (fun t => (widthFn Γ t) ^ 2) (2 * widthFn Γ 0 ^ (2 - 1) * deriv (widthFn Γ) 0) 0 :=
        ((hw_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.pow 2
      rw [hdw0, mul_zero] at h; exact h
    have h2a : HasDerivAt (fun t => 2 * widthFn Γ t * deriv (widthFn Γ) t * deriv (asymFn Γ) t) 0 0 := by
      have ha : HasDerivAt (fun t => 2 * widthFn Γ t) (2 * deriv (widthFn Γ) 0) 0 :=
        ((hw_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt.const_mul 2
      have hb : HasDerivAt (deriv (widthFn Γ)) (deriv (deriv (widthFn Γ)) 0) 0 :=
        (hw1_cd.differentiable (by norm_num)).differentiableAt (x := 0).hasDerivAt
      have hc : HasDerivAt (deriv (asymFn Γ)) (deriv (deriv (asymFn Γ)) 0) 0 :=
        (hq1_cd.differentiable (by norm_num)).differentiableAt (x := 0).hasDerivAt
      have hab : HasDerivAt (fun t => 2 * widthFn Γ t * deriv (widthFn Γ) t)
          (2 * deriv (widthFn Γ) 0 * deriv (widthFn Γ) 0 + 2 * widthFn Γ 0 * deriv (deriv (widthFn Γ)) 0) 0 :=
        ha.mul hb
      have hm : HasDerivAt (fun t => 2 * widthFn Γ t * deriv (widthFn Γ) t * deriv (asymFn Γ) t) _ 0 :=
        hab.mul hc
      rw [hdw0, hdw2_0] at hm
      simpa only [mul_zero, zero_mul, add_zero] using hm
    have h2b : HasDerivAt (fun t => (widthFn Γ t) ^ 2 * deriv (deriv (asymFn Γ)) t)
        (4 * deriv (deriv (deriv (asymFn Γ))) 0) 0 := by
      have hc := (hq2_cd.differentiable (by norm_num)).differentiableAt (x := 0).hasDerivAt
      have hm : HasDerivAt (fun t => (widthFn Γ t) ^ 2 * deriv (deriv (asymFn Γ)) t) _ 0 := h1.mul hc
      rw [hw0] at hm
      have hval : 0 * deriv (deriv (asymFn Γ)) 0 + 2 ^ 2 * deriv (deriv (deriv (asymFn Γ))) 0 =
          4 * deriv (deriv (deriv (asymFn Γ))) 0 := by ring
      rwa [hval] at hm
    have hm : HasDerivAt (fun θ => (widthFn Γ θ) ^ 2 *
        (2 * widthFn Γ θ * deriv (widthFn Γ) θ * deriv (asymFn Γ) θ +
          (widthFn Γ θ) ^ 2 * deriv (deriv (asymFn Γ)) θ)) _ 0 := h1.mul (h2a.add h2b)
    rw [hw0, hdw0] at hm
    have hval : 0 * (2 * 2 * 0 * deriv (asymFn Γ) 0 + 2 ^ 2 * deriv (deriv (asymFn Γ)) 0) +
        2 ^ 2 * (0 + 4 * deriv (deriv (deriv (asymFn Γ))) 0) =
        16 * deriv (deriv (deriv (asymFn Γ))) 0 := by ring
    rwa [hval] at hm
  have hC_hasDeriv : HasDerivAt (conservedC Γ)
      (3 * (deriv (asymFn Γ) 0 * tauDeriv2 Γ (asymFn Γ) 0 +
          asymFn Γ 0 * (16 * deriv (deriv (deriv (asymFn Γ))) 0))
        - 2 * tauDeriv Γ (asymFn Γ) 0 * (4 * deriv (deriv (asymFn Γ)) 0)
        + 288 * blaschkeMin Γ * (2 * asymFn Γ 0 * deriv (asymFn Γ) 0) /
          (1 - (asymFn Γ 0) ^ 2) ^ 2) 0 := by
    have hq_d := ((hq_cd.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
    have hterm1 : HasDerivAt (fun θ => 3 * asymFn Γ θ * tauDeriv2 Γ (asymFn Γ) θ)
        (3 * (deriv (asymFn Γ) 0 * tauDeriv2 Γ (asymFn Γ) 0 +
          asymFn Γ 0 * (16 * deriv (deriv (deriv (asymFn Γ))) 0))) 0 := by
      have h : HasDerivAt (fun θ => 3 * asymFn Γ θ * tauDeriv2 Γ (asymFn Γ) θ) _ 0 :=
        (hq_d.const_mul 3).mul htau2_d0
      have hval : 3 * deriv (asymFn Γ) 0 * tauDeriv2 Γ (asymFn Γ) 0 +
          3 * asymFn Γ 0 * (16 * deriv (deriv (deriv (asymFn Γ))) 0) =
          3 * (deriv (asymFn Γ) 0 * tauDeriv2 Γ (asymFn Γ) 0 +
            asymFn Γ 0 * (16 * deriv (deriv (deriv (asymFn Γ))) 0)) := by ring
      rwa [hval] at h
    have htau1_has : HasDerivAt (tauDeriv Γ (asymFn Γ)) (4 * deriv (deriv (asymFn Γ)) 0) 0 := by
      have hcd1 : ContDiff ℝ 2 (tauDeriv Γ (asymFn Γ)) :=
        ((hw_cd.of_le (by norm_num)).pow 2).mul hq1_cd
      have h := (hcd1.differentiable (by norm_num)).differentiableAt (x := 0).hasDerivAt
      rwa [htau1_d0] at h
    have hterm2 : HasDerivAt (fun θ => (tauDeriv Γ (asymFn Γ) θ) ^ 2)
        (2 * tauDeriv Γ (asymFn Γ) 0 * (4 * deriv (deriv (asymFn Γ)) 0)) 0 := by
      have h : HasDerivAt (fun θ => (tauDeriv Γ (asymFn Γ) θ) ^ 2)
          (2 * tauDeriv Γ (asymFn Γ) 0 ^ (2 - 1) * (4 * deriv (deriv (asymFn Γ)) 0)) 0 :=
        htau1_has.pow 2
      have hval : 2 * tauDeriv Γ (asymFn Γ) 0 ^ (2 - 1) * (4 * deriv (deriv (asymFn Γ)) 0) =
          2 * tauDeriv Γ (asymFn Γ) 0 * (4 * deriv (deriv (asymFn Γ)) 0) := by ring
      rwa [hval] at h
    have hterm3 : HasDerivAt (fun θ => 288 * blaschkeMin Γ / (1 - (asymFn Γ θ) ^ 2))
        (288 * blaschkeMin Γ * (2 * asymFn Γ 0 * deriv (asymFn Γ) 0) /
          (1 - (asymFn Γ 0) ^ 2) ^ 2) 0 := by
      have hden : HasDerivAt (fun θ => 1 - (asymFn Γ θ) ^ 2) (-(2 * asymFn Γ 0 * deriv (asymFn Γ) 0)) 0 := by
        have h : HasDerivAt (fun θ => 1 - (asymFn Γ θ) ^ 2) (0 - 2 * asymFn Γ 0 ^ (2 - 1) * deriv (asymFn Γ) 0) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hq_d.pow 2)
        have hval : 0 - 2 * asymFn Γ 0 ^ (2 - 1) * deriv (asymFn Γ) 0 =
            -(2 * asymFn Γ 0 * deriv (asymFn Γ) 0) := by ring
        rwa [hval] at h
      have hdiv : HasDerivAt (fun θ => 288 * blaschkeMin Γ / (1 - (asymFn Γ θ) ^ 2)) _ 0 :=
        (hasDerivAt_const (0 : ℝ) (288 * blaschkeMin Γ)).div hden h1mq_ne
      have hval : (0 * (1 - asymFn Γ 0 ^ 2) - 288 * blaschkeMin Γ * -(2 * asymFn Γ 0 * deriv (asymFn Γ) 0)) /
            (1 - asymFn Γ 0 ^ 2) ^ 2 =
          288 * blaschkeMin Γ * (2 * asymFn Γ 0 * deriv (asymFn Γ) 0) /
            (1 - asymFn Γ 0 ^ 2) ^ 2 := by ring
      rwa [hval] at hdiv
    exact (hterm1.sub hterm2).add hterm3
  rw [hC_hasDeriv.deriv, htau1_0, htau2_0, hfmin_eq]
  field_simp [h1mq_ne] at hq_ode ⊢
  linarith

/-- Pointwise `GL_+(2, ℝ)` normalization at an arbitrary angle `θ₀`: builds `M` with `det M > 0`
sending `Γ` to a `C^5` commuting oval `Γ' = M '' Γ` normalized at `0` (`h̃'(0) = 1`, `h̃''(0) = 0`,
`R̃'(0) = 1`) and mapping `θ₀` to `0`. -/
lemma exists_normalizing_equiv {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) (θ₀ : ℝ) :
    ∃ M : Plane ≃ₗ[ℝ] Plane,
      0 < LinearMap.det M.toLinearMap ∧
      IsCkOval 5 (M '' Γ) ∧
      HasConjugateCommutativity (M '' Γ) ∧
      invTranspose M (eVec θ₀) = ‖invTranspose M (eVec θ₀)‖ • eVec 0 ∧
      halfWidth (M '' Γ) 0 = 1 ∧
      deriv (halfWidth (M '' Γ)) 0 = 0 ∧
      Rtilde (M '' Γ) 0 = 1 := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  have hsupp_cd : ContDiff ℝ 5 (supportFn Γ) := hreg.2.1
  have hR_pos : ∀ θ, 0 < radiusCurv Γ θ := hreg.2.2.2.2.2.2.2.1
  have hw_cd : ContDiff ℝ 5 (widthFn Γ) := hsetup.2.2.1
  have hw_pos : ∀ θ, 0 < widthFn Γ θ := hsetup.2.2.2.1
  set h0 := halfWidth Γ θ₀
  set m0 := shearFn Γ θ₀
  set Rt0 := Rtilde Γ θ₀
  have hh0_pos : 0 < h0 := halfWidth_pos hΓ.1 θ₀
  have hRt0_pos : 0 < Rt0 := by
    unfold Rt0 Rtilde Rplus Rminus; linarith [hR_pos θ₀, hR_pos (θ₀ + Real.pi)]
  set α0 := (Real.sqrt (h0 * Rt0))⁻¹
  have hα0_pos : 0 < α0 := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hh0_pos hRt0_pos))
  let Mlin : Plane →ₗ[ℝ] Plane :=
    { toFun := fun x => mkPlane (⟪x, eVec θ₀⟫ / h0) (α0 * (⟪x, tVec θ₀⟫ - m0 * ⟪x, eVec θ₀⟫))
      map_add' := fun x y => by
        apply plane_ext_iff.mpr
        simp only [mkPlane, inner_add_left, PiLp.add_apply, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> ring
      map_smul' := fun c x => by
        apply plane_ext_iff.mpr
        simp only [mkPlane, inner_smul_left, conj_trivial, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> ring }
  let Minv_lin : Plane →ₗ[ℝ] Plane :=
    { toFun := fun y => (h0 * y 0) • eVec θ₀ + (α0⁻¹ * y 1 + m0 * h0 * y 0) • tVec θ₀
      map_add' := fun x y => by simp only [PiLp.add_apply]; module
      map_smul' := fun c x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hM_right : Mlin.comp Minv_lin = LinearMap.id := by
    apply LinearMap.ext; intro y; apply plane_ext_iff.mpr
    constructor
    · change ⟪(h0 * y 0) • eVec θ₀ + (α0⁻¹ * y 1 + m0 * h0 * y 0) • tVec θ₀, eVec θ₀⟫ / h0 = y 0
      rw [inner_add_left, inner_smul_left, inner_smul_left, eVec_inner_self, tVec_inner_eVec,
        conj_trivial, mul_one, mul_zero, add_zero]
      exact mul_div_cancel_left₀ _ (ne_of_gt hh0_pos)
    · change α0 * (⟪(h0 * y 0) • eVec θ₀ + (α0⁻¹ * y 1 + m0 * h0 * y 0) • tVec θ₀, tVec θ₀⟫ -
          m0 * ⟪(h0 * y 0) • eVec θ₀ + (α0⁻¹ * y 1 + m0 * h0 * y 0) • tVec θ₀, eVec θ₀⟫) = y 1
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_left, eVec_inner_self, eVec_inner_tVec, tVec_inner_self, tVec_inner_eVec]
      simp only [conj_trivial]
      field_simp [ne_of_gt hα0_pos]; ring
  have hM_left : Minv_lin.comp Mlin = LinearMap.id := by
    apply LinearMap.ext; intro x
    change (h0 * (⟪x, eVec θ₀⟫ / h0)) • eVec θ₀ +
      (α0⁻¹ * (α0 * (⟪x, tVec θ₀⟫ - m0 * ⟪x, eVec θ₀⟫)) + m0 * h0 * (⟪x, eVec θ₀⟫ / h0)) • tVec θ₀ = x
    have h1 : h0 * (⟪x, eVec θ₀⟫ / h0) = ⟪x, eVec θ₀⟫ := mul_div_cancel₀ _ (ne_of_gt hh0_pos)
    have h2 : α0⁻¹ * (α0 * (⟪x, tVec θ₀⟫ - m0 * ⟪x, eVec θ₀⟫)) + m0 * h0 * (⟪x, eVec θ₀⟫ / h0) =
        ⟪x, tVec θ₀⟫ := by
      field_simp [ne_of_gt hα0_pos, ne_of_gt hh0_pos]; ring
    rw [h1, h2]
    exact (plane_decomp x θ₀).symm
  let M : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofLinearMap Mlin Minv_lin hM_right hM_left
  have hM_apply : ∀ x, M x = mkPlane (⟪x, eVec θ₀⟫ / h0) (α0 * (⟪x, tVec θ₀⟫ - m0 * ⟪x, eVec θ₀⟫)) :=
    fun _ => rfl
  have hdet_eq : LinearMap.det M.toLinearMap = α0 / h0 := by
    have h1 := det2_linearMap_apply M.toLinearMap (eVec θ₀) (tVec θ₀)
    rw [det2_eVec_tVec, mul_one] at h1
    rw [← h1]
    have hMe : M (eVec θ₀) = mkPlane (1 / h0) (-α0 * m0) := by
      rw [hM_apply, eVec_inner_self, eVec_inner_tVec]; apply plane_ext_iff.mpr; simp [mkPlane]
    have hMt : M (tVec θ₀) = mkPlane 0 α0 := by
      rw [hM_apply, tVec_inner_eVec, tVec_inner_self]; apply plane_ext_iff.mpr; simp [mkPlane]
    change det2 (M (eVec θ₀)) (M (tVec θ₀)) = α0 / h0
    rw [hMe, hMt]; unfold det2; simp [mkPlane]; ring
  have hdet_pos : 0 < LinearMap.det M.toLinearMap := by rw [hdet_eq]; exact div_pos hα0_pos hh0_pos
  set Γ' : Set Plane := M '' Γ
  have hOval' : IsOval Γ' := isOval_affine_image hΓ.1 M.toAffineEquiv
  have hΓ' : IsCkOval 5 Γ' := by
    refine ⟨hOval', ?_⟩
    rcases hΓ.2 with ⟨p⟩
    refine ⟨⟨p.L, p.hL, fun t => M (p.γ t), fun t => by simp [p.periodic t],
      M.toContinuousLinearMap.contDiff.comp p.contDiff, fun s => ?_, ?_, ?_⟩⟩
    · have hd : HasDerivAt (fun t => M (p.γ t)) (M (deriv p.γ s)) s :=
        M.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          ((p.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      rw [hd.deriv]
      exact fun h0 => p.regular s (M.injective (h0.trans (map_zero M).symm))
    · change Set.range (M ∘ p.γ) = M '' Γ
      rw [Set.range_comp, p.range_eq]
    · intro s₁ hs1 s₂ hs2 h; exact p.injOn hs1 hs2 (M.injective h)
  have hcomm' : HasConjugateCommutativity Γ' := by
    intro u'
    let u : RP1 := Projectivization.map M.symm.toLinearMap M.symm.injective u'
    have hu'_eq : Projectivization.map M.toLinearMap M.injective u = u' := by
      have h1 : u = Projectivization.mk ℝ (M.symm u'.rep)
          (fun h => u'.rep_nonzero (M.symm.injective (h.trans (map_zero M.symm).symm))) := by
        dsimp only [u]; conv_lhs => rw [← u'.mk_rep]
        exact Projectivization.map_mk M.symm.toLinearMap M.symm.injective u'.rep u'.rep_nonzero
      rw [h1, Projectivization.map_mk]
      simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using u'.mk_rep
    let T : Plane ≃ᵃ[ℝ] Plane := M.toAffineEquiv
    have hconj_map : conjugateDirection Γ' u' =
        Projectivization.map M.toLinearMap M.injective (conjugateDirection Γ u) := by
      rcases conjugateDirection_spec hΓ.1 u with ⟨A, B, hAB, hA, hB, hv⟩
      symm
      rw [← conjugateDirection_eq_iff hOval' u']
      have htang_map : ∀ p, IsTangencyPoint Γ u p → IsTangencyPoint Γ' u' (M p) := by
        intro p hp
        refine ⟨⟨p, hp.1, rfl⟩, fun q hq hsub => ?_⟩
        rcases hq with ⟨q0, hq0, rfl⟩
        have hsub0 : q0 - p ∈ u.submodule := by
          rw [← hu'_eq, ← u.mk_rep, Projectivization.map_mk, Projectivization.submodule_mk,
            Submodule.mem_span_singleton] at hsub
          rcases hsub with ⟨c, hc⟩
          rw [← u.mk_rep, Projectivization.submodule_mk, Submodule.mem_span_singleton]
          refine ⟨c, ?_⟩
          apply M.injective; rw [map_smul, map_sub]; exact hc
        rw [hp.2 q0 hq0 hsub0]
      refine ⟨M A, M B, fun h => hAB (M.injective h), htang_map A hA, htang_map B hB, ?_⟩
      rw [hv, Projectivization.map_mk]; congr 1; simp [map_sub]
    funext ⟨q', hq'⟩
    rcases hq' with ⟨q, hq, rfl⟩
    have hfu' : ∀ (x : Γ), (chordInvolution Γ' u' ⟨M x.1, ⟨x.1, x.2, rfl⟩⟩).1 =
        M (chordInvolution Γ u x).1 := by
      intro x
      have h := chordInvolution_affine_image hΓ.1 T u' x
      have hu_mk : Projectivization.mk ℝ (T.linear.symm u'.rep)
          (by intro h0; apply u'.rep_nonzero; exact T.linear.symm.injective (by simpa using h0)) = u := by
        dsimp only [u, T]; conv_rhs => rw [← u'.mk_rep]
        exact (Projectivization.map_mk M.symm.toLinearMap M.symm.injective u'.rep u'.rep_nonzero).symm
      rw [hu_mk] at h
      exact h
    have hfv' : ∀ (x : Γ), (chordInvolution Γ' (conjugateDirection Γ' u') ⟨M x.1, ⟨x.1, x.2, rfl⟩⟩).1 =
        M (chordInvolution Γ (conjugateDirection Γ u) x).1 := by
      intro x
      have h := chordInvolution_affine_image hΓ.1 T (conjugateDirection Γ' u') x
      have hv_mk : Projectivization.mk ℝ (T.linear.symm (conjugateDirection Γ' u').rep)
          (by intro h0; apply (conjugateDirection Γ' u').rep_nonzero
              exact T.linear.symm.injective (by simpa using h0)) = conjugateDirection Γ u := by
        have h1 : Projectivization.map M.symm.toLinearMap M.symm.injective (conjugateDirection Γ' u') =
            conjugateDirection Γ u := by
          rw [hconj_map]
          conv_lhs => rw [← (conjugateDirection Γ u).mk_rep]
          rw [Projectivization.map_mk, Projectivization.map_mk]
          simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using (conjugateDirection Γ u).mk_rep
        rw [← h1]; dsimp only [T]
        conv_rhs => rw [← (conjugateDirection Γ' u').mk_rep]
        exact (Projectivization.map_mk M.symm.toLinearMap M.symm.injective _ _).symm
      rw [hv_mk] at h
      exact h
    have hstep : ∀ (x : Γ), (chordMap Γ' u' (conjugateDirection Γ' u') ⟨M x.1, ⟨x.1, x.2, rfl⟩⟩).1 =
        M (chordMap Γ u (conjugateDirection Γ u) x).1 := by
      intro x
      simp only [chordMap, Function.comp_apply]
      have h1 : chordInvolution Γ' (conjugateDirection Γ' u') ⟨M x.1, ⟨x.1, x.2, rfl⟩⟩ =
          ⟨M (chordInvolution Γ (conjugateDirection Γ u) x).1,
            ⟨(chordInvolution Γ (conjugateDirection Γ u) x).1,
              (chordInvolution Γ (conjugateDirection Γ u) x).2, rfl⟩⟩ :=
        Subtype.ext (hfv' x)
      rw [h1]
      exact hfu' (chordInvolution Γ (conjugateDirection Γ u) x)
    apply Subtype.ext
    simp only [Function.comp_apply, id_eq]
    have h1 : chordMap Γ' u' (conjugateDirection Γ' u') ⟨M q, ⟨q, hq, rfl⟩⟩ =
        ⟨M (chordMap Γ u (conjugateDirection Γ u) ⟨q, hq⟩).1,
          ⟨(chordMap Γ u (conjugateDirection Γ u) ⟨q, hq⟩).1,
            (chordMap Γ u (conjugateDirection Γ u) ⟨q, hq⟩).2, rfl⟩⟩ :=
      Subtype.ext (hstep ⟨q, hq⟩)
    rw [h1, hstep (chordMap Γ u (conjugateDirection Γ u) ⟨q, hq⟩)]
    have h2 := congrFun (hcomm u) ⟨q, hq⟩
    simp only [Function.comp_apply, id_eq] at h2
    rw [h2]
  rcases linear_image_geometry hΓ.1 (hsupp_cd.of_le (by norm_num)) M hdet_pos with
    ⟨_, _, hμ_pi, hpoint⟩
  have hcompat0 : ∀ x : Plane, ⟪x, eVec θ₀⟫ = h0 * ⟪M x, eVec 0⟫ := by
    intro x
    have hMx0 : ⟪M x, eVec 0⟫ = ⟪x, eVec θ₀⟫ / h0 := by
      rw [hM_apply, inner_plane_eq]; simp [mkPlane, eVec_apply_zero, eVec_apply_one]
    rw [hMx0, mul_div_cancel₀ _ (ne_of_gt hh0_pos)]
  have hsp0 := invTranspose_eVec_eq_smul M hh0_pos hcompat0
  have hμ0 : ‖invTranspose M (eVec θ₀)‖ = h0 := hsp0.2.symm
  have hξ0 : invTranspose M (eVec θ₀) = ‖invTranspose M (eVec θ₀)‖ • eVec 0 := by
    rw [hμ0]; exact hsp0.1
  have hpt0 := hpoint θ₀ 0 hξ0
  have hξ0_pi : invTranspose M (eVec (θ₀ + Real.pi)) =
      ‖invTranspose M (eVec (θ₀ + Real.pi))‖ • eVec (0 + Real.pi) := by
    rw [hμ_pi θ₀, eVec_add_pi, eVec_add_pi, map_neg, smul_neg]
    congr 1
  have hpt0_pi := hpoint (θ₀ + Real.pi) (0 + Real.pi) hξ0_pi
  have hh'0 : halfWidth Γ' 0 = 1 := by
    rw [hpt0.2.2.2.1, hμ0, div_self (ne_of_gt hh0_pos)]
  have hdh'0 : deriv (halfWidth Γ') 0 = 0 := by
    have hsym' : symCurve Γ' 0 = eVec 0 := by
      unfold symCurve
      rw [hpt0.2.1, hpt0_pi.2.1, ← map_sub, ← map_smul]
      change M (symCurve Γ θ₀) = eVec 0
      rw [hM_apply, symCurve_eq_halfWidth_decomp hΓ.1 θ₀]
      have hw_diff : DifferentiableAt ℝ (widthFn Γ) θ₀ :=
        (hw_cd.differentiable (by norm_num)).differentiableAt
      have hdhw : deriv (halfWidth Γ) θ₀ = deriv (widthFn Γ) θ₀ / 2 :=
        (hw_diff.hasDerivAt.div_const 2).deriv
      have hi1 : ⟪halfWidth Γ θ₀ • eVec θ₀ + deriv (halfWidth Γ) θ₀ • tVec θ₀, eVec θ₀⟫ = h0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, eVec_inner_self, tVec_inner_eVec]
        simp only [conj_trivial, mul_one, mul_zero, add_zero]
        rfl
      have hi2 : ⟪halfWidth Γ θ₀ • eVec θ₀ + deriv (halfWidth Γ) θ₀ • tVec θ₀, tVec θ₀⟫ =
          deriv (widthFn Γ) θ₀ / 2 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, eVec_inner_tVec, tVec_inner_self]
        simp only [conj_trivial, mul_zero, mul_one, zero_add, hdhw]
      rw [hi1, hi2]
      apply plane_ext_iff.mpr
      constructor
      · change h0 / h0 = Real.cos 0; rw [div_self (ne_of_gt hh0_pos), Real.cos_zero]
      · change α0 * (deriv (widthFn Γ) θ₀ / 2 - m0 * h0) = Real.sin 0
        rw [Real.sin_zero]
        have hm_eq : m0 * h0 = deriv (widthFn Γ) θ₀ / 2 := by
          simp only [m0, shearFn, h0, halfWidth]
          field_simp [ne_of_gt (hw_pos θ₀)]
        rw [hm_eq, sub_self, mul_zero]
    have hdecomp' := symCurve_eq_halfWidth_decomp hOval' 0
    rw [hsym', hh'0, one_smul] at hdecomp'
    have hzero : deriv (halfWidth Γ') 0 • tVec 0 = 0 := by
      have := congrArg (fun v => v - eVec 0) hdecomp'
      simpa using this.symm
    exact (smul_eq_zero.mp hzero).resolve_right (tVec_ne_zero 0)
  have hRt'0 : Rtilde Γ' 0 = 1 := by
    unfold Rtilde Rplus Rminus
    rw [hpt0.2.2.2.2, hpt0_pi.2.2.2.2, hμ_pi θ₀, hμ0]
    have hα_sq : α0 ^ 2 = (h0 * Rt0)⁻¹ := by
      simp only [α0, inv_pow, Real.sq_sqrt (le_of_lt (mul_pos hh0_pos hRt0_pos))]
    have h1 : (LinearMap.det M.toLinearMap ^ 2 * h0 ^ 3 * radiusCurv Γ θ₀ +
        LinearMap.det M.toLinearMap ^ 2 * h0 ^ 3 * radiusCurv Γ (θ₀ + Real.pi)) / 2 =
        LinearMap.det M.toLinearMap ^ 2 * h0 ^ 3 * Rt0 := by
      unfold Rt0 Rtilde Rplus Rminus; ring
    rw [h1, hdet_eq, div_pow, hα_sq]
    field_simp [ne_of_gt hh0_pos, ne_of_gt hRt0_pos]
  exact ⟨M, hdet_pos, hΓ', hcomm', hξ0, hh'0, hdh'0, hRt'0⟩

/-- **Proposition 5.2 (Global conservation law):** `C(θ) := 3 q q̈ - q̇² + 288 f_min / (1 - q²)`
is constant on `ℝ`, given Lemmas 3.1 and 3.3. -/
theorem prop_5_2_of_local_invariants
    (h31_3 : Lem31Order3Hyp) (h31_5 : Lem31Order5Hyp) (h33 : Lem33Hyp)
    {Γ : Set Plane} (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) :
    ∃ K₀ : ℝ, ∀ θ : ℝ, conservedC Γ θ = K₀ := by
  have hreg := lem_2_1_regularity_proved hΓ hcomm
  have hsetup := claim_sec2_setup_properties_proved hΓ hcomm
  have hsupp_cd : ContDiff ℝ 5 (supportFn Γ) := hreg.2.1
  have hR_pos : ∀ θ, 0 < radiusCurv Γ θ := hreg.2.2.2.2.2.2.2.1
  have hw_cd : ContDiff ℝ 5 (widthFn Γ) := hsetup.2.2.1
  have hq_cd : ContDiff ℝ 3 (asymFn Γ) := hsetup.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_bd : ∀ θ, -1 < asymFn Γ θ ∧ asymFn Γ θ < 1 := hsetup.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC_cd : ContDiff ℝ 1 (conservedC Γ) := by
    have hq1_cd : ContDiff ℝ 2 (deriv (asymFn Γ)) := (contDiff_succ_iff_deriv.mp hq_cd).2.2
    have ht1_cd : ContDiff ℝ 2 (tauDeriv Γ (asymFn Γ)) :=
      ((hw_cd.of_le (by norm_num)).pow 2).mul hq1_cd
    have ht1_d_cd : ContDiff ℝ 1 (deriv (tauDeriv Γ (asymFn Γ))) := (contDiff_succ_iff_deriv.mp ht1_cd).2.2
    have ht2_cd : ContDiff ℝ 1 (tauDeriv2 Γ (asymFn Γ)) :=
      ((hw_cd.of_le (by norm_num)).pow 2).mul ht1_d_cd
    have hden_cd : ContDiff ℝ 1 (fun θ => 1 - (asymFn Γ θ) ^ 2) :=
      contDiff_const.sub ((hq_cd.of_le (by norm_num)).pow 2)
    have hden_ne : ∀ θ, 1 - (asymFn Γ θ) ^ 2 ≠ 0 := fun θ => by have hb := hq_bd θ; nlinarith
    exact (((contDiff_const.mul (hq_cd.of_le (by norm_num))).mul ht2_cd).sub
      ((ht1_cd.of_le (by norm_num)).pow 2)).add (contDiff_const.div hden_cd hden_ne)
  have hderiv_zero : ∀ θ₀ : ℝ, deriv (conservedC Γ) θ₀ = 0 := by
    intro θ₀
    rcases exists_normalizing_equiv hΓ hcomm θ₀ with
      ⟨M, hdet_pos, hΓ', hcomm', hξ0, hh'0, hdh'0, hRt'0⟩
    set d := LinearMap.det M.toLinearMap
    set Γ' : Set Plane := M '' Γ
    have hC'_d0 : deriv (conservedC Γ') 0 = 0 :=
      deriv_conservedC_zero_of_normalized h31_3 h31_5 h33 hΓ' hcomm' hh'0 hdh'0 hRt'0
    rcases linear_image_geometry hΓ.1 (hsupp_cd.of_le (by norm_num)) M hdet_pos with
      ⟨_, hμ_pos, hμ_pi, hpoint⟩
    let μ : ℝ → ℝ := fun φ => ‖invTranspose M (eVec φ)‖
    let ξ : ℝ → Plane := fun t => (μ t)⁻¹ • invTranspose M (eVec t)
    have hL_cd : ContDiff ℝ 3 (fun t => invTranspose M (eVec t)) := by
      have he_cd : ContDiff ℝ 3 eVec := by
        have hcomb : eVec = fun t => Real.cos t • mkPlane 1 0 + Real.sin t • mkPlane 0 1 := by
          ext t i; fin_cases i <;> simp [eVec, mkPlane]
        rw [hcomb]
        exact ((Real.contDiff_cos.of_le le_top).smul contDiff_const).add
          ((Real.contDiff_sin.of_le le_top).smul contDiff_const)
      exact (invTranspose M).toContinuousLinearMap.contDiff.comp he_cd
    have hμ_cd : ContDiff ℝ 3 μ := by
      have heq : μ = fun t => Real.sqrt ⟪invTranspose M (eVec t), invTranspose M (eVec t)⟫ := by
        ext t; simp [μ, Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      exact (hL_cd.inner ℝ hL_cd).sqrt fun t => by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (ne_of_gt (hμ_pos t))
    have hξ_cd : ContDiff ℝ 3 ξ := (hμ_cd.inv (fun t => ne_of_gt (hμ_pos t))).smul hL_cd
    have hξ_norm : ∀ t, ‖ξ t‖ = 1 := fun t => by
      dsimp only [ξ, μ]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hμ_pos t)]
      exact inv_mul_cancel₀ (ne_of_gt (hμ_pos t))
    have hξ_at : ξ θ₀ = eVec 0 := by
      calc ξ θ₀ = (μ θ₀)⁻¹ • invTranspose M (eVec θ₀) := rfl
        _ = (μ θ₀)⁻¹ • (μ θ₀ • eVec 0) := by rw [hξ0]
        _ = eVec 0 := inv_smul_smul₀ (ne_of_gt (hμ_pos θ₀)) _
    let θhat : ℝ → ℝ := fun t => Real.arcsin ⟪ξ t, tVec 0⟫
    have hθhat0 : θhat θ₀ = 0 := by simp [θhat, hξ_at, eVec_inner_tVec]
    have hθhat_cd : ContDiffAt ℝ 3 θhat θ₀ := by
      have hg_cd : ContDiffAt ℝ 3 (fun t => ⟪ξ t, tVec 0⟫) θ₀ :=
        hξ_cd.contDiffAt.inner ℝ contDiffAt_const
      have h0 : ⟪ξ θ₀, tVec 0⟫ = 0 := by rw [hξ_at, eVec_inner_tVec]
      have harc : ContDiffAt ℝ 3 Real.arcsin ⟪ξ θ₀, tVec 0⟫ := by
        rw [h0]; exact contDiffAt_arcsin_zero
      exact ContDiffAt.comp (g := Real.arcsin) θ₀ harc hg_cd
    have hθhat_eVec : ∀ᶠ t in 𝓝 θ₀, eVec (θhat t) = ξ t := by
      have hcont : ContinuousAt (fun t => ⟪ξ t, eVec 0⟫) θ₀ :=
        (hξ_cd.continuous.inner continuous_const).continuousAt
      have hpos0 : 0 < ⟪ξ θ₀, eVec 0⟫ := by rw [hξ_at, eVec_inner_self]; norm_num
      filter_upwards [hcont.eventually (Ioi_mem_nhds hpos0)] with t ht
      set a := ⟪ξ t, eVec 0⟫
      set b := ⟪ξ t, tVec 0⟫
      have hpyth : a ^ 2 + b ^ 2 = 1 := by
        have hdecomp : ξ t = a • eVec 0 + b • tVec 0 := plane_decomp (ξ t) 0
        have h1 : (1 : ℝ) = ⟪ξ t, ξ t⟫ := by rw [real_inner_self_eq_norm_sq, hξ_norm t]; norm_num
        rw [h1]
        conv_rhs => rw [hdecomp]
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          eVec_inner_self, tVec_inner_self, eVec_inner_tVec, tVec_inner_eVec]
        simp only [conj_trivial]; ring
      have hb_le : |b| ≤ 1 := by
        have : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
        have := Real.sqrt_le_sqrt this
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
      have hsin : Real.sin (Real.arcsin b) = b := Real.sin_arcsin (abs_le.mp hb_le).1 (abs_le.mp hb_le).2
      have hcos : Real.cos (Real.arcsin b) = a := by
        rw [Real.cos_arcsin]
        have hsub : 1 - b ^ 2 = a ^ 2 := by linarith
        rw [hsub, Real.sqrt_sq (le_of_lt ht)]
      have hadd := eVec_add 0 (Real.arcsin b)
      rw [zero_add, hcos, hsin] at hadd
      rw [hadd]
      exact (plane_decomp (ξ t) 0).symm
    have hfmin_scale : blaschkeMin Γ' = d ^ 2 * blaschkeMin Γ := by
      have hrange : Set.range (blaschkeFn Γ') = (fun x => d ^ 2 * x) '' Set.range (blaschkeFn Γ) := by
        ext y
        constructor
        · rintro ⟨ψ, rfl⟩
          have hsurj : Function.Surjective (invTranspose M) :=
            LinearMap.injective_iff_surjective.mp (invTranspose_injective M)
          rcases hsurj (eVec ψ) with ⟨v, hv⟩
          have hv_ne : v ≠ 0 := fun h0 => eVec_ne_zero ψ (by rw [← hv, h0, map_zero])
          rcases exists_eVec_of_ne_zero hv_ne with ⟨φ, hv_eq⟩
          have hrv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
          have hξφ : invTranspose M (eVec φ) = ‖invTranspose M (eVec φ)‖ • eVec ψ := by
            have h1 : ‖v‖ • invTranspose M (eVec φ) = eVec ψ := by rw [← map_smul, ← hv_eq, hv]
            have h2 : invTranspose M (eVec φ) = ‖v‖⁻¹ • eVec ψ := by
              rw [← h1, inv_smul_smul₀ (ne_of_gt hrv_pos)]
            have hnorm : ‖invTranspose M (eVec φ)‖ = ‖v‖⁻¹ := by
              rw [h2, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrv_pos)]
            rwa [← hnorm] at h2
          have hpt_φ := hpoint φ ψ hξφ
          have hξφ_pi : invTranspose M (eVec (φ + Real.pi)) =
              ‖invTranspose M (eVec (φ + Real.pi))‖ • eVec (ψ + Real.pi) := by
            rw [hμ_pi φ, eVec_add_pi, eVec_add_pi, map_neg, smul_neg]; congr 1
          have hpt_φpi := hpoint (φ + Real.pi) (ψ + Real.pi) hξφ_pi
          refine ⟨blaschkeFn Γ φ, Set.mem_range_self φ, ?_⟩
          unfold blaschkeFn Rtilde Rplus Rminus
          rw [hpt_φ.2.2.2.2, hpt_φpi.2.2.2.2, hμ_pi φ, hpt_φ.2.2.2.1]
          field_simp [ne_of_gt (hμ_pos φ)]; ring
        · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
          rcases exists_eVec_of_ne_zero (invTranspose_ne_zero M (eVec_ne_zero φ)) with ⟨ψ, hξφ⟩
          have hpt_φ := hpoint φ ψ hξφ
          have hξφ_pi : invTranspose M (eVec (φ + Real.pi)) =
              ‖invTranspose M (eVec (φ + Real.pi))‖ • eVec (ψ + Real.pi) := by
            rw [hμ_pi φ, eVec_add_pi, eVec_add_pi, map_neg, smul_neg]; congr 1
          have hpt_φpi := hpoint (φ + Real.pi) (ψ + Real.pi) hξφ_pi
          refine ⟨ψ, ?_⟩
          unfold blaschkeFn Rtilde Rplus Rminus
          rw [hpt_φ.2.2.2.2, hpt_φpi.2.2.2.2, hμ_pi φ, hpt_φ.2.2.2.1]
          field_simp [ne_of_gt (hμ_pos φ)]; ring
      unfold blaschkeMin
      rw [hrange]
      have hne : (Set.range (blaschkeFn Γ)).Nonempty := Set.range_nonempty _
      have hf_pos_all : ∀ φ, 0 < blaschkeFn Γ φ := hsetup.2.2.2.2.2.2.2.2.2.1
      have hbdd : BddBelow (Set.range (blaschkeFn Γ)) :=
        ⟨0, by rintro _ ⟨φ, rfl⟩; exact le_of_lt (hf_pos_all φ)⟩
      have hd2_pos : 0 < d ^ 2 := pow_pos hdet_pos 2
      have hbdd_img : BddBelow ((fun x => d ^ 2 * x) '' Set.range (blaschkeFn Γ)) :=
        ⟨0, by rintro _ ⟨x, ⟨φ, rfl⟩, rfl⟩; exact mul_nonneg (le_of_lt hd2_pos) (le_of_lt (hf_pos_all φ))⟩
      apply le_antisymm
      · rw [← div_le_iff₀' hd2_pos]
        apply le_csInf hne
        rintro x hx
        rw [div_le_iff₀' hd2_pos]
        exact csInf_le hbdd_img (Set.mem_image_of_mem _ hx)
      · apply le_csInf (hne.image _)
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) (le_of_lt hd2_pos)
    have hθhat_cd_ev : ∀ᶠ t in 𝓝 θ₀, ContDiffAt ℝ 3 θhat t := hθhat_cd.eventually (by norm_num)
    have hθhat_eVec_ev : ∀ᶠ t in 𝓝 θ₀, (fun s => eVec (θhat s)) =ᶠ[𝓝 t] ξ :=
      eventually_eventually_nhds.mpr hθhat_eVec
    have hθhat_d_ev : ∀ᶠ t in 𝓝 θ₀, deriv θhat t = d⁻¹ / (μ t) ^ 2 := by
      filter_upwards [hθhat_cd_ev, hθhat_eVec, hθhat_eVec_ev] with t ht_cd ht_ev ht_nhds
      have hd_lhs : HasDerivAt (fun s => eVec (θhat s)) (deriv θhat t • tVec (θhat t)) t :=
        (hasDerivAt_eVec (θhat t)).scomp t ((ht_cd.differentiableAt (by norm_num)).hasDerivAt)
      have hd_ξ : HasDerivAt ξ ((μ t)⁻¹ • invTranspose M (tVec t) +
          deriv (fun s => (μ s)⁻¹) t • invTranspose M (eVec t)) t := by
        have h1 := ((hμ_cd.inv (fun s => ne_of_gt (hμ_pos s))).differentiable (by norm_num)).differentiableAt (x := t)
        have h2 := (invTranspose M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_eVec t)
        exact h1.hasDerivAt.smul h2
      have hsame := (hd_lhs.congr_of_eventuallyEq ht_nhds.symm).unique hd_ξ
      have hdet_eq := congrArg (fun w => det2 (eVec (θhat t)) w) hsame
      rw [det2_smul_right, det2_eVec_tVec, mul_one, det2_add_right, det2_smul_right, det2_smul_right] at hdet_eq
      rw [ht_ev] at hdet_eq
      simp only [ξ, det2_smul_left, det2_self, mul_zero, add_zero, det2_invTranspose,
        det2_eVec_tVec, mul_one] at hdet_eq
      rw [hdet_eq]; ring
    have hsetup' := claim_sec2_setup_properties_proved hΓ' hcomm'
    have hq'_cd : ContDiff ℝ 3 (asymFn Γ') := hsetup'.2.2.2.2.2.2.2.2.2.2.2.1
    have hw'_cd : ContDiff ℝ 5 (widthFn Γ') := hsetup'.2.2.1
    have hq'_bd : ∀ θ, -1 < asymFn Γ' θ ∧ asymFn Γ' θ < 1 := hsetup'.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hq_ev : (fun t => asymFn Γ' (θhat t)) =ᶠ[𝓝 θ₀] asymFn Γ := by
      filter_upwards [hθhat_eVec] with t ht
      have hξt : invTranspose M (eVec t) = ‖invTranspose M (eVec t)‖ • eVec (θhat t) := by
        simp only [ξ, μ] at ht; rw [ht, smul_inv_smul₀ (ne_of_gt (hμ_pos t))]
      have hpt_t := hpoint t (θhat t) hξt
      have hξt_pi : invTranspose M (eVec (t + Real.pi)) =
          ‖invTranspose M (eVec (t + Real.pi))‖ • eVec (θhat t + Real.pi) := by
        rw [hμ_pi t, eVec_add_pi, eVec_add_pi, map_neg, smul_neg]; congr 1
      have hpt_tpi := hpoint (t + Real.pi) (θhat t + Real.pi) hξt_pi
      unfold asymFn Rplus Rminus
      rw [hpt_t.2.2.2.2, hpt_tpi.2.2.2.2, hμ_pi t]
      have hμ_ne : ‖invTranspose M (eVec t)‖ ≠ 0 := ne_of_gt (hμ_pos t)
      have hd_ne : d ≠ 0 := ne_of_gt hdet_pos
      have hsum_ne : radiusCurv Γ (t + Real.pi) + radiusCurv Γ t ≠ 0 :=
        ne_of_gt (add_pos (hR_pos (t + Real.pi)) (hR_pos t))
      have hden_ne : d ^ 2 * ‖invTranspose M (eVec t)‖ ^ 3 * radiusCurv Γ (t + Real.pi) +
          d ^ 2 * ‖invTranspose M (eVec t)‖ ^ 3 * radiusCurv Γ t ≠ 0 := by
        have : d ^ 2 * ‖invTranspose M (eVec t)‖ ^ 3 * radiusCurv Γ (t + Real.pi) +
            d ^ 2 * ‖invTranspose M (eVec t)‖ ^ 3 * radiusCurv Γ t =
            d ^ 2 * ‖invTranspose M (eVec t)‖ ^ 3 * (radiusCurv Γ (t + Real.pi) + radiusCurv Γ t) := by ring
        rw [this]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_ne) (pow_ne_zero 3 hμ_ne)) hsum_ne
      rw [div_eq_div_iff hden_ne hsum_ne]; ring
    have hw_ev : ∀ᶠ t in 𝓝 θ₀, widthFn Γ' (θhat t) = widthFn Γ t / μ t := by
      filter_upwards [hθhat_eVec] with t ht
      have hξt : invTranspose M (eVec t) = ‖invTranspose M (eVec t)‖ • eVec (θhat t) := by
        simp only [ξ, μ] at ht; rw [ht, smul_inv_smul₀ (ne_of_gt (hμ_pos t))]
      exact (hpoint t (θhat t) hξt).2.2.1
    have htau1_ev : (fun t => tauDeriv Γ' (asymFn Γ') (θhat t)) =ᶠ[𝓝 θ₀]
        fun t => d * tauDeriv Γ (asymFn Γ) t := by
      have hq_d_ev := Filter.EventuallyEq.deriv hq_ev
      filter_upwards [hq_d_ev, hθhat_cd_ev, hθhat_d_ev, hw_ev] with t hqd ht_cd ht_d hwt
      have hcomp : HasDerivAt (fun s => asymFn Γ' (θhat s)) (deriv (asymFn Γ') (θhat t) * deriv θhat t) t :=
        HasDerivAt.comp (h₂ := asymFn Γ') t
          ((hq'_cd.differentiable (by norm_num)).differentiableAt (x := θhat t)).hasDerivAt
          ((ht_cd.differentiableAt (by norm_num)).hasDerivAt)
      have hchain : deriv (asymFn Γ') (θhat t) * deriv θhat t = deriv (asymFn Γ) t := by
        rw [← hcomp.deriv]; exact hqd
      unfold tauDeriv
      rw [hwt]
      rw [ht_d] at hchain
      have hd_ne : d ≠ 0 := ne_of_gt hdet_pos
      have hμ_ne : μ t ≠ 0 := ne_of_gt (hμ_pos t)
      have hq'_eq : deriv (asymFn Γ') (θhat t) = d * (μ t) ^ 2 * deriv (asymFn Γ) t := by
        field_simp [hd_ne, hμ_ne] at hchain ⊢; linarith
      rw [hq'_eq]; field_simp [hμ_ne]
    have htau2_ev : (fun t => tauDeriv2 Γ' (asymFn Γ') (θhat t)) =ᶠ[𝓝 θ₀]
        fun t => d ^ 2 * tauDeriv2 Γ (asymFn Γ) t := by
      have ht1_d_ev := Filter.EventuallyEq.deriv htau1_ev
      have ht1'_cd : ContDiff ℝ 2 (tauDeriv Γ' (asymFn Γ')) :=
        ((hw'_cd.of_le (by norm_num)).pow 2).mul (contDiff_succ_iff_deriv.mp hq'_cd).2.2
      have ht1_cd : ContDiff ℝ 2 (tauDeriv Γ (asymFn Γ)) :=
        ((hw_cd.of_le (by norm_num)).pow 2).mul (contDiff_succ_iff_deriv.mp hq_cd).2.2
      filter_upwards [ht1_d_ev, hθhat_cd_ev, hθhat_d_ev, hw_ev] with t ht1d ht_cd ht_d hwt
      have hcomp : HasDerivAt (fun s => tauDeriv Γ' (asymFn Γ') (θhat s))
          (deriv (tauDeriv Γ' (asymFn Γ')) (θhat t) * deriv θhat t) t :=
        HasDerivAt.comp (h₂ := tauDeriv Γ' (asymFn Γ')) t
          ((ht1'_cd.differentiable (by norm_num)).differentiableAt (x := θhat t)).hasDerivAt
          ((ht_cd.differentiableAt (by norm_num)).hasDerivAt)
      have hrhs_d : deriv (fun s => d * tauDeriv Γ (asymFn Γ) s) t = d * deriv (tauDeriv Γ (asymFn Γ)) t :=
        (((ht1_cd.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt.const_mul d).deriv
      have hchain : deriv (tauDeriv Γ' (asymFn Γ')) (θhat t) * deriv θhat t =
          d * deriv (tauDeriv Γ (asymFn Γ)) t := by
        rw [← hcomp.deriv, ← hrhs_d]; exact ht1d
      change (widthFn Γ' (θhat t)) ^ 2 * deriv (tauDeriv Γ' (asymFn Γ')) (θhat t) =
        d ^ 2 * ((widthFn Γ t) ^ 2 * deriv (tauDeriv Γ (asymFn Γ)) t)
      rw [hwt]
      rw [ht_d] at hchain
      have hd_ne : d ≠ 0 := ne_of_gt hdet_pos
      have hμ_ne : μ t ≠ 0 := ne_of_gt (hμ_pos t)
      have hval : deriv (tauDeriv Γ' (asymFn Γ')) (θhat t) =
          d ^ 2 * (μ t) ^ 2 * deriv (tauDeriv Γ (asymFn Γ)) t := by
        field_simp [hd_ne, hμ_ne] at hchain ⊢; nlinarith
      rw [hval]; field_simp [hμ_ne]
    have hC_ev : (fun t => conservedC Γ' (θhat t)) =ᶠ[𝓝 θ₀] fun t => d ^ 2 * conservedC Γ t := by
      filter_upwards [hq_ev, htau1_ev, htau2_ev] with t hqt ht1t ht2t
      unfold conservedC
      rw [hqt, ht1t, ht2t, hfmin_scale]
      ring
    have hC'_cd : ContDiff ℝ 1 (conservedC Γ') := by
      have hq1_cd : ContDiff ℝ 2 (deriv (asymFn Γ')) := (contDiff_succ_iff_deriv.mp hq'_cd).2.2
      have ht1_cd : ContDiff ℝ 2 (tauDeriv Γ' (asymFn Γ')) :=
        ((hw'_cd.of_le (by norm_num)).pow 2).mul hq1_cd
      have ht1_d_cd : ContDiff ℝ 1 (deriv (tauDeriv Γ' (asymFn Γ'))) := (contDiff_succ_iff_deriv.mp ht1_cd).2.2
      have ht2_cd : ContDiff ℝ 1 (tauDeriv2 Γ' (asymFn Γ')) :=
        ((hw'_cd.of_le (by norm_num)).pow 2).mul ht1_d_cd
      have hden_cd : ContDiff ℝ 1 (fun θ => 1 - (asymFn Γ' θ) ^ 2) :=
        contDiff_const.sub ((hq'_cd.of_le (by norm_num)).pow 2)
      have hden_ne : ∀ θ, 1 - (asymFn Γ' θ) ^ 2 ≠ 0 := fun θ => by have hb := hq'_bd θ; nlinarith
      exact (((contDiff_const.mul (hq'_cd.of_le (by norm_num))).mul ht2_cd).sub
        ((ht1_cd.of_le (by norm_num)).pow 2)).add (contDiff_const.div hden_cd hden_ne)
    have hlhs : HasDerivAt (fun t => conservedC Γ' (θhat t))
        (deriv (conservedC Γ') (θhat θ₀) * deriv θhat θ₀) θ₀ :=
      HasDerivAt.comp (h₂ := conservedC Γ') θ₀
        ((hC'_cd.differentiable (by norm_num)).differentiableAt (x := θhat θ₀)).hasDerivAt
        ((hθhat_cd.differentiableAt (by norm_num)).hasDerivAt)
    have hrhs : HasDerivAt (fun t => d ^ 2 * conservedC Γ t) (d ^ 2 * deriv (conservedC Γ) θ₀) θ₀ :=
      ((hC_cd.differentiable (by norm_num)).differentiableAt (x := θ₀)).hasDerivAt.const_mul (d ^ 2)
    have heq_d := (hlhs.congr_of_eventuallyEq hC_ev.symm).unique hrhs
    rw [hθhat0, hC'_d0, zero_mul] at heq_d
    exact (mul_eq_zero.mp heq_d.symm).resolve_left (pow_ne_zero 2 (ne_of_gt hdet_pos))
  exact ⟨conservedC Γ 0, fun θ => is_const_of_deriv_eq_zero (hC_cd.differentiable (by norm_num)) hderiv_zero θ 0⟩

end GKT.Proofs
