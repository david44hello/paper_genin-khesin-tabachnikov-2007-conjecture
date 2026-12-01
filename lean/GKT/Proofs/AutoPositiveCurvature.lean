/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Proofs.OvalGeometry
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Arc-Length Parametrization, Gauss Angle Lift, and Automatic Positive Curvature (Lemma 2.1)

Proves:
1. Existence of a `C^k` arc-length parametrization `c` of any `C^k` oval (`k ≥ 2`), with
   invariance of `curvature` under `C²` regular reparametrization.
2. Existence of a positively oriented `C^k` arc-length parametrization and its `C^{k-1}`
   Gauss angle lift `θ(s) = θ₀ + ∫_0^s det2 (c' u) (c'' u) du` satisfying `c'(s) = t(θ(s))`,
   `c(s) = γ(θ(s))`, `θ'(s) = κ(s) ≥ 0`, `StrictMono θ`, and `θ(s + L) = θ(s) + 2π`.
3. **Lemma 2.1 (`lem_2_1_kappa_pos`, `lem_2_1_regularity`)**: commuting conjugate involutions
   force `κ > 0` everywhere already for `C²` ovals; for `C⁵` ovals, `γ(θ) ∈ C⁴`, `h(θ) ∈ C⁵`,
   and `R(θ) = h(θ) + h''(θ) = 1/κ ∈ C³` with `R > 0`.
4. **Coverage C06 (`claim_sec2_setup_properties`)**: regularity and identities for `w, m, u_±, f, q, τ`.
-/

open scoped ContDiff RealInnerProductSpace Topology

namespace GKT.Proofs

/-! ## Section 1: 90-Degree Rotation, Curvature Invariance, and Arc-Length Reparametrization -/

/-- Counterclockwise `+90°` rotation `J(x, y) = (-y, x)`. -/
def rot90 (v : Plane) : Plane := mkPlane (-v 1) (v 0)

lemma rot90_apply_zero (v : Plane) : rot90 v 0 = -v 1 := rfl
lemma rot90_apply_one (v : Plane) : rot90 v 1 = v 0 := rfl

lemma rot90_eVec (θ : ℝ) : rot90 (eVec θ) = tVec θ := by
  rw [plane_ext_iff]; simp [rot90_apply_zero, rot90_apply_one, eVec_apply_zero, eVec_apply_one,
    tVec_apply_zero, tVec_apply_one]

lemma rot90_tVec (θ : ℝ) : rot90 (tVec θ) = -eVec θ := by
  rw [plane_ext_iff]; simp [rot90_apply_zero, rot90_apply_one, eVec_apply_zero, eVec_apply_one,
    tVec_apply_zero, tVec_apply_one]

lemma inner_rot90_self (v : Plane) : ⟪v, rot90 v⟫ = 0 := by
  rw [inner_plane_eq, rot90_apply_zero, rot90_apply_one]; ring

lemma rot90_sub (u v : Plane) : rot90 (u - v) = rot90 u - rot90 v := by
  rw [plane_ext_iff]; simp [rot90_apply_zero, rot90_apply_one]; ring

lemma det2_eq_inner_rot90 (u v : Plane) : det2 u v = ⟪rot90 u, v⟫ := by
  rw [det2, inner_plane_eq, rot90_apply_zero, rot90_apply_one]; ring

/-- If `‖u‖ = 1` and `⟪u, w⟫ = 0`, then `w = det2 u w • rot90 u`. -/
lemma eq_det2_smul_rot90_of_orth {u w : Plane} (hu : ‖u‖ = 1) (horth : ⟪u, w⟫ = 0) :
    w = det2 u w • rot90 u := by
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    rw [← norm_sq_plane u, hu]; norm_num
  rw [inner_plane_eq] at horth
  rw [plane_ext_iff]
  simp only [det2, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]
  constructor
  · linear_combination -w 0 * hsq + u 0 * horth
  · linear_combination -w 1 * hsq + u 1 * horth

/-- A `C^{n+1}` curve `γ : ℝ → Plane` with `deriv γ ≠ 0` has `C^n` speed `‖deriv γ t‖`. -/
lemma contDiff_norm_deriv {n : ℕ} {γ : ℝ → Plane}
    (hcd : ContDiff ℝ (n + 1 : ℕ) γ) (hreg : ∀ t, deriv γ t ≠ 0) :
    ContDiff ℝ (n : ℕ) (fun t => ‖deriv γ t‖) := by
  have hd : ContDiff ℝ (n : ℕ) (deriv γ) := (contDiff_succ_iff_deriv.mp hcd).2.2
  exact hd.norm ℝ hreg

/-- For a `C^{n+1}` function `f : ℝ → ℝ` with `f' > 0` everywhere, if `g` is a
global inverse (`g (f t) = t` and `f (g s) = s`), then `g` is `C^{n+1}` with
`g'(s) = (f'(g s))⁻¹`. -/
lemma contDiff_global_inverse {n : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hf_pos : ∀ t, 0 < deriv f t)
    (hleft : ∀ t, g (f t) = t) (hright : ∀ s, f (g s) = s) :
    ContDiff ℝ (n + 1 : ℕ) g ∧ ∀ s, HasDerivAt g (deriv f (g s))⁻¹ s := by
  have hcd_at : ∀ s : ℝ, ContDiffAt ℝ (n + 1 : ℕ) g s ∧ HasDerivAt g (deriv f (g s))⁻¹ s := by
    intro s
    set t := g s
    have hft : f t = s := hright s
    have hf_at : ContDiffAt ℝ (n + 1 : ℕ) f t := hf.contDiffAt
    have hd_pos : 0 < deriv f t := hf_pos t
    have hd_ne : deriv f t ≠ 0 := ne_of_gt hd_pos
    have hderiv : HasDerivAt f (deriv f t) t :=
      (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f t) hd_ne)
    have hfderiv : HasFDerivAt f (f' : ℝ →L[ℝ] ℝ) t := by
      have h1 := hderiv.hasFDerivAt
      convert h1 using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut, mul_comm]
    have hne0 : ((n + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
    let φ := hf_at.toOpenPartialHomeomorph f hfderiv hne0
    let loc := hf_at.localInverse hfderiv hne0
    have hloc_cd : ContDiffAt ℝ (n + 1 : ℕ) loc s := by
      rw [← hft]; exact hf_at.to_localInverse hfderiv hne0
    have hloc_eq : g =ᶠ[𝓝 s] loc := by
      have hmem : s ∈ φ.target := by
        rw [← hft]; exact hf_at.image_mem_toOpenPartialHomeomorph_target hfderiv hne0
      filter_upwards [φ.open_target.mem_nhds hmem] with y hy
      have hfy : f (loc y) = y := φ.right_inv hy
      calc g y = g (f (loc y)) := by rw [hfy]
        _ = loc y := hleft (loc y)
    have hg_cd : ContDiffAt ℝ (n + 1 : ℕ) g s := hloc_cd.congr_of_eventuallyEq hloc_eq
    have hg_deriv : HasDerivAt g (deriv f t)⁻¹ s := by
      exact HasDerivAt.of_local_left_inverse hg_cd.continuousAt hderiv hd_ne
        (Filter.Eventually.of_forall hright)
    exact ⟨hg_cd, hg_deriv⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun s => (hcd_at s).1, fun s => (hcd_at s).2⟩

/-- Helper: a `C²` function `ℝ → F` has differentiable first derivative. -/
lemma differentiable_deriv_of_contDiff2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) := by
  have h11 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) f := hf
  have hd1 : ContDiff ℝ (1 : ℕ) (deriv f) := (contDiff_succ_iff_deriv.mp h11).2.2
  exact hd1.differentiable (by norm_num)

/-- Invariance of `curvature` under a `C²` reparametrization `c = γ ∘ τ` with `τ' ≠ 0`. -/
lemma curvature_comp {γ : ℝ → Plane} {τ : ℝ → ℝ} {s : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hτ : ContDiff ℝ 2 τ) (hτ' : deriv τ s ≠ 0) :
    curvature (γ ∘ τ) s = curvature γ (τ s) := by
  have hγ_d1 : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγ_d2 : Differentiable ℝ (deriv γ) := differentiable_deriv_of_contDiff2 hγ
  have hτ_d1 : Differentiable ℝ τ := hτ.differentiable (by norm_num)
  have hτ_d2 : Differentiable ℝ (deriv τ) := differentiable_deriv_of_contDiff2 hτ
  have hd1 : ∀ u, deriv (γ ∘ τ) u = deriv τ u • deriv γ (τ u) := by
    intro u
    exact ((hγ_d1 (τ u)).hasDerivAt.scomp u (hτ_d1 u).hasDerivAt).deriv
  have hd2 : deriv (deriv (γ ∘ τ)) s =
      deriv (deriv τ) s • deriv γ (τ s) + (deriv τ s) ^ 2 • deriv (deriv γ) (τ s) := by
    have hfun : deriv (γ ∘ τ) = fun u => deriv τ u • deriv γ (τ u) := funext hd1
    rw [hfun]
    have hA : HasDerivAt (deriv τ) (deriv (deriv τ) s) s := (hτ_d2 s).hasDerivAt
    have hB : HasDerivAt (fun u => deriv γ (τ u)) (deriv τ s • deriv (deriv γ) (τ s)) s :=
      (hγ_d2 (τ s)).hasDerivAt.scomp s (hτ_d1 s).hasDerivAt
    have hprod : HasDerivAt (fun u => deriv τ u • deriv γ (τ u))
        (deriv τ s • (deriv τ s • deriv (deriv γ) (τ s)) + deriv (deriv τ) s • deriv γ (τ s)) s :=
      hA.smul hB
    rw [hprod.deriv, smul_smul, sq]
    abel
  unfold curvature
  rw [hd1 s, hd2, det2_add_right, det2_smul_right, det2_smul_left, det2_self,
    mul_zero, mul_zero, zero_add, det2_smul_right, det2_smul_left, norm_smul, Real.norm_eq_abs, mul_pow]
  have habs_ne : |deriv τ s| ≠ 0 := abs_ne_zero.mpr hτ'
  have hdet_abs : |deriv τ s ^ 2 * (deriv τ s * det2 (deriv γ (τ s)) (deriv (deriv γ) (τ s)))| =
      |deriv τ s| ^ 3 * |det2 (deriv γ (τ s)) (deriv (deriv γ) (τ s))| := by
    rw [abs_mul, abs_mul, abs_pow]; ring
  rw [hdet_abs]
  have hpow_ne : |deriv τ s| ^ 3 ≠ 0 := pow_ne_zero 3 habs_ne
  exact mul_div_mul_left _ _ hpow_ne

/-- Every `C^{n+2}` regular periodic parametrization admits a `C^{n+2}` unit-speed (arc-length)
periodic reparametrization of the same curve `Γ`, preserving curvature pointwise. -/
lemma exists_arclength_param {n : ℕ} {Γ : Set Plane} (p : RegularParam (n + 2 : ℕ) Γ) :
    ∃ (q : RegularParam (n + 2 : ℕ) Γ) (τ : ℝ → ℝ),
      (∀ s, ‖deriv q.γ s‖ = 1) ∧
      ContDiff ℝ (n + 2 : ℕ) τ ∧
      StrictMono τ ∧
      Function.Surjective τ ∧
      (∀ s, 0 < deriv τ s) ∧
      (∀ s, q.γ s = p.γ (τ s)) ∧
      (∀ s, curvature q.γ s = curvature p.γ (τ s)) := by
  have hcd_n2 : ContDiff ℝ ((n + 1) + 1 : ℕ) p.γ := p.contDiff
  have hspeed_cd : ContDiff ℝ (n + 1 : ℕ) (fun t => ‖deriv p.γ t‖) :=
    contDiff_norm_deriv hcd_n2 p.regular
  have hspeed_cont : Continuous (fun t => ‖deriv p.γ t‖) := hspeed_cd.continuous
  have hspeed_pos : ∀ t, 0 < ‖deriv p.γ t‖ := fun t => norm_pos_iff.mpr (p.regular t)
  have hspeed_per : Function.Periodic (fun t => ‖deriv p.γ t‖) p.L := by
    intro t
    have hderiv_per : deriv p.γ (t + p.L) = deriv p.γ t := by
      have hfun : (fun u => p.γ (u + p.L)) = p.γ := funext p.periodic
      have h1 : HasDerivAt (fun u => p.γ (u + p.L)) (deriv p.γ (t + p.L)) t := by
        have := (p.contDiff.differentiable (by norm_num) (t + p.L)).hasDerivAt.scomp t
          ((hasDerivAt_id t).add_const p.L)
        simpa only [Function.comp_def, id_eq, one_smul] using this
      rw [hfun] at h1
      exact h1.deriv.symm
    change ‖deriv p.γ (t + p.L)‖ = ‖deriv p.γ t‖
    rw [hderiv_per]
  let S : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, ‖deriv p.γ u‖
  have hS_deriv : ∀ t, HasDerivAt S ‖deriv p.γ t‖ t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hspeed_cont.intervalIntegrable 0 t)
      (hspeed_cont.stronglyMeasurableAtFilter _ _) hspeed_cont.continuousAt
  have hS_cd : ContDiff ℝ (n + 2 : ℕ) S := by
    have hderiv_eq : deriv S = fun t => ‖deriv p.γ t‖ := funext fun t => (hS_deriv t).deriv
    rw [show ((n + 2 : ℕ) : ℕ∞ω) = ((n + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t => (hS_deriv t).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hderiv_eq]; exact hspeed_cd
  have hS_strict : StrictMono S :=
    strictMono_of_deriv_pos fun t => by rw [(hS_deriv t).deriv]; exact hspeed_pos t
  have hS_zero : S 0 = 0 := intervalIntegral.integral_same
  set L_arc := S p.L
  have hL_arc : 0 < L_arc := by rw [← hS_zero]; exact hS_strict p.hL
  have hS_shift : ∀ t, S (t + p.L) = S t + L_arc := by
    intro t
    have hdiff : ∀ u, HasDerivAt (fun x => S (x + p.L) - S x) 0 u := by
      intro u
      have h1 : HasDerivAt (fun x => S (x + p.L)) ‖deriv p.γ (u + p.L)‖ u := by
        have hcomp := (hS_deriv (u + p.L)).comp u ((hasDerivAt_id u).add_const p.L)
        simpa only [Function.comp_def, id_eq, mul_one] using hcomp
      have h2 : HasDerivAt (fun x => S (x + p.L) - S x)
          (‖deriv p.γ (u + p.L)‖ - ‖deriv p.γ u‖) u := h1.sub (hS_deriv u)
      rwa [show ‖deriv p.γ (u + p.L)‖ = ‖deriv p.γ u‖ from hspeed_per u, sub_self] at h2
    have hconst := is_const_of_deriv_eq_zero (fun u => (hdiff u).differentiableAt)
      (fun u => (hdiff u).deriv) t 0
    simp only [zero_add, hS_zero, sub_zero] at hconst
    linarith
  have hS_shift_int : ∀ (m : ℤ) (t : ℝ), S (t + m * p.L) = S t + m * L_arc := by
    intro m
    induction m using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      have h1 : t + ((k : ℝ) + 1) * p.L = (t + (k : ℝ) * p.L) + p.L := by ring
      have hih := ih t
      push_cast at hih ⊢
      rw [h1, hS_shift, hih]; ring
    | pred k ih =>
      intro t
      have h1 : (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * p.L) + p.L = t + (-(k : ℤ) : ℝ) * p.L := by
        push_cast; ring
      have h2 := hS_shift (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * p.L)
      have h3 := ih t
      push_cast at h1 h2 h3 ⊢
      rw [h1, h3] at h2
      linarith
  have hS_surj : Function.Surjective S := by
    intro y
    set m : ℤ := ⌈|y| / L_arc⌉ + 1
    have hm_pos : (0 : ℝ) < m := by
      have : (0 : ℝ) ≤ ⌈|y| / L_arc⌉ := by exact_mod_cast Int.ceil_nonneg (by positivity)
      push_cast [m]; linarith
    have hm_bound : |y| < m * L_arc := by
      have h1 : |y| / L_arc ≤ ⌈|y| / L_arc⌉ := Int.le_ceil _
      have h2 : |y| ≤ (⌈|y| / L_arc⌉ : ℝ) * L_arc := (div_le_iff₀ hL_arc).mp h1
      have h3 : (m : ℝ) = (⌈|y| / L_arc⌉ : ℝ) + 1 := by push_cast [m]; rfl
      nlinarith
    have hlo : S (-(m : ℝ) * p.L) ≤ y := by
      have h1 := hS_shift_int (-m) 0
      simp only [zero_add, hS_zero, Int.cast_neg] at h1
      have hneg : -((m : ℝ) * L_arc) < y := by linarith [(abs_lt.mp hm_bound).1]
      linarith
    have hhi : y ≤ S ((m : ℝ) * p.L) := by
      have h1 := hS_shift_int m 0
      simp only [zero_add, hS_zero] at h1
      have hpos : y < (m : ℝ) * L_arc := (abs_lt.mp hm_bound).2
      linarith
    have hle_ab : -(m : ℝ) * p.L ≤ (m : ℝ) * p.L := by nlinarith [p.hL]
    have hmem : y ∈ Set.Icc (S (-(m : ℝ) * p.L)) (S ((m : ℝ) * p.L)) := ⟨hlo, hhi⟩
    rcases intermediate_value_Icc hle_ab hS_cd.continuous.continuousOn hmem with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  let eS : ℝ ≃ ℝ := Equiv.ofBijective S ⟨hS_strict.injective, hS_surj⟩
  let τ : ℝ → ℝ := eS.symm
  have hleft : ∀ t, τ (S t) = t := eS.symm_apply_apply
  have hright : ∀ s, S (τ s) = s := eS.apply_symm_apply
  have ⟨hτ_cd, hτ_deriv⟩ := contDiff_global_inverse (n := n + 1) hS_cd
    (fun t => by rw [(hS_deriv t).deriv]; exact hspeed_pos t) hleft hright
  have hτ_deriv_pos : ∀ s, 0 < deriv τ s := by
    intro s
    rw [(hτ_deriv s).deriv, (hS_deriv (τ s)).deriv]
    exact inv_pos.mpr (hspeed_pos (τ s))
  have hτ_strict : StrictMono τ := strictMono_of_deriv_pos hτ_deriv_pos
  have hτ_shift : ∀ s, τ (s + L_arc) = τ s + p.L := by
    intro s
    apply hS_strict.injective
    rw [hright, hS_shift, hright]
  let c : ℝ → Plane := p.γ ∘ τ
  have hc_per : Function.Periodic c L_arc := by
    intro s; simp only [c, Function.comp_apply, hτ_shift]; exact p.periodic (τ s)
  have hc_cd : ContDiff ℝ (n + 2 : ℕ) c := p.contDiff.comp hτ_cd
  have hc_speed : ∀ s, ‖deriv c s‖ = 1 := by
    intro s
    have h1 : HasDerivAt c (deriv τ s • deriv p.γ (τ s)) s :=
      (p.contDiff.differentiable (by norm_num) (τ s)).hasDerivAt.scomp s
        (hτ_deriv s).differentiableAt.hasDerivAt
    rw [h1.deriv, norm_smul, Real.norm_of_nonneg (le_of_lt (hτ_deriv_pos s)),
      (hτ_deriv s).deriv, (hS_deriv (τ s)).deriv, inv_mul_cancel₀ (ne_of_gt (hspeed_pos (τ s)))]
  have hc_reg : ∀ s, deriv c s ≠ 0 := fun s h => by have := hc_speed s; simp [h] at this
  have hc_range : Set.range c = Γ := by
    rw [Set.range_comp, eS.symm.surjective.range_eq, Set.image_univ, p.range_eq]
  have hc_inj : Set.InjOn c (Set.Ico 0 L_arc) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hτ0 : τ 0 = 0 := by simpa [hS_zero] using hleft 0
    have hτL : τ L_arc = p.L := hleft p.L
    have h1 : τ s₁ ∈ Set.Ico 0 p.L :=
      ⟨by rw [← hτ0]; exact hτ_strict.monotone hs₁.1, by rw [← hτL]; exact hτ_strict hs₁.2⟩
    have h2 : τ s₂ ∈ Set.Ico 0 p.L :=
      ⟨by rw [← hτ0]; exact hτ_strict.monotone hs₂.1, by rw [← hτL]; exact hτ_strict hs₂.2⟩
    exact hτ_strict.injective (p.injOn h1 h2 heq)
  have hcurv : ∀ s, curvature c s = curvature p.γ (τ s) := fun s =>
    curvature_comp (p.contDiff.of_le (by norm_cast; omega)) (hτ_cd.of_le (by norm_cast; omega))
      (ne_of_gt (hτ_deriv_pos s))
  exact ⟨⟨L_arc, hL_arc, c, hc_per, hc_cd, hc_reg, hc_range, hc_inj⟩, τ,
    hc_speed, hτ_cd, hτ_strict, eS.symm.surjective, hτ_deriv_pos, fun _ => rfl, hcurv⟩

/-! ## Section 2: Positively Oriented Arc-Length Parametrization & Gauss Angle Lift -/

/-- A positively oriented `C^{n+2}` arc-length parametrization of a strictly convex oval `Γ`,
bundled with its `C^{n+1}` Gauss angle lift `θ : ℝ → ℝ` and homeomorphic inverse `ℓ : ℝ → ℝ`. -/
structure OrientedArcLength (n : ℕ) (Γ : Set Plane) where
  param : RegularParam (n + 2 : ℕ) Γ
  unit_speed : ∀ s, ‖deriv param.γ s‖ = 1
  θ : ℝ → ℝ
  θ_cd : ContDiff ℝ (n + 1 : ℕ) θ
  deriv_eq_tVec : ∀ s, deriv param.γ s = tVec (θ s)
  deriv_θ_eq : ∀ s, deriv θ s = det2 (deriv param.γ s) (deriv (deriv param.γ) s)
  deriv_θ_nonneg : ∀ s, 0 ≤ deriv θ s
  curv_eq : ∀ s, curvature param.γ s = deriv θ s
  eq_invGauss : ∀ s, param.γ s = invGauss Γ (θ s)
  θ_strictMono : StrictMono θ
  θ_shift : ∀ s, θ (s + param.L) = θ s + 2 * Real.pi
  ℓ : ℝ → ℝ
  ℓ_left : ∀ s, ℓ (θ s) = s
  ℓ_right : ∀ φ, θ (ℓ φ) = φ
  ℓ_cont : Continuous ℓ
  ℓ_strictMono : StrictMono ℓ
  invGauss_eq : ∀ φ, invGauss Γ φ = param.γ (ℓ φ)

/-- Given a `C^{n+2}` unit-speed curve `c`, construct its `C^{n+1}` tangent-angle lift `θ`
satisfying `c'(s) = t(θ(s))` and `θ'(s) = det2(c'(s), c''(s))` via the single-integral trick
`θ(s) = θ₀ + ∫₀ˢ det2(c'(u), c''(u)) du` and `d/ds ‖c' - t(θ)‖² = 0`. -/
lemma exists_tangent_angle_lift {n : ℕ} {c : ℝ → Plane}
    (hcd : ContDiff ℝ (n + 2 : ℕ) c) (hspeed : ∀ s, ‖deriv c s‖ = 1) :
    ∃ θ : ℝ → ℝ,
      ContDiff ℝ (n + 1 : ℕ) θ ∧
      (∀ s, deriv c s = tVec (θ s)) ∧
      (∀ s, deriv θ s = det2 (deriv c s) (deriv (deriv c) s)) := by
  have hc1_cd : ContDiff ℝ (n + 1 : ℕ) (deriv c) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hc2_cd : ContDiff ℝ (n : ℕ) (deriv (deriv c)) := (contDiff_succ_iff_deriv.mp hc1_cd).2.2
  have hκ_cd : ContDiff ℝ (n : ℕ) (fun s => det2 (deriv c s) (deriv (deriv c) s)) := by
    have h0 : ContDiff ℝ (n : ℕ) (fun s => deriv c s 0) := by
      change ContDiff ℝ (n : ℕ) ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) ∘ deriv c)
      exact ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp hc1_cd).of_le
        (show ((n : ℕ) : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) by exact_mod_cast Nat.le_succ n)
    have h1 : ContDiff ℝ (n : ℕ) (fun s => deriv c s 1) := by
      change ContDiff ℝ (n : ℕ) ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) ∘ deriv c)
      exact ((EuclideanSpace.proj (1 : Fin 2)).contDiff.comp hc1_cd).of_le
        (show ((n : ℕ) : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) by exact_mod_cast Nat.le_succ n)
    have h2 : ContDiff ℝ (n : ℕ) (fun s => deriv (deriv c) s 0) := by
      change ContDiff ℝ (n : ℕ) ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) ∘ deriv (deriv c))
      exact (EuclideanSpace.proj (0 : Fin 2)).contDiff.comp hc2_cd
    have h3 : ContDiff ℝ (n : ℕ) (fun s => deriv (deriv c) s 1) := by
      change ContDiff ℝ (n : ℕ) ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) ∘ deriv (deriv c))
      exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp hc2_cd
    exact (h0.mul h3).sub (h1.mul h2)
  have hκ_cont : Continuous (fun s => det2 (deriv c s) (deriv (deriv c) s)) := hκ_cd.continuous
  rcases exists_eVec_of_norm_eq_one (hspeed 0) with ⟨φ₀, hφ₀⟩
  set θ₀ := φ₀ - Real.pi / 2
  have hinit : deriv c 0 = tVec θ₀ := by
    have ht : tVec θ₀ = eVec φ₀ := by
      have := eVec_add_pi_div_two θ₀
      simpa [θ₀, sub_add_cancel] using this.symm
    rw [ht, hφ₀]
  let θ : ℝ → ℝ := fun s => θ₀ + ∫ u in (0 : ℝ)..s, det2 (deriv c u) (deriv (deriv c) u)
  have hθ_deriv : ∀ s, HasDerivAt θ (det2 (deriv c s) (deriv (deriv c) s)) s := fun s => by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hκ_cont.intervalIntegrable 0 s) (hκ_cont.stronglyMeasurableAtFilter _ _) hκ_cont.continuousAt
    exact (hasDerivAt_const s θ₀).add hint |>.congr_deriv (by ring)
  have hθ_cd : ContDiff ℝ (n + 1 : ℕ) θ := by
    have hd_eq : deriv θ = fun s => det2 (deriv c s) (deriv (deriv c) s) :=
      funext fun s => (hθ_deriv s).deriv
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = ((n : ℕ) : ℕ∞ω) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s => (hθ_deriv s).differentiableAt, by simp, ?_⟩
    rw [hd_eq]; exact hκ_cd
  -- Differentiate `‖c'(s)‖² = 1` to get `⟪c'(s), c''(s)⟫ = 0`, hence `c''(s) = κ_s • rot90 (c'(s))`.
  have horth : ∀ s, ⟪deriv c s, deriv (deriv c) s⟫ = 0 := by
    intro s
    have h1 : HasDerivAt (fun u => ⟪deriv c u, deriv c u⟫)
        (⟪deriv c s, deriv (deriv c) s⟫ + ⟪deriv (deriv c) s, deriv c s⟫) s := by
      have hd := (hc1_cd.differentiable (by norm_num) s).hasDerivAt
      exact hd.inner ℝ hd
    have hconst : (fun u => ⟪deriv c u, deriv c u⟫) = fun _ => (1 : ℝ) := by
      funext u; rw [real_inner_self_eq_norm_sq, hspeed u]; norm_num
    rw [hconst] at h1
    have h0 := h1.unique (hasDerivAt_const s (1 : ℝ))
    rw [real_inner_comm (deriv c s) (deriv (deriv c) s)] at h0
    linarith
  let v : ℝ → Plane := fun s => deriv c s - tVec (θ s)
  have hv_deriv : ∀ s, HasDerivAt v (det2 (deriv c s) (deriv (deriv c) s) • rot90 (v s)) s := by
    intro s
    have h1 : HasDerivAt (deriv c) (deriv (deriv c) s) s := (hc1_cd.differentiable (by norm_num) s).hasDerivAt
    have h2 : HasDerivAt (fun u => tVec (θ u))
        (det2 (deriv c s) (deriv (deriv c) s) • (-eVec (θ s))) s :=
      (hasDerivAt_tVec (θ s)).scomp s (hθ_deriv s)
    have hsub : HasDerivAt v (deriv (deriv c) s - det2 (deriv c s) (deriv (deriv c) s) • (-eVec (θ s))) s :=
      h1.sub h2
    have hc2_eq : deriv (deriv c) s = det2 (deriv c s) (deriv (deriv c) s) • rot90 (deriv c s) :=
      eq_det2_smul_rot90_of_orth (hspeed s) (horth s)
    have hrot_eq : deriv (deriv c) s - det2 (deriv c s) (deriv (deriv c) s) • (-eVec (θ s)) =
        det2 (deriv c s) (deriv (deriv c) s) • rot90 (v s) := by
      calc deriv (deriv c) s - det2 (deriv c s) (deriv (deriv c) s) • (-eVec (θ s))
          = det2 (deriv c s) (deriv (deriv c) s) • rot90 (deriv c s) -
            det2 (deriv c s) (deriv (deriv c) s) • rot90 (tVec (θ s)) := by
              rw [← rot90_tVec (θ s)]; exact congrArg (· - _) hc2_eq
        _ = det2 (deriv c s) (deriv (deriv c) s) • (rot90 (deriv c s) - rot90 (tVec (θ s))) := by
              rw [smul_sub]
        _ = det2 (deriv c s) (deriv (deriv c) s) • rot90 (v s) := by rw [rot90_sub]
    rwa [hrot_eq] at hsub
  have hnorm_deriv : ∀ s, HasDerivAt (fun u => ⟪v u, v u⟫) 0 s := by
    intro s
    have h1 := (hv_deriv s).inner ℝ (hv_deriv s)
    have h0_orth : ⟪rot90 (v s), v s⟫ = 0 := by rw [real_inner_comm]; exact inner_rot90_self (v s)
    have h0 : ⟪v s, det2 (deriv c s) (deriv (deriv c) s) • rot90 (v s)⟫ +
        ⟪det2 (deriv c s) (deriv (deriv c) s) • rot90 (v s), v s⟫ = 0 := by
      rw [inner_smul_right, inner_smul_left, inner_rot90_self, h0_orth]
      simp
    rwa [h0] at h1
  have hv_zero : ∀ s, deriv c s = tVec (θ s) := by
    intro s
    have hconst := is_const_of_deriv_eq_zero (fun u => (hnorm_deriv u).differentiableAt)
      (fun u => (hnorm_deriv u).deriv) s 0
    have hv0 : v 0 = 0 := by
      simp [v, θ, hinit]
    rw [hv0, inner_zero_left, real_inner_self_eq_norm_sq] at hconst
    have hnorm0 : ‖v s‖ = 0 := by nlinarith [norm_nonneg (v s)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact ⟨θ, hθ_cd, hv_zero, fun s => (hθ_deriv s).deriv⟩

/-- Given any `C^{n+2}` regular parametrization `p0` of a strictly convex oval `Γ`, build a
positively oriented `C^{n+2}` arc-length parametrization `O` matching `p0`'s curvature at every
point of `Γ`. -/
lemma exists_oriented_arclength_of_param {n : ℕ} {Γ : Set Plane} (hOval : IsOval Γ)
    (p0 : RegularParam (n + 2 : ℕ) Γ) :
    ∃ O : OrientedArcLength n Γ,
      ∀ t : ℝ, ∃ s : ℝ, p0.γ t = O.param.γ s ∧ curvature p0.γ t = deriv O.θ s := by
  have hΓ : IsCkOval (n + 2 : ℕ) Γ := ⟨hOval, ⟨p0⟩⟩
  rcases exists_arclength_param p0 with ⟨q, τ, hq_speed, _, _, hτ_surj, _, hq_eq, hq_curv⟩
  rcases exists_tangent_angle_lift q.contDiff hq_speed with ⟨θq, hθq_cd, hθq_tan, hθq_deriv⟩
  -- For every `s`, `q.γ s` is a `[tVec (θq s)]`-tangency point?
  -- Check: `q.γ s` lies on `Γ`; since `invGauss` is surjective, `q.γ s = invGauss Γ φ` for some `φ`,
  -- so `q.γ s` is a `[tVec φ]`-tangency point, hence `q.γ'(s) = tVec (θq s) ∈ span {tVec φ}` by
  -- `deriv_mem_tangency_submodule`, forcing `eVec φ = ± eVec (θq s)`, i.e. `q.γ s = invGauss Γ (θq s)`
  -- OR `q.γ s = invGauss Γ (θq s + π)`!
  have hmem_range : ∀ s, q.γ s ∈ Γ := fun s => q.range_eq.subset (Set.mem_range_self s)
  have hchoice : ∀ s, q.γ s = invGauss Γ (θq s) ∨ q.γ s = invGauss Γ (θq s + Real.pi) := by
    intro s
    have hmem : q.γ s ∈ Set.range (invGauss Γ) := by rw [invGauss_range hΓ.1]; exact hmem_range s
    rcases hmem with ⟨φ, hφ⟩
    have htang : IsTangencyPoint Γ (Projectivization.mk ℝ (tVec φ) (tVec_ne_zero φ)) (q.γ s) := by
      rw [isTangencyPoint_tVec_iff hΓ.1 φ]; exact Or.inl hφ.symm
    let q1 : RegularParam 1 Γ := ⟨q.L, q.hL, q.γ, q.periodic,
      q.contDiff.of_le (by norm_cast; omega), q.regular, q.range_eq, q.injOn⟩
    have hsub : deriv q.γ s ∈ (Projectivization.mk ℝ (tVec φ) (tVec_ne_zero φ)).submodule :=
      deriv_mem_tangency_submodule hΓ.1 q1 (u := Projectivization.mk ℝ (tVec φ) (tVec_ne_zero φ)) htang
    rw [mem_tVec_submodule_iff, hθq_tan s, tVec_inner_eVec'] at hsub
    -- `sin (φ - θq s) = 0`, so `eVec φ = eVec (θq s)` or `eVec φ = -eVec (θq s) = eVec (θq s + π)`!
    have hcos_sq : Real.cos (φ - θq s) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (φ - θq s)]
    have hcos_pm : Real.cos (φ - θq s) = 1 ∨ Real.cos (φ - θq s) = -1 := by
      rcases sq_eq_one_iff.mp hcos_sq with h | h <;> simp [h]
    rcases hcos_pm with h1 | hm1
    · left
      have he : eVec φ = eVec (θq s) := by
        have hdecomp := plane_decomp (eVec φ) (θq s)
        rw [eVec_inner_eVec, eVec_inner_tVec', h1, hsub] at hdecomp
        simpa using hdecomp
      have hs_eq : supportFn Γ φ = supportFn Γ (θq s) := by simp [supportFn, he]
      rw [← hφ]
      apply eq_invGauss_of_inner_eq hΓ.1 (invGauss_mem hΓ.1 φ)
      rw [← he, ← hs_eq, ← supportFn_eq_inner hΓ.1 φ]
    · right
      have he : eVec φ = eVec (θq s + Real.pi) := by
        have hdecomp := plane_decomp (eVec φ) (θq s)
        rw [eVec_inner_eVec, eVec_inner_tVec', hm1, hsub] at hdecomp
        rw [eVec_add_pi]; simpa using hdecomp
      have hs_eq : supportFn Γ φ = supportFn Γ (θq s + Real.pi) := by simp [supportFn, he]
      rw [← hφ]
      apply eq_invGauss_of_inner_eq hΓ.1 (invGauss_mem hΓ.1 φ)
      rw [← he, ← hs_eq, ← supportFn_eq_inner hΓ.1 φ]
  -- By connectedness of `ℝ`, the choice is global: either `∀ s, q.γ s = invGauss Γ (θq s)`
  -- or `∀ s, q.γ s = invGauss Γ (θq s + π)`!
  have hglobal : (∀ s, q.γ s = invGauss Γ (θq s)) ∨ (∀ s, q.γ s = invGauss Γ (θq s + Real.pi)) := by
    let S₁ : Set ℝ := {s | q.γ s = invGauss Γ (θq s)}
    let S₂ : Set ℝ := {s | q.γ s = invGauss Γ (θq s + Real.pi)}
    have hS1_cl : IsClosed S₁ :=
      isClosed_eq q.contDiff.continuous ((continuous_invGauss hΓ.1).comp hθq_cd.continuous)
    have hS2_cl : IsClosed S₂ :=
      isClosed_eq q.contDiff.continuous
        ((continuous_invGauss hΓ.1).comp (hθq_cd.continuous.add continuous_const))
    have hunion : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall hchoice
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_iff]
      rintro s ⟨h1, h2⟩
      exact invGauss_ne_antipodal hΓ.1 (θq s) (h1.symm.trans h2)
    have hS1_open : IsOpen S₁ := by
      have : S₁ = S₂ᶜ := Set.Subset.antisymm hdisj.subset_compl_right
        (fun s hs => (hchoice s).resolve_right hs)
      rw [this]; exact hS2_cl.isOpen_compl
    rcases isClopen_iff.mp ⟨hS1_cl, hS1_open⟩ with h0 | huniv
    · right; intro s
      have hs1 : s ∉ S₁ := by rw [h0]; exact Set.notMem_empty s
      exact (hchoice s).resolve_left hs1
    · left; intro s
      have hs1 : s ∈ S₁ := by rw [huniv]; trivial
      exact hs1
  -- Helper: given a positively oriented unit-speed param `c` and lift `θ` with `c s = invGauss Γ (θ s)`, build `OrientedArcLength`.
  let mkOriented : ∀ (c : RegularParam (n + 2 : ℕ) Γ) (hc_speed : ∀ s, ‖deriv c.γ s‖ = 1)
      (θ : ℝ → ℝ) (hθ_cd : ContDiff ℝ (n + 1 : ℕ) θ)
      (hθ_tan : ∀ s, deriv c.γ s = tVec (θ s))
      (hθ_deriv : ∀ s, deriv θ s = det2 (deriv c.γ s) (deriv (deriv c.γ) s))
      (hinv : ∀ s, c.γ s = invGauss Γ (θ s)),
      OrientedArcLength n Γ := by
    intro c hc_speed θ hθ_cd hθ_tan hθ_deriv hinv
    -- Step A: `θ'(s) ≥ 0` everywhere by second-derivative test on `g(s) = ⟪c(s), e(θ(s₀))⟫`.
    have hθ_nonneg : ∀ s₀, 0 ≤ deriv θ s₀ := by
      intro s₀
      have hcd2 : ContDiff ℝ 2 c.γ := c.contDiff.of_le (by norm_cast; omega)
      have hc1_d : Differentiable ℝ (deriv c.γ) := differentiable_deriv_of_contDiff2 hcd2
      have hc2_eq : deriv (deriv c.γ) s₀ = (-deriv θ s₀) • eVec (θ s₀) := by
        have h1 : HasDerivAt (fun u => tVec (θ u)) (deriv θ s₀ • (-eVec (θ s₀))) s₀ :=
          (hasDerivAt_tVec (θ s₀)).scomp s₀ (hθ_cd.differentiable (by norm_num) s₀).hasDerivAt
        have hfun : deriv c.γ = fun u => tVec (θ u) := funext hθ_tan
        rw [hfun, h1.deriv, smul_neg, neg_smul]
      -- `g(s) = ⟪c(s), e(θ(s₀))⟫` achieves its global maximum at `s₀`, with `g'(s₀) = 0` and `g''(s₀) = -θ'(s₀)`.
      let g : ℝ → ℝ := fun s => ⟪c.γ s, eVec (θ s₀)⟫
      have hg_max : ∀ s, g s ≤ g s₀ := fun s => by
        simp only [g, hinv s₀, ← supportFn_eq_inner hΓ.1 (θ s₀)]
        exact inner_le_supportFn hΓ.1 (c.range_eq.subset (Set.mem_range_self s)) (θ s₀)
      have hg1 : ∀ s, HasDerivAt g ⟪deriv c.γ s, eVec (θ s₀)⟫ s := fun s => by
        have hd := (hcd2.differentiable (by norm_num) s).hasDerivAt
        simpa using hd.inner ℝ (hasDerivAt_const s (eVec (θ s₀)))
      have hg2 : HasDerivAt (deriv g) (-deriv θ s₀) s₀ := by
        have hfun : deriv g = fun s => ⟪deriv c.γ s, eVec (θ s₀)⟫ := funext fun s => (hg1 s).deriv
        rw [hfun]
        have hd := (hc1_d s₀).hasDerivAt.inner ℝ (hasDerivAt_const s₀ (eVec (θ s₀)))
        simpa [hc2_eq, inner_smul_left, norm_eVec] using hd
      -- If `deriv θ s₀ < 0`, then `deriv g` has strictly positive derivative `-deriv θ s₀ > 0` at `s₀`,
      -- with `deriv g s₀ = 0`, so `deriv g > 0` on `(s₀, s₀ + ε)` and thus `g(s₀ + ε/2) > g(s₀)`, contradiction!
      by_contra hneg
      push Not at hneg
      have hpos : 0 < -deriv θ s₀ := neg_pos.mpr hneg
      have hg1_zero : deriv g s₀ = 0 := by
        rw [(hg1 s₀).deriv, hθ_tan s₀, tVec_inner_eVec]
      -- By `HasDerivAt`, `slope (deriv g) s₀ s → -deriv θ s₀ > 0`, so for small `s > s₀`, `deriv g s > 0`.
      have hlim := hasDerivAt_iff_tendsto_slope.mp hg2
      have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (-deriv θ s₀) := isOpen_Ioi.mem_nhds hpos
      rcases Metric.mem_nhdsWithin_iff.mp (hlim hmem) with ⟨ε, hε, hball⟩
      have hdg_pos : ∀ s ∈ Set.Ioo s₀ (s₀ + ε), 0 < deriv g s := by
        intro s hs
        have hs_mem : s ∈ Metric.ball s₀ ε ∩ {s₀}ᶜ := by
          refine ⟨?_, ne_of_gt hs.1⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
          linarith [hs.2]
        have hslope_pos : 0 < slope (deriv g) s₀ s := hball hs_mem
        rw [slope_def_field, hg1_zero, sub_zero] at hslope_pos
        exact (div_pos_iff_of_pos_right (sub_pos.mpr hs.1)).mp hslope_pos
      have hstrict_inc : g s₀ < g (s₀ + ε / 2) := by
        have hdiff_on : ∀ s ∈ Set.Ioo s₀ (s₀ + ε / 2), DifferentiableAt ℝ g s :=
          fun s _ => (hg1 s).differentiableAt
        have hcont_on : ContinuousOn g (Set.Icc s₀ (s₀ + ε / 2)) :=
          (continuous_iff_continuousAt.mpr fun s => (hg1 s).continuousAt).continuousOn
        rcases exists_deriv_eq_slope g (by linarith : s₀ < s₀ + ε / 2) hcont_on
          (fun s hs => (hdiff_on s hs).differentiableWithinAt) with ⟨ξ, hξ, hslope⟩
        have hξ_pos : 0 < deriv g ξ := hdg_pos ξ ⟨hξ.1, by linarith [hξ.2]⟩
        rw [hslope] at hξ_pos
        have := (div_pos_iff_of_pos_right (by linarith : 0 < s₀ + ε / 2 - s₀)).mp hξ_pos
        linarith
      linarith [hg_max (s₀ + ε / 2)]
    -- Step B: `curvature c.γ s = deriv θ s`.
    have hcurv : ∀ s, curvature c.γ s = deriv θ s := by
      intro s
      unfold curvature
      rw [hc_speed s, one_pow, div_one, ← hθ_deriv s, abs_of_nonneg (hθ_nonneg s)]
    -- Step C: `θ` is strictly increasing!
    have hθ_mono : Monotone θ :=
      monotone_of_deriv_nonneg (hθ_cd.differentiable (by norm_num)) hθ_nonneg
    have hθ_strict : StrictMono θ := by
      intro s₁ s₂ hlt
      refine lt_of_le_of_ne (hθ_mono (le_of_lt hlt)) fun heq => ?_
      -- If `θ s₁ = θ s₂`, then `θ` is constant on `[s₁, s₂]`, so `c.γ` is constant on `[s₁, s₂]`,
      -- contradicting `c.regular s₁`!
      have hconst : ∀ s ∈ Set.Icc s₁ s₂, c.γ s = c.γ s₁ := by
        intro s hs
        have hθs : θ s = θ s₁ := le_antisymm (heq ▸ hθ_mono hs.2) (hθ_mono hs.1)
        rw [hinv s, hinv s₁, hθs]
      have hmid_lt : s₁ < (s₁ + s₂) / 2 := by linarith
      have hd_zero : deriv c.γ ((s₁ + s₂) / 2) = 0 := by
        have hnbhd : c.γ =ᶠ[𝓝 ((s₁ + s₂) / 2)] fun _ => c.γ s₁ := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hmid_lt, (by linarith : (s₁ + s₂) / 2 < s₂)⟩] with s hs
          exact hconst s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
        rw [hnbhd.deriv_eq, deriv_const]
      exact c.regular _ hd_zero
    -- Step D: `θ(s + c.L) = θ(s) + 2π`!
    have hθ_shift : ∀ s, θ (s + c.L) = θ s + 2 * Real.pi := by
      -- First show `θ(s + c.L) - θ(s)` is constant and equals `2π * m` for an integer `m ≥ 1`.
      have hshift_const : ∀ s, θ (s + c.L) - θ s = θ c.L - θ 0 := by
        intro s
        have hc1_per : ∀ u, deriv c.γ (u + c.L) = deriv c.γ u := by
          intro u
          have hfun : (fun x => c.γ (x + c.L)) = c.γ := funext c.periodic
          have h1 := (c.contDiff.differentiable (by norm_num) (u + c.L)).hasDerivAt.scomp u
            ((hasDerivAt_id u).add_const c.L)
          simp only [Function.comp_def, id_eq, one_smul] at h1
          rw [hfun] at h1; exact h1.deriv.symm
        have hc2_per : ∀ u, deriv (deriv c.γ) (u + c.L) = deriv (deriv c.γ) u := by
          intro u
          have hfun : (fun x => deriv c.γ (x + c.L)) = deriv c.γ := funext hc1_per
          have hc1_d : Differentiable ℝ (deriv c.γ) :=
            differentiable_deriv_of_contDiff2 (c.contDiff.of_le (by norm_cast; omega))
          have h1 := (hc1_d (u + c.L)).hasDerivAt.scomp u ((hasDerivAt_id u).add_const c.L)
          simp only [Function.comp_def, id_eq, one_smul] at h1
          rw [hfun] at h1; exact h1.deriv.symm
        have hd_zero : ∀ u, HasDerivAt (fun x => θ (x + c.L) - θ x) 0 u := by
          intro u
          have h1 : HasDerivAt (fun x => θ (x + c.L)) (deriv θ (u + c.L)) u := by
            have hcomp := (hθ_cd.differentiable (by norm_num) (u + c.L)).hasDerivAt.comp u
              ((hasDerivAt_id u).add_const c.L)
            simpa only [Function.comp_def, id_eq, mul_one] using hcomp
          have h2 := (hθ_cd.differentiable (by norm_num) u).hasDerivAt
          have hd_eq : deriv θ (u + c.L) = deriv θ u := by
            rw [hθ_deriv, hθ_deriv, hc1_per, hc2_per]
          have hsub : HasDerivAt (fun x => θ (x + c.L) - θ x) (deriv θ (u + c.L) - deriv θ u) u :=
            h1.sub h2
          rwa [hd_eq, sub_self] at hsub
        have hconst := is_const_of_deriv_eq_zero (fun u => (hd_zero u).differentiableAt)
          (fun u => (hd_zero u).deriv) s 0
        simpa using hconst
      -- `tVec (θ c.L) = deriv c.γ c.L = deriv c.γ 0 = tVec (θ 0)` gives `θ c.L - θ 0 = m * 2π`.
      have ht_eq : tVec (θ c.L) = tVec (θ 0) := by
        rw [← hθ_tan c.L, ← hθ_tan 0]
        have hfun : (fun x => c.γ (x + c.L)) = c.γ := funext c.periodic
        have h1 := (c.contDiff.differentiable (by norm_num) (0 + c.L)).hasDerivAt.scomp 0
          ((hasDerivAt_id 0).add_const c.L)
        simp only [Function.comp_def, id_eq, one_smul, zero_add] at h1
        rw [hfun] at h1; exact h1.deriv.symm
      have hcos : Real.cos (θ c.L) = Real.cos (θ 0) := congrArg (fun v : Plane => v 1) ht_eq
      have hsin : Real.sin (θ c.L) = Real.sin (θ 0) := by
        have := congrArg (fun v : Plane => v 0) ht_eq
        simp only [tVec_apply_zero] at this; linarith
      have hexp : Complex.exp ((θ c.L : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        have hc : Complex.cos (θ c.L : ℂ) = Complex.cos (θ 0 : ℂ) := by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, hcos]
        have hs : Complex.sin (θ c.L : ℂ) = Complex.sin (θ 0 : ℂ) := by
          rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, hsin]
        rw [hc, hs]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨m, hm⟩
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2 : (θ c.L : ℂ) = (θ 0 : ℂ) + (m : ℂ) * (2 * Real.pi : ℂ) := by
        apply mul_right_cancel₀ hI
        calc (θ c.L : ℂ) * Complex.I = (θ 0 : ℂ) * Complex.I + m * (2 * Real.pi * Complex.I) := hm
          _ = ((θ 0 : ℂ) + (m : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by ring
      have h3 : θ c.L = θ 0 + m * (2 * Real.pi) := by exact_mod_cast h2
      have hm_pos : 0 < m := by
        have hgt : θ 0 < θ c.L := hθ_strict c.hL
        have hpos : (0 : ℝ) < (m : ℝ) * (2 * Real.pi) := by linarith
        have hm_r : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
        exact_mod_cast hm_r
      have hm_le_one : m ≤ 1 := by
        by_contra hgt1
        push Not at hgt1
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt1
        -- Then `θ 0 + 2π ∈ (θ 0, θ c.L)`, so by IVT `∃ s ∈ (0, c.L)` with `θ s = θ 0 + 2π`,
        -- giving `c.γ s = invGauss Γ (θ 0 + 2π) = invGauss Γ (θ 0) = c.γ 0`, contradicting `c.injOn`!
        have hmem : θ 0 + 2 * Real.pi ∈ Set.Icc (θ 0) (θ c.L) := by
          constructor
          · linarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
        rcases intermediate_value_Icc (le_of_lt c.hL) hθ_cd.continuous.continuousOn hmem with
          ⟨s, hs, hθs⟩
        have hs_ne0 : s ≠ 0 := fun h0 => by rw [h0] at hθs; linarith [Real.pi_pos]
        have hs_neL : s ≠ c.L := fun hL => by rw [hL] at hθs; nlinarith [Real.pi_pos]
        have hs_Ico : s ∈ Set.Ico 0 c.L := ⟨hs.1, lt_of_le_of_ne hs.2 hs_neL⟩
        have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 c.L := ⟨le_refl 0, c.hL⟩
        have hc_eq : c.γ s = c.γ 0 := by
          rw [hinv s, hinv 0, hθs, invGauss_periodic]
        exact hs_ne0 (c.injOn hs_Ico h0_Ico hc_eq)
      have hm1 : m = 1 := by omega
      intro s
      have := hshift_const s
      rw [h3, hm1] at this
      simp at this
      linarith
    -- Step E: Build homeomorphic inverse `ℓ : ℝ → ℝ` of `θ`.
    have hθ_shift_int : ∀ (m : ℤ) (s : ℝ), θ (s + m * c.L) = θ s + m * (2 * Real.pi) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro s; simp
      | succ k ih =>
        intro s
        have h1 : s + ((k : ℝ) + 1) * c.L = (s + (k : ℝ) * c.L) + c.L := by ring
        have hih := ih s
        push_cast at hih ⊢
        rw [h1, hθ_shift, hih]; ring
      | pred k ih =>
        intro s
        have h1 : (s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c.L) + c.L = s + (-(k : ℤ) : ℝ) * c.L := by
          push_cast; ring
        have h2 := hθ_shift (s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c.L)
        have h3 := ih s
        push_cast at h1 h2 h3 ⊢
        rw [h1, h3] at h2
        linarith
    have hθ_surj : Function.Surjective θ := by
      intro φ
      set m : ℤ := ⌈|φ - θ 0| / (2 * Real.pi)⌉ + 1
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hm_pos : (0 : ℝ) < m := by
        have : (0 : ℝ) ≤ ⌈|φ - θ 0| / (2 * Real.pi)⌉ := by exact_mod_cast Int.ceil_nonneg (by positivity)
        push_cast [m]; linarith
      have hm_bd : |φ - θ 0| < m * (2 * Real.pi) := by
        have h1 : |φ - θ 0| / (2 * Real.pi) ≤ ⌈|φ - θ 0| / (2 * Real.pi)⌉ := Int.le_ceil _
        have h2 : |φ - θ 0| ≤ (⌈|φ - θ 0| / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp h1
        have h3 : (m : ℝ) = (⌈|φ - θ 0| / (2 * Real.pi)⌉ : ℝ) + 1 := by push_cast [m]; rfl
        nlinarith
      have hlo : θ (-(m : ℝ) * c.L) ≤ φ := by
        have h1 := hθ_shift_int (-m) 0
        simp only [zero_add, Int.cast_neg] at h1
        have := (abs_lt.mp hm_bd).1
        linarith
      have hhi : φ ≤ θ ((m : ℝ) * c.L) := by
        have h1 := hθ_shift_int m 0
        simp only [zero_add] at h1
        have := (abs_lt.mp hm_bd).2
        linarith
      rcases intermediate_value_Icc (by nlinarith [c.hL] : -(m : ℝ) * c.L ≤ (m : ℝ) * c.L)
        hθ_cd.continuous.continuousOn ⟨hlo, hhi⟩ with ⟨s, _, hs⟩
      exact ⟨s, hs⟩
    let oIso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective θ hθ_strict hθ_surj
    let ℓ : ℝ → ℝ := oIso.symm
    have hℓ_right : ∀ φ, θ (ℓ φ) = φ := oIso.apply_symm_apply
    exact ⟨c, hc_speed, θ, hθ_cd, hθ_tan, hθ_deriv, hθ_nonneg, hcurv, hinv,
      hθ_strict, hθ_shift, ℓ, oIso.symm_apply_apply, hℓ_right,
      oIso.toHomeomorph.symm.continuous, oIso.symm.strictMono,
      fun φ => by rw [hinv (ℓ φ), hℓ_right]⟩
  rcases hglobal with hpos | hneg
  · let O := mkOriented q hq_speed θq hθq_cd hθq_tan hθq_deriv hpos
    refine ⟨O, fun t => ?_⟩
    rcases hτ_surj t with ⟨s, hs⟩
    refine ⟨s, ?_, ?_⟩
    · show p0.γ t = q.γ s; rw [hq_eq s, hs]
    · show curvature p0.γ t = deriv θq s
      rw [← hs, ← hq_curv s]
      exact O.curv_eq s
  · -- Reverse parametrization `c(s) := q.γ (-s)` to flip outward normal from `-e(θq)` to `+e(θc)`!
    let cγ : ℝ → Plane := fun s => q.γ (-s)
    have hc_per : Function.Periodic cγ q.L := by
      intro s
      simp only [cγ, neg_add]
      have h := q.periodic (-s - q.L)
      rw [← sub_eq_add_neg]
      simpa [sub_add_cancel] using h.symm
    have hc_cd : ContDiff ℝ (n + 2 : ℕ) cγ := q.contDiff.comp contDiff_neg
    have hc_deriv : ∀ s, deriv cγ s = -deriv q.γ (-s) := by
      intro s
      have h : HasDerivAt cγ ((-1 : ℝ) • deriv q.γ (-s)) s :=
        (q.contDiff.differentiable (by norm_num) (-s)).hasDerivAt.scomp s (hasDerivAt_neg s)
      simpa using h.deriv
    have hc_speed : ∀ s, ‖deriv cγ s‖ = 1 := fun s => by rw [hc_deriv s, norm_neg, hq_speed (-s)]
    have hc_reg : ∀ s, deriv cγ s ≠ 0 := fun s h => by have := hc_speed s; simp [h] at this
    have hc_range : Set.range cγ = Γ := by
      rw [← q.range_eq]; ext p
      exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by simpa [cγ] using hs⟩⟩
    have hc_inj : Set.InjOn cγ (Set.Ico 0 q.L) := by
      intro s₁ hs₁ s₂ hs₂ heq
      by_cases h1 : s₁ = 0 <;> by_cases h2 : s₂ = 0
      · rw [h1, h2]
      · exfalso
        have hq_eq : q.γ 0 = q.γ (q.L - s₂) := by
          have : q.γ (q.L - s₂) = q.γ (-s₂) := by
            have := q.periodic (-s₂); simpa [sub_eq_add_neg, add_comm] using this
          rw [this]; simpa [cγ, h1] using heq
        have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 q.L := ⟨le_refl 0, q.hL⟩
        have hs2_Ico : q.L - s₂ ∈ Set.Ico 0 q.L :=
          ⟨by linarith [hs₂.2], by linarith [lt_of_le_of_ne hs₂.1 (Ne.symm h2)]⟩
        have := q.injOn h0_Ico hs2_Ico hq_eq
        linarith [hs₂.2]
      · exfalso
        have hq_eq : q.γ (q.L - s₁) = q.γ 0 := by
          have : q.γ (q.L - s₁) = q.γ (-s₁) := by
            have := q.periodic (-s₁); simpa [sub_eq_add_neg, add_comm] using this
          rw [this]; simpa [cγ, h2] using heq
        have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 q.L := ⟨le_refl 0, q.hL⟩
        have hs1_Ico : q.L - s₁ ∈ Set.Ico 0 q.L :=
          ⟨by linarith [hs₁.2], by linarith [lt_of_le_of_ne hs₁.1 (Ne.symm h1)]⟩
        have := q.injOn hs1_Ico h0_Ico hq_eq
        linarith [hs₁.2]
      · have hq_eq : q.γ (q.L - s₁) = q.γ (q.L - s₂) := by
          have ha : q.γ (q.L - s₁) = q.γ (-s₁) := by
            have := q.periodic (-s₁); simpa [sub_eq_add_neg, add_comm] using this
          have hb : q.γ (q.L - s₂) = q.γ (-s₂) := by
            have := q.periodic (-s₂); simpa [sub_eq_add_neg, add_comm] using this
          rw [ha, hb]; exact heq
        have hs1_Ico : q.L - s₁ ∈ Set.Ico 0 q.L :=
          ⟨by linarith [hs₁.2], by linarith [lt_of_le_of_ne hs₁.1 (Ne.symm h1)]⟩
        have hs2_Ico : q.L - s₂ ∈ Set.Ico 0 q.L :=
          ⟨by linarith [hs₂.2], by linarith [lt_of_le_of_ne hs₂.1 (Ne.symm h2)]⟩
        have := q.injOn hs1_Ico hs2_Ico hq_eq
        linarith
    let c : RegularParam (n + 2 : ℕ) Γ := ⟨q.L, q.hL, cγ, hc_per, hc_cd, hc_reg, hc_range, hc_inj⟩
    let θc : ℝ → ℝ := fun s => θq (-s) + Real.pi
    have hθc_cd : ContDiff ℝ (n + 1 : ℕ) θc := (hθq_cd.comp contDiff_neg).add contDiff_const
    have hθc_tan : ∀ s, deriv c.γ s = tVec (θc s) := fun s => by
      simp only [c, θc, hc_deriv s, hθq_tan (-s), tVec_add_pi]
    have hθc_deriv : ∀ s, deriv θc s = det2 (deriv c.γ s) (deriv (deriv c.γ) s) := by
      intro s
      have h1 : HasDerivAt θc (-deriv θq (-s)) s := by
        have := (hθq_cd.differentiable (by norm_num) (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
        simpa [θc] using this.add_const Real.pi
      have h2 : deriv (deriv c.γ) s = deriv (deriv q.γ) (-s) := by
        have hfun : deriv c.γ = fun u => -deriv q.γ (-u) := funext hc_deriv
        have hq1_d : Differentiable ℝ (deriv q.γ) :=
          differentiable_deriv_of_contDiff2 (q.contDiff.of_le (by norm_cast; omega))
        have hd : HasDerivAt (fun u => -deriv q.γ (-u)) (-((-1 : ℝ) • deriv (deriv q.γ) (-s))) s :=
          ((hq1_d (-s)).hasDerivAt.scomp s (hasDerivAt_neg s)).neg
        rw [hfun, hd.deriv]; simp
      rw [h1.deriv, hθq_deriv (-s), hc_deriv s, h2]
      simp [det2]; ring
    have hθc_inv : ∀ s, c.γ s = invGauss Γ (θc s) := fun s => hneg (-s)
    let O := mkOriented c hc_speed θc hθc_cd hθc_tan hθc_deriv hθc_inv
    refine ⟨O, fun t => ?_⟩
    rcases hτ_surj t with ⟨s, hs⟩
    refine ⟨-s, ?_, ?_⟩
    · show p0.γ t = q.γ (- -s); rw [neg_neg, hq_eq s, hs]
    · show curvature p0.γ t = deriv θc (-s)
      have hcurv_rev : curvature c.γ (-s) = curvature q.γ s := by
        have hcomp := curvature_comp (γ := q.γ) (τ := fun u : ℝ => -u) (s := -s)
          (q.contDiff.of_le (by norm_cast; omega)) contDiff_neg
          (by rw [(hasDerivAt_neg (-s)).deriv]; norm_num)
        simpa [c, cγ, Function.comp_def] using hcomp
      rw [← hs, ← hq_curv s, ← hcurv_rev]
      exact O.curv_eq (-s)

lemma exists_oriented_arclength {n : ℕ} {Γ : Set Plane} (hΓ : IsCkOval (n + 2 : ℕ) Γ) :
    Nonempty (OrientedArcLength n Γ) := by
  rcases hΓ.2 with ⟨p0⟩
  rcases exists_oriented_arclength_of_param hΓ.1 p0 with ⟨O, _⟩
  exact ⟨O⟩

end GKT.Proofs
