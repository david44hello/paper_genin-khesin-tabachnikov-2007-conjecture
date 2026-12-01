/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Basic
public import GKT.Defs.Support
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# Planar Oval Geometry, Support Functions, and Parallel-Chord Involutions

Foundational geometry for strictly convex planar ovals:
- Planar orthonormal frame `{e(θ), t(θ)}`, `det2`, and `RP1` direction helpers.
- Strict convexity consequences: at most two points per line, unique support maximizers,
  `invGauss` continuity and surjectivity (`Set.range (invGauss Γ) = Γ`), `C¹` differentiability
  of the support function `h(θ)` with `h'(θ) = ⟨γ(θ), t(θ)⟩`.
- Tangency points, parallel-chord involutions `f_u`, continuity of `f_u`, conjugate direction
  `v(u)`, exact 2-cycle and mutual conjugacy `v(v(u)) = u`, inscribed parallelogram
  characterization, and deduction of Corollary 1.2 from Theorem 1.1.
-/

open scoped ContDiff RealInnerProductSpace Topology

namespace GKT.Proofs

/-! ## Section 1: Planar Orthonormal Frame `{e(θ), t(θ)}` and `det2` -/

@[simp] lemma mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] lemma mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := rfl

lemma plane_ext_iff {a b : Plane} : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

lemma inner_plane_eq (a b : Plane) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma norm_sq_plane (a : Plane) : ‖a‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
  ring

lemma eVec_apply_zero (θ : ℝ) : eVec θ 0 = Real.cos θ := rfl
lemma eVec_apply_one (θ : ℝ) : eVec θ 1 = Real.sin θ := rfl
lemma tVec_apply_zero (θ : ℝ) : tVec θ 0 = -Real.sin θ := rfl
lemma tVec_apply_one (θ : ℝ) : tVec θ 1 = Real.cos θ := rfl

lemma norm_eVec (θ : ℝ) : ‖eVec θ‖ = 1 := by
  have hsq : ‖eVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane, eVec_apply_zero, eVec_apply_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (eVec θ)]

lemma eVec_ne_zero (θ : ℝ) : eVec θ ≠ 0 := by
  intro h; have := norm_eVec θ; simp [h] at this

lemma norm_tVec (θ : ℝ) : ‖tVec θ‖ = 1 := by
  have hsq : ‖tVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane, tVec_apply_zero, tVec_apply_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (tVec θ)]

lemma tVec_ne_zero (θ : ℝ) : tVec θ ≠ 0 := by
  intro h; have := norm_tVec θ; simp [h] at this

lemma eVec_mem_sphere (θ : ℝ) : eVec θ ∈ Metric.sphere (0 : Plane) 1 := by
  simp [norm_eVec]

lemma eVec_inner_self (θ : ℝ) : ⟪eVec θ, eVec θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eVec]; norm_num

lemma tVec_inner_self (θ : ℝ) : ⟪tVec θ, tVec θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_tVec]; norm_num

lemma eVec_inner_tVec (θ : ℝ) : ⟪eVec θ, tVec θ⟫ = 0 := by
  rw [inner_plane_eq, eVec_apply_zero, eVec_apply_one, tVec_apply_zero, tVec_apply_one]
  ring

lemma tVec_inner_eVec (θ : ℝ) : ⟪tVec θ, eVec θ⟫ = 0 := by
  rw [real_inner_comm, eVec_inner_tVec]

lemma eVec_inner_eVec (θ φ : ℝ) : ⟪eVec θ, eVec φ⟫ = Real.cos (θ - φ) := by
  rw [inner_plane_eq, eVec_apply_zero, eVec_apply_one, eVec_apply_zero, eVec_apply_one,
    Real.cos_sub]

lemma eVec_inner_tVec' (θ φ : ℝ) : ⟪eVec θ, tVec φ⟫ = Real.sin (θ - φ) := by
  rw [inner_plane_eq, eVec_apply_zero, eVec_apply_one, tVec_apply_zero, tVec_apply_one,
    Real.sin_sub]
  ring

lemma tVec_inner_eVec' (θ φ : ℝ) : ⟪tVec θ, eVec φ⟫ = Real.sin (φ - θ) := by
  rw [real_inner_comm, eVec_inner_tVec']

lemma tVec_inner_tVec' (θ φ : ℝ) : ⟪tVec θ, tVec φ⟫ = Real.cos (θ - φ) := by
  rw [inner_plane_eq, tVec_apply_zero, tVec_apply_one, tVec_apply_zero, tVec_apply_one,
    Real.cos_sub]
  ring

lemma plane_decomp (p : Plane) (θ : ℝ) :
    p = ⟪p, eVec θ⟫ • eVec θ + ⟪p, tVec θ⟫ • tVec θ := by
  rw [plane_ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq,
    eVec_apply_zero, eVec_apply_one, tVec_apply_zero, tVec_apply_one]
  have hsc := Real.sin_sq_add_cos_sq θ
  constructor
  · linear_combination -p 0 * hsc
  · linear_combination -p 1 * hsc

lemma eVec_add_pi (θ : ℝ) : eVec (θ + Real.pi) = -eVec θ := by
  rw [plane_ext_iff]
  simp [eVec_apply_zero, eVec_apply_one, Real.cos_add_pi, Real.sin_add_pi]

lemma tVec_add_pi (θ : ℝ) : tVec (θ + Real.pi) = -tVec θ := by
  rw [plane_ext_iff]
  simp [tVec_apply_zero, tVec_apply_one, Real.cos_add_pi, Real.sin_add_pi]

lemma eVec_add_two_pi (θ : ℝ) : eVec (θ + 2 * Real.pi) = eVec θ := by
  rw [plane_ext_iff]
  simp [eVec_apply_zero, eVec_apply_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma tVec_add_two_pi (θ : ℝ) : tVec (θ + 2 * Real.pi) = tVec θ := by
  rw [plane_ext_iff]
  simp [tVec_apply_zero, tVec_apply_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma eVec_periodic : Function.Periodic eVec (2 * Real.pi) := eVec_add_two_pi
lemma tVec_periodic : Function.Periodic tVec (2 * Real.pi) := tVec_add_two_pi

lemma eVec_add_pi_div_two (θ : ℝ) : eVec (θ + Real.pi / 2) = tVec θ := by
  rw [plane_ext_iff]
  simp [eVec_apply_zero, eVec_apply_one, tVec_apply_zero, tVec_apply_one,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

lemma tVec_add_pi_div_two (θ : ℝ) : tVec (θ + Real.pi / 2) = -eVec θ := by
  rw [plane_ext_iff]
  simp [eVec_apply_zero, eVec_apply_one, tVec_apply_zero, tVec_apply_one,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

lemma hasDerivAt_plane_iff {f : ℝ → Plane} {v : Plane} {t : ℝ} :
    HasDerivAt f v t ↔
      HasDerivAt (fun s => f s 0) (v 0) t ∧ HasDerivAt (fun s => f s 1) (v 1) t := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  constructor
  · intro h
    constructor
    · rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h ε hε] with s hs
      have hcoord : |slope (fun s => f s 0) t s - v 0| ≤ ‖slope f t s - v‖ := by
        simpa [slope, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          using PiLp.norm_apply_le (slope f t s - v) 0
      exact lt_of_le_of_lt hcoord (by simpa [dist_eq_norm] using hs)
    · rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h ε hε] with s hs
      have hcoord : |slope (fun s => f s 1) t s - v 1| ≤ ‖slope f t s - v‖ := by
        simpa [slope, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          using PiLp.norm_apply_le (slope f t s - v) 1
      exact lt_of_le_of_lt hcoord (by simpa [dist_eq_norm] using hs)
  · rintro ⟨h0, h1⟩
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds] at h0 h1
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [h0 (ε / 2) hε2, h1 (ε / 2) hε2] with s hs0 hs1
    rw [dist_eq_norm]
    have hsq : ‖slope f t s - v‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_plane]
      have ha : |(slope f t s - v) 0| < ε / 2 := by
        simpa [slope, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.dist_eq] using hs0
      have hb : |(slope f t s - v) 1| < ε / 2 := by
        simpa [slope, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.dist_eq] using hs1
      have ha2 : ((slope f t s - v) 0) ^ 2 < (ε / 2) ^ 2 := by
        nlinarith [abs_lt.mp ha]
      have hb2 : ((slope f t s - v) 1) ^ 2 < (ε / 2) ^ 2 := by
        nlinarith [abs_lt.mp hb]
      nlinarith
    nlinarith [norm_nonneg (slope f t s - v)]

lemma hasDerivAt_eVec (θ : ℝ) : HasDerivAt eVec (tVec θ) θ := by
  rw [hasDerivAt_plane_iff]
  exact ⟨Real.hasDerivAt_cos θ, Real.hasDerivAt_sin θ⟩

lemma hasDerivAt_tVec (θ : ℝ) : HasDerivAt tVec (-eVec θ) θ := by
  rw [hasDerivAt_plane_iff]
  exact ⟨(Real.hasDerivAt_sin θ).neg, Real.hasDerivAt_cos θ⟩

lemma continuous_eVec : Continuous eVec :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_eVec θ).continuousAt

lemma continuous_tVec : Continuous tVec :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_tVec θ).continuousAt

lemma det2_eVec_tVec (θ : ℝ) : det2 (eVec θ) (tVec θ) = 1 := by
  simp only [det2, eVec_apply_zero, eVec_apply_one, tVec_apply_zero, tVec_apply_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

lemma det2_tVec_eVec (θ : ℝ) : det2 (tVec θ) (eVec θ) = -1 := by
  simp only [det2, eVec_apply_zero, eVec_apply_one, tVec_apply_zero, tVec_apply_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

lemma det2_eVec_eVec (θ φ : ℝ) : det2 (eVec θ) (eVec φ) = Real.sin (φ - θ) := by
  simp only [det2, eVec_apply_zero, eVec_apply_one, Real.sin_sub]
  ring

lemma det2_tVec_tVec (θ φ : ℝ) : det2 (tVec θ) (tVec φ) = Real.sin (φ - θ) := by
  simp only [det2, tVec_apply_zero, tVec_apply_one, Real.sin_sub]
  ring

lemma det2_antisymm (a b : Plane) : det2 a b = -det2 b a := by
  simp [det2]; ring

lemma det2_self (a : Plane) : det2 a a = 0 := by
  simp [det2]; ring

lemma det2_add_left (a b c : Plane) : det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2]; ring

lemma det2_add_right (a b c : Plane) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring

lemma det2_smul_left (r : ℝ) (a b : Plane) : det2 (r • a) b = r * det2 a b := by
  simp [det2]; ring

lemma det2_smul_right (r : ℝ) (a b : Plane) : det2 a (r • b) = r * det2 a b := by
  simp [det2]; ring

/-- Every nonzero vector in `ℝ²` is a positive multiple of `eVec θ` for some `θ`. -/
lemma exists_eVec_of_ne_zero {v : Plane} (hv : v ≠ 0) :
    ∃ θ : ℝ, v = ‖v‖ • eVec θ := by
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := norm_sq_plane v
    nlinarith [norm_nonneg z, norm_nonneg v]
  refine ⟨Complex.arg z, ?_⟩
  rw [plane_ext_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, eVec_apply_zero, eVec_apply_one]
  have hcos := Complex.cos_arg (show z ≠ 0 by
    intro h0; have : ‖z‖ = 0 := by simp [h0]
    linarith [hz_norm, hnorm])
  have hsin := Complex.sin_arg z
  rw [hz_norm] at hcos hsin
  constructor
  · have := congrArg (· * ‖v‖) hcos
    have hne : ‖v‖ ≠ 0 := ne_of_gt hnorm
    field_simp [hne] at this ⊢
    simpa [z] using this.symm
  · have := congrArg (· * ‖v‖) hsin
    have hne : ‖v‖ ≠ 0 := ne_of_gt hnorm
    field_simp [hne] at this ⊢
    simpa [z] using this.symm

/-- Every unit vector in `ℝ²` equals `eVec θ` for some `θ`. -/
lemma exists_eVec_of_norm_eq_one {v : Plane} (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, v = eVec θ := by
  have hne : v ≠ 0 := by intro h; simp [h] at hv
  rcases exists_eVec_of_ne_zero hne with ⟨θ, hθ⟩
  exact ⟨θ, by simpa [hv] using hθ⟩

/-- Every direction `u ∈ ℝℙ¹` has an angle `θ` with `u = [t(θ)]`. -/
lemma exists_angle_tVec (u : RP1) :
    ∃ θ : ℝ, u = Projectivization.mk ℝ (tVec θ) (tVec_ne_zero θ) := by
  rcases exists_eVec_of_ne_zero u.rep_nonzero with ⟨φ, hφ⟩
  refine ⟨φ - Real.pi / 2, ?_⟩
  have ht : tVec (φ - Real.pi / 2) = eVec φ := by
    have := eVec_add_pi_div_two (φ - Real.pi / 2)
    simpa [sub_add_cancel] using this.symm
  have hmk : Projectivization.mk ℝ (tVec (φ - Real.pi / 2)) (tVec_ne_zero _) =
      Projectivization.mk ℝ (eVec φ) (eVec_ne_zero φ) := by
    simp only [ht]
  rw [hmk, ← u.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ‖u.rep‖ (ne_of_gt (norm_pos_iff.mpr u.rep_nonzero)), ?_⟩
  simpa [Units.smul_def] using hφ.symm

lemma mem_tVec_submodule_iff (θ : ℝ) (w : Plane) :
    w ∈ (Projectivization.mk ℝ (tVec θ) (tVec_ne_zero θ)).submodule ↔ ⟪w, eVec θ⟫ = 0 := by
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [inner_smul_left, tVec_inner_eVec, mul_zero]
  · intro h
    refine ⟨⟪w, tVec θ⟫, ?_⟩
    have hd := plane_decomp w θ
    rw [h, zero_smul, zero_add] at hd
    exact hd.symm

/-! ## Section 2: Strict Convexity, Support Function, and Inverse Gauss Map -/

/-- A strictly convex compact body `K` has `K` closed, convex, and `frontier K = K \ interior K`. -/
lemma oval_body_props {K : Set Plane} (hcomp : IsCompact K) (hstrict : StrictConvex ℝ K) :
    IsClosed K ∧ Convex ℝ K ∧ frontier K = K \ interior K ∧ frontier K ⊆ K ∧
    IsCompact (frontier K) := by
  have hcl : IsClosed K := hcomp.isClosed
  have hconv : Convex ℝ K := hstrict.convex
  have hfr : frontier K = K \ interior K := by
    rw [frontier, hcl.closure_eq]
  have hsub : frontier K ⊆ K := by rw [hfr]; exact Set.sdiff_subset
  have hfr_comp : IsCompact (frontier K) := hcomp.of_isClosed_subset isClosed_frontier hsub
  exact ⟨hcl, hconv, hfr, hsub, hfr_comp⟩

/-- No three distinct points of a strictly convex oval are collinear. -/
lemma oval_line_at_most_two {Γ : Set Plane} (hΓ : IsOval Γ) {u : RP1}
    {p₁ p₂ p₃ : Plane} (hp₁ : p₁ ∈ Γ) (hp₂ : p₂ ∈ Γ) (hp₃ : p₃ ∈ Γ)
    (h12 : p₂ - p₁ ∈ u.submodule) (h13 : p₃ - p₁ ∈ u.submodule) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  by_contra h
  push Not at h
  rcases h with ⟨hne12, hne13, hne23⟩
  rcases hΓ with ⟨K, hcomp, _, hstrict, rfl⟩
  have ⟨_, _, hfr, hsub, _⟩ := oval_body_props hcomp hstrict
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at h12 h13
  rcases h12 with ⟨s₂, hs₂⟩
  rcases h13 with ⟨s₃, hs₃⟩
  have hp2_eq : p₂ = p₁ + s₂ • u.rep := by rw [hs₂]; abel
  have hp3_eq : p₃ = p₁ + s₃ • u.rep := by rw [hs₃]; abel
  have hs2_ne : s₂ ≠ 0 := by intro h0; apply hne12; rw [hp2_eq, h0, zero_smul, add_zero]
  have hs3_ne : s₃ ≠ 0 := by intro h0; apply hne13; rw [hp3_eq, h0, zero_smul, add_zero]
  have hs23_ne : s₂ ≠ s₃ := by intro heq; apply hne23; rw [hp2_eq, hp3_eq, heq]
  have hnot_int : ∀ x ∈ frontier K, x ∉ interior K := by
    intro x hx; rw [hfr] at hx; exact hx.2
  have hmid : ∀ (a b c : ℝ) (pa pb pc : Plane),
      pa ∈ K → pb ∈ K → pc ∈ frontier K → pa ≠ pb →
      a < c → c < b →
      pa = p₁ + a • u.rep → pb = p₁ + b • u.rep → pc = p₁ + c • u.rep → False := by
    intro a b c pa pb pc hpa hpb hpc hab hac hcb h1 h2 h3
    have hba_pos : 0 < b - a := sub_pos.mpr (lt_trans hac hcb)
    have hba : b - a ≠ 0 := ne_of_gt hba_pos
    have hpc_open : pc ∈ openSegment ℝ pa pb := by
      refine ⟨(b - c) / (b - a), (c - a) / (b - a),
        div_pos (sub_pos.mpr hcb) hba_pos,
        div_pos (sub_pos.mpr hac) hba_pos, ?_, ?_⟩
      · field_simp [hba]; ring
      · rw [h1, h2, h3, smul_add, smul_add, smul_smul, smul_smul]
        have hsum : (b - c) / (b - a) + (c - a) / (b - a) = 1 := by field_simp [hba]; ring
        have hcoeff : (b - c) / (b - a) * a + (c - a) / (b - a) * b = c := by
          field_simp [hba]; ring
        calc ((b - c) / (b - a)) • p₁ + ((b - c) / (b - a) * a) • u.rep +
              (((c - a) / (b - a)) • p₁ + ((c - a) / (b - a) * b) • u.rep)
            = ((b - c) / (b - a) + (c - a) / (b - a)) • p₁ +
              ((b - c) / (b - a) * a + (c - a) / (b - a) * b) • u.rep := by
                rw [add_smul, add_smul]; abel
          _ = p₁ + c • u.rep := by rw [hsum, one_smul, hcoeff]
    exact hnot_int pc hpc (hstrict.openSegment_subset hpa hpb hab hpc_open)
  have h1 : p₁ = p₁ + (0 : ℝ) • u.rep := by simp
  rcases lt_or_gt_of_ne hs2_ne with h2lt | h2gt
  · rcases lt_or_gt_of_ne hs3_ne with h3lt | h3gt
    · rcases lt_or_gt_of_ne hs23_ne with h23 | h32
      · exact hmid s₂ 0 s₃ p₂ p₁ p₃ (hsub hp₂) (hsub hp₁) hp₃ hne12.symm h23 h3lt hp2_eq h1 hp3_eq
      · exact hmid s₃ 0 s₂ p₃ p₁ p₂ (hsub hp₃) (hsub hp₁) hp₂ hne13.symm h32 h2lt hp3_eq h1 hp2_eq
    · exact hmid s₂ s₃ 0 p₂ p₃ p₁ (hsub hp₂) (hsub hp₃) hp₁ hne23 h2lt h3gt hp2_eq hp3_eq h1
  · rcases lt_or_gt_of_ne hs3_ne with h3lt | h3gt
    · exact hmid s₃ s₂ 0 p₃ p₂ p₁ (hsub hp₃) (hsub hp₂) hp₁ hne23.symm h3lt h2gt hp3_eq hp2_eq h1
    · rcases lt_or_gt_of_ne hs23_ne with h23 | h32
      · exact hmid 0 s₃ s₂ p₁ p₃ p₂ (hsub hp₁) (hsub hp₃) hp₂ hne13 h2gt h23 h1 hp3_eq hp2_eq
      · exact hmid 0 s₂ s₃ p₁ p₂ p₃ (hsub hp₁) (hsub hp₂) hp₃ hne12 h3gt h32 h1 hp2_eq hp3_eq

/-- For a strictly convex body `K`, no interior point can maximize a nonzero linear functional. -/
lemma not_max_at_interior {K : Set Plane} {x e : Plane} (hx : x ∈ interior K) (he : e ≠ 0) :
    ∃ y ∈ K, ⟪x, e⟫ < ⟪y, e⟫ := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  rcases hx with ⟨ε, hε, hball⟩
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he
  let y := x + (ε / (2 * ‖e‖)) • e
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : y - x = (ε / (2 * ‖e‖)) • e := by simp [y]
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε / (2 * ‖e‖) * ‖e‖ = ε / 2 := by field_simp [ne_of_gt hne]
    linarith
  refine ⟨y, hball hy_ball, ?_⟩
  simp only [y, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have : 0 < ε / (2 * ‖e‖) * ‖e‖ ^ 2 := by positivity
  linarith

/-- Every nonzero vector `e` attains a unique maximum of `⟪·, e⟫` on a strictly convex compact
body `K`, and this maximizer lies on `frontier K`. -/
lemma existsUnique_support_maximizer {K : Set Plane}
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hstrict : StrictConvex ℝ K)
    {e : Plane} (he : e ≠ 0) :
    ∃! p : Plane, p ∈ K ∧ ∀ q ∈ K, ⟪q, e⟫ ≤ ⟪p, e⟫ := by
  have hK_ne : K.Nonempty := hint.mono interior_subset
  have hcont : ContinuousOn (fun q : Plane => ⟪q, e⟫) K :=
    (continuous_id.inner continuous_const).continuousOn
  rcases hcomp.exists_isMaxOn hK_ne hcont with ⟨p, hpK, hpmax⟩
  refine ⟨p, ⟨hpK, fun q hq => hpmax hq⟩, ?_⟩
  rintro p' ⟨hp'K, hp'max⟩
  by_contra hne
  have hmid : ((1 : ℝ) / 2) • p' + ((1 : ℝ) / 2) • p ∈ interior K :=
    hstrict hp'K hpK hne (by norm_num) (by norm_num) (by norm_num)
  have heq : ⟪p', e⟫ = ⟪p, e⟫ := le_antisymm (hpmax hp'K) (hp'max p hpK)
  rcases not_max_at_interior hmid he with ⟨y, hyK, hygt⟩
  have hmid_val : ⟪((1 : ℝ) / 2) • p' + ((1 : ℝ) / 2) • p, e⟫ = ⟪p, e⟫ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp [heq]; ring
  have hy_le : ⟪y, e⟫ ≤ ⟪p, e⟫ := hpmax hyK
  linarith

lemma support_maximizer_mem_frontier {K : Set Plane}
    (hcomp : IsCompact K) (hstrict : StrictConvex ℝ K) {e p : Plane} (he : e ≠ 0)
    (hpK : p ∈ K) (hpmax : ∀ q ∈ K, ⟪q, e⟫ ≤ ⟪p, e⟫) :
    p ∈ frontier K := by
  have ⟨_, _, hfr, _, _⟩ := oval_body_props hcomp hstrict
  rw [hfr]
  refine ⟨hpK, fun hpint => ?_⟩
  rcases not_max_at_interior hpint he with ⟨y, hyK, hygt⟩
  linarith [hpmax y hyK]

lemma invGauss_spec {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    invGauss Γ θ ∈ Γ ∧
    supportFn Γ θ = ⟪invGauss Γ θ, eVec θ⟫ ∧
    (∀ q ∈ Γ, ⟪q, eVec θ⟫ ≤ supportFn Γ θ) ∧
    (∀ q ∈ Γ, ⟪q, eVec θ⟫ = supportFn Γ θ → q = invGauss Γ θ) := by
  rcases hΓ with ⟨K, hcomp, hint, hstrict, rfl⟩
  have ⟨_, _, _, hsub, _⟩ := oval_body_props hcomp hstrict
  rcases existsUnique_support_maximizer hcomp hint hstrict (eVec_ne_zero θ) with
    ⟨p₀, ⟨hp₀K, hp₀max⟩, hp₀uniq⟩
  have hp₀fr : p₀ ∈ frontier K := support_maximizer_mem_frontier hcomp hstrict (eVec_ne_zero θ) hp₀K hp₀max
  have hsup : supportFn (frontier K) θ = ⟪p₀, eVec θ⟫ := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨⟪p₀, eVec θ⟫, p₀, hp₀fr, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact hp₀max q (hsub hq)
    · apply le_csSup
      · refine ⟨⟪p₀, eVec θ⟫, ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact hp₀max q (hsub hq)
      · exact ⟨p₀, hp₀fr, rfl⟩
  have hex : ∃ p ∈ frontier K, ⟪p, eVec θ⟫ = supportFn (frontier K) θ :=
    ⟨p₀, hp₀fr, hsup.symm⟩
  have hinv_eq : invGauss (frontier K) θ = p₀ := by
    unfold invGauss
    split_ifs with hch_ex
    · have hch := Classical.choose_spec hch_ex
      apply hp₀uniq (Classical.choose hch_ex)
      refine ⟨hsub hch.1, fun q hq => ?_⟩
      rw [hch.2, hsup]
      exact hp₀max q hq
    · exact absurd hex hch_ex
  rw [hinv_eq]
  refine ⟨hp₀fr, hsup, fun q hq => ?_, fun q hq heq => ?_⟩
  · rw [hsup]; exact hp₀max q (hsub hq)
  · apply hp₀uniq q
    refine ⟨hsub hq, fun r hr => ?_⟩
    rw [heq, hsup]
    exact hp₀max r hr

lemma invGauss_mem {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) : invGauss Γ θ ∈ Γ :=
  (invGauss_spec hΓ θ).1

lemma supportFn_eq_inner {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    supportFn Γ θ = ⟪invGauss Γ θ, eVec θ⟫ :=
  (invGauss_spec hΓ θ).2.1

lemma inner_le_supportFn {Γ : Set Plane} (hΓ : IsOval Γ) {q : Plane} (hq : q ∈ Γ) (θ : ℝ) :
    ⟪q, eVec θ⟫ ≤ supportFn Γ θ :=
  (invGauss_spec hΓ θ).2.2.1 q hq

lemma eq_invGauss_of_inner_eq {Γ : Set Plane} (hΓ : IsOval Γ) {q : Plane} (hq : q ∈ Γ)
    {θ : ℝ} (heq : ⟪q, eVec θ⟫ = supportFn Γ θ) : q = invGauss Γ θ :=
  (invGauss_spec hΓ θ).2.2.2 q hq heq

lemma inner_lt_supportFn_of_ne {Γ : Set Plane} (hΓ : IsOval Γ) {q : Plane} (hq : q ∈ Γ)
    {θ : ℝ} (hne : q ≠ invGauss Γ θ) : ⟪q, eVec θ⟫ < supportFn Γ θ :=
  lt_of_le_of_ne (inner_le_supportFn hΓ hq θ) fun heq => hne (eq_invGauss_of_inner_eq hΓ hq heq)

lemma supportFn_periodic {Γ : Set Plane} : Function.Periodic (supportFn Γ) (2 * Real.pi) := by
  intro θ; simp [supportFn, eVec_add_two_pi]

lemma invGauss_periodic {Γ : Set Plane} : Function.Periodic (invGauss Γ) (2 * Real.pi) := by
  intro θ
  have he : eVec (θ + 2 * Real.pi) = eVec θ := eVec_add_two_pi θ
  have hs : supportFn Γ (θ + 2 * Real.pi) = supportFn Γ θ := supportFn_periodic θ
  unfold invGauss
  revert he hs
  generalize eVec (θ + 2 * Real.pi) = e1
  generalize supportFn Γ (θ + 2 * Real.pi) = s1
  rintro rfl rfl
  rfl

lemma widthFn_periodic {Γ : Set Plane} : Function.Periodic (widthFn Γ) Real.pi := by
  intro θ
  have h2 : supportFn Γ (θ + Real.pi + Real.pi) = supportFn Γ θ := by
    have : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
    rw [this, supportFn_periodic]
  unfold widthFn
  rw [h2, add_comm]

lemma widthFn_pos {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) : 0 < widthFn Γ θ := by
  rcases hΓ with ⟨K, hcomp, ⟨x₀, hx₀⟩, hstrict, rfl⟩
  have ⟨_, _, _, hsub, _⟩ := oval_body_props hcomp hstrict
  have h1 : ⟪x₀, eVec θ⟫ < supportFn (frontier K) θ := by
    rcases not_max_at_interior hx₀ (eVec_ne_zero θ) with ⟨y, hyK, hygt⟩
    rcases existsUnique_support_maximizer hcomp ⟨x₀, hx₀⟩ hstrict (eVec_ne_zero θ) with
      ⟨p₀, ⟨hp₀K, hp₀max⟩, _⟩
    have hp₀fr := support_maximizer_mem_frontier hcomp hstrict (eVec_ne_zero θ) hp₀K hp₀max
    have hle : ⟪p₀, eVec θ⟫ ≤ supportFn (frontier K) θ :=
      inner_le_supportFn ⟨K, hcomp, ⟨x₀, hx₀⟩, hstrict, rfl⟩ hp₀fr θ
    linarith [hp₀max y hyK]
  have h2 : ⟪x₀, eVec (θ + Real.pi)⟫ < supportFn (frontier K) (θ + Real.pi) := by
    rcases not_max_at_interior hx₀ (eVec_ne_zero (θ + Real.pi)) with ⟨y, hyK, hygt⟩
    rcases existsUnique_support_maximizer hcomp ⟨x₀, hx₀⟩ hstrict (eVec_ne_zero (θ + Real.pi)) with
      ⟨p₀, ⟨hp₀K, hp₀max⟩, _⟩
    have hp₀fr := support_maximizer_mem_frontier hcomp hstrict (eVec_ne_zero (θ + Real.pi)) hp₀K hp₀max
    have hle : ⟪p₀, eVec (θ + Real.pi)⟫ ≤ supportFn (frontier K) (θ + Real.pi) :=
      inner_le_supportFn ⟨K, hcomp, ⟨x₀, hx₀⟩, hstrict, rfl⟩ hp₀fr (θ + Real.pi)
    linarith [hp₀max y hyK]
  have hneg : ⟪x₀, eVec (θ + Real.pi)⟫ = -⟪x₀, eVec θ⟫ := by
    rw [eVec_add_pi, inner_neg_right]
  unfold widthFn
  linarith

lemma halfWidth_pos {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) : 0 < halfWidth Γ θ := by
  unfold halfWidth; linarith [widthFn_pos hΓ θ]

lemma invGauss_ne_antipodal {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    invGauss Γ θ ≠ invGauss Γ (θ + Real.pi) := by
  intro heq
  have h1 := supportFn_eq_inner hΓ θ
  have h2 := supportFn_eq_inner hΓ (θ + Real.pi)
  rw [← heq, eVec_add_pi, inner_neg_right] at h2
  have hw := widthFn_pos hΓ θ
  unfold widthFn at hw
  linarith

/-- Continuity of the inverse Gauss map `θ ↦ γ(θ)` for every strictly convex oval. -/
lemma continuous_invGauss {Γ : Set Plane} (hΓ : IsOval Γ) : Continuous (invGauss Γ) := by
  rcases hΓ with ⟨K, hcomp, hint, hstrict, rfl⟩
  have hΓ : IsOval (frontier K) := ⟨K, hcomp, hint, hstrict, rfl⟩
  have ⟨_, _, _, _, hfr_comp⟩ := oval_body_props hcomp hstrict
  rw [continuous_iff_continuousAt]
  intro θ
  apply hfr_comp.tendsto_nhds_of_unique_mapClusterPt
  · exact Filter.Eventually.of_forall fun φ => invGauss_mem hΓ φ
  · intro p hp_mem hp
    apply eq_invGauss_of_inner_eq hΓ hp_mem
    apply le_antisymm (inner_le_supportFn hΓ hp_mem θ)
    rw [supportFn_eq_inner hΓ θ]
    rw [MapClusterPt, clusterPt_iff_nonempty] at hp
    by_contra hlt
    push Not at hlt
    set δ := ⟪invGauss (frontier K) θ, eVec θ⟫ - ⟪p, eVec θ⟫
    have hδ : 0 < δ := sub_pos.mpr hlt
    set M := ‖p - invGauss (frontier K) θ‖ + 1
    have hM : 0 < M := by positivity
    let U : Set Plane := {q : Plane | ‖q - p‖ < δ / 3}
    let V : Set ℝ := {φ : ℝ | ‖eVec φ - eVec θ‖ < δ / (3 * M)}
    have hU : IsOpen U := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hV : IsOpen V := isOpen_lt (continuous_eVec.sub continuous_const).norm continuous_const
    have hpU : p ∈ U := by simp [U, hδ]
    have hθV : θ ∈ V := by
      show ‖eVec θ - eVec θ‖ < δ / (3 * M)
      rw [sub_self, norm_zero]
      positivity
    have hne := hp (hU.mem_nhds hpU) (Filter.image_mem_map (hV.mem_nhds hθV))
    rcases hne with ⟨q, hqU, φ, hφV, hqeq⟩
    have h1 : |⟪q - p, eVec φ⟫| < δ / 3 := by
      calc |⟪q - p, eVec φ⟫| ≤ ‖q - p‖ * ‖eVec φ‖ := abs_real_inner_le_norm _ _
        _ = ‖q - p‖ := by rw [norm_eVec, mul_one]
        _ < δ / 3 := hqU
    have h2 : |⟪p - invGauss (frontier K) θ, eVec φ - eVec θ⟫| < δ / 3 := by
      have hleM : ‖p - invGauss (frontier K) θ‖ < M := by simp [M]
      have hφ_lt : ‖eVec φ - eVec θ‖ < δ / (3 * M) := hφV
      calc |⟪p - invGauss (frontier K) θ, eVec φ - eVec θ⟫|
            ≤ ‖p - invGauss (frontier K) θ‖ * ‖eVec φ - eVec θ‖ := abs_real_inner_le_norm _ _
        _ ≤ M * ‖eVec φ - eVec θ‖ := mul_le_mul_of_nonneg_right (le_of_lt hleM) (norm_nonneg _)
        _ < M * (δ / (3 * M)) := mul_lt_mul_of_pos_left hφ_lt hM
        _ = δ / 3 := by field_simp [ne_of_gt hM]
    have hdiff_id : ⟪q, eVec φ⟫ - ⟪invGauss (frontier K) θ, eVec φ⟫ =
        -δ + ⟪q - p, eVec φ⟫ + ⟪p - invGauss (frontier K) θ, eVec φ - eVec θ⟫ := by
      rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [δ]; ring
    have hstrict_lt : ⟪q, eVec φ⟫ < ⟪invGauss (frontier K) θ, eVec φ⟫ := by
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2]
    rw [← hqeq] at hstrict_lt
    have hle : ⟪invGauss (frontier K) θ, eVec φ⟫ ≤ ⟪invGauss (frontier K) φ, eVec φ⟫ := by
      rw [← supportFn_eq_inner hΓ φ]
      exact inner_le_supportFn hΓ (invGauss_mem hΓ θ) φ
    linarith

/-- Support function `h(θ)` is `C¹` with derivative `h'(θ) = ⟨γ(θ), t(θ)⟩`. -/
lemma hasDerivAt_supportFn {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    HasDerivAt (supportFn Γ) ⟪invGauss Γ θ, tVec θ⟫ θ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Filter.Tendsto (fun φ => ⟪invGauss Γ θ, slope eVec θ φ⟫) (𝓝[≠] θ)
      (𝓝 ⟪invGauss Γ θ, tVec θ⟫) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_eVec θ))
  have h2 : Filter.Tendsto (fun φ => ⟪invGauss Γ φ, slope eVec θ φ⟫) (𝓝[≠] θ)
      (𝓝 ⟪invGauss Γ θ, tVec θ⟫) := by
    have hinv : Filter.Tendsto (invGauss Γ) (𝓝[≠] θ) (𝓝 (invGauss Γ θ)) :=
      (continuous_invGauss hΓ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hinv.inner (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_eVec θ))
  have hsq_pos : ∀ φ, θ < φ →
      ⟪invGauss Γ θ, slope eVec θ φ⟫ ≤ slope (supportFn Γ) θ φ ∧
      slope (supportFn Γ) θ φ ≤ ⟪invGauss Γ φ, slope eVec θ φ⟫ := by
    intro φ hφ
    have hpos : 0 < φ - θ := sub_pos.mpr hφ
    have hlo : ⟪invGauss Γ θ, eVec φ - eVec θ⟫ ≤ supportFn Γ φ - supportFn Γ θ := by
      rw [inner_sub_right, ← supportFn_eq_inner hΓ θ]
      linarith [inner_le_supportFn hΓ (invGauss_mem hΓ θ) φ]
    have hhi : supportFn Γ φ - supportFn Γ θ ≤ ⟪invGauss Γ φ, eVec φ - eVec θ⟫ := by
      rw [inner_sub_right, ← supportFn_eq_inner hΓ φ]
      linarith [inner_le_supportFn hΓ (invGauss_mem hΓ φ) θ]
    simp only [slope_def_field, slope_def_module, inner_smul_right]
    constructor
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (le_of_lt hpos))
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (le_of_lt hpos))
  have hsq_neg : ∀ φ, φ < θ →
      ⟪invGauss Γ φ, slope eVec θ φ⟫ ≤ slope (supportFn Γ) θ φ ∧
      slope (supportFn Γ) θ φ ≤ ⟪invGauss Γ θ, slope eVec θ φ⟫ := by
    intro φ hφ
    have hneg : φ - θ < 0 := sub_neg.mpr hφ
    have hlo : ⟪invGauss Γ θ, eVec φ - eVec θ⟫ ≤ supportFn Γ φ - supportFn Γ θ := by
      rw [inner_sub_right, ← supportFn_eq_inner hΓ θ]
      linarith [inner_le_supportFn hΓ (invGauss_mem hΓ θ) φ]
    have hhi : supportFn Γ φ - supportFn Γ θ ≤ ⟪invGauss Γ φ, eVec φ - eVec θ⟫ := by
      rw [inner_sub_right, ← supportFn_eq_inner hΓ φ]
      linarith [inner_le_supportFn hΓ (invGauss_mem hΓ φ) θ]
    simp only [slope_def_field, slope_def_module, inner_smul_right]
    constructor
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonpos_left hhi (inv_nonpos.mpr (le_of_lt hneg))
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonpos_left hlo (inv_nonpos.mpr (le_of_lt hneg))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1.min h2)
    (by simpa using h1.max h2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with φ (hφ : φ ≠ θ)
    rcases lt_or_gt_of_ne hφ with hlt | hgt
    · exact le_trans (min_le_right _ _) (hsq_neg φ hlt).1
    · exact le_trans (min_le_left _ _) (hsq_pos φ hgt).1
  · filter_upwards [self_mem_nhdsWithin] with φ (hφ : φ ≠ θ)
    rcases lt_or_gt_of_ne hφ with hlt | hgt
    · exact le_trans (hsq_neg φ hlt).2 (le_max_left _ _)
    · exact le_trans (hsq_pos φ hgt).2 (le_max_right _ _)

lemma deriv_supportFn {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    deriv (supportFn Γ) θ = ⟪invGauss Γ θ, tVec θ⟫ :=
  (hasDerivAt_supportFn hΓ θ).deriv

/-- Support-function reconstruction `γ(θ) = h(θ) e(θ) + h'(θ) t(θ)` holds for every oval. -/
lemma invGauss_eq_support_decomp {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    invGauss Γ θ = supportFn Γ θ • eVec θ + deriv (supportFn Γ) θ • tVec θ := by
  rw [supportFn_eq_inner hΓ θ, deriv_supportFn hΓ θ]
  exact plane_decomp (invGauss Γ θ) θ

lemma symCurve_eq_halfWidth_decomp {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    symCurve Γ θ = halfWidth Γ θ • eVec θ + deriv (halfWidth Γ) θ • tVec θ := by
  have h1 := invGauss_eq_support_decomp hΓ θ
  have h2 := invGauss_eq_support_decomp hΓ (θ + Real.pi)
  have hw_deriv : HasDerivAt (halfWidth Γ)
      ((deriv (supportFn Γ) θ + deriv (supportFn Γ) (θ + Real.pi)) / 2) θ := by
    have ha : HasDerivAt (supportFn Γ) (deriv (supportFn Γ) θ) θ := by
      rw [deriv_supportFn hΓ θ]; exact hasDerivAt_supportFn hΓ θ
    have hb : HasDerivAt (fun s => supportFn Γ (s + Real.pi)) (deriv (supportFn Γ) (θ + Real.pi)) θ := by
      rw [deriv_supportFn hΓ (θ + Real.pi)]
      have hcomp := (hasDerivAt_supportFn hΓ (θ + Real.pi)).comp θ ((hasDerivAt_id θ).add_const Real.pi)
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp
    have hsum : HasDerivAt (fun s => (supportFn Γ s + supportFn Γ (s + Real.pi)) / 2)
        ((deriv (supportFn Γ) θ + deriv (supportFn Γ) (θ + Real.pi)) / 2) θ :=
      (ha.add hb).div_const 2
    exact hsum
  rw [hw_deriv.deriv]
  unfold symCurve halfWidth widthFn
  rw [h1, h2, eVec_add_pi, tVec_add_pi]
  simp only [smul_neg]
  module

lemma symCurve_inner_eVec {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    ⟪symCurve Γ θ, eVec θ⟫ = halfWidth Γ θ := by
  rw [symCurve_eq_halfWidth_decomp hΓ θ, inner_add_left, inner_smul_left, inner_smul_left,
    eVec_inner_self, tVec_inner_eVec]
  simp

lemma symCurve_ne_zero {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) : symCurve Γ θ ≠ 0 := by
  intro h0
  have := symCurve_inner_eVec hΓ θ
  rw [h0, inner_zero_left] at this
  linarith [halfWidth_pos hΓ θ]

/-- Surjectivity of the inverse Gauss map: `Set.range (invGauss Γ) = Γ` for every oval. -/
lemma invGauss_range {Γ : Set Plane} (hΓ : IsOval Γ) : Set.range (invGauss Γ) = Γ := by
  ext p
  constructor
  · rintro ⟨θ, rfl⟩; exact invGauss_mem hΓ θ
  · intro hp
    rcases hΓ with ⟨K, hcomp, hint, hstrict, rfl⟩
    have hΓ : IsOval (frontier K) := ⟨K, hcomp, hint, hstrict, rfl⟩
    have ⟨hcl, hconv, hfr, hsub, _⟩ := oval_body_props hcomp hstrict
    have hp_not_int : p ∉ interior K := by rw [hfr] at hp; exact hp.2
    rcases geometric_hahn_banach_point_open hconv.interior isOpen_interior hp_not_int with
      ⟨f, hf_sep⟩
    let v : Plane := mkPlane (f (mkPlane 1 0)) (f (mkPlane 0 1))
    have hv_inner : ∀ x : Plane, ⟪v, x⟫ = f x := by
      intro x
      have hx_dec : x = x 0 • mkPlane 1 0 + x 1 • mkPlane 0 1 := by
        rw [plane_ext_iff]; simp
      conv_rhs => rw [hx_dec]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_plane_eq]
      simp [v, mul_comm]
    have hv_ne : v ≠ 0 := by
      intro hv0
      rcases hint with ⟨x₀, hx₀⟩
      have hlt := hf_sep x₀ hx₀
      rw [← hv_inner p, ← hv_inner x₀, hv0, inner_zero_left, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    rcases exists_eVec_of_ne_zero (neg_ne_zero.mpr hv_ne) with ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    symm
    apply eq_invGauss_of_inner_eq hΓ hp
    apply le_antisymm (inner_le_supportFn hΓ hp θ)
    rw [supportFn_eq_inner hΓ θ]
    -- Show `⟪q, eVec θ⟫ ≤ ⟪p, eVec θ⟫` for every `q ∈ K = closure (interior K)`.
    have hcl_int : closure (interior K) = K :=
      (hconv.closure_interior_eq_closure_of_nonempty_interior hint).trans hcl.closure_eq
    have hq_cl : invGauss (frontier K) θ ∈ closure (interior K) := by
      rw [hcl_int]; exact hsub (invGauss_mem hΓ θ)
    have hle_int : ∀ x ∈ interior K, ⟪x, eVec θ⟫ ≤ ⟪p, eVec θ⟫ := by
      intro x hx
      have hlt : f p < f x := hf_sep x hx
      rw [← hv_inner p, ← hv_inner x] at hlt
      have hnorm : 0 < ‖-v‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hv_ne)
      have h1 : ⟪-v, x⟫ < ⟪-v, p⟫ := by
        rw [inner_neg_left, inner_neg_left]; linarith
      rw [hθ, inner_smul_left, inner_smul_left] at h1
      simp only [RCLike.conj_to_real] at h1
      have h2 : ⟪eVec θ, x⟫ < ⟪eVec θ, p⟫ := (mul_lt_mul_iff_right₀ hnorm).mp h1
      rw [real_inner_comm (eVec θ) x, real_inner_comm (eVec θ) p]
      exact le_of_lt h2
    have hclosed : IsClosed {x : Plane | ⟪x, eVec θ⟫ ≤ ⟪p, eVec θ⟫} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact closure_minimal hle_int hclosed hq_cl

/-! ## Section 3: Tangency Points, Parallel-Chord Involutions, and Conjugate Directions -/

/-- A ray starting from a boundary point `p ∈ frontier K` through an interior point
`x ∈ interior K` exits the compact convex body `K` at a unique second boundary point
`q = p + t* • (x - p)` with `t* > 1`. -/
lemma ray_through_interior_exits_frontier {K : Set Plane}
    (hcomp : IsCompact K) (hstrict : StrictConvex ℝ K)
    {p x : Plane} (hp : p ∈ frontier K) (hx : x ∈ interior K) :
    ∃ (t : ℝ), 1 < t ∧ p + t • (x - p) ∈ frontier K := by
  have ⟨hcl, hconv, hfr, hsub, _⟩ := oval_body_props hcomp hstrict
  have hxp_ne : x - p ≠ 0 := by
    intro h0
    have heq : x = p := sub_eq_zero.mp h0
    rw [hfr] at hp
    exact hp.2 (heq ▸ hx)
  let r : ℝ → Plane := fun t => p + t • (x - p)
  have hr_cont : Continuous r := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ r t ∈ K}
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨by norm_num, interior_subset ?_⟩
    simpa [r] using hx
  -- Since `x ∈ interior K`, `r(1 + ε) ∈ K` for some `ε > 0`.
  have hex_gt1 : ∃ t₁ : ℝ, 1 < t₁ ∧ t₁ ∈ S := by
    have hx_nhds : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    have hlim : Filter.Tendsto r (𝓝 1) (𝓝 x) := by
      have : r 1 = x := by simp [r]
      rw [← this]; exact hr_cont.continuousAt
    rcases Metric.mem_nhds_iff.mp (hlim hx_nhds) with ⟨ε, hε, hball⟩
    refine ⟨1 + ε / 2, by linarith, by linarith, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : 1 + ε / 2 - 1 = ε / 2 := by ring
    rw [this, abs_of_pos (half_pos hε)]
    linarith
  -- Since `K` is bounded, `S` is bounded above.
  have hbdd : BddAbove S := by
    rcases hcomp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    refine ⟨(R + ‖p‖) / ‖x - p‖, ?_⟩
    rintro t ⟨ht0, hrt⟩
    have hnorm_rt : ‖r t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hrt
    have h1 : t * ‖x - p‖ = ‖t • (x - p)‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
    have h2 : ‖t • (x - p)‖ ≤ ‖r t‖ + ‖p‖ := by
      have : t • (x - p) = r t - p := by simp [r]
      rw [this]; exact norm_sub_le _ _
    have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr hxp_ne
    rw [le_div_iff₀ hpos]
    linarith
  set tstar := sSup S
  rcases hex_gt1 with ⟨t₁, ht₁_gt, ht₁_mem⟩
  have htstar_gt1 : 1 < tstar := lt_of_lt_of_le ht₁_gt (le_csSup hbdd ht₁_mem)
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hcl.preimage hr_cont)
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem ⟨1, h1_mem⟩ hbdd
  refine ⟨tstar, htstar_gt1, ?_⟩
  rw [hfr]
  refine ⟨htstar_mem.2, fun hint => ?_⟩
  have hlim : Filter.Tendsto r (𝓝 tstar) (𝓝 (r tstar)) := hr_cont.continuousAt
  rcases Metric.mem_nhds_iff.mp (hlim (mem_interior_iff_mem_nhds.mp hint)) with ⟨ε, hε, hball⟩
  have hmem' : tstar + ε / 2 ∈ S := by
    refine ⟨by linarith, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : tstar + ε / 2 - tstar = ε / 2 := by ring
    rw [this, abs_of_pos (half_pos hε)]
    linarith
  linarith [le_csSup hbdd hmem']

/-- For `u = [t(θ)]`, the `u`-tangency points of a strictly convex oval `Γ` are precisely the
two antipodal Gauss points `γ(θ)` and `γ(θ + π)`. -/
lemma isTangencyPoint_tVec_iff {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) (p : Plane) :
    IsTangencyPoint Γ (Projectivization.mk ℝ (tVec θ) (tVec_ne_zero θ)) p ↔
      p = invGauss Γ θ ∨ p = invGauss Γ (θ + Real.pi) := by
  let u : RP1 := Projectivization.mk ℝ (tVec θ) (tVec_ne_zero θ)
  constructor
  · rintro ⟨hpΓ, huniq⟩
    by_contra hne
    push Not at hne
    rcases hne with ⟨hne1, hne2⟩
    have hlt_top : ⟪p, eVec θ⟫ < supportFn Γ θ := inner_lt_supportFn_of_ne hΓ hpΓ hne1
    have hlt_bot : ⟪p, eVec (θ + Real.pi)⟫ < supportFn Γ (θ + Real.pi) :=
      inner_lt_supportFn_of_ne hΓ hpΓ hne2
    rw [eVec_add_pi, inner_neg_right] at hlt_bot
    -- Find an interior point `x` on the open segment between `γ(θ+π)` and `γ(θ)` with the same `e(θ)`-height.
    set a := -supportFn Γ (θ + Real.pi)
    set b := supportFn Γ θ
    have ha_lt_p : a < ⟪p, eVec θ⟫ := by linarith
    have hp_lt_b : ⟪p, eVec θ⟫ < b := hlt_top
    have hab : 0 < b - a := by linarith
    set lam : ℝ := (⟪p, eVec θ⟫ - a) / (b - a)
    have hlam0 : 0 < lam := div_pos (by linarith) hab
    have hlam1 : lam < 1 := (div_lt_one hab).mpr (by linarith)
    rcases hΓ with ⟨K, hcomp, hint, hstrict, rfl⟩
    have hΓ : IsOval (frontier K) := ⟨K, hcomp, hint, hstrict, rfl⟩
    have ⟨_, _, _, hsub, _⟩ := oval_body_props hcomp hstrict
    set p_top := invGauss (frontier K) θ
    set p_bot := invGauss (frontier K) (θ + Real.pi)
    set x := (1 - lam) • p_bot + lam • p_top
    have hx_int : x ∈ interior K :=
      hstrict (hsub (invGauss_mem hΓ (θ + Real.pi))) (hsub (invGauss_mem hΓ θ))
        (invGauss_ne_antipodal hΓ θ).symm (by linarith) hlam0 (by ring)
    have hx_inner : ⟪x, eVec θ⟫ = ⟪p, eVec θ⟫ := by
      have htop_eq : ⟪p_top, eVec θ⟫ = b := (supportFn_eq_inner hΓ θ).symm
      have hbot_eq : ⟪p_bot, eVec θ⟫ = a := by
        have := supportFn_eq_inner hΓ (θ + Real.pi)
        rw [eVec_add_pi, inner_neg_right] at this
        linarith
      rw [inner_add_left, inner_smul_left, inner_smul_left, htop_eq, hbot_eq]
      simp only [RCLike.conj_to_real]
      have hba_ne : b - a ≠ 0 := ne_of_gt hab
      simp only [lam]
      field_simp [hba_ne]
      ring
    rcases ray_through_interior_exits_frontier hcomp hstrict hpΓ hx_int with ⟨t, ht1, hqΓ⟩
    set q := p + t • (x - p)
    have hq_ne_p : q ≠ p := by
      intro heq
      have h0 : t • (x - p) = 0 := by
        have hqp0 : q - p = 0 := by rw [heq, sub_self]
        simpa [q] using hqp0
      rcases smul_eq_zero.mp h0 with ht0 | hxp0
      · linarith
      · have : x = p := sub_eq_zero.mp hxp0
        have ⟨_, _, hfr, _, _⟩ := oval_body_props hcomp hstrict
        rw [hfr] at hpΓ
        exact hpΓ.2 (this ▸ hx_int)
    have hq_sub : q - p ∈ u.submodule := by
      rw [mem_tVec_submodule_iff]
      have hqp : q - p = t • (x - p) := by simp [q]
      rw [hqp, inner_smul_left, inner_sub_left, hx_inner, sub_self, mul_zero]
    exact hq_ne_p (huniq q hqΓ hq_sub)
  · rintro (rfl | rfl)
    · refine ⟨invGauss_mem hΓ θ, fun q hq hsub => ?_⟩
      rw [mem_tVec_submodule_iff, inner_sub_left, sub_eq_zero] at hsub
      apply eq_invGauss_of_inner_eq hΓ hq
      rw [hsub, ← supportFn_eq_inner hΓ θ]
    · refine ⟨invGauss_mem hΓ (θ + Real.pi), fun q hq hsub => ?_⟩
      rw [mem_tVec_submodule_iff, inner_sub_left, sub_eq_zero] at hsub
      apply eq_invGauss_of_inner_eq hΓ hq
      rw [eVec_add_pi, inner_neg_right, hsub, ← inner_neg_right, ← eVec_add_pi,
        ← supportFn_eq_inner hΓ (θ + Real.pi)]

/-- Every direction `u ∈ ℝℙ¹` has exactly two distinct `u`-tangency points on an oval `Γ`. -/
lemma exists_two_tangencyPoints {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) :
    ∃ A B : Plane, A ≠ B ∧ ∀ p : Plane, IsTangencyPoint Γ u p ↔ p = A ∨ p = B := by
  rcases exists_angle_tVec u with ⟨θ, rfl⟩
  exact ⟨invGauss Γ θ, invGauss Γ (θ + Real.pi), invGauss_ne_antipodal hΓ θ,
    isTangencyPoint_tVec_iff hΓ θ⟩

/-- Characterization of `chordInvolution` on a strictly convex oval: at a non-tangency point `p`,
it returns the unique other point `q ∈ Γ` on `p + u`; at a tangency point, it fixes `p`. -/
lemma chordInvolution_spec {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) (p : Γ) :
    (chordInvolution Γ u p).1 - p.1 ∈ u.submodule ∧
    (chordInvolution Γ u p = p ↔ IsTangencyPoint Γ u p.1) ∧
    (∀ q : Γ, q ≠ p → q.1 - p.1 ∈ u.submodule → chordInvolution Γ u p = q) := by
  have huniq : ∀ q₁ q₂ : Plane, q₁ ∈ Γ → q₂ ∈ Γ →
      q₁ ≠ p.1 → q₂ ≠ p.1 → q₁ - p.1 ∈ u.submodule → q₂ - p.1 ∈ u.submodule → q₁ = q₂ := by
    intro q₁ q₂ h1 h2 hne1 hne2 hs1 hs2
    rcases oval_line_at_most_two hΓ p.2 h1 h2 hs1 hs2 with h | h | h
    · exact absurd h.symm hne1
    · exact absurd h.symm hne2
    · exact h
  by_cases hex : ∃ q ∈ Γ, q ≠ p.1 ∧ q - p.1 ∈ u.submodule
  · have hf : chordInvolution Γ u p = ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ := by
      unfold chordInvolution
      simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    refine ⟨?_, ?_, ?_⟩
    · rw [hf]; exact hch.2.2
    · constructor
      · intro heq
        have : (chordInvolution Γ u p).1 = p.1 := congrArg Subtype.val heq
        rw [hf] at this
        exact absurd this hch.2.1
      · intro htang
        rcases hex with ⟨q, hqΓ, hqne, hqsub⟩
        exact absurd (htang.2 q hqΓ hqsub) hqne
    · intro q hqne hqsub
      apply Subtype.ext
      rw [hf]
      exact huniq _ q.1 hch.1 q.2 hch.2.1 (fun h => hqne (Subtype.ext h)) hch.2.2 hqsub
  · have hf : chordInvolution Γ u p = p := by
      unfold chordInvolution
      simp only [hex, ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hf, sub_self]; exact Submodule.zero_mem _
    · constructor
      · intro _
        refine ⟨p.2, fun q hqΓ hqsub => ?_⟩
        by_contra hne
        exact hex ⟨q, hqΓ, hne, hqsub⟩
      · intro _; exact hf
    · intro q hqne hqsub
      exact absurd ⟨q.1, q.2, fun h => hqne (Subtype.ext h), hqsub⟩ hex

lemma chordInvolution_involutive {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) :
    chordInvolution Γ u ∘ chordInvolution Γ u = id := by
  funext p
  simp only [Function.comp_apply, id_eq]
  set q := chordInvolution Γ u p
  have hspec := chordInvolution_spec hΓ u p
  by_cases hqp : q = p
  · rw [hqp]; exact hqp
  · apply (chordInvolution_spec hΓ u q).2.2 p (Ne.symm hqp)
    have : p.1 - q.1 = -(q.1 - p.1) := by abel
    rw [this]
    exact Submodule.neg_mem _ hspec.1

lemma chordInvolution_fix_iff {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) (p : Γ) :
    chordInvolution Γ u p = p ↔ IsTangencyPoint Γ u p.1 :=
  (chordInvolution_spec hΓ u p).2.1

lemma chordInvolution_injective {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) :
    Function.Injective (chordInvolution Γ u) := by
  intro p₁ p₂ h
  have h1 := congrFun (chordInvolution_involutive hΓ u) p₁
  have h2 := congrFun (chordInvolution_involutive hΓ u) p₂
  simp only [Function.comp_apply, id_eq] at h1 h2
  rw [← h1, ← h2, h]

/-- Continuity of the parallel-chord involution `f_u : Γ → Γ` on any strictly convex oval. -/
lemma continuous_chordInvolution {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) :
    Continuous (chordInvolution Γ u) := by
  rcases exists_angle_tVec u with ⟨θ, rfl⟩
  let u : RP1 := Projectivization.mk ℝ (tVec θ) (tVec_ne_zero θ)
  rcases hΓ with ⟨K, hcomp, hint, hstrict, rfl⟩
  have hΓ : IsOval (frontier K) := ⟨K, hcomp, hint, hstrict, rfl⟩
  have ⟨_, _, hfr, hsub, hfr_comp⟩ := oval_body_props hcomp hstrict
  have hsub_comp : IsCompact (Set.univ : Set (frontier K)) :=
    isCompact_iff_isCompact_univ.mp hfr_comp
  rw [continuous_iff_continuousAt]
  intro p
  apply hsub_comp.tendsto_nhds_of_unique_mapClusterPt
  · exact Filter.Eventually.of_forall fun _ => Set.mem_univ _
  · intro q _ hcl
    -- First show `q.1 - p.1 ∈ u.submodule` by closedness of `u.submodule`.
    have hq_line : q.1 - p.1 ∈ u.submodule := by
      rw [mem_tVec_submodule_iff, inner_sub_left, sub_eq_zero]
      -- Along the cluster filter, `⟪(f_u r).1, e(θ)⟫ = ⟪r.1, e(θ)⟫`.
      rw [MapClusterPt, clusterPt_iff_nonempty] at hcl
      by_contra hne
      set δ := |⟪q.1, eVec θ⟫ - ⟪p.1, eVec θ⟫|
      have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hU_open : IsOpen {r : frontier K | |⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫| < δ / 2} :=
        isOpen_lt ((continuous_subtype_val.inner continuous_const).sub continuous_const).abs continuous_const
      have hV_open : IsOpen {r : frontier K | |⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫| < δ / 2} :=
        isOpen_lt ((continuous_subtype_val.inner continuous_const).sub continuous_const).abs continuous_const
      have hU_mem : q ∈ {r : frontier K | |⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫| < δ / 2} := by
        simp [hδ]
      have hV_mem : p ∈ {r : frontier K | |⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫| < δ / 2} := by
        simp [hδ]
      rcases hcl (hU_open.mem_nhds hU_mem) (Filter.image_mem_map (hV_open.mem_nhds hV_mem)) with
        ⟨w, hwU, r, hrV, rfl⟩
      have heq_inner : ⟪(chordInvolution (frontier K) u r).1, eVec θ⟫ = ⟪r.1, eVec θ⟫ := by
        have hs := (chordInvolution_spec hΓ u r).1
        rw [mem_tVec_submodule_iff, inner_sub_left, sub_eq_zero] at hs
        exact hs
      have h1 : |⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫| < δ / 2 := by
        show |⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫| < δ / 2
        have hw' : |⟪(chordInvolution (frontier K) u r).1, eVec θ⟫ - ⟪q.1, eVec θ⟫| < δ / 2 := hwU
        rwa [heq_inner] at hw'
      have h2 : |⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫| < δ / 2 := hrV
      have htri : δ ≤ |⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫| + |⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫| := by
        have : ⟪q.1, eVec θ⟫ - ⟪p.1, eVec θ⟫ =
            -(⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫) + (⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫) := by ring
        calc δ = |-(⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫) + (⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫)| := by
                rw [← this]
          _ ≤ |-(⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫)| + |⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫| := abs_add_le _ _
          _ = |⟪r.1, eVec θ⟫ - ⟪q.1, eVec θ⟫| + |⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫| := by rw [abs_neg]
      linarith
    by_cases htang : IsTangencyPoint (frontier K) u p.1
    · have hqp : q = p := Subtype.ext (htang.2 q.1 q.2 hq_line)
      rw [hqp]
      exact ((chordInvolution_fix_iff hΓ u p).mpr htang).symm
    · -- Non-tangency point: show `q ≠ p`, hence `q = f_u(p)` by uniqueness.
      have hfp_ne : chordInvolution (frontier K) u p ≠ p :=
        fun h => htang ((chordInvolution_fix_iff hΓ u p).mp h)
      suffices hqne : q ≠ p by
        exact ((chordInvolution_spec hΓ u p).2.2 q hqne hq_line).symm
      intro hqp
      rw [hqp] at hcl
      set fp := chordInvolution (frontier K) u p
      set m : Plane := ((1 : ℝ) / 2) • p.1 + ((1 : ℝ) / 2) • fp.1
      have hm_int : m ∈ interior K :=
        hstrict (hsub p.2) (hsub fp.2) (fun h => hfp_ne (Subtype.ext h.symm))
          (by norm_num) (by norm_num) (by norm_num)
      rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hm_int) with ⟨ε, hε, hball⟩
      -- For `r` close to `p` and `f_u(r)` close to `p`, the line `r + ℝ t(θ)` still passes through `ball m ε ⊆ interior K` at a point strictly outside the tiny segment `[r, f_u r]`, contradiction!
      have hm_inner : ⟪m, eVec θ⟫ = ⟪p.1, eVec θ⟫ := by
        have hfp_line := (chordInvolution_spec hΓ u p).1
        rw [mem_tVec_submodule_iff, inner_sub_left, sub_eq_zero] at hfp_line
        rw [inner_add_left, inner_smul_left, inner_smul_left, hfp_line]
        simp; ring
      set t_p : ℝ := ⟪p.1, tVec θ⟫
      set t_fp : ℝ := ⟪fp.1, tVec θ⟫
      set t_m : ℝ := ⟪m, tVec θ⟫
      have htp_ne_tfp : t_p ≠ t_fp := by
        intro heq
        apply hfp_ne
        apply Subtype.ext
        have hfp_line := (chordInvolution_spec hΓ u p).1
        rw [mem_tVec_submodule_iff, inner_sub_left, sub_eq_zero] at hfp_line
        rw [plane_decomp fp.1 θ, plane_decomp p.1 θ, hfp_line]
        exact congrArg (fun c => ⟪p.1, eVec θ⟫ • eVec θ + c • tVec θ) heq.symm
      have htm_eq : t_m = (t_p + t_fp) / 2 := by
        simp only [t_m, m, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      set δ := min (ε / 2) (|t_p - t_fp| / 4)
      have hδ : 0 < δ := lt_min (half_pos hε) (div_pos (abs_pos.mpr (sub_ne_zero.mpr htp_ne_tfp)) (by norm_num))
      rw [MapClusterPt, clusterPt_iff_nonempty] at hcl
      have hU_open : IsOpen {r : frontier K | ‖r.1 - p.1‖ < δ} :=
        isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
      have hU_mem : p ∈ {r : frontier K | ‖r.1 - p.1‖ < δ} := by simp [hδ]
      rcases hcl (hU_open.mem_nhds hU_mem) (Filter.image_mem_map (hU_open.mem_nhds hU_mem)) with
        ⟨w, hwU, r, hrU, rfl⟩
      -- Consider `x := m + (⟪r.1, e(θ)⟫ - ⟪p.1, e(θ)⟫) • e(θ)`: it lies in `ball m ε ⊆ interior K`
      -- AND on the line `r + ℝ t(θ)`, with `tVec`-coordinate `t_m` strictly separated from `r` and `f_u(r)`!
      set x : Plane := m + (⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫) • eVec θ
      have hx_ball : x ∈ Metric.ball m ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hxm : x - m = (⟪r.1, eVec θ⟫ - ⟪p.1, eVec θ⟫) • eVec θ := by simp [x]
        rw [hxm, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs, ← inner_sub_left]
        have hcs : |⟪r.1 - p.1, eVec θ⟫| ≤ ‖r.1 - p.1‖ * ‖eVec θ‖ := abs_real_inner_le_norm _ _
        rw [norm_eVec, mul_one] at hcs
        have hr_lt : ‖r.1 - p.1‖ < δ := hrU
        linarith [min_le_left (ε / 2) (|t_p - t_fp| / 4)]
      have hx_int : x ∈ interior K := hball hx_ball
      -- Since `x ∈ interior K`, the ray from `r` through `x` exits `frontier K` at a point `q' = r + t*(x - r)` with `t > 1`.
      -- Its `tVec θ`-coordinate is strictly on the `t_m` side of `r`, so `q' ≠ r` AND `q' ≠ f_u(r)` (which is within `δ` of `p`), contradicting `oval_line_at_most_two`!
      rcases ray_through_interior_exits_frontier hcomp hstrict r.2 hx_int with ⟨t, ht1, hq'Γ⟩
      set q' : Plane := r.1 + t • (x - r.1)
      have hx_inner : ⟪x, eVec θ⟫ = ⟪r.1, eVec θ⟫ := by
        rw [inner_add_left, inner_smul_left, hm_inner, eVec_inner_self]
        simp
      have hx_t : ⟪x, tVec θ⟫ = t_m := by
        rw [inner_add_left, inner_smul_left, eVec_inner_tVec]
        simp [t_m]
      have hq'_line : q' - r.1 ∈ u.submodule := by
        rw [mem_tVec_submodule_iff]
        have : q' - r.1 = t • (x - r.1) := by simp [q']
        rw [this, inner_smul_left, inner_sub_left, hx_inner, sub_self, mul_zero]
      have hr_t_dist : |⟪r.1, tVec θ⟫ - t_p| < δ := by
        rw [← inner_sub_left]
        calc |⟪r.1 - p.1, tVec θ⟫| ≤ ‖r.1 - p.1‖ * ‖tVec θ‖ := abs_real_inner_le_norm _ _
          _ = ‖r.1 - p.1‖ := by rw [norm_tVec, mul_one]
          _ < δ := hrU
      have hw_t_dist : |⟪(chordInvolution (frontier K) u r).1, tVec θ⟫ - t_p| < δ := by
        rw [← inner_sub_left]
        calc |⟪(chordInvolution (frontier K) u r).1 - p.1, tVec θ⟫|
              ≤ ‖(chordInvolution (frontier K) u r).1 - p.1‖ * ‖tVec θ‖ := abs_real_inner_le_norm _ _
          _ = ‖(chordInvolution (frontier K) u r).1 - p.1‖ := by rw [norm_tVec, mul_one]
          _ < δ := hwU
      have htm_sep : 2 * δ ≤ |t_m - t_p| := by
        have h1 : |t_m - t_p| = |t_p - t_fp| / 2 := by
          rw [htm_eq]
          have : (t_p + t_fp) / 2 - t_p = -(t_p - t_fp) / 2 := by ring
          rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : δ ≤ |t_p - t_fp| / 4 := min_le_right _ _
        linarith
      have hq'_t : ⟪q', tVec θ⟫ - ⟪r.1, tVec θ⟫ = t * (t_m - ⟪r.1, tVec θ⟫) := by
        simp only [q', inner_add_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real, hx_t]
        ring
      have hmr_ge : δ < |t_m - ⟪r.1, tVec θ⟫| := by
        have htri : |t_m - t_p| ≤ |t_m - ⟪r.1, tVec θ⟫| + |⟪r.1, tVec θ⟫ - t_p| := by
          have : t_m - t_p = (t_m - ⟪r.1, tVec θ⟫) + (⟪r.1, tVec θ⟫ - t_p) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      have hq'_ne_r : q' ≠ r.1 := by
        intro heq
        have h0 : ⟪q', tVec θ⟫ - ⟪r.1, tVec θ⟫ = 0 := by rw [heq, sub_self]
        rw [hq'_t] at h0
        rcases mul_eq_zero.mp h0 with ht0 | hmr0
        · linarith
        · rw [hmr0, abs_zero] at hmr_ge; linarith
      -- Since `q' ∈ frontier K`, `q' ≠ r.1`, `q' - r.1 ∈ u.submodule`, we MUST have `f_u(r) = q'`!
      have hfr_eq_q' : (chordInvolution (frontier K) u r).1 = q' := by
        have := (chordInvolution_spec hΓ u r).2.2 ⟨q', hq'Γ⟩ (fun h => hq'_ne_r (congrArg Subtype.val h)) hq'_line
        exact congrArg Subtype.val this
      -- Contradiction: `|⟪q', tVec θ⟫ - ⟪r.1, tVec θ⟫| = t * |t_m - ⟪r.1, tVec θ⟫| > δ`
      -- vs `|⟪q', tVec θ⟫ - ⟪r.1, tVec θ⟫| ≤ |⟪q', tVec θ⟫ - t_p| + |⟪r.1, tVec θ⟫ - t_p| < 2δ`? Wait: use `t_m - r` vs `q' - p`!
      have hq'_far : |⟪q', tVec θ⟫ - t_p| > δ := by
        have hcases : t_m - ⟪r.1, tVec θ⟫ < 0 ∨ 0 < t_m - ⟪r.1, tVec θ⟫ :=
          lt_or_gt_of_ne (fun h0 => by rw [h0, abs_zero] at hmr_ge; linarith)
        rcases hcases with hneg | hpos
        · have htm_lt : t_m < t_p - δ := by
            have hr_gt : ⟪r.1, tVec θ⟫ < t_p + δ := by linarith [(abs_lt.mp hr_t_dist).2]
            have htm_lt_tp : t_m < t_p := by
              by_contra hge
              push Not at hge
              have habs : |t_m - t_p| = t_m - t_p := abs_of_nonneg (by linarith)
              linarith
            have habs : |t_m - t_p| = -(t_m - t_p) := abs_of_neg (by linarith)
            linarith
          have hq'_lt_tm : ⟪q', tVec θ⟫ < t_m := by nlinarith
          have : ⟪q', tVec θ⟫ - t_p < -δ := by linarith
          exact lt_of_lt_of_le (by linarith) (neg_le_abs (⟪q', tVec θ⟫ - t_p))
        · have htm_gt : t_p + δ < t_m := by
            have hr_gt : t_p - δ < ⟪r.1, tVec θ⟫ := by linarith [(abs_lt.mp hr_t_dist).1]
            have htp_lt_tm : t_p < t_m := by
              by_contra hle
              push Not at hle
              have habs : |t_m - t_p| = -(t_m - t_p) := abs_of_nonpos (by linarith)
              linarith
            have habs : |t_m - t_p| = t_m - t_p := abs_of_pos (by linarith)
            linarith
          have hq'_gt_tm : t_m < ⟪q', tVec θ⟫ := by nlinarith
          exact lt_of_lt_of_le (by linarith) (le_abs_self (⟪q', tVec θ⟫ - t_p))
      rw [hfr_eq_q'] at hw_t_dist
      linarith

/-- `chordInvolution Γ u` is a homeomorphism of `Γ`. -/
noncomputable def chordInvolutionHomeo {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) : Γ ≃ₜ Γ where
  toFun := chordInvolution Γ u
  invFun := chordInvolution Γ u
  left_inv p := congrFun (chordInvolution_involutive hΓ u) p
  right_inv p := congrFun (chordInvolution_involutive hΓ u) p
  continuous_toFun := continuous_chordInvolution hΓ u
  continuous_invFun := continuous_chordInvolution hΓ u

/-- Existence and uniqueness of the conjugate direction `v(u)` for any strictly convex oval. -/
lemma existsUnique_conjugateDirection {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) :
    ∃! v : RP1, IsConjugateDirection Γ u v := by
  rcases exists_two_tangencyPoints hΓ u with ⟨A, B, hAB, hchar⟩
  refine ⟨Projectivization.mk ℝ (A - B) (sub_ne_zero.mpr hAB),
    ⟨A, B, hAB, (hchar A).mpr (Or.inl rfl), (hchar B).mpr (Or.inr rfl), rfl⟩, ?_⟩
  rintro v ⟨A', B', hA'B', hA', hB', rfl⟩
  have h1 := (hchar A').mp hA'
  have h2 := (hchar B').mp hB'
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hA'B'
  · rfl
  · rw [Projectivization.mk_eq_mk_iff]
    refine ⟨(-1 : ℝˣ), ?_⟩
    simp [Units.smul_def]
  · exact absurd rfl hA'B'

lemma conjugateDirection_spec {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) :
    IsConjugateDirection Γ u (conjugateDirection Γ u) := by
  have hex : ∃ v : RP1, IsConjugateDirection Γ u v := (existsUnique_conjugateDirection hΓ u).exists
  unfold conjugateDirection
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma conjugateDirection_eq_iff {Γ : Set Plane} (hΓ : IsOval Γ) (u v : RP1) :
    IsConjugateDirection Γ u v ↔ v = conjugateDirection Γ u := by
  constructor
  · intro hv
    exact (existsUnique_conjugateDirection hΓ u).unique hv (conjugateDirection_spec hΓ u)
  · rintro rfl; exact conjugateDirection_spec hΓ u

lemma conjugateDirection_tVec_eq {Γ : Set Plane} (hΓ : IsOval Γ) (θ : ℝ) :
    conjugateDirection Γ (Projectivization.mk ℝ (tVec θ) (tVec_ne_zero θ)) =
      Projectivization.mk ℝ (symCurve Γ θ) (symCurve_ne_zero hΓ θ) := by
  let u := Projectivization.mk ℝ (tVec θ) (tVec_ne_zero θ)
  symm
  rw [← conjugateDirection_eq_iff hΓ u]
  have hAB : invGauss Γ θ ≠ invGauss Γ (θ + Real.pi) := invGauss_ne_antipodal hΓ θ
  refine ⟨invGauss Γ θ, invGauss Γ (θ + Real.pi), hAB,
    (isTangencyPoint_tVec_iff hΓ θ _).mpr (Or.inl rfl),
    (isTangencyPoint_tVec_iff hΓ θ _).mpr (Or.inr rfl), ?_⟩
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((1 : ℝ) / 2) (by norm_num), ?_⟩
  simp only [Units.smul_def, Units.val_mk0, symCurve]

lemma conjugateDirection_ne {Γ : Set Plane} (hΓ : IsOval Γ) (u : RP1) :
    conjugateDirection Γ u ≠ u := by
  rcases conjugateDirection_spec hΓ u with ⟨A, B, hAB, hA, hB, hv⟩
  intro heq
  rw [heq] at hv
  have hmem : A - B ∈ u.submodule := by
    have : A - B ∈ (Projectivization.mk ℝ (A - B) (sub_ne_zero.mpr hAB)).submodule := by
      rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
    rwa [← hv] at this
  exact hAB (hB.2 A hA.1 hmem)

/-- On a `C¹` strictly convex oval, the unique supporting direction at `p = γ(s)` is `[γ'(s)]`:
if `p` is a `u`-tangency point, then `deriv γ s ∈ u.submodule`. -/
lemma deriv_mem_tangency_submodule {Γ : Set Plane} (hΓ : IsOval Γ)
    (param : RegularParam 1 Γ) {u : RP1} {s : ℝ}
    (htang : IsTangencyPoint Γ u (param.γ s)) :
    deriv param.γ s ∈ u.submodule := by
  rcases exists_angle_tVec u with ⟨θ, rfl⟩
  rw [mem_tVec_submodule_iff]
  have hmem_range : ∀ t, param.γ t ∈ Γ := fun t => param.range_eq.subset (Set.mem_range_self t)
  have hdiff : DifferentiableAt ℝ param.γ s :=
    (param.contDiff.differentiable (by norm_num)).differentiableAt
  have hinner_deriv : HasDerivAt (fun t => ⟪param.γ t, eVec θ⟫) ⟪deriv param.γ s, eVec θ⟫ s := by
    have h1 := hdiff.hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ => eVec θ) 0 s := hasDerivAt_const s (eVec θ)
    simpa using h1.inner ℝ h2
  rcases (isTangencyPoint_tVec_iff hΓ θ (param.γ s)).mp htang with htop | hbot
  · have hmax : IsLocalMax (fun t => ⟪param.γ t, eVec θ⟫) s := by
      refine Filter.Eventually.of_forall fun t => ?_
      change ⟪param.γ t, eVec θ⟫ ≤ ⟪param.γ s, eVec θ⟫
      rw [htop, ← supportFn_eq_inner hΓ θ]
      exact inner_le_supportFn hΓ (hmem_range t) θ
    exact IsLocalMax.hasDerivAt_eq_zero hmax hinner_deriv
  · have hmin : IsLocalMin (fun t => ⟪param.γ t, eVec θ⟫) s := by
      refine Filter.Eventually.of_forall fun t => ?_
      change ⟪param.γ s, eVec θ⟫ ≤ ⟪param.γ t, eVec θ⟫
      have hle := inner_le_supportFn hΓ (hmem_range t) (θ + Real.pi)
      rw [eVec_add_pi, inner_neg_right] at hle
      have heq := supportFn_eq_inner hΓ (θ + Real.pi)
      rw [eVec_add_pi, inner_neg_right] at heq
      rw [hbot]
      linarith
    exact IsLocalMin.hasDerivAt_eq_zero hmin hinner_deriv

/-- On a `C¹` oval, two distinct directions cannot share a tangency point. -/
lemma tangencyPoint_unique_dir {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    {u v : RP1} {p : Plane} (hu : IsTangencyPoint Γ u p) (hv : IsTangencyPoint Γ v p) :
    u = v := by
  rcases hΓ.2 with ⟨param⟩
  have hp_range : p ∈ Set.range param.γ := by rw [param.range_eq]; exact hu.1
  rcases hp_range with ⟨s, rfl⟩
  have h1 := deriv_mem_tangency_submodule hΓ.1 param hu
  have h2 := deriv_mem_tangency_submodule hΓ.1 param hv
  have hne := param.regular s
  have heq1 : u = Projectivization.mk ℝ (deriv param.γ s) hne := by
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by intro h0; apply hne; rw [← hc, h0, zero_smul]
    rw [← u.mk_rep, Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 c hc_ne)⁻¹, ?_⟩
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← hc, inv_smul_smul₀ hc_ne]
  have heq2 : v = Projectivization.mk ℝ (deriv param.γ s) hne := by
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at h2
    rcases h2 with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by intro h0; apply hne; rw [← hc, h0, zero_smul]
    rw [← v.mk_rep, Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 c hc_ne)⁻¹, ?_⟩
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← hc, inv_smul_smul₀ hc_ne]
  rw [heq1, heq2]

/-- Coverage C03: unique conjugate direction, `v(u) ≠ u`, 2-cycle `A_u ↔ B_u`, rotation
conjugacy forces `F_{u,v(u)}² = id`, commutativity equivalence, and mutual conjugacy
`v(v(u)) = u`. -/
theorem claim_conjugate_2cycle_and_mutual_proved {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (u : RP1) :
    let v := conjugateDirection Γ u
    (∃! w : RP1, IsConjugateDirection Γ u w) ∧
    v ≠ u ∧
    (∀ A B : Plane, A ≠ B → ∀ (hA : IsTangencyPoint Γ u A) (hB : IsTangencyPoint Γ u B),
      (chordMap Γ u v ⟨A, hA.1⟩).1 = B ∧
      (chordMap Γ u v ⟨B, hB.1⟩).1 = A) ∧
    (IsTopologicallyConjugateToRotation Γ (chordMap Γ u v) →
      chordMap Γ u v ∘ chordMap Γ u v = id) ∧
    (chordMap Γ u v ∘ chordMap Γ u v = id ↔
      chordInvolution Γ u ∘ chordInvolution Γ v = chordInvolution Γ v ∘ chordInvolution Γ u) ∧
    (chordMap Γ u v ∘ chordMap Γ u v = id → conjugateDirection Γ v = u) := by
  intro v
  have hOval : IsOval Γ := hΓ.1
  have huniq := existsUnique_conjugateDirection hOval u
  have hvne : v ≠ u := conjugateDirection_ne hOval u
  have h2cycle : ∀ A B : Plane, A ≠ B → ∀ (hA : IsTangencyPoint Γ u A) (hB : IsTangencyPoint Γ u B),
      (chordMap Γ u v ⟨A, hA.1⟩).1 = B ∧ (chordMap Γ u v ⟨B, hB.1⟩).1 = A := by
    intro A B hAB hA hB
    have hv_eq : v = Projectivization.mk ℝ (A - B) (sub_ne_zero.mpr hAB) :=
      ((conjugateDirection_eq_iff hOval u _).mp ⟨A, B, hAB, hA, hB, rfl⟩).symm
    have hAB_v : B - A ∈ v.submodule := by
      rw [hv_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton]
      exact ⟨-1, by simp⟩
    have hBA_v : A - B ∈ v.submodule := by
      rw [hv_eq, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _
    have hfvA : chordInvolution Γ v ⟨A, hA.1⟩ = ⟨B, hB.1⟩ :=
      (chordInvolution_spec hOval v ⟨A, hA.1⟩).2.2 ⟨B, hB.1⟩ (fun h => hAB (congrArg Subtype.val h).symm) hAB_v
    have hfvB : chordInvolution Γ v ⟨B, hB.1⟩ = ⟨A, hA.1⟩ :=
      (chordInvolution_spec hOval v ⟨B, hB.1⟩).2.2 ⟨A, hA.1⟩ (fun h => hAB (congrArg Subtype.val h)) hBA_v
    have hfuA : chordInvolution Γ u ⟨A, hA.1⟩ = ⟨A, hA.1⟩ := (chordInvolution_fix_iff hOval u ⟨A, hA.1⟩).mpr hA
    have hfuB : chordInvolution Γ u ⟨B, hB.1⟩ = ⟨B, hB.1⟩ := (chordInvolution_fix_iff hOval u ⟨B, hB.1⟩).mpr hB
    constructor
    · simp only [chordMap, Function.comp_apply, hfvA, hfuB]
    · simp only [chordMap, Function.comp_apply, hfvB, hfuA]
  have hrot_imp : IsTopologicallyConjugateToRotation Γ (chordMap Γ u v) →
      chordMap Γ u v ∘ chordMap Γ u v = id := by
    rintro ⟨φ, rot, hφ⟩
    rcases conjugateDirection_spec hOval u with ⟨A, B, hAB, hA, hB, _⟩
    have h2 := h2cycle A B hAB hA hB
    let pA : Γ := ⟨A, hA.1⟩
    let pB : Γ := ⟨B, hB.1⟩
    have hFA : chordMap Γ u v pA = pB := Subtype.ext h2.1
    have hFB : chordMap Γ u v pB = pA := Subtype.ext h2.2
    have hrot2 : rot * rot = 1 := by
      have h1 : φ pB = rot * φ pA := by rw [← hFA]; exact hφ pA
      have h2' : φ pA = rot * φ pB := by rw [← hFB]; exact hφ pB
      rw [h1, ← mul_assoc] at h2'
      exact mul_right_cancel (b := φ pA) (by simpa [one_mul] using h2'.symm)
    funext p
    simp only [Function.comp_apply, id_eq]
    apply φ.injective
    rw [hφ, hφ, ← mul_assoc, hrot2, one_mul]
  have hcomm_iff : chordMap Γ u v ∘ chordMap Γ u v = id ↔
      chordInvolution Γ u ∘ chordInvolution Γ v = chordInvolution Γ v ∘ chordInvolution Γ u := by
    have hfu_id : ∀ x, chordInvolution Γ u (chordInvolution Γ u x) = x :=
      fun x => congrFun (chordInvolution_involutive hOval u) x
    have hfv_id : ∀ x, chordInvolution Γ v (chordInvolution Γ v x) = x :=
      fun x => congrFun (chordInvolution_involutive hOval v) x
    constructor
    · intro h2
      funext p
      have hp := congrFun h2 (chordInvolution Γ v p)
      simp only [chordMap, Function.comp_apply, id_eq] at hp ⊢
      rw [hfv_id p] at hp
      have := congrArg (chordInvolution Γ u) hp
      rw [hfu_id] at this
      exact this.symm
    · intro hcomm
      funext p
      simp only [chordMap, Function.comp_apply, id_eq]
      have h1 : chordInvolution Γ u (chordInvolution Γ v p) =
          chordInvolution Γ v (chordInvolution Γ u p) := congrFun hcomm p
      rw [h1, hfv_id, hfu_id]
  have hmutual : chordMap Γ u v ∘ chordMap Γ u v = id → conjugateDirection Γ v = u := by
    intro h2
    have hcomm := hcomm_iff.mp h2
    rcases exists_two_tangencyPoints hOval v with ⟨C, D, hCD, hchar⟩
    have hC : IsTangencyPoint Γ v C := (hchar C).mpr (Or.inl rfl)
    have hD : IsTangencyPoint Γ v D := (hchar D).mpr (Or.inr rfl)
    let pC : Γ := ⟨C, hC.1⟩
    have hC_not_u : ¬ IsTangencyPoint Γ u C := fun hCu =>
      hvne (tangencyPoint_unique_dir hΓ hCu hC).symm
    have hfuC_ne : chordInvolution Γ u pC ≠ pC :=
      fun h => hC_not_u ((chordInvolution_fix_iff hOval u pC).mp h)
    have hfv_fuC : chordInvolution Γ v (chordInvolution Γ u pC) = chordInvolution Γ u pC := by
      have hc := congrFun hcomm pC
      simp only [Function.comp_apply] at hc
      rw [← hc, (chordInvolution_fix_iff hOval v pC).mpr hC]
    have hfuC_tang_v : IsTangencyPoint Γ v (chordInvolution Γ u pC).1 :=
      (chordInvolution_fix_iff hOval v _).mp hfv_fuC
    have hfuC_eq_D : (chordInvolution Γ u pC).1 = D := by
      rcases (hchar _).mp hfuC_tang_v with hEqC | hEqD
      · exact absurd (Subtype.ext hEqC) hfuC_ne
      · exact hEqD
    have hDC_sub : D - C ∈ u.submodule := by
      rw [← hfuC_eq_D]
      exact (chordInvolution_spec hOval u pC).1
    symm
    rw [← conjugateDirection_eq_iff hOval v u]
    refine ⟨D, C, hCD.symm, hD, hC, ?_⟩
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hDC_sub
    rcases hDC_sub with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0; apply hCD.symm; apply sub_eq_zero.mp; rw [← hc, h0, zero_smul]
    rw [← u.mk_rep, Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 c hc_ne)⁻¹, ?_⟩
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← hc, inv_smul_smul₀ hc_ne]
  exact ⟨huniq, hvne, h2cycle, hrot_imp, hcomm_iff, hmutual⟩

/-- A `C¹` oval `Γ` has no isolated points (every neighborhood of `p ∈ Γ` contains infinitely
many points, in particular a point outside any finite set). -/
lemma dense_compl_finite_oval {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (S : Set Γ) (hS : S.Finite) :
    Dense Sᶜ := by
  rcases hΓ.2 with ⟨param⟩
  have hmem_range : ∀ t, param.γ t ∈ Γ := fun t => param.range_eq.subset (Set.mem_range_self t)
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨p, hpU⟩
  have hp_range : p.1 ∈ Set.range param.γ := by rw [param.range_eq]; exact p.2
  rcases hp_range with ⟨t₀, ht₀⟩
  let g : ℝ → Γ := fun t => ⟨param.γ t, hmem_range t⟩
  have hcont_sub : Continuous g :=
    param.contDiff.continuous.subtype_mk hmem_range
  have hmem : t₀ ∈ g ⁻¹' U := by
    show g t₀ ∈ U
    have : g t₀ = p := Subtype.ext ht₀
    rwa [this]
  have hopen : IsOpen (g ⁻¹' U) := hU.preimage hcont_sub
  rcases Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem) with ⟨ε, hε, hball⟩
  set δ := min (ε / 2) (param.L / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos param.hL)
  have hg_inj : Set.InjOn g (Set.Ico t₀ (t₀ + δ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hval : param.γ t₁ = param.γ t₂ := congrArg Subtype.val heq
    have hdiff_lt : |t₁ - t₂| < param.L := by
      have h1 : δ ≤ param.L / 2 := min_le_right _ _
      rw [abs_lt]
      constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    let m₁ : ℤ := ⌊t₁ / param.L⌋
    let m₂ : ℤ := ⌊t₂ / param.L⌋
    let r₁ : ℝ := t₁ - m₁ * param.L
    let r₂ : ℝ := t₂ - m₂ * param.L
    have hr1_mem : r₁ ∈ Set.Ico 0 param.L := by
      have h1 : (m₁ : ℝ) * param.L ≤ t₁ := (le_div_iff₀ param.hL).mp (Int.floor_le (t₁ / param.L))
      have h2 : t₁ < ((m₁ : ℝ) + 1) * param.L := (div_lt_iff₀ param.hL).mp (Int.lt_floor_add_one (t₁ / param.L))
      exact ⟨by simp only [r₁]; linarith, by simp only [r₁]; linarith⟩
    have hr2_mem : r₂ ∈ Set.Ico 0 param.L := by
      have h1 : (m₂ : ℝ) * param.L ≤ t₂ := (le_div_iff₀ param.hL).mp (Int.floor_le (t₂ / param.L))
      have h2 : t₂ < ((m₂ : ℝ) + 1) * param.L := (div_lt_iff₀ param.hL).mp (Int.lt_floor_add_one (t₂ / param.L))
      exact ⟨by simp only [r₂]; linarith, by simp only [r₂]; linarith⟩
    have hper1 : param.γ r₁ = param.γ t₁ := by
      have h : t₁ = r₁ + m₁ * param.L := by simp [r₁]
      rw [h, param.periodic.int_mul m₁ r₁]
    have hper2 : param.γ r₂ = param.γ t₂ := by
      have h : t₂ = r₂ + m₂ * param.L := by simp [r₂]
      rw [h, param.periodic.int_mul m₂ r₂]
    have hr_eq : r₁ = r₂ := param.injOn hr1_mem hr2_mem (by rw [hper1, hper2, hval])
    have hm_diff : ((m₁ - m₂ : ℤ) : ℝ) * param.L = t₁ - t₂ := by
      push_cast; simp only [r₁, r₂] at hr_eq; linarith
    have habs_m : |((m₁ - m₂ : ℤ) : ℝ)| < 1 := by
      have h1 : |((m₁ - m₂ : ℤ) : ℝ)| * param.L < 1 * param.L := by
        calc |((m₁ - m₂ : ℤ) : ℝ)| * param.L
            = |((m₁ - m₂ : ℤ) : ℝ)| * |param.L| := by rw [abs_of_pos param.hL]
          _ = |((m₁ - m₂ : ℤ) : ℝ) * param.L| := (abs_mul _ _).symm
          _ = |t₁ - t₂| := by rw [hm_diff]
          _ < param.L := hdiff_lt
          _ = 1 * param.L := (one_mul _).symm
      nlinarith [param.hL]
    have hm_int : |m₁ - m₂| < (1 : ℤ) := by exact_mod_cast habs_m
    have hm_zero : m₁ - m₂ = 0 := by
      have hpair := abs_lt.mp hm_int
      omega
    have hm_eq : m₁ = m₂ := sub_eq_zero.mp hm_zero
    have hr_eq' : t₁ - (m₁ : ℝ) * param.L = t₂ - (m₂ : ℝ) * param.L := hr_eq
    rw [hm_eq] at hr_eq'
    linarith
  have hinf : (g '' Set.Ico t₀ (t₀ + δ)).Infinite :=
    (Set.Ico_infinite (by linarith)).image hg_inj
  have hdiff_ne : ((g '' Set.Ico t₀ (t₀ + δ)) \ S).Nonempty :=
    (hinf.sdiff hS).nonempty
  rcases hdiff_ne with ⟨q, ⟨t, ht, rfl⟩, hqS⟩
  refine ⟨g t, ?_, hqS⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  have h1 : δ ≤ ε / 2 := min_le_left _ _
  rw [abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2]

/-- Coverage C11 (Figure 2(a) caption): inscribed-parallelogram characterization of
`F_{u,v}² = id`. -/
theorem claim_fig2_parallelogram_proved {Γ : Set Plane} (hΓ : IsCkOval 1 Γ) (u v : RP1) :
    (chordMap Γ u v ∘ chordMap Γ u v = id) ↔
    (∀ p : Γ,
      let q₁ := chordInvolution Γ u p
      let q₂ := chordInvolution Γ v p
      let q₃ := chordMap Γ u v p
      q₃.1 - q₂.1 ∈ u.submodule ∧ q₃.1 - q₁.1 ∈ v.submodule) := by
  have hOval := hΓ.1
  have hfu_id : ∀ x, chordInvolution Γ u (chordInvolution Γ u x) = x :=
    fun x => congrFun (chordInvolution_involutive hOval u) x
  have hfv_id : ∀ x, chordInvolution Γ v (chordInvolution Γ v x) = x :=
    fun x => congrFun (chordInvolution_involutive hOval v) x
  constructor
  · intro h2 p
    have hcomm : chordInvolution Γ u ∘ chordInvolution Γ v =
        chordInvolution Γ v ∘ chordInvolution Γ u := by
      funext x
      have hx := congrFun h2 (chordInvolution Γ v x)
      simp only [chordMap, Function.comp_apply, id_eq] at hx ⊢
      rw [hfv_id x] at hx
      have := congrArg (chordInvolution Γ u) hx
      rw [hfu_id] at this
      exact this.symm
    refine ⟨(chordInvolution_spec hOval u (chordInvolution Γ v p)).1, ?_⟩
    have heq : chordMap Γ u v p = chordInvolution Γ v (chordInvolution Γ u p) :=
      congrFun hcomm p
    rw [heq]
    exact (chordInvolution_spec hOval v (chordInvolution Γ u p)).1
  · intro hpara
    rcases exists_two_tangencyPoints hOval v with ⟨A, B, _, hchar⟩
    let S : Set Γ := {p : Γ | IsTangencyPoint Γ v p.1}
    have hS_fin : S.Finite := by
      have hsub : S ⊆ {p : Γ | p.1 = A ∨ p.1 = B} := fun p hp => (hchar p.1).mp hp
      have hfin2 : ({p : Γ | p.1 = A ∨ p.1 = B} : Set Γ).Finite := by
        have h1 : ({p : Γ | p.1 = A} : Set Γ).Subsingleton := fun p₁ hp₁ p₂ hp₂ =>
          Subtype.ext (hp₁.trans hp₂.symm)
        have h2 : ({p : Γ | p.1 = B} : Set Γ).Subsingleton := fun p₁ hp₁ p₂ hp₂ =>
          Subtype.ext (hp₁.trans hp₂.symm)
        exact h1.finite.union h2.finite
      exact hfin2.subset hsub
    have hdense : Dense Sᶜ := dense_compl_finite_oval hΓ S hS_fin
    have hcomm_dense : ∀ p ∈ Sᶜ, chordMap Γ u v p = chordInvolution Γ v (chordInvolution Γ u p) := by
      intro p hp
      have hfv_ne : chordInvolution Γ v p ≠ p :=
        fun h => hp ((chordInvolution_fix_iff hOval v p).mp h)
      have hq3_ne_q1 : chordMap Γ u v p ≠ chordInvolution Γ u p := by
        intro heq
        exact hfv_ne (chordInvolution_injective hOval u heq)
      exact ((chordInvolution_spec hOval v (chordInvolution Γ u p)).2.2
        (chordMap Γ u v p) hq3_ne_q1 (hpara p).2).symm
    have hcomm : chordMap Γ u v = chordInvolution Γ v ∘ chordInvolution Γ u := by
      apply Continuous.ext_on hdense
      · exact (continuous_chordInvolution hOval u).comp (continuous_chordInvolution hOval v)
      · exact (continuous_chordInvolution hOval v).comp (continuous_chordInvolution hOval u)
      · exact hcomm_dense
    funext p
    simp only [Function.comp_apply, id_eq]
    have h1 : chordMap Γ u v p = chordInvolution Γ v (chordInvolution Γ u p) :=
      congrFun hcomm p
    rw [h1]
    simp only [chordMap, Function.comp_apply]
    rw [hfv_id, hfu_id]

/-- Smooth conjugacy implies topological conjugacy to a circle rotation. -/
lemma isTopologicallyConjugate_of_smooth {k : ℕ∞ω} (_hk : 1 ≤ k) {Γ : Set Plane} {F : Γ → Γ}
    (h : IsSmoothlyConjugateToRotation k Γ F) :
    IsTopologicallyConjugateToRotation Γ F := by
  rcases h with ⟨γ, α, hper, hcd, _, hrange, hinj, hF⟩
  have hmem_range : ∀ t, γ t ∈ Γ := fun t => hrange ▸ Set.mem_range_self t
  have hcont : Continuous γ := hcd.continuous
  let angleOf : Circle → ℝ := fun z =>
    if 0 ≤ Complex.arg (z : ℂ) then Complex.arg (z : ℂ) else Complex.arg (z : ℂ) + 2 * Real.pi
  let ψ_fun : Circle → Γ := fun z => ⟨γ (angleOf z), hmem_range (angleOf z)⟩
  have hcircle_exp_arg : ∀ z : Circle, (z : ℂ) = Complex.exp (Complex.arg (z : ℂ) * Complex.I) := by
    intro z
    have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hcircle_exp_angleOf : ∀ z : Circle, (z : ℂ) = Complex.exp ((angleOf z : ℝ) * Complex.I) := by
    intro z
    simp only [angleOf]
    split_ifs
    · exact hcircle_exp_arg z
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hcircle_exp_arg z
  have hψ_exp : ∀ t : ℝ, (ψ_fun (Circle.exp t)).1 = γ t := by
    intro t
    have h1 : Complex.exp ((angleOf (Circle.exp t) : ℝ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← hcircle_exp_angleOf (Circle.exp t)]; rfl
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    rcases h1 with ⟨n, hn⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2 : (angleOf (Circle.exp t) : ℂ) = (t : ℂ) + (n : ℂ) * (2 * Real.pi : ℂ) := by
      apply mul_right_cancel₀ hI
      calc (angleOf (Circle.exp t) : ℂ) * Complex.I
          = (t : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) := hn
        _ = ((t : ℂ) + (n : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by ring
    have h3 : angleOf (Circle.exp t) = t + n * (2 * Real.pi) := by exact_mod_cast h2
    show γ (angleOf (Circle.exp t)) = γ t
    rw [h3, hper.int_mul n t]
  have hψ_cont : Continuous ψ_fun := by
    rw [continuous_iff_continuousAt]
    intro z
    let t₀ := Complex.arg (z : ℂ)
    let rot_inv : Circle → Circle := fun w => Circle.exp (-t₀) * w
    have hrot_at_z : ((rot_inv z : Circle) : ℂ) = 1 := by
      have hz := hcircle_exp_arg z
      change Complex.exp ((-t₀ : ℝ) * Complex.I) * (z : ℂ) = 1
      rw [hz, ← Complex.exp_add]
      have : ((-t₀ : ℝ) : ℂ) * Complex.I + (t₀ : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    have harg_cont : ContinuousAt (fun w : Circle => Complex.arg (rot_inv w : ℂ)) z := by
      have h1 : ContinuousAt Complex.arg (rot_inv z : ℂ) := by
        rw [hrot_at_z]
        exact Complex.continuousAt_arg (Or.inl (by norm_num))
      have h2 : Continuous (fun w : Circle => (rot_inv w : ℂ)) :=
        continuous_subtype_val.comp (continuous_const.mul continuous_id)
      exact ContinuousAt.comp (g := Complex.arg) (f := fun w : Circle => (rot_inv w : ℂ)) h1 h2.continuousAt
    have hfun_eq : ∀ w : Circle, ψ_fun w =
        ⟨γ (t₀ + Complex.arg (rot_inv w : ℂ)), hmem_range _⟩ := by
      intro w
      apply Subtype.ext
      have hw : w = Circle.exp (t₀ + Complex.arg (rot_inv w : ℂ)) := by
        apply Subtype.ext
        have h1 := hcircle_exp_arg (rot_inv w)
        change (w : ℂ) = Complex.exp (((t₀ + Complex.arg (rot_inv w : ℂ) : ℝ) : ℂ) * Complex.I)
        calc (w : ℂ) = Complex.exp (t₀ * Complex.I) * (Complex.exp ((-t₀ : ℝ) * Complex.I) * (w : ℂ)) := by
              rw [← mul_assoc, ← Complex.exp_add]
              have : (t₀ : ℂ) * Complex.I + ((-t₀ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
              rw [this, Complex.exp_zero, one_mul]
          _ = Complex.exp (t₀ * Complex.I) * (rot_inv w : ℂ) := rfl
          _ = Complex.exp (t₀ * Complex.I) * Complex.exp (Complex.arg (rot_inv w : ℂ) * Complex.I) := by
              exact congrArg (Complex.exp (t₀ * Complex.I) * ·) h1
          _ = Complex.exp (((t₀ + Complex.arg (rot_inv w : ℂ) : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
      conv_lhs => rw [hw]
      exact hψ_exp _
    have hcont_rhs : ContinuousAt (fun w : Circle =>
        (⟨γ (t₀ + Complex.arg (rot_inv w : ℂ)), hmem_range _⟩ : Γ)) z := by
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      exact hcont.continuousAt.comp (continuousAt_const.add harg_cont)
    exact hcont_rhs.congr (Filter.Eventually.of_forall fun w => (hfun_eq w).symm)
  have hψ_bij : Function.Bijective ψ_fun := by
    constructor
    · intro z₁ z₂ heq
      have hval : γ (angleOf z₁) = γ (angleOf z₂) := congrArg Subtype.val heq
      have hangle_mem : ∀ z : Circle, angleOf z ∈ Set.Ico 0 (2 * Real.pi) := by
        intro z
        simp only [angleOf]
        split_ifs with h
        · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩
        · push Not at h
          exact ⟨by linarith [Complex.neg_pi_lt_arg (z : ℂ)], by linarith⟩
      have ht_eq : angleOf z₁ = angleOf z₂ := hinj (hangle_mem z₁) (hangle_mem z₂) hval
      apply Subtype.ext
      show (z₁ : ℂ) = (z₂ : ℂ)
      rw [hcircle_exp_angleOf z₁, hcircle_exp_angleOf z₂, ht_eq]
    · intro p
      have hp : p.1 ∈ Set.range γ := by rw [hrange]; exact p.2
      rcases hp with ⟨t, ht⟩
      refine ⟨Circle.exp t, Subtype.ext ?_⟩
      rw [hψ_exp t, ht]
  let ψ : Circle ≃ₜ Γ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ_fun hψ_bij) hψ_cont
  refine ⟨ψ.symm, Circle.exp α, fun p => ?_⟩
  rcases hψ_bij.2 p with ⟨z, rfl⟩
  set t := Complex.arg (z : ℂ)
  have hz : z = Circle.exp t := Subtype.ext (hcircle_exp_arg z)
  have h1 : ψ.symm (ψ_fun z) = z := ψ.symm_apply_apply z
  rw [h1]
  have hF_eq : F (ψ_fun z) = ψ_fun (Circle.exp α * z) := by
    apply Subtype.ext
    have hval : (ψ_fun z).1 = γ t := by rw [hz]; exact hψ_exp t
    have hF1 : (F (ψ_fun z)).1 = γ (t + α) := by
      have hp_eq : ψ_fun z = ⟨γ t, hmem_range t⟩ := Subtype.ext hval
      rw [hp_eq]
      exact hF t _
    have hmul : Circle.exp α * z = Circle.exp (t + α) := by
      rw [hz, ← Circle.exp_add]; congr 1; ring
    rw [hF1, hmul, hψ_exp]
  rw [hF_eq]
  exact ψ.symm_apply_apply (Circle.exp α * z)

/-- Corollary 1.2 (conjugate pairs only) deduced directly from Theorem 1.1. -/
lemma claim_cor_1_2_conjugate_pairs_only_of_thm_1_1
    (hthm : ∀ {Γ : Set Plane}, IsCkOval 5 Γ → HasConjugateCommutativity Γ → IsEllipse Γ)
    {Γ : Set Plane} (hΓ : IsCkOval 5 Γ)
    (hrot : ∀ u : RP1,
      IsTopologicallyConjugateToRotation Γ (chordMap Γ u (conjugateDirection Γ u))) :
    IsEllipse Γ := by
  have hΓ1 : IsCkOval 1 Γ := ⟨hΓ.1, hΓ.2.map fun p => ⟨p.L, p.hL, p.γ, p.periodic,
    p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩
  apply hthm hΓ
  intro u
  exact (claim_conjugate_2cycle_and_mutual_proved hΓ1 u).2.2.2.1 (hrot u)

/-- Corollary 1.2 deduced directly from Theorem 1.1. -/
lemma cor_1_2_of_thm_1_1
    (hthm : ∀ {Γ : Set Plane}, IsCkOval 5 Γ → HasConjugateCommutativity Γ → IsEllipse Γ)
    {Γ : Set Plane} (hΓ : IsCkOval 5 Γ)
    (hrot : ∀ u v : RP1, IsTopologicallyConjugateToRotation Γ (chordMap Γ u v)) :
    IsEllipse Γ :=
  claim_cor_1_2_conjugate_pairs_only_of_thm_1_1 hthm hΓ fun u => hrot u (conjugateDirection Γ u)

/-- Smooth specialization of Corollary 1.2 deduced directly from Theorem 1.1. -/
lemma cor_1_2_smooth_of_thm_1_1
    (hthm : ∀ {Γ : Set Plane}, IsCkOval 5 Γ → HasConjugateCommutativity Γ → IsEllipse Γ)
    {Γ : Set Plane} (hΓ : IsCkOval ∞ Γ)
    (hrot : ∀ u v : RP1, IsSmoothlyConjugateToRotation ∞ Γ (chordMap Γ u v)) :
    IsEllipse Γ := by
  have hΓ5 : IsCkOval 5 Γ := ⟨hΓ.1, hΓ.2.map fun p => ⟨p.L, p.hL, p.γ, p.periodic,
    p.contDiff.of_le (by simp), p.regular, p.range_eq, p.injOn⟩⟩
  exact cor_1_2_of_thm_1_1 hthm hΓ5 fun u v =>
    isTopologicallyConjugate_of_smooth (by simp) (hrot u v)

/-! ## Section 4: Unit Circle and Ellipse Chord Rotations (Coverage C02) -/

/-- The unit sphere `Metric.sphere 0 1` in `ℝ²` is a strictly convex oval. -/
lemma isOval_unitCircle : IsOval (Metric.sphere (0 : Plane) 1) := by
  refine ⟨Metric.closedBall (0 : Plane) 1, isCompact_closedBall 0 1, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [interior_closedBall (0 : Plane) one_ne_zero]
    simp
  · intro x hx y hy hxy a b ha hb hab
    rw [interior_closedBall (0 : Plane) one_ne_zero, Metric.mem_ball, dist_zero_right]
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have hpar : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_sub_right, RCLike.conj_to_real]
      rw [real_inner_comm y x]
      have h1 : a * a + a * b = a := by nlinarith
      have h2 : b * b + a * b = b := by nlinarith
      linear_combination (a * ⟪x, x⟫ + b * ⟪y, y⟫) * hab
    have hsq_lt : ‖a • x + b • y‖ ^ 2 < 1 := by
      have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      have hab_pos : 0 < a * b * ‖x - y‖ ^ 2 := by positivity
      nlinarith
    nlinarith [norm_nonneg (a • x + b • y)]
  · rw [frontier_closedBall (0 : Plane) one_ne_zero]

/-- On the unit circle, the chord involution in direction `e(α)` sends `e(θ)` to `e(2α + π - θ)`. -/
lemma chordInvolution_unitCircle (u : RP1) (α θ : ℝ)
    (hu : u.rep ∈ Submodule.span ℝ {eVec α}) :
    (chordInvolution (Metric.sphere (0 : Plane) 1) u ⟨eVec θ, eVec_mem_sphere θ⟩).1 =
      eVec (2 * α + Real.pi - θ) := by
  have hS := isOval_unitCircle
  have hu_eq : u.submodule = Submodule.span ℝ {eVec α} := by
    rw [Projectivization.submodule_eq]
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by intro h0; apply u.rep_nonzero; rw [← hc, h0, zero_smul]
    ext x
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a * c, by rw [← hc, smul_smul]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨a * c⁻¹, ?_⟩
      rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
  set q : Plane := eVec (2 * α + Real.pi - θ)
  have hq_mem : q ∈ Metric.sphere (0 : Plane) 1 := eVec_mem_sphere _
  have hdiff : q - eVec θ = (-2 * Real.cos (α - θ)) • eVec α := by
    rw [plane_ext_iff]
    simp only [q, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eVec_apply_zero, eVec_apply_one]
    have hcos : Real.cos (2 * α + Real.pi - θ) = -Real.cos (2 * α - θ) := by
      have : 2 * α + Real.pi - θ = (2 * α - θ) + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    have hsin : Real.sin (2 * α + Real.pi - θ) = -Real.sin (2 * α - θ) := by
      have : 2 * α + Real.pi - θ = (2 * α - θ) + Real.pi := by ring
      rw [this, Real.sin_add_pi]
    rw [hcos, hsin]
    have hc1 : Real.cos (2 * α - θ) = Real.cos (α + (α - θ)) := by congr 1; ring
    have hs1 : Real.sin (2 * α - θ) = Real.sin (α + (α - θ)) := by congr 1; ring
    have hc2 : Real.cos θ = Real.cos (α - (α - θ)) := by congr 1; ring
    have hs2 : Real.sin θ = Real.sin (α - (α - θ)) := by congr 1; ring
    rw [hc1, hs1, hc2, hs2, Real.cos_add, Real.sin_add, Real.cos_sub α (α - θ), Real.sin_sub α (α - θ)]
    constructor <;> ring
  have hsub : q - eVec θ ∈ u.submodule := by
    rw [hu_eq, hdiff]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  by_cases hq_eq : q = eVec θ
  · -- Tangency point: `q = eVec θ`, so `cos(α - θ) = 0`, and any `r ∈ S` on `e(θ) + ℝ e(α)` equals `e(θ)`.
    have hcos0 : Real.cos (α - θ) = 0 := by
      have h0 : (-2 * Real.cos (α - θ)) • eVec α = 0 := by rw [← hdiff, hq_eq, sub_self]
      rcases smul_eq_zero.mp h0 with hc | he
      · linarith
      · exact absurd he (eVec_ne_zero α)
    have htang : IsTangencyPoint (Metric.sphere (0 : Plane) 1) u (eVec θ) := by
      refine ⟨eVec_mem_sphere θ, fun r hr hru => ?_⟩
      rw [hu_eq, Submodule.mem_span_singleton] at hru
      rcases hru with ⟨s, hs⟩
      have hr_eq : r = eVec θ + s • eVec α := by rw [hs]; abel
      have hnorm_r : ‖r‖ ^ 2 = 1 := by
        have : ‖r‖ = 1 := by simpa [Metric.mem_sphere] using hr
        rw [this]; norm_num
      have hinner0 : ⟪eVec θ, eVec α⟫ = 0 := by
        rw [eVec_inner_eVec, ← Real.cos_neg, neg_sub]
        exact hcos0
      have hinner0' : ⟪eVec α, eVec θ⟫ = 0 := by rw [real_inner_comm]; exact hinner0
      have hexp : ‖r‖ ^ 2 = 1 + s ^ 2 := by
        rw [hr_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          eVec_inner_self, eVec_inner_self, hinner0, hinner0']
        simp; ring
      have hs0 : s = 0 := by nlinarith
      rw [hr_eq, hs0, zero_smul, add_zero]
    have hfix := (chordInvolution_fix_iff hS u ⟨eVec θ, eVec_mem_sphere θ⟩).mpr htang
    rw [hfix, hq_eq]
  · have := (chordInvolution_spec hS u ⟨eVec θ, eVec_mem_sphere θ⟩).2.2
      ⟨q, hq_mem⟩ (fun h => hq_eq (congrArg Subtype.val h)) hsub
    exact congrArg Subtype.val this

/-- An invertible affine map preserves strictly convex ovals. -/
lemma isOval_affine_image {S : Set Plane} (hS : IsOval S) (T : Plane ≃ᵃ[ℝ] Plane) :
    IsOval (T '' S) := by
  rcases hS with ⟨K, hcomp, ⟨x₀, hx₀⟩, hstrict, rfl⟩
  have hT_cont : Continuous (T : Plane → Plane) := by
    have hfun : (T : Plane → Plane) = fun x => T.linear x + T 0 := by
      funext x; simpa [vadd_eq_add] using T.map_vadd (0 : Plane) x
    rw [hfun]
    exact T.linear.toContinuousLinearMap.continuous.add continuous_const
  have hTsym_cont : Continuous (T.symm : Plane → Plane) := by
    have hfun : (T.symm : Plane → Plane) = fun x => T.symm.linear x + T.symm 0 := by
      funext x; simpa [vadd_eq_add] using T.symm.map_vadd (0 : Plane) x
    rw [hfun]
    exact T.symm.linear.toContinuousLinearMap.continuous.add continuous_const
  let hT : Plane ≃ₜ Plane :=
    { toEquiv := T.toEquiv
      continuous_toFun := hT_cont
      continuous_invFun := hTsym_cont }
  have hT_eq : (hT : Plane → Plane) = (T : Plane → Plane) := rfl
  refine ⟨T '' K, hcomp.image hT.continuous, ?_, ?_, ?_⟩
  · refine ⟨T x₀, ?_⟩
    rw [← hT_eq, ← hT.image_interior]
    exact ⟨x₀, hx₀, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne a b ha hb hab
    have hxy : x ≠ y := fun h => hne (congrArg T h)
    have hmid : a • x + b • y ∈ interior K := hstrict hx hy hxy ha hb hab
    have heq : a • T x + b • T y = T (a • x + b • y) := by
      have hcomb := AffineMap.apply_lineMap (T.toAffineMap) x y b
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      simpa [AffineMap.lineMap_apply_module, add_comm] using hcomb.symm
    rw [heq, ← hT_eq, ← hT.image_interior]
    exact ⟨a • x + b • y, hmid, rfl⟩
  · rw [← hT_eq, hT.image_frontier]

/-- Affine equivariance of `chordInvolution`: for an invertible affine map `T` and an oval `S`,
`f_u (T p) = T (f_{T⁻¹ u} p)`. -/
lemma chordInvolution_affine_image {S : Set Plane} (hS : IsOval S) (T : Plane ≃ᵃ[ℝ] Plane)
    (u : RP1) (p : S) :
    (chordInvolution (T '' S) u ⟨T p.1, ⟨p.1, p.2, rfl⟩⟩).1 =
      T (chordInvolution S (Projectivization.mk ℝ (T.linear.symm u.rep)
        (by intro h; apply u.rep_nonzero; exact T.linear.symm.injective (by simpa using h))) p).1 := by
  let u₀ : RP1 := Projectivization.mk ℝ (T.linear.symm u.rep)
    (by intro h; apply u.rep_nonzero; exact T.linear.symm.injective (by simpa using h))
  have hTS : IsOval (T '' S) := isOval_affine_image hS T
  have hsub_iff : ∀ x y : Plane, T x - T y ∈ u.submodule ↔ x - y ∈ u₀.submodule := by
    intro x y
    rw [Projectivization.submodule_eq, Projectivization.submodule_mk,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    have hTdiff : T x - T y = T.linear (x - y) := by
      have h := T.map_vadd y (x - y)
      simp only [vadd_eq_add, sub_add_cancel] at h
      rw [h]; abel
    rw [hTdiff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have := congrArg T.linear.symm hc
      simpa [map_smul] using this
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have := congrArg T.linear hc
      simpa [map_smul] using this
  set q₀ := chordInvolution S u₀ p
  by_cases hq₀ : q₀ = p
  · have htang₀ : IsTangencyPoint S u₀ p.1 := (chordInvolution_fix_iff hS u₀ p).mp hq₀
    have htang : IsTangencyPoint (T '' S) u (T p.1) := by
      refine ⟨⟨p.1, p.2, rfl⟩, ?_⟩
      rintro _ ⟨r, hr, rfl⟩ hru
      rw [hsub_iff] at hru
      exact congrArg T (htang₀.2 r hr hru)
    have hfix := (chordInvolution_fix_iff hTS u ⟨T p.1, ⟨p.1, p.2, rfl⟩⟩).mpr htang
    rw [hfix, hq₀]
  · have hspec₀ := chordInvolution_spec hS u₀ p
    have hq_ne : (⟨T q₀.1, ⟨q₀.1, q₀.2, rfl⟩⟩ : T '' S) ≠ ⟨T p.1, ⟨p.1, p.2, rfl⟩⟩ := fun h =>
      hq₀ (Subtype.ext (T.injective (congrArg Subtype.val h)))
    have hq_sub : T q₀.1 - T p.1 ∈ u.submodule := (hsub_iff q₀.1 p.1).mpr hspec₀.1
    have hres := (chordInvolution_spec hTS u ⟨T p.1, ⟨p.1, p.2, rfl⟩⟩).2.2
      ⟨T q₀.1, ⟨q₀.1, q₀.2, rfl⟩⟩ hq_ne hq_sub
    exact congrArg Subtype.val hres

/-- Coverage C02 (Abstract & Section 1): on an ellipse, an affine map sends `Γ` to the unit
circle and turns every `F_{u,v}` into a rigid rotation through twice the angle between the
transformed directions (hence smoothly and topologically conjugate to a rotation). -/
theorem claim_ellipse_Fuv_rotation_proved {Γ : Set Plane} (hΓ : IsEllipse Γ) :
    (∀ u v : RP1,
      IsSmoothlyConjugateToRotation ∞ Γ (chordMap Γ u v) ∧
      IsTopologicallyConjugateToRotation Γ (chordMap Γ u v)) ∧
    ∃ T : Plane ≃ᵃ[ℝ] Plane,
      Γ = T '' Metric.sphere (0 : Plane) 1 ∧
      ∀ u v : RP1, ∀ α β : ℝ,
        (T.linear.symm u.rep ∈ Submodule.span ℝ {eVec α}) →
        (T.linear.symm v.rep ∈ Submodule.span ℝ {eVec β}) →
        ∀ (p : Γ) (θ : ℝ), p.1 = T (eVec θ) →
          (chordMap Γ u v p).1 = T (eVec (θ + 2 * (α - β))) := by
  rcases hΓ with ⟨T, rfl⟩
  have hS := isOval_unitCircle
  have hF_formula : ∀ u v : RP1, ∀ α β : ℝ,
      (T.linear.symm u.rep ∈ Submodule.span ℝ {eVec α}) →
      (T.linear.symm v.rep ∈ Submodule.span ℝ {eVec β}) →
      ∀ (p : T '' Metric.sphere (0 : Plane) 1) (θ : ℝ), p.1 = T (eVec θ) →
        (chordMap (T '' Metric.sphere (0 : Plane) 1) u v p).1 = T (eVec (θ + 2 * (α - β))) := by
    intro u v α β hu hv p θ hp
    let u₀ : RP1 := Projectivization.mk ℝ (T.linear.symm u.rep)
      (by intro h; apply u.rep_nonzero; exact T.linear.symm.injective (by simpa using h))
    let v₀ : RP1 := Projectivization.mk ℝ (T.linear.symm v.rep)
      (by intro h; apply v.rep_nonzero; exact T.linear.symm.injective (by simpa using h))
    have hu₀ : u₀.rep ∈ Submodule.span ℝ {eVec α} := by
      rcases Projectivization.exists_smul_eq_mk_rep ℝ (T.linear.symm u.rep)
        (by intro h; apply u.rep_nonzero; exact T.linear.symm.injective (by simpa using h)) with ⟨a, ha⟩
      rw [← ha]; exact Submodule.smul_mem _ (a : ℝ) hu
    have hv₀ : v₀.rep ∈ Submodule.span ℝ {eVec β} := by
      rcases Projectivization.exists_smul_eq_mk_rep ℝ (T.linear.symm v.rep)
        (by intro h; apply v.rep_nonzero; exact T.linear.symm.injective (by simpa using h)) with ⟨a, ha⟩
      rw [← ha]; exact Submodule.smul_mem _ (a : ℝ) hv
    have hp_eq : p = ⟨T (eVec θ), ⟨eVec θ, eVec_mem_sphere θ, rfl⟩⟩ := Subtype.ext hp
    have hfv : (chordInvolution (T '' Metric.sphere (0 : Plane) 1) v p).1 =
        T (eVec (2 * β + Real.pi - θ)) := by
      rw [hp_eq, chordInvolution_affine_image hS T v ⟨eVec θ, eVec_mem_sphere θ⟩]
      exact congrArg T (chordInvolution_unitCircle v₀ β θ hv₀)
    have hfv_sub : chordInvolution (T '' Metric.sphere (0 : Plane) 1) v p =
        ⟨T (eVec (2 * β + Real.pi - θ)), ⟨eVec _, eVec_mem_sphere _, rfl⟩⟩ := Subtype.ext hfv
    simp only [chordMap, Function.comp_apply]
    rw [hfv_sub, chordInvolution_affine_image hS T u ⟨eVec (2 * β + Real.pi - θ), eVec_mem_sphere _⟩]
    rw [chordInvolution_unitCircle u₀ α (2 * β + Real.pi - θ) hu₀]
    congr 2; ring
  have hsmooth : ∀ u v : RP1,
      IsSmoothlyConjugateToRotation ∞ (T '' Metric.sphere (0 : Plane) 1)
        (chordMap (T '' Metric.sphere (0 : Plane) 1) u v) := by
    intro u v
    have hu_ne : T.linear.symm u.rep ≠ 0 := by
      intro h; apply u.rep_nonzero; exact T.linear.symm.injective (by simpa using h)
    have hv_ne : T.linear.symm v.rep ≠ 0 := by
      intro h; apply v.rep_nonzero; exact T.linear.symm.injective (by simpa using h)
    rcases exists_eVec_of_ne_zero hu_ne with ⟨α, hα⟩
    rcases exists_eVec_of_ne_zero hv_ne with ⟨β, hβ⟩
    have hu_span : T.linear.symm u.rep ∈ Submodule.span ℝ {eVec α} := by
      rw [hα, Submodule.mem_span_singleton]; exact ⟨‖T.linear.symm u.rep‖, rfl⟩
    have hv_span : T.linear.symm v.rep ∈ Submodule.span ℝ {eVec β} := by
      rw [hβ, Submodule.mem_span_singleton]; exact ⟨‖T.linear.symm v.rep‖, rfl⟩
    refine ⟨fun t => T (eVec t), 2 * (α - β), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; simp [eVec_add_two_pi]
    · have hTe : (fun t => T (eVec t)) =
          fun t => (Real.cos t • T.linear (mkPlane 1 0) + Real.sin t • T.linear (mkPlane 0 1)) + T 0 := by
        funext t
        have he : eVec t = Real.cos t • mkPlane 1 0 + Real.sin t • mkPlane 0 1 := by
          rw [plane_ext_iff]; simp [eVec_apply_zero, eVec_apply_one]
        have hT0 : T (eVec t) = T.linear (eVec t) + T 0 := by
          simpa [vadd_eq_add] using T.map_vadd (0 : Plane) (eVec t)
        rw [hT0, he, map_add, map_smul, map_smul]
      rw [hTe]
      exact ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).add
        contDiff_const
    · intro t
      have hT0 : ∀ s, T (eVec s) = T.linear (eVec s) + T 0 := fun s => by
        simpa [vadd_eq_add] using T.map_vadd (0 : Plane) (eVec s)
      have hd : HasDerivAt (fun s => T (eVec s)) (T.linear (tVec t)) t := by
        have h1 : HasDerivAt (fun s => T.linear (eVec s)) (T.linear (tVec t)) t := by
          have hL : HasFDerivAt T.linear.toContinuousLinearMap T.linear.toContinuousLinearMap (eVec t) :=
            T.linear.toContinuousLinearMap.hasFDerivAt
          exact hL.comp_hasDerivAt t (hasDerivAt_eVec t)
        have h2 := h1.add_const (T 0)
        simpa [hT0] using h2
      rw [hd.deriv]
      intro h0
      exact tVec_ne_zero t (T.linear.injective (by simpa using h0))
    · ext p
      simp only [Set.mem_range, Set.mem_image, Metric.mem_sphere, dist_zero_right]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨eVec t, norm_eVec t, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases exists_eVec_of_norm_eq_one hx with ⟨t, rfl⟩
        exact ⟨t, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have he : eVec t₁ = eVec t₂ := T.injective heq
      have hcos : Real.cos t₁ = Real.cos t₂ := congrArg (fun v : Plane => v 0) he
      have hsin : Real.sin t₁ = Real.sin t₂ := congrArg (fun v : Plane => v 1) he
      have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        have hc : Complex.cos (t₁ : ℂ) = Complex.cos (t₂ : ℂ) := by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, hcos]
        have hs : Complex.sin (t₁ : ℂ) = Complex.sin (t₂ : ℂ) := by
          rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, hsin]
        rw [hc, hs]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨n, hn⟩
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2 : (t₁ : ℂ) = (t₂ : ℂ) + (n : ℂ) * (2 * Real.pi : ℂ) := by
        apply mul_right_cancel₀ hI
        calc (t₁ : ℂ) * Complex.I = (t₂ : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) := hn
          _ = ((t₂ : ℂ) + (n : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by ring
      have h3 : t₁ = t₂ + n * (2 * Real.pi) := by exact_mod_cast h2
      have habs : |(n : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        have hlt : |t₁ - t₂| < 2 * Real.pi := by
          rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        have hdiff : (n : ℝ) * (2 * Real.pi) = t₁ - t₂ := by linarith
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        calc |(n : ℝ)| * (2 * Real.pi) = |(n : ℝ)| * |2 * Real.pi| := by
                rw [abs_of_pos h2pi_pos]
          _ = |(n : ℝ) * (2 * Real.pi)| := (abs_mul _ _).symm
          _ = |t₁ - t₂| := by rw [hdiff]
          _ < 2 * Real.pi := hlt
          _ = 1 * (2 * Real.pi) := (one_mul _).symm
      have hn_lt : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hn_int : |n| < (1 : ℤ) := by exact_mod_cast hn_lt
      have hn0 : n = 0 := by have := abs_lt.mp hn_int; omega
      rw [hn0] at h3; simp at h3; exact h3
    · intro t ht
      exact hF_formula u v α β hu_span hv_span ⟨T (eVec t), ht⟩ t rfl
  refine ⟨fun u v => ⟨hsmooth u v, isTopologicallyConjugate_of_smooth (by simp) (hsmooth u v)⟩,
    T, rfl, hF_formula⟩

end GKT.Proofs

