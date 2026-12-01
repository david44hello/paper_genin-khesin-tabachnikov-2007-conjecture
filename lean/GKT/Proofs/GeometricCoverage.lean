/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Proofs.OvalGeometry
public import GKT.Proofs.LocalInvariants
public import GKT.Proofs.RadonAndX3
public import GKT.Proofs.ProjectiveLorentz
public import GKT.Proofs.EllipseClosure
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Coverage and Non-Vacuity Completions

Provides:
- `claim_fu_involution_and_Fuv_homeo_oval`: orientation-preserving circle homeomorphism
  property of `F_{u,v}` for any strictly convex oval `IsOval Γ` (no smoothness assumed),
  via radial parametrization from an interior point.
- `claim_sec3_conjugate_direction_proved`: explicit formula `v(u) = [m(θ₀) t(θ₀) + e(θ₀)]`.
- `claim_sec7_intersecting_line_fixes_intersection_proved`: if the projective line `PQ`
  meets a projective oval `γ` at `X`, then `σ_P (σ_Q X) = X`.
- `witness_unit_circle_cor_1_3_a_proved`: non-vacuity witness for Corollary 1.3(a) on the
  unit circle with the line at infinity.
-/

open scoped RealInnerProductSpace ContDiff

namespace GKT.Proofs

/-! ## Radial Parametrization and `C^0` Circle Homeomorphism Lift -/

/-- For a compact strictly convex body `K` with `x₀ ∈ interior K` and any unit vector `e`,
there is a unique radius `r > 0` such that `x₀ + r • e ∈ frontier K`. -/
private lemma existsUnique_radial_radius {K : Set Plane}
    (hcomp : IsCompact K) (hstrict : StrictConvex ℝ K)
    {x₀ : Plane} (hx₀ : x₀ ∈ interior K) {e : Plane} (he : ‖e‖ = 1) :
    ∃! r : ℝ, 0 < r ∧ x₀ + r • e ∈ frontier K := by
  have ⟨hcl, hconv, hfr, hsub, _⟩ := oval_body_props hcomp hstrict
  have he_ne : e ≠ 0 := by intro h; rw [h, norm_zero] at he; norm_num at he
  let ray : ℝ → Plane := fun r => x₀ + r • e
  have hray_cont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := { r : ℝ | 0 ≤ r ∧ ray r ∈ K }
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa [ray] using interior_subset hx₀⟩
  have hex_pos : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ∈ S := by
    have hnhds : K ∈ nhds x₀ := mem_interior_iff_mem_nhds.mp hx₀
    have hlim : Filter.Tendsto ray (nhds 0) (nhds x₀) := by
      have : ray 0 = x₀ := by simp [ray]
      rw [← this]; exact hray_cont.continuousAt
    rcases Metric.mem_nhds_iff.mp (hlim hnhds) with ⟨ε, hε, hball⟩
    refine ⟨ε / 2, half_pos hε, le_of_lt (half_pos hε), hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hbdd : BddAbove S := by
    rcases hcomp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    refine ⟨R + ‖x₀‖, ?_⟩
    rintro r ⟨hr0, hmem⟩
    have h1 : ‖ray r‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have h2 : r = ‖r • e‖ := by rw [norm_smul, Real.norm_of_nonneg hr0, he, mul_one]
    have h3 : ‖r • e‖ ≤ ‖ray r‖ + ‖x₀‖ := by
      have : r • e = ray r - x₀ := by simp [ray]
      rw [this]; exact norm_sub_le _ _
    linarith
  set rstar := sSup S
  rcases hex_pos with ⟨r₁, hr₁_pos, hr₁_mem⟩
  have hrstar_pos : 0 < rstar := lt_of_lt_of_le hr₁_pos (le_csSup hbdd hr₁_mem)
  have hS_closed : IsClosed S := isClosed_Ici.inter (hcl.preimage hray_cont)
  have hrstar_mem : rstar ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hbdd
  have hrstar_fr : ray rstar ∈ frontier K := by
    rw [hfr]
    refine ⟨hrstar_mem.2, fun hint => ?_⟩
    have hlim : Filter.Tendsto ray (nhds rstar) (nhds (ray rstar)) := hray_cont.continuousAt
    rcases Metric.mem_nhds_iff.mp (hlim (mem_interior_iff_mem_nhds.mp hint)) with ⟨ε, hε, hball⟩
    have hmem' : rstar + ε / 2 ∈ S := by
      refine ⟨by linarith, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have : rstar + ε / 2 - rstar = ε / 2 := by ring
      rw [this, abs_of_pos (half_pos hε)]; linarith
    linarith [le_csSup hbdd hmem']
  refine ⟨rstar, ⟨hrstar_pos, hrstar_fr⟩, ?_⟩
  rintro r ⟨hr_pos, hr_fr⟩
  by_contra hne
  have hlt_interior : ∀ {a b : ℝ}, 0 < a → a < b → ray b ∈ frontier K → ray a ∈ interior K := by
    intro a b ha hab hb_fr
    have hbK : ray b ∈ K := hsub hb_fr
    have hray_eq : ray a = (1 - a / b) • x₀ + (a / b) • ray b := by
      simp only [ray, smul_add, smul_smul]
      have hb0 : b ≠ 0 := ne_of_gt (lt_trans ha hab)
      have h1 : (a / b) * b = a := div_mul_cancel₀ a hb0
      rw [h1, ← add_assoc, ← add_smul]
      simp
    have hq_pos : 0 < a / b := div_pos ha (lt_trans ha hab)
    have h1q_pos : 0 < 1 - a / b := sub_pos.mpr ((div_lt_one (lt_trans ha hab)).mpr hab)
    have hne_xb : x₀ ≠ ray b := by
      intro h; apply (hfr ▸ hb_fr).2; rwa [← h]
    rw [hray_eq]
    exact hstrict (interior_subset hx₀) hbK hne_xb h1q_pos hq_pos (by ring)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hfr ▸ hr_fr).2 (hlt_interior hr_pos hlt hrstar_fr)
  · exact (hfr ▸ hrstar_fr).2 (hlt_interior hrstar_pos hgt hr_fr)

/-- Radial parametrization of an arbitrary strictly convex oval `Γ` from an interior point `x₀`:
`γ(θ) = x₀ + r(θ) e(θ)` is continuous, `2π`-periodic, bijective from `[0, 2π)` onto `Γ`. -/
private lemma exists_radial_param {Γ : Set Plane} (hΓ : IsOval Γ) :
    ∃ (γ : ℝ → Plane),
      Function.Periodic γ (2 * Real.pi) ∧
      Continuous γ ∧
      Set.range γ = Γ ∧
      Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
  rcases hΓ with ⟨K, hcomp, ⟨x₀, hx₀⟩, hstrict, rfl⟩
  have ⟨hcl, _, hfr, hsub, _⟩ := oval_body_props hcomp hstrict
  have hex : ∀ θ : ℝ, ∃! r : ℝ, 0 < r ∧ x₀ + r • eVec θ ∈ frontier K :=
    fun θ => existsUnique_radial_radius hcomp hstrict hx₀ (norm_eVec θ)
  let radR : ℝ → ℝ := fun θ => Classical.choose (hex θ)
  have hrad_pos : ∀ θ, 0 < radR θ := fun θ => (Classical.choose_spec (hex θ)).1.1
  have hrad_mem : ∀ θ, x₀ + radR θ • eVec θ ∈ frontier K :=
    fun θ => (Classical.choose_spec (hex θ)).1.2
  have hrad_uniq : ∀ θ r, 0 < r → x₀ + r • eVec θ ∈ frontier K → r = radR θ :=
    fun θ r hr hmem => (Classical.choose_spec (hex θ)).2 r ⟨hr, hmem⟩
  let γ : ℝ → Plane := fun θ => x₀ + radR θ • eVec θ
  have hper : Function.Periodic γ (2 * Real.pi) := by
    intro θ
    have heq : radR (θ + 2 * Real.pi) = radR θ := by
      apply hrad_uniq θ (radR (θ + 2 * Real.pi)) (hrad_pos _)
      rw [← eVec_add_two_pi θ]; exact hrad_mem _
    simp only [γ, heq, eVec_add_two_pi]
  have hrange : Set.range γ = frontier K := by
    ext p; constructor
    · rintro ⟨θ, rfl⟩; exact hrad_mem θ
    · intro hp
      have hne : p - x₀ ≠ 0 := by
        intro h; have hp0 : p = x₀ := sub_eq_zero.mp h
        exact (hfr ▸ hp).2 (hp0 ▸ hx₀)
      rcases exists_eVec_of_ne_zero hne with ⟨θ, hθ⟩
      have hr : radR θ = ‖p - x₀‖ := (hrad_uniq θ ‖p - x₀‖ (norm_pos_iff.mpr hne) (by
        have : x₀ + ‖p - x₀‖ • eVec θ = p := by rw [← hθ]; abel
        rwa [this])).symm
      refine ⟨θ, ?_⟩
      simp only [γ, hr, ← hθ]; abel
  have hinj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hγeq
    have hsub_eq : radR θ₁ • eVec θ₁ = radR θ₂ • eVec θ₂ := by
      have : x₀ + radR θ₁ • eVec θ₁ = x₀ + radR θ₂ • eVec θ₂ := hγeq
      exact add_left_cancel this
    have hr_eq : radR θ₁ = radR θ₂ := by
      have hn := congrArg norm hsub_eq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt (hrad_pos θ₁)),
        Real.norm_of_nonneg (le_of_lt (hrad_pos θ₂)), norm_eVec, norm_eVec, mul_one, mul_one] at hn
      exact hn
    rw [hr_eq] at hsub_eq
    have he_eq : eVec θ₁ = eVec θ₂ := smul_right_injective Plane (ne_of_gt (hrad_pos θ₂)) hsub_eq
    have hcos : Real.cos θ₁ = Real.cos θ₂ := congrArg (fun v : Plane => v 0) he_eq
    have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg (fun v : Plane => v 1) he_eq
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
    have hdiff : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
        Complex.im_ofNat] at him
      linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have h2 : |θ₁ - θ₂| = |(k : ℝ)| * (2 * Real.pi) := by
        have hsub : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by linarith
        rw [hsub, abs_mul, abs_of_pos Real.two_pi_pos]
      have h3 : |θ₁ - θ₂| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      nlinarith [Real.two_pi_pos]
    rw [hk0] at hdiff; simp at hdiff; linarith
  -- Continuity of `radR` via compactness of `[ε, R]` and uniqueness of cluster point
  have hcont_rad : Continuous radR := by
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀) with ⟨ε, hε, hball⟩
    rcases hcomp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    have hrad_bounds : ∀ θ, radR θ ∈ Set.Icc ε (R + ‖x₀‖) := by
      intro θ
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hdist : dist (γ θ) x₀ < ε := by
          rw [dist_eq_norm]
          have : γ θ - x₀ = radR θ • eVec θ := by simp [γ]
          rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt (hrad_pos θ)), norm_eVec, mul_one]
          exact hlt
        have hint_ball : γ θ ∈ interior K :=
          interior_maximal hball Metric.isOpen_ball hdist
        exact (hfr ▸ hrad_mem θ).2 hint_ball
      · have h1 : ‖γ θ‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR (hsub (hrad_mem θ))
        have h2 : radR θ = ‖radR θ • eVec θ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt (hrad_pos θ)), norm_eVec, mul_one]
        have h3 : ‖radR θ • eVec θ‖ ≤ ‖γ θ‖ + ‖x₀‖ := by
          have : radR θ • eVec θ = γ θ - x₀ := by simp [γ]
          rw [this]; exact norm_sub_le _ _
        linarith
    rw [continuous_iff_continuousAt]
    intro θ₀
    apply (isCompact_Icc (a := ε) (b := R + ‖x₀‖)).tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.Eventually.of_forall hrad_bounds
    · intro r hr_mem_Icc hr_cl
      have hr_pos : 0 < r := lt_of_lt_of_le hε hr_mem_Icc.1
      have hfr_cl : IsClosed (frontier K) := isClosed_frontier
      have hpt_mem : x₀ + r • eVec θ₀ ∈ frontier K := by
        rw [← hfr_cl.closure_eq, Metric.mem_closure_iff]
        intro δ hδ
        let U : Set ℝ := { s : ℝ | |s - r| < δ / 2 }
        let V : Set ℝ := { θ : ℝ | ‖eVec θ - eVec θ₀‖ < δ / (2 * r) }
        have hU : U ∈ nhds r :=
          (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
            (by show |r - r| < δ / 2; rw [sub_self, abs_zero]; linarith)
        have hV : V ∈ nhds θ₀ :=
          (isOpen_lt (continuous_eVec.sub continuous_const).norm continuous_const).mem_nhds
            (by show ‖eVec θ₀ - eVec θ₀‖ < δ / (2 * r); rw [sub_self, norm_zero]; positivity)
        rw [MapClusterPt, clusterPt_iff_nonempty] at hr_cl
        rcases hr_cl hU (Filter.image_mem_map hV) with ⟨r', hr'U, θ', hθ'V, hreq⟩
        refine ⟨γ θ', hrad_mem θ', ?_⟩
        rw [dist_comm, dist_eq_norm]
        have hdiff : γ θ' - (x₀ + r • eVec θ₀) =
            (radR θ' - r) • eVec θ' + r • (eVec θ' - eVec θ₀) := by
          simp only [γ, sub_smul, smul_sub]; abel
        rw [hdiff]
        have h1 : ‖(radR θ' - r) • eVec θ'‖ < δ / 2 := by
          rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one, hreq]; exact hr'U
        have h2 : ‖r • (eVec θ' - eVec θ₀)‖ < δ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos)]
          have hlt : ‖eVec θ' - eVec θ₀‖ < δ / (2 * r) := hθ'V
          calc r * ‖eVec θ' - eVec θ₀‖ < r * (δ / (2 * r)) := mul_lt_mul_of_pos_left hlt hr_pos
            _ = δ / 2 := by field_simp [ne_of_gt hr_pos]
        calc ‖(radR θ' - r) • eVec θ' + r • (eVec θ' - eVec θ₀)‖
              ≤ ‖(radR θ' - r) • eVec θ'‖ + ‖r • (eVec θ' - eVec θ₀)‖ := norm_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := by ring
      exact hrad_uniq θ₀ r hr_pos hpt_mem
  have hcont_γ : Continuous γ :=
    continuous_const.add (hcont_rad.smul continuous_eVec)
  exact ⟨γ, hper, hcont_γ, hrange, hinj⟩

/-- Lift of `chordInvolution Γ u` along ANY continuous `2π`-periodic simple parametrization `γ`
of a strictly convex oval `Γ` (`IsOval Γ`, zero smoothness assumed): produces a continuous
strictly decreasing `g : ℝ → ℝ` with `g (θ + 2π) = g θ - 2π` lifting `f_u`. -/
private lemma exists_chordInvolution_lift_of_param {Γ : Set Plane} (hΓ : IsOval Γ)
    {γ : ℝ → Plane} (hper : Function.Periodic γ (2 * Real.pi)) (hcont : Continuous γ)
    (hrange : Set.range γ = Γ) (hinj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi))) (u : RP1) :
    ∃ g : ℝ → ℝ,
      Continuous g ∧ StrictAnti g ∧
      (∀ θ, g (θ + 2 * Real.pi) = g θ - 2 * Real.pi) ∧
      (∀ θ (hθ : γ θ ∈ Γ), (chordInvolution Γ u ⟨γ θ, hθ⟩).1 = γ (g θ)) := by
  rcases exists_angle_tVec u with ⟨α, rfl⟩
  let uDir : RP1 := Projectivization.mk ℝ (tVec α) (tVec_ne_zero α)
  have hγ_mem : ∀ θ, γ θ ∈ Γ := fun θ => hrange ▸ Set.mem_range_self θ
  -- General injectivity on `[a, a + 2π)`
  have hinj_any : ∀ (a x y : ℝ), x ∈ Set.Ico a (a + 2 * Real.pi) →
      y ∈ Set.Ico a (a + 2 * Real.pi) → γ x = γ y → x = y := by
    intro a x y hx hy heq
    let kx : ℤ := ⌊x / (2 * Real.pi)⌋
    let ky : ℤ := ⌊y / (2 * Real.pi)⌋
    let rx : ℝ := x - (kx : ℝ) * (2 * Real.pi)
    let ry : ℝ := y - (ky : ℝ) * (2 * Real.pi)
    have hrx : rx ∈ Set.Ico 0 (2 * Real.pi) := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / (2 * Real.pi))) (le_of_lt Real.two_pi_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / (2 * Real.pi))) Real.two_pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h2
      exact ⟨by dsimp [rx]; linarith, by dsimp [rx]; linarith⟩
    have hry : ry ∈ Set.Ico 0 (2 * Real.pi) := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y / (2 * Real.pi))) (le_of_lt Real.two_pi_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y / (2 * Real.pi))) Real.two_pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h2
      exact ⟨by dsimp [ry]; linarith, by dsimp [ry]; linarith⟩
    have hγrx : γ rx = γ x := by
      have h1 := hper.int_mul kx rx
      have h2 : rx + (kx : ℝ) * (2 * Real.pi) = x := by simp [rx]
      rw [h2] at h1; exact h1.symm
    have hγry : γ ry = γ y := by
      have h1 := hper.int_mul ky ry
      have h2 : ry + (ky : ℝ) * (2 * Real.pi) = y := by simp [ry]
      rw [h2] at h1; exact h1.symm
    have hr_eq : rx = ry := hinj hrx hry (by rw [hγrx, hγry, heq])
    have hdiff : x - y = ((kx - ky : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; simp only [rx, ry] at hr_eq; linarith
    have hk_eq : kx = ky := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((kx - ky : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      have h2 : |x - y| = |((kx - ky : ℤ) : ℝ)| * (2 * Real.pi) := by
        rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]
      have h3 : |x - y| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      nlinarith [Real.two_pi_pos]
    rw [hk_eq] at hdiff; simp at hdiff; linarith
  -- Surjectivity on `[a, a + 2π)`
  have hsurj_any : ∀ (a : ℝ) (p : Plane), p ∈ Γ → ∃ θ ∈ Set.Ico a (a + 2 * Real.pi), γ θ = p := by
    intro a p hp
    rw [← hrange] at hp
    rcases hp with ⟨t, rfl⟩
    let k : ℤ := ⌊(t - a) / (2 * Real.pi)⌋
    refine ⟨t - (k : ℝ) * (2 * Real.pi), ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((t - a) / (2 * Real.pi))) (le_of_lt Real.two_pi_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t - a) / (2 * Real.pi))) Real.two_pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h2
      exact ⟨by linarith, by linarith⟩
    · have h1 := hper.int_mul k (t - (k : ℝ) * (2 * Real.pi))
      have h2 : t - (k : ℝ) * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) = t := by ring
      rw [h2] at h1; exact h1.symm
  -- Locate parameters `θA` and `θB ∈ (θA, θA + 2π)` for the two `u`-tangency points `A, B`
  rcases hsurj_any 0 (invGauss Γ α) (invGauss_mem hΓ α) with ⟨θA, _, hγA⟩
  rcases hsurj_any θA (invGauss Γ (α + Real.pi)) (invGauss_mem hΓ (α + Real.pi)) with ⟨θB, hθB_Ico, hγB⟩
  have hθA_lt_θB : θA < θB := by
    rcases eq_or_lt_of_le hθB_Ico.1 with heq | hlt
    · exfalso
      have hAB : invGauss Γ α ≠ invGauss Γ (α + Real.pi) := invGauss_ne_antipodal hΓ α
      exact hAB (by rw [← hγA, ← hγB, heq])
    · exact hlt
  have hθB_lt_end : θB < θA + 2 * Real.pi := hθB_Ico.2
  -- Height function `φ(θ) = ⟪γ(θ), eVec α⟫`
  let φ : ℝ → ℝ := fun θ => ⟪γ θ, eVec α⟫
  have hφ_cont : Continuous φ := hcont.inner continuous_const
  have hφ_max : ∀ θ, φ θ ≤ φ θA := fun θ => by
    change ⟪γ θ, eVec α⟫ ≤ ⟪γ θA, eVec α⟫
    rw [hγA, ← supportFn_eq_inner hΓ α]
    exact inner_le_supportFn hΓ (hγ_mem θ) α
  have hφ_min : ∀ θ, φ θB ≤ φ θ := fun θ => by
    change ⟪γ θB, eVec α⟫ ≤ ⟪γ θ, eVec α⟫
    rw [hγB]
    have h1 := inner_le_supportFn hΓ (hγ_mem θ) (α + Real.pi)
    rw [supportFn_eq_inner hΓ (α + Real.pi), eVec_add_pi, inner_neg_right, inner_neg_right] at h1
    linarith
  have hφ_eq_A : ∀ θ ∈ Set.Ico θA (θA + 2 * Real.pi), φ θ = φ θA → θ = θA := by
    intro θ hθ hEq
    have hpt : γ θ = invGauss Γ α := by
      apply eq_invGauss_of_inner_eq hΓ (hγ_mem θ)
      rw [supportFn_eq_inner hΓ α, ← hγA]; exact hEq
    exact hinj_any θA θ θA hθ ⟨le_rfl, by linarith [Real.pi_pos]⟩ (hpt.trans hγA.symm)
  have hφ_eq_B : ∀ θ ∈ Set.Ico θA (θA + 2 * Real.pi), φ θ = φ θB → θ = θB := by
    intro θ hθ hEq
    have hpt : γ θ = invGauss Γ (α + Real.pi) := by
      apply eq_invGauss_of_inner_eq hΓ (hγ_mem θ)
      rw [supportFn_eq_inner hΓ (α + Real.pi), ← hγB, eVec_add_pi, inner_neg_right, inner_neg_right]
      linarith [show ⟪γ θ, eVec α⟫ = ⟪γ θB, eVec α⟫ from hEq]
    exact hinj_any θA θ θB hθ hθB_Ico (hpt.trans hγB.symm)
  have hφ_B_lt_A : φ θB < φ θA := by
    have hle := hφ_max θB
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso; exact ne_of_gt hθA_lt_θB (hφ_eq_A θB hθB_Ico heq)
    · exact hlt
  -- At most two points of `[θA, θA + 2π)` share any value of `φ`
  have hφ_at_most_two : ∀ {x y z : ℝ},
      x ∈ Set.Ico θA (θA + 2 * Real.pi) →
      y ∈ Set.Ico θA (θA + 2 * Real.pi) →
      z ∈ Set.Ico θA (θA + 2 * Real.pi) →
      φ x = φ y → φ y = φ z → x = y ∨ x = z ∨ y = z := by
    intro x y z hx hy hz hxy hyz
    have hsub1 : γ y - γ x ∈ uDir.submodule := by
      rw [mem_tVec_submodule_iff, inner_sub_left]; linarith [show ⟪γ x, eVec α⟫ = ⟪γ y, eVec α⟫ from hxy]
    have hsub2 : γ z - γ x ∈ uDir.submodule := by
      rw [mem_tVec_submodule_iff, inner_sub_left]
      linarith [show ⟪γ x, eVec α⟫ = ⟪γ y, eVec α⟫ from hxy, show ⟪γ y, eVec α⟫ = ⟪γ z, eVec α⟫ from hyz]
    rcases oval_line_at_most_two hΓ (u := uDir) (hγ_mem x) (hγ_mem y) (hγ_mem z) hsub1 hsub2 with h | h | h
    · exact Or.inl (hinj_any θA x y hx hy h)
    · exact Or.inr (Or.inl (hinj_any θA x z hx hz h))
    · exact Or.inr (Or.inr (hinj_any θA y z hy hz h))
  -- `φ` is strictly decreasing on `[θA, θB]` and strictly increasing on `[θB, θA + 2π]`
  have hφ_anti_left : StrictAntiOn φ (Set.Icc θA θB) := by
    -- First show `φ` is injective on `[θA, θB]`
    have hinj_L : Set.InjOn φ (Set.Icc θA θB) := by
      intro x hx y hy hxy
      by_contra hne
      have hx_Ico : x ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨hx.1, lt_of_le_of_lt hx.2 hθB_lt_end⟩
      have hy_Ico : y ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨hy.1, lt_of_le_of_lt hy.2 hθB_lt_end⟩
      have hnotA : φ x ≠ φ θA := by
        intro h; exact hne ((hφ_eq_A x hx_Ico h).trans (hφ_eq_A y hy_Ico (hxy.symm.trans h)).symm)
      have hnotB : φ x ≠ φ θB := by
        intro h; exact hne ((hφ_eq_B x hx_Ico h).trans (hφ_eq_B y hy_Ico (hxy.symm.trans h)).symm)
      have hval_Icc : φ x ∈ Set.Icc (φ θB) (φ (θA + 2 * Real.pi)) := by
        have hperA : φ (θA + 2 * Real.pi) = φ θA := by simp only [φ, hper θA]
        rw [hperA]; exact ⟨hφ_min x, hφ_max x⟩
      rcases intermediate_value_Icc (le_of_lt hθB_lt_end) hφ_cont.continuousOn hval_Icc with ⟨z, hz, hφz⟩
      have hz_lt_end : z < θA + 2 * Real.pi := by
        rcases eq_or_lt_of_le hz.2 with rfl | hlt
        · exfalso; apply hnotA; rw [← hφz]; simp only [φ, hper θA]
        · exact hlt
      have hz_gt_B : θB < z := by
        rcases eq_or_lt_of_le hz.1 with rfl | hlt
        · exfalso; exact hnotB hφz.symm
        · exact hlt
      have hz_Ico : z ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨le_of_lt (lt_trans hθA_lt_θB hz_gt_B), hz_lt_end⟩
      rcases hφ_at_most_two hx_Ico hy_Ico hz_Ico hxy (hxy.symm.trans hφz.symm) with h | h | h
      · exact hne h
      · linarith [hx.2, hz_gt_B]
      · linarith [hy.2, hz_gt_B]
    -- A continuous injective function on `[θA, θB]` with `φ θB < φ θA` is `StrictAntiOn`
    intro x hx y hy hxy
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hxy (hinj_L hx hy h)) with hlt | hgt
    · -- Contradiction if `φ x < φ y`: compare with `φ θA` and `φ θB` via IVT
      exfalso
      by_cases hxA : x = θA
      · rw [hxA] at hlt; linarith [hφ_max y]
      · have hx_gt : θA < x := lt_of_le_of_ne hx.1 (Ne.symm hxA)
        have hφx_lt_A : φ x < φ θA := lt_of_lt_of_le hlt (hφ_max y)
        have hmid : φ y ∈ Set.Icc (φ x) (φ θA) := ⟨le_of_lt hlt, hφ_max y⟩
        rcases intermediate_value_Icc' (le_of_lt hx_gt) hφ_cont.continuousOn hmid with ⟨z, hz, hφz⟩
        have hz_in : z ∈ Set.Icc θA θB := ⟨hz.1, le_trans hz.2 hx.2⟩
        have hzy : z = y := hinj_L hz_in hy hφz
        linarith [hz.2, hxy]
    · exact hgt
  have hφ_mono_right : StrictMonoOn φ (Set.Icc θB (θA + 2 * Real.pi)) := by
    have hinj_R : Set.InjOn φ (Set.Icc θB (θA + 2 * Real.pi)) := by
      intro x hx y hy hxy
      by_contra hne
      have hperA : φ (θA + 2 * Real.pi) = φ θA := by simp only [φ, hper θA]
      have hnotA : φ x ≠ φ θA := by
        intro h
        have hxE : x = θA + 2 * Real.pi := by
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · rfl
          · exfalso
            have hx_Ico : x ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨le_of_lt (lt_of_lt_of_le hθA_lt_θB hx.1), hlt⟩
            linarith [hφ_eq_A x hx_Ico h, hθA_lt_θB, hx.1]
        have hyE : y = θA + 2 * Real.pi := by
          rcases eq_or_lt_of_le hy.2 with rfl | hlt
          · rfl
          · exfalso
            have hy_Ico : y ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨le_of_lt (lt_of_lt_of_le hθA_lt_θB hy.1), hlt⟩
            linarith [hφ_eq_A y hy_Ico (hxy.symm.trans h), hθA_lt_θB, hy.1]
        exact hne (hxE.trans hyE.symm)
      have hx_lt_end : x < θA + 2 * Real.pi :=
        lt_of_le_of_ne hx.2 (fun h => hnotA (by rw [h, hperA]))
      have hy_lt_end : y < θA + 2 * Real.pi :=
        lt_of_le_of_ne hy.2 (fun h => hnotA (by rw [hxy, h, hperA]))
      have hx_Ico : x ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨le_of_lt (lt_of_lt_of_le hθA_lt_θB hx.1), hx_lt_end⟩
      have hy_Ico : y ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨le_of_lt (lt_of_lt_of_le hθA_lt_θB hy.1), hy_lt_end⟩
      have hnotB : φ x ≠ φ θB := by
        intro h; exact hne ((hφ_eq_B x hx_Ico h).trans (hφ_eq_B y hy_Ico (hxy.symm.trans h)).symm)
      rcases intermediate_value_Icc' (le_of_lt hθA_lt_θB) hφ_cont.continuousOn
        ⟨hφ_min x, hφ_max x⟩ with ⟨z, hz, hφz⟩
      have hz_lt_B : z < θB := lt_of_le_of_ne hz.2 (fun h => hnotB (by rw [← hφz, h]))
      have hz_Ico : z ∈ Set.Ico θA (θA + 2 * Real.pi) := ⟨hz.1, lt_trans hz_lt_B hθB_lt_end⟩
      rcases hφ_at_most_two hx_Ico hy_Ico hz_Ico hxy (hxy.symm.trans hφz.symm) with h | h | h
      · exact hne h
      · linarith [hx.1, hz_lt_B]
      · linarith [hy.1, hz_lt_B]
    intro x hx y hy hxy
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hxy (hinj_R hx hy h)) with hlt | hgt
    · exact hlt
    · exfalso
      by_cases hxB : x = θB
      · rw [hxB] at hgt; linarith [hφ_min y]
      · have hx_gt : θB < x := lt_of_le_of_ne hx.1 (Ne.symm hxB)
        have hmid : φ y ∈ Set.Icc (φ θB) (φ x) := ⟨hφ_min y, le_of_lt hgt⟩
        rcases intermediate_value_Icc (le_of_lt hx_gt) hφ_cont.continuousOn hmid with ⟨z, hz, hφz⟩
        have hz_in : z ∈ Set.Icc θB (θA + 2 * Real.pi) := ⟨hz.1, le_trans hz.2 hx.2⟩
        have hzy : z = y := hinj_R hz_in hy hφz
        linarith [hz.2, hxy]
  -- Construct `g0 : ℝ → ℝ` on `[θA, θA + 2π]` matching `chordInvolution Γ uDir`
  have hg0_ex : ∀ θ ∈ Set.Icc θA (θA + 2 * Real.pi),
      ∃ θ' ∈ Set.Icc θA (θA + 2 * Real.pi),
        (chordInvolution Γ uDir ⟨γ θ, hγ_mem θ⟩).1 = γ θ' ∧
        (θ = θA → θ' = θA + 2 * Real.pi) ∧
        (θ = θA + 2 * Real.pi → θ' = θA) ∧
        (θ = θB → θ' = θB) ∧
        (θ ∈ Set.Ioo θA θB → θ' ∈ Set.Ioo θB (θA + 2 * Real.pi)) ∧
        (θ ∈ Set.Ioo θB (θA + 2 * Real.pi) → θ' ∈ Set.Ioo θA θB) := by
    intro θ hθ
    by_cases hA : θ = θA
    · refine ⟨θA + 2 * Real.pi, ⟨le_of_lt (lt_trans hθA_lt_θB hθB_lt_end), le_rfl⟩, ?_,
        fun _ => rfl, fun h => by linarith [Real.pi_pos, hA, h], fun h => by linarith [hθA_lt_θB, hA, h],
        fun h => by linarith [h.1, hA], fun h => by linarith [h.1, hθA_lt_θB, hA]⟩
      have ht : IsTangencyPoint Γ uDir (γ θ) := by
        rw [hA, hγA]; exact (isTangencyPoint_tVec_iff hΓ α _).mpr (Or.inl rfl)
      have hfix := congrArg Subtype.val ((chordInvolution_fix_iff hΓ uDir ⟨γ θ, hγ_mem θ⟩).mpr ht)
      rw [hfix, hA, hper θA]
    · by_cases hE : θ = θA + 2 * Real.pi
      · refine ⟨θA, ⟨le_rfl, le_of_lt (lt_trans hθA_lt_θB hθB_lt_end)⟩, ?_,
          fun h => by linarith [Real.pi_pos, hE, h], fun _ => rfl, fun h => by linarith [hθB_lt_end, hE, h],
          fun h => by linarith [h.2, hθB_lt_end, hE], fun h => by linarith [h.2, hE]⟩
        have ht : IsTangencyPoint Γ uDir (γ θ) := by
          rw [hE, hper θA, hγA]; exact (isTangencyPoint_tVec_iff hΓ α _).mpr (Or.inl rfl)
        have hfix := congrArg Subtype.val ((chordInvolution_fix_iff hΓ uDir ⟨γ θ, hγ_mem θ⟩).mpr ht)
        rw [hfix]
        change γ θ = γ θA
        rw [hE, hper θA]
      · by_cases hB : θ = θB
        · refine ⟨θB, ⟨le_of_lt hθA_lt_θB, le_of_lt hθB_lt_end⟩, ?_,
            fun h => by linarith [hθA_lt_θB, hB, h], fun h => by linarith [hθB_lt_end, hB, h], fun _ => rfl,
            fun h => by linarith [h.2, hB], fun h => by linarith [h.1, hB]⟩
          have ht : IsTangencyPoint Γ uDir (γ θ) := by
            rw [hB, hγB]; exact (isTangencyPoint_tVec_iff hΓ α _).mpr (Or.inr rfl)
          have hfix := congrArg Subtype.val ((chordInvolution_fix_iff hΓ uDir ⟨γ θ, hγ_mem θ⟩).mpr ht)
          rw [hfix, hB]
        · set q := chordInvolution Γ uDir ⟨γ θ, hγ_mem θ⟩
          have hθ_Ico : θ ∈ Set.Ico θA (θA + 2 * Real.pi) :=
            ⟨hθ.1, lt_of_le_of_ne hθ.2 hE⟩
          have hnotT : ¬ IsTangencyPoint Γ uDir (γ θ) := by
            rw [isTangencyPoint_tVec_iff hΓ α]
            rintro (heq | heq)
            · exact hA (hinj_any θA θ θA hθ_Ico ⟨le_rfl, by linarith [Real.pi_pos]⟩ (heq.trans hγA.symm))
            · exact hB (hinj_any θA θ θB hθ_Ico hθB_Ico (heq.trans hγB.symm))
          have hq_ne : q.1 ≠ γ θ := fun h => hnotT ((chordInvolution_fix_iff hΓ uDir _).mp (Subtype.ext h))
          have hq_sub : q.1 - γ θ ∈ uDir.submodule := (chordInvolution_spec hΓ uDir _).1
          rcases hsurj_any θA q.1 q.2 with ⟨θ', hθ'_Ico, hγθ'⟩
          have hφ_eq : φ θ' = φ θ := by
            have h0 := (mem_tVec_submodule_iff α (q.1 - γ θ)).mp hq_sub
            rw [inner_sub_left] at h0
            change ⟪γ θ', eVec α⟫ = ⟪γ θ, eVec α⟫
            rw [hγθ']; linarith
          have hθ'_ne : θ' ≠ θ := fun h => hq_ne (by rw [← hγθ', h])
          have hθ'_ne_A : θ' ≠ θA := by
            intro h
            have : φ θ = φ θA := by rw [← hφ_eq, h]
            exact hA (hφ_eq_A θ hθ_Ico this)
          have hθ'_ne_B : θ' ≠ θB := by
            intro h
            have : φ θ = φ θB := by rw [← hφ_eq, h]
            exact hB (hφ_eq_B θ hθ_Ico this)
          refine ⟨θ', Set.Ico_subset_Icc_self hθ'_Ico, hγθ'.symm,
            fun h => False.elim (hA h), fun h => False.elim (hE h), fun h => False.elim (hB h), ?_, ?_⟩
          · intro hL
            have hθ'_gt_B : θB < θ' := by
              by_contra hle; push Not at hle
              have hθ'_L : θ' ∈ Set.Icc θA θB := ⟨hθ'_Ico.1, hle⟩
              have hθ_L : θ ∈ Set.Icc θA θB := ⟨le_of_lt hL.1, le_of_lt hL.2⟩
              rcases lt_or_gt_of_ne hθ'_ne with hlt | hgt
              · linarith [hφ_anti_left hθ'_L hθ_L hlt, hφ_eq]
              · linarith [hφ_anti_left hθ_L hθ'_L hgt, hφ_eq]
            exact ⟨hθ'_gt_B, hθ'_Ico.2⟩
          · intro hR
            have hθ'_lt_B : θ' < θB := by
              by_contra hge; push Not at hge
              have hθ'_R : θ' ∈ Set.Icc θB (θA + 2 * Real.pi) := ⟨hge, le_of_lt hθ'_Ico.2⟩
              have hθ_R : θ ∈ Set.Icc θB (θA + 2 * Real.pi) := ⟨le_of_lt hR.1, le_of_lt hR.2⟩
              rcases lt_or_gt_of_ne hθ'_ne with hlt | hgt
              · linarith [hφ_mono_right hθ'_R hθ_R hlt, hφ_eq]
              · linarith [hφ_mono_right hθ_R hθ'_R hgt, hφ_eq]
            exact ⟨lt_of_le_of_ne hθ'_Ico.1 (Ne.symm hθ'_ne_A), hθ'_lt_B⟩
  let g0 : ℝ → ℝ := fun θ =>
    if h : θ ∈ Set.Icc θA (θA + 2 * Real.pi) then Classical.choose (hg0_ex θ h) else θ
  have hg0_range : ∀ θ ∈ Set.Icc θA (θA + 2 * Real.pi), g0 θ ∈ Set.Icc θA (θA + 2 * Real.pi) :=
    fun θ h => by simp only [g0, h, ↓reduceDIte]; exact (Classical.choose_spec (hg0_ex θ h)).1
  have hg0_chord : ∀ θ ∈ Set.Icc θA (θA + 2 * Real.pi), ∀ (hθ : γ θ ∈ Γ),
      (chordInvolution Γ uDir ⟨γ θ, hθ⟩).1 = γ (g0 θ) := fun θ h hθ => by
    simp only [g0, h, ↓reduceDIte]; exact (Classical.choose_spec (hg0_ex θ h)).2.1
  have hg0_A : g0 θA = θA + 2 * Real.pi := by
    have h : θA ∈ Set.Icc θA (θA + 2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    simpa only [g0, h, ↓reduceDIte] using (Classical.choose_spec (hg0_ex θA h)).2.2.1 rfl
  have hg0_E : g0 (θA + 2 * Real.pi) = θA := by
    have h : θA + 2 * Real.pi ∈ Set.Icc θA (θA + 2 * Real.pi) := ⟨by linarith [Real.pi_pos], le_rfl⟩
    simpa only [g0, h, ↓reduceDIte] using (Classical.choose_spec (hg0_ex _ h)).2.2.2.1 rfl
  have hg0_B : g0 θB = θB := by
    have h : θB ∈ Set.Icc θA (θA + 2 * Real.pi) := ⟨le_of_lt hθA_lt_θB, le_of_lt hθB_lt_end⟩
    simpa only [g0, h, ↓reduceDIte] using (Classical.choose_spec (hg0_ex _ h)).2.2.2.2.1 rfl
  have hg0_L_to_R : ∀ θ ∈ Set.Ioo θA θB, g0 θ ∈ Set.Ioo θB (θA + 2 * Real.pi) := fun θ hθ => by
    have h : θ ∈ Set.Icc θA (θA + 2 * Real.pi) := ⟨le_of_lt hθ.1, le_of_lt (lt_trans hθ.2 hθB_lt_end)⟩
    simp only [g0, h, ↓reduceDIte]; exact (Classical.choose_spec (hg0_ex θ h)).2.2.2.2.2.1 hθ
  have hg0_R_to_L : ∀ θ ∈ Set.Ioo θB (θA + 2 * Real.pi), g0 θ ∈ Set.Ioo θA θB := fun θ hθ => by
    have h : θ ∈ Set.Icc θA (θA + 2 * Real.pi) := ⟨le_of_lt (lt_trans hθA_lt_θB hθ.1), le_of_lt hθ.2⟩
    simp only [g0, h, ↓reduceDIte]; exact (Classical.choose_spec (hg0_ex θ h)).2.2.2.2.2.2 hθ
  have hg0_φ : ∀ θ ∈ Set.Icc θA (θA + 2 * Real.pi), φ (g0 θ) = φ θ := by
    intro θ hθ
    have hch := hg0_chord θ hθ (hγ_mem θ)
    have hsub : (chordInvolution Γ uDir ⟨γ θ, hγ_mem θ⟩).1 - γ θ ∈ uDir.submodule :=
      (chordInvolution_spec hΓ uDir _).1
    rw [hch, mem_tVec_submodule_iff, inner_sub_left] at hsub
    change ⟪γ (g0 θ), eVec α⟫ = ⟪γ θ, eVec α⟫
    linarith
  have hg0_anti : StrictAntiOn g0 (Set.Icc θA (θA + 2 * Real.pi)) := by
    intro x hx y hy hxy
    by_cases hxA : x = θA
    · rw [hxA, hg0_A]
      by_cases hyE : y = θA + 2 * Real.pi
      · rw [hyE, hg0_E]; linarith [Real.pi_pos]
      · by_cases hyB : y = θB
        · rw [hyB, hg0_B]; exact hθB_lt_end
        · rcases lt_or_gt_of_ne hyB with hyL | hyR
          · exact (hg0_L_to_R y ⟨by linarith [hxA, hxy], hyL⟩).2
          · exact lt_trans (hg0_R_to_L y ⟨hyR, lt_of_le_of_ne hy.2 hyE⟩).2 hθB_lt_end
    · by_cases hyE : y = θA + 2 * Real.pi
      · rw [hyE, hg0_E]
        by_cases hxB : x = θB
        · rw [hxB, hg0_B]; exact hθA_lt_θB
        · rcases lt_or_gt_of_ne hxB with hxL | hxR
          · exact lt_trans hθA_lt_θB (hg0_L_to_R x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxA), hxL⟩).1
          · exact (hg0_R_to_L x ⟨hxR, by linarith [hyE, hxy]⟩).1
      · have hx_gt_A : θA < x := lt_of_le_of_ne hx.1 (Ne.symm hxA)
        have hy_lt_E : y < θA + 2 * Real.pi := lt_of_le_of_ne hy.2 hyE
        by_cases hx_le_B : x ≤ θB
        · by_cases hy_le_B : y ≤ θB
          · -- Both in `(θA, θB]`: `g0 x, g0 y ∈ [θB, θA + 2π)`
            have hφ_lt : φ y < φ x := hφ_anti_left ⟨hx.1, hx_le_B⟩ ⟨hy.1, hy_le_B⟩ hxy
            rw [← hg0_φ x hx, ← hg0_φ y hy] at hφ_lt
            have hgx_R : g0 x ∈ Set.Icc θB (θA + 2 * Real.pi) := by
              have hx_lt_B : x < θB := lt_of_lt_of_le hxy hy_le_B
              exact Set.Ioo_subset_Icc_self (hg0_L_to_R x ⟨hx_gt_A, hx_lt_B⟩)
            have hgy_R : g0 y ∈ Set.Icc θB (θA + 2 * Real.pi) := by
              rcases eq_or_lt_of_le hy_le_B with rfl | hy_lt_B
              · rw [hg0_B]; exact ⟨le_rfl, le_of_lt hθB_lt_end⟩
              · exact Set.Ioo_subset_Icc_self (hg0_L_to_R y ⟨lt_trans hx_gt_A hxy, hy_lt_B⟩)
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hlt
            · rw [heq] at hφ_lt; exact lt_irrefl _ hφ_lt
            · linarith [hφ_mono_right hgx_R hgy_R hlt]
          · push Not at hy_le_B
            -- `x ∈ (θA, θB]`, `y ∈ (θB, θA + 2π)`: `g0 y < θB ≤ g0 x`
            have hgy_lt_B : g0 y < θB := (hg0_R_to_L y ⟨hy_le_B, hy_lt_E⟩).2
            have hgx_ge_B : θB ≤ g0 x := by
              rcases eq_or_lt_of_le hx_le_B with rfl | hx_lt_B
              · rw [hg0_B]
              · exact le_of_lt (hg0_L_to_R x ⟨hx_gt_A, hx_lt_B⟩).1
            linarith
        · push Not at hx_le_B
          -- Both in `(θB, θA + 2π)`: `g0 x, g0 y ∈ (θA, θB)`
          have hφ_lt : φ x < φ y :=
            hφ_mono_right ⟨le_of_lt hx_le_B, hx.2⟩ ⟨le_of_lt (lt_trans hx_le_B hxy), hy.2⟩ hxy
          rw [← hg0_φ x hx, ← hg0_φ y hy] at hφ_lt
          have hgx_L : g0 x ∈ Set.Icc θA θB :=
            Set.Ioo_subset_Icc_self (hg0_R_to_L x ⟨hx_le_B, lt_trans hxy hy_lt_E⟩)
          have hgy_L : g0 y ∈ Set.Icc θA θB :=
            Set.Ioo_subset_Icc_self (hg0_R_to_L y ⟨lt_trans hx_le_B hxy, hy_lt_E⟩)
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [heq] at hφ_lt; exact lt_irrefl _ hφ_lt
          · linarith [hφ_anti_left hgx_L hgy_L hlt]
  have hg0_inv : ∀ θ ∈ Set.Icc θA (θA + 2 * Real.pi), g0 (g0 θ) = θ := by
    intro θ hθ
    by_cases hA : θ = θA
    · rw [hA, hg0_A, hg0_E]
    · by_cases hE : θ = θA + 2 * Real.pi
      · rw [hE, hg0_E, hg0_A]
      · have hθ_Ioo : θ ∈ Set.Ioo θA (θA + 2 * Real.pi) :=
          ⟨lt_of_le_of_ne hθ.1 (Ne.symm hA), lt_of_le_of_ne hθ.2 hE⟩
        have h1 : g0 θ ∈ Set.Ioo θA (θA + 2 * Real.pi) :=
          ⟨by rw [← hg0_E]; exact hg0_anti (hg0_range θ hθ |> fun _ => hθ) ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ_Ioo.2,
           by rw [← hg0_A]; exact hg0_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ hθ hθ_Ioo.1⟩
        have h2 : g0 (g0 θ) ∈ Set.Ioo θA (θA + 2 * Real.pi) :=
          ⟨by rw [← hg0_E]; exact hg0_anti (Set.Ioo_subset_Icc_self h1) ⟨by linarith [Real.pi_pos], le_rfl⟩ h1.2,
           by rw [← hg0_A]; exact hg0_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ (Set.Ioo_subset_Icc_self h1) h1.1⟩
        have hγ_eq : γ (g0 (g0 θ)) = γ θ := by
          have hc1 := hg0_chord θ hθ (hγ_mem θ)
          have hc2 := hg0_chord (g0 θ) (Set.Ioo_subset_Icc_self h1) (hγ_mem (g0 θ))
          have hsub : (⟨γ (g0 θ), hγ_mem (g0 θ)⟩ : Γ) = chordInvolution Γ uDir ⟨γ θ, hγ_mem θ⟩ :=
            Subtype.ext hc1.symm
          rw [← hc2, hsub]
          exact congrArg Subtype.val (congrFun (chordInvolution_involutive hΓ uDir) ⟨γ θ, hγ_mem θ⟩)
        exact hinj_any θA (g0 (g0 θ)) θ ⟨le_of_lt h2.1, h2.2⟩ ⟨le_of_lt hθ_Ioo.1, hθ_Ioo.2⟩ hγ_eq
  -- Periodic extension to `g : ℝ → ℝ` with `g(θ + 2π) = g θ - 2π`
  let kOf : ℝ → ℤ := fun θ => ⌊(θ - θA) / (2 * Real.pi)⌋
  let rem : ℝ → ℝ := fun θ => θ - (kOf θ : ℝ) * (2 * Real.pi)
  let g : ℝ → ℝ := fun θ => g0 (rem θ) - (kOf θ : ℝ) * (2 * Real.pi)
  have hrem_mem : ∀ θ, rem θ ∈ Set.Ico θA (θA + 2 * Real.pi) := fun θ => by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((θ - θA) / (2 * Real.pi))) (le_of_lt Real.two_pi_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1
    have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((θ - θA) / (2 * Real.pi))) Real.two_pi_pos
    rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h2
    exact ⟨by dsimp [rem]; linarith, by dsimp [rem]; linarith⟩
  have hg_shift : ∀ θ, g (θ + 2 * Real.pi) = g θ - 2 * Real.pi := fun θ => by
    have hk : kOf (θ + 2 * Real.pi) = kOf θ + 1 := by
      have h1 : (θ + 2 * Real.pi - θA) / (2 * Real.pi) = (θ - θA) / (2 * Real.pi) + 1 := by
        field_simp [ne_of_gt Real.two_pi_pos]; ring
      change ⌊(θ + 2 * Real.pi - θA) / (2 * Real.pi)⌋ = ⌊(θ - θA) / (2 * Real.pi)⌋ + 1
      rw [h1, Int.floor_add_one]
    have hrem : rem (θ + 2 * Real.pi) = rem θ := by
      simp only [rem, hk]; push_cast; ring
    simp only [g, hk, hrem]; push_cast; ring
  have hg_on_Icc : ∀ θ ∈ Set.Icc θA (θA + 2 * Real.pi), g θ = g0 θ := fun θ hθ => by
    by_cases hlt : θ < θA + 2 * Real.pi
    · have hk0 : kOf θ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨div_nonneg (by linarith [hθ.1]) (le_of_lt Real.two_pi_pos),
         (div_lt_one Real.two_pi_pos).mpr (by linarith)⟩
      simp [g, rem, hk0]
    · have heq : θ = θA + 2 * Real.pi := le_antisymm hθ.2 (by linarith)
      rw [heq, hg_shift θA]
      have hk0 : kOf θA = 0 := Int.floor_eq_zero_iff.mpr ⟨by simp, by simp⟩
      have hga : g θA = g0 θA := by simp [g, rem, hk0]
      rw [hga, hg0_A, hg0_E]; ring
  have hg_anti : StrictAnti g := by
    intro x y hxy
    have hk_le : kOf x ≤ kOf y :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt Real.two_pi_pos))
    by_cases hkeq : kOf x = kOf y
    · have hrx_lt : rem x < rem y := by simp only [rem, hkeq]; linarith
      have := hg0_anti (Set.Ico_subset_Icc_self (hrem_mem x)) (Set.Ico_subset_Icc_self (hrem_mem y)) hrx_lt
      simp only [g, hkeq]; linarith
    · have hk_lt : kOf x + 1 ≤ kOf y := by omega
      have hrx_mem := hrem_mem x
      have hry_mem := hrem_mem y
      have hg0x_gt : θA < g0 (rem x) := by
        have hlt := hg0_anti (Set.Ico_subset_Icc_self hrx_mem)
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hrx_mem.2
        rwa [hg0_E] at hlt
      have hg0y_le : g0 (rem y) ≤ θA + 2 * Real.pi :=
        (hg0_range (rem y) (Set.Ico_subset_Icc_self hry_mem)).2
      have hk_real : (kOf x : ℝ) + 1 ≤ (kOf y : ℝ) := by exact_mod_cast hk_lt
      simp only [g]; nlinarith [Real.two_pi_pos]
  have hg_surj : Function.Surjective g := by
    intro z
    let m : ℤ := -⌊(z - θA) / (2 * Real.pi)⌋
    have hz_mem : z + (m : ℝ) * (2 * Real.pi) ∈ Set.Icc θA (θA + 2 * Real.pi) := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((z - θA) / (2 * Real.pi))) (le_of_lt Real.two_pi_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((z - θA) / (2 * Real.pi))) Real.two_pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h2
      simp only [m]; push_cast; constructor <;> linarith
    let θ0 := g0 (z + (m : ℝ) * (2 * Real.pi))
    have hθ0_mem : θ0 ∈ Set.Icc θA (θA + 2 * Real.pi) := hg0_range _ hz_mem
    refine ⟨θ0 + (m : ℝ) * (2 * Real.pi), ?_⟩
    have hshift_int : ∀ (k : ℤ) (t : ℝ), g (t + (k : ℝ) * (2 * Real.pi)) = g t - (k : ℝ) * (2 * Real.pi) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro t; simp
      | succ n ih =>
        intro t
        have h1 : t + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = (t + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast; ring
        rw [h1, hg_shift, ih]; push_cast; ring
      | pred n ih =>
        intro t
        have h1 := hg_shift (t + ((-n : ℤ) - 1 : ℤ) * (2 * Real.pi))
        have h2 : (t + ((-n : ℤ) - 1 : ℤ) * (2 * Real.pi)) + 2 * Real.pi = t + (-n : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h2, ih] at h1; push_cast at h1 ⊢; linarith
    rw [hshift_int m θ0, hg_on_Icc θ0 hθ0_mem, hg0_inv _ hz_mem]; ring
  have hg_cont : Continuous g := by
    have hmono_neg : StrictMono (fun θ => -g θ) := fun x y hxy => neg_lt_neg (hg_anti hxy)
    have hsurj_neg : Function.Surjective (fun θ => -g θ) := fun y => by
      rcases hg_surj (-y) with ⟨x, hx⟩; exact ⟨x, by dsimp only; rw [hx, neg_neg]⟩
    let he : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun θ => -g θ) hmono_neg hsurj_neg
    have hcont_neg : Continuous (fun θ => -g θ) := he.continuous
    have hcont_g : Continuous (fun θ => -(-g θ)) := hcont_neg.neg
    simpa only [neg_neg] using hcont_g
  have hg_chord : ∀ θ (hθ : γ θ ∈ Γ), (chordInvolution Γ uDir ⟨γ θ, hθ⟩).1 = γ (g θ) := by
    intro θ hθ
    have hr_mem : rem θ ∈ Set.Icc θA (θA + 2 * Real.pi) := Set.Ico_subset_Icc_self (hrem_mem θ)
    have hγ_rem : γ (rem θ) = γ θ := by
      have h1 := hper.int_mul (kOf θ) (rem θ)
      have h2 : rem θ + (kOf θ : ℝ) * (2 * Real.pi) = θ := by simp [rem]
      rw [h2] at h1; exact h1.symm
    have hγ_g : γ (g θ) = γ (g0 (rem θ)) := by
      have h1 := hper.int_mul (-kOf θ) (g0 (rem θ))
      have h2 : g0 (rem θ) + ((-kOf θ : ℤ) : ℝ) * (2 * Real.pi) = g θ := by simp [g]; ring
      rwa [h2] at h1
    have hsub_eq : (⟨γ θ, hθ⟩ : Γ) = ⟨γ (rem θ), hγ_mem (rem θ)⟩ := Subtype.ext hγ_rem.symm
    rw [hsub_eq, hg0_chord (rem θ) hr_mem (hγ_mem _), ← hγ_g]
  exact ⟨g, hg_cont, hg_anti, hg_shift, hg_chord⟩

/-- **Coverage C01 (Abstract & Section 1, pure `IsOval Γ`):** `f_u` is an involution fixing
exactly the two `u`-tangency points, and `F_{u,v}` is an orientation-preserving circle
homeomorphism for EVERY strictly convex closed curve (no smoothness hypothesis). -/
theorem claim_fu_involution_and_Fuv_homeo_oval {Γ : Set Plane} (hΓ : IsOval Γ) (u v : RP1) :
    (chordInvolution Γ u ∘ chordInvolution Γ u = id) ∧
    (∀ p : Γ, chordInvolution Γ u p = p ↔ IsTangencyPoint Γ u p.1) ∧
    (∃ A B : Plane, A ≠ B ∧ ∀ p : Plane, IsTangencyPoint Γ u p ↔ p = A ∨ p = B) ∧
    IsOrientationPreservingCircleHomeo Γ (chordMap Γ u v) := by
  refine ⟨chordInvolution_involutive hΓ u, chordInvolution_fix_iff hΓ u,
    exists_two_tangencyPoints hΓ u, ?_⟩
  let eu := chordInvolutionHomeo hΓ u
  let ev := chordInvolutionHomeo hΓ v
  let e : Γ ≃ₜ Γ := ev.trans eu
  have he_eq : (e : Γ → Γ) = chordMap Γ u v := rfl
  rcases exists_radial_param hΓ with ⟨γ, hper, hcont, hrange, hinj⟩
  rcases exists_chordInvolution_lift_of_param hΓ hper hcont hrange hinj u with
    ⟨gu, hgu_cont, hgu_anti, hgu_shift, hgu_eq⟩
  rcases exists_chordInvolution_lift_of_param hΓ hper hcont hrange hinj v with
    ⟨gv, hgv_cont, hgv_anti, hgv_shift, hgv_eq⟩
  refine ⟨e, he_eq, 2 * Real.pi, γ, gu ∘ gv,
    Real.two_pi_pos, hper, hcont, hrange, hinj,
    hgu_cont.comp hgv_cont, hgu_anti.comp hgv_anti, ?_, ?_⟩
  · intro θ
    change gu (gv (θ + 2 * Real.pi)) = gu (gv θ) + 2 * Real.pi
    rw [hgv_shift θ]
    have h := hgu_shift (gv θ - 2 * Real.pi)
    have h1 : gv θ - 2 * Real.pi + 2 * Real.pi = gv θ := by ring
    rw [h1] at h; linarith
  · intro θ hθ
    change (chordInvolution Γ u (chordInvolution Γ v ⟨γ θ, hθ⟩)).1 = γ (gu (gv θ))
    have hγ_mem : ∀ t, γ t ∈ Γ := fun t => hrange ▸ Set.mem_range_self t
    have hv_pt : chordInvolution Γ v ⟨γ θ, hθ⟩ = ⟨γ (gv θ), hγ_mem (gv θ)⟩ :=
      Subtype.ext (hgv_eq θ hθ)
    rw [hv_pt]
    exact hgu_eq (gv θ) (hγ_mem (gv θ))

/-! ## Section 3 Conjugate Direction Formula -/

/-- **Coverage C07 (Section 3):** The conjugate direction `v(u)` of `u = [t(θ₀)]` is parallel
to `m(θ₀) t(θ₀) + e(θ₀)`. -/
theorem claim_sec3_conjugate_direction_proved {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ) (hcomm : HasConjugateCommutativity Γ) (θ₀ : ℝ) :
    ∃ hne : shearFn Γ θ₀ • tVec θ₀ + eVec θ₀ ≠ 0,
      conjugateDirection Γ (Projectivization.mk ℝ (tVec θ₀) (tVec_ne_zero θ₀)) =
        Projectivization.mk ℝ (shearFn Γ θ₀ • tVec θ₀ + eVec θ₀) hne := by
  have hw_pos : 0 < widthFn Γ θ₀ := widthFn_pos hΓ.1 θ₀
  have hAB := (claim_sec3_sheared_graphs_proved hΓ hcomm θ₀).1
  have hAB2 := (claim_sec3_sheared_graphs_proved hΓ hcomm θ₀).2.1
  have hvec : shearFn Γ θ₀ • tVec θ₀ + eVec θ₀ = (2 / widthFn Γ θ₀) • symCurve Γ θ₀ := by
    have hsym : (2 : ℝ) • symCurve Γ θ₀ = deriv (widthFn Γ) θ₀ • tVec θ₀ + widthFn Γ θ₀ • eVec θ₀ :=
      hAB.symm.trans hAB2
    have hinv : (widthFn Γ θ₀)⁻¹ • ((2 : ℝ) • symCurve Γ θ₀) =
        (widthFn Γ θ₀)⁻¹ • (deriv (widthFn Γ) θ₀ • tVec θ₀ + widthFn Γ θ₀ • eVec θ₀) :=
      congrArg ((widthFn Γ θ₀)⁻¹ • ·) hsym
    rw [smul_smul, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hw_pos), one_smul] at hinv
    have hc1 : (widthFn Γ θ₀)⁻¹ * 2 = 2 / widthFn Γ θ₀ := by ring
    have hc2 : (widthFn Γ θ₀)⁻¹ * deriv (widthFn Γ) θ₀ = shearFn Γ θ₀ := by
      unfold shearFn; ring
    rw [hc1, hc2] at hinv
    exact hinv.symm
  have hne : shearFn Γ θ₀ • tVec θ₀ + eVec θ₀ ≠ 0 := by
    rw [hvec]
    exact smul_ne_zero (div_ne_zero (by norm_num) (ne_of_gt hw_pos)) (symCurve_ne_zero hΓ.1 θ₀)
  refine ⟨hne, ?_⟩
  rw [conjugateDirection_tVec_eq hΓ.1 θ₀, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (widthFn Γ θ₀ / 2) (div_ne_zero (ne_of_gt hw_pos) (by norm_num)), ?_⟩
  simp only [Units.smul_def, Units.val_mk0, hvec, smul_smul]
  have hc : widthFn Γ θ₀ / 2 * (2 / widthFn Γ θ₀) = 1 := by
    field_simp [ne_of_gt hw_pos]
  rw [hc, one_smul]

/-! ## Section 7 Intersecting-Line Fixed-Point Property -/

private lemma projLineThrough_eq_of_mem {P Q X : RP2} (_hPQ : P ≠ Q) (hXP : X ≠ P)
    (hX : X ∈ projLineThrough P Q) :
    projLineThrough P X = projLineThrough P Q := by
  have hsub_le : Submodule.span ℝ ({P.rep, X.rep} : Set Vec3) ≤
      Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3) := by
    rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact hX
  have hQ_mem : Q.rep ∈ Submodule.span ℝ ({P.rep, X.rep} : Set Vec3) := by
    rcases Submodule.mem_span_pair.mp hX with ⟨a, b, hab⟩
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_smul, add_zero] at hab
      have ha : a ≠ 0 := by
        intro ha0; rw [ha0, zero_smul] at hab; exact X.rep_nonzero hab.symm
      apply hXP
      rw [← X.mk_rep, ← P.mk_rep, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 a ha, by simpa [Units.smul_def] using hab⟩
    rw [Submodule.mem_span_pair]
    refine ⟨-a / b, b⁻¹, ?_⟩
    have h1 : b • Q.rep = X.rep - a • P.rep := by
      have : a • P.rep + b • Q.rep = X.rep := hab
      ext i; have hi := congrFun this i; simp at hi ⊢; linarith
    ext i
    have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    field_simp [hb] at hi ⊢
    linarith
  have hspan_eq : Submodule.span ℝ ({P.rep, X.rep} : Set Vec3) =
      Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3) := by
    apply le_antisymm hsub_le
    rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact hQ_mem
  ext R
  change R.rep ∈ Submodule.span ℝ ({P.rep, X.rep} : Set Vec3) ↔
    R.rep ∈ Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3)
  rw [hspan_eq]

private lemma projLineThrough_comm (P Q : RP2) : projLineThrough P Q = projLineThrough Q P := by
  ext R
  change R.rep ∈ Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3) ↔
    R.rep ∈ Submodule.span ℝ ({Q.rep, P.rep} : Set Vec3)
  rw [Set.pair_comm]

private lemma proj_oval_line_at_most_two {k : ℕ∞ω} {lam : Vec3 →ₗ[ℝ] ℝ} {γ : Set RP2}
    (hγ : IsProjectiveCkOval k lam γ) {P Q X Y Z : RP2} (hPQ : P ≠ Q)
    (hXγ : X ∈ γ) (hYγ : Y ∈ γ) (hZγ : Z ∈ γ)
    (hX : X ∈ projLineThrough P Q) (hY : Y ∈ projLineThrough P Q) (hZ : Z ∈ projLineThrough P Q) :
    X = Y ∨ X = Z ∨ Y = Z := by
  rcases hγ with ⟨_, _, T, Γ, _, hΓ, himg⟩
  have htoΓ : ∀ W ∈ γ, ∃ p ∈ Γ, projTransform T W = stdAffineEmbed p := fun W hW => by
    have : projTransform T W ∈ stdAffineEmbed '' Γ := by rw [← himg]; exact ⟨W, hW, rfl⟩
    rcases this with ⟨p, hp, hpeq⟩
    exact ⟨p, hp, hpeq.symm⟩
  rcases htoΓ X hXγ with ⟨x, hxΓ, hTx⟩
  rcases htoΓ Y hYγ with ⟨y, hyΓ, hTy⟩
  rcases htoΓ Z hZγ with ⟨z, hzΓ, hTz⟩
  by_cases hxy : x = y
  · left; exact projTransform_injective T (by rw [hTx, hTy, hxy])
  · by_cases hxz : x = z
    · right; left; exact projTransform_injective T (by rw [hTx, hTz, hxz])
    · by_cases hyz : y = z
      · right; right; exact projTransform_injective T (by rw [hTy, hTz, hyz])
      · exfalso
        -- `X ≠ Y`, so `projLineThrough P Q = projLineThrough X Y`, whence `Z ∈ projLineThrough X Y`
        have hXY_ne : X ≠ Y := fun h => hxy (stdAffineEmbed_injective (by rw [← hTx, ← hTy, h]))
        have hZ_on_XY : Z ∈ projLineThrough X Y := by
          have hline : projLineThrough X Y = projLineThrough P Q := by
            by_cases hXP : X = P
            · subst hXP
              exact projLineThrough_eq_of_mem hPQ hXY_ne.symm hY
            · have hXP_eq : projLineThrough X P = projLineThrough P Q := by
                rw [projLineThrough_comm]; exact projLineThrough_eq_of_mem hPQ hXP hX
              have hY_on_XP : Y ∈ projLineThrough X P := by rwa [hXP_eq]
              rw [← hXP_eq]
              exact projLineThrough_eq_of_mem hXP hXY_ne.symm hY_on_XP
          rwa [hline]
        have hTZ_on := (projTransform_preserves_projLineThrough T X Y Z).mpr hZ_on_XY
        rw [hTx, hTy, hTz] at hTZ_on
        have hiff := mem_projLineThrough_iff_span (P := stdAffineEmbed x) (Q := stdAffineEmbed y)
          (R := stdAffineEmbed z)
          (vP := ![x 0, x 1, 1]) (vQ := ![y 0, y 1, 1]) (vR := ![z 0, z 1, 1])
          (by intro h0; have := congrFun h0 2; simp at this)
          (by intro h0; have := congrFun h0 2; simp at this)
          (by intro h0; have := congrFun h0 2; simp at this)
          rfl rfl rfl
        rw [hiff, Submodule.mem_span_pair] at hTZ_on
        rcases hTZ_on with ⟨a, b, hab⟩
        have h2 : a * 1 + b * 1 = 1 := by simpa using congrFun hab 2
        have h0 : a * x 0 + b * y 0 = z 0 := by simpa using congrFun hab 0
        have h1 : a * x 1 + b * y 1 = z 1 := by simpa using congrFun hab 1
        let u : RP1 := Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
        have hy_sub : y - x ∈ u.submodule := by
          rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
        have hz_sub : z - x ∈ u.submodule := by
          rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
          have ha_eq : a = 1 - b := by linarith
          refine ⟨b, plane_ext_iff.mpr ⟨?_, ?_⟩⟩
          · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            rw [ha_eq] at h0; linarith
          · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            rw [ha_eq] at h1; linarith
        rcases oval_line_at_most_two hΓ.1 (u := u) hxΓ hyΓ hzΓ hy_sub hz_sub with h | h | h
        · exact hxy h
        · exact hxz h
        · exact hyz h

/-- **Coverage C14 (Section 7 Discussion):** If `P, Q ∉ γ` are distinct points whose projective
line `PQ` meets a projective oval `γ` at `X`, then `F_{P,Q} = σ_P ∘ σ_Q` fixes `X`. -/
theorem claim_sec7_intersecting_line_fixes_intersection_proved
    {k : ℕ∞ω} {lam : Vec3 →ₗ[ℝ] ℝ} {γ : Set RP2}
    (hγ : IsProjectiveCkOval k lam γ)
    {P Q : RP2} (hPQ : P ≠ Q) (hP : P ∉ γ) (hQ : Q ∉ γ)
    (X : γ) (hX : X.1 ∈ projLineThrough P Q) :
    projChordInvolution γ P (projChordInvolution γ Q X) = X := by
  have hXP : X.1 ≠ P := fun h => hP (h ▸ X.2)
  have hXQ : X.1 ≠ Q := fun h => hQ (h ▸ X.2)
  have hlinePX : projLineThrough P X.1 = projLineThrough P Q :=
    projLineThrough_eq_of_mem hPQ hXP hX
  have hlineQX : projLineThrough Q X.1 = projLineThrough P Q := by
    rw [projLineThrough_comm P Q] at hX ⊢
    exact projLineThrough_eq_of_mem hPQ.symm hXQ hX
  by_cases hex : ∃ Y ∈ γ, Y ≠ X.1 ∧ Y ∈ projLineThrough Q X.1
  · have hQX : projChordInvolution γ Q X = ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ := by
      unfold projChordInvolution
      simp only [hex, ↓reduceDIte]
    set Y := Classical.choose hex
    have hYγ : Y ∈ γ := (Classical.choose_spec hex).1
    have hYneX : Y ≠ X.1 := (Classical.choose_spec hex).2.1
    have hYline : Y ∈ projLineThrough P Q := hlineQX ▸ (Classical.choose_spec hex).2.2
    have hYP : Y ≠ P := fun h => hP (h ▸ hYγ)
    have hlinePY : projLineThrough P Y = projLineThrough P Q :=
      projLineThrough_eq_of_mem hPQ hYP hYline
    have hexP : ∃ Z ∈ γ, Z ≠ (⟨Y, hYγ⟩ : γ).1 ∧ Z ∈ projLineThrough P (⟨Y, hYγ⟩ : γ).1 :=
      ⟨X.1, X.2, hYneX.symm, hlinePY.symm ▸ hX⟩
    rw [hQX]
    unfold projChordInvolution
    rw [dite_eq_left hexP]
    set Z := Classical.choose hexP
    have hZγ : Z ∈ γ := (Classical.choose_spec hexP).1
    have hZneY : Z ≠ Y := (Classical.choose_spec hexP).2.1
    have hZline : Z ∈ projLineThrough P Q := hlinePY ▸ (Classical.choose_spec hexP).2.2
    apply Subtype.ext
    rcases proj_oval_line_at_most_two hγ hPQ X.2 hYγ hZγ hX hYline hZline with h | h | h
    · exact False.elim (hYneX h.symm)
    · exact h.symm
    · exact False.elim (hZneY h.symm)
  · have hQX : projChordInvolution γ Q X = X := by
      unfold projChordInvolution; simp only [hex, ↓reduceDIte]
    have hnotP : ¬ ∃ Y ∈ γ, Y ≠ X.1 ∧ Y ∈ projLineThrough P X.1 := by
      rwa [hlinePX, ← hlineQX]
    rw [hQX]
    unfold projChordInvolution
    simp only [hnotP, ↓reduceDIte]

/-! ## Non-Vacuity Witness for Corollary 1.3(a) -/

/-- **Non-vacuity witness for Corollary 1.3(a):** On the projective unit circle
`γ = stdAffineEmbed '' S¹` with `lam = LinearMap.proj 2` (line at infinity), `γ` is a `C^5`
projective oval whose projective pencil involutions along `ℓ = projLine lam` commute for
every conjugate pair `(P, Q)`. -/
theorem witness_unit_circle_cor_1_3_a_proved :
    let lam : Vec3 →ₗ[ℝ] ℝ := LinearMap.proj 2
    let γ : Set RP2 := stdAffineEmbed '' Metric.sphere (0 : Plane) 1
    IsProjectiveCkOval 5 lam γ ∧
    (∀ P : RP2, P ∈ projLine lam → ∃ Q : RP2, IsProjConjugatePoint γ (projLine lam) P Q) ∧
    (∀ P Q : RP2, P ∈ projLine lam → IsProjConjugatePoint γ (projLine lam) P Q →
      projChordInvolution γ P ∘ projChordInvolution γ Q =
        projChordInvolution γ Q ∘ projChordInvolution γ P) := by
  intro lam γ
  set S : Set Plane := Metric.sphere (0 : Plane) 1
  have hS5 : IsCkOval 5 S := witness_unit_circle_proved.2.1
  have hS1 : IsCkOval 1 S := ⟨hS5.1, hS5.2.map fun p =>
    ⟨p.L, p.hL, p.γ, p.periodic, p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩
  have hlam_ne : lam ≠ 0 := by
    intro h
    have h1 : lam ![0, 0, 1] = 0 := by rw [h]; rfl
    simp [lam] at h1
  have hdisj : Disjoint γ (projLine lam) := by
    rw [Set.disjoint_left]
    rintro X ⟨p, _, rfl⟩ hlam
    change (stdAffineEmbed p).rep 2 = 0 at hlam
    have hmk := (stdAffineEmbed p).mk_rep
    unfold stdAffineEmbed at hmk
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have h2 := congrFun hc 2
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one] at h2
    have hc0 : (c : ℝ) = 0 := h2.trans hlam
    exact c.ne_zero hc0
  have hprojOval : IsProjectiveCkOval 5 lam γ := by
    refine ⟨hlam_ne, hdisj, LinearEquiv.refl ℝ Vec3, S, fun v => Iff.rfl, hS5, ?_⟩
    have htr : projTransform (LinearEquiv.refl ℝ Vec3) = id := by
      ext X; conv_lhs => rw [← X.mk_rep]
      rw [projTransform_mk]; simp [X.mk_rep]
    simp only [htr, Set.image_id, γ, S]
  refine ⟨hprojOval, ?_⟩
  -- For any `P ∈ projLine lam`, write `P = dirToInfinity u`
  have hmem_inf : ∀ P ∈ projLine lam, ∃ u : RP1, P = dirToInfinity u := by
    intro P hP
    change P.rep 2 = 0 at hP
    have hne : mkPlane (P.rep 0) (P.rep 1) ≠ 0 := by
      intro h0
      apply P.rep_nonzero
      ext i; fin_cases i
      · exact congrArg (fun v : Plane => v 0) h0
      · exact congrArg (fun v : Plane => v 1) h0
      · exact hP
    let u : RP1 := Projectivization.mk ℝ (mkPlane (P.rep 0) (P.rep 1)) hne
    refine ⟨u, ?_⟩
    have hu := u.mk_rep
    rw [Projectivization.mk_eq_mk_iff] at hu
    rcases hu with ⟨c, hc⟩
    conv_lhs => rw [← P.mk_rep]
    unfold dirToInfinity
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨c⁻¹, ?_⟩
    ext i; fin_cases i
    · have h0 := congrArg (fun v : Plane => v 0) hc
      simp only [Units.smul_def, PiLp.smul_apply, smul_eq_mul, mkPlane] at h0
      simp only [Units.smul_def, Units.val_inv_eq_inv_val, Pi.smul_apply, smul_eq_mul]
      have hc0 : (c : ℝ) ≠ 0 := c.ne_zero
      have h0' : (c : ℝ) * P.rep 0 = u.rep 0 := by simpa using h0
      rw [← h0']; field_simp [hc0]; simp
    · have h1 := congrArg (fun v : Plane => v 1) hc
      simp only [Units.smul_def, PiLp.smul_apply, smul_eq_mul, mkPlane] at h1
      simp only [Units.smul_def, Units.val_inv_eq_inv_val, Pi.smul_apply, smul_eq_mul]
      have hc0 : (c : ℝ) ≠ 0 := c.ne_zero
      have h1' : (c : ℝ) * P.rep 1 = u.rep 1 := by simpa using h1
      rw [← h1']; field_simp [hc0]; simp
    · simp [hP]
  -- Transport `projChordInvolution γ (dirToInfinity w)` to `chordInvolution S w`
  let emb : S → γ := fun p => ⟨stdAffineEmbed p.1, ⟨p.1, p.2, rfl⟩⟩
  have hemb_surj : Function.Surjective emb := by
    rintro ⟨X, ⟨p, hp, rfl⟩⟩; exact ⟨⟨p, hp⟩, rfl⟩
  have hinv_eq : ∀ (w : RP1) (p : S),
      projChordInvolution γ (dirToInfinity w) (emb p) = emb (chordInvolution S w p) := by
    intro w p
    by_cases htang : IsTangencyPoint S w p.1
    · rw [(chordInvolution_fix_iff hS5.1 w p).mpr htang]
      unfold projChordInvolution
      split_ifs with h
      · rcases Classical.choose_spec h with ⟨⟨q, hqS, hqeq⟩, hne, hline⟩
        rw [← hqeq, stdAffineEmbed_mem_projLineThrough_dirToInfinity] at hline
        have hqp := htang.2 q hqS hline
        exact False.elim (hne (by rw [← hqeq, hqp]))
      · rfl
    · have hq_ne : chordInvolution S w p ≠ p :=
        fun h => htang ((chordInvolution_fix_iff hS5.1 w p).mp h)
      have hex : ∃ Y ∈ γ, Y ≠ (emb p).1 ∧ Y ∈ projLineThrough (dirToInfinity w) (emb p).1 := by
        refine ⟨(emb (chordInvolution S w p)).1, (emb (chordInvolution S w p)).2,
          fun h => hq_ne (Subtype.ext (stdAffineEmbed_injective h)), ?_⟩
        exact (stdAffineEmbed_mem_projLineThrough_dirToInfinity w p.1 _).mpr
          (chordInvolution_spec hS5.1 w p).1
      unfold projChordInvolution
      simp only [hex, ↓reduceDIte]
      rcases Classical.choose_spec hex with ⟨⟨q, hqS, hqeq⟩, hne, hline⟩
      rw [← hqeq, stdAffineEmbed_mem_projLineThrough_dirToInfinity] at hline
      have hq_ne_p : (⟨q, hqS⟩ : S) ≠ p := fun h => hne (by
        have hqp : q = p.1 := congrArg Subtype.val h
        rw [← hqeq, hqp])
      have hq_eq_ch := ((chordInvolution_spec hS5.1 w p).2.2 ⟨q, hqS⟩ hq_ne_p hline).symm
      apply Subtype.ext
      change Classical.choose hex = stdAffineEmbed (chordInvolution S w p).1
      rw [← hqeq, ← congrArg Subtype.val hq_eq_ch]
  -- Tangency correspondence on `γ = stdAffineEmbed '' S`
  have htang_iff : ∀ (w : RP1) (p : Plane),
      IsProjTangencyPoint γ (dirToInfinity w) (stdAffineEmbed p) ↔ IsTangencyPoint S w p := by
    intro w p; constructor
    · rintro ⟨⟨p', hp'S, hp'eq⟩, huniq⟩
      have hpp : p' = p := stdAffineEmbed_injective hp'eq
      subst hpp
      refine ⟨hp'S, fun q hqS hsub => ?_⟩
      have hline := (stdAffineEmbed_mem_projLineThrough_dirToInfinity w p' q).mpr hsub
      exact stdAffineEmbed_injective (huniq (stdAffineEmbed q) ⟨q, hqS, rfl⟩ hline)
    · rintro ⟨hpS, huniq⟩
      refine ⟨⟨p, hpS, rfl⟩, ?_⟩
      rintro Y ⟨q, hqS, rfl⟩ hline
      rw [stdAffineEmbed_mem_projLineThrough_dirToInfinity] at hline
      rw [huniq q hqS hline]
  constructor
  · -- Existence of a projective conjugate point `Q ∈ projLine lam` for every `P ∈ projLine lam`
    intro P hP_lam
    rcases hmem_inf P hP_lam with ⟨u, rfl⟩
    set v := conjugateDirection S u
    rcases conjugateDirection_spec hS5.1 u with ⟨A, B, hAB, hA, hB, hv_eq⟩
    refine ⟨dirToInfinity v, dirToInfinity_mem_lineAtInfinity v,
      stdAffineEmbed A, stdAffineEmbed B, fun h => hAB (stdAffineEmbed_injective h),
      (htang_iff u A).mpr hA, (htang_iff u B).mpr hB, ?_⟩
    have hiff := mem_projLineThrough_iff_span (P := stdAffineEmbed A) (Q := stdAffineEmbed B)
      (R := dirToInfinity v)
      (vP := ![A 0, A 1, 1]) (vQ := ![B 0, B 1, 1]) (vR := ![v.rep 0, v.rep 1, 0])
      (by intro h0; have := congrFun h0 2; simp at this)
      (by intro h0; have := congrFun h0 2; simp at this)
      (by
        intro h0; apply v.rep_nonzero; apply plane_ext_iff.mpr
        exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩)
      rfl rfl rfl
    rw [hiff, Submodule.mem_span_pair]
    have hv_rep : ∃ c : ℝ, v.rep = c • (A - B) := by
      have h := v.mk_rep.trans hv_eq
      rw [Projectivization.mk_eq_mk_iff] at h
      rcases h with ⟨c, hc⟩
      exact ⟨(c : ℝ), hc.symm⟩
    rcases hv_rep with ⟨c, hc⟩
    refine ⟨c, -c, ?_⟩
    ext i; fin_cases i
    · have h0 := congrArg (fun x : Plane => x 0) hc
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h0
      simp; linarith
    · have h1 := congrArg (fun x : Plane => x 1) hc
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h1
      simp; linarith
    · simp
  · intro P Q hP_lam hconj
    rcases hmem_inf P hP_lam with ⟨u, rfl⟩
    rcases hconj with ⟨hQ_lam, A', B', hA'B', hA'_t, hB'_t, hQ_on⟩
    rcases hmem_inf Q hQ_lam with ⟨v, rfl⟩
    rcases hA'_t.1 with ⟨A, hAS, rfl⟩
    rcases hB'_t.1 with ⟨B, hBS, rfl⟩
    have hAB : A ≠ B := fun h => hA'B' (by rw [h])
    have hA_t : IsTangencyPoint S u A := (htang_iff u A).mp hA'_t
    have hB_t : IsTangencyPoint S u B := (htang_iff u B).mp hB'_t
    -- Show `v = conjugateDirection S u`
    have hv_eq : v = conjugateDirection S u := by
      rw [← conjugateDirection_eq_iff hS5.1 u v]
      refine ⟨A, B, hAB, hA_t, hB_t, ?_⟩
      have hiff := mem_projLineThrough_iff_span (P := stdAffineEmbed A) (Q := stdAffineEmbed B)
        (R := dirToInfinity v)
        (vP := ![A 0, A 1, 1]) (vQ := ![B 0, B 1, 1]) (vR := ![v.rep 0, v.rep 1, 0])
        (by intro h0; have := congrFun h0 2; simp at this)
        (by intro h0; have := congrFun h0 2; simp at this)
        (by
          intro h0; apply v.rep_nonzero; apply plane_ext_iff.mpr
          exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩)
        rfl rfl rfl
      rw [hiff, Submodule.mem_span_pair] at hQ_on
      rcases hQ_on with ⟨a, b, hab⟩
      have h2 : a * 1 + b * 1 = 0 := by simpa using congrFun hab 2
      have hba : b = -a := by linarith
      have ha0 : a ≠ 0 := by
        intro ha; subst ha; simp only [neg_zero] at hba; subst hba
        apply v.rep_nonzero; apply plane_ext_iff.mpr
        exact ⟨by simpa using (congrFun hab 0).symm, by simpa using (congrFun hab 1).symm⟩
      rw [← v.mk_rep, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 a ha0, ?_⟩
      apply plane_ext_iff.mpr
      have h0 := congrFun hab 0
      have h1 := congrFun hab 1
      simp only [hba, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      simp only [Units.smul_def, Units.val_mk0, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      exact ⟨by linarith, by linarith⟩
    -- Deduce commutativity from `claim_ellipse_Fuv_rotation_proved` on the unit circle `S`
    have hRot := (claim_ellipse_Fuv_rotation_proved witness_unit_circle_proved.2.2).1
    have hComm : HasConjugateCommutativity S := fun w =>
      (claim_conjugate_2cycle_and_mutual_proved hS1 w).2.2.2.1
        (hRot w (conjugateDirection S w)).2
    have hcomm_uv : chordInvolution S u ∘ chordInvolution S v =
        chordInvolution S v ∘ chordInvolution S u := by
      rw [hv_eq]
      exact (claim_conjugate_2cycle_and_mutual_proved hS1 u).2.2.2.2.1.mp (hComm u)
    funext X
    rcases hemb_surj X with ⟨p, rfl⟩
    simp only [Function.comp_apply]
    rw [hinv_eq v p, hinv_eq u (chordInvolution S v p),
      hinv_eq u p, hinv_eq v (chordInvolution S u p)]
    have := congrFun hcomm_uv p
    simp only [Function.comp_apply] at this
    rw [this]

/-! ## Section 3 Lemma 3.1 Polynomial Relation -/

private lemma taylor5_littleO_zero {Y : ℝ → ℝ}
    (hY : ContDiffAt ℝ 5 Y 0) (hY0 : Y 0 = 0) (hY1 : deriv Y 0 = 0) :
    let a₂ := iteratedDeriv 2 Y 0 / 2
    let a₃ := iteratedDeriv 3 Y 0 / 6
    let a₄ := iteratedDeriv 4 Y 0 / 24
    let a₅ := iteratedDeriv 5 Y 0 / 120
    (fun x : ℝ => Y x - (a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5)) =o[nhds 0]
      fun x : ℝ => x ^ 5 := by
  intro a₂ a₃ a₄ a₅
  rcases hY.contDiffOn (m := 5) (by norm_num) (by simp) with ⟨U, hU, hcdU⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  have hIoo_sub : Set.Ioo (-ε) ε ⊆ U := fun x hx =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hx)
  have hcd : ContDiffOn ℝ 5 Y (Set.Ioo (-ε) ε) := hcdU.mono hIoo_sub
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hlo := taylor_isLittleO (convex_Ioo (-ε) ε) h0_mem hcd
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0_mem)] at hlo
  have hiter : ∀ k : ℕ, k ≤ 5 → iteratedDerivWithin k Y (Set.Ioo (-ε) ε) 0 = iteratedDeriv k Y 0 :=
    fun k hk => iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hY.of_le (by norm_cast)) h0_mem
  have hpoly : ∀ x : ℝ, taylorWithinEval Y 5 (Set.Ioo (-ε) ε) 0 x =
      a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 := fun x => by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hiter 0 (by omega), hiter 1 (by omega), hiter 2 (by omega),
      hiter 3 (by omega), hiter 4 (by omega), hiter 5 (by omega)]
    simp only [sub_zero, iteratedDeriv_zero, iteratedDeriv_one, hY0, hY1,
      Nat.factorial, Nat.cast_mul, smul_eq_mul, mul_zero, zero_add, pow_zero, pow_one]
    dsimp only [a₂, a₃, a₄, a₅]; ring
  simp_rw [hpoly, sub_zero] at hlo
  exact hlo

/-- **Coverage link for Lemma 3.1 printed polynomial relation:** under the hypotheses of Lemma 3.1,
`Y_B(X) = ℓ₁ Y_T(X) + ℓ₂ Y_T(X)² + o(X⁵)` with `ℓ₁ = b₂ / a₂` and `ℓ₂ = (b₄ - ℓ₁ a₄) / a₂²`. -/
theorem claim_lem_3_1_polynomial_relation_proved {Y_T Y_B : ℝ → ℝ}
    (hT : ContDiffAt ℝ 5 Y_T 0) (hB : ContDiffAt ℝ 5 Y_B 0)
    (hT0 : Y_T 0 = 0) (hT1 : deriv Y_T 0 = 0)
    (hB0 : Y_B 0 = 0) (hB1 : deriv Y_B 0 = 0)
    (ha2 : 0 < iteratedDeriv 2 Y_T 0 / 2)
    (hb2 : 0 < iteratedDeriv 2 Y_B 0 / 2)
    (hcomm : ∃ δ : ℝ, 0 < δ ∧ ∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ →
      Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) :
    let a₂ := iteratedDeriv 2 Y_T 0 / 2
    let a₄ := iteratedDeriv 4 Y_T 0 / 24
    let b₂ := iteratedDeriv 2 Y_B 0 / 2
    let b₄ := iteratedDeriv 4 Y_B 0 / 24
    let ℓ₁ := b₂ / a₂
    let ℓ₂ := (b₄ - ℓ₁ * a₄) / a₂ ^ 2
    (fun X : ℝ => Y_B X - (ℓ₁ * Y_T X + ℓ₂ * (Y_T X) ^ 2)) =o[nhds 0] fun X : ℝ => X ^ 5 := by
  intro a₂ a₄ b₂ b₄ ℓ₁ ℓ₂
  set a₃ := iteratedDeriv 3 Y_T 0 / 6
  set a₅ := iteratedDeriv 5 Y_T 0 / 120
  set b₃ := iteratedDeriv 3 Y_B 0 / 6
  set b₅ := iteratedDeriv 5 Y_B 0 / 120
  have h31 := lem_3_1_proved hT hB hT0 hT1 hB0 hB1 ha2 hb2 hcomm
  have h1 : b₃ / b₂ = a₃ / a₂ := h31.1
  have h2 : I5 a₂ a₃ a₄ a₅ = I5 b₂ b₃ b₄ b₅ := h31.2
  have ha2_ne : a₂ ≠ 0 := ne_of_gt ha2
  have hb2_ne : b₂ ≠ 0 := ne_of_gt hb2
  have hb3_eq : b₃ = ℓ₁ * a₃ := by
    have : b₃ = b₂ * (a₃ / a₂) := by field_simp [hb2_ne] at h1 ⊢; linarith
    rw [this]; dsimp only [ℓ₁]; ring
  have hb5_eq : b₅ = ℓ₁ * a₅ + 2 * ℓ₂ * a₂ * a₃ := by
    unfold I5 at h2
    dsimp only [ℓ₁, ℓ₂]
    have h1' : b₃ * a₂ = a₃ * b₂ := by field_simp [ha2_ne, hb2_ne] at h1; linarith
    have h2' : a₅ * a₂ * b₂ ^ 2 - 2 * a₃ * a₄ * b₂ ^ 2 =
        b₅ * b₂ * a₂ ^ 2 - 2 * b₃ * b₄ * a₂ ^ 2 := by
      field_simp [ha2_ne, hb2_ne] at h2; linarith
    have hkey : b₂ * (b₅ * a₂ ^ 2 - (b₂ * a₂ * a₅ + 2 * (a₂ * b₄ - b₂ * a₄) * a₃)) = 0 := by
      have h3 : 2 * b₃ * b₄ * a₂ ^ 2 = 2 * (a₃ * b₂) * b₄ * a₂ := by
        calc 2 * b₃ * b₄ * a₂ ^ 2 = 2 * (b₃ * a₂) * b₄ * a₂ := by ring
          _ = 2 * (a₃ * b₂) * b₄ * a₂ := by rw [h1']
      linarith [h2', h3]
    have hzero : b₅ * a₂ ^ 2 - (b₂ * a₂ * a₅ + 2 * (a₂ * b₄ - b₂ * a₄) * a₃) = 0 :=
      (mul_eq_zero.mp hkey).resolve_left hb2_ne
    field_simp [ha2_ne]
    linarith
  have hT_lo := taylor5_littleO_zero hT hT0 hT1
  have hB_lo := taylor5_littleO_zero hB hB0 hB1
  set rT : ℝ → ℝ := fun x => Y_T x - (a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5)
  set rB : ℝ → ℝ := fun x => Y_B x - (b₂ * x ^ 2 + b₃ * x ^ 3 + b₄ * x ^ 4 + b₅ * x ^ 5)
  have hrT : rT =o[nhds 0] fun x : ℝ => x ^ 5 := hT_lo
  have hrB : rB =o[nhds 0] fun x : ℝ => x ^ 5 := hB_lo
  have hYT_eq : ∀ x, Y_T x = a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 + rT x :=
    fun x => by simp [rT]
  have hYB_eq : ∀ x, Y_B x = b₂ * x ^ 2 + b₃ * x ^ 3 + b₄ * x ^ 4 + b₅ * x ^ 5 + rB x :=
    fun x => by simp [rB]
  -- Algebraic identity expressing `Y_B - (ℓ₁ Y_T + ℓ₂ Y_T²)` as `rB - ℓ₁ rT - ℓ₂ (x⁶ * P(x) + 2 x² Q(x) rT + rT²)`
  have hpow6 : ∀ k : ℕ, 6 ≤ k → (fun x : ℝ => x ^ k) =o[nhds 0] fun x : ℝ => x ^ 5 := fun k hk => by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h1 : Filter.Eventually (fun x : ℝ => |x| < min 1 c) (nhds (0 : ℝ)) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds
        (by show |(0 : ℝ)| < min 1 c; simp [hc])
    filter_upwards [h1] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hxc : |x| < c := lt_of_lt_of_le hx (min_le_right _ _)
    have hkm : |x| ^ k = |x| ^ 5 * |x| ^ (k - 5) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hkm]
    have hpow_le : |x| ^ (k - 5) ≤ |x| := by
      have hk1 : 1 ≤ k - 5 := by omega
      calc |x| ^ (k - 5) ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg x) (le_of_lt hx1) hk1
        _ = |x| := pow_one _
    have hmul : |x| ^ 5 * |x| ^ (k - 5) ≤ |x| ^ 5 * c :=
      mul_le_mul_of_nonneg_left (le_trans hpow_le (le_of_lt hxc)) (pow_nonneg (abs_nonneg x) 5)
    linarith
  have hbigO_poly : (fun x : ℝ => a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) =O[nhds 0]
      fun _ : ℝ => (1 : ℝ) := by
    have hcont : Continuous (fun x : ℝ => a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) := by
      fun_prop
    exact (hcont.norm.continuousAt (x := 0)).isBoundedUnder_le.isBigO_one ℝ
  have hbigO_rT : rT =O[nhds 0] fun _ : ℝ => (1 : ℝ) := by
    have hcont : ContinuousAt rT 0 := by
      dsimp only [rT]
      exact hT.continuousAt.sub (by fun_prop)
    exact hcont.norm.isBoundedUnder_le.isBigO_one ℝ
  have hrT_sq : (fun x : ℝ => rT x ^ 2) =o[nhds 0] fun x : ℝ => x ^ 5 := by
    have h := hbigO_rT.mul_isLittleO hrT
    simpa [sq] using h
  have hpoly_rT : (fun x : ℝ => (a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) * rT x) =o[nhds 0]
      fun x : ℝ => x ^ 5 := by
    have h := hbigO_poly.mul_isLittleO hrT
    simpa using h
  have hsq_rem : (fun x : ℝ =>
      (a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) ^ 2 -
        (a₂ ^ 2 * x ^ 4 + 2 * a₂ * a₃ * x ^ 5)) =o[nhds 0] fun x : ℝ => x ^ 5 := by
    have hident : (fun x : ℝ =>
        (a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) ^ 2 -
          (a₂ ^ 2 * x ^ 4 + 2 * a₂ * a₃ * x ^ 5)) =
        fun x : ℝ =>
          (a₃ ^ 2 + 2 * a₂ * a₄) * x ^ 6 +
          (2 * a₂ * a₅ + 2 * a₃ * a₄) * x ^ 7 +
          (a₄ ^ 2 + 2 * a₃ * a₅) * x ^ 8 +
          (2 * a₄ * a₅) * x ^ 9 +
          (a₅ ^ 2) * x ^ 10 := by
      funext x; ring
    rw [hident]
    exact (((((hpow6 6 (by omega)).const_mul_left _).add
      ((hpow6 7 (by omega)).const_mul_left _)).add
      ((hpow6 8 (by omega)).const_mul_left _)).add
      ((hpow6 9 (by omega)).const_mul_left _)).add
      ((hpow6 10 (by omega)).const_mul_left _)
  have hdecomp : (fun X : ℝ => Y_B X - (ℓ₁ * Y_T X + ℓ₂ * (Y_T X) ^ 2)) =
      fun x : ℝ =>
        rB x - ℓ₁ * rT x -
          ℓ₂ * ((a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) ^ 2 -
            (a₂ ^ 2 * x ^ 4 + 2 * a₂ * a₃ * x ^ 5)) -
          (2 * ℓ₂) * ((a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) * rT x) -
          ℓ₂ * (rT x ^ 2) := by
    funext x
    rw [hYT_eq x, hYB_eq x, hb3_eq, hb5_eq]
    have hb2_eq : b₂ = ℓ₁ * a₂ := by dsimp only [ℓ₁]; field_simp [ha2_ne]
    have hb4_eq : b₄ = ℓ₁ * a₄ + ℓ₂ * a₂ ^ 2 := by dsimp only [ℓ₂]; field_simp [ha2_ne]; ring
    rw [hb2_eq, hb4_eq]
    ring
  rw [hdecomp]
  exact (((hrB.sub (hrT.const_mul_left _)).sub (hsq_rem.const_mul_left _)).sub
    (hpoly_rT.const_mul_left _)).sub (hrT_sq.const_mul_left _)

end GKT.Proofs
