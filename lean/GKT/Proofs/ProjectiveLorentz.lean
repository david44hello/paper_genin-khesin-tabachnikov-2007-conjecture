/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Projective
public import GKT.Proofs.Lemma21

@[expose] public section

/-!
# Projective Pencil Involutions (Corollary 1.3(a)) and Lorentz Null Billiards (Corollary 1.3(b))

Proves:
- Coverage C05 (`claim_lorentz_billiard_helpers_proved`): flat Lorentzian null cone, absence of
  2-periodic orbits avoiding tangency points, and countability of tangency-hitting initial points.
- Corollary 1.3(a) (`cor_1_3_a_of_thm_1_1`): reduction of single-line projective pencil
  commutativity to Theorem 1.1 and projective-conic characterization of ellipses.
- Corollary 1.3(b) (`cor_1_3_b_of_thm_1_1`): reduction of 4-periodic Lorentz null billiards
  (for conjugate pairs) to Theorem 1.1 via density of the complement of a countable subset of `Γ`.
-/

open scoped ContDiff RealInnerProductSpace

namespace GKT.Proofs

/-! ## Section 1: Coverage C05 and Corollary 1.3(b) (Lorentz Null Billiards) -/

/-- Every step of `lorentzBilliardOrbit` is a bijection `Γ → Γ`. -/
lemma lorentzBilliardOrbit_bijective {Γ : Set Plane} (hΓ : IsOval Γ) (u v : RP1) (n : ℕ) :
    Function.Bijective (fun p₀ : Γ => lorentzBilliardOrbit Γ u v p₀ n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ k ih =>
    have hstep : (fun p₀ : Γ => lorentzBilliardOrbit Γ u v p₀ (k + 1)) =
        (if k % 2 = 0 then chordInvolution Γ v else chordInvolution Γ u) ∘
          (fun p₀ : Γ => lorentzBilliardOrbit Γ u v p₀ k) := by
      ext p₀; simp only [lorentzBilliardOrbit, Function.comp_apply]; split_ifs <;> rfl
    rw [hstep]
    split_ifs
    · exact (chordInvolutionHomeo hΓ v).bijective.comp ih
    · exact (chordInvolutionHomeo hΓ u).bijective.comp ih

/-- **Coverage C05 (Corollary 1.3(b) proof helpers):**
distinct `(u, v)` form the null cone of `α₁ ⊗ α₂ + α₂ ⊗ α₁`; no 2-periodic orbit avoiding
tangencies exists; the set of points whose orbit hits a `u`- or `v`-tangency point is countable. -/
theorem claim_lorentz_billiard_helpers_proved {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    (u v : RP1) (huv : u ≠ v) :
    (∃ α₁ α₂ : Plane →ₗ[ℝ] ℝ, α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      (∀ x : Plane, α₁ x = 0 ↔ x ∈ u.submodule) ∧
      (∀ x : Plane, α₂ x = 0 ↔ x ∈ v.submodule) ∧
      (∀ x : Plane, lorentzForm α₁ α₂ x x = 0 ↔ x ∈ u.submodule ∨ x ∈ v.submodule)) ∧
    (∀ p₀ : Γ, OrbitAvoidsTangencies Γ u v p₀ →
      lorentzBilliardOrbit Γ u v p₀ 2 ≠ p₀) ∧
    Set.Countable { p₀ : Γ | ¬ OrbitAvoidsTangencies Γ u v p₀ } := by
  rcases exists_angle_tVec u with ⟨θ₁, hu_eq⟩
  rcases exists_angle_tVec v with ⟨θ₂, hv_eq⟩
  let α₁ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪x, eVec θ₁⟫
      map_add' := fun x y => inner_add_left x y (eVec θ₁)
      map_smul' := fun c x => by simp [inner_smul_left] }
  let α₂ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪x, eVec θ₂⟫
      map_add' := fun x y => inner_add_left x y (eVec θ₂)
      map_smul' := fun c x => by simp [inner_smul_left] }
  have hα1_ne : α₁ ≠ 0 := by
    intro h0
    have h1 : α₁ (eVec θ₁) = 0 := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (eVec θ₁)) h0
    change ⟪eVec θ₁, eVec θ₁⟫ = 0 at h1
    rw [eVec_inner_self] at h1
    norm_num at h1
  have hα2_ne : α₂ ≠ 0 := by
    intro h0
    have h1 : α₂ (eVec θ₂) = 0 := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (eVec θ₂)) h0
    change ⟪eVec θ₂, eVec θ₂⟫ = 0 at h1
    rw [eVec_inner_self] at h1
    norm_num at h1
  have hα1_ker : ∀ x : Plane, α₁ x = 0 ↔ x ∈ u.submodule := fun x => by
    rw [hu_eq, mem_tVec_submodule_iff]; rfl
  have hα2_ker : ∀ x : Plane, α₂ x = 0 ↔ x ∈ v.submodule := fun x => by
    rw [hv_eq, mem_tVec_submodule_iff]; rfl
  refine ⟨⟨α₁, α₂, hα1_ne, hα2_ne, hα1_ker, hα2_ker, fun x => ?_⟩, ?_, ?_⟩
  · unfold lorentzForm
    have h2 : α₁ x * α₂ x + α₂ x * α₁ x = 2 * (α₁ x * α₂ x) := by ring
    rw [h2, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), mul_eq_zero, hα1_ker, hα2_ker]
  · intro p₀ havoid h2
    have h0_not_v : ¬ IsTangencyPoint Γ v p₀.1 := (havoid 0).2
    let p₁ := chordInvolution Γ v p₀
    have hp1_ne : p₁ ≠ p₀ := fun h => h0_not_v ((chordInvolution_fix_iff hΓ.1 v p₀).mp h)
    have h2_eq : lorentzBilliardOrbit Γ u v p₀ 2 = chordInvolution Γ u p₁ := by
      simp [lorentzBilliardOrbit, p₁]
    rw [h2_eq] at h2
    have hv_mem : p₁.1 - p₀.1 ∈ v.submodule := (chordInvolution_spec hΓ.1 v p₀).1
    have hu_mem : p₀.1 - p₁.1 ∈ u.submodule := by
      have h := (chordInvolution_spec hΓ.1 u p₁).1
      rwa [h2] at h
    have hu_mem' : p₁.1 - p₀.1 ∈ u.submodule := by
      have := u.submodule.neg_mem hu_mem
      rwa [neg_sub] at this
    have hdiff_ne : p₁.1 - p₀.1 ≠ 0 := sub_ne_zero.mpr (fun h => hp1_ne (Subtype.ext h))
    have hu_mk : u = Projectivization.mk ℝ (p₁.1 - p₀.1) hdiff_ne := by
      rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hu_mem'
      rcases hu_mem' with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := fun h0 => hdiff_ne (by rw [← hc, h0, zero_smul])
      rw [← u.mk_rep, Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 c hc_ne)⁻¹, ?_⟩
      simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [← hc, inv_smul_smul₀ hc_ne]
    have hv_mk : v = Projectivization.mk ℝ (p₁.1 - p₀.1) hdiff_ne := by
      rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hv_mem
      rcases hv_mem with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := fun h0 => hdiff_ne (by rw [← hc, h0, zero_smul])
      rw [← v.mk_rep, Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 c hc_ne)⁻¹, ?_⟩
      simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [← hc, inv_smul_smul₀ hc_ne]
    exact huv (hu_mk.trans hv_mk.symm)
  · -- Countability: union over `n : ℕ` of preimages of the 4-element set of tangency points
    rcases exists_two_tangencyPoints hΓ.1 u with ⟨Au, Bu, _, hTu⟩
    rcases exists_two_tangencyPoints hΓ.1 v with ⟨Av, Bv, _, hTv⟩
    let Tset : Set Γ := { p : Γ | IsTangencyPoint Γ u p.1 ∨ IsTangencyPoint Γ v p.1 }
    have hT_fin : Tset.Finite := by
      have hsub : Tset ⊆ Subtype.val ⁻¹' ({Au, Bu, Av, Bv} : Set Plane) := by
        intro p hp
        rcases hp with hpu | hpv
        · rcases (hTu p.1).mp hpu with h | h <;> simp [h]
        · rcases (hTv p.1).mp hpv with h | h <;> simp [h]
      exact (Set.Finite.preimage (Subtype.val_injective.injOn) (by simp)).subset hsub
    have hbad_eq : { p₀ : Γ | ¬ OrbitAvoidsTangencies Γ u v p₀ } =
        ⋃ n : ℕ, (fun p₀ : Γ => lorentzBilliardOrbit Γ u v p₀ n) ⁻¹' Tset := by
      ext p₀
      simp only [Set.mem_ofPred_eq, OrbitAvoidsTangencies, not_forall, not_and_or, not_not,
        Set.mem_iUnion, Set.mem_preimage, Tset]
    rw [hbad_eq]
    refine Set.countable_iUnion fun n => ?_
    exact (hT_fin.preimage ((lorentzBilliardOrbit_bijective hΓ.1 u v n).injective.injOn)).countable

/-- The complement of any countable subset of a `C¹` oval `Γ` is dense in `Γ`. -/
lemma dense_compl_countable_oval {Γ : Set Plane} (hΓ : IsCkOval 1 Γ)
    {B : Set Γ} (hB : B.Countable) : Dense (Bᶜ : Set Γ) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨p₀, hp₀U⟩
  have hp₀_range : p₀.1 ∈ Set.range (invGauss Γ) := by rw [invGauss_range hΓ.1]; exact p₀.2
  rcases hp₀_range with ⟨θ₀, hθ₀⟩
  let f : ℝ → Γ := fun θ => ⟨invGauss Γ θ, invGauss_mem hΓ.1 θ⟩
  have hf_cont : Continuous f := (continuous_invGauss hΓ.1).subtype_mk _
  have hfθ₀ : f θ₀ = p₀ := Subtype.ext hθ₀
  have hopen_pre : IsOpen (f ⁻¹' U) := hU.preimage hf_cont
  have hmem_pre : θ₀ ∈ f ⁻¹' U := by simp [hfθ₀, hp₀U]
  rcases Metric.isOpen_iff.mp hopen_pre θ₀ hmem_pre with ⟨ε, hε_pos, hball⟩
  let δ := min ε Real.pi
  have hδ_pos : 0 < δ := lt_min hε_pos Real.pi_pos
  have hIoo_sub : Set.Ioo (θ₀ - δ) (θ₀ + δ) ⊆ f ⁻¹' U := by
    intro θ hθ
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ_le : δ ≤ ε := min_le_left _ _
    constructor <;> linarith [hθ.1, hθ.2]
  have hf_inj : Set.InjOn f (Set.Ioo (θ₀ - δ) (θ₀ + δ)) := by
    intro θ₁ h1 θ₂ h2 heq
    have hinv_eq : invGauss Γ θ₁ = invGauss Γ θ₂ := congrArg Subtype.val heq
    have hmod : ∀ θ, ∃ θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ k : ℤ, θ = θ' + k * (2 * Real.pi) := by
      intro θ
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      refine ⟨θ - k * (2 * Real.pi), ⟨?_, ?_⟩, k, by ring⟩
      · have := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi)))
          (le_of_lt Real.two_pi_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
      · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) Real.two_pi_pos
        rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at this; linarith
    rcases hmod θ₁ with ⟨φ₁, hφ1, k₁, hk1⟩
    rcases hmod θ₂ with ⟨φ₂, hφ2, k₂, hk2⟩
    have hφ_eq : invGauss Γ φ₁ = invGauss Γ φ₂ := by
      have h1' := invGauss_periodic (Γ := Γ).int_mul k₁ φ₁
      have h2' := invGauss_periodic (Γ := Γ).int_mul k₂ φ₂
      rw [← hk1] at h1'; rw [← hk2] at h2'
      rw [← h1', ← h2', hinv_eq]
    have hφ : φ₁ = φ₂ := invGauss_injOn_Ico hΓ hφ1 hφ2 hφ_eq
    have hdiff : θ₁ - θ₂ = ((k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hk1, hk2, hφ]; push_cast; ring
    have hδ_le_pi : δ ≤ Real.pi := min_le_right _ _
    have habs : |θ₁ - θ₂| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      have habs_k : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast h1
      have : |θ₁ - θ₂| = |((k₁ - k₂ : ℤ) : ℝ)| * (2 * Real.pi) := by
        rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.two_pi_pos]
    rw [hk1, hk2, hφ, hk_eq]
  have hunc : ¬ (Set.Ioo (θ₀ - δ) (θ₀ + δ)).Countable := by
    intro hct
    have h0 : MeasureTheory.volume (Set.Ioo (θ₀ - δ) (θ₀ + δ)) = 0 :=
      hct.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo] at h0
    have hpos : (0 : ENNReal) < ENNReal.ofReal (θ₀ + δ - (θ₀ - δ)) :=
      ENNReal.ofReal_pos.mpr (by linarith)
    exact ne_of_gt hpos h0
  have hpreB_ct : (Set.Ioo (θ₀ - δ) (θ₀ + δ) ∩ f ⁻¹' B).Countable := by
    let S := Set.Ioo (θ₀ - δ) (θ₀ + δ) ∩ f ⁻¹' B
    have hsub : f '' S ⊆ B := by rintro _ ⟨_, ⟨_, h⟩, rfl⟩; exact h
    have himg_ct : (f '' S).Countable := hB.mono hsub
    have : Countable (f '' S) := himg_ct.to_subtype
    have hinj' : Function.Injective (fun x : S => (⟨f x.1, Set.mem_image_of_mem f x.2⟩ : f '' S)) := by
      intro x y hxy
      exact Subtype.ext (hf_inj x.2.1 y.2.1 (congrArg Subtype.val hxy))
    exact Set.countable_coe_iff.mp hinj'.countable
  have hdiff_ne : (Set.Ioo (θ₀ - δ) (θ₀ + δ) \ (Set.Ioo (θ₀ - δ) (θ₀ + δ) ∩ f ⁻¹' B)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hunc (hpreB_ct.mono hempty)
  rcases hdiff_ne with ⟨θ, hθ_Ioo, hθ_notB⟩
  refine ⟨f θ, hIoo_sub hθ_Ioo, fun hB_mem => hθ_notB ⟨hθ_Ioo, hB_mem⟩⟩

/-- **Corollary 1.3(b) (Lorentz null billiards),** given Theorem 1.1. -/
theorem cor_1_3_b_of_thm_1_1
    (hThm11 : ∀ {Γ : Set Plane}, IsCkOval 5 Γ → HasConjugateCommutativity Γ → IsEllipse Γ)
    {Γ : Set Plane}
    (hΓ : IsCkOval 5 Γ)
    (h4 : ∀ (u : RP1) (p₀ : Γ),
      OrbitAvoidsTangencies Γ u (conjugateDirection Γ u) p₀ →
      lorentzBilliardOrbit Γ u (conjugateDirection Γ u) p₀ 4 = p₀) :
    IsEllipse Γ := by
  apply hThm11 hΓ
  intro u
  set v := conjugateDirection Γ u
  have hΓ1 : IsCkOval 1 Γ := ⟨hΓ.1, hΓ.2.map fun p =>
    ⟨p.L, p.hL, p.γ, p.periodic, p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩
  have hB_ct : Set.Countable { p₀ : Γ | ¬ OrbitAvoidsTangencies Γ u v p₀ } :=
    (claim_lorentz_billiard_helpers_proved hΓ1 u v (conjugateDirection_ne hΓ.1 u).symm).2.2
  have hdense : Dense ({ p₀ : Γ | ¬ OrbitAvoidsTangencies Γ u v p₀ }ᶜ) :=
    dense_compl_countable_oval hΓ1 hB_ct
  have hcont_F : Continuous (chordMap Γ u v ∘ chordMap Γ u v) := by
    have h1 : Continuous (chordMap Γ u v) :=
      (continuous_chordInvolution hΓ.1 u).comp (continuous_chordInvolution hΓ.1 v)
    exact h1.comp h1
  have heq_on : ∀ p₀ ∈ ({ p₀ : Γ | ¬ OrbitAvoidsTangencies Γ u v p₀ }ᶜ : Set Γ),
      (chordMap Γ u v ∘ chordMap Γ u v) p₀ = id p₀ := by
    intro p₀ hp₀
    have hav : OrbitAvoidsTangencies Γ u v p₀ := not_not.mp hp₀
    have hstep4 : lorentzBilliardOrbit Γ u v p₀ 4 = (chordMap Γ u v ∘ chordMap Γ u v) p₀ := by
      simp [lorentzBilliardOrbit, chordMap, Function.comp_apply]
    rw [← hstep4]
    exact h4 u p₀ hav
  exact funext fun p =>
    congrFun (Continuous.ext_on hdense hcont_F continuous_id heq_on) p

/-! ## Section 2: Corollary 1.3(a) (Projective Pencil Involutions) -/

/-- Embedding of a planar direction `u ∈ ℝℙ¹` as a point `[u₀ : u₁ : 0]` on `lineAtInfinity`. -/
noncomputable def dirToInfinity (u : RP1) : RP2 :=
  Projectivization.mk ℝ ![u.rep 0, u.rep 1, 0] (by
    intro h0
    apply u.rep_nonzero
    apply plane_ext_iff.mpr
    have h00 : (![u.rep 0, u.rep 1, 0] : Vec3) 0 = 0 := congrFun h0 0
    have h01 : (![u.rep 0, u.rep 1, 0] : Vec3) 1 = 0 := congrFun h0 1
    simpa using And.intro h00 h01)

lemma dirToInfinity_mem_lineAtInfinity (u : RP1) : dirToInfinity u ∈ lineAtInfinity := by
  change (dirToInfinity u).rep 2 = 0
  have h := (dirToInfinity u).mk_rep
  unfold dirToInfinity at h
  rw [Projectivization.mk_eq_mk_iff] at h
  rcases h with ⟨c, hc⟩
  have h2 := congrFun hc 2
  have h0 : (c : ℝ) * 0 = (dirToInfinity u).rep 2 := by
    simpa [dirToInfinity, Units.smul_def] using h2
  linarith

lemma stdAffineEmbed_injective : Function.Injective stdAffineEmbed := by
  intro p q hpq
  unfold stdAffineEmbed at hpq
  rw [Projectivization.mk_eq_mk_iff] at hpq
  rcases hpq with ⟨c, hc⟩
  have h2 : (c : ℝ) * 1 = 1 := by
    have := congrFun hc 2; simpa [Units.smul_def] using this
  have hc1 : (c : ℝ) = 1 := by linarith
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hc1, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact plane_ext_iff.mpr ⟨h0.symm, h1.symm⟩

lemma mem_projLineThrough_iff_span {P Q R : RP2} {vP vQ vR : Vec3}
    (hvP : vP ≠ 0) (hvQ : vQ ≠ 0) (hvR : vR ≠ 0)
    (hP : P = Projectivization.mk ℝ vP hvP)
    (hQ : Q = Projectivization.mk ℝ vQ hvQ)
    (hR : R = Projectivization.mk ℝ vR hvR) :
    R ∈ projLineThrough P Q ↔ vR ∈ Submodule.span ℝ ({vP, vQ} : Set Vec3) := by
  have hsmul : ∀ (X : RP2) (v : Vec3) (hv : v ≠ 0),
      X = Projectivization.mk ℝ v hv → ∃ c : ℝˣ, X.rep = (c : ℝ) • v := by
    intro X v hv hX
    have h : Projectivization.mk ℝ X.rep X.rep_nonzero = Projectivization.mk ℝ v hv :=
      X.mk_rep.trans hX
    rw [Projectivization.mk_eq_mk_iff] at h
    rcases h with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  rcases hsmul P vP hvP hP with ⟨cP, hcP⟩
  rcases hsmul Q vQ hvQ hQ with ⟨cQ, hcQ⟩
  rcases hsmul R vR hvR hR with ⟨cR, hcR⟩
  have hspan_eq : Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3) =
      Submodule.span ℝ ({vP, vQ} : Set Vec3) := by
    rw [hcP, hcQ]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (hx | hx)
      · rw [hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro x (hx | hx)
      · rw [hx]
        have : vP = (cP⁻¹ : ℝ) • ((cP : ℝ) • vP) := by rw [smul_smul, inv_mul_cancel₀ cP.ne_zero, one_smul]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [hx]
        have : vQ = (cQ⁻¹ : ℝ) • ((cQ : ℝ) • vQ) := by rw [smul_smul, inv_mul_cancel₀ cQ.ne_zero, one_smul]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  change R.rep ∈ Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3) ↔ _
  rw [hspan_eq, hcR]
  constructor
  · intro h
    have : vR = (cR⁻¹ : ℝ) • ((cR : ℝ) • vR) := by rw [smul_smul, inv_mul_cancel₀ cR.ne_zero, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ h
  · intro h; exact Submodule.smul_mem _ _ h

lemma stdAffineEmbed_mem_projLineThrough_dirToInfinity (u : RP1) (p q : Plane) :
    stdAffineEmbed q ∈ projLineThrough (dirToInfinity u) (stdAffineEmbed p) ↔
      q - p ∈ u.submodule := by
  have hiff := mem_projLineThrough_iff_span (P := dirToInfinity u) (Q := stdAffineEmbed p)
    (R := stdAffineEmbed q)
    (vP := ![u.rep 0, u.rep 1, 0]) (vQ := ![p 0, p 1, 1]) (vR := ![q 0, q 1, 1])
    (by
      intro h0; apply u.rep_nonzero; apply plane_ext_iff.mpr
      exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩)
    (by intro h0; have := congrFun h0 2; simp at this)
    (by intro h0; have := congrFun h0 2; simp at this)
    rfl rfl rfl
  rw [hiff, Submodule.mem_span_pair, Projectivization.submodule_eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, b, hab⟩
    have h2 : a * 0 + b * 1 = 1 := by simpa using congrFun hab 2
    have hb : b = 1 := by linarith
    have h0 : a * u.rep 0 + p 0 = q 0 := by simpa [hb] using congrFun hab 0
    have h1 : a * u.rep 1 + p 1 = q 1 := by simpa [hb] using congrFun hab 1
    refine ⟨a, plane_ext_iff.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, 1, ?_⟩
    ext i
    fin_cases i
    · have h0 := congrArg (fun v : Plane => v 0) ha
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h0
      simp; linarith
    · have h1 := congrArg (fun v : Plane => v 1) ha
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h1
      simp; linarith
    · simp

lemma projTransform_mk (T : Vec3 ≃ₗ[ℝ] Vec3) (v : Vec3) (hv : v ≠ 0) :
    projTransform T (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (T v) (fun h => hv (T.injective (h.trans (map_zero T).symm))) := by
  unfold projTransform
  exact Projectivization.map_mk T.toLinearMap T.injective v hv

lemma projTransform_preserves_projLineThrough (T : Vec3 ≃ₗ[ℝ] Vec3) (P Q R : RP2) :
    projTransform T R ∈ projLineThrough (projTransform T P) (projTransform T Q) ↔
      R ∈ projLineThrough P Q := by
  have hP : projTransform T P = Projectivization.mk ℝ (T P.rep)
      (fun h => P.rep_nonzero (T.injective (h.trans (map_zero T).symm))) := by
    conv_lhs => rw [← P.mk_rep]
    exact projTransform_mk T P.rep P.rep_nonzero
  have hQ : projTransform T Q = Projectivization.mk ℝ (T Q.rep)
      (fun h => Q.rep_nonzero (T.injective (h.trans (map_zero T).symm))) := by
    conv_lhs => rw [← Q.mk_rep]
    exact projTransform_mk T Q.rep Q.rep_nonzero
  have hR : projTransform T R = Projectivization.mk ℝ (T R.rep)
      (fun h => R.rep_nonzero (T.injective (h.trans (map_zero T).symm))) := by
    conv_lhs => rw [← R.mk_rep]
    exact projTransform_mk T R.rep R.rep_nonzero
  rw [mem_projLineThrough_iff_span _ _ _ hP hQ hR, Submodule.mem_span_pair]
  change (∃ a b : ℝ, a • T P.rep + b • T Q.rep = T R.rep) ↔
    R.rep ∈ Submodule.span ℝ ({P.rep, Q.rep} : Set Vec3)
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, T.injective ?_⟩
    rw [map_add, map_smul, map_smul]; exact hab
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, by rw [← map_smul, ← map_smul, ← map_add, hab]⟩

lemma projTransform_symm_comp (T : Vec3 ≃ₗ[ℝ] Vec3) (P : RP2) :
    projTransform T (projTransform T.symm P) = P := by
  conv_lhs => rw [← P.mk_rep]
  rw [projTransform_mk T.symm, projTransform_mk T]
  simp only [LinearEquiv.apply_symm_apply, P.mk_rep]

lemma projTransform_comp_symm (T : Vec3 ≃ₗ[ℝ] Vec3) (P : RP2) :
    projTransform T.symm (projTransform T P) = P := by
  conv_lhs => rw [← P.mk_rep]
  rw [projTransform_mk T, projTransform_mk T.symm]
  simp only [LinearEquiv.symm_apply_apply, P.mk_rep]

lemma projTransform_injective (T : Vec3 ≃ₗ[ℝ] Vec3) : Function.Injective (projTransform T) := by
  intro P Q h
  have := congrArg (projTransform T.symm) h
  rwa [projTransform_comp_symm, projTransform_comp_symm] at this

/-- An ellipse `Γ ⊂ ℝ²` maps under `projTransform T.symm ∘ stdAffineEmbed` to a non-degenerate
projective conic in `ℝℙ²`. -/
lemma isProjectiveConic_of_isEllipse {lam : Vec3 →ₗ[ℝ] ℝ} {γ : Set RP2}
    {T : Vec3 ≃ₗ[ℝ] Vec3} {Γ : Set Plane}
    (hdisj : Disjoint γ (projLine lam))
    (hlamT : ∀ v : Vec3, lam v = 0 ↔ T v 2 = 0)
    (himg : projTransform T '' γ = stdAffineEmbed '' Γ)
    (hell : IsEllipse Γ) :
    IsProjectiveConic γ := by
  rcases hell with ⟨E, hE⟩
  let Einv : Plane ≃ᵃ[ℝ] Plane := E.symm
  let L : Plane →ₗ[ℝ] Plane := Einv.linear.toLinearMap
  let c : Plane := Einv 0
  have hEinv_eq : ∀ p : Plane, Einv p = L p + c := fun p => by
    have h1 := Einv.map_vadd (0 : Plane) p
    simp only [vadd_eq_add, add_zero] at h1
    exact h1
  -- Build homogeneous linear equivalence `S : Vec3 ≃ₗ[ℝ] Vec3` representing `Einv`
  let Slin : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := fun v => ![L (mkPlane (v 0) (v 1)) 0 + v 2 * c 0,
                          L (mkPlane (v 0) (v 1)) 1 + v 2 * c 1,
                          v 2]
      map_add' := fun u v => by
        ext i
        have hmk : mkPlane (u 0 + v 0) (u 1 + v 1) = mkPlane (u 0) (u 1) + mkPlane (v 0) (v 1) := by
          apply plane_ext_iff.mpr; simp [mkPlane]
        fin_cases i
        · simp [hmk, map_add]; ring
        · simp [hmk, map_add]; ring
        · simp
      map_smul' := fun r v => by
        ext i
        have hmk : mkPlane (r * v 0) (r * v 1) = r • mkPlane (v 0) (v 1) := by
          apply plane_ext_iff.mpr; simp [mkPlane]
        fin_cases i
        · simp [hmk, map_smul]; ring
        · simp [hmk, map_smul]; ring
        · simp }
  let Sinv_lin : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := fun w => ![E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 0,
                          E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 1,
                          w 2]
      map_add' := fun u v => by
        ext i
        have hmk : mkPlane (u 0 + v 0 - (u 2 + v 2) * c 0) (u 1 + v 1 - (u 2 + v 2) * c 1) =
            mkPlane (u 0 - u 2 * c 0) (u 1 - u 2 * c 1) +
              mkPlane (v 0 - v 2 * c 0) (v 1 - v 2 * c 1) := by
          apply plane_ext_iff.mpr; simp [mkPlane]; constructor <;> ring
        fin_cases i
        · simp [hmk, map_add]
        · simp [hmk, map_add]
        · simp
      map_smul' := fun r v => by
        ext i
        have hmk : mkPlane (r * v 0 - r * v 2 * c 0) (r * v 1 - r * v 2 * c 1) =
            r • mkPlane (v 0 - v 2 * c 0) (v 1 - v 2 * c 1) := by
          apply plane_ext_iff.mpr; simp [mkPlane]; constructor <;> ring
        fin_cases i
        · simp [hmk, map_smul]
        · simp [hmk, map_smul]
        · simp }
  have hS_right : Slin.comp Sinv_lin = LinearMap.id := by
    apply LinearMap.ext; intro w; ext i
    have hEL : L (E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1))) =
        mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1) := by
      change E.symm.linear (E.linear _) = _
      exact E.linear.symm_apply_apply _
    have hmk_eq : mkPlane (E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 0)
        (E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 1) =
        E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) := by
      apply plane_ext_iff.mpr; simp [mkPlane]
    fin_cases i
    · change (L (mkPlane (E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 0)
        (E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 1))) 0 + w 2 * c 0 = w 0
      rw [hmk_eq, hEL]; simp [mkPlane]
    · change (L (mkPlane (E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 0)
        (E.linear (mkPlane (w 0 - w 2 * c 0) (w 1 - w 2 * c 1)) 1))) 1 + w 2 * c 1 = w 1
      rw [hmk_eq, hEL]; simp [mkPlane]
    · change w 2 = w 2; rfl
  have hS_left : Sinv_lin.comp Slin = LinearMap.id := by
    apply LinearMap.ext; intro v; ext i
    have hsub : mkPlane (L (mkPlane (v 0) (v 1)) 0 + v 2 * c 0 - v 2 * c 0)
        (L (mkPlane (v 0) (v 1)) 1 + v 2 * c 1 - v 2 * c 1) = L (mkPlane (v 0) (v 1)) := by
      apply plane_ext_iff.mpr; simp [mkPlane]
    have hLE : E.linear (L (mkPlane (v 0) (v 1))) = mkPlane (v 0) (v 1) := by
      change E.linear (E.symm.linear _) = _
      exact E.linear.apply_symm_apply _
    fin_cases i
    · change (E.linear (mkPlane (L (mkPlane (v 0) (v 1)) 0 + v 2 * c 0 - v 2 * c 0)
        (L (mkPlane (v 0) (v 1)) 1 + v 2 * c 1 - v 2 * c 1))) 0 = v 0
      rw [hsub, hLE]; simp [mkPlane]
    · change (E.linear (mkPlane (L (mkPlane (v 0) (v 1)) 0 + v 2 * c 0 - v 2 * c 0)
        (L (mkPlane (v 0) (v 1)) 1 + v 2 * c 1 - v 2 * c 1))) 1 = v 1
      rw [hsub, hLE]; simp [mkPlane]
    · change v 2 = v 2; rfl
  let S : Vec3 ≃ₗ[ℝ] Vec3 := LinearEquiv.ofLinearMap Slin Sinv_lin hS_right hS_left
  let ST : Vec3 ≃ₗ[ℝ] Vec3 := T.trans S
  let A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' ST.toLinearMap
  let Q0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  let M : Matrix (Fin 3) (Fin 3) ℝ := A.transpose * Q0 * A
  have hQ0_symm : Q0.IsSymm := Matrix.isSymm_diagonal _
  have hM_symm : M.IsSymm := by
    unfold M Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ0_symm.eq,
      Matrix.mul_assoc]
  have hA_det : A.det ≠ 0 := by
    have hmul : A * LinearMap.toMatrix' ST.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : ST.toLinearMap.comp ST.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [hcomp, LinearMap.toMatrix'_id]
    have hdet1 : A.det * (LinearMap.toMatrix' ST.symm.toLinearMap).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet1
  have hQ0_det : Q0.det ≠ 0 := by
    simp [Q0, Matrix.det_diagonal, Fin.prod_univ_three]
  have hM_det : M.det ≠ 0 := by
    simp only [M, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hA_det hQ0_det) hA_det
  refine ⟨M, hM_symm, hM_det, fun P => ?_⟩
  have hAv : A.mulVec P.rep = ST P.rep := by
    simp [A]
  have hquad : dotProduct P.rep (M.mulVec P.rep) =
      (ST P.rep 0) ^ 2 + (ST P.rep 1) ^ 2 - (ST P.rep 2) ^ 2 := by
    have h1 : M.mulVec P.rep = A.transpose.mulVec (Q0.mulVec (A.mulVec P.rep)) := by
      dsimp only [M]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hAv]
    simp [Q0, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    ring
  rw [hquad]
  have hST2 : ST P.rep 2 = T P.rep 2 := rfl
  by_cases hz : T P.rep 2 = 0
  · -- `P ∈ projLine lam`, so `P ∉ γ` and quadratic form is strictly positive
    have hP_lam : P ∈ projLine lam := (hlamT P.rep).mpr hz
    have hP_not_γ : P ∉ γ := Set.disjoint_right.mp hdisj hP_lam
    have hST_ne : ST P.rep ≠ 0 := fun h0 => P.rep_nonzero (ST.injective (h0.trans (map_zero ST).symm))
    have hpos : 0 < (ST P.rep 0) ^ 2 + (ST P.rep 1) ^ 2 - (ST P.rep 2) ^ 2 := by
      rw [hST2, hz]; ring_nf
      by_contra hle; push Not at hle
      have h0 : ST P.rep 0 = 0 := by nlinarith [sq_nonneg (ST P.rep 0), sq_nonneg (ST P.rep 1)]
      have h1 : ST P.rep 1 = 0 := by nlinarith [sq_nonneg (ST P.rep 0), sq_nonneg (ST P.rep 1)]
      apply hST_ne
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact hz
    exact iff_of_false hP_not_γ (ne_of_gt hpos)
  · -- `z := T P.rep 2 ≠ 0`, so `projTransform T P = stdAffineEmbed p`
    set z := T P.rep 2
    let p : Plane := mkPlane (T P.rep 0 / z) (T P.rep 1 / z)
    have hTp : projTransform T P = stdAffineEmbed p := by
      conv_lhs => rw [← P.mk_rep]
      simp only [projTransform, Projectivization.map_mk, stdAffineEmbed]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 z hz, ?_⟩
      ext i; fin_cases i
      · simp [Units.smul_def, p, mkPlane, mul_div_cancel₀ _ hz]
      · simp [Units.smul_def, p, mkPlane, mul_div_cancel₀ _ hz]
      · simp [Units.smul_def, z]
    have hP_mem_iff : P ∈ γ ↔ p ∈ Γ := by
      constructor
      · intro hP
        have hmem : projTransform T P ∈ stdAffineEmbed '' Γ := by
          rw [← himg]; exact ⟨P, hP, rfl⟩
        rcases hmem with ⟨q, hq, hq_eq⟩
        rw [hTp] at hq_eq
        rwa [stdAffineEmbed_injective hq_eq] at hq
      · intro hp
        have hmem : stdAffineEmbed p ∈ projTransform T '' γ := by
          rw [himg]; exact ⟨p, hp, rfl⟩
        rcases hmem with ⟨Q, hQ, hQ_eq⟩
        rw [← hTp] at hQ_eq
        rwa [← projTransform_injective T hQ_eq]
    have hp_Γ_iff : p ∈ Γ ↔ (Einv p 0) ^ 2 + (Einv p 1) ^ 2 = 1 := by
      rw [hE]
      constructor
      · rintro ⟨q, hq, hEq⟩
        have hq' : Einv p = q := by rw [← hEq]; exact E.symm_apply_apply q
        rw [hq']
        have hnorm : ‖q‖ = 1 := by simpa [Metric.mem_sphere] using hq
        have hsq := norm_sq_plane q
        rw [hnorm] at hsq; linarith
      · intro hsq
        refine ⟨Einv p, ?_, E.apply_symm_apply p⟩
        rw [Metric.mem_sphere, dist_zero_right]
        have h1 := norm_sq_plane (Einv p)
        rw [hsq] at h1
        nlinarith [norm_nonneg (Einv p)]
    have hST_val : ST P.rep = z • ![Einv p 0, Einv p 1, 1] := by
      have hvec : T P.rep = z • ![p 0, p 1, 1] := by
        ext i; fin_cases i
        · simp [p, mkPlane, mul_div_cancel₀ _ hz]
        · simp [p, mkPlane, mul_div_cancel₀ _ hz]
        · simp [z]
      change S (T P.rep) = _
      rw [hvec, map_smul]
      congr 1
      ext i
      have hmk : mkPlane (p 0) (p 1) = p := by apply plane_ext_iff.mpr; simp [mkPlane]
      fin_cases i
      · simp [S, Slin, hmk, hEinv_eq p]
      · simp [S, Slin, hmk, hEinv_eq p]
      · simp [S, Slin]
    rw [hP_mem_iff, hp_Γ_iff, hST_val]
    have h0 : (z • ![Einv p 0, Einv p 1, 1]) 0 = z * Einv p 0 := rfl
    have h1 : (z • ![Einv p 0, Einv p 1, 1]) 1 = z * Einv p 1 := rfl
    have h2 : (z • ![Einv p 0, Einv p 1, 1]) 2 = z := by simp
    rw [h0, h1, h2]
    have hfac : (z * Einv p 0) ^ 2 + (z * Einv p 1) ^ 2 - z ^ 2 =
        z ^ 2 * ((Einv p 0) ^ 2 + (Einv p 1) ^ 2 - 1) := by ring
    rw [hfac, mul_eq_zero, or_iff_right (pow_ne_zero 2 hz), sub_eq_zero]

/-- **Corollary 1.3(a) (Projective pencil involutions),** given Theorem 1.1. -/
theorem cor_1_3_a_of_thm_1_1
    (hThm11 : ∀ {Γ : Set Plane}, IsCkOval 5 Γ → HasConjugateCommutativity Γ → IsEllipse Γ)
    {lam : Vec3 →ₗ[ℝ] ℝ} {γ : Set RP2}
    (hγ : IsProjectiveCkOval 5 lam γ)
    (hcomm : ∀ P Q : RP2, P ∈ projLine lam →
      IsProjConjugatePoint γ (projLine lam) P Q →
      projChordInvolution γ P ∘ projChordInvolution γ Q =
      projChordInvolution γ Q ∘ projChordInvolution γ P) :
    IsProjectiveConic γ := by
  rcases hγ with ⟨_, hdisj, T, Γ, hlamT, hΓ, himg⟩
  let γ' : Set RP2 := stdAffineEmbed '' Γ
  -- Show `HasConjugateCommutativity Γ` by transporting `hcomm` via `T` and `stdAffineEmbed`
  have hcomm_Γ : HasConjugateCommutativity Γ := by
    intro u
    set v := conjugateDirection Γ u
    let P' : RP2 := dirToInfinity u
    let Q' : RP2 := dirToInfinity v
    let P : RP2 := projTransform T.symm P'
    let Q : RP2 := projTransform T.symm Q'
    have hT_P : projTransform T P = P' := projTransform_symm_comp T P'
    have hT_Q : projTransform T Q = Q' := projTransform_symm_comp T Q'
    have hP_lam : P ∈ projLine lam := by
      change lam P.rep = 0
      rw [hlamT]
      have hTP : projTransform T P = Projectivization.mk ℝ (T P.rep)
          (fun h => P.rep_nonzero (T.injective (h.trans (map_zero T).symm))) := by
        conv_lhs => rw [← P.mk_rep]
        exact projTransform_mk T P.rep P.rep_nonzero
      rw [hT_P] at hTP
      have h := hTP.symm.trans P'.mk_rep.symm
      rw [Projectivization.mk_eq_mk_iff] at h
      rcases h with ⟨c, hc⟩
      have h2 := congrFun hc 2
      have hP'2 : P'.rep 2 = 0 := dirToInfinity_mem_lineAtInfinity u
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hP'2, mul_zero] at h2
      exact h2.symm
    have hQ_lam : Q ∈ projLine lam := by
      change lam Q.rep = 0
      rw [hlamT]
      have hTQ : projTransform T Q = Projectivization.mk ℝ (T Q.rep)
          (fun h => Q.rep_nonzero (T.injective (h.trans (map_zero T).symm))) := by
        conv_lhs => rw [← Q.mk_rep]
        exact projTransform_mk T Q.rep Q.rep_nonzero
      rw [hT_Q] at hTQ
      have h := hTQ.symm.trans Q'.mk_rep.symm
      rw [Projectivization.mk_eq_mk_iff] at h
      rcases h with ⟨c, hc⟩
      have h2 := congrFun hc 2
      have hQ'2 : Q'.rep 2 = 0 := dirToInfinity_mem_lineAtInfinity v
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hQ'2, mul_zero] at h2
      exact h2.symm
    -- Tangency correspondence between `Γ` and `γ`
    have htang_to_γ : ∀ (w : RP1) (p : Plane), IsTangencyPoint Γ w p →
        IsProjTangencyPoint γ (projTransform T.symm (dirToInfinity w))
          (projTransform T.symm (stdAffineEmbed p)) := by
      intro w p hp
      have hmem_γ : projTransform T.symm (stdAffineEmbed p) ∈ γ := by
        have h1 : stdAffineEmbed p ∈ projTransform T '' γ := by rw [himg]; exact ⟨p, hp.1, rfl⟩
        rcases h1 with ⟨X, hX, hXeq⟩
        have hEq : X = projTransform T.symm (stdAffineEmbed p) := by
          rw [← hXeq, projTransform_comp_symm]
        rwa [← hEq]
      refine ⟨hmem_γ, fun Y hY hline => ?_⟩
      have hTY : projTransform T Y ∈ stdAffineEmbed '' Γ := by rw [← himg]; exact ⟨Y, hY, rfl⟩
      rcases hTY with ⟨q, hq, hq_eq⟩
      have hline' := (projTransform_preserves_projLineThrough T _ _ Y).mpr hline
      rw [projTransform_symm_comp, projTransform_symm_comp, ← hq_eq,
        stdAffineEmbed_mem_projLineThrough_dirToInfinity] at hline'
      have hqp : q = p := hp.2 q hq hline'
      rw [hqp] at hq_eq
      have := congrArg (projTransform T.symm) hq_eq
      rw [projTransform_comp_symm] at this
      exact this.symm
    -- Show `IsProjConjugatePoint γ (projLine lam) P Q`
    have hconj_PQ : IsProjConjugatePoint γ (projLine lam) P Q := by
      rcases conjugateDirection_spec hΓ.1 u with ⟨A, B, hAB, hA, hB, hv_eq⟩
      refine ⟨hQ_lam, projTransform T.symm (stdAffineEmbed A),
        projTransform T.symm (stdAffineEmbed B),
        fun h => hAB (stdAffineEmbed_injective (projTransform_injective T.symm h)),
        htang_to_γ u A hA, htang_to_γ u B hB, ?_⟩
      rw [← projTransform_preserves_projLineThrough T, hT_Q,
        projTransform_symm_comp, projTransform_symm_comp]
      -- Show `dirToInfinity v ∈ projLineThrough (stdAffineEmbed A) (stdAffineEmbed B)`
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
    -- Transport `projChordInvolution γ` to `chordInvolution Γ`
    let emb : Γ → γ := fun p =>
      ⟨projTransform T.symm (stdAffineEmbed p.1), by
        have h1 : stdAffineEmbed p.1 ∈ projTransform T '' γ := by rw [himg]; exact ⟨p.1, p.2, rfl⟩
        rcases h1 with ⟨X, hX, hXeq⟩
        have hEq : X = projTransform T.symm (stdAffineEmbed p.1) := by
          rw [← hXeq, projTransform_comp_symm]
        rwa [← hEq]⟩
    have hemb_inj : Function.Injective emb := fun p q h =>
      Subtype.ext (stdAffineEmbed_injective (projTransform_injective T.symm (congrArg Subtype.val h)))
    have hinv_comm : ∀ (w : RP1) (p : Γ),
        projChordInvolution γ (projTransform T.symm (dirToInfinity w)) (emb p) =
          emb (chordInvolution Γ w p) := by
      intro w p
      by_cases htang : IsTangencyPoint Γ w p.1
      · have hfix_Γ : chordInvolution Γ w p = p := (chordInvolution_fix_iff hΓ.1 w p).mpr htang
        rw [hfix_Γ]
        have htang_γ := htang_to_γ w p.1 htang
        unfold projChordInvolution
        split_ifs with h
        · rcases Classical.choose_spec h with ⟨hYγ, hYne, hYline⟩
          exact False.elim (hYne (htang_γ.2 _ hYγ hYline))
        · rfl
      · have hq_ne : chordInvolution Γ w p ≠ p :=
          fun h => htang ((chordInvolution_fix_iff hΓ.1 w p).mp h)
        have hq_sub : (chordInvolution Γ w p).1 - p.1 ∈ w.submodule :=
          (chordInvolution_spec hΓ.1 w p).1
        have hex : ∃ Y ∈ γ, Y ≠ (emb p).1 ∧
            Y ∈ projLineThrough (projTransform T.symm (dirToInfinity w)) (emb p).1 := by
          refine ⟨(emb (chordInvolution Γ w p)).1, (emb (chordInvolution Γ w p)).2,
            fun h => hq_ne (hemb_inj (Subtype.ext h)), ?_⟩
          rw [← projTransform_preserves_projLineThrough T]
          simp only [emb, projTransform_symm_comp]
          rwa [stdAffineEmbed_mem_projLineThrough_dirToInfinity]
        unfold projChordInvolution
        rw [dite_eq_left hex]
        rcases Classical.choose_spec hex with ⟨hYγ, hYne, hYline⟩
        have hTY : projTransform T (Classical.choose hex) ∈ stdAffineEmbed '' Γ := by
          rw [← himg]; exact ⟨_, hYγ, rfl⟩
        rcases hTY with ⟨q, hqΓ, hq_eq⟩
        have hline' := (projTransform_preserves_projLineThrough T _ _ _).mpr hYline
        simp only [emb, projTransform_symm_comp] at hline'
        rw [← hq_eq, stdAffineEmbed_mem_projLineThrough_dirToInfinity] at hline'
        have hq_ne_p : (⟨q, hqΓ⟩ : Γ) ≠ p := fun h => by
          apply hYne
          have h1 : q = p.1 := congrArg Subtype.val h
          rw [h1] at hq_eq
          have := congrArg (projTransform T.symm) hq_eq
          rw [projTransform_comp_symm] at this
          exact this.symm
        have hq_is_ch : (⟨q, hqΓ⟩ : Γ) = chordInvolution Γ w p :=
          ((chordInvolution_spec hΓ.1 w p).2.2 ⟨q, hqΓ⟩ hq_ne_p hline').symm
        apply Subtype.ext
        have hq_val : q = (chordInvolution Γ w p).1 := congrArg Subtype.val hq_is_ch
        rw [hq_val] at hq_eq
        have := congrArg (projTransform T.symm) hq_eq
        rw [projTransform_comp_symm] at this
        exact this.symm
    -- Apply `hcomm P Q` to deduce `f_u ∘ f_v = f_v ∘ f_u`, hence `F_{u,v}² = id`
    have hcomm_uv : chordInvolution Γ u ∘ chordInvolution Γ v =
        chordInvolution Γ v ∘ chordInvolution Γ u := by
      funext p
      have h1 := congrFun (hcomm P Q hP_lam hconj_PQ) (emb p)
      simp only [Function.comp_apply, P, Q, P', Q'] at h1
      rw [hinv_comm v p, hinv_comm u (chordInvolution Γ v p),
        hinv_comm u p, hinv_comm v (chordInvolution Γ u p)] at h1
      exact hemb_inj h1
    have hΓ1 : IsCkOval 1 Γ := ⟨hΓ.1, hΓ.2.map fun p =>
      ⟨p.L, p.hL, p.γ, p.periodic, p.contDiff.of_le (by norm_num), p.regular, p.range_eq, p.injOn⟩⟩
    exact (claim_conjugate_2cycle_and_mutual_proved hΓ1 u).2.2.2.2.1.mpr hcomm_uv
  exact isProjectiveConic_of_isEllipse hdisj hlamT himg (hThm11 hΓ hcomm_Γ)

end GKT.Proofs
