/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Basic
public import GKT.Defs.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Section 6: Global Energy Integral, Radon Invariance, and Slope-Gap Contradiction

Proves:
- `claim_sec6_Vtilde_convergent_proved`: convergence and term-by-term differentiation of `Ṽ(z)`
  on `(-1, 1)`.
- `prop_6_1_proved`: global energy integral `(q')² = Ṽ(σ) - Ṽ(q²)` and `(f')² / f³ = H(σ, f)`.
- `prop_6_2_proved`: Radon invariance `H(f(τ₂(τ₁))) = H(f(τ₁))`.
- `slope_gap_proved`: strict slope-gap inequality `σ Ṽ'(σ) - Ṽ(σ) > 0` for all `σ ∈ (0, 1)`.
- `asymFn_eq_zero_of_props`: deduction of `q ≡ 0` from the Radon and conservation-law properties.
-/

open scoped ContDiff Topology

namespace GKT.Proofs

/-! ## Part 1: Convergence, Differentiation, and Identities for `Ṽ(z)` -/

private lemma vtilde_denom_pos (n : ℕ) : (0 : ℝ) < 2 * (n + 1 : ℝ) - 2 / 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma vtilde_denom_ge (n : ℕ) : (4 / 3 : ℝ) ≤ 2 * (n + 1 : ℝ) - 2 / 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma vtilde_term_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)) := by
  have hgeom : Summable (fun n : ℕ => |z| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg z) hz
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (vtilde_denom_pos n)]
  have hd : (1 : ℝ) ≤ 2 * (n + 1 : ℝ) - 2 / 3 := by linarith [vtilde_denom_ge n]
  calc
    |z| ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)
        ≤ |z| ^ (n + 1) / 1 := by gcongr
    _ = |z| ^ n * |z| := by rw [div_one, pow_succ]
    _ ≤ |z| ^ n * 1 := by gcongr
    _ = |z| ^ n := mul_one _

private lemma vtilde_deriv_term_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3)) := by
  have hgeom : Summable (fun n : ℕ => |z| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg z) hz
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ) by positivity),
    abs_of_pos (vtilde_denom_pos n)]
  have hnum : (n + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) - 2 / 3 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hrat : (n + 1 : ℝ) / (2 * (n + 1 : ℝ) - 2 / 3) ≤ 1 :=
    (div_le_one (vtilde_denom_pos n)).mpr hnum
  calc
    (n + 1 : ℝ) * |z| ^ n / (2 * (n + 1 : ℝ) - 2 / 3)
        = ((n + 1 : ℝ) / (2 * (n + 1 : ℝ) - 2 / 3)) * |z| ^ n := by ring
    _ ≤ 1 * |z| ^ n := by gcongr
    _ = |z| ^ n := one_mul _

/-- Coverage C08: `Ṽ(z)` converges and is differentiable term-by-term on `(-1, 1)`. -/
theorem claim_sec6_Vtilde_convergent_proved (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)) ∧
    HasDerivAt Vtilde
      (192 * ∑' n : ℕ, ((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3)) z := by
  refine ⟨vtilde_term_summable z hz, ?_⟩
  let r : ℝ := (|z| + 1) / 2
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith [abs_nonneg z]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hz_lt_r : |z| < r := by dsimp [r]; linarith
  have hz_mem : z ∈ Set.Ioo (-r) r := abs_lt.mp hz_lt_r
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := by
    dsimp [r]
    constructor <;> linarith [abs_nonneg z]
  have hu : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr_nonneg hr_lt
  have hderiv_sum :
      HasDerivAt (fun y : ℝ => ∑' n : ℕ, y ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3))
        (∑' n : ℕ, ((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3)) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ => r ^ n)
      (g := fun n y => y ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3))
      (g' := fun n y => ((n + 1 : ℝ) * y ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
      hu isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ?_) (fun n y hy => ?_) h0_mem ?_ hz_mem
    · have hpow : HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
        simpa using hasDerivAt_pow (n + 1) y
      have hdiv := hpow.div_const (2 * (n + 1 : ℝ) - 2 / 3)
      convert hdiv using 1
      push_cast
      ring
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
        abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ) by positivity),
        abs_of_pos (vtilde_denom_pos n)]
      have hy_abs : |y| ≤ r := le_of_lt (abs_lt.mpr hy)
      have hnum : (n + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) - 2 / 3 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hrat : (n + 1 : ℝ) / (2 * (n + 1 : ℝ) - 2 / 3) ≤ 1 :=
        (div_le_one (vtilde_denom_pos n)).mpr hnum
      calc
        (n + 1 : ℝ) * |y| ^ n / (2 * (n + 1 : ℝ) - 2 / 3)
            = ((n + 1 : ℝ) / (2 * (n + 1 : ℝ) - 2 / 3)) * |y| ^ n := by ring
        _ ≤ 1 * r ^ n := by gcongr
        _ = r ^ n := one_mul _
    · simp
  exact hderiv_sum.const_mul (192 : ℝ)

lemma Vtilde_zero : Vtilde 0 = 0 := by
  simp [Vtilde]

lemma Vtilde_continuousOn : ContinuousOn Vtilde (Set.Ioo (-1) 1) := by
  intro z hz
  exact ((claim_sec6_Vtilde_convergent_proved z (abs_lt.mpr hz)).2.continuousAt).continuousWithinAt

lemma Vtilde_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < Vtilde z := by
  have hs := vtilde_term_summable z (abs_lt.mpr ⟨by linarith, hz1⟩)
  have hnonneg : ∀ n : ℕ, 0 ≤ z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3) := fun n =>
    div_nonneg (pow_nonneg hz0.le _) (vtilde_denom_pos n).le
  have h0 : 0 < z ^ ((0 : ℕ) + 1) / (2 * ((0 : ℕ) + 1 : ℝ) - 2 / 3) :=
    div_pos (pow_pos hz0 1) (vtilde_denom_pos 0)
  have hle : z ^ ((0 : ℕ) + 1) / (2 * ((0 : ℕ) + 1 : ℝ) - 2 / 3) ≤
      ∑' n : ℕ, z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3) :=
    hs.le_tsum 0 (fun n _ => hnonneg n)
  rw [Vtilde]
  linarith

lemma Vtilde_abs_le {z : ℝ} (hz : |z| < 1) : |Vtilde z| ≤ 144 * |z| / (1 - |z|) := by
  have hs := vtilde_term_summable z hz
  have hgeom : Summable (fun n : ℕ => (3 / 4 : ℝ) * (|z| * |z| ^ n)) := by
    have h1 := summable_geometric_of_lt_one (abs_nonneg z) hz
    simpa [mul_assoc] using (h1.mul_left |z|).mul_left (3 / 4 : ℝ)
  have hbound : ∀ n : ℕ, ‖z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)‖ ≤
      (3 / 4 : ℝ) * (|z| * |z| ^ n) := by
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (vtilde_denom_pos n)]
    have hinv : (2 * (n + 1 : ℝ) - 2 / 3)⁻¹ ≤ (3 / 4 : ℝ) := by
      have hge := vtilde_denom_ge n
      rw [inv_le_comm₀ (vtilde_denom_pos n) (by norm_num)]
      linarith
    calc
      |z| ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)
          = (2 * (n + 1 : ℝ) - 2 / 3)⁻¹ * (|z| * |z| ^ n) := by
            rw [div_eq_inv_mul, pow_succ']
      _ ≤ (3 / 4 : ℝ) * (|z| * |z| ^ n) := by gcongr
  have htsum : ‖∑' n : ℕ, z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)‖ ≤
      ∑' n : ℕ, (3 / 4 : ℝ) * (|z| * |z| ^ n) :=
    norm_tsum_le_tsum_norm (hs.norm) |>.trans (hs.norm.tsum_le_tsum hbound hgeom)
  have hgeom_val : ∑' n : ℕ, (3 / 4 : ℝ) * (|z| * |z| ^ n) = (3 / 4 : ℝ) * |z| / (1 - |z|) := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg z) hz]
    ring
  rw [Vtilde, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  rw [Real.norm_eq_abs] at htsum
  calc
    192 * |∑' n : ℕ, z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)|
        ≤ 192 * ((3 / 4 : ℝ) * |z| / (1 - |z|)) := by linarith [htsum, hgeom_val]
    _ = 144 * |z| / (1 - |z|) := by ring

/-- Key ODE identity for `Ṽ`: `2 z Ṽ'(z) - (2/3) Ṽ(z) = 192 z / (1 - z)` on `(-1, 1)`. -/
lemma Vtilde_ode_identity {z : ℝ} (hz : |z| < 1) :
    2 * z * deriv Vtilde z - (2 / 3 : ℝ) * Vtilde z = 192 * z / (1 - z) := by
  have hconv := claim_sec6_Vtilde_convergent_proved z hz
  rw [hconv.2.deriv, Vtilde]
  have hs1 : Summable (fun n : ℕ => 2 * z * (((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))) :=
    (vtilde_deriv_term_summable z hz).mul_left (2 * z)
  have hs2 : Summable (fun n : ℕ => (2 / 3 : ℝ) * (z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3))) :=
    (vtilde_term_summable z hz).mul_left (2 / 3 : ℝ)
  have hcomb :
      2 * z * (192 * ∑' n : ℕ, ((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
        - (2 / 3 : ℝ) * (192 * ∑' n : ℕ, z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3))
      = 192 * ∑' n : ℕ, (2 * z * (((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
          - (2 / 3 : ℝ) * (z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3))) := by
    rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left]
    ring
  rw [hcomb]
  have hterm : ∀ n : ℕ,
      2 * z * (((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
        - (2 / 3 : ℝ) * (z ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3))
      = z * z ^ n := by
    intro n
    have hd : 2 * (n + 1 : ℝ) - 2 / 3 ≠ 0 := (vtilde_denom_pos n).ne'
    rw [pow_succ']
    calc
      2 * z * (((n + 1 : ℝ) * z ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
          - (2 / 3 : ℝ) * (z * z ^ n / (2 * (n + 1 : ℝ) - 2 / 3))
          = (z * z ^ n) * ((2 * (n + 1 : ℝ) - 2 / 3) / (2 * (n + 1 : ℝ) - 2 / 3)) := by ring
      _ = z * z ^ n := by rw [div_self hd, mul_one]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hz]
  ring

/-! ## Part 2: Strict Slope-Gap Inequality (C09 Part 1) -/

/-- Coverage C09 (part 1): for all `σ ∈ (0, 1)`, `σ Ṽ'(σ) - Ṽ(σ) > 0` with explicit series. -/
theorem slope_gap_proved :
    ∀ σ : ℝ, 0 < σ → σ < 1 →
      σ * deriv Vtilde σ - Vtilde σ =
        192 * ∑' n : ℕ, ((n + 1 : ℝ) * σ ^ (n + 2)) / (2 * (n + 2 : ℝ) - 2 / 3) ∧
      0 < σ * deriv Vtilde σ - Vtilde σ ∧
      4 * σ * deriv Vtilde σ - 4 * Vtilde σ =
        768 * ∑' n : ℕ, ((n + 1 : ℝ) * σ ^ (n + 2)) / (2 * (n + 2 : ℝ) - 2 / 3) := by
  intro σ hσ0 hσ1
  have hσ_abs : |σ| < 1 := abs_lt.mpr ⟨by linarith, hσ1⟩
  have hconv := claim_sec6_Vtilde_convergent_proved σ hσ_abs
  have hs1 : Summable (fun n : ℕ => σ * (((n + 1 : ℝ) * σ ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))) :=
    (vtilde_deriv_term_summable σ hσ_abs).mul_left σ
  have hs2 : Summable (fun n : ℕ => σ ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)) :=
    vtilde_term_summable σ hσ_abs
  have hs_diff : Summable (fun n : ℕ => ((n : ℝ) * σ ^ (n + 1)) / (2 * (n + 1 : ℝ) - 2 / 3)) := by
    refine (hs1.sub hs2).congr (fun n => ?_)
    rw [pow_succ']
    ring
  have heq : σ * deriv Vtilde σ - Vtilde σ =
      192 * ∑' n : ℕ, ((n + 1 : ℝ) * σ ^ (n + 2)) / (2 * (n + 2 : ℝ) - 2 / 3) := by
    rw [hconv.2.deriv, Vtilde]
    have h1 :
        σ * (192 * ∑' n : ℕ, ((n + 1 : ℝ) * σ ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
          - 192 * ∑' n : ℕ, σ ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)
        = 192 * ∑' n : ℕ, (σ * (((n + 1 : ℝ) * σ ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
            - σ ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)) := by
      rw [hs1.tsum_sub hs2, tsum_mul_left]
      ring
    rw [h1]
    have hterm : ∀ n : ℕ,
        σ * (((n + 1 : ℝ) * σ ^ n) / (2 * (n + 1 : ℝ) - 2 / 3))
          - σ ^ (n + 1) / (2 * (n + 1 : ℝ) - 2 / 3)
        = ((n : ℝ) * σ ^ (n + 1)) / (2 * (n + 1 : ℝ) - 2 / 3) := by
      intro n
      rw [pow_succ']
      ring
    simp_rw [hterm]
    rw [hs_diff.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_add, Nat.cast_one]
    congr 1
    refine tsum_congr (fun n => ?_)
    ring_nf
  have hs_shift :
      Summable (fun n : ℕ => ((n + 1 : ℝ) * σ ^ (n + 2)) / (2 * (n + 2 : ℝ) - 2 / 3)) := by
    have h := (summable_nat_add_iff 1).mpr hs_diff
    refine h.congr (fun n => ?_)
    simp only [Nat.cast_add, Nat.cast_one]
    ring_nf
  have hpos : 0 < σ * deriv Vtilde σ - Vtilde σ := by
    rw [heq]
    have hnonneg : ∀ n : ℕ,
        0 ≤ ((n + 1 : ℝ) * σ ^ (n + 2)) / (2 * (n + 2 : ℝ) - 2 / 3) := by
      intro n
      have hd : (0 : ℝ) < 2 * (n + 2 : ℝ) - 2 / 3 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg hσ0.le _)) hd.le
    have h0 : 0 < (((0 : ℕ) + 1 : ℝ) * σ ^ (0 + 2)) / (2 * ((0 : ℕ) + 2 : ℝ) - 2 / 3) := by
      have hd : (0 : ℝ) < 2 * ((0 : ℕ) + 2 : ℝ) - 2 / 3 := by norm_num
      exact div_pos (mul_pos (by norm_num) (pow_pos hσ0 2)) hd
    have hle := hs_shift.le_tsum 0 (fun n _ => hnonneg n)
    linarith
  refine ⟨heq, hpos, ?_⟩
  linarith [heq]

/-! ## Part 3: Proposition 6.1 (Global Energy Integral) -/

private lemma is_const_on_Ioc_of_hasDerivAt_zero {F : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ t ∈ Set.Ioc a b, HasDerivAt F 0 t) :
    ∀ t ∈ Set.Ioc a b, F t = F b := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rfl
  · have hcont : ContinuousOn F (Set.Icc t b) := fun x hx =>
      (hF x ⟨lt_of_lt_of_le ht.1 hx.1, hx.2⟩).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ F (Set.Ioo t b) := fun x hx =>
      (hF x ⟨lt_trans ht.1 hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F hlt hcont hdiff
    have h0 : deriv F c = 0 := (hF c ⟨lt_trans ht.1 hc.1, hc.2.le⟩).deriv
    rw [h0] at hslope
    have hne : b - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : F b - F t = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith

/-- Helper: periodic continuous function attains its global maximum on `[0, T]`. -/
private lemma exists_global_max_of_periodic {g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_per : Function.Periodic g T) :
    ∃ x_max : ℝ, ∀ x : ℝ, g x ≤ g x_max := by
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hT.le) hg_cont.continuousOn
  refine ⟨x_max, fun x => ?_⟩
  let m : ℤ := Int.floor (x / T)
  let r : ℝ := x - (m : ℝ) * T
  have hm_le : (m : ℝ) ≤ x / T := Int.floor_le (x / T)
  have hm_lt : x / T < (m : ℝ) + 1 := Int.lt_floor_add_one (x / T)
  have hr_mem : r ∈ Set.Icc 0 T := by
    dsimp [r]
    constructor
    · have := (le_div_iff₀ hT).mp hm_le; linarith
    · have := (div_lt_iff₀ hT).mp hm_lt; linarith
  have hgr : g r = g x := by
    have hsub : g (x - m • T) = g x := hg_per.sub_zsmul_eq m
    simpa [r, zsmul_eq_mul] using hsub
  rw [← hgr]
  exact hmax hr_mem

/-- Local energy identity at any point where `q τ₀ > 0`. -/
private lemma prop_6_1_at_pos {q : ℝ → ℝ} {T K₀ : ℝ}
    (hT : 0 < T)
    (hq_reg : ContDiff ℝ 3 q)
    (hq_anti : ∀ τ : ℝ, q (τ + T) = -q τ)
    (hq_bd : ∀ τ : ℝ, |q τ| < 1)
    (hlaw : ∀ τ : ℝ, 3 * q τ * deriv (deriv q) τ - (deriv q τ) ^ 2 +
      288 / (1 - (q τ) ^ 2) = K₀)
    {τ₀ : ℝ} (hpos : 0 < q τ₀) :
    (deriv q τ₀) ^ 2 = (288 - K₀) - Vtilde ((q τ₀) ^ 2) := by
  have hq_cont : Continuous q := hq_reg.continuous
  have hq_diff : Differentiable ℝ q := hq_reg.differentiable (by norm_num)
  have hq'_reg : ContDiff ℝ 2 (deriv q) :=
    (hq_reg.of_le (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).deriv'
  have hq'_diff : Differentiable ℝ (deriv q) := hq'_reg.differentiable (by norm_num)
  have hq''_cont : Continuous (deriv (deriv q)) :=
    ((hq'_reg.of_le (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).deriv').continuous
  -- Find the left endpoint `τ_a` of the positivity component containing `τ₀`.
  have hneg : q (τ₀ - T) < 0 := by
    have h := hq_anti (τ₀ - T)
    rw [sub_add_cancel] at h
    linarith
  let S : Set ℝ := { s : ℝ | s ≤ τ₀ ∧ ∀ t ∈ Set.Icc s τ₀, 0 < q t }
  have hτ₀_mem : τ₀ ∈ S := ⟨le_rfl, fun t ht => by
    have : t = τ₀ := le_antisymm ht.2 ht.1
    simpa [this] using hpos⟩
  have hS_bdd : BddBelow S := by
    refine ⟨τ₀ - T, fun s hs => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : τ₀ - T ∈ Set.Icc s τ₀ := ⟨hlt.le, by linarith⟩
    linarith [hs.2 (τ₀ - T) hmem, hneg]
  set τ_a : ℝ := sInf S
  have hτa_lt : τ_a < τ₀ := by
    have hnhds : ∀ᶠ t in 𝓝 τ₀, 0 < q t := hq_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    have hmem : τ₀ - ε / 2 ∈ S := by
      refine ⟨by linarith, fun t ht => hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact lt_of_le_of_lt (csInf_le hS_bdd hmem) (by linarith)
  have hpos_Ioc : ∀ t ∈ Set.Ioc τ_a τ₀, 0 < q t := by
    intro t ht
    obtain ⟨s, hsS, hst⟩ := exists_lt_of_csInf_lt ⟨τ₀, hτ₀_mem⟩ ht.1
    exact hsS.2 t ⟨hst.le, ht.2⟩
  have hq_τa_nonneg : 0 ≤ q τ_a := by
    have hlim : Filter.Tendsto q (𝓝[>] τ_a) (𝓝 (q τ_a)) :=
      hq_cont.continuousWithinAt
    have hev : ∀ᶠ t in 𝓝[>] τ_a, (0 : ℝ) ≤ q t := by
      filter_upwards [Ioo_mem_nhdsGT hτa_lt] with t ht
      exact (hpos_Ioc t ⟨ht.1, ht.2.le⟩).le
    exact ge_of_tendsto hlim hev
  have hq_τa_zero : q τ_a = 0 := by
    by_contra hne
    have hq_τa_pos : 0 < q τ_a := lt_of_le_of_ne hq_τa_nonneg (Ne.symm hne)
    have hnhds : ∀ᶠ t in 𝓝 τ_a, 0 < q t :=
      hq_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hq_τa_pos)
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    have hmem : τ_a - ε / 2 ∈ S := by
      refine ⟨by linarith, fun t ht => ?_⟩
      by_cases hle : t ≤ τ_a
      · exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
      · exact hpos_Ioc t ⟨lt_of_not_ge hle, ht.2⟩
    linarith [csInf_le hS_bdd hmem]
  -- Define the energy residual `F(t) = q(t)^(-2/3) * ((q'(t))^2 + Ṽ(q(t)^2) - E₀)` on `(τ_a, τ₀]`.
  let E₀ : ℝ := 288 - K₀
  let F : ℝ → ℝ := fun t => (q t) ^ (-(2 : ℝ) / 3) * ((deriv q t) ^ 2 + Vtilde ((q t) ^ 2) - E₀)
  have hF_deriv : ∀ t ∈ Set.Ioc τ_a τ₀, HasDerivAt F 0 t := by
    intro t ht
    have hqt : 0 < q t := hpos_Ioc t ht
    have hq2_abs : |(q t) ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_lt.mp (hq_bd t)]
    have hdq : HasDerivAt q (deriv q t) t := (hq_diff t).hasDerivAt
    have hddq : HasDerivAt (deriv q) (deriv (deriv q) t) t := (hq'_diff t).hasDerivAt
    have hpow : HasDerivAt (fun s => (q s) ^ (-(2 : ℝ) / 3))
        ((-(2 : ℝ) / 3) * (q t) ^ (-(2 : ℝ) / 3 - 1) * deriv q t) t := by
      have h := hdq.rpow_const (p := -(2 : ℝ) / 3) (Or.inl hqt.ne')
      convert h using 1
      ring
    have hsq_deriv : HasDerivAt (fun s => (deriv q s) ^ 2)
        (2 * deriv q t * deriv (deriv q) t) t := by
      have h := hddq.pow 2
      convert h using 1
      ring
    have hV_comp : HasDerivAt (fun s => Vtilde ((q s) ^ 2))
        (deriv Vtilde ((q t) ^ 2) * (2 * q t * deriv q t)) t := by
      have hV := (claim_sec6_Vtilde_convergent_proved ((q t) ^ 2) hq2_abs).2
      rw [← hV.deriv] at hV
      have hq2 : HasDerivAt (fun s => (q s) ^ 2) (2 * q t * deriv q t) t := by
        have h := hdq.pow 2
        convert h using 1
        ring
      exact HasDerivAt.comp (h₂ := Vtilde) t hV hq2
    have hinner : HasDerivAt (fun s => (deriv q s) ^ 2 + Vtilde ((q s) ^ 2) - E₀)
        (2 * deriv q t * deriv (deriv q) t + deriv Vtilde ((q t) ^ 2) * (2 * q t * deriv q t)) t :=
      (hsq_deriv.add hV_comp).sub_const E₀
    have hprod := hpow.mul hinner
    convert hprod using 1
    have hode := Vtilde_ode_identity hq2_abs
    have hlaw_t := hlaw t
    have h1q : 1 - (q t) ^ 2 ≠ 0 := by
      have := hq2_abs
      rw [abs_of_nonneg (sq_nonneg _)] at this
      linarith
    have hrpow_rel : (q t) ^ (-(2 : ℝ) / 3) = (q t) ^ (-(2 : ℝ) / 3 - 1) * q t := by
      rw [← Real.rpow_add_one hqt.ne']
      ring_nf
    rw [hrpow_rel]
    have halg :
        (-(2 : ℝ) / 3) * ((deriv q t) ^ 2 + Vtilde ((q t) ^ 2) - E₀)
          + q t * (2 * deriv (deriv q) t + 2 * q t * deriv Vtilde ((q t) ^ 2)) = 0 := by
      have h1 : 3 * q t * deriv (deriv q) t - (deriv q t) ^ 2 = -E₀ - 288 * (q t) ^ 2 / (1 - (q t) ^ 2) := by
        dsimp only [E₀]
        field_simp [h1q] at hlaw_t ⊢
        linarith
      have hqt_mul : q t * (2 * deriv (deriv q) t + 2 * q t * deriv Vtilde ((q t) ^ 2)) =
          2 * (q t * deriv (deriv q) t) + 2 * (q t) ^ 2 * deriv Vtilde ((q t) ^ 2) := by ring
      have hrat : 288 * (q t) ^ 2 / (1 - (q t) ^ 2) =
          (3 / 2 : ℝ) * (192 * (q t) ^ 2 / (1 - (q t) ^ 2)) := by ring
      rw [hqt_mul]
      linarith [h1, hode, hrat]
    have hfactor :
        (-(2 : ℝ) / 3) * (q t) ^ (-(2 : ℝ) / 3 - 1) * deriv q t *
            ((deriv q t) ^ 2 + Vtilde ((q t) ^ 2) - E₀) +
          (q t) ^ (-(2 : ℝ) / 3 - 1) * q t *
            (2 * deriv q t * deriv (deriv q) t + deriv Vtilde ((q t) ^ 2) * (2 * q t * deriv q t))
        = (q t) ^ (-(2 : ℝ) / 3 - 1) * deriv q t *
            ((-(2 : ℝ) / 3) * ((deriv q t) ^ 2 + Vtilde ((q t) ^ 2) - E₀)
              + q t * (2 * deriv (deriv q) t + 2 * q t * deriv Vtilde ((q t) ^ 2))) := by
      ring
    rw [hfactor, halg, mul_zero]
  -- `F` is constant on `(τ_a, τ₀]` with value `A := F τ₀`.
  set A : ℝ := F τ₀
  have hF_const : ∀ t ∈ Set.Ioc τ_a τ₀, F t = A := is_const_on_Ioc_of_hasDerivAt_zero hF_deriv
  -- Deduce `A = 0` by multiplying the `q''` equation by `q(t)^(1/3)` and letting `t → τ_a⁺`.
  have hA_eq : ∀ t ∈ Set.Ioc τ_a τ₀,
      A / 3 = (q t) ^ ((1 : ℝ) / 3) * deriv (deriv q) t
        + (q t) ^ ((1 : ℝ) / 3) * (Vtilde ((q t) ^ 2) / (3 * q t))
        + (q t) ^ ((1 : ℝ) / 3) * (96 * q t / (1 - (q t) ^ 2)) := by
    intro t ht
    have hqt : 0 < q t := hpos_Ioc t ht
    have h1q : 1 - (q t) ^ 2 ≠ 0 := by
      nlinarith [abs_lt.mp (hq_bd t)]
    have hFt : F t = A := hF_const t ht
    have hmul : (q t) ^ ((2 : ℝ) / 3) * (q t) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hqt]
      norm_num
    have hq'_sq : (deriv q t) ^ 2 = E₀ - Vtilde ((q t) ^ 2) + A * (q t) ^ ((2 : ℝ) / 3) := by
      have h1 : (q t) ^ ((2 : ℝ) / 3) * F t = (q t) ^ ((2 : ℝ) / 3) * A := congrArg _ hFt
      dsimp only [F] at h1
      rw [← mul_assoc, hmul, one_mul] at h1
      linarith
    have hlaw_t := hlaw t
    have h3q : 3 * q t * deriv (deriv q) t =
        A * (q t) ^ ((2 : ℝ) / 3) - Vtilde ((q t) ^ 2) - 288 * (q t) ^ 2 / (1 - (q t) ^ 2) := by
      have hsub : E₀ - 288 / (1 - (q t) ^ 2) = -K₀ - 288 * (q t) ^ 2 / (1 - (q t) ^ 2) := by
        dsimp only [E₀]
        field_simp [h1q]
        ring
      linarith [hlaw_t, hq'_sq, hsub]
    have hpow_split : (q t) ^ ((1 : ℝ) / 3) * (q t) ^ ((2 : ℝ) / 3) = q t := by
      rw [← Real.rpow_add hqt]
      norm_num
    have hstep :
        A * (q t) ^ ((2 : ℝ) / 3) =
          3 * q t * deriv (deriv q) t + Vtilde ((q t) ^ 2) + 288 * (q t) ^ 2 / (1 - (q t) ^ 2) := by
      linarith
    have hmul13 : (q t) ^ ((1 : ℝ) / 3) * (A * (q t) ^ ((2 : ℝ) / 3)) = A * q t := by
      calc
        (q t) ^ ((1 : ℝ) / 3) * (A * (q t) ^ ((2 : ℝ) / 3))
            = A * ((q t) ^ ((1 : ℝ) / 3) * (q t) ^ ((2 : ℝ) / 3)) := by ring
        _ = A * q t := by rw [hpow_split]
    have hdiv := congrArg (fun x => (q t) ^ ((1 : ℝ) / 3) * x / (3 * q t)) hstep
    have hlhs : (q t) ^ ((1 : ℝ) / 3) * (A * (q t) ^ ((2 : ℝ) / 3)) / (3 * q t) = A / 3 := by
      rw [hmul13]
      field_simp [hqt.ne']
    rw [hlhs] at hdiv
    rw [hdiv]
    field_simp [hqt.ne', h1q]
    ring
  have hq_tend : Filter.Tendsto q (𝓝[>] τ_a) (𝓝 0) := by
    have h : Filter.Tendsto q (𝓝[>] τ_a) (𝓝 (q τ_a)) := hq_cont.continuousWithinAt
    rwa [hq_τa_zero] at h
  have hq13_tend : Filter.Tendsto (fun t => (q t) ^ ((1 : ℝ) / 3)) (𝓝[>] τ_a) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 3)) 0 :=
      Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by norm_num))
    have hcomp := hc.tendsto.comp hq_tend
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] at hcomp
    exact hcomp
  have ht1 : Filter.Tendsto (fun t => (q t) ^ ((1 : ℝ) / 3) * deriv (deriv q) t)
      (𝓝[>] τ_a) (𝓝 0) := by
    have h := hq13_tend.mul (hq''_cont.continuousWithinAt (s := Set.Ioi τ_a) (x := τ_a))
    rw [zero_mul] at h
    exact h
  have ht2 : Filter.Tendsto (fun t => (q t) ^ ((1 : ℝ) / 3) * (Vtilde ((q t) ^ 2) / (3 * q t)))
      (𝓝[>] τ_a) (𝓝 0) := by
    have hbound : Filter.Tendsto (fun t => Vtilde ((q t) ^ 2) / (3 * q t)) (𝓝[>] τ_a) (𝓝 0) := by
      have hnum : Filter.Tendsto (fun t => 48 * q t / (1 - (q t) ^ 2)) (𝓝[>] τ_a) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun t => 1 - (q t) ^ 2) (𝓝[>] τ_a) (𝓝 (1 - 0 ^ 2)) :=
          tendsto_const_nhds.sub (hq_tend.pow 2)
        have h2 := (hq_tend.const_mul 48).div h1 (by norm_num)
        rw [mul_zero, zero_div] at h2
        exact h2
      refine squeeze_zero_norm' ?_ hnum
      filter_upwards [Ioo_mem_nhdsGT hτa_lt] with t ht
      have hqt : 0 < q t := hpos_Ioc t ⟨ht.1, ht.2.le⟩
      have hq2_abs : |(q t) ^ 2| < 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [abs_lt.mp (hq_bd t)]
      have hv := Vtilde_abs_le hq2_abs
      have hsq_abs : |(q t) ^ 2| = (q t) ^ 2 := abs_of_nonneg (sq_nonneg (q t))
      rw [hsq_abs] at hv
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 3 * q t)]
      have h1q : 0 < 1 - (q t) ^ 2 := by
        nlinarith [abs_lt.mp (hq_bd t)]
      calc
        |Vtilde ((q t) ^ 2)| / (3 * q t)
            ≤ (144 * (q t) ^ 2 / (1 - (q t) ^ 2)) / (3 * q t) := by gcongr
        _ = 48 * q t / (1 - (q t) ^ 2) := by field_simp [hqt.ne', h1q.ne']; ring
    have h := hq13_tend.mul hbound
    rw [mul_zero] at h
    exact h
  have ht3 : Filter.Tendsto (fun t => (q t) ^ ((1 : ℝ) / 3) * (96 * q t / (1 - (q t) ^ 2)))
      (𝓝[>] τ_a) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun t => 1 - (q t) ^ 2) (𝓝[>] τ_a) (𝓝 (1 - 0 ^ 2)) :=
      tendsto_const_nhds.sub (hq_tend.pow 2)
    have hrat : Filter.Tendsto (fun t => 96 * q t / (1 - (q t) ^ 2)) (𝓝[>] τ_a) (𝓝 0) := by
      have h2 := (hq_tend.const_mul 96).div h1 (by norm_num)
      rw [mul_zero, zero_div] at h2
      exact h2
    have h := hq13_tend.mul hrat
    rw [mul_zero] at h
    exact h
  have hsum_tend : Filter.Tendsto (fun _ : ℝ => A / 3) (𝓝[>] τ_a) (𝓝 0) := by
    have hsum := (ht1.add ht2).add ht3
    rw [add_zero, add_zero] at hsum
    refine Filter.Tendsto.congr' ?_ hsum
    filter_upwards [Ioo_mem_nhdsGT hτa_lt] with t ht
    exact (hA_eq t ⟨ht.1, ht.2.le⟩).symm
  have hA0 : A = 0 := by
    have := tendsto_nhds_unique tendsto_const_nhds hsum_tend
    linarith
  have hF0 : F τ₀ = 0 := hA0
  dsimp only [F, E₀] at hF0
  have hrpow_ne : (q τ₀) ^ (-(2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hzero := (mul_eq_zero.mp hF0).resolve_left hrpow_ne
  linarith

/-- **Proposition 6.1 (Global energy integral).** -/
theorem prop_6_1_proved {q : ℝ → ℝ} {T K₀ : ℝ}
    (hT : 0 < T)
    (hq_reg : ContDiff ℝ 3 q)
    (hq_anti : ∀ τ : ℝ, q (τ + T) = -q τ)
    (hq_bd : ∀ τ : ℝ, |q τ| < 1)
    (hq_ne : ∃ τ : ℝ, q τ ≠ 0)
    (hlaw : ∀ τ : ℝ, 3 * q τ * deriv (deriv q) τ - (deriv q τ) ^ 2 +
      288 / (1 - (q τ) ^ 2) = K₀) :
    let σ := sSup (Set.range (fun τ : ℝ => (q τ) ^ 2))
    let f := fun τ : ℝ => (1 - (q τ) ^ 2)⁻¹
    0 < σ ∧ σ < 1 ∧ ∀ τ : ℝ,
      (deriv q τ) ^ 2 = Vtilde σ - Vtilde ((q τ) ^ 2) ∧
      (deriv f τ) ^ 2 / (f τ) ^ 3 = Hfn σ (f τ) ∧
      Hfn σ (f τ) = 4 * ((q τ) ^ 2 / (1 - (q τ) ^ 2)) * (Vtilde σ - Vtilde ((q τ) ^ 2)) := by
  intro σ f
  have hq_cont : Continuous q := hq_reg.continuous
  have hq_diff : Differentiable ℝ q := hq_reg.differentiable (by norm_num)
  have hq'_cont : Continuous (deriv q) :=
    ((hq_reg.of_le (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).deriv').continuous
  -- `q²` is `T`-periodic and continuous, hence attains its global maximum `σ ∈ (0, 1)`.
  have hq2_per : Function.Periodic (fun τ => (q τ) ^ 2) T := by
    intro τ
    dsimp only
    rw [hq_anti τ, neg_sq]
  obtain ⟨τ_max, hmax_all⟩ := exists_global_max_of_periodic hT (hq_cont.pow 2) hq2_per
  have hσ_eq : σ = (q τ_max) ^ 2 := by
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨τ, rfl⟩; exact hmax_all τ)
    · exact le_csSup ⟨(q τ_max) ^ 2, by rintro _ ⟨τ, rfl⟩; exact hmax_all τ⟩ ⟨τ_max, rfl⟩
  have hσ_pos : 0 < σ := by
    rcases hq_ne with ⟨τ₁, hτ₁⟩
    rw [hσ_eq]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hτ₁) (hmax_all τ₁)
  have hσ_lt : σ < 1 := by
    rw [hσ_eq]
    nlinarith [abs_lt.mp (hq_bd τ_max)]
  -- Energy identity holds wherever `q τ ≠ 0` (handling `q τ < 0` via `-q`).
  have h_nz : ∀ τ : ℝ, q τ ≠ 0 → (deriv q τ) ^ 2 = (288 - K₀) - Vtilde ((q τ) ^ 2) := by
    intro τ hτ
    rcases lt_or_gt_of_ne hτ with hneg | hpos
    · have hq_neg_reg : ContDiff ℝ 3 (fun t => -q t) := hq_reg.neg
      have hq_neg_anti : ∀ t, (-q (t + T)) = -(-q t) := fun t => by rw [hq_anti t]
      have hq_neg_bd : ∀ t, |-q t| < 1 := fun t => by simpa using hq_bd t
      have hq_neg_law : ∀ t, 3 * (-q t) * deriv (deriv (fun s => -q s)) t -
          (deriv (fun s => -q s) t) ^ 2 + 288 / (1 - (-q t) ^ 2) = K₀ := by
        intro t
        have hd1 : deriv (fun s => -q s) = fun s => -deriv q s := by
          ext s; exact deriv.neg
        have hd2 : deriv (deriv (fun s => -q s)) t = -deriv (deriv q) t := by
          rw [hd1]; exact deriv.neg
        rw [hd2, hd1]
        dsimp only
        rw [neg_sq, neg_sq]
        linarith [hlaw t]
      have h := prop_6_1_at_pos hT hq_neg_reg hq_neg_anti hq_neg_bd hq_neg_law (by linarith)
      have hd1 : deriv (fun s => -q s) τ = -deriv q τ := deriv.neg
      rw [hd1, neg_sq, neg_sq] at h
      exact h
    · exact prop_6_1_at_pos hT hq_reg hq_anti hq_bd hlaw hpos
  -- Evaluate at `τ_max` to identify `288 - K₀ = Ṽ(σ)`.
  have hq_tmax_ne : q τ_max ≠ 0 := by
    intro h0
    rw [hσ_eq, h0] at hσ_pos
    norm_num at hσ_pos
  have hq'_tmax : deriv q τ_max = 0 := by
    have hmax : IsLocalMax (fun τ => (q τ) ^ 2) τ_max :=
      Filter.Eventually.of_forall hmax_all
    have h0 := hmax.deriv_eq_zero
    have hd : HasDerivAt (fun τ => (q τ) ^ 2) (2 * q τ_max * deriv q τ_max) τ_max := by
      have h := (hq_diff τ_max).hasDerivAt.pow 2
      convert h using 1
      ring
    rw [hd.deriv] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exfalso; rcases mul_eq_zero.mp h1 with h20 | hq0
      · norm_num at h20
      · exact hq_tmax_ne hq0
    · exact h2
  have hE0 : 288 - K₀ = Vtilde σ := by
    have h := h_nz τ_max hq_tmax_ne
    rw [hq'_tmax, zero_pow two_ne_zero, ← hσ_eq] at h
    linarith
  -- `{τ | q τ ≠ 0}` is dense in `ℝ`, since any open zero interval would force `K₀ = 288`.
  have hdense : Dense { τ : ℝ | q τ ≠ 0 } := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨c, hc⟩ := hUne
    have hq_zero_U : ∀ t ∈ U, q t = 0 := by
      intro t ht
      by_contra hne
      have : t ∈ U ∩ { τ : ℝ | q τ ≠ 0 } := ⟨ht, hne⟩
      rw [hemp] at this
      exact this
    have hev0 : q =ᶠ[𝓝 c] 0 := Filter.eventually_of_mem (hU.mem_nhds hc) hq_zero_U
    have hqc : q c = 0 := hq_zero_U c hc
    have hq'c : deriv q c = 0 := by
      rw [hev0.deriv_eq]; simp
    have hq''c : deriv (deriv q) c = 0 := by
      have hev' : deriv q =ᶠ[𝓝 c] 0 := by
        filter_upwards [hU.mem_nhds hc] with t ht
        have hevt : q =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (hU.mem_nhds ht) hq_zero_U
        rw [hevt.deriv_eq]; simp
      rw [hev'.deriv_eq]; simp
    have hlaw_c := hlaw c
    rw [hqc, hq'c, hq''c] at hlaw_c
    norm_num at hlaw_c
    have hVpos : 0 < Vtilde σ := Vtilde_pos hσ_pos hσ_lt
    linarith [hE0, hlaw_c]
  -- Extend `(q')² = Ṽ(σ) - Ṽ(q²)` to all `τ ∈ ℝ` by continuity.
  have h_all : ∀ τ : ℝ, (deriv q τ) ^ 2 = Vtilde σ - Vtilde ((q τ) ^ 2) := by
    have hcont_lhs : Continuous (fun τ => (deriv q τ) ^ 2) := hq'_cont.pow 2
    have hcont_rhs : Continuous (fun τ => Vtilde σ - Vtilde ((q τ) ^ 2)) := by
      refine continuous_const.sub ?_
      refine Vtilde_continuousOn.comp_continuous (hq_cont.pow 2) (fun τ => ?_)
      have h1 : |q τ| < 1 := hq_bd τ
      exact ⟨by nlinarith [sq_nonneg (q τ)], by nlinarith [abs_lt.mp h1]⟩
    intro τ
    exact congrFun (hcont_lhs.ext_on hdense hcont_rhs (fun t ht => by
      dsimp only
      rw [h_nz t ht, hE0])) τ
  refine ⟨hσ_pos, hσ_lt, fun τ => ?_⟩
  have h1q : 1 - (q τ) ^ 2 ≠ 0 := by
    nlinarith [abs_lt.mp (hq_bd τ)]
  have hf_eq : Hfn σ (f τ) =
      4 * ((q τ) ^ 2 / (1 - (q τ) ^ 2)) * (Vtilde σ - Vtilde ((q τ) ^ 2)) := by
    dsimp only [Hfn, f]
    rw [inv_inv]
    have h1 : (1 - (q τ) ^ 2)⁻¹ - 1 = (q τ) ^ 2 / (1 - (q τ) ^ 2) := by
      field_simp [h1q]
      ring
    have h2 : 1 - (1 - (q τ) ^ 2) = (q τ) ^ 2 := by ring
    rw [h1, h2]
  have hdf : HasDerivAt f (2 * q τ * deriv q τ / (1 - (q τ) ^ 2) ^ 2) τ := by
    have hq2 : HasDerivAt (fun t => (q t) ^ 2) (2 * q τ * deriv q τ) τ := by
      have h := (hq_diff τ).hasDerivAt.pow 2
      convert h using 1
      ring
    have h1 : HasDerivAt (fun t => 1 - (q t) ^ 2) (-(2 * q τ * deriv q τ)) τ :=
      hq2.const_sub 1
    have hinv := h1.inv h1q
    convert hinv using 1
    ring
  refine ⟨h_all τ, ?_, hf_eq⟩
  rw [hf_eq, hdf.deriv]
  dsimp only [f]
  have hsq : (2 * q τ * deriv q τ / (1 - (q τ) ^ 2) ^ 2) ^ 2 =
      4 * (q τ) ^ 2 * (deriv q τ) ^ 2 / (1 - (q τ) ^ 2) ^ 4 := by
    field_simp [h1q]
    ring
  rw [hsq, h_all τ]
  field_simp [h1q]

/-! ## Part 4: Proposition 6.2 (Radon Invariance of `H(f)`) -/

/-- **Proposition 6.2 (Radon invariance of `H(f)`).** -/
theorem prop_6_2_proved {f τ₂ : ℝ → ℝ} {K : ℝ} {H : ℝ → ℝ}
    (hK : 0 < K)
    (hf_pos : ∀ τ, 0 < f τ)
    (hf_diff : Differentiable ℝ f)
    (hτ₂_diff : Differentiable ℝ τ₂)
    (hdual : ∀ τ₁, f (τ₂ τ₁) = K ^ 4 / f τ₁)
    (hjac : ∀ τ₁, deriv τ₂ τ₁ = f τ₁ / K ^ 2)
    (hH : ∀ τ, (deriv f τ) ^ 2 / (f τ) ^ 3 = H (f τ)) :
    ∀ τ₁ : ℝ, H (f (τ₂ τ₁)) = H (f τ₁) := by
  intro τ₁
  have hcomp : HasDerivAt (fun t => f (τ₂ t)) (deriv f (τ₂ τ₁) * deriv τ₂ τ₁) τ₁ :=
    (hf_diff (τ₂ τ₁)).hasDerivAt.comp τ₁ (hτ₂_diff τ₁).hasDerivAt
  have hrhs : HasDerivAt (fun t => K ^ 4 / f t) (-(K ^ 4 * deriv f τ₁) / (f τ₁) ^ 2) τ₁ := by
    have h := (hasDerivAt_const τ₁ (K ^ 4)).div (hf_diff τ₁).hasDerivAt (hf_pos τ₁).ne'
    convert h using 1
    ring
  have hfun : (fun t => f (τ₂ t)) = (fun t => K ^ 4 / f t) := funext hdual
  rw [hfun] at hcomp
  have hderiv_eq : deriv f (τ₂ τ₁) * deriv τ₂ τ₁ = -(K ^ 4 * deriv f τ₁) / (f τ₁) ^ 2 :=
    hcomp.unique hrhs
  rw [hjac τ₁] at hderiv_eq
  have hf1_ne : f τ₁ ≠ 0 := (hf_pos τ₁).ne'
  have hK_ne : K ≠ 0 := hK.ne'
  have hdf2 : deriv f (τ₂ τ₁) = -(K ^ 6 / (f τ₁) ^ 3) * deriv f τ₁ := by
    field_simp [hf1_ne, hK_ne] at hderiv_eq ⊢
    linarith
  rw [← hH (τ₂ τ₁), ← hH τ₁, hdf2, hdual τ₁]
  field_simp [hf1_ne, hK_ne]

/-! ## Part 5: Slope-Gap Contradiction and Deduction `q ≡ 0` -/

/-- Pure 1D contradiction: no non-zero normalized `C³` antiperiodic `q` can satisfy both the
conservation law and Radon duality. -/
theorem normalized_q_eq_zero {q τ₂ : ℝ → ℝ} {T K₀ K : ℝ}
    (hT : 0 < T)
    (hK : 0 < K)
    (hq_reg : ContDiff ℝ 3 q)
    (hq_anti : ∀ τ : ℝ, q (τ + T) = -q τ)
    (hq_bd : ∀ τ : ℝ, |q τ| < 1)
    (hlaw : ∀ τ : ℝ, 3 * q τ * deriv (deriv q) τ - (deriv q τ) ^ 2 +
      288 / (1 - (q τ) ^ 2) = K₀)
    (hτ₂_diff : Differentiable ℝ τ₂)
    (hτ₂_surj : Function.Surjective τ₂)
    (hdual : ∀ τ₁, (1 - (q (τ₂ τ₁)) ^ 2)⁻¹ = K ^ 4 / (1 - (q τ₁) ^ 2)⁻¹)
    (hjac : ∀ τ₁, deriv τ₂ τ₁ = (1 - (q τ₁) ^ 2)⁻¹ / K ^ 2) :
    ∀ τ : ℝ, q τ = 0 := by
  by_contra hne
  push Not at hne
  have h61 := prop_6_1_proved hT hq_reg hq_anti hq_bd hne hlaw
  set σ : ℝ := sSup (Set.range (fun τ : ℝ => (q τ) ^ 2))
  let f : ℝ → ℝ := fun τ => (1 - (q τ) ^ 2)⁻¹
  rcases h61 with ⟨hσ0, hσ1, h61_all⟩
  have hq_cont : Continuous q := hq_reg.continuous
  have hq_diff : Differentiable ℝ q := hq_reg.differentiable (by norm_num)
  have hf_pos : ∀ τ, 0 < f τ := fun τ =>
    inv_pos.mpr (by nlinarith [abs_lt.mp (hq_bd τ)])
  have hf_diff : Differentiable ℝ f := fun τ => by
    have h1 : 1 - (q τ) ^ 2 ≠ 0 := by nlinarith [abs_lt.mp (hq_bd τ)]
    exact ((differentiableAt_const 1).sub ((hq_diff τ).pow 2)).inv h1
  have h62 : ∀ τ₁, Hfn σ (f (τ₂ τ₁)) = Hfn σ (f τ₁) :=
    prop_6_2_proved hK hf_pos hf_diff hτ₂_diff hdual hjac (fun τ => (h61_all τ).2.1)
  -- Find a zero `τ_a` of `q` by IVT using antiperiodicity `q(0 + T) = -q(0)`.
  have hex_zero : ∃ τ_a : ℝ, q τ_a = 0 := by
    by_cases h0 : q 0 = 0
    · exact ⟨0, h0⟩
    · have h0T : q T = -q 0 := by simpa using hq_anti 0
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have hmem : (0 : ℝ) ∈ Set.Icc (q 0) (q T) := ⟨hneg.le, by linarith⟩
        obtain ⟨τ_a, _, hq_a⟩ := intermediate_value_Icc hT.le hq_cont.continuousOn hmem
        exact ⟨τ_a, hq_a⟩
      · have hmem : (0 : ℝ) ∈ Set.Icc (q T) (q 0) := ⟨by linarith, hpos.le⟩
        obtain ⟨τ_a, _, hq_a⟩ := intermediate_value_Icc' hT.le hq_cont.continuousOn hmem
        exact ⟨τ_a, hq_a⟩
  obtain ⟨τ_a, hqa⟩ := hex_zero
  -- Determine `K^4 = (1 - σ)⁻¹` from surjectivity of `τ₂` and `f(τ₂(τ₁)) = K^4 / f(τ₁)`.
  have hq2_le : ∀ τ, (q τ) ^ 2 ≤ σ := fun τ =>
    le_csSup ⟨1, by rintro _ ⟨t, rfl⟩; nlinarith [abs_lt.mp (hq_bd t)]⟩ ⟨τ, rfl⟩
  have hf_le : ∀ τ, f τ ≤ (1 - σ)⁻¹ := fun τ => by
    dsimp only [f]
    exact inv_anti₀ (by linarith) (by linarith [hq2_le τ])
  have hf_ge1 : ∀ τ, 1 ≤ f τ := fun τ => by
    dsimp only [f]
    have h1 : 0 < 1 - (q τ) ^ 2 := by nlinarith [abs_lt.mp (hq_bd τ)]
    rw [one_le_inv₀ h1]
    linarith [sq_nonneg (q τ)]
  have hK4_eq : K ^ 4 = (1 - σ)⁻¹ := by
    apply le_antisymm
    · have h := hdual τ_a
      have hfa : f τ_a = 1 := by simp [f, hqa]
      have h1 : f (τ₂ τ_a) = K ^ 4 := by
        simpa [f, hfa] using h
      linarith [hf_le (τ₂ τ_a)]
    · have h_all_le : ∀ τ, f τ ≤ K ^ 4 := by
        intro τ
        obtain ⟨τ₁, hτ₁⟩ := hτ₂_surj τ
        rw [← hτ₁]
        have h := hdual τ₁
        have hge : 1 ≤ f τ₁ := hf_ge1 τ₁
        calc
          f (τ₂ τ₁) = K ^ 4 / f τ₁ := h
          _ ≤ K ^ 4 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hge
          _ = K ^ 4 := div_one _
      have hq2_per : Function.Periodic (fun τ => (q τ) ^ 2) T := fun τ => by
        dsimp only; rw [hq_anti τ, neg_sq]
      obtain ⟨τ_max, hmax_all⟩ := exists_global_max_of_periodic hT (hq_cont.pow 2) hq2_per
      have hσ_att : σ = (q τ_max) ^ 2 := le_antisymm
        (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hmax_all t))
        (hq2_le τ_max)
      rw [hσ_att]
      exact h_all_le τ_max
  -- Near `τ_a`, `(q'(τ_a))² = Ṽ(σ) > 0`, so `q(τ) ≠ 0` on a punctured neighborhood of `τ_a`.
  have hVσ_pos : 0 < Vtilde σ := Vtilde_pos hσ0 hσ1
  have hq'_a_ne : deriv q τ_a ≠ 0 := by
    have h := (h61_all τ_a).1
    rw [hqa, zero_pow two_ne_zero, Vtilde_zero, sub_zero] at h
    intro h0
    rw [h0] at h
    linarith
  have hq_ne_punct : ∀ᶠ τ in 𝓝[≠] τ_a, q τ ≠ 0 := by
    have hderiv := (hq_diff τ_a).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hev : ∀ᶠ τ in 𝓝[≠] τ_a, slope q τ_a τ ≠ 0 :=
      hslope.eventually_ne hq'_a_ne
    filter_upwards [hev, self_mem_nhdsWithin] with τ hτ hne_a hq0
    apply hτ
    rw [slope_def_field, hq0, hqa, sub_self, zero_div]
  -- Compare `Hfn σ (f τ) / (4 x)` and `Hfn σ (f (τ₂ τ)) / (4 x)` as `τ → τ_a` (`τ ≠ τ_a`).
  let x : ℝ → ℝ := fun τ => (q τ) ^ 2
  have hx_tend : Filter.Tendsto x (𝓝[≠] τ_a) (𝓝 0) := by
    have h : Filter.Tendsto x (𝓝 τ_a) (𝓝 (x τ_a)) := (hq_cont.pow 2).continuousAt.tendsto
    have h2 : Filter.Tendsto x (𝓝[≠] τ_a) (𝓝 (x τ_a)) := h.mono_left nhdsWithin_le_nhds
    have hxa : x τ_a = 0 := by simp [x, hqa]
    rwa [hxa] at h2
  have hrhs_tend : Filter.Tendsto (fun τ => Hfn σ (f τ) / (4 * x τ))
      (𝓝[≠] τ_a) (𝓝 (Vtilde σ)) := by
    have hev_eq : (fun τ => Hfn σ (f τ) / (4 * x τ)) =ᶠ[𝓝[≠] τ_a]
        (fun τ => (Vtilde σ - Vtilde (x τ)) / (1 - x τ)) := by
      filter_upwards [hq_ne_punct] with τ hτ
      have hxpos : 0 < x τ := sq_pos_of_ne_zero hτ
      have h1x : 1 - x τ ≠ 0 := by nlinarith [abs_lt.mp (hq_bd τ)]
      rw [(h61_all τ).2.2]
      dsimp only [x]
      field_simp [hxpos.ne', h1x]
    refine Filter.Tendsto.congr' hev_eq.symm ?_
    have hVx : Filter.Tendsto (fun τ => Vtilde (x τ)) (𝓝[≠] τ_a) (𝓝 0) := by
      have hc : ContinuousAt Vtilde 0 :=
        (claim_sec6_Vtilde_convergent_proved 0 (by norm_num)).2.continuousAt
      have hcomp := hc.tendsto.comp hx_tend
      rw [Vtilde_zero] at hcomp
      exact hcomp
    have hnum : Filter.Tendsto (fun τ => Vtilde σ - Vtilde (x τ)) (𝓝[≠] τ_a) (𝓝 (Vtilde σ - 0)) :=
      tendsto_const_nhds.sub hVx
    have hden : Filter.Tendsto (fun τ => 1 - x τ) (𝓝[≠] τ_a) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hx_tend
    have hdiv := hnum.div hden (by norm_num)
    rw [sub_zero, sub_zero, div_one] at hdiv
    exact hdiv
  have hlhs_tend : Filter.Tendsto (fun τ => Hfn σ (f (τ₂ τ)) / (4 * x τ))
      (𝓝[≠] τ_a) (𝓝 (σ * deriv Vtilde σ)) := by
    let y : ℝ → ℝ := fun τ => (σ - x τ) / (1 - x τ)
    have hev_eq : (fun τ => Hfn σ (f (τ₂ τ)) / (4 * x τ)) =ᶠ[𝓝[≠] τ_a]
        (fun τ => y τ * slope Vtilde σ (y τ)) := by
      filter_upwards [hq_ne_punct] with τ hτ
      have hxpos : 0 < x τ := sq_pos_of_ne_zero hτ
      have h1x : 1 - x τ ≠ 0 := by nlinarith [abs_lt.mp (hq_bd τ)]
      have h1σ : 1 - σ ≠ 0 := by linarith
      have hf2 : f (τ₂ τ) = (1 - x τ) / (1 - σ) := by
        have hd := hdual τ
        dsimp only [f, x] at hd ⊢
        rw [hd, hK4_eq]
        field_simp [h1x, h1σ]
      have hq2_2 : (q (τ₂ τ)) ^ 2 = y τ := by
        have hinv : 1 - (q (τ₂ τ)) ^ 2 = (f (τ₂ τ))⁻¹ := by dsimp [f]; rw [inv_inv]
        rw [hf2, inv_div] at hinv
        dsimp only [y]
        field_simp [h1x] at hinv ⊢
        linarith
      have h1q2_2 : 1 - (q (τ₂ τ)) ^ 2 = (1 - σ) / (1 - x τ) := by
        rw [hq2_2]
        dsimp only [y]
        field_simp [h1x]
        ring
      have hsub : y τ - σ = -((1 - σ) * x τ / (1 - x τ)) := by
        dsimp only [y]
        field_simp [h1x]
        ring
      have hH2 := (h61_all (τ₂ τ)).2.2
      rw [hH2, hq2_2, slope_def_field, hsub]
      have h1y : 1 - y τ = (1 - σ) / (1 - x τ) := by
        dsimp only [y]
        field_simp [h1x]
        ring
      rw [h1y]
      field_simp [hxpos.ne', h1x, h1σ]
      ring
    refine Filter.Tendsto.congr' hev_eq.symm ?_
    have hy_tend : Filter.Tendsto y (𝓝[≠] τ_a) (𝓝 σ) := by
      have hnum : Filter.Tendsto (fun τ => σ - x τ) (𝓝[≠] τ_a) (𝓝 (σ - 0)) :=
        tendsto_const_nhds.sub hx_tend
      have hden : Filter.Tendsto (fun τ => 1 - x τ) (𝓝[≠] τ_a) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hx_tend
      have hdiv := hnum.div hden (by norm_num)
      rw [sub_zero, sub_zero, div_one] at hdiv
      exact hdiv
    have hy_ne : ∀ᶠ τ in 𝓝[≠] τ_a, y τ ≠ σ := by
      filter_upwards [hq_ne_punct] with τ hτ
      have hxpos : 0 < x τ := sq_pos_of_ne_zero hτ
      have h1x : 0 < 1 - x τ := by nlinarith [abs_lt.mp (hq_bd τ)]
      intro heq
      have hsub : y τ - σ = -((1 - σ) * x τ / (1 - x τ)) := by
        dsimp only [y]
        field_simp [h1x.ne']
        ring
      have hneg : -((1 - σ) * x τ / (1 - x τ)) < 0 := by
        have : 0 < (1 - σ) * x τ / (1 - x τ) := div_pos (mul_pos (by linarith) hxpos) h1x
        linarith
      linarith
    have hy_within : Filter.Tendsto y (𝓝[≠] τ_a) (𝓝[≠] σ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend hy_ne
    have hVderiv : HasDerivAt Vtilde (deriv Vtilde σ) σ := by
      have h := (claim_sec6_Vtilde_convergent_proved σ (abs_lt.mpr ⟨by linarith, hσ1⟩)).2
      rwa [← h.deriv] at h
    have hslope : Filter.Tendsto (fun τ => slope Vtilde σ (y τ)) (𝓝[≠] τ_a) (𝓝 (deriv Vtilde σ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hVderiv).comp hy_within
    exact hy_tend.mul hslope
  have hfun_eq : (fun τ => Hfn σ (f (τ₂ τ)) / (4 * x τ)) = (fun τ => Hfn σ (f τ) / (4 * x τ)) := by
    ext τ; rw [h62 τ]
  rw [hfun_eq] at hlhs_tend
  have heq : σ * deriv Vtilde σ = Vtilde σ := tendsto_nhds_unique hlhs_tend hrhs_tend
  have hgap := (slope_gap_proved σ hσ0 hσ1).2.1
  linarith

/-- Hypothesis-parametrized deduction of `∀ θ, asymFn Γ θ = 0` from the outputs of
`claim_sec2_setup_properties`, `prop_4_1_a/b/c`, and `prop_5_2`. Uses 1D time rescaling
`s = √f_min · τ` to normalize `f_min = 1` directly without geometric homothety. -/
theorem asymFn_eq_zero_of_props {Γ : Set Plane}
    (hw_pos : ∀ θ : ℝ, 0 < widthFn Γ θ)
    (hw_per : Function.Periodic (widthFn Γ) Real.pi)
    (hτ_reg : ContDiff ℝ 6 (tauFn Γ))
    (hτ_mono : StrictMono (tauFn Γ))
    (hτ_deriv : ∀ θ : ℝ, deriv (tauFn Γ) θ = (widthFn Γ θ)⁻¹ ^ 2)
    (hq_reg : ContDiff ℝ 3 (asymFn Γ))
    (hq_bd : ∀ θ : ℝ, -1 < asymFn Γ θ ∧ asymFn Γ θ < 1)
    (hq_anti : ∀ θ : ℝ, asymFn Γ (θ + Real.pi) = -asymFn Γ θ)
    (hf_min : 0 < blaschkeMin Γ)
    (hf_eq : ∀ θ : ℝ, blaschkeFn Γ θ = blaschkeMin Γ / (1 - (asymFn Γ θ) ^ 2))
    (hθ2_reg : ContDiff ℝ 4 (conjugateAngle Γ))
    (hθ2_bd : ∀ θ₁ : ℝ, θ₁ < conjugateAngle Γ θ₁ ∧ conjugateAngle Γ θ₁ < θ₁ + Real.pi)
    (h_radon : ∃ K : ℝ, 0 < K ∧ ∀ θ₁ : ℝ,
      deriv (fun θ => tauFn Γ (conjugateAngle Γ θ)) θ₁ / deriv (tauFn Γ) θ₁ =
        blaschkeFn Γ θ₁ / K ^ 2 ∧
      blaschkeFn Γ θ₁ * blaschkeFn Γ (conjugateAngle Γ θ₁) = K ^ 4)
    (h_cons : ∃ K₀ : ℝ, ∀ θ : ℝ, conservedC Γ θ = K₀) :
    ∀ θ : ℝ, asymFn Γ θ = 0 := by
  rcases h_radon with ⟨K, hK, hradon⟩
  rcases h_cons with ⟨K₀, hcons⟩
  -- `tauFn Γ` is a global `C⁶` diffeomorphism with quasi-period `T₀ = tauFn Γ π > 0`.
  set T₀ : ℝ := tauFn Γ Real.pi
  have hτ_zero : tauFn Γ 0 = 0 := by simp [tauFn]
  have hT₀_pos : 0 < T₀ := by
    have := hτ_mono Real.pi_pos
    simpa [T₀, hτ_zero] using this
  have hτ_shift : ∀ θ : ℝ, tauFn Γ (θ + Real.pi) = tauFn Γ θ + T₀ := by
    have hdiff : ∀ θ : ℝ, HasDerivAt (fun t => tauFn Γ (t + Real.pi) - tauFn Γ t) 0 θ := by
      intro θ
      have h1 : HasDerivAt (fun t => tauFn Γ (t + Real.pi)) (deriv (tauFn Γ) (θ + Real.pi)) θ := by
        have h := HasDerivAt.comp (h₂ := tauFn Γ) θ
          (hτ_reg.differentiable (by norm_num) (θ + Real.pi)).hasDerivAt
          ((hasDerivAt_id' θ).add_const Real.pi)
        rwa [mul_one] at h
      have h2 : HasDerivAt (tauFn Γ) (deriv (tauFn Γ) θ) θ :=
        (hτ_reg.differentiable (by norm_num) θ).hasDerivAt
      convert h1.sub h2 using 1
      rw [hτ_deriv (θ + Real.pi), hτ_deriv θ, hw_per θ, sub_self]
    have hconst := is_const_of_deriv_eq_zero
      (fun θ => (hdiff θ).differentiableAt) (fun θ => (hdiff θ).deriv)
    intro θ
    have h := hconst θ 0
    simp only [zero_add, hτ_zero, sub_zero] at h
    dsimp [T₀]
    linarith
  have hτ_nat : ∀ (n : ℕ), tauFn Γ ((n : ℝ) * Real.pi) = (n : ℝ) * T₀ := by
    intro n
    induction n with
    | zero => simp [hτ_zero]
    | succ k ih =>
      push_cast
      rw [show ((k : ℝ) + 1) * Real.pi = (k : ℝ) * Real.pi + Real.pi by ring, hτ_shift, ih]
      ring
  have hτ_neg_nat : ∀ (n : ℕ), tauFn Γ (-((n : ℝ) * Real.pi)) = -((n : ℝ) * T₀) := by
    intro n
    induction n with
    | zero => simp [hτ_zero]
    | succ k ih =>
      push_cast
      have h1 := hτ_shift (-(((k : ℝ) + 1) * Real.pi))
      rw [show -(((k : ℝ) + 1) * Real.pi) + Real.pi = -((k : ℝ) * Real.pi) by ring, ih] at h1
      linarith
  have hτ_surj : Function.Surjective (tauFn Γ) := by
    intro y
    have hcont : Continuous (tauFn Γ) := hτ_reg.continuous
    obtain ⟨n, hn⟩ := exists_nat_gt (|y| / T₀)
    have hyn : |y| < (n : ℝ) * T₀ := (div_lt_iff₀ hT₀_pos).mp hn
    have hlow : tauFn Γ (-((n : ℝ) * Real.pi)) ≤ y := by
      rw [hτ_neg_nat n]
      linarith [neg_abs_le y]
    have hhigh : y ≤ tauFn Γ ((n : ℝ) * Real.pi) := by
      rw [hτ_nat n]
      linarith [le_abs_self y]
    have hle : -((n : ℝ) * Real.pi) ≤ (n : ℝ) * Real.pi := by
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨θ, hθ⟩
  -- Global inverse `θOfTau` of `tauFn Γ`.
  let eτ : ℝ ≃ ℝ := Equiv.ofBijective (tauFn Γ) ⟨hτ_mono.injective, hτ_surj⟩
  let θOfTau : ℝ → ℝ := eτ.symm
  have h_right : ∀ τ, tauFn Γ (θOfTau τ) = τ := eτ.apply_symm_apply
  have h_left : ∀ θ, θOfTau (tauFn Γ θ) = θ := eτ.symm_apply_apply
  have hθOfTau_shift : ∀ τ, θOfTau (τ + T₀) = θOfTau τ + Real.pi := by
    intro τ
    apply hτ_mono.injective
    rw [h_right, hτ_shift, h_right]
  -- `θOfTau` is `C⁶` with `deriv θOfTau τ = (widthFn Γ (θOfTau τ))²`.
  have hθOfTau_reg : ContDiff ℝ 6 θOfTau := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    set θ := θOfTau τ
    have hτ_at : ContDiffAt ℝ 6 (tauFn Γ) θ := hτ_reg.contDiffAt
    have hd_pos : 0 < (widthFn Γ θ)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (hw_pos θ))
    have hderiv_at : HasDerivAt (tauFn Γ) ((widthFn Γ θ)⁻¹ ^ 2) θ := by
      rw [← hτ_deriv θ]
      exact (hτ_reg.differentiable (by norm_num) θ).hasDerivAt
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 ((widthFn Γ θ)⁻¹ ^ 2) hd_pos.ne')
    have hfderiv : HasFDerivAt (tauFn Γ) (f' : ℝ →L[ℝ] ℝ) θ := by
      convert hderiv_at.hasFDerivAt using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut]
    have hloc := hτ_at.to_localInverse hfderiv (by norm_num)
    have hloc_eq : θOfTau =ᶠ[𝓝 τ] hτ_at.localInverse hfderiv (by norm_num) := by
      have hopen : (hτ_at.toOpenPartialHomeomorph (tauFn Γ) hfderiv (by norm_num)).target ∈ 𝓝 τ := by
        have hmem := hτ_at.image_mem_toOpenPartialHomeomorph_target hfderiv (by norm_num)
        rw [show tauFn Γ θ = τ from h_right τ] at hmem
        exact (hτ_at.toOpenPartialHomeomorph (tauFn Γ) hfderiv (by norm_num)).open_target.mem_nhds hmem
      filter_upwards [hopen] with t ht
      have hmap := (hτ_at.toOpenPartialHomeomorph (tauFn Γ) hfderiv (by norm_num)).right_inv ht
      have hcoe : (hτ_at.toOpenPartialHomeomorph (tauFn Γ) hfderiv (by norm_num)).symm t =
          hτ_at.localInverse hfderiv (by norm_num) t := rfl
      rw [hcoe] at hmap
      have hcoe2 : (hτ_at.toOpenPartialHomeomorph (tauFn Γ) hfderiv (by norm_num))
          (hτ_at.localInverse hfderiv (by norm_num) t) =
          tauFn Γ (hτ_at.localInverse hfderiv (by norm_num) t) := rfl
      rw [hcoe2] at hmap
      apply hτ_mono.injective
      rw [h_right t, hmap]
    rw [show tauFn Γ θ = τ from h_right τ] at hloc
    exact hloc.congr_of_eventuallyEq hloc_eq
  have hθOfTau_deriv : ∀ τ, deriv θOfTau τ = (widthFn Γ (θOfTau τ)) ^ 2 := by
    intro τ
    have h1 : HasDerivAt (fun t => tauFn Γ (θOfTau t))
        (deriv (tauFn Γ) (θOfTau τ) * deriv θOfTau τ) τ :=
      (hτ_reg.differentiable (by norm_num) (θOfTau τ)).hasDerivAt.comp τ
        (hθOfTau_reg.differentiable (by norm_num) τ).hasDerivAt
    have h2 : HasDerivAt (fun t => tauFn Γ (θOfTau t)) 1 τ := by
      have hfun : (fun t => tauFn Γ (θOfTau t)) = id := funext h_right
      rw [hfun]
      exact hasDerivAt_id τ
    have heq := h1.unique h2
    rw [hτ_deriv] at heq
    have hw_ne : widthFn Γ (θOfTau τ) ≠ 0 := (hw_pos _).ne'
    field_simp [hw_ne] at heq ⊢
    linarith
  -- Rescale time by `c = √f_min`: `s = c · τ`, `q̃(s) = q(θOfTau(s / c))`, `s₂(s) = c · τ(θ₂(θOfTau(s / c)))`.
  set c : ℝ := Real.sqrt (blaschkeMin Γ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hf_min
  have hc_sq : c ^ 2 = blaschkeMin Γ := Real.sq_sqrt hf_min.le
  set T : ℝ := c * T₀
  have hT_pos : 0 < T := mul_pos hc_pos hT₀_pos
  let q_tilde : ℝ → ℝ := fun s => asymFn Γ (θOfTau (s / c))
  let s₂ : ℝ → ℝ := fun s => c * tauFn Γ (conjugateAngle Γ (θOfTau (s / c)))
  set K_tilde : ℝ := K / c
  have hK_tilde_pos : 0 < K_tilde := div_pos hK hc_pos
  have hq_tilde_reg : ContDiff ℝ 3 q_tilde :=
    hq_reg.comp ((hθOfTau_reg.of_le (by norm_num)).comp (contDiff_id.div_const c))
  have hq_tilde_anti : ∀ s, q_tilde (s + T) = -q_tilde s := by
    intro s
    dsimp only [q_tilde, T]
    rw [show (s + c * T₀) / c = s / c + T₀ by field_simp [hc_pos.ne']]
    rw [hθOfTau_shift, hq_anti]
  have hq_tilde_bd : ∀ s, |q_tilde s| < 1 := fun s => abs_lt.mpr (hq_bd _)
  -- Compute `q̃'` and `q̃''` in terms of `tauDeriv` and `tauDeriv2`.
  have hq_tilde_deriv1 : ∀ s, deriv q_tilde s = c⁻¹ * tauDeriv Γ (asymFn Γ) (θOfTau (s / c)) := by
    intro s
    have h1 : HasDerivAt (fun t => t / c) c⁻¹ s := by
      have h := (hasDerivAt_id' s).div_const c
      rwa [one_div] at h
    have h2 : HasDerivAt (fun t => θOfTau (t / c)) (deriv θOfTau (s / c) * c⁻¹) s :=
      HasDerivAt.comp (h₂ := θOfTau) s (hθOfTau_reg.differentiable (by norm_num) (s / c)).hasDerivAt h1
    have h3 : HasDerivAt q_tilde
        (deriv (asymFn Γ) (θOfTau (s / c)) * (deriv θOfTau (s / c) * c⁻¹)) s :=
      HasDerivAt.comp (h₂ := asymFn Γ) s (hq_reg.differentiable (by norm_num) (θOfTau (s / c))).hasDerivAt h2
    rw [h3.deriv, hθOfTau_deriv, tauDeriv]
    ring
  have hq_tilde_deriv2 : ∀ s,
      deriv (deriv q_tilde) s = c⁻¹ ^ 2 * tauDeriv2 Γ (asymFn Γ) (θOfTau (s / c)) := by
    intro s
    have hfun : deriv q_tilde = fun t => c⁻¹ * tauDeriv Γ (asymFn Γ) (θOfTau (t / c)) :=
      funext hq_tilde_deriv1
    rw [hfun]
    have htd_diff : Differentiable ℝ (tauDeriv Γ (asymFn Γ)) := by
      unfold tauDeriv
      have hw_diff : Differentiable ℝ (widthFn Γ) := by
        have hderiv_τ_diff : Differentiable ℝ (deriv (tauFn Γ)) :=
          ((hτ_reg.of_le (by norm_num : (5 : ℕ∞ω) + 1 ≤ 6)).deriv').differentiable (by norm_num)
        intro θ
        have h1 : DifferentiableAt ℝ (fun t => (deriv (tauFn Γ) t) ^ (-(1 : ℝ) / 2)) θ :=
          (hderiv_τ_diff θ).rpow_const (Or.inl (by
            rw [hτ_deriv θ]; exact (sq_pos_of_pos (inv_pos.mpr (hw_pos θ))).ne'))
        have heq : (fun t => (deriv (tauFn Γ) t) ^ (-(1 : ℝ) / 2)) = widthFn Γ := by
          ext t
          rw [hτ_deriv t, inv_pow, ← Real.rpow_natCast (widthFn Γ t) 2,
            ← Real.rpow_neg (hw_pos t).le, ← Real.rpow_mul (hw_pos t).le]
          norm_num
        rwa [heq] at h1
      have hq'_diff : Differentiable ℝ (deriv (asymFn Γ)) :=
        ((hq_reg.of_le (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).deriv').differentiable (by norm_num)
      exact (hw_diff.pow 2).mul hq'_diff
    have h1 : HasDerivAt (fun t => t / c) c⁻¹ s := by
      have h := (hasDerivAt_id' s).div_const c
      rwa [one_div] at h
    have h2 : HasDerivAt (fun t => θOfTau (t / c)) (deriv θOfTau (s / c) * c⁻¹) s :=
      HasDerivAt.comp (h₂ := θOfTau) s (hθOfTau_reg.differentiable (by norm_num) (s / c)).hasDerivAt h1
    have h3 : HasDerivAt (fun t => tauDeriv Γ (asymFn Γ) (θOfTau (t / c)))
        (deriv (tauDeriv Γ (asymFn Γ)) (θOfTau (s / c)) * (deriv θOfTau (s / c) * c⁻¹)) s :=
      HasDerivAt.comp (h₂ := tauDeriv Γ (asymFn Γ)) s (htd_diff (θOfTau (s / c))).hasDerivAt h2
    rw [(h3.const_mul c⁻¹).deriv, hθOfTau_deriv, tauDeriv2, tauDeriv]
    ring
  have hq_tilde_law : ∀ s, 3 * q_tilde s * deriv (deriv q_tilde) s - (deriv q_tilde s) ^ 2 +
      288 / (1 - (q_tilde s) ^ 2) = K₀ / blaschkeMin Γ := by
    intro s
    rw [hq_tilde_deriv1 s, hq_tilde_deriv2 s]
    have h := hcons (θOfTau (s / c))
    unfold conservedC at h
    dsimp only [q_tilde]
    have h1q : 1 - (asymFn Γ (θOfTau (s / c))) ^ 2 ≠ 0 := by
      nlinarith [hq_bd (θOfTau (s / c))]
    rw [← hc_sq] at h ⊢
    field_simp [hc_pos.ne', h1q] at h ⊢
    linarith
  have hs₂_diff : Differentiable ℝ s₂ := by
    have hθ2_diff : Differentiable ℝ (conjugateAngle Γ) := hθ2_reg.differentiable (by norm_num)
    have hτ_diff : Differentiable ℝ (tauFn Γ) := hτ_reg.differentiable (by norm_num)
    have hθ_diff : Differentiable ℝ θOfTau := hθOfTau_reg.differentiable (by norm_num)
    exact ((hτ_diff.comp (hθ2_diff.comp (hθ_diff.comp (differentiable_id.div_const c)))).const_mul c)
  have hθ2_surj : Function.Surjective (conjugateAngle Γ) := by
    intro y
    have hcont : Continuous (conjugateAngle Γ) := hθ2_reg.continuous
    have hlow : conjugateAngle Γ (y - Real.pi) ≤ y := by
      linarith [(hθ2_bd (y - Real.pi)).2]
    have hhigh : y ≤ conjugateAngle Γ y := (hθ2_bd y).1.le
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
      hcont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨θ, hθ⟩
  have hs₂_surj : Function.Surjective s₂ := by
    intro y
    obtain ⟨θ₂_val, hθ₂_val⟩ := hτ_surj (y / c)
    obtain ⟨θ₁_val, hθ₁_val⟩ := hθ2_surj θ₂_val
    refine ⟨c * tauFn Γ θ₁_val, ?_⟩
    dsimp only [s₂]
    rw [mul_div_cancel_left₀ _ hc_pos.ne', h_left, hθ₁_val, hθ₂_val,
      mul_div_cancel₀ _ hc_pos.ne']
  have hs₂_dual : ∀ s₁, (1 - (q_tilde (s₂ s₁)) ^ 2)⁻¹ =
      K_tilde ^ 4 / (1 - (q_tilde s₁) ^ 2)⁻¹ := by
    intro s₁
    set θ₁ := θOfTau (s₁ / c)
    set θ₂ := conjugateAngle Γ θ₁
    have hq2 : q_tilde (s₂ s₁) = asymFn Γ θ₂ := by
      dsimp only [q_tilde, s₂]
      rw [mul_div_cancel_left₀ _ hc_pos.ne', h_left]
    rw [hq2]
    dsimp only [q_tilde]
    have hf1 := hf_eq θ₁
    have hf2 := hf_eq θ₂
    have hmul := (hradon θ₁).2
    have h1q1 : 1 - (asymFn Γ θ₁) ^ 2 ≠ 0 := by nlinarith [hq_bd θ₁]
    have h1q2 : 1 - (asymFn Γ θ₂) ^ 2 ≠ 0 := by nlinarith [hq_bd θ₂]
    dsimp only [K_tilde]
    rw [hf1, hf2, ← hc_sq] at hmul
    field_simp [hc_pos.ne', h1q1, h1q2] at hmul ⊢
    linarith
  have hs₂_jac : ∀ s₁, deriv s₂ s₁ = (1 - (q_tilde s₁) ^ 2)⁻¹ / K_tilde ^ 2 := by
    intro s₁
    set θ₁ := θOfTau (s₁ / c)
    have hτθ2_diff : Differentiable ℝ (fun θ => tauFn Γ (conjugateAngle Γ θ)) :=
      (hτ_reg.differentiable (by norm_num)).comp (hθ2_reg.differentiable (by norm_num))
    have h1 : HasDerivAt (fun t => t / c) c⁻¹ s₁ := by
      have h := (hasDerivAt_id' s₁).div_const c
      rwa [one_div] at h
    have h2 : HasDerivAt (fun t => θOfTau (t / c)) (deriv θOfTau (s₁ / c) * c⁻¹) s₁ :=
      HasDerivAt.comp (h₂ := θOfTau) s₁ (hθOfTau_reg.differentiable (by norm_num) (s₁ / c)).hasDerivAt h1
    have h3 : HasDerivAt (fun t => tauFn Γ (conjugateAngle Γ (θOfTau (t / c))))
        (deriv (fun θ => tauFn Γ (conjugateAngle Γ θ)) θ₁ * (deriv θOfTau (s₁ / c) * c⁻¹)) s₁ :=
      HasDerivAt.comp (h₂ := fun θ => tauFn Γ (conjugateAngle Γ θ)) s₁ (hτθ2_diff θ₁).hasDerivAt h2
    have h4 := h3.const_mul c
    rw [h4.deriv, hθOfTau_deriv]
    have hjac1 := (hradon θ₁).1
    rw [hτ_deriv θ₁] at hjac1
    have hw_ne : widthFn Γ θ₁ ≠ 0 := (hw_pos θ₁).ne'
    have hK_ne : K ≠ 0 := hK.ne'
    have h1q1 : 1 - (asymFn Γ θ₁) ^ 2 ≠ 0 := by nlinarith [hq_bd θ₁]
    have hf1 := hf_eq θ₁
    dsimp only [q_tilde, K_tilde]
    rw [show θOfTau (s₁ / c) = θ₁ from rfl]
    rw [hf1, ← hc_sq] at hjac1
    field_simp [hc_pos.ne', hw_ne, hK_ne, h1q1] at hjac1 ⊢
    linarith
  have hzero := normalized_q_eq_zero hT_pos hK_tilde_pos hq_tilde_reg hq_tilde_anti hq_tilde_bd
    hq_tilde_law hs₂_diff hs₂_surj hs₂_dual hs₂_jac
  intro θ
  have h := hzero (c * tauFn Γ θ)
  dsimp only [q_tilde] at h
  rwa [mul_div_cancel_left₀ _ hc_pos.ne', h_left] at h

end GKT.Proofs
