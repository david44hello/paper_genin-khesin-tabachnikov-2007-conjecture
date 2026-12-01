/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GKT.Defs.Basic
public import GKT.Defs.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Section 3: Local `C^5` Taylor Invariants (`lem_3_1` and `lem_3_3`)

Proves:
- `lem_3_1_proved`: order-`X³` and order-`X⁵` compatibility (`b₃ / b₂ = a₃ / a₂` and
  `I₅(A) = I₅(B)`) from local commutativity `Y_T(X₁) = Y_T(X₂) → Y_B(X₁) = Y_B(X₂)`.
- `lem_3_3_proved`: unsheared curvature formula for `I₅` in terms of `ρ(0), ρ'(0), ρ''(0), ρ'''(0)`.
-/

open scoped ContDiff Topology

namespace GKT.Proofs

/-! ## Small Calculus Helpers -/

private lemma hasDerivAt_tan_of_cos_ne {r : ℝ} (hr : Real.cos r ≠ 0) :
    HasDerivAt Real.tan (1 / (Real.cos r) ^ 2) r := by
  have hfun : Real.tan = fun t => Real.sin t / Real.cos t := funext Real.tan_eq_sin_div_cos
  rw [hfun]
  have h := (Real.hasDerivAt_sin r).div (Real.hasDerivAt_cos r) hr
  convert h using 1
  have hcs := Real.cos_sq_add_sin_sq r
  field_simp [hr]
  linarith

private lemma contDiffAt_deriv_of_succ {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ContDiffAt ℝ (n : ℕ) (deriv f) x := by
  rcases hf.contDiffOn (m := (n + 1 : ℕ)) le_rfl (by simp) with ⟨U, hU, hcdU⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  have hcd : ContDiffOn ℝ (n + 1 : ℕ) f (Metric.ball x ε) := hcdU.mono hball
  have hd : ContDiffOn ℝ (n : ℕ) (deriv f) (Metric.ball x ε) :=
    hcd.deriv_of_isOpen Metric.isOpen_ball (by norm_cast)
  exact hd.contDiffAt (Metric.ball_mem_nhds x hε)

private lemma contDiffAt_iteratedDeriv_nat {f : ℝ → ℝ} {x : ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ (n + k : ℕ) f x) :
    ContDiffAt ℝ (n : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hf' : ContDiffAt ℝ ((n + k) + 1 : ℕ) f x := by
      convert hf using 1
    have h1 : ContDiffAt ℝ (n + k : ℕ) (deriv f) x := contDiffAt_deriv_of_succ hf'
    have h2 := ih h1
    have heq : iteratedDeriv (k + 1) f = iteratedDeriv k (deriv f) := iteratedDeriv_succ'
    rwa [heq]

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {r : ℝ} {k : ℕ}
    (hf : DifferentiableAt ℝ (iteratedDeriv k f) r) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f r) r := by
  have heq : deriv (iteratedDeriv k f) r = iteratedDeriv (k + 1) f r :=
    (congrFun (iteratedDeriv_succ (f := f) (n := k)) r).symm
  rw [← heq]
  exact hf.hasDerivAt

/-! ## Part 1: Lemma 3.1 (Order-`X³` and Order-`X⁵` Compatibility) -/

/-- Fifth-order Taylor expansion of a `C⁵` function at `0` with `Y 0 = 0`, `Y' 0 = 0`. -/
private lemma taylor5_isLittleO_at_zero {Y : ℝ → ℝ}
    (hY : ContDiffAt ℝ 5 Y 0) (hY0 : Y 0 = 0) (hY1 : deriv Y 0 = 0) :
    let a₂ := iteratedDeriv 2 Y 0 / 2
    let a₃ := iteratedDeriv 3 Y 0 / 6
    let a₄ := iteratedDeriv 4 Y 0 / 24
    let a₅ := iteratedDeriv 5 Y 0 / 120
    (fun x : ℝ => Y x - (a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5)) =o[𝓝 0]
      fun x : ℝ => x ^ 5 := by
  intro a₂ a₃ a₄ a₅
  rcases hY.contDiffOn (m := 5) (by norm_num) (by simp) with ⟨U, hU, hcdU⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  have hIoo_sub : Set.Ioo (-ε) ε ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact abs_lt.mpr hx
  have hcd : ContDiffOn ℝ 5 Y (Set.Ioo (-ε) ε) := hcdU.mono hIoo_sub
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hlo := taylor_isLittleO (convex_Ioo (-ε) ε) h0_mem hcd
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0_mem)] at hlo
  have hiter : ∀ k : ℕ, k ≤ 5 → iteratedDerivWithin k Y (Set.Ioo (-ε) ε) 0 = iteratedDeriv k Y 0 :=
    fun k hk => iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hY.of_le (by norm_cast)) h0_mem
  have hpoly : ∀ x : ℝ, taylorWithinEval Y 5 (Set.Ioo (-ε) ε) 0 x =
      a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 := by
    intro x
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hiter 0 (by omega), hiter 1 (by omega), hiter 2 (by omega),
      hiter 3 (by omega), hiter 4 (by omega), hiter 5 (by omega)]
    simp only [sub_zero, iteratedDeriv_zero, iteratedDeriv_one, hY0, hY1,
      Nat.factorial, Nat.cast_mul, smul_eq_mul, mul_zero,
      zero_add, pow_zero, pow_one]
    dsimp only [a₂, a₃, a₄, a₅]
    ring
  simp_rw [hpoly, sub_zero] at hlo
  exact hlo

/-- Asymptotic expansion of the local involution `ϕ(X) < 0` solving `Y(ϕ(X)) = Y(X)` near `0`. -/
private lemma involution_asymp {Y : ℝ → ℝ}
    (hY : ContDiffAt ℝ 5 Y 0)
    (hY0 : Y 0 = 0) (hY1 : deriv Y 0 = 0)
    (ha2 : 0 < iteratedDeriv 2 Y 0 / 2)
    {ϕ : ℝ → ℝ}
    (hϕ_neg : ∀ᶠ X in 𝓝[>] 0, ϕ X < 0)
    (hϕ_tend : Filter.Tendsto ϕ (𝓝[>] 0) (𝓝 0))
    (hY_eq : ∀ᶠ X in 𝓝[>] 0, Y (ϕ X) = Y X) :
    let a₂ := iteratedDeriv 2 Y 0 / 2
    let a₃ := iteratedDeriv 3 Y 0 / 6
    let a₄ := iteratedDeriv 4 Y 0 / 24
    let a₅ := iteratedDeriv 5 Y 0 / 120
    let c₂ := -(a₃ / a₂)
    let c₃ := -(c₂ ^ 2)
    let c₄ := -2 * (a₃ / a₂) ^ 3 - I5 a₂ a₃ a₄ a₅
    Filter.Tendsto (fun X => (ϕ X + X) / X ^ 2) (𝓝[>] 0) (𝓝 c₂) ∧
    Filter.Tendsto (fun X => (ϕ X + X - c₂ * X ^ 2 - c₃ * X ^ 3) / X ^ 4) (𝓝[>] 0) (𝓝 c₄) := by
  intro a₂ a₃ a₄ a₅ c₂ c₃ c₄
  have ha2_pos : 0 < a₂ := ha2
  let r : ℝ → ℝ := fun x => Y x - (a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5)
  have hr_o : r =o[𝓝 0] fun x : ℝ => x ^ 5 := taylor5_isLittleO_at_zero hY hY0 hY1
  have hr_div5 : Filter.Tendsto (fun x : ℝ => r x / x ^ 5) (𝓝[≠] 0) (𝓝 0) :=
    hr_o.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hY_eq_poly : ∀ x : ℝ, Y x = a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 + r x :=
    fun x => by dsimp [r]; ring
  have hX_pos : ∀ᶠ X : ℝ in 𝓝[>] 0, 0 < X := self_mem_nhdsWithin
  have hX_within_ne : Filter.Tendsto (fun X : ℝ => X) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_mono_left (fun x (hx : 0 < x) => hx.ne') Filter.tendsto_id
  have hX_tend0 : Filter.Tendsto (fun X : ℝ => X) (𝓝[>] 0) (𝓝 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hϕ_within_ne : Filter.Tendsto ϕ (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ϕ hϕ_tend
      (by filter_upwards [hϕ_neg] with X hX; exact hX.ne)
  have hrX_div5 : Filter.Tendsto (fun X : ℝ => r X / X ^ 5) (𝓝[>] 0) (𝓝 0) :=
    hr_div5.comp hX_within_ne
  have hrϕ_div5 : Filter.Tendsto (fun X : ℝ => r (ϕ X) / (ϕ X) ^ 5) (𝓝[>] 0) (𝓝 0) :=
    hr_div5.comp hϕ_within_ne
  -- Step 1: `ϕ(X) / X → -1` as `X → 0⁺`.
  have hY_div2 : Filter.Tendsto (fun x : ℝ => Y x / x ^ 2) (𝓝[≠] 0) (𝓝 a₂) := by
    have hev : (fun x : ℝ => Y x / x ^ 2) =ᶠ[𝓝[≠] 0]
        (fun x : ℝ => a₂ + a₃ * x + a₄ * x ^ 2 + a₅ * x ^ 3 + (r x / x ^ 5) * x ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      rw [hY_eq_poly x]
      field_simp [hx]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hid : Filter.Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 := ((((tendsto_const_nhds (x := a₂)).add (hid.const_mul a₃)).add ((hid.pow 2).const_mul a₄)).add
      ((hid.pow 3).const_mul a₅)).add (hr_div5.mul (hid.pow 3))
    simpa using h1
  have hratio_sq : Filter.Tendsto (fun X : ℝ => (ϕ X / X) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hev : (fun X : ℝ => (ϕ X / X) ^ 2) =ᶠ[𝓝[>] 0]
        (fun X : ℝ => (Y X / X ^ 2) / (Y (ϕ X) / (ϕ X) ^ 2)) := by
      have hYϕ_ne : ∀ᶠ X in 𝓝[>] 0, Y (ϕ X) / (ϕ X) ^ 2 ≠ 0 :=
        (hY_div2.comp hϕ_within_ne).eventually_ne ha2_pos.ne'
      filter_upwards [hX_pos, hϕ_neg, hY_eq, hYϕ_ne] with X hX hϕ hEq hYne
      have hYϕ_ne0 : Y (ϕ X) ≠ 0 := by
        intro h0; apply hYne; simp [h0]
      rw [hEq] at hYϕ_ne0 ⊢
      field_simp [hX.ne', hϕ.ne, hYϕ_ne0]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hdiv := (hY_div2.comp hX_within_ne).div (hY_div2.comp hϕ_within_ne) ha2_pos.ne'
    rw [div_self ha2_pos.ne'] at hdiv
    exact hdiv
  have hratio : Filter.Tendsto (fun X : ℝ => ϕ X / X) (𝓝[>] 0) (𝓝 (-1)) := by
    have habs : Filter.Tendsto (fun X : ℝ => -(Real.sqrt ((ϕ X / X) ^ 2))) (𝓝[>] 0) (𝓝 (-1)) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hratio_sq).neg
      simpa using h
    refine Filter.Tendsto.congr' ?_ habs
    filter_upwards [hX_pos, hϕ_neg] with X hX hϕ
    have hneg : ϕ X / X < 0 := div_neg_of_neg_of_pos hϕ hX
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg, neg_neg]
  -- Step 2: `u(X) / X² → c₂ = -a₃ / a₂`, where `u(X) = ϕ(X) + X`.
  let u : ℝ → ℝ := fun X => ϕ X + X
  have hu_div1 : Filter.Tendsto (fun X : ℝ => u X / X) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun X : ℝ => u X / X) =ᶠ[𝓝[>] 0] (fun X : ℝ => ϕ X / X + 1) := by
      filter_upwards [hX_pos] with X hX
      dsimp [u]
      field_simp [hX.ne']
    refine Filter.Tendsto.congr' hev.symm ?_
    have h := hratio.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  have hu_div2 : Filter.Tendsto (fun X : ℝ => u X / X ^ 2) (𝓝[>] 0) (𝓝 c₂) := by
    have hden_tend : Filter.Tendsto (fun X : ℝ => a₂ * (-2 + u X / X)) (𝓝[>] 0) (𝓝 (-2 * a₂)) := by
      have h := ((tendsto_const_nhds (x := (-2 : ℝ))).add hu_div1).const_mul a₂
      convert h using 1; ring
    have hden_ne : ∀ᶠ X in 𝓝[>] 0, a₂ * (-2 + u X / X) ≠ 0 :=
      hden_tend.eventually_ne (by linarith [ha2_pos])
    let num2 : ℝ → ℝ := fun X =>
      -(a₃ * ((ϕ X / X) ^ 3 - 1)
        + a₄ * X * ((ϕ X / X) ^ 4 - 1)
        + a₅ * X ^ 2 * ((ϕ X / X) ^ 5 - 1)
        + (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X / X) ^ 5 * X ^ 2
        - (r X / X ^ 5) * X ^ 2)
    have hev : (fun X : ℝ => u X / X ^ 2) =ᶠ[𝓝[>] 0]
        (fun X : ℝ => num2 X / (a₂ * (-2 + u X / X))) := by
      filter_upwards [hX_pos, hϕ_neg, hY_eq, hden_ne] with X hX hϕ hEq hdn
      have hpoly := hEq
      rw [hY_eq_poly (ϕ X), hY_eq_poly X] at hpoly
      have hϕ_eq : ϕ X = -X + u X := by dsimp [u]; ring
      have hsq : (ϕ X) ^ 2 - X ^ 2 = u X * (-2 * X + u X) := by rw [hϕ_eq]; ring
      have hmain : a₂ * (u X / X ^ 2) * (-2 + u X / X) = num2 X := by
        dsimp [num2]
        field_simp [hX.ne', hϕ.ne] at hpoly ⊢
        nlinarith [hpoly, hsq]
      rw [eq_div_iff hdn]
      linarith
    refine Filter.Tendsto.congr' hev.symm ?_
    have hnum_tend : Filter.Tendsto num2 (𝓝[>] 0) (𝓝 (2 * a₃)) := by
      have ht1 : Filter.Tendsto (fun X => a₃ * ((ϕ X / X) ^ 3 - 1)) (𝓝[>] 0) (𝓝 (-2 * a₃)) := by
        have h := ((hratio.pow 3).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul a₃
        convert h using 1; norm_num; ring
      have ht2 : Filter.Tendsto (fun X => a₄ * X * ((ϕ X / X) ^ 4 - 1)) (𝓝[>] 0) (𝓝 0) := by
        have h := (hX_tend0.const_mul a₄).mul ((hratio.pow 4).sub (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using h
      have ht3 : Filter.Tendsto (fun X => a₅ * X ^ 2 * ((ϕ X / X) ^ 5 - 1)) (𝓝[>] 0) (𝓝 0) := by
        have h := ((hX_tend0.pow 2).const_mul a₅).mul ((hratio.pow 5).sub (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using h
      have ht4 : Filter.Tendsto (fun X => (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X / X) ^ 5 * X ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h := (hrϕ_div5.mul (hratio.pow 5)).mul (hX_tend0.pow 2)
        simpa using h
      have ht5 : Filter.Tendsto (fun X => (r X / X ^ 5) * X ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h := hrX_div5.mul (hX_tend0.pow 2)
        simpa using h
      have htot := (((ht1.add ht2).add ht3).add ht4).sub ht5 |>.neg
      convert htot using 1; ring
    have hdiv := hnum_tend.div hden_tend (by linarith [ha2_pos])
    convert hdiv using 1
    dsimp [c₂]
    field_simp [ha2_pos.ne']
  -- Step 3: `v(X) / X³ → c₃ = -c₂²`, where `v(X) = ϕ(X) + X - c₂ X²`.
  let v : ℝ → ℝ := fun X => ϕ X + X - c₂ * X ^ 2
  have hv_div2 : Filter.Tendsto (fun X : ℝ => v X / X ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun X : ℝ => v X / X ^ 2) =ᶠ[𝓝[>] 0] (fun X : ℝ => u X / X ^ 2 - c₂) := by
      filter_upwards [hX_pos] with X hX
      dsimp [v, u]
      field_simp [hX.ne']
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using hu_div2.sub (tendsto_const_nhds (x := c₂))
  have hv1 : Filter.Tendsto (fun X : ℝ => v X / X) (𝓝[>] 0) (𝓝 0) := by
    have hev1 : (fun X : ℝ => v X / X) =ᶠ[𝓝[>] 0] (fun X : ℝ => (v X / X ^ 2) * X) := by
      filter_upwards [hX_pos] with X hX; field_simp [hX.ne']
    refine Filter.Tendsto.congr' hev1.symm ?_
    simpa using hv_div2.mul hX_tend0
  have hv_div3 : Filter.Tendsto (fun X : ℝ => v X / X ^ 3) (𝓝[>] 0) (𝓝 c₃) := by
    have hden_tend : Filter.Tendsto (fun X : ℝ => a₂ * (-2 + 2 * c₂ * X + v X / X))
        (𝓝[>] 0) (𝓝 (-2 * a₂)) := by
      have h := (((tendsto_const_nhds (x := (-2 : ℝ))).add (hX_tend0.const_mul (2 * c₂))).add hv1).const_mul a₂
      convert h using 1; ring
    have hden_ne : ∀ᶠ X in 𝓝[>] 0, a₂ * (-2 + 2 * c₂ * X + v X / X) ≠ 0 :=
      hden_tend.eventually_ne (by linarith [ha2_pos])
    let num3 : ℝ → ℝ := fun X =>
      -(a₂ * c₂ ^ 2
        + a₃ * (3 * c₂ - 3 * c₂ ^ 2 * X + c₂ ^ 3 * X ^ 2
            + (v X / X ^ 2) * (3 * (-1 + c₂ * X) ^ 2 + 3 * (-1 + c₂ * X) * (v X / X) + (v X / X) ^ 2))
        + a₄ * ((ϕ X / X) ^ 4 - 1)
        + a₅ * X * ((ϕ X / X) ^ 5 - 1)
        + (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X / X) ^ 5 * X
        - (r X / X ^ 5) * X)
    have ha3_eq : a₃ = -a₂ * c₂ := by
      dsimp [c₂]; field_simp [ha2_pos.ne']
    have hev : (fun X : ℝ => v X / X ^ 3) =ᶠ[𝓝[>] 0]
        (fun X : ℝ => num3 X / (a₂ * (-2 + 2 * c₂ * X + v X / X))) := by
      filter_upwards [hX_pos, hϕ_neg, hY_eq, hden_ne] with X hX hϕ hEq hdn
      have hpoly := hEq
      rw [hY_eq_poly (ϕ X), hY_eq_poly X] at hpoly
      have hϕ_eq : ϕ X = -X + c₂ * X ^ 2 + v X := by dsimp [v]; ring
      have hmain : a₂ * (v X / X ^ 3) * (-2 + 2 * c₂ * X + v X / X) = num3 X := by
        dsimp [num3]
        have hrϕ : r (ϕ X) = (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X) ^ 5 := by field_simp [hϕ.ne]
        have hrX : r X = (r X / X ^ 5) * X ^ 5 := by field_simp [hX.ne']
        rw [hrϕ, hrX] at hpoly
        field_simp [hX.ne', hϕ.ne] at hpoly ⊢
        rw [hϕ_eq, ha3_eq] at hpoly ⊢
        linear_combination hpoly
      rw [eq_div_iff hdn]
      linarith
    refine Filter.Tendsto.congr' hev.symm ?_
    have hnum_tend : Filter.Tendsto num3 (𝓝[>] 0) (𝓝 (-(a₂ * c₂ ^ 2 + 3 * a₃ * c₂))) := by
      have hlin : Filter.Tendsto (fun X : ℝ => -1 + c₂ * X) (𝓝[>] 0) (𝓝 (-1)) := by
        have h := (tendsto_const_nhds (x := (-1 : ℝ))).add (hX_tend0.const_mul c₂)
        convert h using 1; ring
      have ht_v : Filter.Tendsto (fun X : ℝ =>
          (v X / X ^ 2) * (3 * (-1 + c₂ * X) ^ 2 + 3 * (-1 + c₂ * X) * (v X / X) + (v X / X) ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have hfac := (((hlin.pow 2).const_mul 3).add ((hlin.const_mul 3).mul hv1)).add (hv1.pow 2)
        have h := hv_div2.mul hfac
        rw [zero_mul] at h
        exact h
      have ht_a3 : Filter.Tendsto (fun X : ℝ =>
          a₃ * (3 * c₂ - 3 * c₂ ^ 2 * X + c₂ ^ 3 * X ^ 2
            + (v X / X ^ 2) * (3 * (-1 + c₂ * X) ^ 2 + 3 * (-1 + c₂ * X) * (v X / X) + (v X / X) ^ 2)))
          (𝓝[>] 0) (𝓝 (3 * a₃ * c₂)) := by
        have h1 := ((tendsto_const_nhds (x := 3 * c₂)).sub (hX_tend0.const_mul (3 * c₂ ^ 2))).add
          ((hX_tend0.pow 2).const_mul (c₂ ^ 3))
        have h2 := (h1.add ht_v).const_mul a₃
        convert h2 using 1; ring
      have ht_a4 : Filter.Tendsto (fun X => a₄ * ((ϕ X / X) ^ 4 - 1)) (𝓝[>] 0) (𝓝 0) := by
        have h := ((hratio.pow 4).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul a₄
        convert h using 1; norm_num
      have ht_a5 : Filter.Tendsto (fun X => a₅ * X * ((ϕ X / X) ^ 5 - 1)) (𝓝[>] 0) (𝓝 0) := by
        have h := (hX_tend0.const_mul a₅).mul ((hratio.pow 5).sub (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using h
      have ht_r1 : Filter.Tendsto (fun X => (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X / X) ^ 5 * X) (𝓝[>] 0) (𝓝 0) := by
        have h := (hrϕ_div5.mul (hratio.pow 5)).mul hX_tend0
        simpa using h
      have ht_r2 : Filter.Tendsto (fun X => (r X / X ^ 5) * X) (𝓝[>] 0) (𝓝 0) := by
        simpa using hrX_div5.mul hX_tend0
      have htot := (((((tendsto_const_nhds (x := a₂ * c₂ ^ 2)).add ht_a3).add ht_a4).add ht_a5).add ht_r1).sub ht_r2 |>.neg
      convert htot using 1; ring
    have hdiv := hnum_tend.div hden_tend (by linarith [ha2_pos])
    convert hdiv using 1
    dsimp [c₃]
    rw [ha3_eq]
    field_simp [ha2_pos.ne']
    ring
  -- Step 4: `w(X) / X⁴ → c₄`, where `w(X) = ϕ(X) + X - c₂ X² - c₃ X³`.
  let w : ℝ → ℝ := fun X => ϕ X + X - c₂ * X ^ 2 - c₃ * X ^ 3
  have hw_div3 : Filter.Tendsto (fun X : ℝ => w X / X ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun X : ℝ => w X / X ^ 3) =ᶠ[𝓝[>] 0] (fun X : ℝ => v X / X ^ 3 - c₃) := by
      filter_upwards [hX_pos] with X hX
      dsimp [w, v]
      field_simp [hX.ne']
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using hv_div3.sub (tendsto_const_nhds (x := c₃))
  have hw_div2 : Filter.Tendsto (fun X : ℝ => w X / X ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun X : ℝ => w X / X ^ 2) =ᶠ[𝓝[>] 0] (fun X : ℝ => (w X / X ^ 3) * X) := by
      filter_upwards [hX_pos] with X hX; field_simp [hX.ne']
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using hw_div3.mul hX_tend0
  have hw_div1 : Filter.Tendsto (fun X : ℝ => w X / X) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun X : ℝ => w X / X) =ᶠ[𝓝[>] 0] (fun X : ℝ => (w X / X ^ 2) * X) := by
      filter_upwards [hX_pos] with X hX; field_simp [hX.ne']
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using hw_div2.mul hX_tend0
  have hw_div4 : Filter.Tendsto (fun X : ℝ => w X / X ^ 4) (𝓝[>] 0) (𝓝 c₄) := by
    have hden_tend : Filter.Tendsto (fun X : ℝ => a₂ * (-2 + 2 * c₂ * X + 2 * c₃ * X ^ 2 + w X / X))
        (𝓝[>] 0) (𝓝 (-2 * a₂)) := by
      have h := ((((tendsto_const_nhds (x := (-2 : ℝ))).add (hX_tend0.const_mul (2 * c₂))).add
        ((hX_tend0.pow 2).const_mul (2 * c₃))).add hw_div1).const_mul a₂
      convert h using 1; ring
    have hden_ne : ∀ᶠ X in 𝓝[>] 0, a₂ * (-2 + 2 * c₂ * X + 2 * c₃ * X ^ 2 + w X / X) ≠ 0 :=
      hden_tend.eventually_ne (by linarith [ha2_pos])
    let q3 : ℝ → ℝ := fun X => -1 + c₂ * X + c₃ * X ^ 2
    let num4 : ℝ → ℝ := fun X =>
      -(a₂ * (2 * c₂ * c₃ + c₃ ^ 2 * X)
        + a₃ * (3 * c₃ - 3 * c₂ ^ 2 + (c₂ ^ 3 - 6 * c₂ * c₃) * X + 3 * (c₂ ^ 2 * c₃ - c₃ ^ 2) * X ^ 2
            + 3 * c₂ * c₃ ^ 2 * X ^ 3 + c₃ ^ 3 * X ^ 4
            + (w X / X ^ 3) * (3 * (q3 X) ^ 2 + 3 * q3 X * (w X / X) + (w X / X) ^ 2))
        + a₄ * (-4 * c₂ + (6 * c₂ ^ 2 - 4 * c₃) * X + (12 * c₂ * c₃ - 4 * c₂ ^ 3) * X ^ 2
            + (c₂ ^ 4 - 12 * c₂ ^ 2 * c₃ + 6 * c₃ ^ 2) * X ^ 3
            + (4 * c₂ ^ 3 * c₃ - 12 * c₂ * c₃ ^ 2) * X ^ 4
            + (6 * c₂ ^ 2 * c₃ ^ 2 - 4 * c₃ ^ 3) * X ^ 5
            + 4 * c₂ * c₃ ^ 3 * X ^ 6 + c₃ ^ 4 * X ^ 7
            + (w X / X ^ 2) * (4 * (q3 X) ^ 3 + 6 * (q3 X) ^ 2 * (w X / X)
                + 4 * q3 X * (w X / X) ^ 2 + (w X / X) ^ 3))
        + a₅ * ((ϕ X / X) ^ 5 - 1)
        + (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X / X) ^ 5
        - (r X / X ^ 5))
    have ha3_eq : a₃ = -a₂ * c₂ := by
      dsimp [c₂]; field_simp [ha2_pos.ne']
    have hc3_eq : c₃ = -(c₂ ^ 2) := rfl
    have hev : (fun X : ℝ => w X / X ^ 4) =ᶠ[𝓝[>] 0]
        (fun X : ℝ => num4 X / (a₂ * (-2 + 2 * c₂ * X + 2 * c₃ * X ^ 2 + w X / X))) := by
      filter_upwards [hX_pos, hϕ_neg, hY_eq, hden_ne] with X hX hϕ hEq hdn
      have hpoly := hEq
      rw [hY_eq_poly (ϕ X), hY_eq_poly X] at hpoly
      have hϕ_eq : ϕ X = -X + c₂ * X ^ 2 + c₃ * X ^ 3 + w X := by dsimp [w]; ring
      have hmain : a₂ * (w X / X ^ 4) * (-2 + 2 * c₂ * X + 2 * c₃ * X ^ 2 + w X / X) = num4 X := by
        dsimp [num4, q3]
        have hrϕ : r (ϕ X) = (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X) ^ 5 := by field_simp [hϕ.ne]
        have hrX : r X = (r X / X ^ 5) * X ^ 5 := by field_simp [hX.ne']
        rw [hrϕ, hrX] at hpoly
        field_simp [hX.ne', hϕ.ne] at hpoly ⊢
        rw [hϕ_eq, ha3_eq, hc3_eq] at hpoly ⊢
        linear_combination hpoly
      rw [eq_div_iff hdn]
      linarith
    refine Filter.Tendsto.congr' hev.symm ?_
    have hq3_tend : Filter.Tendsto q3 (𝓝[>] 0) (𝓝 (-1)) := by
      have h := ((tendsto_const_nhds (x := (-1 : ℝ))).add (hX_tend0.const_mul c₂)).add
        ((hX_tend0.pow 2).const_mul c₃)
      convert h using 1; ring
    have ht1 : Filter.Tendsto (fun X => a₂ * (2 * c₂ * c₃ + c₃ ^ 2 * X)) (𝓝[>] 0) (𝓝 (2 * a₂ * c₂ * c₃)) := by
      have h := ((tendsto_const_nhds (x := 2 * c₂ * c₃)).add (hX_tend0.const_mul (c₃ ^ 2))).const_mul a₂
      convert h using 1; ring
    have ht2 : Filter.Tendsto (fun X =>
        a₃ * (3 * c₃ - 3 * c₂ ^ 2 + (c₂ ^ 3 - 6 * c₂ * c₃) * X + 3 * (c₂ ^ 2 * c₃ - c₃ ^ 2) * X ^ 2
            + 3 * c₂ * c₃ ^ 2 * X ^ 3 + c₃ ^ 3 * X ^ 4
            + (w X / X ^ 3) * (3 * (q3 X) ^ 2 + 3 * q3 X * (w X / X) + (w X / X) ^ 2)))
        (𝓝[>] 0) (𝓝 (a₃ * (3 * c₃ - 3 * c₂ ^ 2))) := by
      have hw_term : Filter.Tendsto (fun X =>
          (w X / X ^ 3) * (3 * (q3 X) ^ 2 + 3 * q3 X * (w X / X) + (w X / X) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hfac := (((hq3_tend.pow 2).const_mul 3).add ((hq3_tend.const_mul 3).mul hw_div1)).add
          (hw_div1.pow 2)
        have h := hw_div3.mul hfac; rw [zero_mul] at h; exact h
      have hpol := (((((tendsto_const_nhds (x := 3 * c₃ - 3 * c₂ ^ 2)).add
        (hX_tend0.const_mul (c₂ ^ 3 - 6 * c₂ * c₃))).add
        ((hX_tend0.pow 2).const_mul (3 * (c₂ ^ 2 * c₃ - c₃ ^ 2)))).add
        ((hX_tend0.pow 3).const_mul (3 * c₂ * c₃ ^ 2))).add
        ((hX_tend0.pow 4).const_mul (c₃ ^ 3))).add hw_term
      have h := hpol.const_mul a₃
      convert h using 1; ring
    have ht3 : Filter.Tendsto (fun X =>
        a₄ * (-4 * c₂ + (6 * c₂ ^ 2 - 4 * c₃) * X + (12 * c₂ * c₃ - 4 * c₂ ^ 3) * X ^ 2
            + (c₂ ^ 4 - 12 * c₂ ^ 2 * c₃ + 6 * c₃ ^ 2) * X ^ 3
            + (4 * c₂ ^ 3 * c₃ - 12 * c₂ * c₃ ^ 2) * X ^ 4
            + (6 * c₂ ^ 2 * c₃ ^ 2 - 4 * c₃ ^ 3) * X ^ 5
            + 4 * c₂ * c₃ ^ 3 * X ^ 6 + c₃ ^ 4 * X ^ 7
            + (w X / X ^ 2) * (4 * (q3 X) ^ 3 + 6 * (q3 X) ^ 2 * (w X / X)
                + 4 * q3 X * (w X / X) ^ 2 + (w X / X) ^ 3)))
        (𝓝[>] 0) (𝓝 (-4 * a₄ * c₂)) := by
      have hw_term : Filter.Tendsto (fun X =>
          (w X / X ^ 2) * (4 * (q3 X) ^ 3 + 6 * (q3 X) ^ 2 * (w X / X)
              + 4 * q3 X * (w X / X) ^ 2 + (w X / X) ^ 3)) (𝓝[>] 0) (𝓝 0) := by
        have hfac := ((((hq3_tend.pow 3).const_mul 4).add (((hq3_tend.pow 2).const_mul 6).mul hw_div1)).add
          ((hq3_tend.const_mul 4).mul (hw_div1.pow 2))).add (hw_div1.pow 3)
        have h := hw_div2.mul hfac; rw [zero_mul] at h; exact h
      have hpol := ((((((((tendsto_const_nhds (x := -4 * c₂)).add
        (hX_tend0.const_mul (6 * c₂ ^ 2 - 4 * c₃))).add
        ((hX_tend0.pow 2).const_mul (12 * c₂ * c₃ - 4 * c₂ ^ 3))).add
        ((hX_tend0.pow 3).const_mul (c₂ ^ 4 - 12 * c₂ ^ 2 * c₃ + 6 * c₃ ^ 2))).add
        ((hX_tend0.pow 4).const_mul (4 * c₂ ^ 3 * c₃ - 12 * c₂ * c₃ ^ 2))).add
        ((hX_tend0.pow 5).const_mul (6 * c₂ ^ 2 * c₃ ^ 2 - 4 * c₃ ^ 3))).add
        ((hX_tend0.pow 6).const_mul (4 * c₂ * c₃ ^ 3))).add
        ((hX_tend0.pow 7).const_mul (c₃ ^ 4))).add hw_term
      have h := hpol.const_mul a₄
      convert h using 1; ring
    have ht4 : Filter.Tendsto (fun X => a₅ * ((ϕ X / X) ^ 5 - 1)) (𝓝[>] 0) (𝓝 (-2 * a₅)) := by
      have h := ((hratio.pow 5).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul a₅
      convert h using 1; norm_num; ring
    have ht5 : Filter.Tendsto (fun X => (r (ϕ X) / (ϕ X) ^ 5) * (ϕ X / X) ^ 5) (𝓝[>] 0) (𝓝 0) := by
      simpa using hrϕ_div5.mul (hratio.pow 5)
    have hnum_tend : Filter.Tendsto num4 (𝓝[>] 0)
        (𝓝 (-(2 * a₂ * c₂ * c₃ + a₃ * (3 * c₃ - 3 * c₂ ^ 2) + (-4 * a₄ * c₂) + (-2 * a₅)))) := by
      have htot := ((((ht1.add ht2).add ht3).add ht4).add ht5).sub hrX_div5 |>.neg
      convert htot using 1; ring
    have hdiv := hnum_tend.div hden_tend (by linarith [ha2_pos])
    convert hdiv using 1
    dsimp [c₄, c₃, c₂, I5]
    field_simp [ha2_pos.ne']
    ring
  exact ⟨hu_div2, hw_div4⟩

/-- **Lemma 3.1 (Order-`X³` and order-`X⁵` compatibility).** -/
theorem lem_3_1_proved {Y_T Y_B : ℝ → ℝ}
    (hT : ContDiffAt ℝ 5 Y_T 0) (hB : ContDiffAt ℝ 5 Y_B 0)
    (hT0 : Y_T 0 = 0) (hT1 : deriv Y_T 0 = 0)
    (hB0 : Y_B 0 = 0) (hB1 : deriv Y_B 0 = 0)
    (ha2 : 0 < iteratedDeriv 2 Y_T 0 / 2)
    (hb2 : 0 < iteratedDeriv 2 Y_B 0 / 2)
    (hcomm : ∃ δ : ℝ, 0 < δ ∧ ∀ X₁ X₂ : ℝ, |X₁| < δ → |X₂| < δ →
      Y_T X₁ = Y_T X₂ → Y_B X₁ = Y_B X₂) :
    let a₂ := iteratedDeriv 2 Y_T 0 / 2
    let a₃ := iteratedDeriv 3 Y_T 0 / 6
    let a₄ := iteratedDeriv 4 Y_T 0 / 24
    let a₅ := iteratedDeriv 5 Y_T 0 / 120
    let b₂ := iteratedDeriv 2 Y_B 0 / 2
    let b₃ := iteratedDeriv 3 Y_B 0 / 6
    let b₄ := iteratedDeriv 4 Y_B 0 / 24
    let b₅ := iteratedDeriv 5 Y_B 0 / 120
    b₃ / b₂ = a₃ / a₂ ∧ I5 a₂ a₃ a₄ a₅ = I5 b₂ b₃ b₄ b₅ := by
  intro a₂ a₃ a₄ a₅ b₂ b₃ b₄ b₅
  rcases hcomm with ⟨δ, hδ, hcomm_eq⟩
  rcases hT.contDiffOn (m := 5) (by norm_num) (by simp) with ⟨U, hU, hcdU⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε₀, hε₀, hball⟩
  have hY_cont_at : ContinuousAt (iteratedDeriv 2 Y_T) 0 :=
    (contDiffAt_iteratedDeriv_nat (n := 3) (k := 2) (by simpa using hT)).continuousAt
  have hY2_pos0 : 0 < iteratedDeriv 2 Y_T 0 := by linarith
  have hnhds_pos : ∀ᶠ x in 𝓝 0, 0 < iteratedDeriv 2 Y_T x :=
    hY_cont_at.eventually (isOpen_Ioi.mem_nhds hY2_pos0)
  rcases Metric.eventually_nhds_iff.mp hnhds_pos with ⟨ε₁, hε₁, hball1⟩
  let ε : ℝ := min (min ε₀ ε₁) δ / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt_δ : ε < δ := by
    have : min (min ε₀ ε₁) δ ≤ δ := min_le_right _ _
    dsimp [ε]; linarith
  have hε_lt_ε₀ : ε < ε₀ := by
    have : min (min ε₀ ε₁) δ ≤ ε₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [ε]; linarith
  have hε_lt_ε₁ : ε < ε₁ := by
    have : min (min ε₀ ε₁) δ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [ε]; linarith
  have hIcc_sub : Set.Icc (-ε) ε ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hε_lt_ε₀]
  have hY_cont : ContinuousOn Y_T (Set.Icc (-ε) ε) :=
    (hcdU.mono hIcc_sub).continuousOn
  have hY2_pos_Icc : ∀ x ∈ Set.Icc (-ε) ε, 0 < iteratedDeriv 2 Y_T x := by
    intro x hx
    apply hball1
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hε_lt_ε₁]
  have hY'_mono : StrictMonoOn (deriv Y_T) (Set.Icc (-ε) ε) := by
    have hIoo_open : IsOpen (Set.Ioo (-ε₀) ε₀) := isOpen_Ioo
    have hIoo_sub : Set.Ioo (-ε₀) ε₀ ⊆ U := by
      intro x hx; apply hball; rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hx
    have hcd_Ioo : ContDiffOn ℝ 5 Y_T (Set.Ioo (-ε₀) ε₀) := hcdU.mono hIoo_sub
    have hcd1 : ContDiffOn ℝ 4 (deriv Y_T) (Set.Ioo (-ε₀) ε₀) :=
      hcd_Ioo.deriv_of_isOpen hIoo_open (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)
    have hIcc_in_Ioo : Set.Icc (-ε) ε ⊆ Set.Ioo (-ε₀) ε₀ := fun x hx =>
      ⟨by linarith [hx.1, hε_lt_ε₀], by linarith [hx.2, hε_lt_ε₀]⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc (-ε) ε) (hcd1.continuousOn.mono hIcc_in_Ioo) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hpos := hY2_pos_Icc x ⟨hx.1.le, hx.2.le⟩
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hpos
  have hY_anti_neg : StrictAntiOn Y_T (Set.Icc (-ε) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-ε) 0)
      (hY_cont.mono (Set.Icc_subset_Icc_right hε_pos.le)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hlt := hY'_mono ⟨hx.1.le, by linarith [hx.2, hε_pos]⟩ ⟨by linarith [hε_pos], hε_pos.le⟩ hx.2
    rwa [hT1] at hlt
  have hY_mono_pos : StrictMonoOn Y_T (Set.Icc 0 ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
      (hY_cont.mono (Set.Icc_subset_Icc_left (by linarith))) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hgt := hY'_mono ⟨by linarith [hε_pos], hε_pos.le⟩ ⟨by linarith [hx.1, hε_pos], hx.2.le⟩ hx.1
    rwa [hT1] at hgt
  have hY_neg_pos : 0 < Y_T (-ε) := by
    have h := hY_anti_neg ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    rwa [hT0] at h
  have hsmall_X : ∀ᶠ X in 𝓝[>] 0, X < ε ∧ Y_T X < Y_T (-ε) := by
    have hcont0 : ContinuousAt Y_T 0 := hT.continuousAt
    have h1 : ∀ᶠ X in 𝓝[>] 0, X < ε :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_pos) (fun _ h => h.2)
    have h2 : ∀ᶠ X in 𝓝[>] 0, Y_T X < Y_T (-ε) :=
      (hcont0.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (isOpen_Iio.mem_nhds (by rwa [hT0]))
    exact h1.and h2
  have hex_ϕ : ∀ X : ℝ, 0 < X → X < ε → Y_T X < Y_T (-ε) →
      ∃ y ∈ Set.Ioo (-ε) 0, Y_T y = Y_T X := by
    intro X hX0 hXε hYX_lt
    have hYX_pos : 0 < Y_T X := by
      have h := hY_mono_pos ⟨le_rfl, hε_pos.le⟩ ⟨hX0.le, hXε.le⟩ hX0
      rwa [hT0] at h
    have hmem : Y_T X ∈ Set.Icc (Y_T 0) (Y_T (-ε)) := by
      rw [hT0]; exact ⟨hYX_pos.le, hYX_lt.le⟩
    obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc' (by linarith : -ε ≤ 0)
      (hY_cont.mono (Set.Icc_subset_Icc_right hε_pos.le)) hmem
    have hy_gt : -ε < y := lt_of_le_of_ne hy_Icc.1 (by
      intro h; rw [← h] at hy_eq; linarith)
    have hy_lt : y < 0 := lt_of_le_of_ne hy_Icc.2 (by
      intro h; rw [h, hT0] at hy_eq; linarith)
    exact ⟨y, ⟨hy_gt, hy_lt⟩, hy_eq⟩
  classical
  let ϕ : ℝ → ℝ := fun X =>
    if h : 0 < X ∧ X < ε ∧ Y_T X < Y_T (-ε) then
      Classical.choose (hex_ϕ X h.1 h.2.1 h.2.2)
    else 0
  have hϕ_spec : ∀ᶠ X in 𝓝[>] 0, ϕ X ∈ Set.Ioo (-ε) 0 ∧ Y_T (ϕ X) = Y_T X := by
    filter_upwards [self_mem_nhdsWithin, hsmall_X] with X (hX : 0 < X) hsm
    have hcond : 0 < X ∧ X < ε ∧ Y_T X < Y_T (-ε) := ⟨hX, hsm.1, hsm.2⟩
    simp only [ϕ, hcond]
    exact Classical.choose_spec (hex_ϕ X hcond.1 hcond.2.1 hcond.2.2)
  have hϕ_neg : ∀ᶠ X in 𝓝[>] 0, ϕ X < 0 := hϕ_spec.mono (fun _ h => h.1.2)
  have hYT_eq : ∀ᶠ X in 𝓝[>] 0, Y_T (ϕ X) = Y_T X := hϕ_spec.mono (fun _ h => h.2)
  have hYB_eq : ∀ᶠ X in 𝓝[>] 0, Y_B (ϕ X) = Y_B X := by
    filter_upwards [self_mem_nhdsWithin, hsmall_X, hϕ_spec] with X (hX : 0 < X) hsm hsp
    apply hcomm_eq (ϕ X) X
    · rw [abs_lt]; constructor <;> linarith [hsp.1.1, hsp.1.2, hε_lt_δ]
    · rw [abs_lt]; constructor <;> linarith [hX, hsm.1, hε_lt_δ]
    · exact hsp.2
  have hϕ_tend : Filter.Tendsto ϕ (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let η' : ℝ := min η ε / 2
    have hη'_pos : 0 < η' := by dsimp [η']; positivity
    have hη'_lt_ε : η' < ε := by
      have : min η ε ≤ ε := min_le_right _ _; dsimp [η']; linarith
    have hη'_lt_η : η' < η := by
      have : min η ε ≤ η := min_le_left _ _; dsimp [η']; linarith
    have hY_neg_η' : 0 < Y_T (-η') := by
      have h : Y_T 0 < Y_T (-η') :=
        hY_anti_neg ⟨by linarith [hη'_lt_ε], by linarith [hη'_pos]⟩
          ⟨by linarith [hε_pos], le_rfl⟩ (by linarith [hη'_pos])
      rwa [hT0] at h
    have hcont0 : ContinuousAt Y_T 0 := hT.continuousAt
    have hsmall : ∀ᶠ X in 𝓝[>] 0, Y_T X < Y_T (-η') :=
      (hcont0.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (isOpen_Iio.mem_nhds (by rwa [hT0]))
    filter_upwards [hϕ_spec, hsmall] with X hsp hlt
    rw [Real.dist_eq, sub_zero, abs_of_neg hsp.1.2]
    have hgt : -η' < ϕ X := by
      by_contra hle
      push Not at hle
      have hge := hY_anti_neg.antitoneOn ⟨hsp.1.1.le, hsp.1.2.le⟩
        ⟨by linarith [hη'_lt_ε], by linarith [hη'_pos]⟩ hle
      linarith [hsp.2]
    linarith
  have hT_asymp := involution_asymp hT hT0 hT1 ha2 hϕ_neg hϕ_tend hYT_eq
  have hB_asymp := involution_asymp hB hB0 hB1 hb2 hϕ_neg hϕ_tend hYB_eq
  have hc2_eq : -(a₃ / a₂) = -(b₃ / b₂) := tendsto_nhds_unique hT_asymp.1 hB_asymp.1
  have h3_eq : b₃ / b₂ = a₃ / a₂ := by linarith
  have hB_asymp2 := hB_asymp.2
  rw [show -(b₃ / b₂) = -(a₃ / a₂) from hc2_eq.symm] at hB_asymp2
  have hc4_eq : -2 * (a₃ / a₂) ^ 3 - I5 a₂ a₃ a₄ a₅ = -2 * (b₃ / b₂) ^ 3 - I5 b₂ b₃ b₄ b₅ :=
    tendsto_nhds_unique hT_asymp.2 hB_asymp2
  refine ⟨h3_eq, ?_⟩
  rw [h3_eq] at hc4_eq
  linarith

/-! ## Part 2: Lemma 3.3 (Unsheared Curvature Formula for `I₅`) -/

/-- Exact derivatives of `tan` at `0` up to order 4: `1, 0, 2, 0`. -/
private lemma iteratedDeriv_tan_zero :
    iteratedDeriv 1 Real.tan 0 = 1 ∧
    iteratedDeriv 2 Real.tan 0 = 0 ∧
    iteratedDeriv 3 Real.tan 0 = 2 ∧
    iteratedDeriv 4 Real.tan 0 = 0 := by
  have hcos_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), Real.cos r ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne (by simp)
  have h1_ev : deriv Real.tan =ᶠ[𝓝 (0 : ℝ)] fun r => 1 + (Real.tan r) ^ 2 := by
    filter_upwards [hcos_nhds] with r hr
    rw [(hasDerivAt_tan_of_cos_ne hr).deriv]
    have hcs := Real.cos_sq_add_sin_sq r
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hr]
    linarith
  have h2_ev : deriv (deriv Real.tan) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      2 * Real.tan r + 2 * (Real.tan r) ^ 3 := by
    filter_upwards [h1_ev.deriv, hcos_nhds] with r hr hcr
    rw [hr]
    have ht := hasDerivAt_tan_of_cos_ne hcr
    have hsq : HasDerivAt (fun s => 1 + (Real.tan s) ^ 2)
        (2 * Real.tan r * (1 / (Real.cos r) ^ 2)) r := by
      have h := (ht.pow 2).const_add 1
      convert h using 1; ring
    rw [hsq.deriv]
    have hcs : (Real.cos r) ^ 2 = 1 - (Real.sin r) ^ 2 := by linarith [Real.cos_sq_add_sin_sq r]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcr]
    rw [hcs]
    ring
  have h3_ev : deriv (deriv (deriv Real.tan)) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      2 + 8 * (Real.tan r) ^ 2 + 6 * (Real.tan r) ^ 4 := by
    filter_upwards [h2_ev.deriv, hcos_nhds] with r hr hcr
    rw [hr]
    have ht := hasDerivAt_tan_of_cos_ne hcr
    have hd : HasDerivAt (fun s => 2 * Real.tan s + 2 * (Real.tan s) ^ 3)
        ((2 + 6 * (Real.tan r) ^ 2) * (1 / (Real.cos r) ^ 2)) r := by
      have h := (ht.const_mul 2).add ((ht.pow 3).const_mul 2)
      convert h using 1; ring
    rw [hd.deriv]
    have hcs := Real.cos_sq_add_sin_sq r
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcr]
    nlinarith
  have h4_ev : deriv (deriv (deriv (deriv Real.tan))) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      (16 * Real.tan r + 24 * (Real.tan r) ^ 3) * (1 / (Real.cos r) ^ 2) := by
    filter_upwards [h3_ev.deriv, hcos_nhds] with r hr hcr
    rw [hr]
    have ht := hasDerivAt_tan_of_cos_ne hcr
    have hd : HasDerivAt (fun s => 2 + 8 * (Real.tan s) ^ 2 + 6 * (Real.tan s) ^ 4)
        ((16 * Real.tan r + 24 * (Real.tan r) ^ 3) * (1 / (Real.cos r) ^ 2)) r := by
      have h := (((ht.pow 2).const_mul 8).const_add 2).add ((ht.pow 4).const_mul 6)
      convert h using 1; ring
    exact hd.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, h1_ev.eq_of_nhds]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h2_ev.eq_of_nhds]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h3_ev.eq_of_nhds]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      h4_ev.eq_of_nhds]; simp

/-- Chain rule for `iteratedDeriv k (f ∘ x) 0` for `k = 1, 2, 3, 4` when `x 0 = 0`. -/
private lemma faa_di_bruno_4 {f x : ℝ → ℝ}
    (hf : ContDiffAt ℝ 4 f 0) (hx : ContDiffAt ℝ 4 x 0) (hx0 : x 0 = 0) :
    let f₁ := iteratedDeriv 1 f 0
    let f₂ := iteratedDeriv 2 f 0
    let f₃ := iteratedDeriv 3 f 0
    let f₄ := iteratedDeriv 4 f 0
    let x₁ := iteratedDeriv 1 x 0
    let x₂ := iteratedDeriv 2 x 0
    let x₃ := iteratedDeriv 3 x 0
    let x₄ := iteratedDeriv 4 x 0
    iteratedDeriv 1 (f ∘ x) 0 = f₁ * x₁ ∧
    iteratedDeriv 2 (f ∘ x) 0 = f₂ * x₁ ^ 2 + f₁ * x₂ ∧
    iteratedDeriv 3 (f ∘ x) 0 = f₃ * x₁ ^ 3 + 3 * f₂ * x₁ * x₂ + f₁ * x₃ ∧
    iteratedDeriv 4 (f ∘ x) 0 =
      f₄ * x₁ ^ 4 + 6 * f₃ * x₁ ^ 2 * x₂ + 3 * f₂ * x₂ ^ 2 + 4 * f₂ * x₁ * x₃ + f₁ * x₄ := by
  intro f₁ f₂ f₃ f₄ x₁ x₂ x₃ x₄
  have hfx_cont : ContinuousAt x 0 := hx.continuousAt
  have hf_at : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 4 f (x r) :=
    hfx_cont.eventually (by rw [hx0]; exact hf.eventually (by norm_num))
  have hx_at : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 4 x r := hx.eventually (by norm_num)
  have hf_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (x r) :=
    hf_at.mono (fun _ h => h.differentiableAt (by norm_num))
  have hf1_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 1 f) (x r) :=
    hf_at.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 3) (k := 1) (by simpa using h)).differentiableAt (by norm_num))
  have hf2_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 2 f) (x r) :=
    hf_at.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 2) (k := 2) (by simpa using h)).differentiableAt (by norm_num))
  have hf3_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 3 f) (x r) :=
    hf_at.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 1) (k := 3) (by simpa using h)).differentiableAt (by norm_num))
  have hx_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ x r :=
    hx_at.mono (fun _ h => h.differentiableAt (by norm_num))
  have hx1_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 1 x) r :=
    hx_at.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 3) (k := 1) (by simpa using h)).differentiableAt (by norm_num))
  have hx2_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 2 x) r :=
    hx_at.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 2) (k := 2) (by simpa using h)).differentiableAt (by norm_num))
  have hx3_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 3 x) r :=
    hx_at.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 1) (k := 3) (by simpa using h)).differentiableAt (by norm_num))
  have hd1 : deriv (f ∘ x) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      iteratedDeriv 1 f (x r) * iteratedDeriv 1 x r := by
    filter_upwards [hf_diff, hx_diff] with r hfr hxr
    have h := hfr.hasDerivAt.comp r hxr.hasDerivAt
    simpa [iteratedDeriv_one] using h.deriv
  have hd2 : deriv (deriv (f ∘ x)) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      iteratedDeriv 2 f (x r) * (iteratedDeriv 1 x r) ^ 2 +
      iteratedDeriv 1 f (x r) * iteratedDeriv 2 x r := by
    filter_upwards [hd1.deriv, hf1_diff, hx_diff, hx1_diff] with r hr hf1r hxr hx1r
    rw [hr]
    have hA : HasDerivAt (fun s => iteratedDeriv 1 f (x s))
        (iteratedDeriv 2 f (x r) * iteratedDeriv 1 x r) r := by
      have h : HasDerivAt (fun s => iteratedDeriv 1 f (x s))
          (iteratedDeriv 2 f (x r) * deriv x r) r :=
        HasDerivAt.comp (h₂ := iteratedDeriv 1 f) r (hasDerivAt_iteratedDeriv hf1r) hxr.hasDerivAt
      rwa [← iteratedDeriv_one (f := x)] at h
    have hB : HasDerivAt (iteratedDeriv 1 x) (iteratedDeriv 2 x r) r :=
      hasDerivAt_iteratedDeriv hx1r
    have h : HasDerivAt (fun s => iteratedDeriv 1 f (x s) * iteratedDeriv 1 x s)
        (iteratedDeriv 2 f (x r) * (iteratedDeriv 1 x r) ^ 2 +
          iteratedDeriv 1 f (x r) * iteratedDeriv 2 x r) r := by
      have hm := hA.mul hB
      convert hm using 1; ring
    exact h.deriv
  have hd3 : deriv (deriv (deriv (f ∘ x))) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      iteratedDeriv 3 f (x r) * (iteratedDeriv 1 x r) ^ 3 +
      3 * iteratedDeriv 2 f (x r) * iteratedDeriv 1 x r * iteratedDeriv 2 x r +
      iteratedDeriv 1 f (x r) * iteratedDeriv 3 x r := by
    filter_upwards [hd2.deriv, hf1_diff, hf2_diff, hx_diff, hx1_diff, hx2_diff] with
      r hr hf1r hf2r hxr hx1r hx2r
    rw [hr]
    have hA1 : HasDerivAt (fun s => iteratedDeriv 1 f (x s))
        (iteratedDeriv 2 f (x r) * iteratedDeriv 1 x r) r := by
      have h : HasDerivAt (fun s => iteratedDeriv 1 f (x s))
          (iteratedDeriv 2 f (x r) * deriv x r) r :=
        HasDerivAt.comp (h₂ := iteratedDeriv 1 f) r (hasDerivAt_iteratedDeriv hf1r) hxr.hasDerivAt
      rwa [← iteratedDeriv_one (f := x)] at h
    have hA2 : HasDerivAt (fun s => iteratedDeriv 2 f (x s))
        (iteratedDeriv 3 f (x r) * iteratedDeriv 1 x r) r := by
      rw [iteratedDeriv_one]
      exact HasDerivAt.comp (h₂ := iteratedDeriv 2 f) r (hasDerivAt_iteratedDeriv hf2r) hxr.hasDerivAt
    have hB1 : HasDerivAt (iteratedDeriv 1 x) (iteratedDeriv 2 x r) r :=
      hasDerivAt_iteratedDeriv hx1r
    have hB2 : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x r) r :=
      hasDerivAt_iteratedDeriv hx2r
    have h : HasDerivAt (fun s => iteratedDeriv 2 f (x s) * (iteratedDeriv 1 x s) ^ 2 +
          iteratedDeriv 1 f (x s) * iteratedDeriv 2 x s)
        (iteratedDeriv 3 f (x r) * (iteratedDeriv 1 x r) ^ 3 +
          3 * iteratedDeriv 2 f (x r) * iteratedDeriv 1 x r * iteratedDeriv 2 x r +
          iteratedDeriv 1 f (x r) * iteratedDeriv 3 x r) r := by
      have hm := (hA2.mul (hB1.pow 2)).add (hA1.mul hB2)
      convert hm using 1
      simp only [Pi.pow_apply]
      ring
    exact h.deriv
  have hd4 : deriv (deriv (deriv (deriv (f ∘ x)))) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      iteratedDeriv 4 f (x r) * (iteratedDeriv 1 x r) ^ 4 +
      6 * iteratedDeriv 3 f (x r) * (iteratedDeriv 1 x r) ^ 2 * iteratedDeriv 2 x r +
      3 * iteratedDeriv 2 f (x r) * (iteratedDeriv 2 x r) ^ 2 +
      4 * iteratedDeriv 2 f (x r) * iteratedDeriv 1 x r * iteratedDeriv 3 x r +
      iteratedDeriv 1 f (x r) * iteratedDeriv 4 x r := by
    filter_upwards [hd3.deriv, hf1_diff, hf2_diff, hf3_diff, hx_diff, hx1_diff, hx2_diff, hx3_diff] with
      r hr hf1r hf2r hf3r hxr hx1r hx2r hx3r
    rw [hr]
    have hA1 : HasDerivAt (fun s => iteratedDeriv 1 f (x s))
        (iteratedDeriv 2 f (x r) * iteratedDeriv 1 x r) r := by
      have h : HasDerivAt (fun s => iteratedDeriv 1 f (x s))
          (iteratedDeriv 2 f (x r) * deriv x r) r :=
        HasDerivAt.comp (h₂ := iteratedDeriv 1 f) r (hasDerivAt_iteratedDeriv hf1r) hxr.hasDerivAt
      rwa [← iteratedDeriv_one (f := x)] at h
    have hA2 : HasDerivAt (fun s => iteratedDeriv 2 f (x s))
        (iteratedDeriv 3 f (x r) * iteratedDeriv 1 x r) r := by
      rw [iteratedDeriv_one]
      exact HasDerivAt.comp (h₂ := iteratedDeriv 2 f) r (hasDerivAt_iteratedDeriv hf2r) hxr.hasDerivAt
    have hA3 : HasDerivAt (fun s => iteratedDeriv 3 f (x s))
        (iteratedDeriv 4 f (x r) * iteratedDeriv 1 x r) r := by
      rw [iteratedDeriv_one]
      exact HasDerivAt.comp (h₂ := iteratedDeriv 3 f) r (hasDerivAt_iteratedDeriv hf3r) hxr.hasDerivAt
    have hB1 : HasDerivAt (iteratedDeriv 1 x) (iteratedDeriv 2 x r) r :=
      hasDerivAt_iteratedDeriv hx1r
    have hB2 : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x r) r :=
      hasDerivAt_iteratedDeriv hx2r
    have hB3 : HasDerivAt (iteratedDeriv 3 x) (iteratedDeriv 4 x r) r :=
      hasDerivAt_iteratedDeriv hx3r
    have h : HasDerivAt (fun s =>
          iteratedDeriv 3 f (x s) * (iteratedDeriv 1 x s) ^ 3 +
          3 * iteratedDeriv 2 f (x s) * iteratedDeriv 1 x s * iteratedDeriv 2 x s +
          iteratedDeriv 1 f (x s) * iteratedDeriv 3 x s)
        (iteratedDeriv 4 f (x r) * (iteratedDeriv 1 x r) ^ 4 +
          6 * iteratedDeriv 3 f (x r) * (iteratedDeriv 1 x r) ^ 2 * iteratedDeriv 2 x r +
          3 * iteratedDeriv 2 f (x r) * (iteratedDeriv 2 x r) ^ 2 +
          4 * iteratedDeriv 2 f (x r) * iteratedDeriv 1 x r * iteratedDeriv 3 x r +
          iteratedDeriv 1 f (x r) * iteratedDeriv 4 x r) r := by
      have hm := ((hA3.mul (hB1.pow 3)).add (((hA2.const_mul 3).mul hB1).mul hB2)).add (hA1.mul hB3)
      convert hm using 1
      simp only [Pi.pow_apply, Pi.mul_apply]
      ring
    exact h.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, hd1.eq_of_nhds, hx0]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.eq_of_nhds, hx0]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3.eq_of_nhds, hx0]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd4.eq_of_nhds, hx0]

/-- **Lemma 3.3 (Unsheared curvature formula for `I₅`).** -/
theorem lem_3_3_proved {ρ Y_of_x : ℝ → ℝ}
    (hρ : ContDiffAt ℝ 3 ρ 0)
    (hρ0 : 0 < ρ 0)
    (hY : ContDiffAt ℝ 5 Y_of_x 0)
    (hgraph : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      Y_of_x (∫ α in (0 : ℝ)..r, ρ α * Real.cos α) =
        ∫ α in (0 : ℝ)..r, ρ α * Real.sin α) :
    let ρ₀ := ρ 0
    let ρ₁ := iteratedDeriv 1 ρ 0
    let ρ₂ := iteratedDeriv 2 ρ 0
    let ρ₃ := iteratedDeriv 3 ρ 0
    let a₂ := iteratedDeriv 2 Y_of_x 0 / 2
    let a₃ := iteratedDeriv 3 Y_of_x 0 / 6
    let a₄ := iteratedDeriv 4 Y_of_x 0 / 24
    let a₅ := iteratedDeriv 5 Y_of_x 0 / 120
    I5 a₂ a₃ a₄ a₅ =
      (ρ₀ ^ 3)⁻¹ *
        (-(1 / 12) * (ρ₁ / ρ₀) ^ 3
         + (1 / 9) * (ρ₁ / ρ₀) * (ρ₂ / ρ₀)
         - (3 / 20) * (ρ₁ / ρ₀)
         - (1 / 60) * (ρ₃ / ρ₀)) := by
  intro ρ₀ ρ₁ ρ₂ ρ₃ a₂ a₃ a₄ a₅
  rcases hgraph with ⟨δ, hδ, hgr⟩
  let x : ℝ → ℝ := fun r => ∫ α in (0 : ℝ)..r, ρ α * Real.cos α
  let Y : ℝ → ℝ := fun r => ∫ α in (0 : ℝ)..r, ρ α * Real.sin α
  have hx0 : x 0 = 0 := by simp [x]
  rcases hρ.contDiffOn (m := 3) (by norm_num) (by simp) with ⟨U, hU, hcdU⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε₀, hε₀, hball⟩
  have hρ_pos_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < ρ r :=
    hρ.continuousAt.eventually (isOpen_Ioi.mem_nhds hρ0)
  have hcos_pos_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < Real.cos r :=
    Real.continuous_cos.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simp))
  have hρ_cont_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), ContinuousAt (fun α => ρ α * Real.cos α) r ∧
      ContinuousAt (fun α => ρ α * Real.sin α) r := by
    have hcont : ∀ᶠ r in 𝓝 (0 : ℝ), ContinuousAt ρ r :=
      (hρ.eventually (by norm_num)).mono (fun _ h => h.continuousAt)
    filter_upwards [hcont] with r hr
    exact ⟨hr.mul Real.continuous_cos.continuousAt, hr.mul Real.continuous_sin.continuousAt⟩
  have hx_deriv_nhds : ∀ᶠ r in 𝓝 (0 : ℝ),
      HasDerivAt x (ρ r * Real.cos r) r ∧ HasDerivAt Y (ρ r * Real.sin r) r := by
    have hIoo : Set.Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hε₀⟩
    have hIoo_sub : Set.Ioo (-ε₀) ε₀ ⊆ U := fun α hα => by
      apply hball; rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hα
    have hcont_c_open : ContinuousOn (fun α => ρ α * Real.cos α) (Set.Ioo (-ε₀) ε₀) :=
      (hcdU.continuousOn.mono hIoo_sub).mul Real.continuous_cos.continuousOn
    have hcont_s_open : ContinuousOn (fun α => ρ α * Real.sin α) (Set.Ioo (-ε₀) ε₀) :=
      (hcdU.continuousOn.mono hIoo_sub).mul Real.continuous_sin.continuousOn
    filter_upwards [hIoo, hρ_cont_nhds] with r hr hcr
    have hsub : Set.uIcc 0 r ⊆ U := by
      intro α hα
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      rcases Set.mem_uIcc.mp hα with ⟨h0α, hαr⟩ | ⟨hrα, hα0⟩
      · constructor <;> linarith [hr.1, hr.2]
      · constructor <;> linarith [hr.1, hr.2]
    have hcont_c : ContinuousOn (fun α => ρ α * Real.cos α) (Set.uIcc 0 r) :=
      (hcdU.continuousOn.mono hsub).mul Real.continuous_cos.continuousOn
    have hcont_s : ContinuousOn (fun α => ρ α * Real.sin α) (Set.uIcc 0 r) :=
      (hcdU.continuousOn.mono hsub).mul Real.continuous_sin.continuousOn
    exact ⟨intervalIntegral.integral_hasDerivAt_right (hcont_c.intervalIntegrable)
        (hcont_c_open.stronglyMeasurableAtFilter isOpen_Ioo r hr) hcr.1,
      intervalIntegral.integral_hasDerivAt_right (hcont_s.intervalIntegrable)
        (hcont_s_open.stronglyMeasurableAtFilter isOpen_Ioo r hr) hcr.2⟩
  have hx_cont0 : ContinuousAt x 0 := (hx_deriv_nhds.self_of_nhds).1.continuousAt
  have hY_diff_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ Y_of_x (x r) := by
    have hY_ev : ∀ᶠ y in 𝓝 (x 0), DifferentiableAt ℝ Y_of_x y := by
      rw [hx0]
      exact (hY.eventually (by norm_num)).mono (fun _ h => h.differentiableAt (by norm_num))
    exact hx_cont0.eventually hY_ev
  -- Show `(deriv Y_of_x) ∘ x =ᶠ[𝓝 0] Real.tan`.
  have htan_eq : (deriv Y_of_x ∘ x) =ᶠ[𝓝 (0 : ℝ)] Real.tan := by
    have hδ_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), |r| < δ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ)
        (fun r hr => by simpa [Real.dist_eq] using hr)
    have hgr_ev : (fun r => Y_of_x (x r)) =ᶠ[𝓝 (0 : ℝ)] Y := by
      filter_upwards [hδ_nhds] with r hr
      exact hgr r hr
    filter_upwards [hgr_ev.deriv, hx_deriv_nhds, hY_diff_nhds, hρ_pos_nhds, hcos_pos_nhds] with
      r hr hxd hYd hρr hcr
    have hcomp : HasDerivAt (fun s => Y_of_x (x s)) (deriv Y_of_x (x r) * (ρ r * Real.cos r)) r :=
      HasDerivAt.comp (h₂ := Y_of_x) r hYd.hasDerivAt hxd.1
    rw [hcomp.deriv, hxd.2.deriv] at hr
    dsimp [Function.comp_def]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hρr.ne', hcr.ne'] at hr ⊢
    linarith
  -- Compute `iteratedDeriv k x 0` for `k = 1, 2, 3, 4` from `deriv x =ᶠ[𝓝 0] ρ * cos`.
  have hx_d1_ev : deriv x =ᶠ[𝓝 (0 : ℝ)] fun r => ρ r * Real.cos r :=
    hx_deriv_nhds.mono (fun _ h => h.1.deriv)
  have hx_cd4 : ContDiffAt ℝ 4 x 0 := by
    have hxd_cd3 : ContDiffAt ℝ 3 (deriv x) 0 :=
      (hρ.mul (Real.contDiff_cos.contDiffAt.of_le le_top)).congr_of_eventuallyEq hx_d1_ev
    have hx_diff_ev : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ x r :=
      hx_deriv_nhds.mono (fun _ h => h.1.differentiableAt)
    rcases hxd_cd3.contDiffOn (m := 3) le_rfl (by simp) with ⟨V, hV, hcdV⟩
    have hboth : V ∩ { r | DifferentiableAt ℝ x r } ∈ 𝓝 (0 : ℝ) := Filter.inter_mem hV hx_diff_ev
    rcases Metric.mem_nhds_iff.mp hboth with ⟨η, hη, hballV⟩
    have hdiff_on : DifferentiableOn ℝ x (Metric.ball 0 η) := fun r hr =>
      (hballV hr).2.differentiableWithinAt
    have hcd_deriv : ContDiffOn ℝ 3 (deriv x) (Metric.ball 0 η) :=
      hcdV.mono (fun r hr => (hballV hr).1)
    have hcd4_on : ContDiffOn ℝ ((3 : ℕ) + 1 : ℕ) x (Metric.ball 0 η) :=
      (contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mpr ⟨hdiff_on, by simp, hcd_deriv⟩
    exact (hcd4_on.contDiffAt (Metric.ball_mem_nhds 0 hη)).of_le (by norm_num)
  have hρ_ev3 : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 ρ r := hρ.eventually (by norm_num)
  have hρ_d0 : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ ρ r :=
    hρ_ev3.mono (fun _ h => h.differentiableAt (by norm_num))
  have hρ_d1 : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 1 ρ) r :=
    hρ_ev3.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 2) (k := 1) (by simpa using h)).differentiableAt (by norm_num))
  have hρ_d2 : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv 2 ρ) r :=
    hρ_ev3.mono (fun _ h => (contDiffAt_iteratedDeriv_nat (n := 1) (k := 2) (by simpa using h)).differentiableAt (by norm_num))
  have hx_d2_ev : deriv (deriv x) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      iteratedDeriv 1 ρ r * Real.cos r - ρ r * Real.sin r := by
    filter_upwards [hx_d1_ev.deriv, hρ_d0] with r hr hρr
    rw [hr]
    have h : HasDerivAt (fun s => ρ s * Real.cos s)
        (iteratedDeriv 1 ρ r * Real.cos r - ρ r * Real.sin r) r := by
      have hm := hρr.hasDerivAt.mul (Real.hasDerivAt_cos r)
      convert hm using 1; rw [iteratedDeriv_one]; ring
    exact h.deriv
  have hx_d3_ev : deriv (deriv (deriv x)) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      (iteratedDeriv 2 ρ r - ρ r) * Real.cos r - 2 * iteratedDeriv 1 ρ r * Real.sin r := by
    filter_upwards [hx_d2_ev.deriv, hρ_d0, hρ_d1] with r hr hρ0r hρ1r
    rw [hr]
    have h1 : HasDerivAt (iteratedDeriv 1 ρ) (iteratedDeriv 2 ρ r) r :=
      hasDerivAt_iteratedDeriv hρ1r
    have h0 : HasDerivAt ρ (iteratedDeriv 1 ρ r) r := by
      rw [iteratedDeriv_one]; exact hρ0r.hasDerivAt
    have h : HasDerivAt (fun s => iteratedDeriv 1 ρ s * Real.cos s - ρ s * Real.sin s)
        ((iteratedDeriv 2 ρ r - ρ r) * Real.cos r - 2 * iteratedDeriv 1 ρ r * Real.sin r) r := by
      have hm := (h1.mul (Real.hasDerivAt_cos r)).sub (h0.mul (Real.hasDerivAt_sin r))
      convert hm using 1; ring
    exact h.deriv
  have hx_d4_ev : deriv (deriv (deriv (deriv x))) =ᶠ[𝓝 (0 : ℝ)] fun r =>
      (iteratedDeriv 3 ρ r - 3 * iteratedDeriv 1 ρ r) * Real.cos r +
      (-3 * iteratedDeriv 2 ρ r + ρ r) * Real.sin r := by
    filter_upwards [hx_d3_ev.deriv, hρ_d0, hρ_d1, hρ_d2] with r hr hρ0r hρ1r hρ2r
    rw [hr]
    have h2 : HasDerivAt (iteratedDeriv 2 ρ) (iteratedDeriv 3 ρ r) r :=
      hasDerivAt_iteratedDeriv hρ2r
    have h1 : HasDerivAt (iteratedDeriv 1 ρ) (iteratedDeriv 2 ρ r) r :=
      hasDerivAt_iteratedDeriv hρ1r
    have h0 : HasDerivAt ρ (iteratedDeriv 1 ρ r) r := by
      rw [iteratedDeriv_one]; exact hρ0r.hasDerivAt
    have h : HasDerivAt (fun s =>
          (iteratedDeriv 2 ρ s - ρ s) * Real.cos s - 2 * iteratedDeriv 1 ρ s * Real.sin s)
        ((iteratedDeriv 3 ρ r - 3 * iteratedDeriv 1 ρ r) * Real.cos r +
          (-3 * iteratedDeriv 2 ρ r + ρ r) * Real.sin r) r := by
      have hm := ((h2.sub h0).mul (Real.hasDerivAt_cos r)).sub
        ((h1.const_mul 2).mul (Real.hasDerivAt_sin r))
      convert hm using 1
      simp only [Pi.sub_apply]
      ring
    exact h.deriv
  have hx1 : iteratedDeriv 1 x 0 = ρ₀ := by
    rw [iteratedDeriv_one, hx_d1_ev.eq_of_nhds]; simp [ρ₀]
  have hx2 : iteratedDeriv 2 x 0 = ρ₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hx_d2_ev.eq_of_nhds]; simp [ρ₁]
  have hx3 : iteratedDeriv 3 x 0 = ρ₂ - ρ₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hx_d3_ev.eq_of_nhds]; simp [ρ₂, ρ₀]
  have hx4 : iteratedDeriv 4 x 0 = ρ₃ - 3 * ρ₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hx_d4_ev.eq_of_nhds]; simp [ρ₃, ρ₁]
  -- Apply Faà di Bruno to `f = deriv Y_of_x` and `x`, and equate with `iteratedDeriv k tan 0`.
  have hf_cd4 : ContDiffAt ℝ 4 (deriv Y_of_x) 0 :=
    contDiffAt_deriv_of_succ (n := 4) (by simpa using hY)
  have hfdb := faa_di_bruno_4 hf_cd4 hx_cd4 hx0
  have htan := iteratedDeriv_tan_zero
  have heq_k : ∀ k : ℕ, iteratedDeriv k (deriv Y_of_x ∘ x) 0 = iteratedDeriv k Real.tan 0 := fun k =>
    Filter.EventuallyEq.iteratedDeriv_eq k htan_eq
  have hf1_eq : iteratedDeriv 1 (deriv Y_of_x) 0 = 2 * a₂ := by
    rw [← iteratedDeriv_succ']; dsimp [a₂]; ring
  have hf2_eq : iteratedDeriv 2 (deriv Y_of_x) 0 = 6 * a₃ := by
    rw [← iteratedDeriv_succ']; dsimp [a₃]; ring
  have hf3_eq : iteratedDeriv 3 (deriv Y_of_x) 0 = 24 * a₄ := by
    rw [← iteratedDeriv_succ']; dsimp [a₄]; ring
  have hf4_eq : iteratedDeriv 4 (deriv Y_of_x) 0 = 120 * a₅ := by
    rw [← iteratedDeriv_succ']; dsimp [a₅]; ring
  have hE1 : (2 * a₂) * ρ₀ = 1 := by
    have h := hfdb.1
    rw [heq_k 1, htan.1, hf1_eq, hx1] at h
    exact h.symm
  have hE2 : (6 * a₃) * ρ₀ ^ 2 + (2 * a₂) * ρ₁ = 0 := by
    have h := hfdb.2.1
    rw [heq_k 2, htan.2.1, hf2_eq, hf1_eq, hx1, hx2] at h
    exact h.symm
  have hE3 : (24 * a₄) * ρ₀ ^ 3 + 3 * (6 * a₃) * ρ₀ * ρ₁ + (2 * a₂) * (ρ₂ - ρ₀) = 2 := by
    have h := hfdb.2.2.1
    rw [heq_k 3, htan.2.2.1, hf3_eq, hf2_eq, hf1_eq, hx1, hx2, hx3] at h
    exact h.symm
  have hE4 : (120 * a₅) * ρ₀ ^ 4 + 6 * (24 * a₄) * ρ₀ ^ 2 * ρ₁ + 3 * (6 * a₃) * ρ₁ ^ 2 +
      4 * (6 * a₃) * ρ₀ * (ρ₂ - ρ₀) + (2 * a₂) * (ρ₃ - 3 * ρ₁) = 0 := by
    have h := hfdb.2.2.2
    rw [heq_k 4, htan.2.2.2, hf4_eq, hf3_eq, hf2_eq, hf1_eq, hx1, hx2, hx3, hx4] at h
    exact h.symm
  have hρ0_ne : ρ₀ ≠ 0 := hρ0.ne'
  have ha2_val : a₂ = (2 * ρ₀)⁻¹ := by
    field_simp [hρ0_ne] at hE1 ⊢; linarith
  have ha3_val : a₃ = -ρ₁ / (6 * ρ₀ ^ 3) := by
    rw [ha2_val] at hE2
    field_simp [hρ0_ne] at hE2 ⊢; linarith
  have ha4_val : a₄ = (3 * ρ₁ ^ 2 - ρ₀ * ρ₂ + 3 * ρ₀ ^ 2) / (24 * ρ₀ ^ 5) := by
    rw [ha2_val, ha3_val] at hE3
    field_simp [hρ0_ne] at hE3 ⊢; linarith
  have ha5_val : a₅ = (-15 * ρ₁ ^ 3 + 10 * ρ₀ * ρ₁ * ρ₂ - 19 * ρ₀ ^ 2 * ρ₁ - ρ₀ ^ 2 * ρ₃) /
      (120 * ρ₀ ^ 7) := by
    rw [ha2_val, ha3_val, ha4_val] at hE4
    field_simp [hρ0_ne] at hE4 ⊢; linarith
  dsimp only [I5]
  rw [ha2_val, ha3_val, ha4_val, ha5_val]
  field_simp [hρ0_ne]
  ring

end GKT.Proofs
