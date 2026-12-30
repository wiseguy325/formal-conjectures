module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace LoopsUnboundedAux

open Complex Filter
open scoped Topology ArithmeticFunction

theorem summable_nat_add_one_rpow {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(1 + α)))) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- Integral-test bound `∑_{n ≥ 1} n^{-(1+α)} ≤ 1 + 1/α` for `α > 0`. -/
theorem tsum_nat_add_one_rpow_le {α : ℝ} (hα : 0 < α) :
    ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(1 + α))) ≤ 1 + 1 / α := by
  have hsum := summable_nat_add_one_rpow hα
  have hstep : ∀ k : ℕ, ((k + 2 : ℝ) ^ (-(1 + α))) ≤
      ((k + 1 : ℝ) ^ (-α) - (k + 2 : ℝ) ^ (-α)) / α := by
    intro k
    have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hab : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
    have h0 : (0 : ℝ) ∉ Set.uIcc ((k : ℝ) + 1) ((k : ℝ) + 2) := by
      rw [Set.uIcc_of_le hab, Set.mem_Icc]; intro h; linarith
    have hint : ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), t ^ (-(1 + α)) =
        ((k + 1 : ℝ) ^ (-α) - (k + 2 : ℝ) ^ (-α)) / α := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
      have he : -(1 + α) + 1 = -α := by ring
      rw [he]
      field_simp [hα.ne']
      ring
    rw [← hint]
    have hle : ∫ _t in ((k : ℝ) + 1)..((k : ℝ) + 2), ((k + 2 : ℝ) ^ (-(1 + α))) ≤
        ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), t ^ (-(1 + α)) := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h0))
      intro t ht
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℝ) ^ (-(1 + α))) ≤ 1 + 1 / α := by
    intro N
    rw [Finset.sum_range_succ']
    have h0 : ((0 : ℕ) + 1 : ℝ) ^ (-(1 + α)) = 1 := by simp
    rw [h0, add_comm]
    gcongr
    calc ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(1 + α))
        ≤ ∑ k ∈ Finset.range N, (((k + 1 : ℝ) ^ (-α) - (k + 2 : ℝ) ^ (-α)) / α) := by
          refine Finset.sum_le_sum fun k _ => ?_
          convert hstep k using 2; push_cast; ring
      _ = (∑ k ∈ Finset.range N, (((k + 1 : ℝ) ^ (-α)) - (((k + 1 : ℕ) : ℝ) + 1) ^ (-α))) / α := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; ring_nf
      _ = (((0 : ℕ) + 1 : ℝ) ^ (-α) - ((N : ℝ) + 1) ^ (-α)) / α := by
          rw [Finset.sum_range_sub' (fun k : ℕ => ((k : ℝ) + 1) ^ (-α)) N]
      _ ≤ 1 / α := by
          have hnn : 0 ≤ ((N : ℝ) + 1) ^ (-α) := by positivity
          have h1 : (((0 : ℕ) : ℝ) + 1) ^ (-α) = 1 := by simp
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith) hα.le
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

private lemma norm_cpow_neg_sub_le {x y : ℝ} {s : ℂ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hs : 0 ≤ s.re) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ ‖s‖ * (y - x) * x ^ (-s.re - 1) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have h0 : (0 : ℝ) ∉ Set.uIcc x y := by
      rw [Set.uIcc_of_le hxy, Set.mem_Icc]; intro h; linarith
    have hr : -s - 1 ≠ -1 := by intro h; apply hs0; linear_combination -h
    have hint := integral_cpow (a := x) (b := y) (r := -s - 1) (Or.inr ⟨hr, h0⟩)
    have he : -s - 1 + 1 = -s := by ring
    rw [he] at hint
    have hdiff : (x : ℂ) ^ (-s) - (y : ℂ) ^ (-s) =
        s * ∫ t in x..y, (t : ℂ) ^ (-s - 1) := by
      rw [hint]
      have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
      field_simp [hns, hs0]
      ring
    rw [hdiff, norm_mul]
    have hbd : ‖∫ t in x..y, (t : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) * |y - x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le hxy] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) ht.1.le (by linarith)
    rw [abs_of_nonneg (by linarith)] at hbd
    calc ‖s‖ * ‖∫ t in x..y, (t : ℂ) ^ (-s - 1)‖
        ≤ ‖s‖ * (x ^ (-s.re - 1) * (y - x)) := mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      _ = ‖s‖ * (y - x) * x ^ (-s.re - 1) := by ring

private lemma norm_char_sum_range_le {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, χ (k : ZMod d)‖ ≤ (d : ℝ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hfull : ∑ k ∈ Finset.range d, χ (k : ZMod d) = 0 := by
    have heq : ∑ k ∈ Finset.range d, χ (k : ZMod d) = ∑ a : ZMod d, χ a := by
      refine Finset.sum_bij (fun k _ => (k : ZMod d))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb hab
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    rw [heq, MulChar.sum_eq_zero_of_ne_one hχ]
  have hmul : ∀ q : ℕ, ∑ k ∈ Finset.range (q * d), χ (k : ZMod d) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      have : ∀ k ∈ Finset.range d, χ ((q * d + k : ℕ) : ZMod d) = χ (k : ZMod d) := by
        intro k _; push_cast; simp
      rw [Finset.sum_congr rfl this, hfull]
  have hdiv : n = (n / d) * d + n % d := by
    have := Nat.div_add_mod n d; linarith
  conv_lhs => rw [hdiv]
  rw [Finset.sum_range_add, hmul, zero_add]
  calc ‖∑ k ∈ Finset.range (n % d), χ ((n / d * d + k : ℕ) : ZMod d)‖
      ≤ ∑ k ∈ Finset.range (n % d), ‖χ ((n / d * d + k : ℕ) : ZMod d)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n % d), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = ((n % d : ℕ) : ℝ) := by simp
    _ ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd_pos).le

private lemma char_zero_of_ne_one {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) : χ 0 = 0 := by
  have hd1 : d ≠ 1 := by
    intro h1
    subst h1
    apply hχ
    ext a
    have ha : a = 1 := Subsingleton.elim a 1
    simp [ha]
  have : Fact (1 < d) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne d); omega⟩
  exact χ.map_nonunit (not_isUnit_zero)

private lemma tendsto_nat_add_one_rpow_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-α)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_rpow_neg_atTop hα).comp h1

/-- Polynomial growth bound `‖L(χ, s)‖ ≤ 3 d ‖s‖` for nontrivial `χ` mod `d` and `Re s ≥ 1/2`. -/
theorem norm_LFunction_le {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * (d : ℝ) * ‖s‖ := by
  let S : ℕ → ℂ := fun m => ∑ k ∈ Finset.range (m + 1), χ (k : ZMod d)
  let F : ℕ → ℂ → ℂ := fun n w =>
    S (n + 1) * ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-w) - (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-w))
  have hF_bd : ∀ (n : ℕ) (w : ℂ) (α : ℝ), 0 < α → α ≤ w.re →
      ‖F n w‖ ≤ (d : ℝ) * ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α)) := by
    intro n w α hα hαw
    dsimp [F]
    rw [norm_mul]
    have hS : ‖S (n + 1)‖ ≤ (d : ℝ) := norm_char_sum_range_le hχ (n + 2)
    have hdiff := norm_cpow_neg_sub_le (x := (n : ℝ) + 1) (y := (n : ℝ) + 2) (s := w)
      (by linarith) (by linarith) (by linarith)
    have hrp : ((n : ℝ) + 1) ^ (-w.re - 1) ≤ ((n : ℝ) + 1) ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h1 : ‖(((n : ℝ) + 1 : ℝ) : ℂ) ^ (-w) - (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-w)‖ ≤
        ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α)) := by
      calc _ ≤ ‖w‖ * (((n : ℝ) + 2) - ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (-w.re - 1) := hdiff
        _ = ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) := by ring
        _ ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α)) := mul_le_mul_of_nonneg_left hrp (norm_nonneg _)
    calc ‖S (n + 1)‖ * _ ≤ (d : ℝ) * (‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α))) :=
          mul_le_mul hS h1 (norm_nonneg _) (by positivity)
      _ = (d : ℝ) * ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α)) := by ring
  let Ω : Set ℂ := {w | 1 / 4 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    simp only [Ω, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have htsum_diff : DifferentiableOn ℂ (fun w => ∑' n, F n w) Ω := by
    intro w₀ hw₀
    let B : ℝ := ‖w₀‖ + 1
    let U : Set ℂ := {w | 1 / 4 < w.re ∧ ‖w‖ < B}
    have hU_open : IsOpen U := hΩ_open.inter (isOpen_lt continuous_norm continuous_const)
    have hw₀U : w₀ ∈ U := ⟨hw₀, by dsimp [B]; linarith⟩
    have hu : Summable (fun n : ℕ => (d : ℝ) * B * ((n : ℝ) + 1) ^ (-(1 + (1 / 4 : ℝ)))) :=
      (summable_nat_add_one_rpow (by norm_num)).mul_left _
    have hFd : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := by
      intro n w _
      have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
      have h2 : (((n : ℝ) + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 2 ≠ 0)
      exact (differentiableAt_const _ |>.mul
        ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
         (differentiableAt_id.neg.const_cpow (Or.inl h2)))).differentiableWithinAt
    have hdU := Complex.differentiableOn_tsum_of_summable_norm hu hFd hU_open (fun n w hw => by
      refine (hF_bd n w (1 / 4) (by norm_num) hw.1.le).trans ?_
      gcongr; exact hw.2.le)
    exact (hdU.differentiableAt (hU_open.mem_nhds hw₀U)).differentiableWithinAt
  have hL_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) Ω :=
    fun w _ => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inr hχ)).differentiableWithinAt
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → DirichletCharacter.LFunction χ w = ∑' n, F n w := by
    intro w hw
    let b : ℕ → ℂ := fun m => ((m : ℝ) : ℂ) ^ (-w)
    have hS0 : S 0 = 0 := by simp [S, char_zero_of_ne_one hχ]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, F n w =
        (∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod d) * b (n + 1)) - S N * b (N + 1) := by
      intro N
      induction N with
      | zero => simp [hS0]
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hSsucc : S (N + 1) = S N + χ ((N + 1 : ℕ) : ZMod d) := by
          simp [S, Finset.sum_range_succ]
        have hFN : F N w = S (N + 1) * (b (N + 1) - b (N + 2)) := by
          simp only [F, b]; push_cast; rfl
        rw [hFN, hSsucc]; ring
    have hF_sum : Summable (fun n => F n w) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow (α := 1 / 4) (by norm_num)).mul_left
        ((d : ℝ) * ‖w‖)) (fun n => hF_bd n w (1 / 4) (by norm_num) (by linarith))
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun m => χ (m : ZMod d)) w (n + 1) =
        χ ((n + 1 : ℕ) : ZMod d) * b (n + 1) := by
      intro n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg]
      simp [b]
    have hL_sum : Summable (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod d) * b (n + 1)) := by
      refine Summable.of_norm_bounded
        (summable_nat_add_one_rpow (α := w.re - 1) (by linarith)) fun n => ?_
      rw [norm_mul]
      have hb : ‖b (n + 1)‖ = ((n : ℝ) + 1) ^ (-(1 + (w.re - 1))) := by
        change ‖(((n + 1 : ℕ) : ℝ) : ℂ) ^ (-w)‖ = _
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
        push_cast; simp
      rw [hb]
      calc ‖χ ((n + 1 : ℕ) : ZMod d)‖ * _ ≤ 1 * _ :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) (by positivity)
        _ = _ := one_mul _
    have hL_eq : ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod d) * b (n + 1) =
        DirichletCharacter.LFunction χ w := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hw, LSeries]
      have h0 : Summable (LSeries.term (fun m => χ (m : ZMod d)) w) := by
        rw [← summable_nat_add_iff 1]
        exact hL_sum.congr fun n => (hterm_eq n).symm
      rw [h0.tsum_eq_zero_add, LSeries.term_zero, zero_add]
      exact tsum_congr fun n => (hterm_eq n).symm
    have hrem : Tendsto (fun N : ℕ => S N * b (N + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
        (by simpa using (tendsto_nat_add_one_rpow_neg (α := w.re) (by linarith)).const_mul (d : ℝ))
      rw [norm_mul]
      have hb : ‖b (N + 1)‖ = ((N : ℝ) + 1) ^ (-w.re) := by
        change ‖(((N + 1 : ℕ) : ℝ) : ℂ) ^ (-w)‖ = _
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
        push_cast; simp
      rw [hb]
      exact mul_le_mul_of_nonneg_right (norm_char_sum_range_le hχ (N + 1)) (by positivity)
    have ht1 : Tendsto (fun N => ∑ n ∈ Finset.range N, F n w) atTop (𝓝 (∑' n, F n w)) :=
      hF_sum.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N => ∑ n ∈ Finset.range N, F n w) atTop
        (𝓝 (DirichletCharacter.LFunction χ w)) := by
      simp_rw [hpart]
      have hsub := hL_sum.hasSum.tendsto_sum_nat.sub hrem
      rwa [hL_eq, sub_zero] at hsub
    exact tendsto_nhds_unique ht2 ht1
  have heq_Ω : Set.EqOn (DirichletCharacter.LFunction χ) (fun w => ∑' n, F n w) Ω := by
    apply (hL_diff.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_eventuallyEq
      (htsum_diff.analyticOnNhd hΩ_open) hΩ_conv.isPreconnected
      (z₀ := (2 : ℂ)) (by simp [Ω]; norm_num)
    have hnhds : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnhds] with w hw using heq_gt1 w hw
  rw [heq_Ω (by change 1 / 4 < s.re; linarith)]
  have hu := (summable_nat_add_one_rpow (α := 1 / 2) (by norm_num)).mul_left ((d : ℝ) * ‖s‖)
  calc ‖∑' n, F n s‖
      ≤ ∑' n, ‖F n s‖ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => hF_bd n s (1 / 2) (by norm_num) hs) hu)
    _ ≤ ∑' n : ℕ, (d : ℝ) * ‖s‖ * ((n : ℝ) + 1) ^ (-(1 + (1 / 2 : ℝ))) :=
        Summable.tsum_le_tsum (fun n => hF_bd n s (1 / 2) (by norm_num) hs)
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun n => hF_bd n s (1 / 2) (by norm_num) hs) hu) hu
    _ = (d : ℝ) * ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + (1 / 2 : ℝ))) := tsum_mul_left
    _ ≤ (d : ℝ) * ‖s‖ * (1 + 1 / (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (tsum_nat_add_one_rpow_le (by norm_num)) (by positivity)
    _ = 3 * (d : ℝ) * ‖s‖ := by ring

/-- Polynomial growth bound `‖ζ(s)‖ ≤ 1 / ‖s - 1‖ + 3 ‖s‖` for `Re s ≥ 1/2` and `Im s ≠ 0`. -/
theorem norm_riemannZeta_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (him : s.im ≠ 0) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 3 * ‖s‖ := by
  let G : ℕ → ℂ → ℂ := fun n w =>
    (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-w) -
      ((((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - w) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - w)) / (1 - w)
  have hG_bd : ∀ (n : ℕ) (w : ℂ) (α : ℝ), w ≠ 1 → 0 < α → α ≤ w.re →
      ‖G n w‖ ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α)) := by
    intro n w α hw1 hα hαw
    have hab : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
    have h0 : (0 : ℝ) ∉ Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2) := by
      rw [Set.uIcc_of_le hab, Set.mem_Icc]; intro h; linarith
    have hint := integral_cpow (a := (n : ℝ) + 1) (b := (n : ℝ) + 2) (r := -w)
      (Or.inr ⟨by intro h; apply hw1; linear_combination -h, h0⟩)
    have he : -w + 1 = 1 - w := by ring
    rw [he] at hint
    have hGeq : G n w = ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2),
        ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-w) - (t : ℂ) ^ (-w)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_cpow (Or.inr h0)),
        intervalIntegral.integral_const, hint]
      simp [G]; ring
    rw [hGeq]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-w) - (t : ℂ) ^ (-w))
      (a := (n : ℝ) + 1) (b := (n : ℝ) + 2)
      (C := ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α))) (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        have h1 := norm_cpow_neg_sub_le (x := (n : ℝ) + 1) (y := t) (s := w)
          (by linarith) ht.1.le (by linarith)
        have hrp : ((n : ℝ) + 1) ^ (-w.re - 1) ≤ ((n : ℝ) + 1) ^ (-(1 + α)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hty : t - ((n : ℝ) + 1) ≤ 1 := by linarith [ht.2]
        calc _ ≤ ‖w‖ * (t - ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (-w.re - 1) := h1
          _ ≤ ‖w‖ * 1 * ((n : ℝ) + 1) ^ (-(1 + α)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hty (norm_nonneg _)) hrp
                (by positivity) (by positivity)
          _ = ‖w‖ * ((n : ℝ) + 1) ^ (-(1 + α)) := by ring)
    rw [show |((n : ℝ) + 2) - ((n : ℝ) + 1)| = 1 by norm_num, mul_one] at hbd
    exact hbd
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → riemannZeta w - 1 / (w - 1) = ∑' n, G n w := by
    intro w hw
    have hw1 : w ≠ 1 := by intro h; subst h; simp at hw
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, G n w =
        (∑ n ∈ Finset.range N, (1 : ℂ) / ((n : ℂ) + 1) ^ w) -
          ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - w) - 1) / (1 - w) := by
      intro N
      simp only [G, Finset.sum_sub_distrib, ← Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Complex.cpow_neg, one_div]; push_cast; rfl
      · congr 1
        have htel := Finset.sum_range_sub (fun k : ℕ => (((k : ℝ) + 1 : ℝ) : ℂ) ^ (1 - w)) N
        convert htel using 1
        · rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
        · simp
    have hG_sum : Summable (fun n => G n w) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow (α := 1 / 4) (by norm_num)).mul_left ‖w‖)
        (fun n => hG_bd n w (1 / 4) hw1 (by norm_num) (by linarith))
    have hz_sum : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ w) := by
      refine Summable.of_norm_bounded
        (summable_nat_add_one_rpow (α := w.re - 1) (by linarith)) fun n => ?_
      rw [one_div, norm_inv, show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_neg (by positivity)]
      have : -(1 + (w.re - 1)) = -w.re := by ring
      rw [this]
    have hrem : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - w)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - w)‖) =
          fun N : ℕ => ((N : ℝ) + 1) ^ (-(w.re - 1)) := by
        ext N; rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
      rw [this]
      exact tendsto_nat_add_one_rpow_neg (by linarith)
    have ht1 := hG_sum.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N => ∑ n ∈ Finset.range N, G n w) atTop
        (𝓝 (riemannZeta w - 1 / (w - 1))) := by
      simp_rw [hpart]
      have hsub := hz_sum.hasSum.tendsto_sum_nat.sub ((hrem.sub_const 1).div_const (1 - w))
      rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hw] at hsub
      convert hsub using 2
      have hwm : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      field_simp [h1w, hwm]; ring
    exact tendsto_nhds_unique ht2 ht1
  have heq_on : ∀ (Ω : Set ℂ) (z₀ : ℂ), IsOpen Ω → Convex ℝ Ω →
      (∀ w ∈ Ω, 1 / 4 < w.re ∧ w ≠ 1) → z₀ ∈ Ω → 1 < z₀.re → s ∈ Ω →
      riemannZeta s - 1 / (s - 1) = ∑' n, G n s := by
    intro Ω z₀ hΩo hΩc hΩp hz₀ hz₀r hsΩ
    have hGd : DifferentiableOn ℂ (fun w => ∑' n, G n w) Ω := by
      intro w₀ hw₀
      let B := ‖w₀‖ + 1
      let U := Ω ∩ {w | ‖w‖ < B}
      have hUo : IsOpen U := hΩo.inter (isOpen_lt continuous_norm continuous_const)
      have hu := (summable_nat_add_one_rpow (α := 1 / 4) (by norm_num)).mul_left B
      have hfn : ∀ n, DifferentiableOn ℂ (G n) U := fun n w hw => by
        have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
        have h2 : (((n : ℝ) + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 2 ≠ 0)
        have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr (hΩp w hw.1).2.symm
        exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
          ((((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2) |>.sub
            (((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1))).div
            ((differentiableAt_const 1).sub differentiableAt_id) hw1)).differentiableWithinAt
      have hdU := Complex.differentiableOn_tsum_of_summable_norm hu hfn hUo (fun n w hw => by
        refine (hG_bd n w (1 / 4) (hΩp w hw.1).2 (by norm_num) (hΩp w hw.1).1.le).trans ?_
        gcongr; exact hw.2.le)
      exact (hdU.differentiableAt (hUo.mem_nhds ⟨hw₀, by dsimp [B]; linarith⟩)).differentiableWithinAt
    have hzd : DifferentiableOn ℂ (fun w => riemannZeta w - 1 / (w - 1)) Ω := fun w hw =>
      ((differentiableAt_riemannZeta (hΩp w hw).2).sub
        ((differentiableAt_const 1).div (differentiableAt_id.sub_const 1)
          (sub_ne_zero.mpr (hΩp w hw).2))).differentiableWithinAt
    have hEq := (hzd.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq
      (hGd.analyticOnNhd hΩo) hΩc.isPreconnected hz₀ (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀r]
          with w hw using heq_gt1 w hw)
    exact hEq hsΩ
  have hseq : riemannZeta s - 1 / (s - 1) = ∑' n, G n s := by
    rcases lt_or_gt_of_ne him with hlt | hgt
    · refine heq_on {w | 1 / 4 < w.re ∧ w.im < 0} (2 - I)
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_im continuous_const))
        (fun x hx y hy a b ha hb hab => by
          simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] at hx hy ⊢
          rcases eq_or_lt_of_le ha with rfl | ha' <;> exact ⟨by nlinarith, by nlinarith⟩)
        (fun w hw => ⟨hw.1, by intro h; subst h; simp at hw⟩)
        (by simp; norm_num) (by simp) ⟨by linarith, hlt⟩
    · refine heq_on {w | 1 / 4 < w.re ∧ 0 < w.im} (2 + I)
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_const Complex.continuous_im))
        (fun x hx y hy a b ha hb hab => by
          simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] at hx hy ⊢
          rcases eq_or_lt_of_le ha with rfl | ha' <;> exact ⟨by nlinarith, by nlinarith⟩)
        (fun w hw => ⟨hw.1, by intro h; subst h; simp at hw⟩)
        (by simp; norm_num) (by simp) ⟨by linarith, hgt⟩
  have hs1 : s ≠ 1 := by intro h; subst h; simp at him
  have hu := (summable_nat_add_one_rpow (α := 1 / 2) (by norm_num)).mul_left ‖s‖
  have hsum_le : ‖∑' n, G n s‖ ≤ 3 * ‖s‖ := by
    have hns := Summable.of_nonneg_of_le (fun n => norm_nonneg (G n s))
      (fun n => hG_bd n s (1 / 2) hs1 (by norm_num) hs) hu
    calc ‖∑' n, G n s‖ ≤ ∑' n, ‖G n s‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n : ℕ, ‖s‖ * ((n : ℝ) + 1) ^ (-(1 + (1 / 2 : ℝ))) :=
          hns.tsum_le_tsum (fun n => hG_bd n s (1 / 2) hs1 (by norm_num) hs) hu
      _ = ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + (1 / 2 : ℝ))) := tsum_mul_left
      _ ≤ ‖s‖ * (1 + 1 / (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_nat_add_one_rpow_le (by norm_num)) (norm_nonneg _)
      _ = 3 * ‖s‖ := by ring
  calc ‖riemannZeta s‖ = ‖1 / (s - 1) + (riemannZeta s - 1 / (s - 1))‖ := by ring_nf
    _ ≤ ‖1 / (s - 1)‖ + ‖riemannZeta s - 1 / (s - 1)‖ := norm_add_le _ _
    _ = 1 / ‖s - 1‖ + ‖∑' n, G n s‖ := by rw [norm_div, norm_one, hseq]
    _ ≤ 1 / ‖s - 1‖ + 3 * ‖s‖ := by linarith

/-- Lower bound `‖L(χ, s)⁻¹‖ ≤ 2 / η` on `Re s = 1 + η` for `0 < η ≤ 1`. -/
theorem norm_inv_LFunction_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hs : s.re = 1 + η) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 2 / η := by
  have hs1 : 1 < s.re := by linarith
  let f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod d)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))
  have hmul : DirichletCharacter.LFunction χ s * LSeries f s = 1 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  have hinv : (DirichletCharacter.LFunction χ s)⁻¹ = LSeries f s :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv, LSeries]
  have hterm : ∀ n : ℕ, ‖LSeries.term f s (n + 1)‖ ≤ ((n : ℝ) + 1) ^ (-(1 + η)) := by
    intro n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div]
    have hmu : ‖(ArithmeticFunction.moebius (n + 1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      by_cases hsq : Squarefree (n + 1)
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    have hf : ‖f (n + 1)‖ ≤ 1 := by
      simp only [f, Pi.mul_apply, norm_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (χ.norm_le_one _) hmu (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hden : ‖((n + 1 : ℕ) : ℂ) ^ s‖ = ((n : ℝ) + 1) ^ (1 + η) := by
      rw [show ((n + 1 : ℕ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hs]
    rw [hden, Real.rpow_neg (by positivity), ← one_div]
    exact div_le_div_of_nonneg_right hf (by positivity)
  have hu := summable_nat_add_one_rpow hη
  have hns : Summable (fun n => ‖LSeries.term f s (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hu
  have hfs : Summable (LSeries.term f s) := by
    rw [← summable_nat_add_iff 1]
    exact hns.of_norm
  rw [hfs.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  calc ‖∑' n, LSeries.term f s (n + 1)‖
      ≤ ∑' n, ‖LSeries.term f s (n + 1)‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + η)) := hns.tsum_le_tsum hterm hu
    _ ≤ 1 + 1 / η := tsum_nat_add_one_rpow_le hη
    _ ≤ 2 / η := by
        have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη).mpr hη1
        have h2 : 2 / η = 1 / η + 1 / η := by ring
        linarith

theorem norm_inv_riemannZeta_le {s : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : s.re = 1 + η) : ‖(riemannZeta s)⁻¹‖ ≤ 2 / η := by
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
  exact norm_inv_LFunction_le 1 hη hη1 hs

theorem neg_logDeriv_LFunction_eq_LSeries {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      LSeries ((fun n : ℕ => χ (n : ZMod d)) * (fun n : ℕ => (Λ n : ℂ))) s := by
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] LSeries (fun n => χ (n : ZMod d)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
      with w hw using DirichletCharacter.LFunction_eq_LSeries χ hw
  rw [hev.deriv_eq, hev.self_of_nhds, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

theorem summable_vonMangoldt_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Λ n / (n : ℝ) ^ σ) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm
  refine h.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.ofReal_re]

theorem tsum_vonMangoldt_eq_neg_re_logDeriv_zeta {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, Λ n / (n : ℝ) ^ σ =
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hσ), LSeries]
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div, Complex.ofReal_re]

/-- Uniform bound `∑ Λ(n) / n^{1+η} ≤ 1 / η + C₀` for `0 < η ≤ 1`. -/
theorem exists_zeta_logDeriv_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + η) ≤ 1 / η + C₀ := by
  obtain ⟨M, hM⟩ := log_deriv_riemannZeta_add_inv_sub_bounded.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM
  obtain ⟨r, hr, hrb⟩ := hM
  let δ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hsmall : ∀ η : ℝ, 0 < η → η ≤ δ →
      ∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + η) ≤ 1 / η + M := by
    intro η hη hηδ
    have hdist : dist (((1 + η : ℝ) : ℂ)) 1 < r := by
      rw [dist_eq_norm, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hη.le]
      exact hηδ.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hne : ((1 + η : ℝ) : ℂ) ∈ ({1} : Set ℂ)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hb := hrb hdist hne
    rw [norm_one, mul_one] at hb
    rw [tsum_vonMangoldt_eq_neg_re_logDeriv_zeta (by linarith)]
    have hre := Complex.abs_re_le_norm
      (deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ) +
        (((1 + η : ℝ) : ℂ) - 1)⁻¹)
    have hinv_re : ((((1 + η : ℝ) : ℂ) - 1)⁻¹).re = 1 / η := by
      rw [show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [Complex.add_re, hinv_re] at hre
    rw [neg_div, Complex.neg_re]
    linarith [neg_le_abs ((deriv riemannZeta ((1 + η : ℝ) : ℂ) /
      riemannZeta ((1 + η : ℝ) : ℂ)).re + 1 / η)]
  refine ⟨max 1 (1 / δ + M), le_max_left _ _, fun η hη _ => ?_⟩
  rcases le_total η δ with h | h
  · have := hsmall η hη h
    have hδi : 0 < 1 / δ := by positivity
    linarith [le_max_right (1 : ℝ) (1 / δ + M)]
  · have hmono : ∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + η) ≤
        ∑' n : ℕ, Λ n / (n : ℝ) ^ (1 + δ) := by
      refine (summable_vonMangoldt_div_rpow (by linarith)).tsum_le_tsum (fun n => ?_)
        (summable_vonMangoldt_div_rpow (by linarith))
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    have h1 := hsmall δ hδ_pos le_rfl
    have h2 : 0 < 1 / η := by positivity
    linarith [le_max_right (1 : ℝ) (1 / δ + M)]

theorem norm_logDeriv_LFunction_le_vonMangoldt {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      ∑' n : ℕ, Λ n / (n : ℝ) ^ s.re := by
  have heq := neg_logDeriv_LFunction_eq_LSeries χ hs
  rw [← norm_neg, ← neg_div, heq, LSeries]
  let f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod d)) * (fun n : ℕ => (Λ n : ℂ))
  have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ Λ n / (n : ℝ) ^ s.re := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, norm_div]
      simp only [f, Pi.mul_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hnum : ‖χ (n : ZMod d)‖ * Λ n ≤ Λ n := by
        simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod d))
          (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      exact div_le_div_of_nonneg_right hnum (by positivity)
  have hu := summable_vonMangoldt_div_rpow hs
  have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hu
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hterm hu)

/-- The classical 3-4-1 trigonometric inequality for Dirichlet `L`-functions. -/
theorem three_four_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {η : ℝ} (hη : 0 < η) (t : ℝ) :
    0 ≤ 3 * (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d))
            ((1 + η : ℝ) : ℂ) /
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) ((1 + η : ℝ) : ℂ)).re) +
      4 * (-(deriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + t * I) /
          DirichletCharacter.LFunction χ (((1 + η : ℝ) : ℂ) + t * I)).re) +
      (-(deriv (DirichletCharacter.LFunction (χ ^ 2)) (((1 + η : ℝ) : ℂ) + (2 * t : ℝ) * I) /
          DirichletCharacter.LFunction (χ ^ 2) (((1 + η : ℝ) : ℂ) + (2 * t : ℝ) * I)).re) := by
  let s0 : ℂ := ((1 + η : ℝ) : ℂ)
  let s1 : ℂ := s0 + t * I
  let s2 : ℂ := s0 + (2 * t : ℝ) * I
  have hs0 : 1 < s0.re := by simp [s0, hη]
  have hs1 : 1 < s1.re := by simp [s1, s0, hη]
  have hs2 : 1 < s2.re := by simp [s2, s0, hη]
  let g : DirichletCharacter ℂ d → ℂ → ℕ → ℝ := fun ψ s n =>
    (LSeries.term ((fun m : ℕ => ψ (m : ZMod d)) * (fun m : ℕ => (Λ m : ℂ))) s n).re
  have hsum : ∀ (ψ : DirichletCharacter ℂ d) (s : ℂ), 1 < s.re → Summable (g ψ s) :=
    fun ψ s hs => Complex.reCLM.summable (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs)
  have hrep : ∀ (ψ : DirichletCharacter ℂ d) (s : ℂ), 1 < s.re →
      -(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s).re =
        ∑' n, g ψ s n := by
    intro ψ s hs
    rw [← Complex.neg_re, ← neg_div, neg_logDeriv_LFunction_eq_LSeries ψ hs, LSeries,
      Complex.re_tsum (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs)]
  rw [hrep 1 s0 hs0, hrep χ s1 hs1, hrep (χ ^ 2) s2 hs2]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((hsum 1 s0 hs0).mul_left 3).tsum_add ((hsum χ s1 hs1).mul_left 4),
    ← (((hsum 1 s0 hs0).mul_left 3).add ((hsum χ s1 hs1).mul_left 4)).tsum_add
      (hsum (χ ^ 2) s2 hs2)]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [g, LSeries.term_zero]
  · by_cases hu : IsUnit (n : ZMod d)
    · rcases hu with ⟨u, hu_eq⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      let z : ℂ := χ (n : ZMod d) * ((n : ℝ) : ℂ) ^ (-(t * I))
      have hχ_norm : ‖χ (n : ZMod d)‖ = 1 := by
        have hpow : (χ (n : ZMod d)) ^ Fintype.card (ZMod d)ˣ = 1 := by
          rw [← hu_eq, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        have hnp : ‖χ (n : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ = 1 := by
          rw [← norm_pow, hpow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnp
      have hz_norm : ‖z‖ = 1 := by
        rw [norm_mul, hχ_norm, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [hz_norm, one_pow, Complex.normSq_apply] at this
        nlinarith
      let c : ℝ := Λ n / (n : ℝ) ^ (1 + η)
      have hc_nn : 0 ≤ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      have hbase : ((n : ℂ) ^ s0) = (((n : ℝ) ^ (1 + η) : ℝ) : ℂ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow hn_pos.le]
      have hg0 : g 1 s0 n = c := by
        simp only [g, LSeries.term_of_ne_zero hn, Pi.mul_apply, hbase]
        have h1 : (1 : DirichletCharacter ℂ d) (n : ZMod d) = 1 :=
          MulChar.one_apply ⟨u, hu_eq⟩
        rw [h1, one_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      have hg1 : g χ s1 n = c * z.re := by
        simp only [g, LSeries.term_of_ne_zero hn, Pi.mul_apply]
        have hcp : (n : ℂ) ^ s1 = (((n : ℝ) ^ (1 + η) : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (t * I) := by
          rw [show s1 = s0 + t * I from rfl, Complex.cpow_add _ _ (by exact_mod_cast hn), hbase]
          simp
        rw [hcp]
        have hval : χ (n : ZMod d) * (Λ n : ℂ) /
            ((((n : ℝ) ^ (1 + η) : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (t * I)) = (c : ℂ) * z := by
          simp only [c, z, Complex.ofReal_div, Complex.cpow_neg]
          rw [div_mul_eq_div_div, div_eq_mul_inv (b := ((n : ℝ) : ℂ) ^ (t * I))]
          ring
        rw [hval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hg2 : g (χ ^ 2) s2 n = c * (z ^ 2).re := by
        simp only [g, LSeries.term_of_ne_zero hn, Pi.mul_apply]
        have hcp : (n : ℂ) ^ s2 =
            (((n : ℝ) ^ (1 + η) : ℝ) : ℂ) * (((n : ℝ) : ℂ) ^ (t * I)) ^ 2 := by
          rw [show s2 = s0 + (t * I + t * I) by simp [s2]; ring,
            Complex.cpow_add _ _ (by exact_mod_cast hn),
            Complex.cpow_add _ _ (by exact_mod_cast hn), hbase, sq]
          simp
        have hχ2 : (χ ^ 2) (n : ZMod d) = (χ (n : ZMod d)) ^ 2 := by
          rw [sq, MulChar.mul_apply, sq]
        rw [hcp, hχ2]
        have hval : (χ (n : ZMod d)) ^ 2 * (Λ n : ℂ) /
            ((((n : ℝ) ^ (1 + η) : ℝ) : ℂ) * (((n : ℝ) : ℂ) ^ (t * I)) ^ 2) =
            (c : ℂ) * z ^ 2 := by
          simp only [c, z, Complex.ofReal_div, Complex.cpow_neg, mul_pow, inv_pow]
          rw [div_mul_eq_div_div, div_eq_mul_inv (b := (((n : ℝ) : ℂ) ^ (t * I)) ^ 2)]
          ring
        rw [hval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hg0, hg1, hg2]
      have hz2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq, Complex.mul_re]
      rw [hz2]
      have htrig : 0 ≤ 3 + 4 * z.re + (z.re ^ 2 - z.im ^ 2) := by
        nlinarith [sq_nonneg (1 + z.re)]
      nlinarith
    · simp only [g, LSeries.term_of_ne_zero hn, Pi.mul_apply,
        MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.zero_re, mul_zero, add_zero, le_refl]

/-- Compare `-Re (L'/L)(1, s)` with `-Re (ζ'/ζ)(s)` for `Re s > 1`. -/
theorem neg_re_logDeriv_triv_le_zeta {d : ℕ} [NeZero d] {s : ℂ} (hs : 1 < s.re) :
    -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) s).re ≤
      -(deriv riemannZeta s / riemannZeta s).re + ∑ p ∈ d.primeFactors, Real.log p := by
  have hprod_ld : ∀ (P : Finset ℕ), (∀ p ∈ P, 2 ≤ p) →
      let E : ℂ → ℂ := fun w => ∏ p ∈ P, (1 - (p : ℂ) ^ (-w))
      DifferentiableAt ℂ E s ∧ E s ≠ 0 ∧ ‖deriv E s / E s‖ ≤ ∑ p ∈ P, Real.log p := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert p P hpP ih =>
      intro hP
      have hp2 : 2 ≤ p := hP p (Finset.mem_insert_self _ _)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      rcases ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)) with ⟨hEd, hEne, hEbd⟩
      let fp : ℂ → ℂ := fun w => 1 - (p : ℂ) ^ (-w)
      let EP : ℂ → ℂ := fun w => ∏ q ∈ P, (1 - (q : ℂ) ^ (-w))
      have hfp_deriv : HasDerivAt fp (Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) s := by
        have h1 : HasDerivAt (fun w : ℂ => (p : ℂ) ^ (-w))
            ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
          (hasDerivAt_id s).neg.const_cpow (Or.inl hp_ne)
        have h2 := (hasDerivAt_const s (1 : ℂ)).sub h1
        convert h2 using 1; ring
      have hps_norm : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
        have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2r
      have hfp_ge : 1 / 2 ≤ ‖fp s‖ := by
        have h := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
        rw [norm_one] at h; dsimp [fp]; linarith
      have hfp_ne : fp s ≠ 0 := norm_pos_iff.mp (by linarith)
      have hfp_bd : ‖deriv fp s / fp s‖ ≤ Real.log p := by
        rw [hfp_deriv.deriv, norm_div, norm_mul,
          show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← Complex.ofReal_log hp_pos.le,
          Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))]
        have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
        rw [div_le_iff₀ (by linarith)]
        have hps' : ‖((p : ℝ) : ℂ) ^ (-s)‖ ≤ 1 / 2 := by simpa using hps_norm
        nlinarith
      have hfun : (fun w => ∏ q ∈ insert p P, (1 - (q : ℂ) ^ (-w))) = fun w => fp w * EP w := by
        ext w; simp [fp, EP, Finset.prod_insert hpP]
      dsimp only
      rw [hfun, Finset.prod_insert hpP, Finset.sum_insert hpP]
      have hmuld : HasDerivAt (fun w => fp w * EP w)
          (deriv fp s * EP s + fp s * deriv EP s) s :=
        hfp_deriv.differentiableAt.hasDerivAt.mul hEd.hasDerivAt
      refine ⟨hmuld.differentiableAt, mul_ne_zero hfp_ne hEne, ?_⟩
      rw [hmuld.deriv]
      have hsplit : (deriv fp s * EP s + fp s * deriv EP s) / (fp s * EP s) =
          deriv fp s / fp s + deriv EP s / EP s := by
        have hEne' : EP s ≠ 0 := hEne
        field_simp [hfp_ne, hEne']
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hfp_bd hEbd)
  rcases hprod_ld d.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    with ⟨hEd, hEne, hEbd⟩
  let E : ℂ → ℂ := fun w => ∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-w))
  have hs1 : s ≠ 1 := by intro h; subst h; simp at hs
  have hev : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) =ᶠ[𝓝 s]
      fun w => E w * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw
  have hzd := differentiableAt_riemannZeta hs1
  have hzne := riemannZeta_ne_zero_of_one_le_re hs.le
  have hmuld : HasDerivAt (fun w => E w * riemannZeta w)
      (deriv E s * riemannZeta s + E s * deriv riemannZeta s) s :=
    hEd.hasDerivAt.mul hzd.hasDerivAt
  rw [hev.deriv_eq, hev.self_of_nhds, hmuld.deriv]
  dsimp only
  have hsplit : (deriv E s * riemannZeta s + E s * deriv riemannZeta s) / (E s * riemannZeta s) =
      deriv E s / E s + deriv riemannZeta s / riemannZeta s := by
    have hEne' : E s ≠ 0 := hEne
    field_simp [hEne', hzne]
  rw [hsplit, Complex.add_re]
  have hre := Complex.abs_re_le_norm (deriv E s / E s)
  linarith [neg_le_abs (deriv E s / E s).re]

end LoopsUnboundedAux
