module

public import Solution.Combinatorics
import Solution.LBounds
import Solution.ZeroFree
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace LoopsUnboundedAux

open Complex MeasureTheory Set Filter
open scoped Topology ArithmeticFunction

/-- Smooth kernel `w(x) = (1 - x)^2` on `(-∞, 1]`, `0` on `(1, ∞)`. -/
private noncomputable def smoothW (x : ℝ) : ℝ := if x ≤ 1 then (1 - x) ^ 2 else 0

private noncomputable def smoothWC (x : ℝ) : ℂ := (smoothW x : ℂ)

private noncomputable def kernelK (s : ℂ) : ℂ := 2 / (s * (s + 1) * (s + 2))

private lemma smoothW_nonneg (x : ℝ) : 0 ≤ smoothW x := by
  unfold smoothW; split_ifs <;> positivity

private lemma smoothW_le_one {x : ℝ} (hx : 0 ≤ x) : smoothW x ≤ 1 := by
  unfold smoothW; split_ifs with h <;> nlinarith

private lemma smoothW_ge_quarter {x : ℝ} (hx : x ≤ 1 / 2) : 1 / 4 ≤ smoothW x := by
  unfold smoothW; rw [ite_eq_left (by linarith)]; nlinarith

private lemma smoothWC_continuous : Continuous smoothWC := by
  apply Complex.continuous_ofReal.comp
  have h : smoothW = fun x : ℝ => (max (1 - x) 0) ^ 2 := by
    ext x; unfold smoothW; split_ifs with hx
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]; norm_num
  rw [h]; fun_prop

private lemma mellin_smoothWC_eq {s : ℂ} (hs : 1 ≤ s.re) :
    mellin smoothWC s = kernelK s := by
  unfold mellin
  have hset : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • smoothWC t =
      ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • smoothWC t := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet Ioc_subset_Ioi_self ?_
    refine Eventually.of_forall fun t ht => ?_
    have ht1 : ¬ t ≤ 1 := fun h => ht.2 ⟨ht.1, h⟩
    simp [smoothWC, smoothW, ht1]
  rw [hset, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) • smoothWC t =
      ∫ t in (0 : ℝ)..1, ((t : ℂ) ^ (s - 1) - 2 * (t : ℂ) ^ s + (t : ℂ) ^ (s + 1)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    simp only [smul_eq_mul, smoothWC, smoothW, ite_eq_left ht.2, ofReal_pow, ofReal_sub, ofReal_one]
    have h1 : (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ s := by
      have hc := Complex.cpow_add (s - 1) 1 ht_ne
      rw [Complex.cpow_one, sub_add_cancel] at hc
      exact hc.symm
    have h2 : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 = (t : ℂ) ^ (s + 1) := by
      rw [sq, ← mul_assoc, h1, Complex.cpow_add s 1 ht_ne, Complex.cpow_one]
    calc (t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ 2
        = (t : ℂ) ^ (s - 1) - 2 * ((t : ℂ) ^ (s - 1) * (t : ℂ)) +
            (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 := by ring
      _ = (t : ℂ) ^ (s - 1) - 2 * (t : ℂ) ^ s + (t : ℂ) ^ (s + 1) := by rw [h1, h2]
  rw [hcongr]
  have hi0 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp; linarith))
  have hi1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow (Or.inl (by linarith))
  have hi2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow (Or.inl (by simp; linarith))
  rw [intervalIntegral.integral_add (hi0.sub (hi1.const_mul 2)) hi2,
    intervalIntegral.integral_sub hi0 (hi1.const_mul 2),
    intervalIntegral.integral_const_mul,
    integral_cpow (Or.inl (by simp; linarith)),
    integral_cpow (Or.inl (by linarith)),
    integral_cpow (Or.inl (by simp; linarith))]
  have hs0 : s ≠ 0 := by intro h; subst h; norm_num at hs
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have he0 : s - 1 + 1 = s := by ring
  have he2 : s + 1 + 1 = s + 2 := by ring
  rw [he0, he2, ofReal_one, ofReal_zero, one_cpow, one_cpow, one_cpow,
    zero_cpow hs0, zero_cpow hs1, zero_cpow hs2]
  unfold kernelK
  field_simp [hs0, hs1, hs2]
  ring

private lemma norm_kernelK_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖kernelK s‖ ≤ 4 * (1 + s.im ^ 2)⁻¹ ∧
      (0 < |s.im| → ‖kernelK s‖ ≤ 2 / |s.im| * (1 + s.im ^ 2)⁻¹) := by
  have h1 : 1 + s.im ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
    have ha : 1 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]; nlinarith
    have hb : 1 + s.im ^ 2 ≤ ‖s + 2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero]; nlinarith
    have ha' : Real.sqrt (1 + s.im ^ 2) ≤ ‖s + 1‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ha⟩
    have hb' : Real.sqrt (1 + s.im ^ 2) ≤ ‖s + 2‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hb⟩
    calc 1 + s.im ^ 2 = Real.sqrt (1 + s.im ^ 2) * Real.sqrt (1 + s.im ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖s + 1‖ * ‖s + 2‖ := mul_le_mul ha' hb' (Real.sqrt_nonneg _) (norm_nonneg _)
  have hpos : 0 < 1 + s.im ^ 2 := by positivity
  have hs_ge : 1 / 2 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s; linarith [le_abs_self s.re]
  have hnorm : ‖kernelK s‖ = 2 / (‖s‖ * (‖s + 1‖ * ‖s + 2‖)) := by
    simp only [kernelK, norm_div, norm_mul, Complex.norm_ofNat, mul_assoc]
  have hden_pos : 0 < ‖s‖ * (‖s + 1‖ * ‖s + 2‖) := mul_pos (by linarith) (by linarith)
  constructor
  · rw [hnorm, div_le_iff₀ hden_pos]
    have : 4 * (1 + s.im ^ 2)⁻¹ * (‖s‖ * (‖s + 1‖ * ‖s + 2‖)) ≥
        4 * (1 + s.im ^ 2)⁻¹ * ((1 / 2) * (1 + s.im ^ 2)) := by
      gcongr
    have heq : 4 * (1 + s.im ^ 2)⁻¹ * ((1 / 2) * (1 + s.im ^ 2)) = 2 := by field_simp; ring
    linarith
  · intro him
    have hsim : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    rw [hnorm, div_le_iff₀ hden_pos]
    have : 2 / |s.im| * (1 + s.im ^ 2)⁻¹ * (‖s‖ * (‖s + 1‖ * ‖s + 2‖)) ≥
        2 / |s.im| * (1 + s.im ^ 2)⁻¹ * (|s.im| * (1 + s.im ^ 2)) := by
      gcongr
    have heq : 2 / |s.im| * (1 + s.im ^ 2)⁻¹ * (|s.im| * (1 + s.im ^ 2)) = 2 := by
      field_simp
    linarith

private lemma kernelK_continuous_vert {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Continuous (fun y : ℝ => kernelK ((σ : ℂ) + y * I)) := by
  unfold kernelK
  refine continuous_const.div ?_ (fun y => ?_)
  · fun_prop
  · have hne : ∀ k : ℂ, 0 ≤ k.re → (σ : ℂ) + y * I + k ≠ 0 := by
      intro k hk h; have := congrArg Complex.re h; simp at this; linarith
    exact mul_ne_zero (mul_ne_zero (by simpa using hne 0 le_rfl) (hne 1 (by simp)))
      (hne 2 (by simp))

private lemma kernelK_integrable_vert {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Integrable (fun y : ℝ => kernelK ((σ : ℂ) + y * I)) volume := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono'
    (kernelK_continuous_vert hσ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  simpa using (norm_kernelK_le (s := (σ : ℂ) + y * I) (by simpa using hσ)).1

private lemma smoothWC_eq_mellinInv {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    smoothWC x = (1 / (2 * Real.pi) : ℝ) •
      ∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + y * I)) * kernelK ((σ : ℂ) + y * I) := by
  have hmc : MellinConvergent smoothWC (σ : ℂ) := by
    unfold MellinConvergent
    have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • smoothWC t) (Ioc 0 1) := by
      have h0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_cpow (a := 0) (b := 1)
          (Or.inl (by simp; linarith))).1
      refine h0.norm.mono' ?_ ?_
      · exact h0.aestronglyMeasurable.smul smoothWC_continuous.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_smul]
        have hw : ‖smoothWC t‖ ≤ 1 := by
          simp [smoothWC, Real.norm_of_nonneg (smoothW_nonneg t), smoothW_le_one ht.1.le]
        simpa using mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    refine hi.union ?_
    refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [smoothWC, smoothW, not_le.mpr ht]
  have hvi : Complex.VerticalIntegrable (mellin smoothWC) σ volume := by
    refine (kernelK_integrable_vert (σ := σ) (by linarith)).congr (Eventually.of_forall fun y => ?_)
    exact (mellin_smoothWC_eq (by simp [hσ])).symm
  have h := (mellinInv_mellin_eq σ smoothWC hx hmc hvi smoothWC_continuous.continuousAt).symm
  rw [h, mellinInv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only; rw [smul_eq_mul, mellin_smoothWC_eq (by simp [hσ])]

private lemma integral_inv_one_add_sq_le_four :
    ∫ y : ℝ, (1 + y ^ 2)⁻¹ ≤ 4 := by
  have ht : Tendsto (fun R : ℝ => ∫ y in (-R)..R, (1 + y ^ 2)⁻¹) atTop
      (𝓝 (∫ y : ℝ, (1 + y ^ 2)⁻¹)) :=
    intervalIntegral_tendsto_integral integrable_inv_one_add_sq
      tendsto_neg_atTop_atBot tendsto_id
  refine le_of_tendsto ht (Eventually.of_forall fun R => ?_)
  rw [integral_inv_one_add_sq]
  have h1 := Real.arctan_lt_pi_div_two R
  have h2 := Real.neg_pi_div_two_lt_arctan (-R)
  have hpi := Real.pi_lt_four
  linarith

/-- Uniform smoothed error bound for every nontrivial Dirichlet character modulo an odd
`P`-smooth `d` with `log d ≤ √(log X)`. -/
private lemma exists_smoothed_char_bound :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 1 ≤ C₂ ∧
      ∀ (d : ℕ) [NeZero d], IsPSmooth d →
        ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 →
          ∀ (X : ℝ), Real.exp 4 ≤ X → Real.log (d : ℝ) ≤ Real.sqrt (Real.log X) →
            ‖∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
                χ (n : ZMod d) * (Λ n : ℂ) * smoothWC ((n : ℝ) / X)‖ ≤
              C₂ * X * Real.exp (-c₂ * Real.sqrt (Real.log X)) := by
  obtain ⟨c₁, C₁, hc₁_pos, hc₁_le, hC₁_ge, hld⟩ := exists_logDeriv_bound
  obtain ⟨C₀, hC₀_ge, hzeta_ld⟩ := exists_zeta_logDeriv_bound
  let c₂ : ℝ := c₁ / 6
  -- Note: for u = √(log X) ≥ 2, u^2 * exp(-(c₁/6) u) ≤ (24 / c₁)^2.
  let B : ℝ := 100 * (C₀ + C₁) * (24 / c₁) ^ 2
  refine ⟨c₂, max 1 B, by positivity, le_max_left _ _, ?_⟩
  intro d _ hd χ hχ X hX hlogd
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  let lX : ℝ := Real.log X
  have hlX_ge4 : 4 ≤ lX := (Real.le_log_iff_exp_le hX_pos).mpr hX
  let u : ℝ := Real.sqrt lX
  have hu_ge2 : 2 ≤ u := by
    have : Real.sqrt 4 ≤ Real.sqrt lX := Real.sqrt_le_sqrt hlX_ge4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hu_sq : u ^ 2 = lX := Real.sq_sqrt (by linarith)
  let T : ℝ := Real.exp u
  have hT_ge5 : 5 ≤ T := by
    have h1 : (3 : ℝ) ≤ Real.exp 1 + 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 2 ≤ T := Real.exp_le_exp.mpr hu_ge2
    have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hT_pos : 0 < T := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
  let LT : ℝ := Real.log ((d : ℝ) * (T + 5))
  have hLT_ge1 : 1 ≤ LT := by
    have : Real.exp 1 ≤ (d : ℝ) * (T + 5) := by nlinarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hLT_le : LT ≤ 3 * u := by
    have h1 : T + 5 ≤ 2 * T := by linarith
    have h2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    calc LT ≤ Real.log ((d : ℝ) * (2 * T)) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log (d : ℝ) + Real.log 2 + u := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) hT_pos.ne', Real.log_exp]; ring
      _ ≤ 3 * u := by linarith
  let σ₁ : ℝ := 1 + 1 / lX
  let σ₀ : ℝ := 1 - c₁ / LT
  have hσ₀_ge : 1 / 2 ≤ σ₀ := by
    have : c₁ / LT ≤ 1 / 64 := by
      calc c₁ / LT ≤ c₁ / 1 := div_le_div_of_nonneg_left hc₁_pos.le zero_lt_one hLT_ge1
        _ ≤ 1 / 64 := by linarith
    dsimp [σ₀]; linarith
  have hσ₀_le_σ₁ : σ₀ ≤ σ₁ := by
    have : 0 < c₁ / LT := by positivity
    have : 0 < 1 / lX := by positivity
    dsimp [σ₀, σ₁]; linarith
  have hσ₁_le2 : σ₁ ≤ 2 := by
    have : 1 / lX ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlX_ge4
    dsimp [σ₁]; linarith
  have hσ₁_gt1 : 1 < σ₁ := by
    have hpos1 : 0 < 1 / lX := by positivity
    dsimp [σ₁]; linarith
  let Φ : ℂ → ℂ := fun s =>
    (X : ℂ) ^ s *
      (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
      kernelK s
  -- Step 1: Mellin representation of the smoothed sum
  let a : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod d)) * (fun n : ℕ => (Λ n : ℂ))
  let termFn : ℕ → ℝ → ℂ := fun n y =>
    (X : ℂ) ^ ((σ₁ : ℂ) + y * I) * LSeries.term a ((σ₁ : ℂ) + y * I) n *
      kernelK ((σ₁ : ℂ) + y * I)
  have hX_norm : ∀ (s : ℂ), ‖(X : ℂ) ^ s‖ = X ^ s.re :=
    fun s => Complex.norm_cpow_eq_rpow_re_of_pos hX_pos s
  have hterm_bd : ∀ (n : ℕ) (y : ℝ),
      ‖termFn n y‖ ≤ (4 * X ^ σ₁ * (Λ n / (n : ℝ) ^ σ₁)) * (1 + y ^ 2)⁻¹ := by
    intro n y
    by_cases hn : n = 0
    · subst hn; simp [termFn, LSeries.term_zero]
    · dsimp [termFn]
      rw [norm_mul, norm_mul, hX_norm, show ((σ₁ : ℂ) + y * I).re = σ₁ by simp]
      have hLt : ‖LSeries.term a ((σ₁ : ℂ) + y * I) n‖ ≤ Λ n / (n : ℝ) ^ σ₁ := by
        dsimp only [a]
        rw [LSeries.term_of_ne_zero hn, norm_div, Pi.mul_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
          show ((σ₁ : ℂ) + y * I).re = σ₁ by simp]
        have hnum : ‖χ (n : ZMod d)‖ * Λ n ≤ Λ n := by
          simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod d))
            (ArithmeticFunction.vonMangoldt_nonneg (n := n))
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have hK : ‖kernelK ((σ₁ : ℂ) + y * I)‖ ≤ 4 * (1 + y ^ 2)⁻¹ := by
        simpa using (norm_kernelK_le (s := (σ₁ : ℂ) + y * I) (by simp; linarith)).1
      calc X ^ σ₁ * ‖LSeries.term a ((σ₁ : ℂ) + y * I) n‖ * ‖kernelK ((σ₁ : ℂ) + y * I)‖
          ≤ X ^ σ₁ * (Λ n / (n : ℝ) ^ σ₁) * (4 * (1 + y ^ 2)⁻¹) := by gcongr
        _ = (4 * X ^ σ₁ * (Λ n / (n : ℝ) ^ σ₁)) * (1 + y ^ 2)⁻¹ := by ring
  have hterm_int : ∀ n : ℕ, Integrable (termFn n) volume := by
    intro n
    refine (integrable_inv_one_add_sq.const_mul _).mono' ?_ (Eventually.of_forall (hterm_bd n))
    by_cases hn : n = 0
    · subst hn; simp [termFn, LSeries.term_zero]; exact continuous_const.aestronglyMeasurable
    · have hXne : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
      have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hc : Continuous (termFn n) := by
        simp only [termFn, LSeries.term_of_ne_zero hn]
        refine (Continuous.mul ?_ ?_).mul (kernelK_continuous_vert (by linarith))
        · exact (show Differentiable ℂ (fun s : ℂ => (X : ℂ) ^ s) from
            fun _ => differentiableAt_id.const_cpow (Or.inl hXne)).continuous.comp (by fun_prop)
        · exact continuous_const.div
            ((show Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ s) from
              fun _ => differentiableAt_id.const_cpow (Or.inl hnne)).continuous.comp (by fun_prop))
            (fun y => by rw [Complex.cpow_def_of_ne_zero hnne]; exact Complex.exp_ne_zero _)
      exact hc.aestronglyMeasurable
  have hterm_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖termFn n y‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_)
      ((summable_vonMangoldt_div_rpow hσ₁_gt1).mul_left (16 * X ^ σ₁))
    calc ∫ y : ℝ, ‖termFn n y‖
        ≤ ∫ y : ℝ, (4 * X ^ σ₁ * (Λ n / (n : ℝ) ^ σ₁)) * (1 + y ^ 2)⁻¹ :=
          integral_mono (hterm_int n).norm (integrable_inv_one_add_sq.const_mul _) (hterm_bd n)
      _ = (4 * X ^ σ₁ * (Λ n / (n : ℝ) ^ σ₁)) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ (4 * X ^ σ₁ * (Λ n / (n : ℝ) ^ σ₁)) * 4 :=
          mul_le_mul_of_nonneg_left integral_inv_one_add_sq_le_four (by positivity)
      _ = 16 * X ^ σ₁ * (Λ n / (n : ℝ) ^ σ₁) := by ring
  have hrep : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      χ (n : ZMod d) * (Λ n : ℂ) * smoothWC ((n : ℝ) / X) =
      (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, Φ ((σ₁ : ℂ) + y * I) := by
    have htsum_eq : ∀ y : ℝ, ∑' n : ℕ, termFn n y = Φ ((σ₁ : ℂ) + y * I) := by
      intro y
      dsimp [termFn, Φ]
      rw [tsum_mul_right, tsum_mul_left,
        neg_logDeriv_LFunction_eq_LSeries χ (by simp [hσ₁_gt1]), LSeries]
    have hswap := integral_tsum_of_summable_integral_norm hterm_int hterm_sum
    simp_rw [htsum_eq] at hswap
    rw [← hswap, ← tsum_const_smul'' (1 / (2 * Real.pi) : ℝ)]
    have hfin : ∀ n : ℕ, (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, termFn n y =
        if n ∈ Finset.Ioc 0 ⌊X⌋₊ then χ (n : ZMod d) * (Λ n : ℂ) * smoothWC ((n : ℝ) / X)
        else 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [termFn, LSeries.term_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hnx_pos : 0 < (n : ℝ) / X := div_pos hn_pos hX_pos
        have hrew : ∀ y : ℝ, termFn n y = a n *
            ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((σ₁ : ℂ) + y * I)) * kernelK ((σ₁ : ℂ) + y * I)) := by
          intro y
          set s : ℂ := (σ₁ : ℂ) + y * I
          simp only [termFn, LSeries.term_of_ne_zero hn]
          have hdiv : (((n : ℝ) / X : ℝ) : ℂ) ^ (-s) = (X : ℂ) ^ s / (n : ℂ) ^ s := by
            have h1 : (((n : ℝ) / X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnx_pos.ne'
            have h2 : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
            have h3 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
            rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
              Complex.cpow_def_of_ne_zero h3, ← Complex.exp_sub,
              show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
              ← Complex.ofReal_log hnx_pos.le, ← Complex.ofReal_log hX_pos.le,
              ← Complex.ofReal_log hn_pos.le, Real.log_div hn_pos.ne' hX_pos.ne', ofReal_sub]
            congr 1; ring
          rw [hdiv]; ring
        simp_rw [hrew]
        rw [integral_const_mul, ← mul_smul_comm, ← smoothWC_eq_mellinInv hσ₁_gt1.le hnx_pos]
        by_cases hle : n ≤ ⌊X⌋₊
        · rw [ite_eq_left (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn, hle⟩)]; rfl
        · rw [ite_eq_right (fun h => hle (Finset.mem_Ioc.mp h).2)]
          have hgt : 1 < (n : ℝ) / X := by
            rw [one_lt_div hX_pos]
            exact Nat.lt_of_floor_lt (by omega)
          simp [smoothWC, smoothW, not_le.mpr hgt]
    simp_rw [hfin]
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊X⌋₊) (fun n hn => ite_eq_right hn)]
    exact (Finset.sum_congr rfl fun n hn => ite_eq_left hn).symm
  -- Step 2: Bounds on Φ and contour shift on [σ₀, σ₁] × [-T, T]
  have hΦ_rect_bd : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → |s.im| ≤ T →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C₁ * LT ^ 2 := by
    intro s hs0 hs1 hsim
    have hL5_pos : 0 < Real.log ((d : ℝ) * (|s.im| + 5)) :=
      Real.log_pos (by nlinarith only [hd1, abs_nonneg s.im])
    have hL5_le : Real.log ((d : ℝ) * (|s.im| + 5)) ≤ LT :=
      Real.log_le_log (by positivity) (by nlinarith only [hd1, hsim])
    have hre : 1 - c₁ / Real.log ((d : ℝ) * (|s.im| + 5)) ≤ s.re := by
      have : c₁ / LT ≤ c₁ / Real.log ((d : ℝ) * (|s.im| + 5)) :=
        div_le_div_of_nonneg_left hc₁_pos.le hL5_pos hL5_le
      dsimp [σ₀] at hs0; linarith
    rcases hld d hd χ hχ s hre (hs1.trans hσ₁_le2) with ⟨hne, hbd⟩
    refine ⟨hne, ?_⟩
    rw [neg_div, norm_neg]
    exact hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL5_pos.le hL5_le 2) (by linarith))
  have hΦ_diff : DifferentiableOn ℂ Φ
      (Complex.reProdIm (uIcc σ₀ σ₁) (uIcc (-T) T)) := by
    have hLd : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      fun z => DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)
    have hLdd : Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) :=
      differentiableOn_univ.mp (hLd.differentiableOn.deriv isOpen_univ)
    intro s hs
    rw [uIcc_of_le hσ₀_le_σ₁, uIcc_of_le (by linarith : -T ≤ T)] at hs
    rcases hs with ⟨hsr, hsi⟩
    have hne := (hΦ_rect_bd s hsr.1 hsr.2 (abs_le.mpr hsi)).1
    have hXne : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
    have hkne : ∀ k : ℂ, 0 ≤ k.re → s + k ≠ 0 := by
      intro k hk h; have := congrArg Complex.re h; simp at this; linarith [hsr.1]
    have hKd : DifferentiableAt ℂ kernelK s :=
      (differentiableAt_const 2).div
        ((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
          (differentiableAt_id.add_const 2))
        (mul_ne_zero (mul_ne_zero (by simpa using hkne 0 le_rfl) (hkne 1 (by simp)))
          (hkne 2 (by simp)))
    exact (((differentiableAt_id.const_cpow (Or.inl hXne)).mul
      ((hLdd s).neg.div (hLd s) hne)).mul hKd).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
    ((σ₀ : ℂ) + (-T : ℝ) * I) ((σ₁ : ℂ) + T * I) (by simpa using hΦ_diff)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_self, add_zero,
    add_im, mul_im, mul_one, zero_add, smul_eq_mul] at hrect
  have hXσ₁ : X ^ σ₁ ≤ 3 * X := by
    have : X ^ σ₁ = X * Real.exp 1 := by
      rw [Real.rpow_def_of_pos hX_pos]
      have he : lX * σ₁ = lX + 1 := by dsimp [σ₁]; field_simp
      change Real.exp (lX * σ₁) = _
      rw [he, Real.exp_add, Real.exp_log hX_pos]
    rw [this]; nlinarith only [hX_pos, Real.exp_one_lt_d9]
  have hXσ₀ : X ^ σ₀ ≤ X * Real.exp (-(c₁ / 3) * u) := by
    rw [Real.rpow_def_of_pos hX_pos]
    have h1 : c₁ / 3 * u ≤ c₁ * lX / LT := by
      rw [le_div_iff₀ (by linarith)]
      calc c₁ / 3 * u * LT ≤ c₁ / 3 * u * (3 * u) := mul_le_mul_of_nonneg_left hLT_le (by positivity)
        _ = c₁ * lX := by rw [← hu_sq]; ring
    have h2 : lX * σ₀ ≤ lX + -(c₁ / 3) * u := by
      dsimp [σ₀]
      have : lX * (1 - c₁ / LT) = lX - c₁ * lX / LT := by ring
      linarith
    calc Real.exp (Real.log X * σ₀) ≤ Real.exp (lX + -(c₁ / 3) * u) := Real.exp_le_exp.mpr h2
      _ = X * Real.exp (-(c₁ / 3) * u) := by rw [Real.exp_add, Real.exp_log hX_pos]
  -- Bound on vertical line σ₁ (for integrability & tail)
  have hld_σ₁ : ∀ y : ℝ,
      ‖-deriv (DirichletCharacter.LFunction χ) ((σ₁ : ℂ) + y * I) /
        DirichletCharacter.LFunction χ ((σ₁ : ℂ) + y * I)‖ ≤ lX + C₀ := by
    intro y
    rw [neg_div, norm_neg]
    have h1 := norm_logDeriv_LFunction_le_vonMangoldt χ (s := (σ₁ : ℂ) + y * I) (by simp [hσ₁_gt1])
    have h2 := hzeta_ld (1 / lX) (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    rw [show ((σ₁ : ℂ) + y * I).re = 1 + 1 / lX by simp [σ₁]] at h1
    rw [one_div_one_div] at h2
    exact h1.trans h2
  have hΦ_int : Integrable (fun y : ℝ => Φ ((σ₁ : ℂ) + y * I)) volume := by
    have hLd : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      fun z => DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)
    have hLdd : Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) :=
      differentiableOn_univ.mp (hLd.differentiableOn.deriv isOpen_univ)
    have hXne : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
    have hc : Continuous (fun y : ℝ => Φ ((σ₁ : ℂ) + y * I)) := by
      refine (Continuous.mul ?_ ?_).mul (kernelK_continuous_vert (by linarith))
      · exact (show Differentiable ℂ (fun s : ℂ => (X : ℂ) ^ s) from
          fun _ => differentiableAt_id.const_cpow (Or.inl hXne)).continuous.comp (by fun_prop)
      · exact ((hLdd.continuous.comp (by fun_prop)).neg).div
          (hLd.continuous.comp (by fun_prop))
          (fun y => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
            (by simp; linarith))
    refine (integrable_inv_one_add_sq.const_mul (4 * X ^ σ₁ * (lX + C₀))).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    dsimp [Φ]; rw [norm_mul, norm_mul, hX_norm, show ((σ₁ : ℂ) + y * I).re = σ₁ by simp]
    have hK : ‖kernelK ((σ₁ : ℂ) + y * I)‖ ≤ 4 * (1 + y ^ 2)⁻¹ := by
      simpa using (norm_kernelK_le (s := (σ₁ : ℂ) + y * I) (by simp; linarith)).1
    calc _ ≤ X ^ σ₁ * (lX + C₀) * (4 * (1 + y ^ 2)⁻¹) := by
          gcongr; exact hld_σ₁ y
      _ = _ := by ring
  -- Split ∫_ℝ = ∫_{Ioc (-T) T} + ∫_{(Ioc (-T) T)ᶜ}
  have hsplit := (integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc hΦ_int).symm
  have htail : ‖∫ y in (Ioc (-T) T)ᶜ, Φ ((σ₁ : ℂ) + y * I)‖ ≤
      24 * X * (lX + C₀) / T := by
    calc ‖∫ y in (Ioc (-T) T)ᶜ, Φ ((σ₁ : ℂ) + y * I)‖
        ≤ ∫ y in (Ioc (-T) T)ᶜ, ‖Φ ((σ₁ : ℂ) + y * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in (Ioc (-T) T)ᶜ, (6 * X * (lX + C₀) / T) * (1 + y ^ 2)⁻¹ := by
          refine setIntegral_mono_on hΦ_int.norm.integrableOn
            (integrable_inv_one_add_sq.const_mul _).integrableOn measurableSet_Ioc.compl ?_
          intro y hy
          have hyT : T ≤ |y| := by
            simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hy
            rcases hy with h | h
            · exact le_trans (by linarith) (neg_le_abs y)
            · exact h.le.trans (le_abs_self y)
          dsimp [Φ]; rw [norm_mul, norm_mul, hX_norm, show ((σ₁ : ℂ) + y * I).re = σ₁ by simp]
          have hK := (norm_kernelK_le (s := (σ₁ : ℂ) + y * I) (by simp; linarith)).2
            (by rw [show ((σ₁ : ℂ) + y * I).im = y by simp]; linarith only [hT_pos, hyT])
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add] at hK
          have h2y : 2 / |y| ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) hT_pos hyT
          calc _ ≤ (3 * X) * (lX + C₀) * (2 / T * (1 + y ^ 2)⁻¹) := by
                gcongr
                · exact hld_σ₁ y
                · exact hK.trans (mul_le_mul_of_nonneg_right h2y (by positivity))
            _ = (6 * X * (lX + C₀) / T) * (1 + y ^ 2)⁻¹ := by ring
      _ = (6 * X * (lX + C₀) / T) * ∫ y in (Ioc (-T) T)ᶜ, (1 + y ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ (6 * X * (lX + C₀) / T) * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (setIntegral_le_integral integrable_inv_one_add_sq
            (Eventually.of_forall fun _ => by positivity)).trans integral_inv_one_add_sq_le_four
      _ = 24 * X * (lX + C₀) / T := by ring
  -- Horizontal segments
  have hhoriz : ∀ t₀ : ℝ, |t₀| = T →
      ‖∫ x in σ₀..σ₁, Φ ((x : ℂ) + t₀ * I)‖ ≤ 6 * X * C₁ * LT ^ 2 / T := by
    intro t₀ ht₀
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => Φ ((x : ℂ) + t₀ * I)) (a := σ₀) (b := σ₁)
      (C := 6 * X * C₁ * LT ^ 2 / T) (fun x hx => by
        rw [uIoc_of_le hσ₀_le_σ₁] at hx
        dsimp [Φ]; rw [norm_mul, norm_mul, hX_norm, show ((x : ℂ) + t₀ * I).re = x by simp]
        have hX1 : (1 : ℝ) ≤ X := by
          have : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num); linarith
        have hXx : X ^ x ≤ 3 * X := (Real.rpow_le_rpow_of_exponent_le hX1 hx.2).trans hXσ₁
        have hL := (hΦ_rect_bd ((x : ℂ) + t₀ * I) (by simp [hx.1.le]) (by simp [hx.2])
          (by simp [ht₀])).2
        have hK := (norm_kernelK_le (s := (x : ℂ) + t₀ * I) (by simp; linarith [hx.1])).2
          (by simp [ht₀, hT_pos])
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, ht₀] at hK
        have hinv1 : (1 + t₀ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [sq_nonneg t₀])
        calc _ ≤ (3 * X) * (C₁ * LT ^ 2) * (2 / T) := by
              gcongr
              exact hK.trans (by simpa using mul_le_mul_of_nonneg_left hinv1 (by positivity))
          _ = 6 * X * C₁ * LT ^ 2 / T := by ring)
    have hlen : |σ₁ - σ₀| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      have h1 : 1 / lX ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlX_ge4
      dsimp [σ₁]; linarith
    exact hbd.trans (by simpa using mul_le_mul_of_nonneg_left hlen (by positivity))
  -- Left vertical segment
  have hleft : ‖∫ y in (-T)..T, Φ ((σ₀ : ℂ) + y * I)‖ ≤
      16 * X ^ σ₀ * C₁ * LT ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hcont : ContinuousOn (fun y : ℝ => Φ ((σ₀ : ℂ) + y * I)) (Icc (-T) T) :=
      hΦ_diff.continuousOn.comp (f := fun y : ℝ => (σ₀ : ℂ) + y * I) (by fun_prop) (fun z hz => by
        rw [uIcc_of_le hσ₀_le_σ₁, uIcc_of_le (by linarith)]
        exact ⟨⟨by simp, by simp [hσ₀_le_σ₁]⟩, by simpa using hz⟩)
    have hint_l : IntegrableOn (fun y : ℝ => ‖Φ ((σ₀ : ℂ) + y * I)‖) (Ioc (-T) T) :=
      (hcont.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ‖∫ y in Ioc (-T) T, Φ ((σ₀ : ℂ) + y * I)‖
        ≤ ∫ y in Ioc (-T) T, ‖Φ ((σ₀ : ℂ) + y * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioc (-T) T, (4 * X ^ σ₀ * C₁ * LT ^ 2) * (1 + y ^ 2)⁻¹ := by
          refine setIntegral_mono_on hint_l
            (integrable_inv_one_add_sq.const_mul _).integrableOn measurableSet_Ioc ?_
          intro y hy
          dsimp [Φ]; rw [norm_mul, norm_mul, hX_norm, show ((σ₀ : ℂ) + y * I).re = σ₀ by simp]
          have hL := (hΦ_rect_bd ((σ₀ : ℂ) + y * I) (by simp) (by simp [hσ₀_le_σ₁])
            (by simp; exact abs_le.mpr ⟨hy.1.le, hy.2⟩)).2
          have hK : ‖kernelK ((σ₀ : ℂ) + y * I)‖ ≤ 4 * (1 + y ^ 2)⁻¹ := by
            simpa using (norm_kernelK_le (s := (σ₀ : ℂ) + y * I) (by simpa using hσ₀_ge)).1
          calc _ ≤ X ^ σ₀ * (C₁ * LT ^ 2) * (4 * (1 + y ^ 2)⁻¹) := by gcongr
            _ = _ := by ring
      _ = (4 * X ^ σ₀ * C₁ * LT ^ 2) * ∫ y in Ioc (-T) T, (1 + y ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ (4 * X ^ σ₀ * C₁ * LT ^ 2) * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (setIntegral_le_integral integrable_inv_one_add_sq
            (Eventually.of_forall fun _ => by positivity)).trans integral_inv_one_add_sq_le_four
      _ = 16 * X ^ σ₀ * C₁ * LT ^ 2 := by ring
  -- Combine via hrect
  have hright : ‖∫ y in Ioc (-T) T, Φ ((σ₁ : ℂ) + y * I)‖ ≤
      16 * X ^ σ₀ * C₁ * LT ^ 2 + 12 * X * C₁ * LT ^ 2 / T := by
    rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hIeq : I * ∫ y in (-T)..T, Φ ((σ₁ : ℂ) + y * I) =
        I * (∫ y in (-T)..T, Φ ((σ₀ : ℂ) + y * I)) +
        (∫ x in σ₀..σ₁, Φ ((x : ℂ) + T * I)) -
        (∫ x in σ₀..σ₁, Φ ((x : ℂ) + (-T : ℝ) * I)) := by linear_combination hrect
    have hn := congrArg norm hIeq
    rw [norm_mul, Complex.norm_I, one_mul] at hn
    rw [hn]
    have hb1 := hhoriz T (abs_of_pos hT_pos)
    have hb2 := hhoriz (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    calc _ ≤ ‖I * (∫ y in (-T)..T, Φ ((σ₀ : ℂ) + y * I)) +
              ∫ x in σ₀..σ₁, Φ ((x : ℂ) + T * I)‖ +
            ‖∫ x in σ₀..σ₁, Φ ((x : ℂ) + (-T : ℝ) * I)‖ := norm_sub_le _ _
      _ ≤ ‖I * ∫ y in (-T)..T, Φ ((σ₀ : ℂ) + y * I)‖ +
            ‖∫ x in σ₀..σ₁, Φ ((x : ℂ) + T * I)‖ +
            ‖∫ x in σ₀..σ₁, Φ ((x : ℂ) + (-T : ℝ) * I)‖ :=
          by gcongr; exact norm_add_le _ _
      _ = ‖∫ y in (-T)..T, Φ ((σ₀ : ℂ) + y * I)‖ +
            ‖∫ x in σ₀..σ₁, Φ ((x : ℂ) + T * I)‖ +
            ‖∫ x in σ₀..σ₁, Φ ((x : ℂ) + (-T : ℝ) * I)‖ := by rw [norm_mul, norm_I, one_mul]
      _ ≤ 16 * X ^ σ₀ * C₁ * LT ^ 2 + 12 * X * C₁ * LT ^ 2 / T := by
          have h12 : 12 * X * C₁ * LT ^ 2 / T = 6 * X * C₁ * LT ^ 2 / T + 6 * X * C₁ * LT ^ 2 / T := by ring
          linarith only [hleft, hb1, hb2, h12]
  have hTinv : 1 / T ≤ Real.exp (-(c₁ / 3) * u) := by
    rw [one_div, show T⁻¹ = Real.exp (-u) from (Real.exp_neg u).symm]
    exact Real.exp_le_exp.mpr (by nlinarith only [hc₁_le, hu_ge2])
  have h2pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hu2_exp : u ^ 2 * Real.exp (-(c₁ / 6) * u) ≤ (24 / c₁) ^ 2 := by
    have h1 : c₁ / 12 * u ≤ Real.exp (c₁ / 12 * u) := by
      linarith [Real.add_one_le_exp (c₁ / 12 * u)]
    have h2 : (c₁ / 12 * u) ^ 2 ≤ Real.exp (c₁ / 6 * u) := by
      have : Real.exp (c₁ / 6 * u) = (Real.exp (c₁ / 12 * u)) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [this]; exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : u ^ 2 ≤ (12 / c₁) ^ 2 * Real.exp (c₁ / 6 * u) := by
      have : u ^ 2 = (12 / c₁) ^ 2 * (c₁ / 12 * u) ^ 2 := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc u ^ 2 * Real.exp (-(c₁ / 6) * u)
        ≤ (12 / c₁) ^ 2 * Real.exp (c₁ / 6 * u) * Real.exp (-(c₁ / 6) * u) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (12 / c₁) ^ 2 := by
          rw [mul_assoc, ← Real.exp_add, show c₁ / 6 * u + -(c₁ / 6) * u = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ (24 / c₁) ^ 2 := by gcongr; norm_num
  rw [hrep, norm_smul, Real.norm_of_nonneg (by positivity), hsplit]
  have hLT2 : LT ^ 2 ≤ 9 * u ^ 2 := by nlinarith only [hLT_ge1, hLT_le]
  have hlXC : lX + C₀ ≤ (1 + C₀) * u ^ 2 := by nlinarith only [hu_sq, hlX_ge4, hC₀_ge]
  have htot_int : ‖(∫ y in Ioc (-T) T, Φ ((σ₁ : ℂ) + y * I)) +
      (∫ y in (Ioc (-T) T)ᶜ, Φ ((σ₁ : ℂ) + y * I))‖ ≤
      600 * (C₀ + C₁) * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by
    have h0 := norm_add_le (∫ y in Ioc (-T) T, Φ ((σ₁ : ℂ) + y * I))
      (∫ y in (Ioc (-T) T)ᶜ, Φ ((σ₁ : ℂ) + y * I))
    have ha : 16 * X ^ σ₀ * C₁ * LT ^ 2 ≤
        144 * C₁ * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by
      calc 16 * X ^ σ₀ * C₁ * LT ^ 2
          ≤ 16 * (X * Real.exp (-(c₁ / 3) * u)) * C₁ * (9 * u ^ 2) := by gcongr
        _ = 144 * C₁ * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by ring
    have hb : 12 * X * C₁ * LT ^ 2 / T ≤
        108 * C₁ * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by
      rw [div_eq_mul_one_div]
      calc 12 * X * C₁ * LT ^ 2 * (1 / T)
          ≤ 12 * X * C₁ * (9 * u ^ 2) * Real.exp (-(c₁ / 3) * u) := by gcongr
        _ = 108 * C₁ * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by ring
    have hc : 24 * X * (lX + C₀) / T ≤
        24 * (C₀ + C₁) * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by
      rw [div_eq_mul_one_div]
      have h1C : lX + C₀ ≤ (C₀ + C₁) * u ^ 2 := by nlinarith only [hlXC, hC₁_ge, sq_nonneg u]
      calc 24 * X * (lX + C₀) * (1 / T)
          ≤ 24 * X * ((C₀ + C₁) * u ^ 2) * Real.exp (-(c₁ / 3) * u) := by gcongr
        _ = 24 * (C₀ + C₁) * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by ring
    have hslack : 0 ≤ (576 * C₀ + 324 * C₁) * (X * u ^ 2 * Real.exp (-(c₁ / 3) * u)) := by positivity
    have hring : 144 * C₁ * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) +
        108 * C₁ * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) +
        24 * (C₀ + C₁) * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) +
        (576 * C₀ + 324 * C₁) * (X * u ^ 2 * Real.exp (-(c₁ / 3) * u)) =
        600 * (C₀ + C₁) * X * u ^ 2 * Real.exp (-(c₁ / 3) * u) := by ring
    linarith only [h0, hright, htail, ha, hb, hc, hslack, hring]
  have hexp_split : Real.exp (-(c₁ / 3) * u) =
      Real.exp (-(c₁ / 6) * u) * Real.exp (-c₂ * u) := by
    rw [← Real.exp_add]; dsimp [c₂]; ring_nf
  refine (mul_le_mul h2pi htot_int (norm_nonneg _) (by norm_num)).trans ?_
  calc (1 / 6 : ℝ) * (600 * (C₀ + C₁) * X * u ^ 2 * Real.exp (-(c₁ / 3) * u))
      = 100 * (C₀ + C₁) * (u ^ 2 * Real.exp (-(c₁ / 6) * u)) * X * Real.exp (-c₂ * u) := by
        rw [hexp_split]; ring
    _ ≤ 100 * (C₀ + C₁) * (24 / c₁) ^ 2 * X * Real.exp (-c₂ * u) := by gcongr
    _ ≤ max 1 B * X * Real.exp (-c₂ * u) := by
        gcongr; exact le_max_right _ _

/-- Sum of `Λ(n)` over `n ≤ N` not coprime to `d` is at most `9 * log N` for `P`-smooth `d`. -/
private lemma sum_vonMangoldt_not_coprime_le {d N : ℕ} (hd : IsPSmooth d) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n d), Λ n ≤ 9 * Real.log N := by
  have hsub : (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n d ∧ Λ n ≠ 0) ⊆
      basePrimes.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnc, hΛ⟩
    rcases Finset.mem_Ioc.mp hnI with ⟨hn0, hnN⟩
    have hpp : IsPrimePow n := by
      by_contra h; exact hΛ (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hpd : p ∣ d := by
      by_contra hnd
      exact hnc ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have hpB : p ∈ basePrimes := hd.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.1.ne'⟩)
    refine Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
    exact Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt hnN⟩
  have heq : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n d), Λ n =
      ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n d ∧ Λ n ≠ 0), Λ n := by
    symm
    refine Finset.sum_subset (fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩) ?_
    intro n hn hnot
    rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨h1, h2, hne⟩)
  rw [heq]
  calc _ ≤ ∑ n ∈ basePrimes.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k)),
            Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ basePrimes, ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), Λ n := by
        have hbi : ∀ (S : Finset ℕ) (t : ℕ → Finset ℕ),
            ∑ n ∈ S.biUnion t, Λ n ≤ ∑ p ∈ S, ∑ n ∈ t p, Λ n := by
          intro S t
          induction S using Finset.induction_on with
          | empty => simp
          | @insert p S hp ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hp]
            have hu := Finset.sum_union_inter (s₁ := t p) (s₂ := S.biUnion t) (f := fun n => Λ n)
            have hnn : 0 ≤ ∑ n ∈ t p ∩ S.biUnion t, Λ n :=
              Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
            linarith
        exact hbi _ _
    _ ≤ ∑ p ∈ basePrimes, Real.log N := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        have hpi := basePrime_prime i
        have h1 : ∑ n ∈ (Finset.Icc 1 (Nat.log (basePrime i) N)).image (fun k => basePrime i ^ k),
            Λ n ≤ ∑ _k ∈ Finset.Icc 1 (Nat.log (basePrime i) N), Real.log (basePrime i) := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hpi.one_lt h)]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (Finset.mem_Icc.mp hk).1; omega),
            ArithmeticFunction.vonMangoldt_apply_prime hpi]
        refine h1.trans ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Real.log_pow]
        have hpi_pos : 0 < basePrime i := hpi.pos
        exact Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self (basePrime i) (by omega))
    _ = 9 * Real.log N := by simp [basePrimes_card]

/-- Uniform lower bound on primes `r * s + 1` with `r ∈ [29, R]` for `s ∈ smoothBox L`. -/
theorem exists_prime_ap_lower :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ ∀ L ≥ L₀,
      let R := ⌊Real.exp ((L : ℝ) ^ 4)⌋₊
      ∀ s ∈ smoothBox L,
        c * (R : ℝ) / (L : ℝ) ^ 4 ≤
          (((Finset.Icc 29 R).filter fun r => (r * s + 1).Prime).card : ℝ) := by
  obtain ⟨c₂, C₂, hc₂_pos, hC₂_ge, hchar⟩ := exists_smoothed_char_bound
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog29 : Real.log 29 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    linarith
  -- Choose L₀ large enough for all elementary asymptotic inequalities.
  obtain ⟨L₀, hL₀_gt⟩ := exists_nat_gt (max 200 (max (200 / c₂) (Real.log (100 * C₂) + 10)))
  refine ⟨1 / 128, L₀, by norm_num, fun L hL => ?_⟩
  intro R s hs
  have hLr_200 : (200 : ℝ) ≤ (L : ℝ) := by
    have : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
    linarith [(le_max_left (200 : ℝ) _).trans hL₀_gt.le]
  have hLr_c2 : 200 / c₂ ≤ (L : ℝ) := by
    have : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
    linarith [((le_max_left _ _).trans (le_max_right (200 : ℝ) _)).trans hL₀_gt.le]
  have hLr_C2 : Real.log (100 * C₂) + 10 ≤ (L : ℝ) := by
    have : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
    linarith [((le_max_right _ _).trans (le_max_right (200 : ℝ) _)).trans hL₀_gt.le]
  have hL_pos : (0 : ℝ) < L := by linarith
  have hs_sm : IsPSmooth s := mem_smoothBox_isPSmooth hs
  have hs_pos : 0 < s := hs_sm.1
  have : NeZero s := ⟨hs_pos.ne'⟩
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hlogs : Real.log (s : ℝ) ≤ 36 * (L : ℝ) := by
    have hle : (s : ℝ) ≤ (29 : ℝ) ^ (9 * L) := by exact_mod_cast mem_smoothBox_le hs
    calc Real.log (s : ℝ) ≤ Real.log ((29 : ℝ) ^ (9 * L)) := Real.log_le_log (by positivity) hle
      _ = (9 * (L : ℝ)) * Real.log 29 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 36 * (L : ℝ) := by nlinarith only [hlog29, hL_pos]
  have hR_lo : Real.exp ((L : ℝ) ^ 4 - 1) ≤ (R : ℝ) := by
    have h1 : Real.exp ((L : ℝ) ^ 4) - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 2 * Real.exp ((L : ℝ) ^ 4 - 1) ≤ Real.exp ((L : ℝ) ^ 4) := by
      rw [show Real.exp ((L : ℝ) ^ 4) = Real.exp 1 * Real.exp ((L : ℝ) ^ 4 - 1) by
        rw [← Real.exp_add]; ring_nf]
      nlinarith only [Real.add_one_le_exp (1 : ℝ), Real.exp_pos ((L : ℝ) ^ 4 - 1)]
    have h3 : (1 : ℝ) ≤ Real.exp ((L : ℝ) ^ 4 - 1) :=
      Real.one_le_exp (by
        have hp : (200 : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hLr_200 4
        linarith only [hp])
    linarith
  have hR_hi : (R : ℝ) ≤ Real.exp ((L : ℝ) ^ 4) := Nat.floor_le (Real.exp_pos _).le
  have hR_pos_r : (0 : ℝ) < R := lt_of_lt_of_le (Real.exp_pos _) hR_lo
  have hR_pos : 0 < R := by exact_mod_cast hR_pos_r
  let N : ℕ := s * R
  let X : ℝ := (N : ℝ)
  have hX_eq : X = (s : ℝ) * (R : ℝ) := by simp [X, N]
  have hfloor : ⌊X⌋₊ = N := Nat.floor_natCast N
  have hX_ge_R : (R : ℝ) ≤ X := by rw [hX_eq]; nlinarith only [hs1, hR_pos_r]
  have hL4_big : 1000 ≤ (L : ℝ) ^ 4 := by
    have : (200 : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hLr_200 4
    linarith
  have hX_exp4 : Real.exp 4 ≤ X :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hR_lo.trans hX_ge_R)
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX_exp4
  have hN_ge1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlX_lo : (L : ℝ) ^ 4 / 2 ≤ Real.log X := by
    have : (L : ℝ) ^ 4 - 1 ≤ Real.log X :=
      (Real.le_log_iff_exp_le hX_pos).mpr (hR_lo.trans hX_ge_R)
    linarith
  have hlX_hi : Real.log X ≤ 2 * (L : ℝ) ^ 4 := by
    rw [hX_eq, Real.log_mul (by positivity) hR_pos_r.ne']
    have h1 : Real.log (R : ℝ) ≤ (L : ℝ) ^ 4 := (Real.log_le_iff_le_exp hR_pos_r).mpr hR_hi
    have h2 : 36 * (L : ℝ) ≤ (L : ℝ) ^ 4 := by
      have hL3 : (L : ℝ) ^ 3 ≥ 200 ^ 3 := pow_le_pow_left₀ (by norm_num) hLr_200 3
      nlinarith only [hL3, hL_pos]
    linarith
  have hlX_pos : 0 < Real.log X := by linarith
  have hsqrt_lo : (L : ℝ) ^ 2 / 2 ≤ Real.sqrt (Real.log X) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (L : ℝ) ^ 2 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hlX_lo, hL4_big])
  have hlogs_le_sqrt : Real.log (s : ℝ) ≤ Real.sqrt (Real.log X) := by
    nlinarith only [hlogs, hsqrt_lo, hLr_200]
  -- Character orthogonality
  have : NeZero (Monoid.exponent (ZMod s)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent (ZMod s)ˣ : ℕ) : ℂ) := ⟨NeZero.natCast_ne _ _⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod s)ˣ) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ _
  let S_ap : ℝ := ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod s) = 1),
    Λ n * smoothW ((n : ℝ) / X)
  let S_chi : DirichletCharacter ℂ s → ℂ := fun χ =>
    ∑ n ∈ Finset.Ioc 0 N, χ (n : ZMod s) * (Λ n : ℂ) * smoothWC ((n : ℝ) / X)
  have horth : (Nat.totient s : ℂ) * (S_ap : ℂ) = ∑ χ : DirichletCharacter ℂ s, S_chi χ := by
    simp only [S_chi]
    rw [Finset.sum_comm]
    have h1 : ∀ n ∈ Finset.Ioc 0 N,
        ∑ χ : DirichletCharacter ℂ s, χ (n : ZMod s) * (Λ n : ℂ) * smoothWC ((n : ℝ) / X) =
          if (n : ZMod s) = 1 then (Nat.totient s : ℂ) * ((Λ n * smoothW ((n : ℝ) / X) : ℝ) : ℂ)
          else 0 := by
      intro n _
      simp_rw [mul_assoc, ← Finset.sum_mul, DirichletCharacter.sum_characters_eq]
      split_ifs <;> simp [smoothWC]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.mul_sum]
    simp [S_ap]
  -- Principal character lower bound
  have hS1 : X / 16 - 12 * Real.log X - 2 ≤ (S_chi 1).re := by
    have hS1_eq : (S_chi 1).re =
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n s), Λ n * smoothW ((n : ℝ) / X) := by
      simp only [S_chi, Complex.re_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hc : Nat.Coprime n s
      · have hu : IsUnit (n : ZMod s) := (ZMod.isUnit_iff_coprime n s).mpr hc
        rw [ite_eq_left hc, MulChar.one_apply hu, one_mul, smoothWC, ← ofReal_mul, ofReal_re]
      · have hu : ¬ IsUnit (n : ZMod s) := fun h => hc ((ZMod.isUnit_iff_coprime n s).mp h)
        rw [ite_eq_right hc, MulChar.map_nonunit _ hu]; simp
    rw [hS1_eq]
    have hsplit_cop : ∑ n ∈ Finset.Ioc 0 N, Λ n * smoothW ((n : ℝ) / X) =
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n s), Λ n * smoothW ((n : ℝ) / X)) +
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n s), Λ n * smoothW ((n : ℝ) / X)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hbad : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n s),
        Λ n * smoothW ((n : ℝ) / X) ≤ 9 * Real.log X := by
      calc _ ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n s), Λ n :=
            Finset.sum_le_sum fun n _ => by
              simpa using mul_le_mul_of_nonneg_left
                (smoothW_le_one (by positivity)) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ 9 * Real.log X := sum_vonMangoldt_not_coprime_le hs_sm hN_ge1
    have hfull : (1 / 4 : ℝ) * Chebyshev.psi ((N / 2 : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Ioc 0 N, Λ n * smoothW ((n : ℝ) / X) := by
      rw [Chebyshev.psi, Nat.floor_natCast, Finset.mul_sum]
      calc ∑ n ∈ Finset.Ioc 0 (N / 2), (1 / 4 : ℝ) * Λ n
          ≤ ∑ n ∈ Finset.Ioc 0 (N / 2), Λ n * smoothW ((n : ℝ) / X) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 : (n : ℝ) / X ≤ 1 / 2 := by
              rw [div_le_iff₀ hX_pos]
              have : 2 * n ≤ N := by have := (Finset.mem_Ioc.mp hn).2; omega
              have : (2 : ℝ) * n ≤ X := by dsimp [X]; exact_mod_cast this
              linarith
            have hw := smoothW_ge_quarter hn2
            nlinarith only [hw, ArithmeticFunction.vonMangoldt_nonneg (n := n)]
        _ ≤ ∑ n ∈ Finset.Ioc 0 N, Λ n * smoothW ((n : ℝ) / X) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ioc_subset_Ioc_right (Nat.div_le_self N 2))
              (fun n _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (smoothW_nonneg _))
    have hpsi := Chebyshev.psi_ge (N / 2)
    have hN2_ge : X / 2 - 1 ≤ ((N / 2 : ℕ) : ℝ) := by
      have : N ≤ 2 * (N / 2) + 1 := by omega
      have : X ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by dsimp [X]; exact_mod_cast this
      linarith
    have hN2_log : Real.log (((N / 2 : ℕ) : ℝ) + 1) ≤ Real.log X := by
      have hN2 : N / 2 + 1 ≤ N := by
        have : (4 : ℝ) ≤ X := by linarith [Real.add_one_le_exp (4 : ℝ)]
        have : 4 ≤ N := by dsimp [X] at this; exact_mod_cast this
        omega
      exact Real.log_le_log (by positivity) (by dsimp [X]; exact_mod_cast hN2)
    have hN2_nn : (0 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by positivity
    nlinarith only [hsplit_cop, hbad, hfull, hpsi, hN2_ge, hN2_log, hN2_nn, hlog2, hlX_pos]
  -- Nontrivial character sum bound
  let E : ℝ := C₂ * X * Real.exp (-c₂ * Real.sqrt (Real.log X))
  have hE_nn : 0 ≤ E := by positivity
  have htot_pos : (0 : ℝ) < (Nat.totient s : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hs_pos
  have htot_le : (Nat.totient s : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast Nat.totient_le s
  have hSap_ge : (X / 16 - 12 * Real.log X - 2) / (Nat.totient s : ℝ) - E ≤ S_ap := by
    classical
    have hre := congrArg Complex.re horth
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ s)),
      Complex.add_re] at hre
    have hre_sum : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ s), S_chi χ).re =
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ s), (S_chi χ).re := Complex.re_sum _ _
    rw [hre_sum] at hre
    have hlhs : ((Nat.totient s : ℂ) * (S_ap : ℂ)).re = (Nat.totient s : ℝ) * S_ap := by
      simp [Complex.mul_re]
    rw [hlhs] at hre
    have herr : -(Nat.totient s : ℝ) * E ≤
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ s), (S_chi χ).re := by
      have h1 : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ s), (-E) ≤
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ s), (S_chi χ).re := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
        have hb := hchar s hs_sm χ hne X hX_exp4 hlogs_le_sqrt
        rw [hfloor] at hb
        have := Complex.abs_re_le_norm (S_chi χ)
        linarith [neg_le_abs (S_chi χ).re]
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard : ((Finset.univ.erase (1 : DirichletCharacter ℂ s)).card : ℝ) ≤
          (Nat.totient s : ℝ) := by
        have hc1 : Fintype.card (DirichletCharacter ℂ s) = Nat.totient s := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ s
        exact_mod_cast (Finset.card_erase_le.trans (by rw [Finset.card_univ, hc1]))
      nlinarith only [h1, hcard, hE_nn]
    have hmul : X / 16 - 12 * Real.log X - 2 - (Nat.totient s : ℝ) * E ≤
        (Nat.totient s : ℝ) * S_ap := by linarith only [hre, hS1, herr]
    have hdiv : (X / 16 - 12 * Real.log X - 2) / (Nat.totient s : ℝ) ≤ S_ap + E := by
      rw [div_le_iff₀ htot_pos]; linarith only [hmul]
    linarith only [hdiv]
  -- Elementary upper bounds on log X, E, and prime powers
  have hlogX_small : Real.log X ≤ Real.exp ((L : ℝ) ^ 4 / 8) := by
    have h1 : (L : ℝ) ^ 4 / 16 ≤ Real.exp ((L : ℝ) ^ 4 / 16) := by
      linarith [Real.add_one_le_exp ((L : ℝ) ^ 4 / 16)]
    have h2 : ((L : ℝ) ^ 4 / 16) ^ 2 ≤ Real.exp ((L : ℝ) ^ 4 / 8) := by
      rw [show Real.exp ((L : ℝ) ^ 4 / 8) = (Real.exp ((L : ℝ) ^ 4 / 16)) ^ 2 by
        rw [← Real.exp_nat_mul]; ring_nf]
      exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith only [h2, hlX_hi, hL4_big]
  have hsqrtX_log : 2 * Real.sqrt X * Real.log X + 29 * Real.log X ≤ (R : ℝ) / 128 := by
    have hs_exp : (s : ℝ) ≤ Real.exp (36 * (L : ℝ)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < s)]; exact Real.exp_le_exp.mpr hlogs
    have hX_exp : X ≤ Real.exp ((L : ℝ) ^ 4 + 36 * (L : ℝ)) := by
      rw [hX_eq, Real.exp_add]
      have hm := mul_le_mul hR_hi hs_exp (by positivity) (by positivity)
      linarith
    have hsq : Real.sqrt X ≤ Real.exp (((L : ℝ) ^ 4 + 36 * (L : ℝ)) / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos _).le]
      apply Real.sqrt_le_sqrt
      rw [← Real.exp_nat_mul]; simpa [show (2 : ℝ) * (((L : ℝ) ^ 4 + 36 * L) / 2) =
        (L : ℝ) ^ 4 + 36 * L by ring] using hX_exp
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith [Real.add_one_le_exp (4 : ℝ)])
    have h31 : (31 * 128 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
      linarith
    have h36 : 36 * (L : ℝ) ≤ (L : ℝ) ^ 4 / 10 := by
      have hL3 : (L : ℝ) ^ 3 ≥ 200 ^ 3 := pow_le_pow_left₀ (by norm_num) hLr_200 3
      nlinarith only [hL3, hL_pos]
    have hprod : (31 * 128 : ℝ) * Real.sqrt X * Real.log X ≤ (R : ℝ) := by
      calc (31 * 128 : ℝ) * Real.sqrt X * Real.log X
          ≤ Real.exp 10 * Real.exp (((L : ℝ) ^ 4 + 36 * (L : ℝ)) / 2) *
              Real.exp ((L : ℝ) ^ 4 / 8) := by gcongr
        _ = Real.exp (10 + ((L : ℝ) ^ 4 + 36 * (L : ℝ)) / 2 + (L : ℝ) ^ 4 / 8) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp ((L : ℝ) ^ 4 - 1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (R : ℝ) := hR_lo
    nlinarith only [hprod, hsq_ge1, hlX_pos]
  have h12log : 12 * Real.log X + 2 ≤ X / 32 := by
    have : 12 * Real.log X ≤ (R : ℝ) / 128 := by
      have hnn : 0 ≤ 2 * Real.sqrt X * Real.log X := by positivity
      linarith
    have : (2 : ℝ) ≤ X / 64 := by
      have h1 : (128 : ℝ) ≤ Real.exp ((L : ℝ) ^ 4 - 1) := by
        linarith [Real.add_one_le_exp ((L : ℝ) ^ 4 - 1)]
      linarith
    linarith
  have hE_small : E ≤ (R : ℝ) / 128 := by
    have hs_exp : (s : ℝ) ≤ Real.exp (36 * (L : ℝ)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < s)]; exact Real.exp_le_exp.mpr hlogs
    have hC2_exp : 128 * C₂ ≤ Real.exp (Real.log (100 * C₂) + 1) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      nlinarith only [Real.add_one_le_exp (1 : ℝ), hC₂_ge]
    have hc2L : 200 ≤ c₂ * (L : ℝ) := by
      have := (div_le_iff₀ hc₂_pos).mp hLr_c2; linarith
    have hexp_le : Real.log (100 * C₂) + 1 + 36 * (L : ℝ) + -c₂ * Real.sqrt (Real.log X) ≤ 0 := by
      have h1 : 100 * (L : ℝ) ≤ c₂ * Real.sqrt (Real.log X) := by
        calc 100 * (L : ℝ) = 200 * (L : ℝ) / 2 := by ring
          _ ≤ (c₂ * (L : ℝ)) * (L : ℝ) / 2 := by gcongr
          _ = c₂ * ((L : ℝ) ^ 2 / 2) := by ring
          _ ≤ c₂ * Real.sqrt (Real.log X) := mul_le_mul_of_nonneg_left hsqrt_lo hc₂_pos.le
      linarith
    have h128 : 128 * E ≤ (R : ℝ) := by
      have hE_eq : E = C₂ * ((s : ℝ) * (R : ℝ)) * Real.exp (-c₂ * Real.sqrt (Real.log X)) := by
        dsimp [E]; congr 1; rw [hX_eq]
      rw [hE_eq]
      calc 128 * (C₂ * ((s : ℝ) * (R : ℝ)) * Real.exp (-c₂ * Real.sqrt (Real.log X)))
          = (R : ℝ) * ((128 * C₂) * (s : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log X))) := by ring
        _ ≤ (R : ℝ) * (Real.exp (Real.log (100 * C₂) + 1) * Real.exp (36 * (L : ℝ)) *
              Real.exp (-c₂ * Real.sqrt (Real.log X))) := by gcongr
        _ = (R : ℝ) * Real.exp (Real.log (100 * C₂) + 1 + 36 * (L : ℝ) +
              -c₂ * Real.sqrt (Real.log X)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ (R : ℝ) * Real.exp 0 := by gcongr
        _ = (R : ℝ) := by simp
    linarith
  have hmain_ge : (R : ℝ) / 32 ≤ (X / 16 - 12 * Real.log X - 2) / (Nat.totient s : ℝ) := by
    calc (R : ℝ) / 32 = (X / 32) / (s : ℝ) := by rw [hX_eq]; field_simp
      _ ≤ (X / 32) / (Nat.totient s : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) htot_pos htot_le
      _ ≤ (X / 16 - 12 * Real.log X - 2) / (Nat.totient s : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) htot_pos.le
  -- Upper bound S_ap by primes in [29, R] + small primes + prime powers
  let P_ap := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod s) = 1 ∧ n.Prime)
  let NP_ap := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod s) = 1 ∧ ¬ n.Prime)
  have hSap_le : S_ap ≤ (P_ap.card : ℝ) * Real.log X + 2 * Real.sqrt X * Real.log X := by
    have h1 : S_ap ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod s) = 1), Λ n :=
      Finset.sum_le_sum fun n _ => by
        simpa using mul_le_mul_of_nonneg_left
          (smoothW_le_one (by positivity)) ArithmeticFunction.vonMangoldt_nonneg
    have h2 : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod s) = 1), Λ n =
        (∑ n ∈ P_ap, Λ n) + (∑ n ∈ NP_ap, Λ n) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
      simp [P_ap, NP_ap, Finset.filter_filter]
    have hP : ∑ n ∈ P_ap, Λ n ≤ (P_ap.card : ℝ) * Real.log X := by
      calc ∑ n ∈ P_ap, Λ n ≤ ∑ _n ∈ P_ap, Real.log X := Finset.sum_le_sum fun n hn => by
            rcases Finset.mem_filter.mp hn with ⟨hnI, _, hnp⟩
            rw [ArithmeticFunction.vonMangoldt_apply_prime hnp]
            exact Real.log_le_log (by exact_mod_cast hnp.pos)
              (by dsimp [X]; exact_mod_cast (Finset.mem_Ioc.mp hnI).2)
        _ = (P_ap.card : ℝ) * Real.log X := by simp
    have hNP : ∑ n ∈ NP_ap, Λ n ≤ 2 * Real.sqrt X * Real.log X := by
      have hsub : ∑ n ∈ NP_ap, Λ n ≤
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Prime), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => by
            rcases Finset.mem_filter.mp hn with ⟨h1, _, h3⟩
            exact Finset.mem_filter.mpr ⟨h1, h3⟩)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have hpt : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Prime), Λ n =
          Chebyshev.psi X - Chebyshev.theta X := by
        rw [Chebyshev.psi, Chebyshev.theta, hfloor,
          ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 N) Nat.Prime (fun n => Λ n)]
        have hth : ∑ n ∈ (Finset.Ioc 0 N).filter Nat.Prime, Λ n =
            ∑ n ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log n :=
          Finset.sum_congr rfl fun n hn =>
            ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2
        rw [hth]; ring
      exact (hsub.trans_eq hpt).trans
        (Chebyshev.psi_sub_theta_le (by linarith [Real.add_one_le_exp (4 : ℝ)]))
    linarith only [h1, h2, hP, hNP]
  let Good := (Finset.Icc 29 R).filter (fun r => (r * s + 1).Prime)
  have hP_card : P_ap.card ≤ Good.card + 29 := by
    have hsub : P_ap ⊆ Good.image (fun r => r * s + 1) ∪
        (Finset.range 29).image (fun r => r * s + 1) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hmod, hnp⟩
      rcases Finset.mem_Ioc.mp hnI with ⟨hn0, hnN⟩
      have hdvd : s ∣ n - 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hmod, sub_self]
      rcases hdvd with ⟨r, hr⟩
      have hneq : r * s + 1 = n := by
        have : n - 1 = r * s := by linarith
        omega
      by_cases hr29 : 29 ≤ r
      · have hrR : r ≤ R := by
          have : r * s ≤ R * s := by dsimp [N] at hnN; linarith
          exact Nat.le_of_mul_le_mul_right this hs_pos
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr29, hrR⟩, hneq.symm ▸ hnp⟩, hneq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_range.mpr (by omega), hneq⟩)
    calc P_ap.card
        ≤ (Good.image (fun r => r * s + 1)).card +
            ((Finset.range 29).image (fun r => r * s + 1)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ Good.card + (Finset.range 29).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = Good.card + 29 := by simp
  have hP_card_r : (P_ap.card : ℝ) ≤ (Good.card : ℝ) + 29 := by exact_mod_cast hP_card
  have hGood_log : (R : ℝ) / 64 ≤ (Good.card : ℝ) * Real.log X := by
    nlinarith only [hmain_ge, hSap_ge, hE_small, hSap_le, hsqrtX_log, hP_card_r, hlX_pos]
  have hGood_nn : (0 : ℝ) ≤ (Good.card : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity : 0 < (L : ℝ) ^ 4)]
  nlinarith only [hGood_log, hGood_nn, hlX_hi]

end LoopsUnboundedAux
