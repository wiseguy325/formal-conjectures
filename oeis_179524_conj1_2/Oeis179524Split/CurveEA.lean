/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Oeis179524Split.FieldK
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Jacobi Quartic $E_A$, Formal Group Law, Height Parallelogram, and CM Isogenies

This module develops the unified elliptic-curve and formal-group machinery over
$K = \mathbb{Q}(\sqrt{5}, i)$ for BOTH split-prime conjectures of OEIS A179524:
- Target curve $E_A : Y^2 = 1 - 2 X^2 + A X^4$ with $A = (2 + \sqrt{5})/4$.
- Source curve $E_A$ (Conjecture 1, $p \equiv 1, 9 \pmod{20}$) with generators
  `onePt` ($[1]$, height $2$) and `phi5Pt` ($[i\sqrt{5}]$, height $10$).
- Source curve $E'_B : y^2 = 1 + 4 u^2 + (2 - \sqrt{5}) u^4$ (Conjecture 2,
  $p \equiv 3, 7 \pmod{20}$) with generators `psiBarPt` ($[-2]$, height $4$) and
  `phi3Pt` ($[1 + i\sqrt{5}]$, height $6$).

Every power series stays inside $\mathcal{O}_K[1/2][[z]]$ (only powers of $2$ in
denominators, zero factors of $5$).
-/

@[expose] public section

namespace Oeis179524Split

open Polynomial Finset

/-! ### Part 1: Formal Power Series Helpers, `LA`, `LB`, `yA_PS`, `yB_PS` -/

/-- Inverse of any formal power series over $K$ with constant coefficient $1$. -/
noncomputable def psInvOfOne (D : PowerSeries K) (hD : PowerSeries.constantCoeff D = 1) :
    PowerSeries K :=
  (((PowerSeries.isUnit_iff_constantCoeff (φ := D)).mpr (by rw [hD]; exact isUnit_one)).unit⁻¹ :
    (PowerSeries K)ˣ)

lemma mul_psInvOfOne (D : PowerSeries K) (hD : PowerSeries.constantCoeff D = 1) :
    D * psInvOfOne D hD = 1 := by
  let u := (PowerSeries.isUnit_iff_constantCoeff (φ := D)).mpr (by rw [hD]; exact isUnit_one)
  change (u.unit : PowerSeries K) * (u.unit⁻¹ : (PowerSeries K)ˣ) = 1
  exact u.unit.mul_inv

lemma constantCoeff_psInvOfOne (D : PowerSeries K) (hD : PowerSeries.constantCoeff D = 1) :
    PowerSeries.constantCoeff (psInvOfOne D hD) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (mul_psInvOfOne D hD)
  rw [map_mul, hD, one_mul, map_one] at h
  exact h

lemma ps_deriv_mul (f g : PowerSeries K) :
    PowerSeries.derivative (R := K) (f * g) =
      PowerSeries.derivative (R := K) f * g + f * PowerSeries.derivative (R := K) g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma derivative_mul_inv {N D Dinv : PowerSeries K} (hDD : D * Dinv = 1) :
    PowerSeries.derivative (R := K) (N * Dinv) =
      (PowerSeries.derivative (R := K) N * D - N * PowerSeries.derivative (R := K) D) * Dinv ^ 2 := by
  have hd0 : PowerSeries.derivative (R := K) (D * Dinv) = 0 := by rw [hDD, PowerSeries.derivative_one]
  rw [ps_deriv_mul] at hd0
  have hdinv : PowerSeries.derivative (R := K) Dinv = -(PowerSeries.derivative (R := K) D * Dinv ^ 2) := by
    calc PowerSeries.derivative (R := K) Dinv
        = (D * Dinv) * PowerSeries.derivative (R := K) Dinv := by rw [hDD, one_mul]
      _ = Dinv * (D * PowerSeries.derivative (R := K) Dinv) := by ring
      _ = Dinv * (-(PowerSeries.derivative (R := K) D * Dinv)) := by
            congr 1; linear_combination hd0
      _ = -(PowerSeries.derivative (R := K) D * Dinv ^ 2) := by ring
  rw [ps_deriv_mul, hdinv]
  calc PowerSeries.derivative (R := K) N * Dinv + N * -(PowerSeries.derivative (R := K) D * Dinv ^ 2)
      = PowerSeries.derivative (R := K) N * (D * Dinv) * Dinv -
          N * PowerSeries.derivative (R := K) D * Dinv ^ 2 := by rw [hDD, mul_one]; ring
    _ = (PowerSeries.derivative (R := K) N * D - N * PowerSeries.derivative (R := K) D) * Dinv ^ 2 := by ring

lemma powerSeries_eq_C_of_deriv_eq_zero {f : PowerSeries K}
    (hf : PowerSeries.derivative (R := K) f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
    have h := congrArg (PowerSeries.coeff n) hf
    rw [PowerSeries.coeff_derivative, map_zero] at h
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := by
      intro h0
      have hre := congrArg (fun z : K => z.re.re) h0
      rw [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re] at hre
      push_cast at hre
      linarith [Nat.cast_nonneg (α := ℚ) n]
    have h' : PowerSeries.coeff (n + 1) f * ((n + 1 : ℕ) : K) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    exact (mul_eq_zero.mp h').resolve_right hn

lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) {n d : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (g ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases ha : ab.1 = 0
    · rw [ha, PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_mul]
    · rw [ih (by omega), mul_zero]

lemma ps_constantCoeff_subst_zero {g f : PowerSeries K} (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst g f) = PowerSeries.constantCoeff f := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_pow_eq_zero_of_lt hg0 (Nat.pos_of_ne_zero hd), smul_zero]

/-- Coefficient-wise $\mathcal{O}_K[1/2]$ integrality for formal power series. -/
def isHalfOKPS (f : PowerSeries K) : Prop :=
  ∀ n : ℕ, isHalfOK (PowerSeries.coeff n f)

lemma isHalfOKPS_zero : isHalfOKPS 0 := fun _ => by simpa using isHalfOK_zero
lemma isHalfOKPS_one : isHalfOKPS 1 := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs
  · exact isHalfOK_one
  · exact isHalfOK_zero
lemma isHalfOKPS_C {c : K} (hc : isHalfOK c) : isHalfOKPS (PowerSeries.C c) := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact hc
  · exact isHalfOK_zero
lemma isHalfOKPS_X : isHalfOKPS PowerSeries.X := fun n => by
  rw [PowerSeries.coeff_X]; split_ifs
  · exact isHalfOK_one
  · exact isHalfOK_zero
lemma isHalfOKPS_neg {f : PowerSeries K} (hf : isHalfOKPS f) : isHalfOKPS (-f) := fun n => by
  rw [map_neg]; exact isHalfOK_neg (hf n)
lemma isHalfOKPS_add {f g : PowerSeries K} (hf : isHalfOKPS f) (hg : isHalfOKPS g) :
    isHalfOKPS (f + g) := fun n => by
  rw [map_add]; exact isHalfOK_add (hf n) (hg n)
lemma isHalfOKPS_sub {f g : PowerSeries K} (hf : isHalfOKPS f) (hg : isHalfOKPS g) :
    isHalfOKPS (f - g) := fun n => by
  rw [map_sub]; exact isHalfOK_sub (hf n) (hg n)
lemma isHalfOKPS_mul {f g : PowerSeries K} (hf : isHalfOKPS f) (hg : isHalfOKPS g) :
    isHalfOKPS (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact isHalfOK_sum _ _ fun ab _ => isHalfOK_mul (hf ab.1) (hg ab.2)
lemma isHalfOKPS_pow {f : PowerSeries K} (hf : isHalfOKPS f) (k : ℕ) :
    isHalfOKPS (f ^ k) := by
  induction k with
  | zero => simpa using isHalfOKPS_one
  | succ k ih => rw [pow_succ]; exact isHalfOKPS_mul ih hf

lemma isHalfOKPS_psInvOfOne {D : PowerSeries K} (hD0 : PowerSeries.constantCoeff D = 1)
    (hD : isHalfOKPS D) : isHalfOKPS (psInvOfOne D hD0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_psInvOfOne]
      exact isHalfOK_one
    | succ m =>
      have hmul := congrArg (PowerSeries.coeff (m + 1)) (mul_psInvOfOne D hD0)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i D * PowerSeries.coeff j (psInvOfOne D hD0)),
        Finset.sum_range_succ'] at hmul
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hD0, one_mul] at hmul
      have heq : PowerSeries.coeff (m + 1) (psInvOfOne D hD0) =
          -(∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) D * PowerSeries.coeff (m + 1 - (k + 1)) (psInvOfOne D hD0)) := by
        linear_combination hmul
      rw [heq]
      refine isHalfOK_neg (isHalfOK_sum _ _ fun k hk => ?_)
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      exact isHalfOK_mul (hD (k + 1)) (ih (m + 1 - (k + 1)) (by omega))

/-- Even and odd formal power series predicates. -/
def isEvenPS (f : PowerSeries K) : Prop := ∀ n : ℕ, n % 2 = 1 → PowerSeries.coeff n f = 0
def isOddPS (f : PowerSeries K) : Prop := ∀ n : ℕ, n % 2 = 0 → PowerSeries.coeff n f = 0

lemma isEvenPS_zero : isEvenPS 0 := fun _ _ => by simp
lemma isEvenPS_one : isEvenPS 1 := fun n hn => by
  rw [PowerSeries.coeff_one, if_neg (by omega)]
lemma isEvenPS_C (c : K) : isEvenPS (PowerSeries.C c) := fun n hn => by
  rw [PowerSeries.coeff_C, if_neg (by omega)]
lemma isOddPS_zero : isOddPS 0 := fun _ _ => by simp
lemma isOddPS_X : isOddPS PowerSeries.X := fun n hn => by
  rw [PowerSeries.coeff_X, if_neg (by omega)]
lemma isEvenPS_neg {f : PowerSeries K} (hf : isEvenPS f) : isEvenPS (-f) := fun n hn => by
  rw [map_neg, hf n hn, neg_zero]
lemma isOddPS_neg {f : PowerSeries K} (hf : isOddPS f) : isOddPS (-f) := fun n hn => by
  rw [map_neg, hf n hn, neg_zero]
lemma isEvenPS_add {f g : PowerSeries K} (hf : isEvenPS f) (hg : isEvenPS g) :
    isEvenPS (f + g) := fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]
lemma isEvenPS_sub {f g : PowerSeries K} (hf : isEvenPS f) (hg : isEvenPS g) :
    isEvenPS (f - g) := fun n hn => by rw [map_sub, hf n hn, hg n hn, sub_zero]
lemma isOddPS_add {f g : PowerSeries K} (hf : isOddPS f) (hg : isOddPS g) :
    isOddPS (f + g) := fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]
lemma isOddPS_sub {f g : PowerSeries K} (hf : isOddPS f) (hg : isOddPS g) :
    isOddPS (f - g) := fun n hn => by rw [map_sub, hf n hn, hg n hn, sub_zero]

lemma isEvenPS_mul_even {f g : PowerSeries K} (hf : isEvenPS f) (hg : isEvenPS g) :
    isEvenPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 % 2 = 1
  · rw [hf ab.1 h1, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isEvenPS_mul_odd {f g : PowerSeries K} (hf : isOddPS f) (hg : isOddPS g) :
    isEvenPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 % 2 = 0
  · rw [hf ab.1 h1, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isOddPS_mul_even {f g : PowerSeries K} (hf : isOddPS f) (hg : isEvenPS g) :
    isOddPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 % 2 = 0
  · rw [hf ab.1 h1, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isEvenPS_sq_of_odd {f : PowerSeries K} (hf : isOddPS f) : isEvenPS (f ^ 2) := by
  rw [sq]; exact isEvenPS_mul_odd hf hf

lemma isEvenPS_sq_of_even {f : PowerSeries K} (hf : isEvenPS f) : isEvenPS (f ^ 2) := by
  rw [sq]; exact isEvenPS_mul_even hf hf

lemma isEvenPS_psInvOfOne {D : PowerSeries K} (hD0 : PowerSeries.constantCoeff D = 1)
    (hD : isEvenPS D) : isEvenPS (psInvOfOne D hD0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hmul := congrArg (PowerSeries.coeff n) (mul_psInvOfOne D hD0)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega)] at hmul
    cases n with
    | zero => omega
    | succ m =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i D * PowerSeries.coeff j (psInvOfOne D hD0)),
        Finset.sum_range_succ'] at hmul
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hD0, one_mul] at hmul
      have hsum0 : ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff (k + 1) D * PowerSeries.coeff (m + 1 - (k + 1)) (psInvOfOne D hD0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        by_cases h1 : (k + 1) % 2 = 1
        · rw [hD (k + 1) h1, zero_mul]
        · rw [ih (m + 1 - (k + 1)) (by omega) (by omega), mul_zero]
      rw [hsum0, zero_add] at hmul
      exact hmul

/-- Helper: `cCoeff n j` cast into `K` is always in $\mathcal{O}_K[1/2]$. -/
lemma isHalfOK_cCoeff (n j : ℕ) : isHalfOK (ratToK (cCoeff n j)) := by
  by_cases hle : 2 * j ≤ n
  · have hnat : cCoeff n j =
        ((-1 : ℚ) ^ j * ((2 * (n - j)).choose (n - j) : ℚ) * ((n - j).choose j : ℚ)) / (2 : ℚ) ^ n := by
      simp only [cCoeff, hle, ↓reduceIte]
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n - j ≤ 2 * (n - j) by omega)
      rw [show 2 * (n - j) - (n - j) = n - j by omega] at h1
      have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ n - j by omega)
      rw [show n - j - j = n - 2 * j by omega] at h2
      have hq1 := congrArg (Nat.cast : ℕ → ℚ) h1
      have hq2 := congrArg (Nat.cast : ℕ → ℚ) h2
      push_cast at hq1 hq2
      have hf1 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : ((n - 2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp
      calc ((2 * (n - j)).factorial : ℚ)
          = ((2 * (n - j)).choose (n - j) : ℚ) * ((n - j).factorial : ℚ) *
              ((n - j).factorial : ℚ) := hq1.symm
        _ = ((2 * (n - j)).choose (n - j) : ℚ) * ((n - j).factorial : ℚ) *
              (((n - j).choose j : ℚ) * (j.factorial : ℚ) * ((n - 2 * j).factorial : ℚ)) := by
              congr 1; exact hq2.symm
        _ = _ := by ring
    rw [hnat, map_div₀, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_natCast,
      map_pow, map_ofNat]
    refine ⟨n, (-1 : OK) ^ j * (((2 * (n - j)).choose (n - j) : ℕ) : OK) * (((n - j).choose j : ℕ) : OK), ?_⟩
    simp [map_mul, map_pow, map_neg, map_one, map_natCast]
  · simp [cCoeff, hle, isHalfOK_zero]

/-- Coefficients $a_n = c_n(A)$ and $b_n = (-2)^n c_n(\bar{A})$ of the invariant differentials
$L_A'(z) = (1 - 2z^2 + A z^4)^{-1/2}$ and $L_B'(u) = (1 + 4 u^2 + (2 - \sqrt{5}) u^4)^{-1/2}$. -/
noncomputable def aCoeff (n : ℕ) : K := (cPoly n).eval₂ ratToK AK
noncomputable def bCoeff (n : ℕ) : K := (-2 : K) ^ n * (cPoly n).eval₂ ratToK AbarK

lemma aCoeff_zero : aCoeff 0 = 1 := by simp [aCoeff, cPoly_zero]
lemma aCoeff_one : aCoeff 1 = 1 := by simp [aCoeff, cPoly_one]
lemma bCoeff_zero : bCoeff 0 = 1 := by simp [bCoeff, cPoly_zero]
lemma bCoeff_one : bCoeff 1 = -2 := by simp [bCoeff, cPoly_one]

lemma isHalfOK_eval₂_cPoly (n : ℕ) {x : K} (hx : isHalfOK x) :
    isHalfOK ((cPoly n).eval₂ ratToK x) := by
  unfold cPoly
  rw [Polynomial.eval₂_finsetSum]
  exact isHalfOK_sum _ _ fun j _ => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact isHalfOK_mul (isHalfOK_cCoeff n j) (isHalfOK_pow hx j)

lemma isHalfOK_aCoeff (n : ℕ) : isHalfOK (aCoeff n) :=
  isHalfOK_eval₂_cPoly n isHalfOK_AK

lemma isHalfOK_bCoeff (n : ℕ) : isHalfOK (bCoeff n) :=
  isHalfOK_mul (isHalfOK_pow (isHalfOK_neg (isHalfOK_natCast 2)) n)
    (isHalfOK_eval₂_cPoly n isHalfOK_AbarK)

lemma aCoeff_rec {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : K) * aCoeff (n + 1) =
      ((2 * n + 1 : ℕ) : K) * aCoeff n - (n : K) * AK * aCoeff (n - 1) := by
  have h := congrArg (Polynomial.eval₂ ratToK AK) (cPoly_rec hn)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X] at h
  simp only [map_natCast] at h
  exact h

lemma bCoeff_rec {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : K) * bCoeff (n + 1) =
      -2 * ((2 * n + 1 : ℕ) : K) * bCoeff n - (n : K) * (4 * AbarK) * bCoeff (n - 1) := by
  have h := congrArg (Polynomial.eval₂ ratToK AbarK) (cPoly_rec hn)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X] at h
  simp only [map_natCast] at h
  unfold bCoeff
  have hpow1 : (-2 : K) ^ (n + 1) = (-2 : K) * (-2 : K) ^ n := by rw [pow_succ']
  have hpow2 : (-2 : K) ^ n = (-2 : K) * (-2 : K) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow1]
  calc ((n + 1 : ℕ) : K) * ((-2 : K) * (-2 : K) ^ n * (cPoly (n + 1)).eval₂ ratToK AbarK)
      = (-2 : K) * (-2 : K) ^ n * (((n + 1 : ℕ) : K) * (cPoly (n + 1)).eval₂ ratToK AbarK) := by ring
    _ = (-2 : K) * (-2 : K) ^ n *
          (((2 * n + 1 : ℕ) : K) * (cPoly n).eval₂ ratToK AbarK -
            (n : K) * AbarK * (cPoly (n - 1)).eval₂ ratToK AbarK) := by rw [h]
    _ = -2 * ((2 * n + 1 : ℕ) : K) * ((-2 : K) ^ n * (cPoly n).eval₂ ratToK AbarK) -
          (n : K) * (4 * AbarK) * ((-2 : K) ^ (n - 1) * (cPoly (n - 1)).eval₂ ratToK AbarK) := by
          rw [hpow2]; ring

/-- Target curve polynomial $Q_A(z) = 1 - 2 z^2 + A z^4 \in K[z]$. -/
noncomputable def Q_A_poly : Polynomial K := 1 - 2 * X ^ 2 + C AK * X ^ 4

/-- Conj 2 source curve polynomial $Q_B(u) = 1 + 4 u^2 + (2 - \sqrt{5}) u^4 \in K[u]$. -/
noncomputable def Q_B_poly : Polynomial K := 1 + 4 * X ^ 2 + C (4 * AbarK) * X ^ 4

/-- Curve polynomial applied to a formal power series: $1 - 2 X^2 + A X^4$. -/
noncomputable def curvePS (X : PowerSeries K) : PowerSeries K :=
  1 - 2 * X ^ 2 + PowerSeries.C AK * X ^ 4

/-- Formal invariant differential $L_A'(z) = \sum_{n \ge 0} a_n z^{2n}$ and formal log $L_A(z)$. -/
noncomputable def LA' : PowerSeries K :=
  PowerSeries.mk fun k => if k % 2 = 0 then aCoeff (k / 2) else 0

noncomputable def LA : PowerSeries K :=
  PowerSeries.mk fun k => if k % 2 = 1 then aCoeff (k / 2) / (k : K) else 0

/-- Conj 2 source differential $L_B'(u) = \sum_{n \ge 0} b_n u^{2n}$ and formal log $L_B(u)$. -/
noncomputable def LB' : PowerSeries K :=
  PowerSeries.mk fun k => if k % 2 = 0 then bCoeff (k / 2) else 0

noncomputable def LB : PowerSeries K :=
  PowerSeries.mk fun k => if k % 2 = 1 then bCoeff (k / 2) / (k : K) else 0

lemma constantCoeff_LA' : PowerSeries.constantCoeff LA' = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [LA', aCoeff_zero]

lemma constantCoeff_LA : PowerSeries.constantCoeff LA = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [LA]

lemma constantCoeff_LB' : PowerSeries.constantCoeff LB' = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [LB', bCoeff_zero]

lemma constantCoeff_LB : PowerSeries.constantCoeff LB = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [LB]

lemma isEvenPS_LA' : isEvenPS LA' := fun n hn => by simp [LA', hn]
lemma isEvenPS_LB' : isEvenPS LB' := fun n hn => by simp [LB', hn]

lemma isHalfOKPS_LA' : isHalfOKPS LA' := fun n => by
  simp only [LA', PowerSeries.coeff_mk]
  split_ifs
  · exact isHalfOK_aCoeff _
  · exact isHalfOK_zero

lemma isHalfOKPS_LB' : isHalfOKPS LB' := fun n => by
  simp only [LB', PowerSeries.coeff_mk]
  split_ifs
  · exact isHalfOK_bCoeff _
  · exact isHalfOK_zero

lemma derivative_LA : PowerSeries.derivative (R := K) LA = LA' := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative]
  simp only [LA, LA', PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 0
  · have hodd : (n + 1) % 2 = 1 := by omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    rw [if_pos hodd, if_pos hn, hdiv]
    have hne : ((n + 1 : ℕ) : K) ≠ 0 := by
      intro h0
      have hre := congrArg (fun z : K => z.re.re) h0
      simp only [Nat.cast_add, Nat.cast_one] at hre
      have : (n : ℚ) + 1 = 0 := by simpa using hre
      linarith [Nat.cast_nonneg (α := ℚ) n]
    push_cast at hne ⊢
    exact div_mul_cancel₀ _ hne
  · have hev : (n + 1) % 2 = 0 := by omega
    rw [if_neg (by omega), if_neg hn, zero_mul]

lemma derivative_LB : PowerSeries.derivative (R := K) LB = LB' := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative]
  simp only [LB, LB', PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 0
  · have hodd : (n + 1) % 2 = 1 := by omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    rw [if_pos hodd, if_pos hn, hdiv]
    have hne : ((n + 1 : ℕ) : K) ≠ 0 := by
      intro h0
      have hre := congrArg (fun z : K => z.re.re) h0
      simp only [Nat.cast_add, Nat.cast_one] at hre
      have : (n : ℚ) + 1 = 0 := by simpa using hre
      linarith [Nat.cast_nonneg (α := ℚ) n]
    push_cast at hne ⊢
    exact div_mul_cancel₀ _ hne
  · have hev : (n + 1) % 2 = 0 := by omega
    rw [if_neg (by omega), if_neg hn, zero_mul]

/-- Generic first-order ODE for $f(z) = \sum_{n \ge 0} c_n z^{2n}$ solving
$(1 + \alpha z^2 + \beta z^4) f(z)^2 = 1$. -/
private lemma quad_ps_sq_eq_one (α β : K) (c : ℕ → K)
    (hc0 : c 0 = 1) (hc1 : 2 * c 1 = -α)
    (hrec : ∀ n ≥ 1, ((n + 1 : ℕ) : K) * c (n + 1) =
      -(α / 2) * ((2 * n + 1 : ℕ) : K) * c n - (n : K) * β * c (n - 1)) :
    let f : PowerSeries K := PowerSeries.mk fun k => if k % 2 = 0 then c (k / 2) else 0
    (1 + PowerSeries.C α * PowerSeries.X ^ 2 + PowerSeries.C β * PowerSeries.X ^ 4) * f ^ 2 = 1 := by
  intro f
  set Q : PowerSeries K := 1 + PowerSeries.C α * PowerSeries.X ^ 2 + PowerSeries.C β * PowerSeries.X ^ 4
  have hODE : Q * PowerSeries.derivative (R := K) f =
      (-(PowerSeries.C α * PowerSeries.X + 2 * PowerSeries.C β * PowerSeries.X ^ 3)) * f := by
    apply PowerSeries.ext; intro k
    have hX2 : ∀ (p : PowerSeries K) (m : ℕ), PowerSeries.coeff m (PowerSeries.X ^ 2 * p) =
        if m < 2 then 0 else PowerSeries.coeff (m - 2) p := by
      intro p m
      rcases m with _ | _ | m <;> simp [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
    have hX3 : ∀ (p : PowerSeries K) (m : ℕ), PowerSeries.coeff m (PowerSeries.X ^ 3 * p) =
        if m < 3 then 0 else PowerSeries.coeff (m - 3) p := by
      intro p m
      rcases m with _ | _ | _ | m <;> simp [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
    have hX4 : ∀ (p : PowerSeries K) (m : ℕ), PowerSeries.coeff m (PowerSeries.X ^ 4 * p) =
        if m < 4 then 0 else PowerSeries.coeff (m - 4) p := by
      intro p m
      rcases m with _ | _ | _ | _ | m <;> simp [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
    have hL : Q * PowerSeries.derivative (R := K) f =
        PowerSeries.derivative (R := K) f +
        PowerSeries.C α * (PowerSeries.X ^ 2 * PowerSeries.derivative (R := K) f) +
        PowerSeries.C β * (PowerSeries.X ^ 4 * PowerSeries.derivative (R := K) f) := by
      simp only [Q]; ring
    have hR : (-(PowerSeries.C α * PowerSeries.X + 2 * PowerSeries.C β * PowerSeries.X ^ 3)) * f =
        -(PowerSeries.C α * (PowerSeries.X * f) + PowerSeries.C (2 * β) * (PowerSeries.X ^ 3 * f)) := by
      rw [map_mul, map_ofNat]; ring
    rw [hL, hR]
    simp only [map_add, map_neg, PowerSeries.coeff_C_mul, hX2, hX3, hX4]
    by_cases hk : k % 2 = 0
    · -- Both sides vanish at even k!
      have hd0 : ∀ m, m % 2 = 0 → PowerSeries.coeff m (PowerSeries.derivative (R := K) f) = 0 := by
        intro m hm
        rw [PowerSeries.coeff_derivative]; simp [f, show (m + 1) % 2 ≠ 0 by omega]
      rw [hd0 k hk]
      have h1 : (if k < 2 then 0 else PowerSeries.coeff (k - 2) (PowerSeries.derivative (R := K) f)) = 0 := by
        split_ifs with hlt
        · rfl
        · exact hd0 (k - 2) (by omega)
      have h2 : (if k < 4 then 0 else PowerSeries.coeff (k - 4) (PowerSeries.derivative (R := K) f)) = 0 := by
        split_ifs with hlt
        · rfl
        · exact hd0 (k - 4) (by omega)
      have h3 : PowerSeries.coeff k (PowerSeries.X * f) = 0 := by
        cases k with
        | zero => simp
        | succ k' => rw [PowerSeries.coeff_succ_X_mul]; simp [f, show k' % 2 ≠ 0 by omega]
      have h4 : (if k < 3 then 0 else PowerSeries.coeff (k - 3) f) = 0 := by
        split_ifs with hlt
        · rfl
        · simp only [f, PowerSeries.coeff_mk, if_neg (show (k - 3) % 2 ≠ 0 by omega)]
      rw [h1, h2, h3, h4]; ring
    · -- Odd k = 2*n + 1!
      obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
      cases n with
      | zero =>
        have hX1 : PowerSeries.coeff 1 (PowerSeries.X * f) = PowerSeries.coeff 0 f :=
          PowerSeries.coeff_succ_X_mul 0 f
        simp only [zero_add, PowerSeries.coeff_derivative, hX1, f, PowerSeries.coeff_mk,
          Nat.reduceAdd, Nat.reduceMod, ↓reduceIte, Nat.reduceDiv, Nat.reduceLT, mul_zero, add_zero, hc0]
        push_cast
        linear_combination hc1
      | succ m =>
        cases m with
        | zero =>
          have hlt2 : ¬ (2 * 1 + 1 < 2) := by omega
          have hlt3 : ¬ (2 * 1 + 1 < 3) := by omega
          have hlt4 : 2 * 1 + 1 < 4 := by omega
          rw [if_neg hlt2, if_pos hlt4, if_neg hlt3, PowerSeries.coeff_succ_X_mul]
          simp only [PowerSeries.coeff_derivative, f, PowerSeries.coeff_mk,
            Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv,
            ↓reduceIte, mul_zero, add_zero]
          have hr := hrec 1 (le_refl 1)
          simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at hr
          have h2a : 2 * (α / 2) = α := by field_simp [two_ne_zero_K]
          push_cast at hr ⊢
          linear_combination 2 * hr - (3 * c 1) * h2a
        | succ m =>
          have hlt2 : ¬ (2 * (m + 2) + 1 < 2) := by omega
          have hlt3 : ¬ (2 * (m + 2) + 1 < 3) := by omega
          have hlt4 : ¬ (2 * (m + 2) + 1 < 4) := by omega
          rw [if_neg hlt2, if_neg hlt4, if_neg hlt3, PowerSeries.coeff_succ_X_mul]
          rw [show 2 * (m + 2) + 1 - 2 = 2 * m + 3 by omega,
              show 2 * (m + 2) + 1 - 4 = 2 * m + 1 by omega,
              show 2 * (m + 2) + 1 - 3 = 2 * m + 2 by omega]
          simp only [PowerSeries.coeff_derivative, f, PowerSeries.coeff_mk,
            show (2 * (m + 2) + 1 + 1) % 2 = 0 by omega,
            show (2 * m + 3 + 1) % 2 = 0 by omega,
            show (2 * m + 1 + 1) % 2 = 0 by omega,
            show (2 * (m + 2)) % 2 = 0 by omega, ↓reduceIte,
            show (2 * (m + 2) + 1 + 1) / 2 = m + 3 by omega,
            show (2 * m + 3 + 1) / 2 = m + 2 by omega,
            show (2 * m + 1 + 1) / 2 = m + 1 by omega,
            show (2 * (m + 2)) / 2 = m + 2 by omega]
          have hr := hrec (m + 2) (by omega)
          simp only [show m + 2 + 1 = m + 3 by omega, show m + 2 - 1 = m + 1 by omega] at hr
          have h2a : 2 * (α / 2) = α := by field_simp [two_ne_zero_K]
          push_cast at hr ⊢
          linear_combination 2 * hr - ((2 * (m : K) + 5) * c (m + 2)) * h2a
  have hdQ : PowerSeries.derivative (R := K) Q =
      2 * (PowerSeries.C α * PowerSeries.X + 2 * PowerSeries.C β * PowerSeries.X ^ 3) := by
    simp only [Q, map_add, PowerSeries.derivative_one, ps_deriv_mul, PowerSeries.derivative_C,
      zero_mul, zero_add, PowerSeries.derivative_pow, PowerSeries.derivative_X, Nat.cast_ofNat]
    ring
  have hd0 : PowerSeries.derivative (R := K) (Q * f ^ 2) = 0 := by
    rw [ps_deriv_mul, PowerSeries.derivative_pow, hdQ]
    calc 2 * (PowerSeries.C α * PowerSeries.X + 2 * PowerSeries.C β * PowerSeries.X ^ 3) * f ^ 2 +
          Q * (((2 : ℕ) : PowerSeries K) * f ^ (2 - 1) * PowerSeries.derivative (R := K) f)
        = 2 * f * ((PowerSeries.C α * PowerSeries.X + 2 * PowerSeries.C β * PowerSeries.X ^ 3) * f +
            Q * PowerSeries.derivative (R := K) f) := by
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      _ = 2 * f * 0 := by rw [hODE]; ring
      _ = 0 := mul_zero _
  have hconst := powerSeries_eq_C_of_deriv_eq_zero hd0
  have hc : PowerSeries.constantCoeff (Q * f ^ 2) = 1 := by
    simp [Q, f, hc0]
  rw [hc, map_one] at hconst
  exact hconst

private lemma poly_coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : Polynomial K) : PowerSeries K) = OfNat.ofNat n :=
  map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := K)) n

lemma QA_mul_LA'_sq : (Q_A_poly : PowerSeries K) * LA' ^ 2 = 1 := by
  have hQ : (Q_A_poly : PowerSeries K) =
      1 + PowerSeries.C (-2 : K) * PowerSeries.X ^ 2 + PowerSeries.C AK * PowerSeries.X ^ 4 := by
    simp only [Q_A_poly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
      poly_coe_ofNat, map_neg, map_ofNat]
    ring
  rw [hQ]
  refine quad_ps_sq_eq_one (-2 : K) AK aCoeff aCoeff_zero (by rw [aCoeff_one]; ring) ?_
  intro n hn
  have h := aCoeff_rec hn
  have hneg : -((-2 : K) / 2) = 1 := by field_simp [two_ne_zero_K]
  rw [hneg, one_mul]; exact h

lemma QB_mul_LB'_sq : (Q_B_poly : PowerSeries K) * LB' ^ 2 = 1 := by
  have hQ : (Q_B_poly : PowerSeries K) =
      1 + PowerSeries.C (4 : K) * PowerSeries.X ^ 2 + PowerSeries.C (4 * AbarK) * PowerSeries.X ^ 4 := by
    simp only [Q_B_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, poly_coe_ofNat, map_ofNat]
  rw [hQ]
  refine quad_ps_sq_eq_one (4 : K) (4 * AbarK) bCoeff bCoeff_zero (by rw [bCoeff_one]; ring) ?_
  intro n hn
  have h := bCoeff_rec hn
  have h4 : -((4 : K) / 2) = -2 := by field_simp [two_ne_zero_K]; ring
  rw [h4]; exact h

/-- Square root series $y_A = \sqrt{Q_A(z)}$ and $y_B = \sqrt{Q_B(u)}$. -/
noncomputable def yA_PS : PowerSeries K := (Q_A_poly : PowerSeries K) * LA'
noncomputable def yB_PS : PowerSeries K := (Q_B_poly : PowerSeries K) * LB'

lemma yA_PS_mul_LA' : yA_PS * LA' = 1 := by
  rw [yA_PS, mul_assoc, ← sq, QA_mul_LA'_sq]

lemma yB_PS_mul_LB' : yB_PS * LB' = 1 := by
  rw [yB_PS, mul_assoc, ← sq, QB_mul_LB'_sq]

lemma yA_PS_sq : yA_PS ^ 2 = (Q_A_poly : PowerSeries K) := by
  calc yA_PS ^ 2 = (Q_A_poly : PowerSeries K) * ((Q_A_poly : PowerSeries K) * LA' ^ 2) := by
        simp only [yA_PS]; ring
    _ = (Q_A_poly : PowerSeries K) := by rw [QA_mul_LA'_sq, mul_one]

lemma yA_PS_sq_curve : yA_PS ^ 2 = curvePS PowerSeries.X := by
  rw [yA_PS_sq]
  simp only [Q_A_poly, curvePS, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, poly_coe_ofNat]

lemma yB_PS_sq : yB_PS ^ 2 = (Q_B_poly : PowerSeries K) := by
  calc yB_PS ^ 2 = (Q_B_poly : PowerSeries K) * ((Q_B_poly : PowerSeries K) * LB' ^ 2) := by
        simp only [yB_PS]; ring
    _ = (Q_B_poly : PowerSeries K) := by rw [QB_mul_LB'_sq, mul_one]

lemma constantCoeff_yA_PS : PowerSeries.constantCoeff yA_PS = 1 := by
  have h := congrArg PowerSeries.constantCoeff yA_PS_mul_LA'
  rw [map_mul, constantCoeff_LA', mul_one, map_one] at h; exact h

lemma constantCoeff_yB_PS : PowerSeries.constantCoeff yB_PS = 1 := by
  have h := congrArg PowerSeries.constantCoeff yB_PS_mul_LB'
  rw [map_mul, constantCoeff_LB', mul_one, map_one] at h; exact h

lemma isEvenPS_yA_PS : isEvenPS yA_PS := by
  rw [yA_PS]
  have hQ : isEvenPS (Q_A_poly : PowerSeries K) := by
    have hq : (Q_A_poly : PowerSeries K) =
        1 - PowerSeries.C (2 : K) * PowerSeries.X ^ 2 + PowerSeries.C AK * (PowerSeries.X ^ 2) ^ 2 := by
      simp only [Q_A_poly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
        poly_coe_ofNat, map_ofNat]
      ring
    rw [hq]
    exact isEvenPS_add
      (isEvenPS_sub isEvenPS_one (isEvenPS_mul_even (isEvenPS_C 2) (isEvenPS_sq_of_odd isOddPS_X)))
      (isEvenPS_mul_even (isEvenPS_C AK) (isEvenPS_sq_of_even (isEvenPS_sq_of_odd isOddPS_X)))
  exact isEvenPS_mul_even hQ isEvenPS_LA'

lemma isEvenPS_yB_PS : isEvenPS yB_PS := by
  rw [yB_PS]
  have hQ : isEvenPS (Q_B_poly : PowerSeries K) := by
    have hq : (Q_B_poly : PowerSeries K) =
        1 + PowerSeries.C (4 : K) * PowerSeries.X ^ 2 + PowerSeries.C (4 * AbarK) * (PowerSeries.X ^ 2) ^ 2 := by
      simp only [Q_B_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, poly_coe_ofNat, map_ofNat]
      ring
    rw [hq]
    exact isEvenPS_add
      (isEvenPS_add isEvenPS_one (isEvenPS_mul_even (isEvenPS_C 4) (isEvenPS_sq_of_odd isOddPS_X)))
      (isEvenPS_mul_even (isEvenPS_C (4 * AbarK)) (isEvenPS_sq_of_even (isEvenPS_sq_of_odd isOddPS_X)))
  exact isEvenPS_mul_even hQ isEvenPS_LB'

lemma isHalfOKPS_yA_PS : isHalfOKPS yA_PS := by
  rw [yA_PS]
  have hQ : isHalfOKPS (Q_A_poly : PowerSeries K) := by
    have hq : (Q_A_poly : PowerSeries K) =
        1 - PowerSeries.C (2 : K) * PowerSeries.X ^ 2 + PowerSeries.C AK * PowerSeries.X ^ 4 := by
      simp only [Q_A_poly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
        poly_coe_ofNat, map_ofNat]
    rw [hq]
    exact isHalfOKPS_add
      (isHalfOKPS_sub isHalfOKPS_one (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_natCast 2)) (isHalfOKPS_pow isHalfOKPS_X 2)))
      (isHalfOKPS_mul (isHalfOKPS_C isHalfOK_AK) (isHalfOKPS_pow isHalfOKPS_X 4))
  exact isHalfOKPS_mul hQ isHalfOKPS_LA'

lemma isHalfOKPS_yB_PS : isHalfOKPS yB_PS := by
  rw [yB_PS]
  have hQ : isHalfOKPS (Q_B_poly : PowerSeries K) := by
    have hq : (Q_B_poly : PowerSeries K) =
        1 + PowerSeries.C (4 : K) * PowerSeries.X ^ 2 + PowerSeries.C (4 * AbarK) * PowerSeries.X ^ 4 := by
      simp only [Q_B_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, poly_coe_ofNat, map_ofNat]
    rw [hq]
    exact isHalfOKPS_add
      (isHalfOKPS_add isHalfOKPS_one (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_natCast 4)) (isHalfOKPS_pow isHalfOKPS_X 2)))
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mul (isHalfOK_natCast 4) isHalfOK_AbarK)) (isHalfOKPS_pow isHalfOKPS_X 4))
  exact isHalfOKPS_mul hQ isHalfOKPS_LB'

/-- Non-squareness of any quartic $1 + \alpha X^2 + \beta X^4 \in K[X]$ with $\beta \neq 0$ and
$\alpha^2 \neq 4 \beta$ inside `RatFunc K`. -/
lemma quad_poly_not_square (α β : K) (hβ : β ≠ 0) (hdisc : α ^ 2 ≠ 4 * β) :
    ∀ r : RatFunc K, r ^ 2 ≠
      algebraMap (Polynomial K) (RatFunc K) (1 + C α * X ^ 2 + C β * X ^ 4) := by
  intro r hr
  set F : Polynomial K := 1 + C α * X ^ 2 + C β * X ^ 4
  have hF_deg : F.natDegree = 4 := by
    have h1 : (1 + C α * X ^ 2 : Polynomial K).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have h2 : (C β * X ^ 4 : Polynomial K).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul hβ, Polynomial.natDegree_X_pow]
    rw [show F = (1 + C α * X ^ 2) + C β * X ^ 4 from rfl,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), h2]
  have hN_eq : r.num ^ 2 = r.denom ^ 2 * F := by
    apply RatFunc.algebraMap_injective K
    have hr' : r = algebraMap (Polynomial K) (RatFunc K) r.num /
        algebraMap (Polynomial K) (RatFunc K) r.denom := (RatFunc.num_div_denom r).symm
    have hd_ne : algebraMap (Polynomial K) (RatFunc K) r.denom ≠ 0 := by
      intro h0; exact r.denom_ne_zero (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
    rw [hr', div_pow, div_eq_iff (pow_ne_zero 2 hd_ne), mul_comm] at hr
    simpa only [map_pow, map_mul] using hr
  have hD_unit : IsUnit r.denom := by
    have hdvd : r.denom ∣ r.num ^ 2 := ⟨r.denom * F, by rw [hN_eq]; ring⟩
    exact (r.isCoprime_num_denom.pow_left (m := 2)).symm.isUnit_of_dvd' dvd_rfl hdvd
  obtain ⟨c, hc_unit, hDc⟩ := Polynomial.isUnit_iff.mp hD_unit
  set P : Polynomial K := C c⁻¹ * r.num
  have hP_sq : P ^ 2 = F := by
    have hne : c ≠ 0 := hc_unit.ne_zero
    calc P ^ 2 = C (c⁻¹ ^ 2) * r.num ^ 2 := by simp only [P, mul_pow, map_pow]
      _ = C (c⁻¹ ^ 2) * (C c ^ 2 * F) := by rw [hN_eq, ← hDc]
      _ = C (c⁻¹ ^ 2 * c ^ 2) * F := by rw [← map_pow, ← mul_assoc, ← map_mul]
      _ = F := by rw [← mul_pow, inv_mul_cancel₀ hne, one_pow, map_one, one_mul]
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hP_sq
    have := congrArg Polynomial.natDegree hP_sq; simp [hF_deg] at this
  have hP_deg : P.natDegree = 2 := by
    have h2 := congrArg Polynomial.natDegree hP_sq
    rw [Polynomial.natDegree_pow' (by simp [hP_ne]), hF_deg] at h2
    omega
  have hPc : ∀ k ≥ 3, P.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc0 : P.coeff 0 ^ 2 = 1 := by
    have h := congrArg (fun p : Polynomial K => p.coeff 0) hP_sq
    simp only [sq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      F, Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow] at h
    rw [sq]; simpa using h
  have hc1 : 2 * P.coeff 0 * P.coeff 1 = 0 := by
    have h := congrArg (fun p : Polynomial K => p.coeff 1) hP_sq
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => P.coeff i * P.coeff j)] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, F, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    norm_num at h
    linear_combination h
  have hc0_ne : P.coeff 0 ≠ 0 := by intro h0; rw [h0] at hc0; simp at hc0
  have hp1_zero : P.coeff 1 = 0 :=
    (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero two_ne_zero_K hc0_ne)
  have hc2 : 2 * P.coeff 0 * P.coeff 2 = α := by
    have h := congrArg (fun p : Polynomial K => p.coeff 2) hP_sq
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => P.coeff i * P.coeff j)] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hp1_zero, mul_zero, F, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    norm_num at h
    linear_combination h
  have hc4 : P.coeff 2 ^ 2 = β := by
    have h := congrArg (fun p : Polynomial K => p.coeff 4) hP_sq
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => P.coeff i * P.coeff j)] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hp1_zero, hPc 3 (by omega), hPc 4 (by omega), mul_zero, zero_mul, F, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    norm_num at h
    linear_combination h
  apply hdisc
  calc α ^ 2 = (2 * P.coeff 0 * P.coeff 2) ^ 2 := by rw [← hc2]
    _ = 4 * P.coeff 0 ^ 2 * P.coeff 2 ^ 2 := by ring
    _ = 4 * β := by rw [hc0, hc4, mul_one]

lemma Q_A_not_square : ∀ r : RatFunc K, r ^ 2 ≠ algebraMap (Polynomial K) (RatFunc K) Q_A_poly := by
  have hQ : Q_A_poly = 1 + C (-2 : K) * X ^ 2 + C AK * X ^ 4 := by
    simp only [Q_A_poly, map_neg, map_ofNat]; ring
  rw [hQ]
  refine quad_poly_not_square (-2 : K) AK ?_ ?_
  · intro h0; have := congrArg (fun z : K => z.re.re) h0; simp [AK] at this
  · intro h0
    have := congrArg (fun z : K => z.re.im) h0
    simp [AK, sq] at this

lemma Q_B_not_square : ∀ r : RatFunc K, r ^ 2 ≠ algebraMap (Polynomial K) (RatFunc K) Q_B_poly := by
  have hQ : Q_B_poly = 1 + C (4 : K) * X ^ 2 + C (4 * AbarK) * X ^ 4 := by
    simp only [Q_B_poly, map_ofNat]
  rw [hQ]
  refine quad_poly_not_square (4 : K) (4 * AbarK) ?_ ?_
  · intro h0; have := congrArg (fun z : K => z.re.re) h0; simp [AbarK] at this
  · intro h0
    have := congrArg (fun z : K => z.re.im) h0
    simp [AbarK, sq] at this

/-! ### Part 2: Chain Rule and Euler Addition on $E_A : Y^2 = 1 - 2 X^2 + A X^4$ -/

lemma derivative_subst_LA_mul {X Y : PowerSeries K}
    (hX0 : PowerSeries.constantCoeff X = 0) (hY0 : PowerSeries.constantCoeff Y = 1)
    (hcurve : Y ^ 2 = curvePS X) :
    PowerSeries.derivative (R := K) (PowerSeries.subst X LA) * Y =
      PowerSeries.derivative (R := K) X := by
  have hsub : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero' hX0
  have hY_subst : PowerSeries.subst X yA_PS = Y := by
    have hsq : (PowerSeries.subst X yA_PS) ^ 2 = Y ^ 2 := by
      rw [← PowerSeries.coe_substAlgHom hsub, ← map_pow, yA_PS_sq_curve, hcurve]
      simp only [curvePS, map_add, map_sub, map_one, map_mul, map_pow, map_ofNat,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_C, PowerSeries.subst_X hsub]
      rfl
    have hdiff : (PowerSeries.subst X yA_PS - Y) * (PowerSeries.subst X yA_PS + Y) = 0 := by
      linear_combination hsq
    have hsum0 : PowerSeries.constantCoeff (PowerSeries.subst X yA_PS + Y) = 2 := by
      rw [map_add, ps_constantCoeff_subst_zero hX0, constantCoeff_yA_PS, hY0]; norm_num
    have hunit : IsUnit (PowerSeries.subst X yA_PS + Y) :=
      (PowerSeries.isUnit_iff_constantCoeff).mpr (by rw [hsum0]; exact isUnit_iff_ne_zero.mpr two_ne_zero_K)
    exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hdiff)
  have hprod : PowerSeries.subst X LA' * Y = 1 := by
    rw [← hY_subst, ← PowerSeries.coe_substAlgHom hsub, ← map_mul, mul_comm, yA_PS_mul_LA', map_one]
  rw [PowerSeries.derivative_subst hsub, derivative_LA]
  calc PowerSeries.subst X LA' * PowerSeries.derivative (R := K) X * Y
      = (PowerSeries.subst X LA' * Y) * PowerSeries.derivative (R := K) X := by ring
    _ = PowerSeries.derivative (R := K) X := by rw [hprod, one_mul]

lemma subst_neg_LA {X : PowerSeries K} (hX0 : PowerSeries.constantCoeff X = 0) :
    PowerSeries.subst (-X) LA = -PowerSeries.subst X LA := by
  have hsub1 : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero hX0
  have hsub2 : PowerSeries.HasSubst (-X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_neg, neg_eq_zero]; exact hX0)
  apply PowerSeries.ext; intro n
  rw [map_neg, PowerSeries.coeff_subst' hsub2, PowerSeries.coeff_subst' hsub1]
  have hfin : ∀ (g : PowerSeries K) (hg : PowerSeries.constantCoeff g = 0),
      ∑ᶠ d : ℕ, PowerSeries.coeff d LA • PowerSeries.coeff n (g ^ d) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d LA * PowerSeries.coeff n (g ^ d) := by
    intro g hg
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · rfl
    · intro d hd
      simp only [Function.mem_support, ne_eq] at hd
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      apply hd; rw [coeff_pow_eq_zero_of_lt hg (by omega), smul_zero]
  rw [hfin (-X) (by simp [hX0]), hfin X hX0, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hodd : d % 2 = 1
  · have hneg : (-X) ^ d = -(X ^ d) := by
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : PowerSeries K) ^ d = -1 by
        rw [show d = 2 * (d / 2) + 1 by omega, pow_succ, pow_mul]; norm_num, neg_one_mul]
    rw [hneg, map_neg]; ring
  · have h0 : PowerSeries.coeff d LA = 0 := by simp [LA, hodd]
    simp [h0]

/-- Injectivity of `subst · LA` on formal power series with zero constant term. -/
lemma X_eq_of_subst_LA_eq {X1 X2 : PowerSeries K}
    (h1 : PowerSeries.constantCoeff X1 = 0) (h2 : PowerSeries.constantCoeff X2 = 0)
    (heq : PowerSeries.subst X1 LA = PowerSeries.subst X2 LA) : X1 = X2 := by
  have hsub1 : PowerSeries.HasSubst X1 := PowerSeries.HasSubst.of_constantCoeff_zero h1
  have hsub2 : PowerSeries.HasSubst X2 := PowerSeries.HasSubst.of_constantCoeff_zero h2
  apply PowerSeries.ext; intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, h1, h2]
    | succ m =>
      have hc := congrArg (PowerSeries.coeff (m + 1)) heq
      rw [PowerSeries.coeff_subst' hsub1, PowerSeries.coeff_subst' hsub2] at hc
      have hfin : ∀ (g : PowerSeries K) (hg : PowerSeries.constantCoeff g = 0),
          ∑ᶠ d : ℕ, PowerSeries.coeff d LA • PowerSeries.coeff (m + 1) (g ^ d) =
          ∑ d ∈ Finset.range (m + 2), PowerSeries.coeff d LA * PowerSeries.coeff (m + 1) (g ^ d) := by
        intro g hg
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 2))]
        · rfl
        · intro d hd
          simp only [Function.mem_support, ne_eq] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          by_contra hge; push Not at hge
          apply hd; rw [coeff_pow_eq_zero_of_lt hg (by omega), smul_zero]
      rw [hfin X1 h1, hfin X2 h2] at hc
      -- Split d = 0, d = 1, and d ≥ 2!
      have hLA0 : PowerSeries.coeff 0 LA = 0 := by simp [LA]
      have hLA1 : PowerSeries.coeff 1 LA = 1 := by simp [LA, aCoeff_zero]
      have hge2 : ∀ d ≥ 2, ∀ k ≤ m + 1,
          PowerSeries.coeff k (X1 ^ d) = PowerSeries.coeff k (X2 ^ d) := by
        intro d hd
        induction d with
        | zero => omega
        | succ d ihd =>
          intro k hk
          rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases ha0 : ab.1 = 0
          · rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, h1, h2, zero_mul, zero_mul]
          · by_cases hb0 : ab.2 = 0
            · rw [hb0, coeff_pow_eq_zero_of_lt h1 (by omega), coeff_pow_eq_zero_of_lt h2 (by omega),
                mul_zero, mul_zero]
            · have ha_lt : ab.1 < m + 1 := by omega
              have hb_lt : ab.2 < m + 1 := by omega
              rw [ih ab.1 ha_lt]
              congr 1
              cases d with
              | zero => omega
              | succ d' =>
                by_cases hd' : d' = 0
                · subst hd'; simp only [zero_add, pow_one]; exact ih ab.2 hb_lt
                · exact ihd (by omega) ab.2 (by omega)
      conv at hc => lhs; rw [Finset.sum_range_succ', Finset.sum_range_succ']
      conv at hc => rhs; rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, hLA0, hLA1, zero_mul, add_zero, one_mul, pow_one] at hc
      have htail : ∑ x ∈ Finset.range m,
          PowerSeries.coeff (x + 1 + 1) LA * PowerSeries.coeff (m + 1) (X1 ^ (x + 1 + 1)) =
          ∑ x ∈ Finset.range m,
          PowerSeries.coeff (x + 1 + 1) LA * PowerSeries.coeff (m + 1) (X2 ^ (x + 1 + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hge2 (x + 1 + 1) (by omega) (m + 1) le_rfl]
      rw [htail] at hc
      exact add_left_cancel hc

/-- Euler addition on `PowerSeries K` for $E_A : Y^2 = 1 - 2 X^2 + A X^4$. -/
lemma euler_add_ps {X1 Y1 X2 Y2 : PowerSeries K}
    (hX1 : PowerSeries.constantCoeff X1 = 0) (hY1 : PowerSeries.constantCoeff Y1 = 1)
    (hc1 : Y1 ^ 2 = curvePS X1)
    (hX2 : PowerSeries.constantCoeff X2 = 0) (hY2 : PowerSeries.constantCoeff Y2 = 1)
    (hc2 : Y2 ^ 2 = curvePS X2) :
    let D : PowerSeries K := 1 - PowerSeries.C AK * X1 ^ 2 * X2 ^ 2
    have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, hX1]
    let Di : PowerSeries K := psInvOfOne D hD0
    let X3 : PowerSeries K := (X1 * Y2 + X2 * Y1) * Di
    let Y3 : PowerSeries K :=
      (Y1 * Y2 * (1 + PowerSeries.C AK * X1 ^ 2 * X2 ^ 2) -
        X1 * X2 * (2 * (1 + PowerSeries.C AK * X1 ^ 2 * X2 ^ 2) -
          2 * PowerSeries.C AK * (X1 ^ 2 + X2 ^ 2))) * Di ^ 2
    PowerSeries.constantCoeff X3 = 0 ∧
    PowerSeries.constantCoeff Y3 = 1 ∧
    Y3 ^ 2 = curvePS X3 ∧
    PowerSeries.subst X3 LA = PowerSeries.subst X1 LA + PowerSeries.subst X2 LA := by
  intro D hD0 Di X3 Y3
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  have hX3_0 : PowerSeries.constantCoeff X3 = 0 := by simp [X3, hX1, hX2]
  have hY3_0 : PowerSeries.constantCoeff Y3 = 1 := by
    simp [Y3, Di, hX1, hX2, hY1, hY2, constantCoeff_psInvOfOne]
  set Ac : PowerSeries K := PowerSeries.C AK
  have hY3_curve : Y3 ^ 2 = curvePS X3 := by
    have hpoly :
        (Y1 * Y2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) -
          X1 * X2 * (2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) - 2 * Ac * (X1 ^ 2 + X2 ^ 2))) ^ 2 =
        D ^ 4 - 2 * (X1 * Y2 + X2 * Y1) ^ 2 * D ^ 2 + Ac * (X1 * Y2 + X2 * Y1) ^ 4 := by
      have h1 : Y1 ^ 2 = 1 - 2 * X1 ^ 2 + Ac * X1 ^ 4 := hc1
      have h2 : Y2 ^ 2 = 1 - 2 * X2 ^ 2 + Ac * X2 ^ 4 := hc2
      set Ap := 1 + Ac * X1 ^ 2 * X2 ^ 2
      set B := 2 * Ap - 2 * Ac * (X1 ^ 2 + X2 ^ 2)
      have hLHS : (Y1 * Y2 * Ap - X1 * X2 * B) ^ 2 =
          (Y1 ^ 2 * Y2 ^ 2 * Ap ^ 2 + X1 ^ 2 * X2 ^ 2 * B ^ 2) - 2 * X1 * X2 * Ap * B * (Y1 * Y2) := by ring
      have hRHS : D ^ 4 - 2 * (X1 * Y2 + X2 * Y1) ^ 2 * D ^ 2 + Ac * (X1 * Y2 + X2 * Y1) ^ 4 =
          (D ^ 4 - 2 * D ^ 2 * (X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2) +
            Ac * ((X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2) ^ 2 + 4 * X1 ^ 2 * X2 ^ 2 * Y1 ^ 2 * Y2 ^ 2)) +
          (-4 * D ^ 2 * X1 * X2 + 4 * Ac * X1 * X2 * (X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2)) * (Y1 * Y2) := by ring
      rw [hLHS, hRHS, h1, h2]
      simp only [Ap, B, D]
      ring
    calc Y3 ^ 2
        = (Y1 * Y2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) -
            X1 * X2 * (2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) - 2 * Ac * (X1 ^ 2 + X2 ^ 2))) ^ 2 * Di ^ 4 := by
            simp only [Y3, Ac]; ring
      _ = (D ^ 4 - 2 * (X1 * Y2 + X2 * Y1) ^ 2 * D ^ 2 + Ac * (X1 * Y2 + X2 * Y1) ^ 4) * Di ^ 4 := by rw [hpoly]
      _ = (D * Di) ^ 4 - 2 * ((X1 * Y2 + X2 * Y1) * Di) ^ 2 * (D * Di) ^ 2 +
            Ac * ((X1 * Y2 + X2 * Y1) * Di) ^ 4 := by ring
      _ = curvePS X3 := by rw [hDDi]; simp only [curvePS, X3, Ac, one_pow, mul_one]
  have hlog : PowerSeries.subst X3 LA = PowerSeries.subst X1 LA + PowerSeries.subst X2 LA := by
    have hY1_inv : Y1 * psInvOfOne Y1 hY1 = 1 := mul_psInvOfOne Y1 hY1
    have hY2_inv : Y2 * psInvOfOne Y2 hY2 = 1 := mul_psInvOfOne Y2 hY2
    have hY3_inv : Y3 * psInvOfOne Y3 hY3_0 = 1 := mul_psInvOfOne Y3 hY3_0
    have h2inv : PowerSeries.C ((2 : K)⁻¹) * (2 : PowerSeries K) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero_K, map_one]
    have hdY : ∀ {X Y : PowerSeries K}, Y ^ 2 = curvePS X →
        Y * PowerSeries.derivative (R := K) Y =
          (-2 * X + 2 * Ac * X ^ 3) * PowerSeries.derivative (R := K) X := by
      intro X Y hc
      have hd2 : PowerSeries.derivative (R := K) (2 : PowerSeries K) = 0 := by
        rw [← map_ofNat PowerSeries.C 2, PowerSeries.derivative_C]
      have h := congrArg (PowerSeries.derivative (R := K)) hc
      simp only [curvePS, PowerSeries.derivative_pow, ps_deriv_mul, map_add, map_sub,
        PowerSeries.derivative_one, PowerSeries.derivative_C, hd2, zero_mul, zero_add, zero_sub,
        Nat.cast_ofNat] at h
      have h2 : (2 : PowerSeries K) * (Y * PowerSeries.derivative (R := K) Y) =
          (2 : PowerSeries K) * ((-2 * X + 2 * Ac * X ^ 3) * PowerSeries.derivative (R := K) X) := by
        simp only [Ac]; linear_combination h
      calc Y * PowerSeries.derivative (R := K) Y
          = PowerSeries.C ((2 : K)⁻¹) * ((2 : PowerSeries K) * (Y * PowerSeries.derivative (R := K) Y)) := by
              rw [← mul_assoc, h2inv, one_mul]
        _ = PowerSeries.C ((2 : K)⁻¹) *
              ((2 : PowerSeries K) * ((-2 * X + 2 * Ac * X ^ 3) * PowerSeries.derivative (R := K) X)) := by rw [h2]
        _ = (-2 * X + 2 * Ac * X ^ 3) * PowerSeries.derivative (R := K) X := by
              rw [← mul_assoc, h2inv, one_mul]
    have hdY1 := hdY hc1
    have hdY2 := hdY hc2
    have hdX3_eq : PowerSeries.derivative (R := K) X3 * Y1 * Y2 =
        Y3 * (PowerSeries.derivative (R := K) X1 * Y2 + PowerSeries.derivative (R := K) X2 * Y1) := by
      have hq := derivative_mul_inv (N := X1 * Y2 + X2 * Y1) hDDi
      change PowerSeries.derivative (R := K) X3 = _ at hq
      have hdD : PowerSeries.derivative (R := K) D =
          -2 * Ac * (X1 * PowerSeries.derivative (R := K) X1 * X2 ^ 2 +
            X1 ^ 2 * X2 * PowerSeries.derivative (R := K) X2) := by
        simp only [D, Ac, map_sub, PowerSeries.derivative_one, zero_sub, ps_deriv_mul,
          PowerSeries.derivative_C, zero_mul, zero_add, PowerSeries.derivative_pow, Nat.cast_ofNat]
        ring
      have hdN : PowerSeries.derivative (R := K) (X1 * Y2 + X2 * Y1) =
          PowerSeries.derivative (R := K) X1 * Y2 + X1 * PowerSeries.derivative (R := K) Y2 +
          PowerSeries.derivative (R := K) X2 * Y1 + X2 * PowerSeries.derivative (R := K) Y1 := by
        simp only [map_add, ps_deriv_mul]; ring
      rw [hq, hdN, hdD]
      simp only [Y3, Ac]
      suffices hnum :
          ((PowerSeries.derivative (R := K) X1 * Y2 + X1 * PowerSeries.derivative (R := K) Y2 +
            PowerSeries.derivative (R := K) X2 * Y1 + X2 * PowerSeries.derivative (R := K) Y1) * D -
           (X1 * Y2 + X2 * Y1) * (-2 * Ac * (X1 * PowerSeries.derivative (R := K) X1 * X2 ^ 2 +
            X1 ^ 2 * X2 * PowerSeries.derivative (R := K) X2))) * Y1 * Y2 =
          (Y1 * Y2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) -
            X1 * X2 * (2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) - 2 * Ac * (X1 ^ 2 + X2 ^ 2))) *
          (PowerSeries.derivative (R := K) X1 * Y2 + PowerSeries.derivative (R := K) X2 * Y1) by
        calc _ = (((PowerSeries.derivative (R := K) X1 * Y2 + X1 * PowerSeries.derivative (R := K) Y2 +
                  PowerSeries.derivative (R := K) X2 * Y1 + X2 * PowerSeries.derivative (R := K) Y1) * D -
                (X1 * Y2 + X2 * Y1) * (-2 * Ac * (X1 * PowerSeries.derivative (R := K) X1 * X2 ^ 2 +
                  X1 ^ 2 * X2 * PowerSeries.derivative (R := K) X2))) * Y1 * Y2) * Di ^ 2 := by ring
          _ = _ := by rw [hnum]; ring
      calc ((PowerSeries.derivative (R := K) X1 * Y2 + X1 * PowerSeries.derivative (R := K) Y2 +
              PowerSeries.derivative (R := K) X2 * Y1 + X2 * PowerSeries.derivative (R := K) Y1) * D -
            (X1 * Y2 + X2 * Y1) * (-2 * Ac * (X1 * PowerSeries.derivative (R := K) X1 * X2 ^ 2 +
              X1 ^ 2 * X2 * PowerSeries.derivative (R := K) X2))) * Y1 * Y2
          = PowerSeries.derivative (R := K) X1 * Y1 * Y2 ^ 2 * D +
            X1 * Y1 * (Y2 * PowerSeries.derivative (R := K) Y2) * D +
            PowerSeries.derivative (R := K) X2 * Y1 ^ 2 * Y2 * D +
            X2 * Y2 * (Y1 * PowerSeries.derivative (R := K) Y1) * D +
            2 * Ac * (X1 * Y2 ^ 2 * Y1 + X2 * Y1 ^ 2 * Y2) *
              (X1 * PowerSeries.derivative (R := K) X1 * X2 ^ 2 +
                X1 ^ 2 * X2 * PowerSeries.derivative (R := K) X2) := by ring
        _ = PowerSeries.derivative (R := K) X1 * Y1 * (1 - 2 * X2 ^ 2 + Ac * X2 ^ 4) * D +
            X1 * Y1 * ((-2 * X2 + 2 * Ac * X2 ^ 3) * PowerSeries.derivative (R := K) X2) * D +
            PowerSeries.derivative (R := K) X2 * (1 - 2 * X1 ^ 2 + Ac * X1 ^ 4) * Y2 * D +
            X2 * Y2 * ((-2 * X1 + 2 * Ac * X1 ^ 3) * PowerSeries.derivative (R := K) X1) * D +
            2 * Ac * (X1 * (1 - 2 * X2 ^ 2 + Ac * X2 ^ 4) * Y1 +
              X2 * (1 - 2 * X1 ^ 2 + Ac * X1 ^ 4) * Y2) *
              (X1 * PowerSeries.derivative (R := K) X1 * X2 ^ 2 +
                X1 ^ 2 * X2 * PowerSeries.derivative (R := K) X2) := by
              rw [hdY1, hdY2, hc1, hc2]; simp only [curvePS, Ac]
        _ = (Y1 * Y2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) -
              X1 * X2 * (2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) - 2 * Ac * (X1 ^ 2 + X2 ^ 2))) *
            (PowerSeries.derivative (R := K) X1 * Y2 + PowerSeries.derivative (R := K) X2 * Y1) := by
            have hR : (Y1 * Y2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) -
                X1 * X2 * (2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) - 2 * Ac * (X1 ^ 2 + X2 ^ 2))) *
                (PowerSeries.derivative (R := K) X1 * Y2 + PowerSeries.derivative (R := K) X2 * Y1) =
                (Y2 ^ 2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) * PowerSeries.derivative (R := K) X1 -
                  X1 * X2 * (2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) - 2 * Ac * (X1 ^ 2 + X2 ^ 2)) *
                    PowerSeries.derivative (R := K) X2) * Y1 +
                (Y1 ^ 2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) * PowerSeries.derivative (R := K) X2 -
                  X1 * X2 * (2 * (1 + Ac * X1 ^ 2 * X2 ^ 2) - 2 * Ac * (X1 ^ 2 + X2 ^ 2)) *
                    PowerSeries.derivative (R := K) X1) * Y2 := by ring
            rw [hR, hc1, hc2]
            simp only [curvePS, D, Ac]; ring
    have hprod0 : PowerSeries.derivative (R := K) (PowerSeries.subst X3 LA -
        (PowerSeries.subst X1 LA + PowerSeries.subst X2 LA)) * (Y1 * Y2 * Y3) = 0 := by
      have hd1 := derivative_subst_LA_mul hX1 hY1 hc1
      have hd2 := derivative_subst_LA_mul hX2 hY2 hc2
      have hd3 := derivative_subst_LA_mul hX3_0 hY3_0 hY3_curve
      rw [map_sub, map_add, sub_mul, add_mul]
      calc _ = (PowerSeries.derivative (R := K) (PowerSeries.subst X3 LA) * Y3) * Y1 * Y2 -
            ((PowerSeries.derivative (R := K) (PowerSeries.subst X1 LA) * Y1) * Y2 * Y3 +
             (PowerSeries.derivative (R := K) (PowerSeries.subst X2 LA) * Y2) * Y1 * Y3) := by ring
        _ = PowerSeries.derivative (R := K) X3 * Y1 * Y2 -
            (PowerSeries.derivative (R := K) X1 * Y2 * Y3 + PowerSeries.derivative (R := K) X2 * Y1 * Y3) := by
              rw [hd3, hd1, hd2]
        _ = 0 := by linear_combination hdX3_eq
    have hd0 : PowerSeries.derivative (R := K) (PowerSeries.subst X3 LA -
        (PowerSeries.subst X1 LA + PowerSeries.subst X2 LA)) = 0 := by
      set E := PowerSeries.derivative (R := K) (PowerSeries.subst X3 LA -
        (PowerSeries.subst X1 LA + PowerSeries.subst X2 LA))
      calc E = E * ((Y1 * psInvOfOne Y1 hY1) * (Y2 * psInvOfOne Y2 hY2) * (Y3 * psInvOfOne Y3 hY3_0)) := by
              rw [hY1_inv, hY2_inv, hY3_inv]; ring
        _ = (E * (Y1 * Y2 * Y3)) * (psInvOfOne Y1 hY1 * psInvOfOne Y2 hY2 * psInvOfOne Y3 hY3_0) := by ring
        _ = 0 := by rw [hprod0, zero_mul]
    have hconst := powerSeries_eq_C_of_deriv_eq_zero hd0
    have hc0 : PowerSeries.constantCoeff (PowerSeries.subst X3 LA -
        (PowerSeries.subst X1 LA + PowerSeries.subst X2 LA)) = 0 := by
      rw [map_sub, map_add, ps_constantCoeff_subst_zero hX3_0, ps_constantCoeff_subst_zero hX1,
        ps_constantCoeff_subst_zero hX2, constantCoeff_LA]
      simp
    rw [hc0, map_zero] at hconst
    exact sub_eq_zero.mp hconst
  exact ⟨hX3_0, hY3_0, hY3_curve, hlog⟩

/-! ### Part 3: `MatchesPS` and Exact Rational-Function Height `rfHeight` -/

/-- Rational function $r \in K(X)$ matches formal power series $f \in K[[X]]$. -/
def MatchesPS (r : RatFunc K) (f : PowerSeries K) : Prop :=
  ∃ (N D : Polynomial K), D.eval 0 ≠ 0 ∧
    r = algebraMap (Polynomial K) (RatFunc K) N / algebraMap (Polynomial K) (RatFunc K) D ∧
    (D : PowerSeries K) * f = (N : PowerSeries K)

lemma MatchesPS_poly (P : Polynomial K) :
    MatchesPS (algebraMap (Polynomial K) (RatFunc K) P) (P : PowerSeries K) :=
  ⟨P, 1, by simp, by simp, by simp⟩

lemma MatchesPS_zero : MatchesPS 0 0 := by
  simpa using MatchesPS_poly 0

lemma MatchesPS_one : MatchesPS 1 1 := by
  simpa using MatchesPS_poly 1

lemma MatchesPS_C (c : K) :
    MatchesPS (algebraMap (Polynomial K) (RatFunc K) (C c)) (PowerSeries.C c) := by
  simpa [Polynomial.coe_C] using MatchesPS_poly (C c)

lemma MatchesPS_X :
    MatchesPS (algebraMap (Polynomial K) (RatFunc K) X) PowerSeries.X := by
  simpa [Polynomial.coe_X] using MatchesPS_poly X

lemma MatchesPS_neg {r : RatFunc K} {f : PowerSeries K} (h : MatchesPS r f) :
    MatchesPS (-r) (-f) := by
  rcases h with ⟨N, D, hD0, hr, hDf⟩
  refine ⟨-N, D, hD0, ?_, ?_⟩
  · rw [hr, map_neg, ← neg_div]
  · simp [hDf]

lemma MatchesPS_add {r1 r2 : RatFunc K} {f1 f2 : PowerSeries K}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) :
    MatchesPS (r1 + r2) (f1 + f2) := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hDf1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hDf2⟩
  refine ⟨N1 * D2 + N2 * D1, D1 * D2, by simp [hD1, hD2], ?_, ?_⟩
  · have ha1 : algebraMap (Polynomial K) (RatFunc K) D1 ≠ 0 := by
      intro h0; exact hD1 (by rw [RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)]; simp)
    have ha2 : algebraMap (Polynomial K) (RatFunc K) D2 ≠ 0 := by
      intro h0; exact hD2 (by rw [RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)]; simp)
    rw [hr1, hr2]; simp only [map_add, map_mul]; field_simp [ha1, ha2]
  · simp only [Polynomial.coe_mul, Polynomial.coe_add]
    calc (D1 : PowerSeries K) * (D2 : PowerSeries K) * (f1 + f2)
        = ((D1 : PowerSeries K) * f1) * (D2 : PowerSeries K) +
          ((D2 : PowerSeries K) * f2) * (D1 : PowerSeries K) := by ring
      _ = (N1 : PowerSeries K) * (D2 : PowerSeries K) + (N2 : PowerSeries K) * (D1 : PowerSeries K) := by
          rw [hDf1, hDf2]

lemma MatchesPS_sub {r1 r2 : RatFunc K} {f1 f2 : PowerSeries K}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) :
    MatchesPS (r1 - r2) (f1 - f2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact MatchesPS_add h1 (MatchesPS_neg h2)

lemma MatchesPS_mul {r1 r2 : RatFunc K} {f1 f2 : PowerSeries K}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) :
    MatchesPS (r1 * r2) (f1 * f2) := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hDf1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hDf2⟩
  refine ⟨N1 * N2, D1 * D2, by simp [hD1, hD2], ?_, ?_⟩
  · rw [hr1, hr2]; simp only [map_mul]; ring
  · simp only [Polynomial.coe_mul]
    calc (D1 : PowerSeries K) * (D2 : PowerSeries K) * (f1 * f2)
        = ((D1 : PowerSeries K) * f1) * ((D2 : PowerSeries K) * f2) := by ring
      _ = (N1 : PowerSeries K) * (N2 : PowerSeries K) := by rw [hDf1, hDf2]

lemma MatchesPS_pow {r : RatFunc K} {f : PowerSeries K} (h : MatchesPS r f) (n : ℕ) :
    MatchesPS (r ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using MatchesPS_one
  | succ n ih => rw [pow_succ, pow_succ]; exact MatchesPS_mul ih h

lemma MatchesPS_inv {r : RatFunc K} {f fi : PowerSeries K}
    (h : MatchesPS r f) (hinv : f * fi = 1) : MatchesPS r⁻¹ fi := by
  rcases h with ⟨N, D, hD0, hr, hDf⟩
  have hN0 : N.eval 0 ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff hDf
    rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, h0] at hc
    have hfi := congrArg PowerSeries.constantCoeff hinv
    rw [map_mul, map_one] at hfi
    have hf0 : PowerSeries.constantCoeff f ≠ 0 := left_ne_zero_of_mul_eq_one hfi
    exact (mul_ne_zero hD0 hf0) hc
  refine ⟨D, N, hN0, ?_, ?_⟩
  · rw [hr, inv_div]
  · calc (N : PowerSeries K) * fi = ((D : PowerSeries K) * f) * fi := by rw [hDf]
      _ = (D : PowerSeries K) * (f * fi) := by ring
      _ = (D : PowerSeries K) := by rw [hinv, mul_one]

lemma MatchesPS_unique_rat {r1 r2 : RatFunc K} {f : PowerSeries K}
    (h1 : MatchesPS r1 f) (h2 : MatchesPS r2 f) : r1 = r2 := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hDf1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hDf2⟩
  have hpoly_ps : ((N1 * D2 : Polynomial K) : PowerSeries K) = ((N2 * D1 : Polynomial K) : PowerSeries K) := by
    simp only [Polynomial.coe_mul]
    calc (N1 : PowerSeries K) * (D2 : PowerSeries K)
        = ((D1 : PowerSeries K) * f) * (D2 : PowerSeries K) := by rw [hDf1]
      _ = ((D2 : PowerSeries K) * f) * (D1 : PowerSeries K) := by ring
      _ = (N2 : PowerSeries K) * (D1 : PowerSeries K) := by rw [hDf2]
  have hpoly : N1 * D2 = N2 * D1 := by
    apply Polynomial.ext; intro n
    have := congrArg (PowerSeries.coeff n) hpoly_ps
    simpa only [Polynomial.coeff_coe] using this
  have ha1 : algebraMap (Polynomial K) (RatFunc K) D1 ≠ 0 := by
    intro h0; exact hD1 (by rw [RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)]; simp)
  have ha2 : algebraMap (Polynomial K) (RatFunc K) D2 ≠ 0 := by
    intro h0; exact hD2 (by rw [RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)]; simp)
  rw [hr1, hr2, div_eq_div_iff ha1 ha2]
  simpa only [map_mul] using congrArg (algebraMap (Polynomial K) (RatFunc K)) hpoly

lemma MatchesPS_unique_ps {r : RatFunc K} {f1 f2 : PowerSeries K}
    (h1 : MatchesPS r f1) (h2 : MatchesPS r f2) : f1 = f2 := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hDf1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hDf2⟩
  have ha1 : algebraMap (Polynomial K) (RatFunc K) D1 ≠ 0 := by
    intro h0; exact hD1 (by rw [RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)]; simp)
  have ha2 : algebraMap (Polynomial K) (RatFunc K) D2 ≠ 0 := by
    intro h0; exact hD2 (by rw [RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)]; simp)
  have hpoly : N1 * D2 = N2 * D1 := by
    apply RatFunc.algebraMap_injective K
    rw [hr1] at hr2
    rw [div_eq_div_iff ha1 ha2] at hr2
    simpa only [map_mul] using hr2
  have hD_prod : ((D1 * D2 : Polynomial K) : PowerSeries K) * (f1 - f2) = 0 := by
    simp only [Polynomial.coe_mul]
    calc (D1 : PowerSeries K) * (D2 : PowerSeries K) * (f1 - f2)
        = ((D1 : PowerSeries K) * f1) * (D2 : PowerSeries K) -
          ((D2 : PowerSeries K) * f2) * (D1 : PowerSeries K) := by ring
      _ = ((N1 * D2 : Polynomial K) : PowerSeries K) -
          ((N2 * D1 : Polynomial K) : PowerSeries K) := by
            rw [hDf1, hDf2]; simp only [Polynomial.coe_mul]
      _ = 0 := by rw [hpoly, sub_self]
  have hunit : IsUnit ((D1 * D2 : Polynomial K) : PowerSeries K) :=
    (PowerSeries.isUnit_iff_constantCoeff).mpr (by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hD1 hD2))
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hD_prod)

lemma MatchesPS_num_denom {r : RatFunc K} {f : PowerSeries K} (h : MatchesPS r f) :
    r.denom.eval 0 ≠ 0 ∧ (r.denom : PowerSeries K) * f = (r.num : PowerSeries K) := by
  rcases h with ⟨N, D, hD0, hr, hDf⟩
  have hD_ne : D ≠ 0 := fun h0 => hD0 (by rw [h0]; simp)
  have hcross : r.num * D = N * r.denom := by
    apply RatFunc.algebraMap_injective K
    have hr' : r = algebraMap (Polynomial K) (RatFunc K) r.num /
        algebraMap (Polynomial K) (RatFunc K) r.denom := (RatFunc.num_div_denom r).symm
    rw [hr'] at hr
    have haD : algebraMap (Polynomial K) (RatFunc K) D ≠ 0 := by
      intro h0; exact hD_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
    have had : algebraMap (Polynomial K) (RatFunc K) r.denom ≠ 0 := by
      intro h0; exact r.denom_ne_zero (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
    rw [div_eq_div_iff had haD] at hr
    simpa only [map_mul] using hr
  have hdvd : r.denom ∣ D := by
    have : r.denom ∣ r.num * D := ⟨N, by rw [hcross, mul_comm]⟩
    exact r.isCoprime_num_denom.symm.dvd_of_dvd_mul_left this
  obtain ⟨Q, hQ⟩ := hdvd
  have hrd0 : r.denom.eval 0 ≠ 0 := by
    intro h0; apply hD0; rw [hQ, Polynomial.eval_mul, h0, zero_mul]
  have hmul : (D : PowerSeries K) * ((r.denom : PowerSeries K) * f - (r.num : PowerSeries K)) = 0 := by
    calc (D : PowerSeries K) * ((r.denom : PowerSeries K) * f - (r.num : PowerSeries K))
        = (r.denom : PowerSeries K) * ((D : PowerSeries K) * f) -
            ((r.num * D : Polynomial K) : PowerSeries K) := by
              simp only [Polynomial.coe_mul]; ring
      _ = ((N * r.denom : Polynomial K) : PowerSeries K) -
            ((r.num * D : Polynomial K) : PowerSeries K) := by
              rw [hDf]; simp only [Polynomial.coe_mul]; ring
      _ = 0 := by rw [hcross, sub_self]
  have hunit : IsUnit (D : PowerSeries K) :=
    (PowerSeries.isUnit_iff_constantCoeff).mpr (by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
      exact isUnit_iff_ne_zero.mpr hD0)
  exact ⟨hrd0, sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hmul)⟩

/-- Height of a rational function $f = N/D \in K(X)$ (coprime) is $\max(\deg N, \deg D)$. -/
noncomputable def rfHeight {F : Type*} [Field F] (f : RatFunc F) : ℕ :=
  max f.num.natDegree f.denom.natDegree

/-- Exact polynomial height formula: if $s_1 + s_2 = S_0 / D_0$ and $s_1 s_2 = P_0 / D_0$ with
$D_0 \neq 0$ and no irreducible dividing all three of $D_0, S_0, P_0$, then
$H(s_1) + H(s_2) = \max(\deg D_0, \deg S_0, \deg P_0)$. -/
lemma rfHeight_add_rfHeight_of_sum_mul {F : Type*} [Field F]
    (s1 s2 : RatFunc F) (D0 S0 P0 : Polynomial F) (hD0 : D0 ≠ 0)
    (hsum : s1 + s2 = algebraMap (Polynomial F) (RatFunc F) S0 /
      algebraMap (Polynomial F) (RatFunc F) D0)
    (hmul : s1 * s2 = algebraMap (Polynomial F) (RatFunc F) P0 /
      algebraMap (Polynomial F) (RatFunc F) D0)
    (hcop : ∀ q : Polynomial F, Irreducible q → q ∣ D0 → q ∣ S0 → q ∣ P0 → False) :
    rfHeight s1 + rfHeight s2 = max (max D0.natDegree S0.natDegree) P0.natDegree := by
  classical
  set n1 := s1.num
  set d1 := s1.denom
  set n2 := s2.num
  set d2 := s2.denom
  have hd1 : d1 ≠ 0 := s1.denom_ne_zero
  have hd2 : d2 ≠ 0 := s2.denom_ne_zero
  have hc1 : IsCoprime n1 d1 := s1.isCoprime_num_denom
  have hc2 : IsCoprime n2 d2 := s2.isCoprime_num_denom
  set E := d1 * d2
  set SE := n1 * d2 + n2 * d1
  set PE := n1 * n2
  have hE : E ≠ 0 := mul_ne_zero hd1 hd2
  have hcopE : ∀ q : Polynomial F, Irreducible q → q ∣ E → q ∣ SE → q ∣ PE → False := by
    intro q hq hqE hqSE hqPE
    have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
    have hq_both : q ∣ d1 ∧ q ∣ d2 := by
      rcases hqp.dvd_or_dvd hqE with h1 | h2
      · refine ⟨h1, ?_⟩
        have hq_nd : q ∣ n1 * d2 := by
          rw [show n1 * d2 = SE - n2 * d1 by simp [SE]]
          exact dvd_sub hqSE (dvd_mul_of_dvd_right h1 n2)
        rcases hqp.dvd_or_dvd hq_nd with hqn1 | hqd2
        · exact absurd (hc1.isUnit_of_dvd' hqn1 h1) hq.not_isUnit
        · exact hqd2
      · refine ⟨?_, h2⟩
        have hq_nd : q ∣ n2 * d1 := by
          rw [show n2 * d1 = SE - n1 * d2 by simp [SE]]
          exact dvd_sub hqSE (dvd_mul_of_dvd_right h2 n1)
        rcases hqp.dvd_or_dvd hq_nd with hqn2 | hqd1
        · exact absurd (hc2.isUnit_of_dvd' hqn2 h2) hq.not_isUnit
        · exact hqd1
    rcases hqp.dvd_or_dvd hqPE with hqn1 | hqn2
    · exact absurd (hc1.isUnit_of_dvd' hqn1 hq_both.1) hq.not_isUnit
    · exact absurd (hc2.isUnit_of_dvd' hqn2 hq_both.2) hq.not_isUnit
  have halg_inj : Function.Injective (algebraMap (Polynomial F) (RatFunc F)) :=
    RatFunc.algebraMap_injective F
  have hE_alg : algebraMap (Polynomial F) (RatFunc F) E ≠ 0 := fun h0 =>
    hE (halg_inj (h0.trans (map_zero _).symm))
  have hD0_alg : algebraMap (Polynomial F) (RatFunc F) D0 ≠ 0 := fun h0 =>
    hD0 (halg_inj (h0.trans (map_zero _).symm))
  have hd1_alg : algebraMap (Polynomial F) (RatFunc F) d1 ≠ 0 := fun h0 =>
    hd1 (halg_inj (h0.trans (map_zero _).symm))
  have hd2_alg : algebraMap (Polynomial F) (RatFunc F) d2 ≠ 0 := fun h0 =>
    hd2 (halg_inj (h0.trans (map_zero _).symm))
  have hsum_poly : SE * D0 = S0 * E := by
    apply halg_inj
    have hs1 : s1 = algebraMap (Polynomial F) (RatFunc F) n1 / algebraMap (Polynomial F) (RatFunc F) d1 :=
      (RatFunc.num_div_denom s1).symm
    have hs2 : s2 = algebraMap (Polynomial F) (RatFunc F) n2 / algebraMap (Polynomial F) (RatFunc F) d2 :=
      (RatFunc.num_div_denom s2).symm
    rw [hs1, hs2] at hsum
    have hSE : algebraMap (Polynomial F) (RatFunc F) n1 / algebraMap (Polynomial F) (RatFunc F) d1 +
        algebraMap (Polynomial F) (RatFunc F) n2 / algebraMap (Polynomial F) (RatFunc F) d2 =
        algebraMap (Polynomial F) (RatFunc F) SE / algebraMap (Polynomial F) (RatFunc F) E := by
      simp only [SE, E, map_add, map_mul]; field_simp [hd1_alg, hd2_alg]
    rw [hSE, div_eq_div_iff hE_alg hD0_alg] at hsum
    simpa only [map_mul] using hsum
  have hmul_poly : PE * D0 = P0 * E := by
    apply halg_inj
    have hs1 : s1 = algebraMap (Polynomial F) (RatFunc F) n1 / algebraMap (Polynomial F) (RatFunc F) d1 :=
      (RatFunc.num_div_denom s1).symm
    have hs2 : s2 = algebraMap (Polynomial F) (RatFunc F) n2 / algebraMap (Polynomial F) (RatFunc F) d2 :=
      (RatFunc.num_div_denom s2).symm
    rw [hs1, hs2] at hmul
    have hPE : (algebraMap (Polynomial F) (RatFunc F) n1 / algebraMap (Polynomial F) (RatFunc F) d1) *
        (algebraMap (Polynomial F) (RatFunc F) n2 / algebraMap (Polynomial F) (RatFunc F) d2) =
        algebraMap (Polynomial F) (RatFunc F) PE / algebraMap (Polynomial F) (RatFunc F) E := by
      simp only [PE, E, map_mul]; field_simp [hd1_alg, hd2_alg]
    rw [hPE, div_eq_div_iff hE_alg hD0_alg] at hmul
    simpa only [map_mul] using hmul
  set g := EuclideanDomain.gcd D0 E
  have hg_ne : g ≠ 0 := fun h0 => hD0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨D0', hD0'⟩ := EuclideanDomain.gcd_dvd_left D0 E
  obtain ⟨E', hE'⟩ := EuclideanDomain.gcd_dvd_right D0 E
  have hD0'_ne : D0' ≠ 0 := by rintro rfl; simp at hD0'; exact hD0 hD0'
  have hE'_ne : E' ≠ 0 := by rintro rfl; simp at hE'; exact hE hE'
  have hcop' : IsCoprime D0' E' := by
    refine ⟨EuclideanDomain.gcdA D0 E, EuclideanDomain.gcdB D0 E, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA D0 E * D0' + EuclideanDomain.gcdB D0 E * E')
        = (g * D0') * EuclideanDomain.gcdA D0 E + (g * E') * EuclideanDomain.gcdB D0 E := by ring
      _ = D0 * EuclideanDomain.gcdA D0 E + E * EuclideanDomain.gcdB D0 E := by rw [← hD0', ← hE']
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab D0 E).symm
      _ = g * 1 := (mul_one g).symm
  have hS_cancel : SE * D0' = S0 * E' := by
    apply mul_left_cancel₀ hg_ne
    calc g * (SE * D0') = SE * (g * D0') := by ring
      _ = SE * D0 := by rw [← hD0']
      _ = S0 * E := hsum_poly
      _ = S0 * (g * E') := by rw [hE']
      _ = g * (S0 * E') := by ring
  have hP_cancel : PE * D0' = P0 * E' := by
    apply mul_left_cancel₀ hg_ne
    calc g * (PE * D0') = PE * (g * D0') := by ring
      _ = PE * D0 := by rw [← hD0']
      _ = P0 * E := hmul_poly
      _ = P0 * (g * E') := by rw [hE']
      _ = g * (P0 * E') := by ring
  have hD0'_unit : IsUnit D0' := by
    by_contra hnu
    obtain ⟨q, hq, hqD0'⟩ := WfDvdMonoid.exists_irreducible_factor hnu hD0'_ne
    have hqD0 : q ∣ D0 := hqD0'.trans ⟨g, by rw [hD0', mul_comm]⟩
    have hqS0 : q ∣ S0 := hqD0'.trans (hcop'.dvd_of_dvd_mul_right ⟨SE, by rw [← hS_cancel, mul_comm]⟩)
    have hqP0 : q ∣ P0 := hqD0'.trans (hcop'.dvd_of_dvd_mul_right ⟨PE, by rw [← hP_cancel, mul_comm]⟩)
    exact hcop q hq hqD0 hqS0 hqP0
  have hE'_unit : IsUnit E' := by
    by_contra hnu
    obtain ⟨q, hq, hqE'⟩ := WfDvdMonoid.exists_irreducible_factor hnu hE'_ne
    have hqE : q ∣ E := hqE'.trans ⟨g, by rw [hE', mul_comm]⟩
    have hqSE : q ∣ SE := hqE'.trans (hcop'.symm.dvd_of_dvd_mul_right ⟨S0, by rw [hS_cancel, mul_comm]⟩)
    have hqPE : q ∣ PE := hqE'.trans (hcop'.symm.dvd_of_dvd_mul_right ⟨P0, by rw [hP_cancel, mul_comm]⟩)
    exact hcopE q hq hqE hqSE hqPE
  have hdeg_unit : ∀ (u : Polynomial F), IsUnit u → ∀ (A : Polynomial F), (A * u).natDegree = A.natDegree := by
    intro u hu A
    obtain ⟨c, hc_unit, rfl⟩ := Polynomial.isUnit_iff.mp hu
    by_cases hA : A = 0
    · simp [hA]
    · rw [Polynomial.natDegree_mul hA (Polynomial.C_ne_zero.mpr hc_unit.ne_zero),
        Polynomial.natDegree_C, add_zero]
  have hdegD : D0.natDegree = E.natDegree := by
    calc D0.natDegree = (g * D0').natDegree := congrArg Polynomial.natDegree hD0'
      _ = g.natDegree := hdeg_unit D0' hD0'_unit g
      _ = (g * E').natDegree := (hdeg_unit E' hE'_unit g).symm
      _ = E.natDegree := (congrArg Polynomial.natDegree hE').symm
  have hdegS : S0.natDegree = SE.natDegree := by
    have h1 := congrArg Polynomial.natDegree hS_cancel
    rw [hdeg_unit D0' hD0'_unit SE, hdeg_unit E' hE'_unit S0] at h1; exact h1.symm
  have hdegP : P0.natDegree = PE.natDegree := by
    have h1 := congrArg Polynomial.natDegree hP_cancel
    rw [hdeg_unit D0' hD0'_unit PE, hdeg_unit E' hE'_unit P0] at h1; exact h1.symm
  rw [hdegD, hdegS, hdegP]
  unfold rfHeight
  change max n1.natDegree d1.natDegree + max n2.natDegree d2.natDegree =
    max (max E.natDegree SE.natDegree) PE.natDegree
  have hdeg_E : E.natDegree = d1.natDegree + d2.natDegree := Polynomial.natDegree_mul hd1 hd2
  have hdeg_PE_le : PE.natDegree ≤ n1.natDegree + n2.natDegree := Polynomial.natDegree_mul_le
  have hdeg_SE_le : SE.natDegree ≤ max (n1.natDegree + d2.natDegree) (n2.natDegree + d1.natDegree) :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le_max Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
  apply le_antisymm
  · by_cases h1 : n1.natDegree ≤ d1.natDegree
    · by_cases h2 : n2.natDegree ≤ d2.natDegree
      · rw [max_eq_right h1, max_eq_right h2, ← hdeg_E]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      · push Not at h2
        have hn2_ne : n2 ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
        rw [max_eq_right h1, max_eq_left (le_of_lt h2)]
        have hlt : (n1 * d2).natDegree < (n2 * d1).natDegree := by
          rw [Polynomial.natDegree_mul hn2_ne hd1]
          exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        have hSE_eq : SE.natDegree = n2.natDegree + d1.natDegree := by
          rw [show SE = n1 * d2 + n2 * d1 from rfl, add_comm,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_mul hn2_ne hd1]
        have : d1.natDegree + n2.natDegree = SE.natDegree := by omega
        rw [this]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · push Not at h1
      have hn1_ne : n1 ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
      by_cases h2 : n2.natDegree ≤ d2.natDegree
      · rw [max_eq_left (le_of_lt h1), max_eq_right h2]
        have hlt : (n2 * d1).natDegree < (n1 * d2).natDegree := by
          rw [Polynomial.natDegree_mul hn1_ne hd2]
          exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        have hSE_eq : SE.natDegree = n1.natDegree + d2.natDegree := by
          rw [show SE = n1 * d2 + n2 * d1 from rfl,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_mul hn1_ne hd2]
        rw [← hSE_eq]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · push Not at h2
        have hn2_ne : n2 ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
        rw [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h2), ← Polynomial.natDegree_mul hn1_ne hn2_ne]
        exact le_max_right _ _
  · omega

lemma rfHeight_div_of_isCoprime {N D : Polynomial K} (hD : D ≠ 0) (hcop : IsCoprime N D) :
    rfHeight (algebraMap (Polynomial K) (RatFunc K) N /
      algebraMap (Polynomial K) (RatFunc K) D) = max N.natDegree D.natDegree := by
  set r := algebraMap (Polynomial K) (RatFunc K) N / algebraMap (Polynomial K) (RatFunc K) D
  have hsum : r + 0 = algebraMap (Polynomial K) (RatFunc K) N /
      algebraMap (Polynomial K) (RatFunc K) D := by simp [r]
  have hmul : r * 0 = algebraMap (Polynomial K) (RatFunc K) 0 /
      algebraMap (Polynomial K) (RatFunc K) D := by simp
  have h0 : rfHeight (0 : RatFunc K) = 0 := by simp [rfHeight]
  have hcop3 : ∀ q : Polynomial K, Irreducible q → q ∣ D → q ∣ N → q ∣ 0 → False := fun q hq hqD hqN _ =>
    hq.not_isUnit (hcop.isUnit_of_dvd' hqN hqD)
  have h := rfHeight_add_rfHeight_of_sum_mul r 0 D N 0 hD hsum hmul hcop3
  simp only [h0, add_zero, Polynomial.natDegree_zero] at h
  omega

/-- Generic quadratic-form recovery from parallelogram law and 4 base values. -/
lemma quadratic_form_of_parallelogram (H : ℤ → ℤ → ℕ) (cA cB cC : ℤ)
    (hneg : ∀ a b, H (-a) (-b) = H a b)
    (hpar : ∀ a1 b1 a2 b2, H (a1 + a2) (b1 + b2) + H (a1 - a2) (b1 - b2) = 2 * H a1 b1 + 2 * H a2 b2)
    (h00 : (H 0 0 : ℤ) = 0)
    (h10 : (H 1 0 : ℤ) = cA)
    (h01 : (H 0 1 : ℤ) = cC)
    (h11 : (H 1 1 : ℤ) = cA + cB + cC) :
    ∀ a b : ℤ, (H a b : ℤ) = cA * a ^ 2 + cB * a * b + cC * b ^ 2 := by
  have hparZ : ∀ a1 b1 a2 b2 : ℤ,
      (H (a1 + a2) (b1 + b2) : ℤ) + (H (a1 - a2) (b1 - b2) : ℤ) =
        2 * (H a1 b1 : ℤ) + 2 * (H a2 b2 : ℤ) := fun a1 b1 a2 b2 => by
    exact_mod_cast hpar a1 b1 a2 b2
  have hnegZ : ∀ a b : ℤ, (H (-a) (-b) : ℤ) = (H a b : ℤ) := fun a b => by
    exact_mod_cast hneg a b
  -- Step 1: H(0, b) = cC * b^2 for all b : ℤ
  have h0b : ∀ b : ℤ, (H 0 b : ℤ) = cC * b ^ 2 := by
    have h0n : ∀ n : ℕ, (H 0 (n : ℤ) : ℤ) = cC * (n : ℤ) ^ 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | k
        · simpa using h00
        · simpa using h01
        · have hp := hparZ 0 (k + 1 : ℕ) 0 1
          have h1 := ih (k + 1) (by omega)
          have h2 := ih k (by omega)
          have he1 : (0 : ℤ) + 0 = 0 := rfl
          have he2 : (0 : ℤ) - 0 = 0 := rfl
          have he3 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          have he4 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
          rw [he1, he2, he3, he4, h1, h2, h01] at hp
          push_cast at hp ⊢; linarith
    intro b
    cases b with
    | ofNat n => exact h0n n
    | negSucc n =>
      have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [this, show (0 : ℤ) = -0 by rfl, hnegZ 0 (n + 1 : ℕ), h0n (n + 1)]; ring
  -- Step 2: H(1, b) = cA + cB * b + cC * b^2 for all b : ℤ
  have h1m1 : (H 1 (-1) : ℤ) = cA - cB + cC := by
    have hp := hparZ 1 0 0 1
    simp only [add_zero, zero_add, sub_zero, zero_sub] at hp
    rw [h11, h10, h01] at hp; linarith
  have h1b : ∀ b : ℤ, (H 1 b : ℤ) = cA + cB * b + cC * b ^ 2 := by
    have h1n : ∀ n : ℕ, (H 1 (n : ℤ) : ℤ) = cA + cB * (n : ℤ) + cC * (n : ℤ) ^ 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | k
        · simpa using h10
        · simpa using h11
        · have hp := hparZ 1 (k + 1 : ℕ) 0 1
          have h1 := ih (k + 1) (by omega)
          have h2 := ih k (by omega)
          have he1 : (1 : ℤ) + 0 = 1 := rfl
          have he2 : (1 : ℤ) - 0 = 1 := rfl
          have he3 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          have he4 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
          rw [he1, he2, he3, he4, h1, h2, h01] at hp
          push_cast at hp ⊢; linarith
    have h1neg : ∀ n : ℕ, (H 1 (-(n : ℤ)) : ℤ) = cA - cB * (n : ℤ) + cC * (n : ℤ) ^ 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | k
        · simpa using h10
        · simpa using h1m1
        · have hp := hparZ 1 (-((k + 1 : ℕ) : ℤ)) 0 1
          have h1 := ih (k + 1) (by omega)
          have h2 := ih k (by omega)
          have he1 : (1 : ℤ) + 0 = 1 := rfl
          have he2 : (1 : ℤ) - 0 = 1 := rfl
          have he3 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
          have he4 : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [he1, he2, he3, he4, h1, h2, h01] at hp
          push_cast at hp ⊢; linarith
    intro b
    cases b with
    | ofNat n => exact h1n n
    | negSucc n =>
      have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [this, h1neg (n + 1)]; ring
  -- Step 3: H(a, b) by induction on |a| for fixed b!
  intro a b
  have hpos : ∀ (n : ℕ) (b : ℤ), (H (n : ℤ) b : ℤ) = cA * (n : ℤ) ^ 2 + cB * (n : ℤ) * b + cC * b ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b
      rcases n with _ | _ | k
      · simpa using h0b b
      · simpa using h1b b
      · have hp := hparZ (k + 1 : ℕ) b 1 0
        have h1 := ih (k + 1) (by omega) b
        have h2 := ih k (by omega) b
        have he1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
        have he2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
        rw [add_zero, sub_zero, he1, he2, h1, h2, h10] at hp
        push_cast at hp ⊢; linarith
  cases a with
  | ofNat n => exact hpos n b
  | negSucc n =>
    have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [this, show b = -(-b) by ring, hnegZ (n + 1 : ℕ) (-b), hpos (n + 1) (-b)]; ring

/-! ### Part 4: Parameterized Source Curve `SrcCurve`, `QuadF C`, `Pt C`, and Parallelogram Law -/

/-- A quartic source curve $y^2 = F_{\text{poly}}(z)$ over $K$ with an even, $\mathcal{O}_K[1/2]$-integral
formal square root series `yPS`. -/
structure SrcCurve where
  Fpoly : Polynomial K
  yPS : PowerSeries K
  hF_not_sq : ∀ r : RatFunc K, r ^ 2 ≠ algebraMap (Polynomial K) (RatFunc K) Fpoly
  hy0 : PowerSeries.constantCoeff yPS = 1
  hy_sq : yPS ^ 2 = (Fpoly : PowerSeries K)
  hy_even : isEvenPS yPS
  hy_half : isHalfOKPS yPS

noncomputable def srcA : SrcCurve where
  Fpoly := Q_A_poly
  yPS := yA_PS
  hF_not_sq := Q_A_not_square
  hy0 := constantCoeff_yA_PS
  hy_sq := yA_PS_sq
  hy_even := isEvenPS_yA_PS
  hy_half := isHalfOKPS_yA_PS

noncomputable def srcB : SrcCurve where
  Fpoly := Q_B_poly
  yPS := yB_PS
  hF_not_sq := Q_B_not_square
  hy0 := constantCoeff_yB_PS
  hy_sq := yB_PS_sq
  hy_even := isEvenPS_yB_PS
  hy_half := isHalfOKPS_yB_PS

/-- Function field $K(z)[y] / (y^2 - F_{\text{poly}}(z))$ of a source curve `C`. -/
@[ext]
structure QuadF (C : SrcCurve) where
  c0 : RatFunc K
  c1 : RatFunc K

namespace QuadF

variable {C : SrcCurve}

noncomputable def Frat (C : SrcCurve) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) C.Fpoly

noncomputable instance : Zero (QuadF C) := ⟨⟨0, 0⟩⟩
noncomputable instance : One (QuadF C) := ⟨⟨1, 0⟩⟩
noncomputable instance : Add (QuadF C) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
noncomputable instance : Neg (QuadF C) := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
noncomputable instance : Sub (QuadF C) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
noncomputable instance : Mul (QuadF C) :=
  ⟨fun a b => ⟨a.c0 * b.c0 + Frat C * a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩⟩
noncomputable instance : NatCast (QuadF C) := ⟨fun n => ⟨n, 0⟩⟩
noncomputable instance : IntCast (QuadF C) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_c0 : (0 : QuadF C).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : QuadF C).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : QuadF C).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : QuadF C).c1 = 0 := rfl
@[simp] lemma add_c0 (a b : QuadF C) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : QuadF C) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma neg_c0 (a : QuadF C) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : QuadF C) : (-a).c1 = -a.c1 := rfl
@[simp] lemma sub_c0 (a b : QuadF C) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : QuadF C) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma mul_c0 (a b : QuadF C) : (a * b).c0 = a.c0 * b.c0 + Frat C * a.c1 * b.c1 := rfl
@[simp] lemma mul_c1 (a b : QuadF C) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : QuadF C).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : QuadF C).c1 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : QuadF C).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : QuadF C).c1 = 0 := rfl

noncomputable instance : CommRing (QuadF C) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

private lemma norm_ne_zero {a : QuadF C} (ha : a ≠ 0) :
    a.c0 ^ 2 - Frat C * a.c1 ^ 2 ≠ 0 := by
  intro h0
  by_cases hc1 : a.c1 = 0
  · rw [hc1, zero_pow (show 2 ≠ 0 by decide), mul_zero, sub_zero] at h0
    exact ha (by ext <;> simp [sq_eq_zero_iff.mp h0, hc1])
  · apply C.hF_not_sq (a.c0 / a.c1)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hc1)]
    dsimp only [Frat] at h0
    linear_combination h0

noncomputable instance : Inv (QuadF C) :=
  ⟨fun a => ⟨a.c0 / (a.c0 ^ 2 - Frat C * a.c1 ^ 2), -a.c1 / (a.c0 ^ 2 - Frat C * a.c1 ^ 2)⟩⟩

noncomputable instance : Field (QuadF C) where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadF.c0 h; simp at this⟩
  mul_inv_cancel a ha := by
    have hn : a.c0 ^ 2 - Frat C * a.c1 ^ 2 ≠ 0 := norm_ne_zero ha
    ext
    · change a.c0 * (a.c0 / (a.c0 ^ 2 - Frat C * a.c1 ^ 2)) +
        Frat C * a.c1 * (-a.c1 / (a.c0 ^ 2 - Frat C * a.c1 ^ 2)) = 1
      field_simp [hn]; ring
    · change a.c0 * (-a.c1 / (a.c0 ^ 2 - Frat C * a.c1 ^ 2)) +
        a.c1 * (a.c0 / (a.c0 ^ 2 - Frat C * a.c1 ^ 2)) = 0
      field_simp [hn]; ring
  inv_zero := by
    ext
    · change (0 : RatFunc K) / ((0 : RatFunc K) ^ 2 - Frat C * (0 : RatFunc K) ^ 2) = 0; simp
    · change -(0 : RatFunc K) / ((0 : RatFunc K) ^ 2 - Frat C * (0 : RatFunc K) ^ 2) = 0; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[simp] lemma ofNat_c0 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadF C).c0 = OfNat.ofNat n := rfl
@[simp] lemma ofNat_c1 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadF C).c1 = 0 := rfl

noncomputable def ofRat (C : SrcCurve) : RatFunc K →+* QuadF C where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma ofRat_c0 (r : RatFunc K) : (ofRat C r).c0 = r := rfl
@[simp] lemma ofRat_c1 (r : RatFunc K) : (ofRat C r).c1 = 0 := rfl

noncomputable def y (C : SrcCurve) : QuadF C := ⟨0, 1⟩
@[simp] lemma y_c0 : (y C).c0 = 0 := rfl
@[simp] lemma y_c1 : (y C).c1 = 1 := rfl
lemma y_sq : (y C) ^ 2 = ofRat C (Frat C) := by ext <;> simp [sq]

lemma inv_ofRat (r : RatFunc K) : (ofRat C r)⁻¹ = ofRat C r⁻¹ := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hne : ofRat C r ≠ 0 := fun h => hr (congrArg QuadF.c0 h)
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne, ← map_mul, mul_inv_cancel₀ hr, map_one]

end QuadF

lemma MatchesPS_Frat (C : SrcCurve) : MatchesPS (QuadF.Frat C) (C.yPS ^ 2) := by
  rw [C.hy_sq]; exact MatchesPS_poly C.Fpoly

def MatchesQuadF {C : SrcCurve} (q : QuadF C) (f : PowerSeries K) : Prop :=
  ∃ (f0 f1 : PowerSeries K), MatchesPS q.c0 f0 ∧ MatchesPS q.c1 f1 ∧ f = f0 + f1 * C.yPS

lemma MatchesQuadF_ofRat {C : SrcCurve} {r : RatFunc K} {f : PowerSeries K} (h : MatchesPS r f) :
    MatchesQuadF (QuadF.ofRat C r) f := ⟨f, 0, h, MatchesPS_zero, by simp⟩

lemma MatchesQuadF_y (C : SrcCurve) : MatchesQuadF (QuadF.y C) C.yPS :=
  ⟨0, 1, MatchesPS_zero, MatchesPS_one, by simp⟩

lemma MatchesQuadF_zero {C : SrcCurve} : MatchesQuadF (0 : QuadF C) 0 := MatchesQuadF_ofRat MatchesPS_zero
lemma MatchesQuadF_one {C : SrcCurve} : MatchesQuadF (1 : QuadF C) 1 := MatchesQuadF_ofRat MatchesPS_one

lemma MatchesQuadF_neg {C : SrcCurve} {q : QuadF C} {f : PowerSeries K} (h : MatchesQuadF q f) :
    MatchesQuadF (-q) (-f) := by
  rcases h with ⟨f0, f1, h0, h1, rfl⟩
  exact ⟨-f0, -f1, MatchesPS_neg h0, MatchesPS_neg h1, by ring⟩

lemma MatchesQuadF_add {C : SrcCurve} {q1 q2 : QuadF C} {f1 f2 : PowerSeries K}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) :
    MatchesQuadF (q1 + q2) (f1 + f2) := by
  rcases h1 with ⟨a0, a1, ha0, ha1, rfl⟩
  rcases h2 with ⟨b0, b1, hb0, hb1, rfl⟩
  exact ⟨a0 + b0, a1 + b1, MatchesPS_add ha0 hb0, MatchesPS_add ha1 hb1, by ring⟩

lemma MatchesQuadF_sub {C : SrcCurve} {q1 q2 : QuadF C} {f1 f2 : PowerSeries K}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) :
    MatchesQuadF (q1 - q2) (f1 - f2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact MatchesQuadF_add h1 (MatchesQuadF_neg h2)

lemma MatchesQuadF_mul {C : SrcCurve} {q1 q2 : QuadF C} {f1 f2 : PowerSeries K}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) :
    MatchesQuadF (q1 * q2) (f1 * f2) := by
  rcases h1 with ⟨a0, a1, ha0, ha1, rfl⟩
  rcases h2 with ⟨b0, b1, hb0, hb1, rfl⟩
  refine ⟨a0 * b0 + C.yPS ^ 2 * a1 * b1, a0 * b1 + a1 * b0, ?_, ?_, by ring⟩
  · exact MatchesPS_add (MatchesPS_mul ha0 hb0)
      (MatchesPS_mul (MatchesPS_mul (MatchesPS_Frat C) ha1) hb1)
  · exact MatchesPS_add (MatchesPS_mul ha0 hb1) (MatchesPS_mul ha1 hb0)

lemma MatchesQuadF_pow {C : SrcCurve} {q : QuadF C} {f : PowerSeries K}
    (h : MatchesQuadF q f) (n : ℕ) : MatchesQuadF (q ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using MatchesQuadF_one
  | succ n ih => rw [pow_succ, pow_succ]; exact MatchesQuadF_mul ih h

lemma MatchesQuadF_pure {C : SrcCurve} {q : QuadF C} {f : PowerSeries K}
    (h : MatchesQuadF q f) (hc1 : q.c1 = 0) : MatchesPS q.c0 f := by
  rcases h with ⟨f0, f1, h0, h1, rfl⟩
  rw [hc1] at h1
  have hf1 : f1 = 0 := MatchesPS_unique_ps h1 MatchesPS_zero
  rw [hf1, zero_mul, add_zero]; exact h0

lemma MatchesQuadF_div_pure {C : SrcCurve} {q1 q2 : QuadF C} {f1 f2 f2i : PowerSeries K}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) (hc1 : q2.c1 = 0) (hi : f2 * f2i = 1) :
    MatchesQuadF (q1 / q2) (f1 * f2i) := by
  have hq2 : q2 = QuadF.ofRat C q2.c0 := by ext <;> simp [hc1]
  rw [div_eq_mul_inv, hq2, QuadF.inv_ofRat]
  exact MatchesQuadF_mul h1 (MatchesQuadF_ofRat (MatchesPS_inv (MatchesQuadF_pure h2 hc1) hi))

lemma MatchesQuadF_unique {C : SrcCurve} {q1 q2 : QuadF C} {f : PowerSeries K}
    (h1 : MatchesQuadF q1 f) (h2 : MatchesQuadF q2 f) : q1 = q2 := by
  have hdiff : MatchesQuadF (q1 - q2) 0 := by simpa [sub_self] using MatchesQuadF_sub h1 h2
  rcases hdiff with ⟨f0, f1, hf0, hf1, hsum⟩
  have hf0_eq : f0 = -(f1 * C.yPS) := by linear_combination -hsum
  have hsq_ps : f0 ^ 2 = f1 ^ 2 * C.yPS ^ 2 := by rw [hf0_eq]; ring
  have hm_lhs : MatchesPS ((q1 - q2).c0 ^ 2) (f0 ^ 2) := MatchesPS_pow hf0 2
  have hm_rhs : MatchesPS ((q1 - q2).c1 ^ 2 * QuadF.Frat C) (f1 ^ 2 * C.yPS ^ 2) :=
    MatchesPS_mul (MatchesPS_pow hf1 2) (MatchesPS_Frat C)
  rw [← hsq_ps] at hm_rhs
  have hrat := MatchesPS_unique_rat hm_lhs hm_rhs
  have hc1_zero : (q1 - q2).c1 = 0 := by
    by_contra hne
    apply C.hF_not_sq ((q1 - q2).c0 / (q1 - q2).c1)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hne), hrat, mul_comm]; rfl
  have hc0_zero : (q1 - q2).c0 = 0 := by
    rw [hc1_zero, zero_pow (show 2 ≠ 0 by decide), zero_mul] at hrat
    exact sq_eq_zero_iff.mp hrat
  exact sub_eq_zero.mp (by ext <;> simp [hc0_zero, hc1_zero])

/-- A formal + rational point `(X, Y)` on $E_A : Y^2 = 1 - 2 X^2 + A X^4$ defined over the
function field `QuadF C` of a source curve `C`. -/
structure Pt (C : SrcCurve) where
  X : PowerSeries K
  Y : PowerSeries K
  hX0 : PowerSeries.constantCoeff X = 0
  hY0 : PowerSeries.constantCoeff Y = 1
  hcurve : Y ^ 2 = curvePS X
  hX_odd : isOddPS X
  hY_even : isEvenPS Y
  hX_half : isHalfOKPS X
  hY_half : isHalfOKPS Y
  qX : QuadF C
  qY : QuadF C
  hX_match : MatchesQuadF qX X
  hY_match : MatchesQuadF qY Y
  par : Bool
  hpar : if par then (qX.c0 = 0 ∧ qY.c1 = 0) else (qX.c1 = 0 ∧ qY.c0 = 0)

noncomputable def AQuadF (C : SrcCurve) : QuadF C :=
  QuadF.ofRat C (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C AK))

lemma MatchesQuadF_AQuadF (C : SrcCurve) : MatchesQuadF (AQuadF C) (PowerSeries.C AK) :=
  MatchesQuadF_ofRat (MatchesPS_C AK)

lemma Pt.qcurve {C : SrcCurve} (P : Pt C) :
    P.qY ^ 2 = 1 - 2 * P.qX ^ 2 + AQuadF C * P.qX ^ 4 := by
  have h2m : MatchesQuadF (2 : QuadF C) (2 : PowerSeries K) := by
    rw [show (2 : QuadF C) = 1 + 1 by norm_num, show (2 : PowerSeries K) = 1 + 1 by norm_num]
    exact MatchesQuadF_add MatchesQuadF_one MatchesQuadF_one
  apply MatchesQuadF_unique (MatchesQuadF_pow P.hY_match 2)
  rw [P.hcurve, curvePS]
  exact MatchesQuadF_add
    (MatchesQuadF_sub MatchesQuadF_one (MatchesQuadF_mul h2m (MatchesQuadF_pow P.hX_match 2)))
    (MatchesQuadF_mul (MatchesQuadF_AQuadF C) (MatchesQuadF_pow P.hX_match 4))

lemma Pt.qX_sq_c1 {C : SrcCurve} (P : Pt C) : (P.qX ^ 2).c1 = 0 := by
  have h := P.hpar
  cases hp : P.par <;> rw [hp] at h <;> simp at h <;> simp [sq, h.1]

/-- Rational function $S(P) = X(P)^2 \in K(z)$. -/
noncomputable def Pt.sqRat {C : SrcCurve} (P : Pt C) : RatFunc K := (P.qX ^ 2).c0

lemma Pt.sqRat_matches {C : SrcCurve} (P : Pt C) : MatchesPS P.sqRat (P.X ^ 2) :=
  MatchesQuadF_pure (MatchesQuadF_pow P.hX_match 2) P.qX_sq_c1

lemma Pt.ofRat_sqRat {C : SrcCurve} (P : Pt C) : QuadF.ofRat C P.sqRat = P.qX ^ 2 := by
  ext <;> simp [Pt.sqRat, P.qX_sq_c1]

/-- Origin $O = (0, 1)$ on $E_A$. -/
noncomputable def zeroPt (C : SrcCurve) : Pt C where
  X := 0
  Y := 1
  hX0 := by simp
  hY0 := by simp
  hcurve := by simp [curvePS]
  hX_odd := isOddPS_zero
  hY_even := isEvenPS_one
  hX_half := isHalfOKPS_zero
  hY_half := isHalfOKPS_one
  qX := 0
  qY := 1
  hX_match := MatchesQuadF_zero
  hY_match := MatchesQuadF_one
  par := true
  hpar := ⟨rfl, rfl⟩

/-- Negation $-P = (-X, Y)$ on $E_A$. -/
noncomputable def negPt {C : SrcCurve} (P : Pt C) : Pt C where
  X := -P.X
  Y := P.Y
  hX0 := by rw [map_neg, P.hX0, neg_zero]
  hY0 := P.hY0
  hcurve := by rw [P.hcurve, curvePS, curvePS, neg_sq, show (-P.X) ^ 4 = ((-P.X) ^ 2) ^ 2 by ring, neg_sq]; ring
  hX_odd := isOddPS_neg P.hX_odd
  hY_even := P.hY_even
  hX_half := isHalfOKPS_neg P.hX_half
  hY_half := P.hY_half
  qX := -P.qX
  qY := P.qY
  hX_match := MatchesQuadF_neg P.hX_match
  hY_match := P.hY_match
  par := P.par
  hpar := by
    have h := P.hpar
    cases hp : P.par <;> rw [hp] at h <;> simp at h <;> simp [h.1, h.2]

lemma addPt_hpar {C : SrcCurve} (P Q : Pt C) :
    let qD : QuadF C := 1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2
    let qX3 : QuadF C := (P.qX * Q.qY + Q.qX * P.qY) / qD
    let qY3 : QuadF C :=
      (P.qY * Q.qY * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
        P.qX * Q.qX * (2 * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
          2 * AQuadF C * (P.qX ^ 2 + Q.qX ^ 2))) / qD ^ 2
    if (P.par == Q.par) then (qX3.c0 = 0 ∧ qY3.c1 = 0) else (qX3.c1 = 0 ∧ qY3.c0 = 0) := by
  intro qD qX3 qY3
  have hP := P.hpar
  have hQ := Q.hpar
  have hqD_c1 : qD.c1 = 0 := by
    simp only [qD, AQuadF, QuadF.sub_c1, QuadF.one_c1, QuadF.mul_c1, QuadF.mul_c0,
      QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]
    ring
  have hqD2_c1 : (qD ^ 2).c1 = 0 := by simp [sq, hqD_c1]
  have hqDi_c1 : (qD⁻¹).c1 = 0 := by simp [Inv.inv, hqD_c1]
  have hqD2i_c1 : ((qD ^ 2)⁻¹).c1 = 0 := by simp [Inv.inv, hqD2_c1]
  set Ap : QuadF C := 1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2
  set B : QuadF C := 2 * Ap - 2 * AQuadF C * (P.qX ^ 2 + Q.qX ^ 2)
  have hAp_c1 : Ap.c1 = 0 := by
    simp only [Ap, AQuadF, QuadF.add_c1, QuadF.one_c1, QuadF.mul_c1, QuadF.mul_c0,
      QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]
    ring
  have hB_c1 : B.c1 = 0 := by
    simp only [B, AQuadF, QuadF.sub_c1, QuadF.mul_c1, QuadF.add_c1, QuadF.ofNat_c1,
      QuadF.ofRat_c1, hAp_c1, P.qX_sq_c1, Q.qX_sq_c1]
    ring
  have hqX3_eq : qX3 = (P.qX * Q.qY + Q.qX * P.qY) * qD⁻¹ := div_eq_mul_inv _ _
  have hqY3_eq : qY3 = (P.qY * Q.qY * Ap - P.qX * Q.qX * B) * (qD ^ 2)⁻¹ := div_eq_mul_inv _ _
  cases hp : P.par <;> cases hq : Q.par <;> simp only [hp, hq, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte] at hP hQ ⊢ <;>
    obtain ⟨hPx, hPy⟩ := hP <;> obtain ⟨hQx, hQy⟩ := hQ <;>
    refine ⟨by
      rw [hqX3_eq]
      simp only [QuadF.mul_c0, QuadF.mul_c1, QuadF.add_c0, QuadF.add_c1,
        hqDi_c1, hPx, hPy, hQx, hQy]
      ring, by
      rw [hqY3_eq]
      simp only [QuadF.mul_c0, QuadF.mul_c1, QuadF.sub_c0, QuadF.sub_c1,
        hAp_c1, hB_c1, hqD2i_c1, hPx, hPy, hQx, hQy]
      ring⟩

lemma addPt_hY_match {C : SrcCurve} (P Q : Pt C)
    {D Di : PowerSeries K} (hDDi : D * Di = 1)
    (hD_eq : D = 1 - PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :
    let qD : QuadF C := 1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2
    let qY3 : QuadF C :=
      (P.qY * Q.qY * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
        P.qX * Q.qX * (2 * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
          2 * AQuadF C * (P.qX ^ 2 + Q.qX ^ 2))) / qD ^ 2
    let Y3 : PowerSeries K :=
      (P.Y * Q.Y * (1 + PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) -
        P.X * Q.X * (2 * (1 + PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) -
          2 * PowerSeries.C AK * (P.X ^ 2 + Q.X ^ 2))) * Di ^ 2
    MatchesQuadF qY3 Y3 := by
  intro qD qY3 Y3
  have h2m : MatchesQuadF (2 : QuadF C) (2 : PowerSeries K) := by
    rw [show (2 : QuadF C) = 1 + 1 by norm_num, show (2 : PowerSeries K) = 1 + 1 by norm_num]
    exact MatchesQuadF_add MatchesQuadF_one MatchesQuadF_one
  have hAX2_m : MatchesQuadF (AQuadF C * P.qX ^ 2 * Q.qX ^ 2) (PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
    MatchesQuadF_mul (MatchesQuadF_mul (MatchesQuadF_AQuadF C) (MatchesQuadF_pow P.hX_match 2))
      (MatchesQuadF_pow Q.hX_match 2)
  have hAp_m : MatchesQuadF (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) (1 + PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
    MatchesQuadF_add MatchesQuadF_one hAX2_m
  have hqD_c1 : qD.c1 = 0 := by
    simp only [qD, AQuadF, QuadF.sub_c1, QuadF.one_c1, QuadF.mul_c1, QuadF.mul_c0,
      QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]
    ring
  have hqD2_c1 : (qD ^ 2).c1 = 0 := by simp [sq, hqD_c1]
  have hqD_match : MatchesQuadF qD D := by
    rw [hD_eq]; exact MatchesQuadF_sub MatchesQuadF_one hAX2_m
  have hD2Di2 : D ^ 2 * Di ^ 2 = 1 := by rw [← mul_pow, hDDi, one_pow]
  exact MatchesQuadF_div_pure
    (MatchesQuadF_sub
      (MatchesQuadF_mul (MatchesQuadF_mul P.hY_match Q.hY_match) hAp_m)
      (MatchesQuadF_mul (MatchesQuadF_mul P.hX_match Q.hX_match)
        (MatchesQuadF_sub
          (MatchesQuadF_mul h2m hAp_m)
          (MatchesQuadF_mul (MatchesQuadF_mul h2m (MatchesQuadF_AQuadF C))
            (MatchesQuadF_add (MatchesQuadF_pow P.hX_match 2) (MatchesQuadF_pow Q.hX_match 2))))))
    (MatchesQuadF_pow hqD_match 2) hqD2_c1 hD2Di2

/-- Euler addition $P + Q$ on $E_A : Y^2 = 1 - 2 X^2 + A X^4$. -/
noncomputable def addPt {C : SrcCurve} (P Q : Pt C) : Pt C :=
  let D : PowerSeries K := 1 - PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2
  have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, P.hX0]
  let Di : PowerSeries K := psInvOfOne D hD0
  let X3 : PowerSeries K := (P.X * Q.Y + Q.X * P.Y) * Di
  let Y3 : PowerSeries K :=
    (P.Y * Q.Y * (1 + PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) -
      P.X * Q.X * (2 * (1 + PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) -
        2 * PowerSeries.C AK * (P.X ^ 2 + Q.X ^ 2))) * Di ^ 2
  have he := euler_add_ps P.hX0 P.hY0 P.hcurve Q.hX0 Q.hY0 Q.hcurve
  have hAX2 : isEvenPS (PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
    isEvenPS_mul_even (isEvenPS_mul_even (isEvenPS_C AK) (isEvenPS_sq_of_odd P.hX_odd))
      (isEvenPS_sq_of_odd Q.hX_odd)
  have hD_even : isEvenPS D := isEvenPS_sub isEvenPS_one hAX2
  have hDi_even : isEvenPS Di := isEvenPS_psInvOfOne hD0 hD_even
  have hAX2_half : isHalfOKPS (PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
    isHalfOKPS_mul (isHalfOKPS_mul (isHalfOKPS_C isHalfOK_AK) (isHalfOKPS_pow P.hX_half 2))
      (isHalfOKPS_pow Q.hX_half 2)
  have hD_half : isHalfOKPS D := isHalfOKPS_sub isHalfOKPS_one hAX2_half
  have hDi_half : isHalfOKPS Di := isHalfOKPS_psInvOfOne hD0 hD_half
  have hAp_even : isEvenPS (1 + PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
    isEvenPS_add isEvenPS_one hAX2
  have hAp_half : isHalfOKPS (1 + PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
    isHalfOKPS_add isHalfOKPS_one hAX2_half
  have h2_even : isEvenPS (2 : PowerSeries K) := by
    rw [show (2 : PowerSeries K) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
    exact isEvenPS_C 2
  have h2_half : isHalfOKPS (2 : PowerSeries K) := by
    rw [show (2 : PowerSeries K) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
    exact isHalfOKPS_C (isHalfOK_natCast 2)
  let qD : QuadF C := 1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2
  let qX3 : QuadF C := (P.qX * Q.qY + Q.qX * P.qY) / qD
  let qY3 : QuadF C :=
    (P.qY * Q.qY * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
      P.qX * Q.qX * (2 * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
        2 * AQuadF C * (P.qX ^ 2 + Q.qX ^ 2))) / qD ^ 2
  have hqD_c1 : qD.c1 = 0 := by
    simp only [qD, AQuadF, QuadF.sub_c1, QuadF.one_c1, QuadF.mul_c1, QuadF.mul_c0,
      QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]
    ring
  have hqD_match : MatchesQuadF qD D :=
    MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul (MatchesQuadF_mul (MatchesQuadF_AQuadF C) (MatchesQuadF_pow P.hX_match 2))
        (MatchesQuadF_pow Q.hX_match 2))
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  { X := X3
    Y := Y3
    hX0 := he.1
    hY0 := he.2.1
    hcurve := he.2.2.1
    hX_odd := isOddPS_mul_even
      (isOddPS_add (isOddPS_mul_even P.hX_odd Q.hY_even) (isOddPS_mul_even Q.hX_odd P.hY_even))
      hDi_even
    hY_even := isEvenPS_mul_even
      (isEvenPS_sub
        (isEvenPS_mul_even (isEvenPS_mul_even P.hY_even Q.hY_even) hAp_even)
        (isEvenPS_mul_even (isEvenPS_mul_odd P.hX_odd Q.hX_odd)
          (isEvenPS_sub (isEvenPS_mul_even h2_even hAp_even)
            (isEvenPS_mul_even (isEvenPS_mul_even h2_even (isEvenPS_C AK))
              (isEvenPS_add (isEvenPS_sq_of_odd P.hX_odd) (isEvenPS_sq_of_odd Q.hX_odd))))))
      (isEvenPS_sq_of_even hDi_even)
    hX_half := isHalfOKPS_mul
      (isHalfOKPS_add (isHalfOKPS_mul P.hX_half Q.hY_half) (isHalfOKPS_mul Q.hX_half P.hY_half))
      hDi_half
    hY_half := isHalfOKPS_mul
      (isHalfOKPS_sub
        (isHalfOKPS_mul (isHalfOKPS_mul P.hY_half Q.hY_half) hAp_half)
        (isHalfOKPS_mul (isHalfOKPS_mul P.hX_half Q.hX_half)
          (isHalfOKPS_sub (isHalfOKPS_mul h2_half hAp_half)
            (isHalfOKPS_mul (isHalfOKPS_mul h2_half (isHalfOKPS_C isHalfOK_AK))
              (isHalfOKPS_add (isHalfOKPS_pow P.hX_half 2) (isHalfOKPS_pow Q.hX_half 2))))))
      (isHalfOKPS_pow hDi_half 2)
    qX := qX3
    qY := qY3
    hX_match := MatchesQuadF_div_pure
      (MatchesQuadF_add (MatchesQuadF_mul P.hX_match Q.hY_match)
        (MatchesQuadF_mul Q.hX_match P.hY_match))
      hqD_match hqD_c1 hDDi
    hY_match := addPt_hY_match P Q hDDi rfl
    par := P.par == Q.par
    hpar := addPt_hpar P Q }

lemma subst_LA_zeroPt (C : SrcCurve) : PowerSeries.subst (zeroPt C).X LA = 0 := by
  simp only [zeroPt]
  have hsub : PowerSeries.HasSubst (0 : PowerSeries K) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_subst' hsub]
  simp only [map_zero]
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro d
  cases d with
  | zero => simp [LA]
  | succ d => rw [zero_pow (Nat.succ_ne_zero d), map_zero, smul_zero]

lemma subst_LA_negPt {C : SrcCurve} (P : Pt C) :
    PowerSeries.subst (negPt P).X LA = -PowerSeries.subst P.X LA :=
  subst_neg_LA P.hX0

lemma subst_LA_addPt {C : SrcCurve} (P Q : Pt C) :
    PowerSeries.subst (addPt P Q).X LA =
      PowerSeries.subst P.X LA + PowerSeries.subst Q.X LA :=
  (euler_add_ps P.hX0 P.hY0 P.hcurve Q.hX0 Q.hY0 Q.hcurve).2.2.2

noncomputable def nsmulPt {C : SrcCurve} : ℕ → Pt C → Pt C
  | 0, _ => zeroPt C
  | n + 1, P => addPt (nsmulPt n P) P

noncomputable def zsmulPt {C : SrcCurve} : ℤ → Pt C → Pt C
  | Int.ofNat n, P => nsmulPt n P
  | Int.negSucc n, P => negPt (nsmulPt (n + 1) P)

lemma subst_LA_nsmulPt {C : SrcCurve} (n : ℕ) (P : Pt C) :
    PowerSeries.subst (nsmulPt n P).X LA = PowerSeries.C (n : K) * PowerSeries.subst P.X LA := by
  induction n with
  | zero => simp [nsmulPt, subst_LA_zeroPt]
  | succ n ih =>
    simp only [nsmulPt, subst_LA_addPt, ih, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

lemma subst_LA_zsmulPt {C : SrcCurve} (m : ℤ) (P : Pt C) :
    PowerSeries.subst (zsmulPt m P).X LA = PowerSeries.C (m : K) * PowerSeries.subst P.X LA := by
  cases m with
  | ofNat n =>
    rw [zsmulPt, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact subst_LA_nsmulPt n P
  | negSucc n =>
    simp only [zsmulPt, subst_LA_negPt, subst_LA_nsmulPt, Int.cast_negSucc, map_neg]
    ring

lemma Pt.sqRat_eq_of_subst_LA_eq {C : SrcCurve} {P Q : Pt C}
    (h : PowerSeries.subst P.X LA = PowerSeries.subst Q.X LA) : P.sqRat = Q.sqRat := by
  have hX : P.X = Q.X := X_eq_of_subst_LA_eq P.hX0 Q.hX0 h
  have hQ := Q.sqRat_matches
  rw [← hX] at hQ
  exact MatchesPS_unique_rat P.sqRat_matches hQ

/-- Sum and product relations for `(addPt P Q).sqRat` and `(addPt P (negPt Q)).sqRat` on $E_A$. -/
lemma pt_add_sub_sqRat_relations {C : SrcCurve} (P Q : Pt C) :
    let aR : RatFunc K := algebraMap (Polynomial K) (RatFunc K) (Polynomial.C AK)
    let D := (1 - aR * P.sqRat * Q.sqRat) ^ 2
    (addPt P Q).sqRat + (addPt P (negPt Q)).sqRat =
      2 * ((P.sqRat + Q.sqRat) * (1 + aR * P.sqRat * Q.sqRat) - 4 * P.sqRat * Q.sqRat) / D ∧
    (addPt P Q).sqRat * (addPt P (negPt Q)).sqRat = (P.sqRat - Q.sqRat) ^ 2 / D := by
  intro aR D
  have hqD_ne : (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2 : QuadF C) ≠ 0 := by
    intro h0
    have hm : MatchesQuadF (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2)
        (1 - PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
      MatchesQuadF_sub MatchesQuadF_one
        (MatchesQuadF_mul (MatchesQuadF_mul (MatchesQuadF_AQuadF C) (MatchesQuadF_pow P.hX_match 2))
          (MatchesQuadF_pow Q.hX_match 2))
    rw [h0] at hm
    have hps0 : (1 - PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2 : PowerSeries K) = 0 :=
      MatchesPS_unique_ps (MatchesQuadF_pure hm rfl) MatchesPS_zero
    have hc := congrArg PowerSeries.constantCoeff hps0
    simp [P.hX0] at hc
  have hqD_eq : (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2 : QuadF C) =
      QuadF.ofRat C (1 - aR * P.sqRat * Q.sqRat) := by
    rw [← P.ofRat_sqRat, ← Q.ofRat_sqRat]; simp only [AQuadF, aR, map_sub, map_one, map_mul]
  have hD_ne_rat : (1 - aR * P.sqRat * Q.sqRat : RatFunc K) ≠ 0 := fun h0 =>
    hqD_ne (by rw [hqD_eq, h0, map_zero])
  have hqP : P.qY ^ 2 = 1 - 2 * P.qX ^ 2 + AQuadF C * P.qX ^ 4 := P.qcurve
  have hqQ : Q.qY ^ 2 = 1 - 2 * Q.qX ^ 2 + AQuadF C * Q.qX ^ 4 := Q.qcurve
  have hadd_qX : (addPt P Q).qX = (P.qX * Q.qY + Q.qX * P.qY) / (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) := rfl
  have hsub_qX : (addPt P (negPt Q)).qX = (P.qX * Q.qY - Q.qX * P.qY) / (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) := by
    change (P.qX * Q.qY + (-Q.qX) * P.qY) / (1 - AQuadF C * P.qX ^ 2 * (-Q.qX) ^ 2) = _
    rw [neg_sq]; ring
  have hsum_Q : (addPt P Q).qX ^ 2 + (addPt P (negPt Q)).qX ^ 2 =
      QuadF.ofRat C (2 * ((P.sqRat + Q.sqRat) * (1 + aR * P.sqRat * Q.sqRat) - 4 * P.sqRat * Q.sqRat) / D) := by
    rw [hadd_qX, hsub_qX]
    have hnum : (P.qX * Q.qY + Q.qX * P.qY) ^ 2 + (P.qX * Q.qY - Q.qX * P.qY) ^ 2 =
        2 * ((P.qX ^ 2 + Q.qX ^ 2) * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) - 4 * P.qX ^ 2 * Q.qX ^ 2) := by
      have h1 : (P.qX * Q.qY + Q.qX * P.qY) ^ 2 + (P.qX * Q.qY - Q.qX * P.qY) ^ 2 =
          2 * (P.qX ^ 2 * Q.qY ^ 2 + Q.qX ^ 2 * P.qY ^ 2) := by ring
      rw [h1, hqP, hqQ]; ring
    rw [div_pow, div_pow, ← add_div, hnum, hqD_eq, ← P.ofRat_sqRat, ← Q.ofRat_sqRat]
    simp only [D, AQuadF, aR, map_div₀, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
  have hmul_Q : (addPt P Q).qX ^ 2 * (addPt P (negPt Q)).qX ^ 2 =
      QuadF.ofRat C ((P.sqRat - Q.sqRat) ^ 2 / D) := by
    rw [hadd_qX, hsub_qX]
    have hnum : (P.qX * Q.qY + Q.qX * P.qY) ^ 2 * (P.qX * Q.qY - Q.qX * P.qY) ^ 2 =
        (P.qX ^ 2 - Q.qX ^ 2) ^ 2 * (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) ^ 2 := by
      have h1 : (P.qX * Q.qY + Q.qX * P.qY) ^ 2 * (P.qX * Q.qY - Q.qX * P.qY) ^ 2 =
          (P.qX ^ 2 * Q.qY ^ 2 - Q.qX ^ 2 * P.qY ^ 2) ^ 2 := by ring
      rw [h1, hqP, hqQ]; ring
    rw [div_pow, div_pow, div_mul_div_comm, hnum]
    have hcancel : (P.qX ^ 2 - Q.qX ^ 2) ^ 2 * (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) ^ 2 /
        ((1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) ^ 2 * (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) ^ 2) =
        (P.qX ^ 2 - Q.qX ^ 2) ^ 2 / (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) ^ 2 := by
      field_simp [hqD_ne]
    rw [hcancel, hqD_eq, ← P.ofRat_sqRat, ← Q.ofRat_sqRat]
    simp only [D, map_div₀, map_sub, map_pow]
  constructor
  · have := congrArg QuadF.c0 hsum_Q
    simpa only [Pt.sqRat, QuadF.add_c0, QuadF.ofRat_c0] using this
  · have := congrArg QuadF.c0 hmul_Q
    simpa only [Pt.sqRat, QuadF.mul_c0, (addPt P Q).qX_sq_c1, (addPt P (negPt Q)).qX_sq_c1,
      mul_zero, add_zero, QuadF.ofRat_c0] using this

/-- Non-vanishing of `1 - AK` in `K`. -/
private lemma one_sub_AK_ne_zero : (1 - AK : K) ≠ 0 := by
  intro h0; have := congrArg (fun z : K => z.re.re) h0; simp [AK] at this; norm_num at this

private lemma AK_ne_zero : (AK : K) ≠ 0 := by
  intro h0; have := congrArg (fun z : K => z.re.re) h0; simp [AK] at this

private lemma poly_triple_coprime_EA (A1 B1 A2 B2 : Polynomial K)
    (hc1 : IsCoprime A1 B1) (hc2 : IsCoprime A2 B2)
    (q : Polynomial K) (hq : Irreducible q) :
    ¬ (q ∣ (B1 * B2 - C AK * A1 * A2) ^ 2 ∧
       q ∣ 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2) ∧
       q ∣ (A1 * B2 - A2 * B1) ^ 2) := by
  rintro ⟨hD, hS, hP⟩
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hd1 : q ∣ B1 * B2 - C AK * A1 * A2 := hqp.dvd_of_dvd_pow hD
  have hd2 : q ∣ A1 * B2 - A2 * B1 := hqp.dvd_of_dvd_pow hP
  have h2u : IsUnit (2 : Polynomial K) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero_K)
  have hdS : q ∣ (A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2 :=
    (hqp.dvd_or_dvd hS).resolve_left (fun h => hq.not_isUnit (isUnit_of_dvd_unit h h2u))
  have hCA_u : IsUnit (C AK : Polynomial K) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr AK_ne_zero)
  have hndvd_A1 : ¬ q ∣ A1 := by
    intro hA1
    have hB1 : ¬ q ∣ B1 := fun h => hq.not_isUnit (hc1.isUnit_of_dvd' hA1 h)
    have hB1B2 : q ∣ B1 * B2 := by
      have : B1 * B2 = (B1 * B2 - C AK * A1 * A2) + C AK * A1 * A2 := by ring
      rw [this]; exact dvd_add hd1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA1 _) _)
    have hB2 : q ∣ B2 := (hqp.dvd_or_dvd hB1B2).resolve_left hB1
    have hA2B1 : q ∣ A2 * B1 := by
      have : A2 * B1 = A1 * B2 - (A1 * B2 - A2 * B1) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hA1 _) hd2
    have hA2 : q ∣ A2 := (hqp.dvd_or_dvd hA2B1).resolve_right hB1
    exact hq.not_isUnit (hc2.isUnit_of_dvd' hA2 hB2)
  have hndvd_B1 : ¬ q ∣ B1 := by
    intro hB1
    have hA1A2 : q ∣ C AK * A1 * A2 := by
      have : C AK * A1 * A2 = B1 * B2 - (B1 * B2 - C AK * A1 * A2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hB1 _) hd1
    have hA2 : q ∣ A2 := by
      rcases hqp.dvd_or_dvd hA1A2 with h1 | h2
      · rcases hqp.dvd_or_dvd h1 with hC | hA1
        · exact absurd (isUnit_of_dvd_unit hC hCA_u) hq.not_isUnit
        · exact absurd hA1 hndvd_A1
      · exact h2
    have hA1B2 : q ∣ A1 * B2 := by
      have : A1 * B2 = (A1 * B2 - A2 * B1) + A2 * B1 := by ring
      rw [this]; exact dvd_add hd2 (dvd_mul_of_dvd_right hB1 _)
    have hB2 : q ∣ B2 := (hqp.dvd_or_dvd hA1B2).resolve_left hndvd_A1
    exact hq.not_isUnit (hc2.isUnit_of_dvd' hA2 hB2)
  have hndvd_A2 : ¬ q ∣ A2 := by
    intro hA2
    have hB2 : q ∣ B2 := by
      have hB1B2 : q ∣ B1 * B2 := by
        have : B1 * B2 = (B1 * B2 - C AK * A1 * A2) + C AK * A1 * A2 := by ring
        rw [this]; exact dvd_add hd1 (dvd_mul_of_dvd_right hA2 _)
      exact (hqp.dvd_or_dvd hB1B2).resolve_left hndvd_B1
    exact hq.not_isUnit (hc2.isUnit_of_dvd' hA2 hB2)
  have hndvd_B2 : ¬ q ∣ B2 := by
    intro hB2
    have hA2 : q ∣ A2 := by
      have hA2B1 : q ∣ A2 * B1 := by
        have : A2 * B1 = A1 * B2 - (A1 * B2 - A2 * B1) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hB2 _) hd2
      exact (hqp.dvd_or_dvd hA2B1).resolve_right hndvd_B1
    exact hq.not_isUnit (hc2.isUnit_of_dvd' hA2 hB2)
  have hsq : q ∣ B2 ^ 2 - C AK * A2 ^ 2 := by
    have hmul : q ∣ A1 * (B2 ^ 2 - C AK * A2 ^ 2) := by
      have : A1 * (B2 ^ 2 - C AK * A2 ^ 2) =
          A2 * (B1 * B2 - C AK * A1 * A2) + B2 * (A1 * B2 - A2 * B1) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    exact (hqp.dvd_or_dvd hmul).resolve_left hndvd_A1
  have hlin : q ∣ B2 - A2 := by
    have hmul : q ∣ (4 * A1 * B1 * B2) * (B2 - A2) := by
      have : (4 * A1 * B1 * B2) * (B2 - A2) =
          ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2) +
          (A1 * B2 + A2 * B1) * (B1 * B2 - C AK * A1 * A2) +
          2 * B1 * B2 * (A1 * B2 - A2 * B1) := by ring
      rw [this]
      exact dvd_add (dvd_add hdS (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)
    have h4ne : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne_zero_K two_ne_zero_K
    have h4u : IsUnit (4 : Polynomial K) := by
      rw [show (4 : Polynomial K) = C (4 : K) from (map_ofNat C 4).symm]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h4ne)
    have hndvd_4 : ¬ q ∣ (4 : Polynomial K) := fun h => hq.not_isUnit (isUnit_of_dvd_unit h h4u)
    rcases hqp.dvd_or_dvd hmul with hL | hR
    · exfalso
      rcases hqp.dvd_or_dvd hL with hL1 | hB2
      · rcases hqp.dvd_or_dvd hL1 with hL2 | hB1
        · rcases hqp.dvd_or_dvd hL2 with h4 | hA1
          · exact hndvd_4 h4
          · exact hndvd_A1 hA1
        · exact hndvd_B1 hB1
      · exact hndvd_B2 hB2
    · exact hR
  have hcontra : q ∣ C (1 - AK) * A2 ^ 2 := by
    have : C (1 - AK) * A2 ^ 2 = (B2 ^ 2 - C AK * A2 ^ 2) - (B2 + A2) * (B2 - A2) := by
      simp only [map_sub, map_one]; ring
    rw [this]; exact dvd_sub hsq (dvd_mul_of_dvd_right hlin _)
  have h1Au : IsUnit (C (1 - AK) : Polynomial K) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr one_sub_AK_ne_zero)
  rcases hqp.dvd_or_dvd hcontra with h1A | hA2sq
  · exact hq.not_isUnit (isUnit_of_dvd_unit h1A h1Au)
  · exact hndvd_A2 (hqp.dvd_of_dvd_pow hA2sq)

private lemma poly_triple_max_degree_EA (A1 B1 A2 B2 : Polynomial K)
    (h1ne : A1 ≠ 0 ∨ B1 ≠ 0) (h2ne : A2 ≠ 0 ∨ B2 ≠ 0) :
    max (max ((B1 * B2 - C AK * A1 * A2) ^ 2).natDegree
        (2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2)).natDegree)
      ((A1 * B2 - A2 * B1) ^ 2).natDegree =
    2 * max A1.natDegree B1.natDegree + 2 * max A2.natDegree B2.natDegree := by
  set d1 := max A1.natDegree B1.natDegree
  set d2 := max A2.natDegree B2.natDegree
  set M := 2 * d1 + 2 * d2
  set D0 := (B1 * B2 - C AK * A1 * A2) ^ 2
  set S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2)
  set P0 := (A1 * B2 - A2 * B1) ^ 2
  have hA1_le : A1.natDegree ≤ d1 := le_max_left _ _
  have hB1_le : B1.natDegree ≤ d1 := le_max_right _ _
  have hA2_le : A2.natDegree ≤ d2 := le_max_left _ _
  have hB2_le : B2.natDegree ≤ d2 := le_max_right _ _
  have hdeg_mul : ∀ (U V : Polynomial K) (m n : ℕ), U.natDegree ≤ m → V.natDegree ≤ n →
      (U * V).natDegree ≤ m + n := fun U V m n hU hV =>
    le_trans Polynomial.natDegree_mul_le (add_le_add hU hV)
  have hdeg_B1B2 : (B1 * B2).natDegree ≤ d1 + d2 := hdeg_mul B1 B2 d1 d2 hB1_le hB2_le
  have hdeg_A1A2 : (A1 * A2).natDegree ≤ d1 + d2 := hdeg_mul A1 A2 d1 d2 hA1_le hA2_le
  have hdeg_CA1A2 : (C AK * A1 * A2).natDegree ≤ d1 + d2 := by
    rw [mul_assoc]; exact le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg_A1A2
  have hdeg_A1B2 : (A1 * B2).natDegree ≤ d1 + d2 := hdeg_mul A1 B2 d1 d2 hA1_le hB2_le
  have hdeg_A2B1 : (A2 * B1).natDegree ≤ d1 + d2 := by
    rw [mul_comm]; exact hdeg_mul B1 A2 d1 d2 hB1_le hA2_le
  have hD_le : D0.natDegree ≤ M := by
    have h1 : (B1 * B2 - C AK * A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_CA1A2)
    exact le_trans Polynomial.natDegree_pow_le (by omega)
  have hP_le : P0.natDegree ≤ M := by
    have h1 : (A1 * B2 - A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    exact le_trans Polynomial.natDegree_pow_le (by omega)
  have hS_le : S0.natDegree ≤ M := by
    have h1 : (A1 * B2 + A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    have h2 : (B1 * B2 + C AK * A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_B1B2 hdeg_CA1A2)
    have h3 : ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2)).natDegree ≤ M := by
      have := hdeg_mul _ _ (d1 + d2) (d1 + d2) h1 h2; omega
    have h4 : (4 * A1 * A2 * B1 * B2).natDegree ≤ M := by
      rw [show 4 * A1 * A2 * B1 * B2 = C (4 : K) * ((A1 * A2) * (B1 * B2)) by rw [map_ofNat]; ring]
      have := hdeg_mul (A1 * A2) (B1 * B2) (d1 + d2) (d1 + d2) hdeg_A1A2 hdeg_B1B2
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
    dsimp only [S0]
    rw [show 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2) =
      C (2 : K) * ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2) by rw [map_ofNat]]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_sub_le _ _) (max_le h3 h4))
  apply le_antisymm (max_le (max_le hD_le hS_le) hP_le)
  by_contra hlt; push Not at hlt
  have hDM : D0.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt)
  have hSM : S0.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt)
  have hPM : P0.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (le_max_right _ _) hlt)
  set a1 := A1.coeff d1; set b1 := B1.coeff d1
  set a2 := A2.coeff d2; set b2 := B2.coeff d2
  have hnz : ∀ (A B : Polynomial K), (A ≠ 0 ∨ B ≠ 0) →
      A.coeff (max A.natDegree B.natDegree) ≠ 0 ∨ B.coeff (max A.natDegree B.natDegree) ≠ 0 := by
    intro A B hne
    by_cases hA : A ≠ 0 ∧ A.natDegree = max A.natDegree B.natDegree
    · left; rw [← hA.2]; exact Polynomial.leadingCoeff_ne_zero.mpr hA.1
    · right
      have hB_ne : B ≠ 0 := by
        intro hB0; apply hA
        exact ⟨hne.resolve_right (not_not.mpr hB0), by rw [hB0, Polynomial.natDegree_zero]; omega⟩
      have hBd : B.natDegree = max A.natDegree B.natDegree := by
        by_cases hAd : A.natDegree = max A.natDegree B.natDegree
        · have hA0 : A = 0 := by by_contra hAne; exact hA ⟨hAne, hAd⟩
          rw [hA0, Polynomial.natDegree_zero] at hAd ⊢; omega
        · omega
      rw [← hBd]; exact Polynomial.leadingCoeff_ne_zero.mpr hB_ne
  have h1_nz : a1 ≠ 0 ∨ b1 ≠ 0 := hnz A1 B1 h1ne
  have h2_nz : a2 ≠ 0 ∨ b2 ≠ 0 := hnz A2 B2 h2ne
  have hcoeff_mul : ∀ (U V : Polynomial K) (m n : ℕ), U.natDegree ≤ m → V.natDegree ≤ n →
      (U * V).coeff (m + n) = U.coeff m * V.coeff n := by
    intro U V m n hU hV
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases h1 : m < ab.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hU h1), zero_mul]
      · have h2 : n < ab.2 := by by_contra hle2; apply hne; ext <;> dsimp <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hV h2), mul_zero]
    · intro hmem; exfalso; exact hmem (Finset.mem_antidiagonal.mpr rfl)
  have hM_eq : M = (d1 + d2) + (d1 + d2) := by omega
  have hD_c : D0.coeff M = (b1 * b2 - AK * a1 * a2) ^ 2 := by
    have h1 : (B1 * B2 - C AK * A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_CA1A2)
    dsimp only [D0]; rw [sq, hM_eq, hcoeff_mul _ _ (d1 + d2) (d1 + d2) h1 h1,
      Polynomial.coeff_sub, mul_assoc (C AK), Polynomial.coeff_C_mul,
      hcoeff_mul B1 B2 d1 d2 hB1_le hB2_le, hcoeff_mul A1 A2 d1 d2 hA1_le hA2_le]; ring
  have hP_c : P0.coeff M = (a1 * b2 - a2 * b1) ^ 2 := by
    have h1 : (A1 * B2 - A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    dsimp only [P0]; rw [sq, hM_eq, hcoeff_mul _ _ (d1 + d2) (d1 + d2) h1 h1,
      Polynomial.coeff_sub, hcoeff_mul A1 B2 d1 d2 hA1_le hB2_le,
      mul_comm A2 B1, hcoeff_mul B1 A2 d1 d2 hB1_le hA2_le, mul_comm b1 a2, sq]
  have hS_c : S0.coeff M = 2 * ((a1 * b2 + a2 * b1) * (b1 * b2 + AK * a1 * a2) - 4 * a1 * a2 * b1 * b2) := by
    have h1 : (A1 * B2 + A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    have h2 : (B1 * B2 + C AK * A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_B1B2 hdeg_CA1A2)
    dsimp only [S0]
    rw [show 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2) =
      C (2 : K) * ((A1 * B2 + A2 * B1) * (B1 * B2 + C AK * A1 * A2) - C (4 : K) * ((A1 * A2) * (B1 * B2))) by
      simp only [map_ofNat]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_sub, hM_eq,
      hcoeff_mul _ _ (d1 + d2) (d1 + d2) h1 h2, Polynomial.coeff_C_mul,
      hcoeff_mul (A1 * A2) (B1 * B2) (d1 + d2) (d1 + d2) hdeg_A1A2 hdeg_B1B2,
      Polynomial.coeff_add, Polynomial.coeff_add, mul_assoc (C AK), Polynomial.coeff_C_mul,
      hcoeff_mul A1 B2 d1 d2 hA1_le hB2_le, mul_comm A2 B1, hcoeff_mul B1 A2 d1 d2 hB1_le hA2_le,
      hcoeff_mul B1 B2 d1 d2 hB1_le hB2_le, hcoeff_mul A1 A2 d1 d2 hA1_le hA2_le]
    ring
  have ht1 : b1 * b2 = AK * a1 * a2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (hD_c ▸ hDM))
  have ht2 : a1 * b2 = a2 * b1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (hP_c ▸ hPM))
  have htS : (a1 * b2 + a2 * b1) * (b1 * b2 + AK * a1 * a2) = 4 * a1 * a2 * b1 * b2 := by
    have h0 : 2 * ((a1 * b2 + a2 * b1) * (b1 * b2 + AK * a1 * a2) - 4 * a1 * a2 * b1 * b2) = 0 :=
      hS_c ▸ hSM
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero_K)
  have ha1 : a1 ≠ 0 := by
    intro h0; simp [h0] at ht1 ht2
    have hb1 : b1 ≠ 0 := h1_nz.resolve_left (not_not.mpr h0)
    exact h2_nz.elim (· (ht2.resolve_right hb1)) (· (ht1.resolve_left hb1))
  have hb1 : b1 ≠ 0 := by
    intro h0; simp [h0] at ht1 ht2
    have ha2 : a2 = 0 := ht1.resolve_left (fun h => h.elim AK_ne_zero ha1)
    exact h2_nz.elim (· ha2) (· (ht2.resolve_left ha1))
  have ha2 : a2 ≠ 0 := by
    intro h0; simp [h0] at ht1 ht2
    exact h2_nz.elim (· h0) (· (ht1.resolve_left hb1))
  have hb2 : b2 ≠ 0 := by
    intro h0; simp [h0] at ht1 ht2
    exact ha2 (ht1.resolve_left (fun h => h.elim AK_ne_zero ha1))
  have hb2_sq : b2 ^ 2 = AK * a2 ^ 2 := by
    have h : a1 * (b2 ^ 2 - AK * a2 ^ 2) = 0 := by linear_combination a2 * ht1 + b2 * ht2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha1)
  have hlin : b2 = a2 := by
    have h : (4 * a1 * b1 * b2) * (b2 - a2) = 0 := by
      linear_combination htS + (a1 * b2 + a2 * b1) * ht1 + 2 * b1 * b2 * ht2
    have h4ne : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne_zero_K two_ne_zero_K
    have hne : 4 * a1 * b1 * b2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h4ne ha1) hb1) hb2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)
  have hcontra : (1 - AK) * a2 ^ 2 = 0 := by
    linear_combination hb2_sq - (b2 + a2) * hlin
  exact ha2 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hcontra).resolve_left one_sub_AK_ne_zero))

/-- **Exact Height Parallelogram Law on $E_A$** (works identically for BOTH Conj 1 and Conj 2!). -/
theorem rfHeight_addPt_parallelogram {C : SrcCurve} (P Q : Pt C) :
    rfHeight (addPt P Q).sqRat + rfHeight (addPt P (negPt Q)).sqRat =
      2 * rfHeight P.sqRat + 2 * rfHeight Q.sqRat := by
  set A1 := P.sqRat.num; set B1 := P.sqRat.denom
  set A2 := Q.sqRat.num; set B2 := Q.sqRat.denom
  have hB1 : B1 ≠ 0 := P.sqRat.denom_ne_zero
  have hB2 : B2 ≠ 0 := Q.sqRat.denom_ne_zero
  have haB1 : algebraMap (Polynomial K) (RatFunc K) B1 ≠ 0 := fun h0 =>
    hB1 (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have haB2 : algebraMap (Polynomial K) (RatFunc K) B2 ≠ 0 := fun h0 =>
    hB2 (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  set D0 := (B1 * B2 - Polynomial.C AK * A1 * A2) ^ 2
  set S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + Polynomial.C AK * A1 * A2) - 4 * A1 * A2 * B1 * B2)
  set P0 := (A1 * B2 - A2 * B1) ^ 2
  have hP_rat : P.sqRat = algebraMap (Polynomial K) (RatFunc K) A1 /
      algebraMap (Polynomial K) (RatFunc K) B1 := (RatFunc.num_div_denom P.sqRat).symm
  have hQ_rat : Q.sqRat = algebraMap (Polynomial K) (RatFunc K) A2 /
      algebraMap (Polynomial K) (RatFunc K) B2 := (RatFunc.num_div_denom Q.sqRat).symm
  set aR : RatFunc K := algebraMap (Polynomial K) (RatFunc K) (Polynomial.C AK)
  have hD0_ne : D0 ≠ 0 := by
    intro h0
    have hfac : B1 * B2 - Polynomial.C AK * A1 * A2 = 0 := sq_eq_zero_iff.mp h0
    have hD_rat : (1 - aR * P.sqRat * Q.sqRat : RatFunc K) = 0 := by
      rw [hP_rat, hQ_rat]
      have hmap := congrArg (algebraMap (Polynomial K) (RatFunc K)) hfac
      simp only [map_sub, map_mul, map_zero] at hmap
      field_simp [haB1, haB2]
      rw [mul_zero]
      simpa only [aR] using hmap
    have hD_match : MatchesPS (1 - aR * P.sqRat * Q.sqRat) (1 - PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
      MatchesPS_sub MatchesPS_one (MatchesPS_mul (MatchesPS_mul (MatchesPS_C AK) P.sqRat_matches) Q.sqRat_matches)
    rw [hD_rat] at hD_match
    have h0' := MatchesPS_unique_ps hD_match MatchesPS_zero
    have hc := congrArg PowerSeries.constantCoeff h0'
    simp [P.hX0] at hc
  obtain ⟨hS_eq, hP_eq⟩ := pt_add_sub_sqRat_relations P Q
  have hD_ne_rat : (1 - aR * P.sqRat * Q.sqRat : RatFunc K) ≠ 0 := by
    intro h0; apply hD0_ne; apply RatFunc.algebraMap_injective K
    rw [map_zero]; dsimp only [D0]; rw [map_pow, map_sub, map_mul, map_mul, map_mul]
    rw [hP_rat, hQ_rat] at h0
    have h1 : algebraMap (Polynomial K) (RatFunc K) B1 * algebraMap (Polynomial K) (RatFunc K) B2 -
        aR * algebraMap (Polynomial K) (RatFunc K) A1 * algebraMap (Polynomial K) (RatFunc K) A2 = 0 := by
      have h2 := congrArg (· * (algebraMap (Polynomial K) (RatFunc K) B1 *
          algebraMap (Polynomial K) (RatFunc K) B2)) h0
      simp only [zero_mul] at h2
      have h3 : (1 - aR * (algebraMap (Polynomial K) (RatFunc K) A1 /
            algebraMap (Polynomial K) (RatFunc K) B1) *
            (algebraMap (Polynomial K) (RatFunc K) A2 /
              algebraMap (Polynomial K) (RatFunc K) B2)) *
          (algebraMap (Polynomial K) (RatFunc K) B1 *
            algebraMap (Polynomial K) (RatFunc K) B2) =
          algebraMap (Polynomial K) (RatFunc K) B1 * algebraMap (Polynomial K) (RatFunc K) B2 -
          aR * algebraMap (Polynomial K) (RatFunc K) A1 * algebraMap (Polynomial K) (RatFunc K) A2 := by
        field_simp [haB1, haB2]
      rw [h3] at h2; exact h2
    change (algebraMap (Polynomial K) (RatFunc K) B1 * algebraMap (Polynomial K) (RatFunc K) B2 -
        aR * algebraMap (Polynomial K) (RatFunc K) A1 * algebraMap (Polynomial K) (RatFunc K) A2) ^ 2 = 0
    rw [h1, zero_pow (by decide)]
  have haD0 : algebraMap (Polynomial K) (RatFunc K) D0 ≠ 0 := fun h0 =>
    hD0_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have hS_rat : (addPt P Q).sqRat + (addPt P (negPt Q)).sqRat =
      algebraMap (Polynomial K) (RatFunc K) S0 / algebraMap (Polynomial K) (RatFunc K) D0 := by
    rw [hS_eq, hP_rat, hQ_rat]
    dsimp only [S0, D0]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    field_simp [haB1, haB2, haD0, hD_ne_rat]
  have hP_rat' : (addPt P Q).sqRat * (addPt P (negPt Q)).sqRat =
      algebraMap (Polynomial K) (RatFunc K) P0 / algebraMap (Polynomial K) (RatFunc K) D0 := by
    rw [hP_eq, hP_rat, hQ_rat]
    dsimp only [P0, D0]; simp only [map_mul, map_sub, map_pow]
    field_simp [haB1, haB2, haD0, hD_ne_rat]
  have hsum := rfHeight_add_rfHeight_of_sum_mul _ _ D0 S0 P0 hD0_ne hS_rat hP_rat'
    (fun q hq hD hS hP => poly_triple_coprime_EA A1 B1 A2 B2
      P.sqRat.isCoprime_num_denom Q.sqRat.isCoprime_num_denom q hq ⟨hD, hS, hP⟩)
  rw [hsum, poly_triple_max_degree_EA A1 B1 A2 B2 (Or.inr hB1) (Or.inr hB2)]
  rfl

/-! ### Part 5: Conjecture 1 Generators (`onePt`, `phi5Pt`, `pt1 a b`) on $E_A \to E_A$ -/

/-- Helper to reduce polynomial identities in `Polynomial K` via integer scaling and
`C s5K ^ 2 = 5`, `C iK ^ 2 = -1`. -/
private lemma C_s5K_sq : (C s5K : Polynomial K) ^ 2 = 5 := by
  rw [← map_pow, s5K_sq, map_ofNat]
private lemma C_s5K_cube : (C s5K : Polynomial K) ^ 3 = 5 * C s5K := by
  rw [pow_succ', C_s5K_sq]; ring
private lemma C_iK_sq : (C iK : Polynomial K) ^ 2 = -1 := by
  rw [← map_pow, iK_sq, map_neg, map_one]

private lemma poly_natCast_ne_zero {n : ℕ} (hn : n ≠ 0) : ((n : ℕ) : Polynomial K) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial K => (p.coeff 0).re.re) h0
  simp at hc
  exact hn hc

private lemma C_scale_eq (m : ℕ) (x : K) (a b c d : ℤ)
    (h : (m : K) * x = (a : K) + (b : K) * s5K + (c : K) * iK + (d : K) * iK * s5K) :
    (m : Polynomial K) * C x =
      (a : Polynomial K) + (b : Polynomial K) * C s5K + (c : Polynomial K) * C iK +
        (d : Polynomial K) * C iK * C s5K := by
  rw [show (m : Polynomial K) = C (m : K) from (map_natCast C m).symm, ← map_mul, h]
  simp only [map_add, map_mul, map_intCast]

private lemma deriv_ofNat_mul (m : ℕ) [m.AtLeastTwo] (P : Polynomial K) :
    Polynomial.derivative ((OfNat.ofNat m : Polynomial K) * P) =
      (OfNat.ofNat m : Polynomial K) * Polynomial.derivative P := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add]

/-- Helper: build `K` element `a + b*s5 + c*i + d*i*s5` cleanly. -/
def mkK (a b c d : ℚ) : K := ⟨⟨a, b⟩, ⟨c, d⟩⟩

private lemma isHalfOK_mkK {a b c d : ℤ} {k : ℕ} :
    isHalfOK (mkK ((a : ℚ) / 2 ^ k) ((b : ℚ) / 2 ^ k) ((c : ℚ) / 2 ^ k) ((d : ℚ) / 2 ^ k)) := by
  refine ⟨k, ⟨⟨a, b⟩, ⟨c, d⟩⟩, ?_⟩
  have h2k : (2 : K) ^ k = mkK (2 ^ k) 0 0 0 := by
    induction k with
    | zero => ext <;> simp [mkK]
    | succ k ih => rw [pow_succ, ih]; ext <;> simp [mkK, pow_succ]
  rw [eq_div_iff (pow_ne_zero k two_ne_zero_K), h2k]
  ext <;> simp [mkK, OK.toK]

private lemma isHalfOK_mkK_rat (q1 q2 q3 q4 : ℚ) (k : ℕ) (a b c d : ℤ)
    (h1 : q1 = (a : ℚ) / 2 ^ k) (h2 : q2 = (b : ℚ) / 2 ^ k)
    (h3 : q3 = (c : ℚ) / 2 ^ k) (h4 : q4 = (d : ℚ) / 2 ^ k) :
    isHalfOK (mkK q1 q2 q3 q4) := by
  rw [h1, h2, h3, h4]
  exact isHalfOK_mkK

/-- Generator $P_1 = (z, y_A)$ on $E_A \to E_A$ (pullback $1 \cdot L_A$, height $2$). -/
noncomputable def onePt : Pt srcA where
  X := PowerSeries.X
  Y := yA_PS
  hX0 := by simp
  hY0 := constantCoeff_yA_PS
  hcurve := yA_PS_sq_curve
  hX_odd := isOddPS_X
  hY_even := isEvenPS_yA_PS
  hX_half := isHalfOKPS_X
  hY_half := isHalfOKPS_yA_PS
  qX := QuadF.ofRat srcA (algebraMap (Polynomial K) (RatFunc K) X)
  qY := QuadF.y srcA
  hX_match := MatchesQuadF_ofRat MatchesPS_X
  hY_match := MatchesQuadF_y srcA
  par := false
  hpar := ⟨rfl, rfl⟩

/-- Degree-5 CM endomorphism $[i\sqrt{5}]$ on $E_A : Y^2 = 1 - 2 X^2 + A X^4$. -/
noncomputable def N5_poly : Polynomial K :=
  C (mkK 0 0 0 1) * X + C (mkK 0 0 (-5 / 2) (-1 / 2)) * X ^ 3 + C (mkK 0 0 (1 / 2) (1 / 4)) * X ^ 5

noncomputable def D5_poly : Polynomial K :=
  1 + C (mkK (-5 / 2) (-1 / 2) 0 0) * X ^ 2 + C (mkK (5 / 4) (1 / 2) 0 0) * X ^ 4

noncomputable def W5_poly : Polynomial K :=
  1 + C (mkK 1 (-1) 0 0) * X ^ 2 + C (mkK 0 (1 / 2) 0 0) * X ^ 4 +
    C (mkK (-3 / 4) (-1 / 4) 0 0) * X ^ 6 + C (mkK (9 / 16) (1 / 4) 0 0) * X ^ 8

lemma D5_poly_eval_zero : D5_poly.eval 0 = 1 := by simp [D5_poly]

private lemma C_mkK_one (a b c d : ℤ) :
    C (mkK a b c d) =
      (a : Polynomial K) + (b : Polynomial K) * C s5K + (c : Polynomial K) * C iK +
        (d : Polynomial K) * C iK * C s5K := by
  have h := C_scale_eq 1 (mkK a b c d) a b c d (by
    ext <;> simp [mkK, s5K, s5OK, iK, iOK, OK.toK])
  simpa only [Nat.cast_one, one_mul] using h

private lemma C_mkK_scale (m : ℕ) [m.AtLeastTwo] (q1 q2 q3 q4 : ℚ) (a b c d : ℤ)
    (h1 : (m : ℚ) * q1 = a) (h2 : (m : ℚ) * q2 = b)
    (h3 : (m : ℚ) * q3 = c) (h4 : (m : ℚ) * q4 = d) :
    (OfNat.ofNat m : Polynomial K) * C (mkK q1 q2 q3 q4) =
      (a : Polynomial K) + (b : Polynomial K) * C s5K + (c : Polynomial K) * C iK +
        (d : Polynomial K) * C iK * C s5K := by
  rw [← Nat.cast_ofNat]
  exact C_scale_eq m (mkK q1 q2 q3 q4) a b c d (by
    ext <;> simp [mkK, s5K, s5OK, iK, iOK, OK.toK] <;> linarith)

private lemma four_mul_C_AK : (4 : Polynomial K) * C AK = 2 + C s5K := by
  have h := C_scale_eq 4 AK 2 1 0 0 (by
    ext <;> simp [AK, s5K, s5OK, iK, iOK, OK.toK]; norm_num)
  simpa using h

private lemma C_four_AbarK_int : (C (4 * AbarK) : Polynomial K) = 2 - C s5K := by
  have h := C_scale_eq 1 (4 * AbarK) 2 (-1) 0 0 (by
    ext <;> simp [AbarK, s5K, s5OK, iK, iOK, OK.toK] <;> norm_num)
  simpa [sub_eq_add_neg] using h

private lemma four_mul_Q_A_poly :
    (4 : Polynomial K) * Q_A_poly = 4 - 8 * X ^ 2 + (2 + C s5K) * X ^ 4 := by
  calc (4 : Polynomial K) * Q_A_poly
      = 4 - 8 * X ^ 2 + ((4 : Polynomial K) * C AK) * X ^ 4 := by simp only [Q_A_poly]; ring
    _ = 4 - 8 * X ^ 2 + (2 + C s5K) * X ^ 4 := by rw [four_mul_C_AK]

private lemma four_mul_N5_poly :
    (4 : Polynomial K) * N5_poly =
      C iK * (4 * C s5K * X + (-10 - 2 * C s5K) * X ^ 3 + (2 + C s5K) * X ^ 5) := by
  have h1 := C_mkK_scale 4 0 0 0 1 0 0 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := C_mkK_scale 4 0 0 (-5 / 2) (-1 / 2) 0 0 (-10) (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := C_mkK_scale 4 0 0 (1 / 2) (1 / 4) 0 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc (4 : Polynomial K) * N5_poly
      = ((4 : Polynomial K) * C (mkK 0 0 0 1)) * X +
        ((4 : Polynomial K) * C (mkK 0 0 (-5 / 2) (-1 / 2))) * X ^ 3 +
        ((4 : Polynomial K) * C (mkK 0 0 (1 / 2) (1 / 4))) * X ^ 5 := by simp only [N5_poly]; ring
    _ = _ := by rw [h1, h2, h3]; push_cast; ring

private lemma four_mul_D5_poly :
    (4 : Polynomial K) * D5_poly =
      4 + (-10 - 2 * C s5K) * X ^ 2 + (5 + 2 * C s5K) * X ^ 4 := by
  have h1 := C_mkK_scale 4 (-5 / 2) (-1 / 2) 0 0 (-10) (-2) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := C_mkK_scale 4 (5 / 4) (1 / 2) 0 0 5 2 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc (4 : Polynomial K) * D5_poly
      = 4 + ((4 : Polynomial K) * C (mkK (-5 / 2) (-1 / 2) 0 0)) * X ^ 2 +
        ((4 : Polynomial K) * C (mkK (5 / 4) (1 / 2) 0 0)) * X ^ 4 := by simp only [D5_poly]; ring
    _ = _ := by rw [h1, h2]; push_cast; ring

private lemma sixteen_mul_W5_poly :
    (16 : Polynomial K) * W5_poly =
      16 + (16 - 16 * C s5K) * X ^ 2 + 8 * C s5K * X ^ 4 +
        (-12 - 4 * C s5K) * X ^ 6 + (9 + 4 * C s5K) * X ^ 8 := by
  have h1 := C_mkK_scale 16 1 (-1) 0 0 16 (-16) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := C_mkK_scale 16 0 (1 / 2) 0 0 0 8 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := C_mkK_scale 16 (-3 / 4) (-1 / 4) 0 0 (-12) (-4) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := C_mkK_scale 16 (9 / 16) (1 / 4) 0 0 9 4 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc (16 : Polynomial K) * W5_poly
      = 16 + ((16 : Polynomial K) * C (mkK 1 (-1) 0 0)) * X ^ 2 +
        ((16 : Polynomial K) * C (mkK 0 (1 / 2) 0 0)) * X ^ 4 +
        ((16 : Polynomial K) * C (mkK (-3 / 4) (-1 / 4) 0 0)) * X ^ 6 +
        ((16 : Polynomial K) * C (mkK (9 / 16) (1 / 4) 0 0)) * X ^ 8 := by simp only [W5_poly]; ring
    _ = _ := by rw [h1, h2, h3, h4]; push_cast; ring

lemma phi5_curve_poly :
    W5_poly ^ 2 * Q_A_poly = D5_poly ^ 4 - 2 * N5_poly ^ 2 * D5_poly ^ 2 + C AK * N5_poly ^ 4 := by
  apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (1024 : ℕ) ≠ 0))
  have hL : ((1024 : ℕ) : Polynomial K) * (W5_poly ^ 2 * Q_A_poly) =
      (16 * W5_poly) ^ 2 * (4 * Q_A_poly) := by push_cast; ring
  have hR : ((1024 : ℕ) : Polynomial K) *
      (D5_poly ^ 4 - 2 * N5_poly ^ 2 * D5_poly ^ 2 + C AK * N5_poly ^ 4) =
      4 * (4 * D5_poly) ^ 4 - 8 * (4 * N5_poly) ^ 2 * (4 * D5_poly) ^ 2 +
        (4 * C AK) * (4 * N5_poly) ^ 4 := by push_cast; ring
  rw [hL, hR, sixteen_mul_W5_poly, four_mul_Q_A_poly, four_mul_D5_poly, four_mul_N5_poly, four_mul_C_AK]
  set s : Polynomial K := C s5K
  have hs2 : s ^ 2 = 5 := C_s5K_sq
  have hs3 : s ^ 3 = 5 * s := by rw [pow_succ', hs2]; ring
  have hs4 : s ^ 4 = 25 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
  have hs5 : s ^ 5 = 25 * s := by rw [pow_succ', hs4]; ring
  have hi2 : (C iK : Polynomial K) ^ 2 = -1 := C_iK_sq
  have hi4 : (C iK : Polynomial K) ^ 4 = 1 := by rw [show (C iK : Polynomial K) ^ 4 = ((C iK : Polynomial K) ^ 2) ^ 2 by ring, hi2]; norm_num
  rw [mul_pow (C iK), mul_pow (C iK), hi2, hi4]
  ring_nf
  simp only [hs2, hs3, hs4, hs5]
  ring

lemma phi5_pullback_poly :
    Polynomial.derivative N5_poly * D5_poly - N5_poly * Polynomial.derivative D5_poly =
      C is5K * W5_poly := by
  apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (16 : ℕ) ≠ 0))
  have hL : ((16 : ℕ) : Polynomial K) *
      (Polynomial.derivative N5_poly * D5_poly - N5_poly * Polynomial.derivative D5_poly) =
      Polynomial.derivative (4 * N5_poly) * (4 * D5_poly) -
        (4 * N5_poly) * Polynomial.derivative (4 * D5_poly) := by
    rw [deriv_ofNat_mul 4, deriv_ofNat_mul 4]; push_cast; ring
  have hR : ((16 : ℕ) : Polynomial K) * (C is5K * W5_poly) = C iK * C s5K * (16 * W5_poly) := by
    rw [is5K_eq, map_mul]; push_cast; ring
  have hdN : Polynomial.derivative (4 * N5_poly) =
      C iK * (4 * C s5K + 3 * (-10 - 2 * C s5K) * X ^ 2 + 5 * (2 + C s5K) * X ^ 4) := by
    rw [four_mul_N5_poly]
    have hd1 : Polynomial.derivative (4 * C s5K : Polynomial K) = 0 := by
      rw [deriv_ofNat_mul 4, Polynomial.derivative_C, mul_zero]
    have hd2 : Polynomial.derivative (-10 - 2 * C s5K : Polynomial K) = 0 := by
      rw [map_sub, map_neg, Polynomial.derivative_ofNat, deriv_ofNat_mul 2, Polynomial.derivative_C, mul_zero, neg_zero, sub_self]
    have hd3 : Polynomial.derivative (2 + C s5K : Polynomial K) = 0 := by
      rw [map_add, Polynomial.derivative_ofNat, Polynomial.derivative_C, add_zero]
    simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, hd1, hd2, hd3, zero_mul, zero_add, mul_one,
      Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
    ring
  have hdD : Polynomial.derivative (4 * D5_poly) =
      2 * (-10 - 2 * C s5K) * X + 4 * (5 + 2 * C s5K) * X ^ 3 := by
    rw [four_mul_D5_poly]
    have hd2 : Polynomial.derivative (-10 - 2 * C s5K : Polynomial K) = 0 := by
      rw [map_sub, map_neg, Polynomial.derivative_ofNat, deriv_ofNat_mul 2, Polynomial.derivative_C, mul_zero, neg_zero, sub_self]
    have hd3 : Polynomial.derivative (5 + 2 * C s5K : Polynomial K) = 0 := by
      rw [map_add, Polynomial.derivative_ofNat, deriv_ofNat_mul 2, Polynomial.derivative_C, mul_zero, add_zero]
    simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_X_pow, hd2, hd3, zero_mul, zero_add,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
    ring
  rw [hL, hR, hdN, hdD, four_mul_N5_poly, four_mul_D5_poly, sixteen_mul_W5_poly]
  set s : Polynomial K := C s5K
  have hs2 : s ^ 2 = 5 := C_s5K_sq
  ring_nf
  simp only [hs2]
  ring

lemma isCoprime_N5_D5 : IsCoprime N5_poly D5_poly := by
  set U : Polynomial K := C (mkK 0 0 (-65 / 32) (-35 / 32)) * X + C (mkK 0 0 (165 / 64) (75 / 64)) * X ^ 3
  set V : Polynomial K := 1 + C (mkK (-95 / 32) (-49 / 32) 0 0) * X ^ 2 + C (mkK (75 / 64) (33 / 64) 0 0) * X ^ 4
  refine ⟨U, V, ?_⟩
  apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (256 : ℕ) ≠ 0))
  have hL : ((256 : ℕ) : Polynomial K) * (U * N5_poly + V * D5_poly) =
      (64 * U) * (4 * N5_poly) + (64 * V) * (4 * D5_poly) := by push_cast; ring
  have h64U : (64 : Polynomial K) * U =
      C iK * ((-130 - 70 * C s5K) * X + (165 + 75 * C s5K) * X ^ 3) := by
    have h1 := C_mkK_scale 64 0 0 (-65 / 32) (-35 / 32) 0 0 (-130) (-70) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := C_mkK_scale 64 0 0 (165 / 64) (75 / 64) 0 0 165 75 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (64 : Polynomial K) * U
        = ((64 : Polynomial K) * C (mkK 0 0 (-65 / 32) (-35 / 32))) * X +
          ((64 : Polynomial K) * C (mkK 0 0 (165 / 64) (75 / 64))) * X ^ 3 := by simp only [U]; ring
      _ = _ := by rw [h1, h2]; push_cast; ring
  have h64V : (64 : Polynomial K) * V =
      64 + (-190 - 98 * C s5K) * X ^ 2 + (75 + 33 * C s5K) * X ^ 4 := by
    have h1 := C_mkK_scale 64 (-95 / 32) (-49 / 32) 0 0 (-190) (-98) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := C_mkK_scale 64 (75 / 64) (33 / 64) 0 0 75 33 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (64 : Polynomial K) * V
        = 64 + ((64 : Polynomial K) * C (mkK (-95 / 32) (-49 / 32) 0 0)) * X ^ 2 +
          ((64 : Polynomial K) * C (mkK (75 / 64) (33 / 64) 0 0)) * X ^ 4 := by simp only [V]; ring
      _ = _ := by rw [h1, h2]; push_cast; ring
  rw [hL, mul_one, h64U, h64V, four_mul_N5_poly, four_mul_D5_poly]
  set s : Polynomial K := C s5K
  have hs2 : s ^ 2 = 5 := C_s5K_sq
  have hi2 : (C iK : Polynomial K) ^ 2 = -1 := C_iK_sq
  ring_nf
  simp only [hs2, hi2]
  ring

private lemma coeff_coe_deriv (P : Polynomial K) :
    PowerSeries.derivative (R := K) (P : PowerSeries K) = (Polynomial.derivative P : PowerSeries K) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_derivative]

private lemma isHalfOKPS_of_poly {P : Polynomial K} (hP : ∀ k, isHalfOK (P.coeff k)) :
    isHalfOKPS (P : PowerSeries K) := fun n => by rw [Polynomial.coeff_coe]; exact hP n

private lemma isOddPS_of_poly {P : Polynomial K} (hP : ∀ k, k % 2 = 0 → P.coeff k = 0) :
    isOddPS (P : PowerSeries K) := fun n hn => by rw [Polynomial.coeff_coe]; exact hP n hn

private lemma isEvenPS_of_poly {P : Polynomial K} (hP : ∀ k, k % 2 = 1 → P.coeff k = 0) :
    isEvenPS (P : PowerSeries K) := fun n hn => by rw [Polynomial.coeff_coe]; exact hP n hn

/-- Generator $P_2 = \phi_5$ (`[i*sqrt(5)]`) on $E_A \to E_A$ (pullback `is5K * LA`, height 10). -/
noncomputable def phi5Pt : Pt srcA :=
  have hD0 : PowerSeries.constantCoeff (D5_poly : PowerSeries K) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, D5_poly_eval_zero]
  let Di : PowerSeries K := psInvOfOne (D5_poly : PowerSeries K) hD0
  let X5 : PowerSeries K := (N5_poly : PowerSeries K) * Di
  let Y5 : PowerSeries K := (W5_poly : PowerSeries K) * Di ^ 2 * yA_PS
  have hDDi : (D5_poly : PowerSeries K) * Di = 1 := mul_psInvOfOne _ hD0
  have hN_half : isHalfOKPS (N5_poly : PowerSeries K) := by
    simp only [N5_poly, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X]
    exact isHalfOKPS_add
      (isHalfOKPS_add
        (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) isHalfOKPS_X)
        (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 1 0 0 (-5) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 3)))
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 2 0 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
        (isHalfOKPS_pow isHalfOKPS_X 5))
  have hD_half : isHalfOKPS (D5_poly : PowerSeries K) := by
    simp only [D5_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    exact isHalfOKPS_add
      (isHalfOKPS_add isHalfOKPS_one
        (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 1 (-5) (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 2)))
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 2 5 2 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
        (isHalfOKPS_pow isHalfOKPS_X 4))
  have hW_half : isHalfOKPS (W5_poly : PowerSeries K) := by
    simp only [W5_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    exact isHalfOKPS_add
      (isHalfOKPS_add
        (isHalfOKPS_add
          (isHalfOKPS_add isHalfOKPS_one
            (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 0 1 (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 2)))
          (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 1 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 4)))
        (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 2 (-3) (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 6)))
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 4 9 4 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
        (isHalfOKPS_pow isHalfOKPS_X 8))
  have hN_odd : isOddPS (N5_poly : PowerSeries K) := by
    apply isOddPS_of_poly; intro k hk
    simp only [N5_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hD_even : isEvenPS (D5_poly : PowerSeries K) := by
    apply isEvenPS_of_poly; intro k hk
    simp only [D5_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hW_even : isEvenPS (W5_poly : PowerSeries K) := by
    apply isEvenPS_of_poly; intro k hk
    simp only [W5_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  { X := X5
    Y := Y5
    hX0 := by simp [X5, N5_poly]
    hY0 := by simp [Y5, Di, W5_poly, constantCoeff_psInvOfOne, constantCoeff_yA_PS]
    hcurve := by
      have hpc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) phi5_curve_poly
      simp only [map_mul, map_pow, map_sub, map_add, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply] at hpc
      calc Y5 ^ 2 = ((W5_poly : PowerSeries K) ^ 2 * yA_PS ^ 2) * Di ^ 4 := by simp only [Y5]; ring
        _ = ((W5_poly : PowerSeries K) ^ 2 * (Q_A_poly : PowerSeries K)) * Di ^ 4 := by rw [yA_PS_sq]
        _ = ((D5_poly : PowerSeries K) ^ 4 - 2 * (N5_poly : PowerSeries K) ^ 2 * (D5_poly : PowerSeries K) ^ 2 +
              PowerSeries.C AK * (N5_poly : PowerSeries K) ^ 4) * Di ^ 4 := by
              rw [hpc]; simp only [Polynomial.coe_C]
        _ = ((D5_poly : PowerSeries K) * Di) ^ 4 -
              2 * ((N5_poly : PowerSeries K) * Di) ^ 2 * ((D5_poly : PowerSeries K) * Di) ^ 2 +
              PowerSeries.C AK * ((N5_poly : PowerSeries K) * Di) ^ 4 := by ring
        _ = curvePS X5 := by rw [hDDi]; simp only [curvePS, X5, one_pow, mul_one]
    hX_odd := isOddPS_mul_even hN_odd (isEvenPS_psInvOfOne hD0 hD_even)
    hY_even := isEvenPS_mul_even (isEvenPS_mul_even hW_even (isEvenPS_sq_of_even (isEvenPS_psInvOfOne hD0 hD_even))) isEvenPS_yA_PS
    hX_half := isHalfOKPS_mul hN_half (isHalfOKPS_psInvOfOne hD0 hD_half)
    hY_half := isHalfOKPS_mul (isHalfOKPS_mul hW_half (isHalfOKPS_pow (isHalfOKPS_psInvOfOne hD0 hD_half) 2)) isHalfOKPS_yA_PS
    qX := QuadF.ofRat srcA (algebraMap (Polynomial K) (RatFunc K) N5_poly /
      algebraMap (Polynomial K) (RatFunc K) D5_poly)
    qY := QuadF.ofRat srcA (algebraMap (Polynomial K) (RatFunc K) W5_poly /
      algebraMap (Polynomial K) (RatFunc K) D5_poly ^ 2) * QuadF.y srcA
    hX_match := MatchesQuadF_ofRat (by
      rw [div_eq_mul_inv]
      exact MatchesPS_mul (MatchesPS_poly N5_poly) (MatchesPS_inv (MatchesPS_poly D5_poly) hDDi))
    hY_match := MatchesQuadF_mul
      (MatchesQuadF_ofRat (by
        rw [div_eq_mul_inv, ← inv_pow]
        exact MatchesPS_mul (MatchesPS_poly W5_poly)
          (MatchesPS_pow (MatchesPS_inv (MatchesPS_poly D5_poly) hDDi) 2)))
      (MatchesQuadF_y srcA)
    par := false
    hpar := ⟨rfl, by rw [QuadF.mul_c0, QuadF.ofRat_c0, QuadF.y_c0, QuadF.ofRat_c1, QuadF.y_c1]; ring⟩ }

lemma subst_LA_onePt : PowerSeries.subst onePt.X LA = LA := by
  simp only [onePt]
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero PowerSeries.constantCoeff_X)]
  rw [finsum_eq_single _ n]
  · simp [PowerSeries.coeff_X_pow]
  · intro d hd; simp [PowerSeries.coeff_X_pow, Ne.symm hd]

lemma subst_LA_phi5Pt : PowerSeries.subst phi5Pt.X LA = PowerSeries.C is5K * LA := by
  have hD0 : PowerSeries.constantCoeff (D5_poly : PowerSeries K) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, D5_poly_eval_zero]
  set Di : PowerSeries K := psInvOfOne (D5_poly : PowerSeries K) hD0
  have hDDi : (D5_poly : PowerSeries K) * Di = 1 := mul_psInvOfOne _ hD0
  have hd_phi : PowerSeries.derivative (R := K) phi5Pt.X =
      PowerSeries.C is5K * (W5_poly : PowerSeries K) * Di ^ 2 := by
    have h1 := derivative_mul_inv (N := (N5_poly : PowerSeries K)) hDDi
    change PowerSeries.derivative (R := K) phi5Pt.X = _ at h1
    rw [h1, coeff_coe_deriv, coeff_coe_deriv]
    have hp := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) phi5_pullback_poly
    simp only [map_sub, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C] at hp
    rw [hp]
  have hd_eq : PowerSeries.derivative (R := K) (PowerSeries.subst phi5Pt.X LA - PowerSeries.C is5K * LA) = 0 := by
    have hmul_y := derivative_subst_LA_mul phi5Pt.hX0 phi5Pt.hY0 phi5Pt.hcurve
    have hmul_rhs : PowerSeries.derivative (R := K) (PowerSeries.C is5K * LA) * phi5Pt.Y =
        PowerSeries.derivative (R := K) phi5Pt.X := by
      rw [ps_deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add, derivative_LA, hd_phi]
      change PowerSeries.C is5K * LA' * ((W5_poly : PowerSeries K) * Di ^ 2 * yA_PS) = _
      calc PowerSeries.C is5K * LA' * ((W5_poly : PowerSeries K) * Di ^ 2 * yA_PS)
          = PowerSeries.C is5K * (W5_poly : PowerSeries K) * Di ^ 2 * (yA_PS * LA') := by ring
        _ = PowerSeries.C is5K * (W5_poly : PowerSeries K) * Di ^ 2 := by rw [yA_PS_mul_LA', mul_one]
    have hprod0 : PowerSeries.derivative (R := K)
        (PowerSeries.subst phi5Pt.X LA - PowerSeries.C is5K * LA) * phi5Pt.Y = 0 := by
      rw [map_sub, sub_mul, hmul_y, hmul_rhs, sub_self]
    have hyinv := mul_psInvOfOne phi5Pt.Y phi5Pt.hY0
    calc PowerSeries.derivative (R := K) (PowerSeries.subst phi5Pt.X LA - PowerSeries.C is5K * LA)
        = (PowerSeries.derivative (R := K) (PowerSeries.subst phi5Pt.X LA - PowerSeries.C is5K * LA) *
            phi5Pt.Y) * psInvOfOne phi5Pt.Y phi5Pt.hY0 := by rw [mul_assoc, hyinv, mul_one]
      _ = 0 := by rw [hprod0, zero_mul]
  have hconst := powerSeries_eq_C_of_deriv_eq_zero hd_eq
  have hc0 : PowerSeries.constantCoeff (PowerSeries.subst phi5Pt.X LA - PowerSeries.C is5K * LA) = 0 := by
    rw [map_sub, map_mul, ps_constantCoeff_subst_zero phi5Pt.hX0, constantCoeff_LA, mul_zero, sub_self]
  rw [hc0, map_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- Conjecture 1 CM endomorphism point $a \cdot P_1 + b \cdot \phi_5$ on $E_A$. -/
noncomputable def pt1 (a b : ℤ) : Pt srcA :=
  addPt (zsmulPt a onePt) (zsmulPt b phi5Pt)

lemma subst_LA_pt1 (a b : ℤ) :
    PowerSeries.subst (pt1 a b).X LA = PowerSeries.C ((a : K) + (b : K) * is5K) * LA := by
  simp only [pt1, subst_LA_addPt, subst_LA_zsmulPt, subst_LA_onePt, subst_LA_phi5Pt,
    map_add, map_mul]
  ring

lemma pt1_par (a b : ℤ) : (pt1 a b).par = decide ((a + b) % 2 = 0) := by
  have hns : ∀ (n : ℕ) (P : Pt srcA), P.par = false → (nsmulPt n P).par = decide (n % 2 = 0) := by
    intro n P hP
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [nsmulPt, addPt, ih, hP]
      cases h : n % 2 with
      | zero => simp [show (n + 1) % 2 = 1 by omega]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; simp [show (n + 1) % 2 = 0 by omega]
  have hzs : ∀ (m : ℤ) (P : Pt srcA), P.par = false → (zsmulPt m P).par = decide (m % 2 = 0) := by
    intro m P hP
    cases m with
    | ofNat n =>
      rw [zsmulPt, hns n P hP]
      congr 1; apply propext
      rw [Int.ofNat_eq_natCast, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod,
        Int.natCast_eq_zero]
    | negSucc n =>
      simp only [zsmulPt, negPt, hns (n + 1) P hP]
      have : (Int.negSucc n) % 2 = 0 ↔ (n + 1) % 2 = 0 := by omega
      simp [this]
  have h1 : (zsmulPt a onePt).par = decide (a % 2 = 0) := hzs a onePt rfl
  have h2 : (zsmulPt b phi5Pt).par = decide (b % 2 = 0) := hzs b phi5Pt rfl
  simp only [pt1, addPt, h1, h2]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [ha, hb, show (a + b) % 2 = (a % 2 + b % 2) % 2 by omega]

lemma rfHeight_pt1_zero_zero : rfHeight (pt1 0 0).sqRat = 0 := by
  have h : (pt1 0 0).sqRat = (zeroPt srcA).sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by simp [subst_LA_pt1, subst_LA_zeroPt])
  rw [h]; simp [zeroPt, Pt.sqRat, rfHeight]

lemma rfHeight_pt1_one_zero : rfHeight (pt1 1 0).sqRat = 2 := by
  have h : (pt1 1 0).sqRat = onePt.sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by simp [subst_LA_pt1, subst_LA_onePt])
  rw [h]
  have hsq : onePt.sqRat = algebraMap (Polynomial K) (RatFunc K) (X ^ 2) /
      algebraMap (Polynomial K) (RatFunc K) 1 := by
    simp [onePt, Pt.sqRat, sq]
  rw [hsq, rfHeight_div_of_isCoprime one_ne_zero isCoprime_one_right]
  simp

lemma rfHeight_pt1_zero_one : rfHeight (pt1 0 1).sqRat = 10 := by
  have h : (pt1 0 1).sqRat = phi5Pt.sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by simp [subst_LA_pt1, subst_LA_phi5Pt])
  rw [h]
  have hsq : phi5Pt.sqRat = algebraMap (Polynomial K) (RatFunc K) (N5_poly ^ 2) /
      algebraMap (Polynomial K) (RatFunc K) (D5_poly ^ 2) := by
    unfold Pt.sqRat
    dsimp only [phi5Pt]
    rw [← map_pow, QuadF.ofRat_c0, div_pow, map_pow, map_pow]
  have hD_ne : D5_poly ≠ 0 := fun h0 => by
    have := D5_poly_eval_zero; rw [h0] at this; simp at this
  have hN_deg : N5_poly.natDegree = 5 := by
    have hlc : N5_poly.coeff 5 ≠ 0 := by
      intro h0; have := congrArg (fun z : K => z.im.re) h0
      simp [N5_poly, mkK] at this
    have hle : N5_poly.natDegree ≤ 5 := by
      simp only [N5_poly]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  have hD_deg : D5_poly.natDegree ≤ 4 := by
    simp only [D5_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hN_ne : N5_poly ≠ 0 := fun h0 => by rw [h0] at hN_deg; simp at hN_deg
  rw [hsq, rfHeight_div_of_isCoprime (pow_ne_zero 2 hD_ne) (isCoprime_N5_D5.pow)]
  rw [Polynomial.natDegree_pow' (by simp [hN_ne]), hN_deg]
  have : (D5_poly ^ 2).natDegree ≤ 8 := le_trans Polynomial.natDegree_pow_le (by omega)
  omega

lemma rfHeight_pt1_one_one : rfHeight (pt1 1 1).sqRat = 12 := by
  have h : (pt1 1 1).sqRat = (addPt onePt phi5Pt).sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by
      simp only [subst_LA_pt1, subst_LA_addPt, subst_LA_onePt, subst_LA_phi5Pt, Int.cast_one,
        one_mul, map_add, map_one]; ring)
  rw [h]
  set Nsum : Polynomial K :=
    C (mkK 1 0 0 1) * X + C (mkK 0 (-1) (-2) (-1)) * X ^ 3 + C (mkK (1 / 2) (1 / 4) (5 / 4) (1 / 2)) * X ^ 5
  set Hsum : Polynomial K :=
    1 + C (mkK (-3 / 2) (-1 / 2) (1 / 2) (1 / 2)) * X ^ 2 + C (mkK (1 / 2) (1 / 4) 0 0) * X ^ 4
  set gsd : Polynomial K :=
    1 + C (mkK (-3 / 2) (-1 / 2) (-1 / 2) (-1 / 2)) * X ^ 2 + C (mkK (1 / 2) (1 / 4) 0 0) * X ^ 4
  set s : Polynomial K := C s5K
  set ii : Polynomial K := C iK
  have h4Nsum : (4 : Polynomial K) * Nsum =
      (4 + 4 * ii * s) * X + (-4 * s - 8 * ii - 4 * ii * s) * X ^ 3 +
        (2 + s + 5 * ii + 2 * ii * s) * X ^ 5 := by
    have h1 := C_mkK_scale 4 1 0 0 1 4 0 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := C_mkK_scale 4 0 (-1) (-2) (-1) 0 (-4) (-8) (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 := C_mkK_scale 4 (1 / 2) (1 / 4) (5 / 4) (1 / 2) 2 1 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (4 : Polynomial K) * Nsum
        = ((4 : Polynomial K) * C (mkK 1 0 0 1)) * X +
          ((4 : Polynomial K) * C (mkK 0 (-1) (-2) (-1))) * X ^ 3 +
          ((4 : Polynomial K) * C (mkK (1 / 2) (1 / 4) (5 / 4) (1 / 2))) * X ^ 5 := by simp only [Nsum]; ring
      _ = _ := by rw [h1, h2, h3]; push_cast; ring
  have h4Hsum : (4 : Polynomial K) * Hsum =
      4 + (-6 - 2 * s + 2 * ii + 2 * ii * s) * X ^ 2 + (2 + s) * X ^ 4 := by
    have h1 := C_mkK_scale 4 (-3 / 2) (-1 / 2) (1 / 2) (1 / 2) (-6) (-2) 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := C_mkK_scale 4 (1 / 2) (1 / 4) 0 0 2 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (4 : Polynomial K) * Hsum
        = 4 + ((4 : Polynomial K) * C (mkK (-3 / 2) (-1 / 2) (1 / 2) (1 / 2))) * X ^ 2 +
          ((4 : Polynomial K) * C (mkK (1 / 2) (1 / 4) 0 0)) * X ^ 4 := by simp only [Hsum]; ring
      _ = _ := by rw [h1, h2]; push_cast; ring
  have h4gsd : (4 : Polynomial K) * gsd =
      4 + (-6 - 2 * s - 2 * ii - 2 * ii * s) * X ^ 2 + (2 + s) * X ^ 4 := by
    have h1 := C_mkK_scale 4 (-3 / 2) (-1 / 2) (-1 / 2) (-1 / 2) (-6) (-2) (-2) (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := C_mkK_scale 4 (1 / 2) (1 / 4) 0 0 2 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (4 : Polynomial K) * gsd
        = 4 + ((4 : Polynomial K) * C (mkK (-3 / 2) (-1 / 2) (-1 / 2) (-1 / 2))) * X ^ 2 +
          ((4 : Polynomial K) * C (mkK (1 / 2) (1 / 4) 0 0)) * X ^ 4 := by simp only [gsd]; ring
      _ = _ := by rw [h1, h2]; push_cast; ring
  have hnum_eq : X * W5_poly + N5_poly * D5_poly = gsd * Nsum := by
    apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (16 : ℕ) ≠ 0))
    have hL : ((16 : ℕ) : Polynomial K) * (X * W5_poly + N5_poly * D5_poly) =
        X * (16 * W5_poly) + (4 * N5_poly) * (4 * D5_poly) := by push_cast; ring
    have hR : ((16 : ℕ) : Polynomial K) * (gsd * Nsum) = (4 * gsd) * (4 * Nsum) := by push_cast; ring
    rw [hL, hR, sixteen_mul_W5_poly, four_mul_N5_poly, four_mul_D5_poly, h4gsd, h4Nsum]
    dsimp only [s, ii]
    ring_nf; simp only [C_s5K_sq, C_iK_sq]; ring
  have hden_eq : D5_poly ^ 2 - C AK * X ^ 2 * N5_poly ^ 2 = gsd * Q_A_poly * Hsum := by
    apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (64 : ℕ) ≠ 0))
    have hL : ((64 : ℕ) : Polynomial K) * (D5_poly ^ 2 - C AK * X ^ 2 * N5_poly ^ 2) =
        4 * (4 * D5_poly) ^ 2 - (4 * C AK) * X ^ 2 * (4 * N5_poly) ^ 2 := by push_cast; ring
    have hR : ((64 : ℕ) : Polynomial K) * (gsd * Q_A_poly * Hsum) =
        (4 * gsd) * (4 * Q_A_poly) * (4 * Hsum) := by push_cast; ring
    rw [hL, hR, four_mul_D5_poly, four_mul_C_AK, four_mul_N5_poly, h4gsd, four_mul_Q_A_poly, h4Hsum]
    dsimp only [s, ii]
    ring_nf; simp only [C_s5K_sq, C_s5K_cube, C_iK_sq]; ring
  have hcopQ : IsCoprime Nsum Q_A_poly := by
    set UQ : Polynomial K :=
      C (mkK (-23 / 8) (-3 / 2) (-23 / 8) (-3 / 2)) * X + C (mkK (9 / 4) 1 (9 / 4) 1) * X ^ 3
    set VQ : Polynomial K :=
      1 + C (mkK (-21 / 8) (-11 / 8) (83 / 8) (35 / 8)) * X ^ 2 +
        C (mkK (11 / 4) (5 / 4) (-29 / 4) (-13 / 4)) * X ^ 4
    refine ⟨UQ, VQ, ?_⟩
    apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (32 : ℕ) ≠ 0))
    have hL : ((32 : ℕ) : Polynomial K) * (UQ * Nsum + VQ * Q_A_poly) =
        (8 * UQ) * (4 * Nsum) + (8 * VQ) * (4 * Q_A_poly) := by push_cast; ring
    have h8UQ : (8 : Polynomial K) * UQ =
        (-23 - 12 * s - 23 * ii - 12 * ii * s) * X + (18 + 8 * s + 18 * ii + 8 * ii * s) * X ^ 3 := by
      have h1 := C_mkK_scale 8 (-23 / 8) (-3 / 2) (-23 / 8) (-3 / 2) (-23) (-12) (-23) (-12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := C_mkK_scale 8 (9 / 4) 1 (9 / 4) 1 18 8 18 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      calc (8 : Polynomial K) * UQ
          = ((8 : Polynomial K) * C (mkK (-23 / 8) (-3 / 2) (-23 / 8) (-3 / 2))) * X +
            ((8 : Polynomial K) * C (mkK (9 / 4) 1 (9 / 4) 1)) * X ^ 3 := by simp only [UQ]; ring
        _ = _ := by rw [h1, h2]; push_cast; ring
    have h8VQ : (8 : Polynomial K) * VQ =
        8 + (-21 - 11 * s + 83 * ii + 35 * ii * s) * X ^ 2 +
          (22 + 10 * s - 58 * ii - 26 * ii * s) * X ^ 4 := by
      have h1 := C_mkK_scale 8 (-21 / 8) (-11 / 8) (83 / 8) (35 / 8) (-21) (-11) 83 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := C_mkK_scale 8 (11 / 4) (5 / 4) (-29 / 4) (-13 / 4) 22 10 (-58) (-26) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      calc (8 : Polynomial K) * VQ
          = 8 + ((8 : Polynomial K) * C (mkK (-21 / 8) (-11 / 8) (83 / 8) (35 / 8))) * X ^ 2 +
            ((8 : Polynomial K) * C (mkK (11 / 4) (5 / 4) (-29 / 4) (-13 / 4))) * X ^ 4 := by simp only [VQ]; ring
        _ = _ := by rw [h1, h2]; push_cast; ring
    rw [hL, mul_one, h8UQ, h8VQ, h4Nsum, four_mul_Q_A_poly]
    dsimp only [s, ii]
    ring_nf; simp only [C_s5K_sq, C_iK_sq]; ring
  have hcopH : IsCoprime Nsum Hsum := by
    set UH : Polynomial K :=
      C (mkK (3 / 8) (3 / 16) (-1) (-1 / 2)) * X + C (mkK (-11 / 32) (-5 / 32) (7 / 32) (3 / 32)) * X ^ 3
    set VH : Polynomial K :=
      1 + C (mkK (-11 / 8) (-11 / 16) (-7 / 16) (-3 / 8)) * X ^ 2 +
        C (mkK (13 / 16) (3 / 8) (9 / 16) (1 / 4)) * X ^ 4
    refine ⟨UH, VH, ?_⟩
    apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (128 : ℕ) ≠ 0))
    have hL : ((128 : ℕ) : Polynomial K) * (UH * Nsum + VH * Hsum) =
        (32 * UH) * (4 * Nsum) + (32 * VH) * (4 * Hsum) := by push_cast; ring
    have h32UH : (32 : Polynomial K) * UH =
        (12 + 6 * s - 32 * ii - 16 * ii * s) * X + (-11 - 5 * s + 7 * ii + 3 * ii * s) * X ^ 3 := by
      have h1 := C_mkK_scale 32 (3 / 8) (3 / 16) (-1) (-1 / 2) 12 6 (-32) (-16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := C_mkK_scale 32 (-11 / 32) (-5 / 32) (7 / 32) (3 / 32) (-11) (-5) 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      calc (32 : Polynomial K) * UH
          = ((32 : Polynomial K) * C (mkK (3 / 8) (3 / 16) (-1) (-1 / 2))) * X +
            ((32 : Polynomial K) * C (mkK (-11 / 32) (-5 / 32) (7 / 32) (3 / 32))) * X ^ 3 := by simp only [UH]; ring
        _ = _ := by rw [h1, h2]; push_cast; ring
    have h32VH : (32 : Polynomial K) * VH =
        32 + (-44 - 22 * s - 14 * ii - 12 * ii * s) * X ^ 2 +
          (26 + 12 * s + 18 * ii + 8 * ii * s) * X ^ 4 := by
      have h1 := C_mkK_scale 32 (-11 / 8) (-11 / 16) (-7 / 16) (-3 / 8) (-44) (-22) (-14) (-12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := C_mkK_scale 32 (13 / 16) (3 / 8) (9 / 16) (1 / 4) 26 12 18 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      calc (32 : Polynomial K) * VH
          = 32 + ((32 : Polynomial K) * C (mkK (-11 / 8) (-11 / 16) (-7 / 16) (-3 / 8))) * X ^ 2 +
            ((32 : Polynomial K) * C (mkK (13 / 16) (3 / 8) (9 / 16) (1 / 4))) * X ^ 4 := by simp only [VH]; ring
        _ = _ := by rw [h1, h2]; push_cast; ring
    rw [hL, mul_one, h32UH, h32VH, h4Nsum, h4Hsum]
    dsimp only [s, ii]
    ring_nf; simp only [C_s5K_sq, C_iK_sq]; ring
  have hgsd_ne : gsd ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [gsd] at this
  have hQA_ne : Q_A_poly ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [Q_A_poly] at this
  have hH_ne : Hsum ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [Hsum] at this
  have hD5_ne : D5_poly ≠ 0 := fun h0 => by
    have := D5_poly_eval_zero; rw [h0] at this; simp at this
  -- Compute (addPt onePt phi5Pt).sqRat = Nsum^2 / (Q_A_poly * Hsum^2)!
  have hsq_eq : (addPt onePt phi5Pt).sqRat =
      algebraMap (Polynomial K) (RatFunc K) (Nsum ^ 2) /
        algebraMap (Polynomial K) (RatFunc K) (Q_A_poly * Hsum ^ 2) := by
    have haD5 : algebraMap (Polynomial K) (RatFunc K) D5_poly ≠ 0 := fun h0 =>
      hD5_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
    have haG : algebraMap (Polynomial K) (RatFunc K) gsd ≠ 0 := fun h0 =>
      hgsd_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
    have haQ : algebraMap (Polynomial K) (RatFunc K) Q_A_poly ≠ 0 := fun h0 =>
      hQA_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
    have haH : algebraMap (Polynomial K) (RatFunc K) Hsum ≠ 0 := fun h0 =>
      hH_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
    have hqX_eq : (addPt onePt phi5Pt).qX =
        QuadF.ofRat srcA (algebraMap (Polynomial K) (RatFunc K) Nsum /
          (algebraMap (Polynomial K) (RatFunc K) Q_A_poly * algebraMap (Polynomial K) (RatFunc K) Hsum)) *
          QuadF.y srcA := by
      have hnum_r := congrArg (algebraMap (Polynomial K) (RatFunc K)) hnum_eq
      have hden_r := congrArg (algebraMap (Polynomial K) (RatFunc K)) hden_eq
      simp only [map_add, map_sub, map_mul, map_pow] at hnum_r hden_r
      have hden_ne : (1 - algebraMap (Polynomial K) (RatFunc K) (C AK) *
          algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
          (algebraMap (Polynomial K) (RatFunc K) N5_poly / algebraMap (Polynomial K) (RatFunc K) D5_poly) ^ 2) ≠ 0 := by
        intro h0
        have h1 : (algebraMap (Polynomial K) (RatFunc K) D5_poly ^ 2 -
            algebraMap (Polynomial K) (RatFunc K) (C AK) * algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
            algebraMap (Polynomial K) (RatFunc K) N5_poly ^ 2) = 0 := by
          have := congrArg (· * algebraMap (Polynomial K) (RatFunc K) D5_poly ^ 2) h0
          simp only [zero_mul] at this
          rw [← this]; field_simp [haD5]
        rw [hden_r] at h1
        exact mul_ne_zero (mul_ne_zero haG haQ) haH h1
      have hqD_eq : (1 - AQuadF srcA * onePt.qX ^ 2 * phi5Pt.qX ^ 2 : QuadF srcA) =
          QuadF.ofRat srcA (1 - algebraMap (Polynomial K) (RatFunc K) (C AK) *
            algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
            (algebraMap (Polynomial K) (RatFunc K) N5_poly /
              algebraMap (Polynomial K) (RatFunc K) D5_poly) ^ 2) := by
        simp only [AQuadF, onePt, phi5Pt, map_sub, map_one, map_mul, map_pow]
      have hqD_ne : (1 - AQuadF srcA * onePt.qX ^ 2 * phi5Pt.qX ^ 2 : QuadF srcA) ≠ 0 := by
        rw [hqD_eq]; intro h0; exact hden_ne (congrArg QuadF.c0 h0)
      change (onePt.qX * phi5Pt.qY + phi5Pt.qX * onePt.qY) /
        (1 - AQuadF srcA * onePt.qX ^ 2 * phi5Pt.qX ^ 2) = _
      rw [div_eq_iff hqD_ne, hqD_eq]
      have hLHS : onePt.qX * phi5Pt.qY + phi5Pt.qX * onePt.qY =
          QuadF.ofRat srcA (algebraMap (Polynomial K) (RatFunc K) X *
              (algebraMap (Polynomial K) (RatFunc K) W5_poly /
                algebraMap (Polynomial K) (RatFunc K) D5_poly ^ 2) +
            algebraMap (Polynomial K) (RatFunc K) N5_poly /
              algebraMap (Polynomial K) (RatFunc K) D5_poly) * QuadF.y srcA := by
        simp only [onePt, phi5Pt, map_add, map_mul]; ring
      have hRHS : QuadF.ofRat srcA (algebraMap (Polynomial K) (RatFunc K) Nsum /
            (algebraMap (Polynomial K) (RatFunc K) Q_A_poly * algebraMap (Polynomial K) (RatFunc K) Hsum)) *
          QuadF.y srcA *
          QuadF.ofRat srcA (1 - algebraMap (Polynomial K) (RatFunc K) (C AK) *
            algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
            (algebraMap (Polynomial K) (RatFunc K) N5_poly /
              algebraMap (Polynomial K) (RatFunc K) D5_poly) ^ 2) =
          QuadF.ofRat srcA (algebraMap (Polynomial K) (RatFunc K) Nsum /
              (algebraMap (Polynomial K) (RatFunc K) Q_A_poly * algebraMap (Polynomial K) (RatFunc K) Hsum) *
            (1 - algebraMap (Polynomial K) (RatFunc K) (C AK) *
              algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
              (algebraMap (Polynomial K) (RatFunc K) N5_poly /
                algebraMap (Polynomial K) (RatFunc K) D5_poly) ^ 2)) * QuadF.y srcA := by
        rw [map_mul]; ring
      rw [hLHS, hRHS]; congr 2
      field_simp [haD5, haQ, haH]
      have hcalc : (algebraMap (Polynomial K) (RatFunc K) X * algebraMap (Polynomial K) (RatFunc K) W5_poly +
              algebraMap (Polynomial K) (RatFunc K) N5_poly * algebraMap (Polynomial K) (RatFunc K) D5_poly) *
            (algebraMap (Polynomial K) (RatFunc K) Q_A_poly * algebraMap (Polynomial K) (RatFunc K) Hsum) =
          algebraMap (Polynomial K) (RatFunc K) Nsum *
            (algebraMap (Polynomial K) (RatFunc K) D5_poly ^ 2 -
              algebraMap (Polynomial K) (RatFunc K) (C AK) * algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
                algebraMap (Polynomial K) (RatFunc K) N5_poly ^ 2) := by
        calc _ = algebraMap (Polynomial K) (RatFunc K) Nsum *
              (algebraMap (Polynomial K) (RatFunc K) gsd * algebraMap (Polynomial K) (RatFunc K) Q_A_poly *
                algebraMap (Polynomial K) (RatFunc K) Hsum) := by rw [hnum_r]; ring
          _ = _ := by rw [← hden_r]
      linear_combination hcalc
    unfold Pt.sqRat
    rw [hqX_eq, mul_pow, QuadF.y_sq, ← map_pow, ← map_mul, QuadF.ofRat_c0]
    simp only [QuadF.Frat, srcA, map_mul, map_pow]
    field_simp [haQ, haH]
  have hcop : IsCoprime (Nsum ^ 2) (Q_A_poly * Hsum ^ 2) :=
    (hcopQ.mul_right hcopH.pow_right).pow_left
  rw [hsq_eq, rfHeight_div_of_isCoprime (mul_ne_zero hQA_ne (pow_ne_zero 2 hH_ne)) hcop]
  have hN_deg : Nsum.natDegree ≤ 5 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hQ_deg : Q_A_poly.natDegree = 4 := by
    have hlc : Q_A_poly.coeff 4 ≠ 0 := by
      intro h0; have := congrArg (fun z : K => z.re.re) h0
      simp [Q_A_poly, AK, Polynomial.coeff_one] at this
    have hle : Q_A_poly.natDegree ≤ 4 := by
      simp only [Q_A_poly]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        rw [show (2 : Polynomial K) * X ^ 2 = C (2 : K) * X ^ 2 from by rw [map_ofNat]]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  have hH_deg : Hsum.natDegree = 4 := by
    have hlc : Hsum.coeff 4 ≠ 0 := by
      intro h0; have := congrArg (fun z : K => z.re.re) h0
      simp [Hsum, mkK, Polynomial.coeff_one] at this
    have hle : Hsum.natDegree ≤ 4 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  have hdeg_den : (Q_A_poly * Hsum ^ 2).natDegree = 12 := by
    rw [Polynomial.natDegree_mul hQA_ne (pow_ne_zero 2 hH_ne),
      Polynomial.natDegree_pow' (by simp [hH_ne]), hQ_deg, hH_deg]
  have hdeg_num : (Nsum ^ 2).natDegree ≤ 10 := le_trans Polynomial.natDegree_pow_le (by omega)
  omega

/-- **Exact Height Theorem for Conjecture 1:** `rfHeight (pt1 a b).sqRat = 2 * (a^2 + 5 * b^2)`. -/
theorem rfHeight_pt1_exact (a b : ℤ) :
    (rfHeight (pt1 a b).sqRat : ℤ) = 2 * (a ^ 2 + 5 * b ^ 2) := by
  have h := quadratic_form_of_parallelogram (fun a b => rfHeight (pt1 a b).sqRat) 2 0 10
    (fun a b => by
      have heq : (pt1 (-a) (-b)).sqRat = (negPt (pt1 a b)).sqRat :=
        Pt.sqRat_eq_of_subst_LA_eq (by
          simp only [subst_LA_pt1, subst_LA_negPt, Int.cast_neg, map_add, map_mul, map_neg]; ring)
      rw [heq]; simp [negPt, Pt.sqRat])
    (fun a1 b1 a2 b2 => by
      have hadd : (pt1 (a1 + a2) (b1 + b2)).sqRat = (addPt (pt1 a1 b1) (pt1 a2 b2)).sqRat :=
        Pt.sqRat_eq_of_subst_LA_eq (by
          simp only [subst_LA_pt1, subst_LA_addPt, Int.cast_add, map_add, map_mul]; ring)
      have hsub : (pt1 (a1 - a2) (b1 - b2)).sqRat = (addPt (pt1 a1 b1) (negPt (pt1 a2 b2))).sqRat :=
        Pt.sqRat_eq_of_subst_LA_eq (by
          simp only [subst_LA_pt1, subst_LA_addPt, subst_LA_negPt, Int.cast_sub, map_add, map_mul, map_sub]; ring)
      rw [hadd, hsub]; exact rfHeight_addPt_parallelogram _ _)
    (by exact_mod_cast rfHeight_pt1_zero_zero)
    (by exact_mod_cast rfHeight_pt1_one_zero)
    (by exact_mod_cast rfHeight_pt1_zero_one)
    (by exact_mod_cast rfHeight_pt1_one_one)
    a b
  linarith

/-! ### Part 6: Conjecture 2 Generators (`psiBarPt`, `phi3Pt`, `pt2 a b`) on $E'_B \to E_A$ -/

/-- Degree-2 isogeny $\bar{\psi} : E'_B \to E_A$ (pullback $-2 L_B$, height $4$). -/
noncomputable def Mpsi_poly : Polynomial K := 1 - C (4 * AbarK) * X ^ 4

lemma psiBar_curve_poly :
    Mpsi_poly ^ 2 = Q_B_poly ^ 2 - 8 * X ^ 2 * Q_B_poly + 16 * C AK * X ^ 4 := by
  have h16A : (16 : Polynomial K) * C AK = 4 * ((4 : Polynomial K) * C AK) := by ring
  rw [h16A, four_mul_C_AK]
  simp only [Mpsi_poly, Q_B_poly, C_four_AbarK_int]
  ring

lemma psiBar_pullback_poly :
    -2 * Q_B_poly + X * Polynomial.derivative Q_B_poly = -2 * Mpsi_poly := by
  have hd : Polynomial.derivative Q_B_poly = 8 * X + 4 * C (4 * AbarK) * X ^ 3 := by
    simp only [Q_B_poly, map_add, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, Polynomial.derivative_C, Polynomial.derivative_pow,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  rw [hd]; simp only [Q_B_poly, Mpsi_poly]; ring

noncomputable def psiBarPt : Pt srcB :=
  have hQ0 : PowerSeries.constantCoeff (Q_B_poly : PowerSeries K) = 1 := by simp [Q_B_poly]
  let Qi : PowerSeries K := psInvOfOne (Q_B_poly : PowerSeries K) hQ0
  let Xp : PowerSeries K := (-2 * PowerSeries.X) * Qi * yB_PS
  let Yp : PowerSeries K := (Mpsi_poly : PowerSeries K) * Qi
  have hQQi : (Q_B_poly : PowerSeries K) * Qi = 1 := mul_psInvOfOne _ hQ0
  have hQ_half : isHalfOKPS (Q_B_poly : PowerSeries K) := by
    simp only [Q_B_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, poly_coe_ofNat]
    have h4 : isHalfOKPS (4 : PowerSeries K) := by
      rw [show (4 : PowerSeries K) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm]
      exact isHalfOKPS_C (isHalfOK_natCast 4)
    exact isHalfOKPS_add (isHalfOKPS_add isHalfOKPS_one (isHalfOKPS_mul h4 (isHalfOKPS_pow isHalfOKPS_X 2)))
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mul (isHalfOK_natCast 4) isHalfOK_AbarK)) (isHalfOKPS_pow isHalfOKPS_X 4))
  have hM_half : isHalfOKPS (Mpsi_poly : PowerSeries K) := by
    simp only [Mpsi_poly, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    exact isHalfOKPS_sub isHalfOKPS_one
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mul (isHalfOK_natCast 4) isHalfOK_AbarK)) (isHalfOKPS_pow isHalfOKPS_X 4))
  have hQ_even : isEvenPS (Q_B_poly : PowerSeries K) := by
    apply isEvenPS_of_poly; intro k hk
    simp only [Q_B_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    have h4 : (4 * X ^ 2 : Polynomial K).coeff k = 0 := by
      rw [show (4 : Polynomial K) * X ^ 2 = C (4 : K) * X ^ 2 from by rw [map_ofNat], Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    rw [h4, if_neg (by omega), if_neg (by omega)]; ring
  have hM_even : isEvenPS (Mpsi_poly : PowerSeries K) := by
    apply isEvenPS_of_poly; intro k hk
    simp only [Mpsi_poly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega)]; ring
  { X := Xp
    Y := Yp
    hX0 := by simp [Xp]
    hY0 := by simp [Yp, Qi, Mpsi_poly, constantCoeff_psInvOfOne]
    hcurve := by
      have hpc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) psiBar_curve_poly
      simp only [map_mul, map_pow, map_sub, map_add, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hpc
      have hXp2 : Xp ^ 2 = 4 * PowerSeries.X ^ 2 * Qi := by
        calc Xp ^ 2 = 4 * PowerSeries.X ^ 2 * yB_PS ^ 2 * Qi ^ 2 := by simp only [Xp]; ring
          _ = 4 * PowerSeries.X ^ 2 * ((Q_B_poly : PowerSeries K) * Qi) * Qi := by rw [yB_PS_sq]; ring
          _ = 4 * PowerSeries.X ^ 2 * Qi := by rw [hQQi, mul_one]
      calc Yp ^ 2 = (Mpsi_poly : PowerSeries K) ^ 2 * Qi ^ 2 := by simp only [Yp]; ring
        _ = ((Q_B_poly : PowerSeries K) ^ 2 - 8 * PowerSeries.X ^ 2 * (Q_B_poly : PowerSeries K) +
              16 * PowerSeries.C AK * PowerSeries.X ^ 4) * Qi ^ 2 := by rw [hpc]
        _ = ((Q_B_poly : PowerSeries K) * Qi) ^ 2 -
              2 * (4 * PowerSeries.X ^ 2 * Qi) * ((Q_B_poly : PowerSeries K) * Qi) +
              PowerSeries.C AK * (4 * PowerSeries.X ^ 2 * Qi) ^ 2 := by ring
        _ = curvePS Xp := by
              rw [hQQi, one_pow, mul_one, curvePS, show Xp ^ 4 = (Xp ^ 2) ^ 2 by ring, hXp2]
    hX_odd := isOddPS_mul_even
      (isOddPS_mul_even (by
        rw [show (-2 : PowerSeries K) * PowerSeries.X = PowerSeries.C (-2 : K) * PowerSeries.X by
          rw [map_neg, map_ofNat]]
        rw [mul_comm]; exact isOddPS_mul_even isOddPS_X (isEvenPS_C (-2))) (isEvenPS_psInvOfOne hQ0 hQ_even))
      isEvenPS_yB_PS
    hY_even := isEvenPS_mul_even hM_even (isEvenPS_psInvOfOne hQ0 hQ_even)
    hX_half := isHalfOKPS_mul (isHalfOKPS_mul (by
      rw [show (-2 : PowerSeries K) * PowerSeries.X = PowerSeries.C (-2 : K) * PowerSeries.X by
        rw [map_neg, map_ofNat]]
      exact isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_neg (isHalfOK_natCast 2))) isHalfOKPS_X)
      (isHalfOKPS_psInvOfOne hQ0 hQ_half)) isHalfOKPS_yB_PS
    hY_half := isHalfOKPS_mul hM_half (isHalfOKPS_psInvOfOne hQ0 hQ_half)
    qX := QuadF.ofRat srcB (algebraMap (Polynomial K) (RatFunc K) (-2 * X) /
      algebraMap (Polynomial K) (RatFunc K) Q_B_poly) * QuadF.y srcB
    qY := QuadF.ofRat srcB (algebraMap (Polynomial K) (RatFunc K) Mpsi_poly /
      algebraMap (Polynomial K) (RatFunc K) Q_B_poly)
    hX_match := MatchesQuadF_mul
      (MatchesQuadF_ofRat (by
        rw [div_eq_mul_inv]
        have hcoe : ((-2 * X : Polynomial K) : PowerSeries K) = (-2 : PowerSeries K) * PowerSeries.X := by
          change Polynomial.coeToPowerSeries.ringHom (R := K) (-2 * X) = (-2 : PowerSeries K) * PowerSeries.X
          simp only [map_mul, map_neg, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
        have h1 : MatchesPS (algebraMap (Polynomial K) (RatFunc K) (-2 * X)) (-2 * PowerSeries.X) := by
          have hm := MatchesPS_poly (-2 * X); rwa [hcoe] at hm
        exact MatchesPS_mul h1 (MatchesPS_inv (MatchesPS_poly Q_B_poly) hQQi)))
      (MatchesQuadF_y srcB)
    hY_match := MatchesQuadF_ofRat (by
      rw [div_eq_mul_inv]
      exact MatchesPS_mul (MatchesPS_poly Mpsi_poly) (MatchesPS_inv (MatchesPS_poly Q_B_poly) hQQi))
    par := true
    hpar := ⟨by rw [QuadF.mul_c0, QuadF.ofRat_c0, QuadF.y_c0, QuadF.ofRat_c1, QuadF.y_c1]; ring, rfl⟩ }

lemma subst_LA_psiBarPt : PowerSeries.subst psiBarPt.X LA = PowerSeries.C (-2 : K) * LB := by
  have hQ0 : PowerSeries.constantCoeff (Q_B_poly : PowerSeries K) = 1 := by simp [Q_B_poly]
  set Qi : PowerSeries K := psInvOfOne (Q_B_poly : PowerSeries K) hQ0
  have hQQi : (Q_B_poly : PowerSeries K) * Qi = 1 := mul_psInvOfOne _ hQ0
  have hdyB : 2 * yB_PS * PowerSeries.derivative (R := K) yB_PS =
      (Polynomial.derivative Q_B_poly : PowerSeries K) := by
    have h := congrArg (PowerSeries.derivative (R := K)) yB_PS_sq
    rw [PowerSeries.derivative_pow, coeff_coe_deriv] at h
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h; exact h
  have hd_psi : PowerSeries.derivative (R := K) psiBarPt.X * yB_PS =
      -2 * (Mpsi_poly : PowerSeries K) * Qi := by
    -- psiBarPt.X = (-2*X * yB_PS) * Qi
    have hq := derivative_mul_inv (N := -2 * PowerSeries.X * yB_PS) hQQi
    have hX_eq : psiBarPt.X = (-2 * PowerSeries.X * yB_PS) * Qi := by simp only [psiBarPt, Qi]; ring
    rw [hX_eq, hq, coeff_coe_deriv]
    have hdN : PowerSeries.derivative (R := K) (-2 * PowerSeries.X * yB_PS) =
        -2 * yB_PS - 2 * PowerSeries.X * PowerSeries.derivative (R := K) yB_PS := by
      rw [ps_deriv_mul, show (-2 : PowerSeries K) * PowerSeries.X = PowerSeries.C (-2 : K) * PowerSeries.X by
          rw [map_neg, map_ofNat],
        ps_deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add, PowerSeries.derivative_X, mul_one]
      simp only [map_neg, map_ofNat]; ring
    rw [hdN]
    have hpb := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) psiBar_pullback_poly
    simp only [map_add, map_mul, map_neg, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at hpb
    calc ((-2 * yB_PS - 2 * PowerSeries.X * PowerSeries.derivative (R := K) yB_PS) * (Q_B_poly : PowerSeries K) -
            -2 * PowerSeries.X * yB_PS * (Polynomial.derivative Q_B_poly : PowerSeries K)) * Qi ^ 2 * yB_PS
        = (-2 * yB_PS ^ 2 * (Q_B_poly : PowerSeries K) -
            PowerSeries.X * (2 * yB_PS * PowerSeries.derivative (R := K) yB_PS) * (Q_B_poly : PowerSeries K) +
            2 * PowerSeries.X * yB_PS ^ 2 * (Polynomial.derivative Q_B_poly : PowerSeries K)) * Qi ^ 2 := by ring
      _ = (-2 * (Q_B_poly : PowerSeries K) + PowerSeries.X * (Polynomial.derivative Q_B_poly : PowerSeries K)) *
            (Q_B_poly : PowerSeries K) * Qi ^ 2 := by rw [yB_PS_sq, hdyB]; ring
      _ = (-2 * (Mpsi_poly : PowerSeries K)) * ((Q_B_poly : PowerSeries K) * Qi) * Qi := by rw [hpb]; ring
      _ = -2 * (Mpsi_poly : PowerSeries K) * Qi := by rw [hQQi, mul_one]
  have hd_eq : PowerSeries.derivative (R := K) (PowerSeries.subst psiBarPt.X LA - PowerSeries.C (-2 : K) * LB) = 0 := by
    have hmul_y := derivative_subst_LA_mul psiBarPt.hX0 psiBarPt.hY0 psiBarPt.hcurve
    have hprod0 : PowerSeries.derivative (R := K)
        (PowerSeries.subst psiBarPt.X LA - PowerSeries.C (-2 : K) * LB) * (psiBarPt.Y * yB_PS) = 0 := by
      rw [map_sub, sub_mul, ps_deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add, derivative_LB]
      calc _ = (PowerSeries.derivative (R := K) (PowerSeries.subst psiBarPt.X LA) * psiBarPt.Y) * yB_PS -
            PowerSeries.C (-2 : K) * psiBarPt.Y * (yB_PS * LB') := by ring
        _ = PowerSeries.derivative (R := K) psiBarPt.X * yB_PS - PowerSeries.C (-2 : K) * psiBarPt.Y := by
              rw [hmul_y, yB_PS_mul_LB', mul_one]
        _ = 0 := by
              rw [hd_psi]
              change -2 * (Mpsi_poly : PowerSeries K) * Qi - PowerSeries.C (-2 : K) * ((Mpsi_poly : PowerSeries K) * Qi) = 0
              rw [map_neg, map_ofNat]; ring
    have hyinv1 := mul_psInvOfOne psiBarPt.Y psiBarPt.hY0
    have hyinv2 := mul_psInvOfOne yB_PS constantCoeff_yB_PS
    calc PowerSeries.derivative (R := K) (PowerSeries.subst psiBarPt.X LA - PowerSeries.C (-2 : K) * LB)
        = (PowerSeries.derivative (R := K) (PowerSeries.subst psiBarPt.X LA - PowerSeries.C (-2 : K) * LB) *
            (psiBarPt.Y * yB_PS)) * (psInvOfOne psiBarPt.Y psiBarPt.hY0 * psInvOfOne yB_PS constantCoeff_yB_PS) := by
              calc _ = _ * ((psiBarPt.Y * psInvOfOne psiBarPt.Y psiBarPt.hY0) *
                    (yB_PS * psInvOfOne yB_PS constantCoeff_yB_PS)) := by rw [hyinv1, hyinv2]; ring
                _ = _ := by ring
      _ = 0 := by rw [hprod0, zero_mul]
  have hconst := powerSeries_eq_C_of_deriv_eq_zero hd_eq
  have hc0 : PowerSeries.constantCoeff (PowerSeries.subst psiBarPt.X LA - PowerSeries.C (-2 : K) * LB) = 0 := by
    rw [map_sub, map_mul, ps_constantCoeff_subst_zero psiBarPt.hX0, constantCoeff_LA, constantCoeff_LB,
      mul_zero, sub_self]
  rw [hc0, map_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- Degree-3 isogeny $\phi_3 : E'_B \to E_A$ (pullback $(1 + i\sqrt{5}) L_B$, height $6$). -/
noncomputable def N3_poly : Polynomial K :=
  C (mkK 1 0 0 1) * X + C (mkK 2 (-1) (-2) 1) * X ^ 3

noncomputable def D3_poly : Polynomial K :=
  1 + C (mkK (1 / 2) (-1 / 2) (1 / 2) (1 / 2)) * X ^ 2

noncomputable def M3_poly : Polynomial K :=
  1 + C (mkK 3 (-1) 1 (-1)) * X ^ 2 + C (mkK 2 (-1) 0 0) * X ^ 4

lemma D3_poly_eval_zero : D3_poly.eval 0 = 1 := by simp [D3_poly]

private lemma N3_poly_int :
    N3_poly = (1 + C iK * C s5K) * X + (2 - C s5K - 2 * C iK + C iK * C s5K) * X ^ 3 := by
  have h1 := C_mkK_one 1 0 0 1
  have h2 := C_mkK_one 2 (-1) (-2) 1
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h1 h2
  simp only [N3_poly, h1, h2]; ring

private lemma two_mul_D3_poly :
    (2 : Polynomial K) * D3_poly = 2 + (1 - C s5K + C iK + C iK * C s5K) * X ^ 2 := by
  have h1 := C_mkK_scale 2 (1 / 2) (-1 / 2) (1 / 2) (1 / 2) 1 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc (2 : Polynomial K) * D3_poly
      = 2 + ((2 : Polynomial K) * C (mkK (1 / 2) (-1 / 2) (1 / 2) (1 / 2))) * X ^ 2 := by simp only [D3_poly]; ring
    _ = _ := by rw [h1]; push_cast; ring

private lemma M3_poly_int :
    M3_poly = 1 + (3 - C s5K + C iK - C iK * C s5K) * X ^ 2 + (2 - C s5K) * X ^ 4 := by
  have h1 := C_mkK_one 3 (-1) 1 (-1)
  have h2 := C_mkK_one 2 (-1) 0 0
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h1 h2
  simp only [M3_poly, h1, h2]; ring

private lemma Q_B_poly_int :
    Q_B_poly = 1 + 4 * X ^ 2 + (2 - C s5K) * X ^ 4 := by
  simp only [Q_B_poly, C_four_AbarK_int]

private lemma Mpsi_poly_int :
    Mpsi_poly = 1 - (2 - C s5K) * X ^ 4 := by
  simp only [Mpsi_poly, C_four_AbarK_int]

lemma phi3_curve_poly :
    M3_poly ^ 2 * Q_B_poly = D3_poly ^ 4 - 2 * N3_poly ^ 2 * D3_poly ^ 2 + C AK * N3_poly ^ 4 := by
  apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (16 : ℕ) ≠ 0))
  have hL : ((16 : ℕ) : Polynomial K) * (M3_poly ^ 2 * Q_B_poly) = 16 * M3_poly ^ 2 * Q_B_poly := by push_cast; ring
  have hR : ((16 : ℕ) : Polynomial K) *
      (D3_poly ^ 4 - 2 * N3_poly ^ 2 * D3_poly ^ 2 + C AK * N3_poly ^ 4) =
      (2 * D3_poly) ^ 4 - 8 * N3_poly ^ 2 * (2 * D3_poly) ^ 2 + 4 * (4 * C AK) * N3_poly ^ 4 := by push_cast; ring
  rw [hL, hR, M3_poly_int, Q_B_poly_int, two_mul_D3_poly, N3_poly_int, four_mul_C_AK]
  set s : Polynomial K := C s5K
  set ii : Polynomial K := C iK
  have hs2 : s ^ 2 = 5 := C_s5K_sq
  have hi2 : ii ^ 2 = -1 := C_iK_sq
  have hs3 : s ^ 3 = 5 * s := by rw [pow_succ', hs2]; ring
  have hs4 : s ^ 4 = 25 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
  have hs5 : s ^ 5 = 25 * s := by rw [pow_succ', hs4]; ring
  have hi3 : ii ^ 3 = -ii := by rw [pow_succ', hi2]; ring
  have hi4 : ii ^ 4 = 1 := by rw [show ii ^ 4 = (ii ^ 2) ^ 2 by ring, hi2]; norm_num
  ring_nf; simp only [hs2, hs3, hs4, hs5, hi2, hi3, hi4]; ring

lemma phi3_pullback_poly :
    Polynomial.derivative N3_poly * D3_poly - N3_poly * Polynomial.derivative D3_poly =
      C (1 + is5K) * M3_poly := by
  apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (2 : ℕ) ≠ 0))
  have hL : ((2 : ℕ) : Polynomial K) *
      (Polynomial.derivative N3_poly * D3_poly - N3_poly * Polynomial.derivative D3_poly) =
      Polynomial.derivative N3_poly * (2 * D3_poly) - N3_poly * Polynomial.derivative (2 * D3_poly) := by
    rw [deriv_ofNat_mul 2]; push_cast; ring
  have hR : ((2 : ℕ) : Polynomial K) * (C (1 + is5K) * M3_poly) = 2 * (1 + C iK * C s5K) * M3_poly := by
    rw [map_add, map_one, is5K_eq, map_mul]; push_cast; ring
  have hdN : Polynomial.derivative N3_poly =
      (1 + C iK * C s5K) + 3 * (2 - C s5K - 2 * C iK + C iK * C s5K) * X ^ 2 := by
    rw [N3_poly_int]
    have hd1 : Polynomial.derivative (1 + C iK * C s5K : Polynomial K) = 0 := by
      rw [map_add, Polynomial.derivative_one, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_C, zero_mul, mul_zero, add_zero, add_zero]
    have hd2 : Polynomial.derivative (2 - C s5K - 2 * C iK + C iK * C s5K : Polynomial K) = 0 := by
      simp only [map_add, map_sub, Polynomial.derivative_ofNat, Polynomial.derivative_C,
        Polynomial.derivative_mul, zero_mul, mul_zero, sub_self, add_zero]
    simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_X_pow,
      hd1, hd2, zero_mul, zero_add, mul_one, Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
    ring
  have hdD : Polynomial.derivative (2 * D3_poly) =
      2 * (1 - C s5K + C iK + C iK * C s5K) * X := by
    rw [two_mul_D3_poly]
    have hd1 : Polynomial.derivative (1 - C s5K + C iK + C iK * C s5K : Polynomial K) = 0 := by
      simp only [map_add, map_sub, Polynomial.derivative_one, Polynomial.derivative_C,
        Polynomial.derivative_mul, zero_mul, mul_zero, sub_self, add_zero]
    simp only [map_add, Polynomial.derivative_ofNat, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, hd1, zero_mul, zero_add, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
    ring
  rw [hL, hR, hdN, hdD, two_mul_D3_poly, N3_poly_int, M3_poly_int]
  set s : Polynomial K := C s5K
  set ii : Polynomial K := C iK
  have hs2 : s ^ 2 = 5 := C_s5K_sq
  have hi2 : ii ^ 2 = -1 := C_iK_sq
  ring_nf; simp only [hs2, hi2]; ring

lemma isCoprime_N3_D3 : IsCoprime N3_poly D3_poly := by
  set U : Polynomial K := C (mkK 0 (-1 / 4) (-1 / 2) 0) * X
  set V : Polynomial K := 1 + C (mkK (-1 / 2) (1 / 4) (5 / 4) (-1 / 2)) * X ^ 2
  refine ⟨U, V, ?_⟩
  apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (8 : ℕ) ≠ 0))
  have hL : ((8 : ℕ) : Polynomial K) * (U * N3_poly + V * D3_poly) =
      2 * (4 * U) * N3_poly + (4 * V) * (2 * D3_poly) := by push_cast; ring
  have h4U : (4 : Polynomial K) * U = (-C s5K - 2 * C iK) * X := by
    have h1 := C_mkK_scale 4 0 (-1 / 4) (-1 / 2) 0 0 (-1) (-2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (4 : Polynomial K) * U = ((4 : Polynomial K) * C (mkK 0 (-1 / 4) (-1 / 2) 0)) * X := by simp only [U]; ring
      _ = _ := by rw [h1]; push_cast; ring
  have h4V : (4 : Polynomial K) * V = 4 + (-2 + C s5K + 5 * C iK - 2 * C iK * C s5K) * X ^ 2 := by
    have h1 := C_mkK_scale 4 (-1 / 2) (1 / 4) (5 / 4) (-1 / 2) (-2) 1 5 (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (4 : Polynomial K) * V = 4 + ((4 : Polynomial K) * C (mkK (-1 / 2) (1 / 4) (5 / 4) (-1 / 2))) * X ^ 2 := by simp only [V]; ring
      _ = _ := by rw [h1]; push_cast; ring
  rw [hL, mul_one, h4U, h4V, N3_poly_int, two_mul_D3_poly]
  set s : Polynomial K := C s5K
  set ii : Polynomial K := C iK
  have hs2 : s ^ 2 = 5 := C_s5K_sq
  have hi2 : ii ^ 2 = -1 := C_iK_sq
  ring_nf; simp only [hs2, hi2]; ring

noncomputable def phi3Pt : Pt srcB :=
  have hD0 : PowerSeries.constantCoeff (D3_poly : PowerSeries K) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, D3_poly_eval_zero]
  let Di : PowerSeries K := psInvOfOne (D3_poly : PowerSeries K) hD0
  let X3 : PowerSeries K := (N3_poly : PowerSeries K) * Di
  let Y3 : PowerSeries K := (M3_poly : PowerSeries K) * Di ^ 2 * yB_PS
  have hDDi : (D3_poly : PowerSeries K) * Di = 1 := mul_psInvOfOne _ hD0
  have hN_half : isHalfOKPS (N3_poly : PowerSeries K) := by
    simp only [N3_poly, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X]
    exact isHalfOKPS_add
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 0 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) isHalfOKPS_X)
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 0 2 (-1) (-2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 3))
  have hD_half : isHalfOKPS (D3_poly : PowerSeries K) := by
    simp only [D3_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    exact isHalfOKPS_add isHalfOKPS_one
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 1 1 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 2))
  have hM_half : isHalfOKPS (M3_poly : PowerSeries K) := by
    simp only [M3_poly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    exact isHalfOKPS_add
      (isHalfOKPS_add isHalfOKPS_one
        (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 0 3 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 2)))
      (isHalfOKPS_mul (isHalfOKPS_C (isHalfOK_mkK_rat _ _ _ _ 0 2 (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (isHalfOKPS_pow isHalfOKPS_X 4))
  have hN_odd : isOddPS (N3_poly : PowerSeries K) := by
    apply isOddPS_of_poly; intro k hk
    simp only [N3_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega)]; ring
  have hD_even : isEvenPS (D3_poly : PowerSeries K) := by
    apply isEvenPS_of_poly; intro k hk
    simp only [D3_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega)]; ring
  have hM_even : isEvenPS (M3_poly : PowerSeries K) := by
    apply isEvenPS_of_poly; intro k hk
    simp only [M3_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  { X := X3
    Y := Y3
    hX0 := by simp [X3, N3_poly]
    hY0 := by simp [Y3, Di, M3_poly, constantCoeff_psInvOfOne, constantCoeff_yB_PS]
    hcurve := by
      have hpc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) phi3_curve_poly
      simp only [map_mul, map_pow, map_sub, map_add, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply] at hpc
      calc Y3 ^ 2 = ((M3_poly : PowerSeries K) ^ 2 * yB_PS ^ 2) * Di ^ 4 := by simp only [Y3]; ring
        _ = ((M3_poly : PowerSeries K) ^ 2 * (Q_B_poly : PowerSeries K)) * Di ^ 4 := by rw [yB_PS_sq]
        _ = ((D3_poly : PowerSeries K) ^ 4 - 2 * (N3_poly : PowerSeries K) ^ 2 * (D3_poly : PowerSeries K) ^ 2 +
              PowerSeries.C AK * (N3_poly : PowerSeries K) ^ 4) * Di ^ 4 := by
              rw [hpc]; simp only [Polynomial.coe_C]
        _ = ((D3_poly : PowerSeries K) * Di) ^ 4 -
              2 * ((N3_poly : PowerSeries K) * Di) ^ 2 * ((D3_poly : PowerSeries K) * Di) ^ 2 +
              PowerSeries.C AK * ((N3_poly : PowerSeries K) * Di) ^ 4 := by ring
        _ = curvePS X3 := by rw [hDDi]; simp only [curvePS, X3, one_pow, mul_one]
    hX_odd := isOddPS_mul_even hN_odd (isEvenPS_psInvOfOne hD0 hD_even)
    hY_even := isEvenPS_mul_even (isEvenPS_mul_even hM_even (isEvenPS_sq_of_even (isEvenPS_psInvOfOne hD0 hD_even))) isEvenPS_yB_PS
    hX_half := isHalfOKPS_mul hN_half (isHalfOKPS_psInvOfOne hD0 hD_half)
    hY_half := isHalfOKPS_mul (isHalfOKPS_mul hM_half (isHalfOKPS_pow (isHalfOKPS_psInvOfOne hD0 hD_half) 2)) isHalfOKPS_yB_PS
    qX := QuadF.ofRat srcB (algebraMap (Polynomial K) (RatFunc K) N3_poly /
      algebraMap (Polynomial K) (RatFunc K) D3_poly)
    qY := QuadF.ofRat srcB (algebraMap (Polynomial K) (RatFunc K) M3_poly /
      algebraMap (Polynomial K) (RatFunc K) D3_poly ^ 2) * QuadF.y srcB
    hX_match := MatchesQuadF_ofRat (by
      rw [div_eq_mul_inv]
      exact MatchesPS_mul (MatchesPS_poly N3_poly) (MatchesPS_inv (MatchesPS_poly D3_poly) hDDi))
    hY_match := MatchesQuadF_mul
      (MatchesQuadF_ofRat (by
        rw [div_eq_mul_inv, ← inv_pow]
        exact MatchesPS_mul (MatchesPS_poly M3_poly)
          (MatchesPS_pow (MatchesPS_inv (MatchesPS_poly D3_poly) hDDi) 2)))
      (MatchesQuadF_y srcB)
    par := false
    hpar := ⟨rfl, by rw [QuadF.mul_c0, QuadF.ofRat_c0, QuadF.y_c0, QuadF.ofRat_c1, QuadF.y_c1]; ring⟩ }

lemma subst_LA_phi3Pt : PowerSeries.subst phi3Pt.X LA = PowerSeries.C (1 + is5K) * LB := by
  have hD0 : PowerSeries.constantCoeff (D3_poly : PowerSeries K) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, D3_poly_eval_zero]
  set Di : PowerSeries K := psInvOfOne (D3_poly : PowerSeries K) hD0
  have hDDi : (D3_poly : PowerSeries K) * Di = 1 := mul_psInvOfOne _ hD0
  have hd_phi : PowerSeries.derivative (R := K) phi3Pt.X =
      PowerSeries.C (1 + is5K) * (M3_poly : PowerSeries K) * Di ^ 2 := by
    have h1 := derivative_mul_inv (N := (N3_poly : PowerSeries K)) hDDi
    change PowerSeries.derivative (R := K) phi3Pt.X = _ at h1
    rw [h1, coeff_coe_deriv, coeff_coe_deriv]
    have hp := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) phi3_pullback_poly
    simp only [map_sub, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C] at hp
    rw [hp]
  have hd_eq : PowerSeries.derivative (R := K) (PowerSeries.subst phi3Pt.X LA - PowerSeries.C (1 + is5K) * LB) = 0 := by
    have hmul_y := derivative_subst_LA_mul phi3Pt.hX0 phi3Pt.hY0 phi3Pt.hcurve
    have hmul_rhs : PowerSeries.derivative (R := K) (PowerSeries.C (1 + is5K) * LB) * phi3Pt.Y =
        PowerSeries.derivative (R := K) phi3Pt.X := by
      rw [ps_deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add, derivative_LB, hd_phi]
      change PowerSeries.C (1 + is5K) * LB' * ((M3_poly : PowerSeries K) * Di ^ 2 * yB_PS) = _
      calc _ = PowerSeries.C (1 + is5K) * (M3_poly : PowerSeries K) * Di ^ 2 * (yB_PS * LB') := by ring
        _ = PowerSeries.C (1 + is5K) * (M3_poly : PowerSeries K) * Di ^ 2 := by rw [yB_PS_mul_LB', mul_one]
    have hprod0 : PowerSeries.derivative (R := K)
        (PowerSeries.subst phi3Pt.X LA - PowerSeries.C (1 + is5K) * LB) * phi3Pt.Y = 0 := by
      rw [map_sub, sub_mul, hmul_y, hmul_rhs, sub_self]
    have hyinv := mul_psInvOfOne phi3Pt.Y phi3Pt.hY0
    calc PowerSeries.derivative (R := K) (PowerSeries.subst phi3Pt.X LA - PowerSeries.C (1 + is5K) * LB)
        = (PowerSeries.derivative (R := K) (PowerSeries.subst phi3Pt.X LA - PowerSeries.C (1 + is5K) * LB) *
            phi3Pt.Y) * psInvOfOne phi3Pt.Y phi3Pt.hY0 := by rw [mul_assoc, hyinv, mul_one]
      _ = 0 := by rw [hprod0, zero_mul]
  have hconst := powerSeries_eq_C_of_deriv_eq_zero hd_eq
  have hc0 : PowerSeries.constantCoeff (PowerSeries.subst phi3Pt.X LA - PowerSeries.C (1 + is5K) * LB) = 0 := by
    rw [map_sub, map_mul, ps_constantCoeff_subst_zero phi3Pt.hX0, constantCoeff_LA, constantCoeff_LB,
      mul_zero, sub_self]
  rw [hc0, map_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- Conjecture 2 CM isogeny point $a \cdot \bar{\psi} + b \cdot \phi_3 : E'_B \to E_A$. -/
noncomputable def pt2 (a b : ℤ) : Pt srcB :=
  addPt (zsmulPt a psiBarPt) (zsmulPt b phi3Pt)

lemma subst_LA_pt2 (a b : ℤ) :
    PowerSeries.subst (pt2 a b).X LA = PowerSeries.C (((b - 2 * a : ℤ) : K) + (b : K) * is5K) * LB := by
  simp only [pt2, subst_LA_addPt, subst_LA_zsmulPt, subst_LA_psiBarPt, subst_LA_phi3Pt,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring

lemma pt2_par (a b : ℤ) : (pt2 a b).par = decide (b % 2 = 0) := by
  have hns_t : ∀ (n : ℕ) (P : Pt srcB), P.par = true → (nsmulPt n P).par = true := by
    intro n P hP
    induction n with
    | zero => rfl
    | succ n ih => simp [nsmulPt, addPt, ih, hP]
  have hzs_t : ∀ (m : ℤ) (P : Pt srcB), P.par = true → (zsmulPt m P).par = true := by
    intro m P hP
    cases m with
    | ofNat n => exact hns_t n P hP
    | negSucc n => exact hns_t (n + 1) P hP
  have hns_f : ∀ (n : ℕ) (P : Pt srcB), P.par = false → (nsmulPt n P).par = decide (n % 2 = 0) := by
    intro n P hP
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [nsmulPt, addPt, ih, hP]
      cases h : n % 2 with
      | zero => simp [show (n + 1) % 2 = 1 by omega]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; simp [show (n + 1) % 2 = 0 by omega]
  have hzs_f : ∀ (m : ℤ) (P : Pt srcB), P.par = false → (zsmulPt m P).par = decide (m % 2 = 0) := by
    intro m P hP
    cases m with
    | ofNat n =>
      rw [zsmulPt, hns_f n P hP]
      congr 1; apply propext
      rw [Int.ofNat_eq_natCast, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod,
        Int.natCast_eq_zero]
    | negSucc n =>
      simp only [zsmulPt, negPt, hns_f (n + 1) P hP]
      have : (Int.negSucc n) % 2 = 0 ↔ (n + 1) % 2 = 0 := by omega
      simp [this]
  have h1 : (zsmulPt a psiBarPt).par = true := hzs_t a psiBarPt rfl
  have h2 : (zsmulPt b phi3Pt).par = decide (b % 2 = 0) := hzs_f b phi3Pt rfl
  simp [pt2, addPt, h1, h2]

lemma rfHeight_pt2_zero_zero : rfHeight (pt2 0 0).sqRat = 0 := by
  have h : (pt2 0 0).sqRat = (zeroPt srcB).sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by simp [subst_LA_pt2, subst_LA_zeroPt])
  rw [h]; simp [zeroPt, Pt.sqRat, rfHeight]

lemma rfHeight_pt2_one_zero : rfHeight (pt2 1 0).sqRat = 4 := by
  have h : (pt2 1 0).sqRat = psiBarPt.sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by simp [subst_LA_pt2, subst_LA_psiBarPt])
  rw [h]
  have hQB_ne : Q_B_poly ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [Q_B_poly] at this
  have haQ : algebraMap (Polynomial K) (RatFunc K) Q_B_poly ≠ 0 := fun h0 =>
    hQB_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have hsq : psiBarPt.sqRat = algebraMap (Polynomial K) (RatFunc K) (4 * X ^ 2) /
      algebraMap (Polynomial K) (RatFunc K) Q_B_poly := by
    unfold Pt.sqRat
    change ((QuadF.ofRat srcB (algebraMap (Polynomial K) (RatFunc K) (-2 * X) /
        algebraMap (Polynomial K) (RatFunc K) Q_B_poly) * QuadF.y srcB) ^ 2).c0 = _
    rw [mul_pow, QuadF.y_sq, ← map_pow, ← map_mul, QuadF.ofRat_c0]
    simp only [QuadF.Frat, srcB, map_mul, map_neg, map_ofNat, map_pow]
    field_simp [haQ]; ring
  have hcop : IsCoprime (4 * X ^ 2 : Polynomial K) Q_B_poly := by
    refine ⟨-1 - C AbarK * X ^ 2, 1, ?_⟩
    simp only [Q_B_poly, map_mul, map_ofNat]; ring
  rw [hsq, rfHeight_div_of_isCoprime hQB_ne hcop]
  have hQ_deg : Q_B_poly.natDegree = 4 := by
    have hlc : Q_B_poly.coeff 4 ≠ 0 := by
      intro h0
      have h4x : ((4 : Polynomial K) * X ^ 2).coeff 4 = 0 := by
        rw [show (4 : Polynomial K) * X ^ 2 = C (4 : K) * X ^ 2 from by rw [map_ofNat],
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      simp only [Q_B_poly, Polynomial.coeff_add, Polynomial.coeff_one, h4x,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h0
      have := congrArg (fun z : K => z.re.re) h0
      simp [AbarK] at this
    have hle : Q_B_poly.natDegree ≤ 4 := by
      simp only [Q_B_poly]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        rw [show (4 : Polynomial K) * X ^ 2 = C (4 : K) * X ^ 2 from by rw [map_ofNat]]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  have h4X2 : (4 * X ^ 2 : Polynomial K).natDegree ≤ 2 := by
    rw [show (4 : Polynomial K) * X ^ 2 = C (4 : K) * X ^ 2 from by rw [map_ofNat]]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  omega

lemma rfHeight_pt2_zero_one : rfHeight (pt2 0 1).sqRat = 6 := by
  have h : (pt2 0 1).sqRat = phi3Pt.sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by simp [subst_LA_pt2, subst_LA_phi3Pt])
  rw [h]
  have hsq : phi3Pt.sqRat = algebraMap (Polynomial K) (RatFunc K) (N3_poly ^ 2) /
      algebraMap (Polynomial K) (RatFunc K) (D3_poly ^ 2) := by
    unfold Pt.sqRat
    dsimp only [phi3Pt]
    rw [← map_pow, QuadF.ofRat_c0, div_pow, map_pow, map_pow]
  have hD_ne : D3_poly ≠ 0 := fun h0 => by
    have := D3_poly_eval_zero; rw [h0] at this; simp at this
  have hN_deg : N3_poly.natDegree = 3 := by
    have hlc : N3_poly.coeff 3 ≠ 0 := by
      intro h0; have := congrArg (fun z : K => z.re.re) h0
      simp [N3_poly, mkK] at this
    have hle : N3_poly.natDegree ≤ 3 := by
      simp only [N3_poly]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  have hD_deg : D3_poly.natDegree ≤ 2 := by
    simp only [D3_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hN_ne : N3_poly ≠ 0 := fun h0 => by rw [h0] at hN_deg; simp at hN_deg
  rw [hsq, rfHeight_div_of_isCoprime (pow_ne_zero 2 hD_ne) (isCoprime_N3_D3.pow)]
  rw [Polynomial.natDegree_pow' (by simp [hN_ne]), hN_deg]
  have : (D3_poly ^ 2).natDegree ≤ 4 := le_trans Polynomial.natDegree_pow_le (by omega)
  omega

lemma rfHeight_pt2_one_one : rfHeight (pt2 1 1).sqRat = 6 := by
  have h : (pt2 1 1).sqRat = (addPt psiBarPt phi3Pt).sqRat :=
    Pt.sqRat_eq_of_subst_LA_eq (by
      rw [subst_LA_pt2, subst_LA_addPt, subst_LA_psiBarPt, subst_LA_phi3Pt, ← add_mul, ← map_add]
      congr 2; push_cast; ring)
  rw [h]
  set N3s : Polynomial K := C (mkK (-1) 0 0 1) * X + C (mkK (-2) 1 (-2) 1) * X ^ 3
  set D3s : Polynomial K := 1 + C (mkK (1 / 2) (-1 / 2) (-1 / 2) (-1 / 2)) * X ^ 2
  set g3 : Polynomial K :=
    1 + C (mkK (9 / 2) (-1 / 2) (3 / 2) (3 / 2)) * X ^ 2 +
      C (mkK 6 (-1) (-4) 2) * X ^ 4 + C (mkK (1 / 2) (-1 / 2) (-11 / 2) (5 / 2)) * X ^ 6
  set s : Polynomial K := C s5K
  set ii : Polynomial K := C iK
  have hN3s : N3s = (-1 + ii * s) * X + (-2 + s - 2 * ii + ii * s) * X ^ 3 := by
    have h1 := C_mkK_one (-1) 0 0 1
    have h2 := C_mkK_one (-2) 1 (-2) 1
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h1 h2
    simp only [N3s, h1, h2]; dsimp only [s, ii]; ring
  have h2D3s : (2 : Polynomial K) * D3s = 2 + (1 - s - ii - ii * s) * X ^ 2 := by
    have h1 := C_mkK_scale 2 (1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) 1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (2 : Polynomial K) * D3s
        = 2 + ((2 : Polynomial K) * C (mkK (1 / 2) (-1 / 2) (-1 / 2) (-1 / 2))) * X ^ 2 := by simp only [D3s]; ring
      _ = _ := by rw [h1]; push_cast; ring
  have h2g3 : (2 : Polynomial K) * g3 =
      2 + (9 - s + 3 * ii + 3 * ii * s) * X ^ 2 + (12 - 2 * s - 8 * ii + 4 * ii * s) * X ^ 4 +
        (1 - s - 11 * ii + 5 * ii * s) * X ^ 6 := by
    have h1 := C_mkK_scale 2 (9 / 2) (-1 / 2) (3 / 2) (3 / 2) 9 (-1) 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := C_mkK_scale 2 6 (-1) (-4) 2 12 (-2) (-8) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 := C_mkK_scale 2 (1 / 2) (-1 / 2) (-11 / 2) (5 / 2) 1 (-1) (-11) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    calc (2 : Polynomial K) * g3
        = 2 + ((2 : Polynomial K) * C (mkK (9 / 2) (-1 / 2) (3 / 2) (3 / 2))) * X ^ 2 +
          ((2 : Polynomial K) * C (mkK 6 (-1) (-4) 2)) * X ^ 4 +
          ((2 : Polynomial K) * C (mkK (1 / 2) (-1 / 2) (-11 / 2) (5 / 2))) * X ^ 6 := by simp only [g3]; ring
      _ = _ := by rw [h1, h2, h3]; push_cast; ring
  have hnum_eq : -2 * X * M3_poly * Q_B_poly + N3_poly * Mpsi_poly * D3_poly = g3 * N3s := by
    apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (2 : ℕ) ≠ 0))
    have hL : ((2 : ℕ) : Polynomial K) * (-2 * X * M3_poly * Q_B_poly + N3_poly * Mpsi_poly * D3_poly) =
        -4 * X * M3_poly * Q_B_poly + N3_poly * Mpsi_poly * (2 * D3_poly) := by push_cast; ring
    have hR : ((2 : ℕ) : Polynomial K) * (g3 * N3s) = (2 * g3) * N3s := by push_cast; ring
    rw [hL, hR, M3_poly_int, Q_B_poly_int, N3_poly_int, Mpsi_poly_int, two_mul_D3_poly, h2g3, hN3s]
    dsimp only [s, ii]
    ring_nf; simp only [C_s5K_sq, C_s5K_cube, C_iK_sq]; ring
  have hden_eq : Q_B_poly * D3_poly ^ 2 - 4 * C AK * X ^ 2 * N3_poly ^ 2 = g3 * D3s := by
    apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (4 : ℕ) ≠ 0))
    have hL : ((4 : ℕ) : Polynomial K) * (Q_B_poly * D3_poly ^ 2 - 4 * C AK * X ^ 2 * N3_poly ^ 2) =
        Q_B_poly * (2 * D3_poly) ^ 2 - 4 * (4 * C AK) * X ^ 2 * N3_poly ^ 2 := by push_cast; ring
    have hR : ((4 : ℕ) : Polynomial K) * (g3 * D3s) = (2 * g3) * (2 * D3s) := by push_cast; ring
    rw [hL, hR, Q_B_poly_int, two_mul_D3_poly, four_mul_C_AK, N3_poly_int, h2g3, h2D3s]
    dsimp only [s, ii]
    ring_nf; simp only [C_s5K_sq, C_s5K_cube, C_iK_sq]; ring
  have hcop : IsCoprime N3s D3s := by
    set U : Polynomial K := C (mkK 0 (1 / 4) (-1 / 2) 0) * X
    set V : Polynomial K := 1 + C (mkK (-1 / 2) (1 / 4) (-5 / 4) (1 / 2)) * X ^ 2
    refine ⟨U, V, ?_⟩
    apply mul_left_cancel₀ (poly_natCast_ne_zero (by decide : (8 : ℕ) ≠ 0))
    have hL : ((8 : ℕ) : Polynomial K) * (U * N3s + V * D3s) =
        2 * (4 * U) * N3s + (4 * V) * (2 * D3s) := by push_cast; ring
    have h4U : (4 : Polynomial K) * U = (s - 2 * ii) * X := by
      have h1 := C_mkK_scale 4 0 (1 / 4) (-1 / 2) 0 0 1 (-2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      calc (4 : Polynomial K) * U = ((4 : Polynomial K) * C (mkK 0 (1 / 4) (-1 / 2) 0)) * X := by simp only [U]; ring
        _ = _ := by rw [h1]; push_cast; ring
    have h4V : (4 : Polynomial K) * V = 4 + (-2 + s - 5 * ii + 2 * ii * s) * X ^ 2 := by
      have h1 := C_mkK_scale 4 (-1 / 2) (1 / 4) (-5 / 4) (1 / 2) (-2) 1 (-5) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      calc (4 : Polynomial K) * V = 4 + ((4 : Polynomial K) * C (mkK (-1 / 2) (1 / 4) (-5 / 4) (1 / 2))) * X ^ 2 := by simp only [V]; ring
        _ = _ := by rw [h1]; push_cast; ring
    rw [hL, mul_one, h4U, h4V, hN3s, h2D3s]
    dsimp only [s, ii]
    ring_nf; simp only [C_s5K_sq, C_iK_sq]; ring
  have hg3_ne : g3 ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [g3] at this
  have hD3s_ne : D3s ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [D3s] at this
  have hQB_ne : Q_B_poly ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [Q_B_poly] at this
  have hD3_ne : D3_poly ≠ 0 := fun h0 => by
    have := D3_poly_eval_zero; rw [h0] at this; simp at this
  have haQ : algebraMap (Polynomial K) (RatFunc K) Q_B_poly ≠ 0 := fun h0 =>
    hQB_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have haD3 : algebraMap (Polynomial K) (RatFunc K) D3_poly ≠ 0 := fun h0 =>
    hD3_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have haG : algebraMap (Polynomial K) (RatFunc K) g3 ≠ 0 := fun h0 =>
    hg3_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have haD3s : algebraMap (Polynomial K) (RatFunc K) D3s ≠ 0 := fun h0 =>
    hD3s_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have hqX_eq : (addPt psiBarPt phi3Pt).qX =
      QuadF.ofRat srcB (algebraMap (Polynomial K) (RatFunc K) N3s /
        algebraMap (Polynomial K) (RatFunc K) D3s) := by
    have hnum_r := congrArg (algebraMap (Polynomial K) (RatFunc K)) hnum_eq
    have hden_r := congrArg (algebraMap (Polynomial K) (RatFunc K)) hden_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hnum_r hden_r
    have hqD_eq : (1 - AQuadF srcB * psiBarPt.qX ^ 2 * phi3Pt.qX ^ 2 : QuadF srcB) =
        QuadF.ofRat srcB (1 - algebraMap (Polynomial K) (RatFunc K) (C AK) *
          ((algebraMap (Polynomial K) (RatFunc K) (-2 * X) /
            algebraMap (Polynomial K) (RatFunc K) Q_B_poly) ^ 2 *
            algebraMap (Polynomial K) (RatFunc K) Q_B_poly) *
          (algebraMap (Polynomial K) (RatFunc K) N3_poly /
            algebraMap (Polynomial K) (RatFunc K) D3_poly) ^ 2) := by
      have hFrat : QuadF.Frat srcB = algebraMap (Polynomial K) (RatFunc K) Q_B_poly := rfl
      change 1 - QuadF.ofRat srcB _ *
          (QuadF.ofRat srcB _ * QuadF.y srcB) ^ 2 * QuadF.ofRat srcB _ ^ 2 = _
      rw [mul_pow, QuadF.y_sq, hFrat]
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_one (QuadF.ofRat srcB), ← map_sub]
    have hqD_ne : (1 - AQuadF srcB * psiBarPt.qX ^ 2 * phi3Pt.qX ^ 2 : QuadF srcB) ≠ 0 := by
      rw [hqD_eq]; intro h0
      have hc0 := congrArg QuadF.c0 h0
      simp only [QuadF.ofRat_c0, QuadF.zero_c0, map_mul, map_neg, map_ofNat] at hc0
      have h1 : algebraMap (Polynomial K) (RatFunc K) Q_B_poly * algebraMap (Polynomial K) (RatFunc K) D3_poly ^ 2 -
          4 * algebraMap (Polynomial K) (RatFunc K) (C AK) * algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
          algebraMap (Polynomial K) (RatFunc K) N3_poly ^ 2 = 0 := by
        have h2 := congrArg (· * (algebraMap (Polynomial K) (RatFunc K) Q_B_poly *
            algebraMap (Polynomial K) (RatFunc K) D3_poly ^ 2)) hc0
        simp only [zero_mul] at h2
        rw [← h2]; field_simp [haQ, haD3]; ring
      rw [hden_r] at h1
      exact mul_ne_zero haG haD3s h1
    change (psiBarPt.qX * phi3Pt.qY + phi3Pt.qX * psiBarPt.qY) /
      (1 - AQuadF srcB * psiBarPt.qX ^ 2 * phi3Pt.qX ^ 2) = _
    rw [div_eq_iff hqD_ne, hqD_eq]
    have hLHS : psiBarPt.qX * phi3Pt.qY + phi3Pt.qX * psiBarPt.qY =
        QuadF.ofRat srcB ((algebraMap (Polynomial K) (RatFunc K) (-2 * X) /
            algebraMap (Polynomial K) (RatFunc K) Q_B_poly) *
          (algebraMap (Polynomial K) (RatFunc K) M3_poly /
            algebraMap (Polynomial K) (RatFunc K) D3_poly ^ 2) *
          algebraMap (Polynomial K) (RatFunc K) Q_B_poly +
          (algebraMap (Polynomial K) (RatFunc K) N3_poly /
            algebraMap (Polynomial K) (RatFunc K) D3_poly) *
          (algebraMap (Polynomial K) (RatFunc K) Mpsi_poly /
            algebraMap (Polynomial K) (RatFunc K) Q_B_poly)) := by
      set r1 := algebraMap (Polynomial K) (RatFunc K) (-2 * X) / algebraMap (Polynomial K) (RatFunc K) Q_B_poly
      set r2 := algebraMap (Polynomial K) (RatFunc K) M3_poly / algebraMap (Polynomial K) (RatFunc K) D3_poly ^ 2
      set r3 := algebraMap (Polynomial K) (RatFunc K) N3_poly / algebraMap (Polynomial K) (RatFunc K) D3_poly
      set r4 := algebraMap (Polynomial K) (RatFunc K) Mpsi_poly / algebraMap (Polynomial K) (RatFunc K) Q_B_poly
      have hy2 : QuadF.y srcB * QuadF.y srcB = QuadF.ofRat srcB (algebraMap (Polynomial K) (RatFunc K) Q_B_poly) := by
        rw [← sq, QuadF.y_sq]; rfl
      change (QuadF.ofRat srcB r1 * QuadF.y srcB) * (QuadF.ofRat srcB r2 * QuadF.y srcB) +
        QuadF.ofRat srcB r3 * QuadF.ofRat srcB r4 = _
      calc (QuadF.ofRat srcB r1 * QuadF.y srcB) * (QuadF.ofRat srcB r2 * QuadF.y srcB) +
            QuadF.ofRat srcB r3 * QuadF.ofRat srcB r4
          = QuadF.ofRat srcB r1 * QuadF.ofRat srcB r2 * (QuadF.y srcB * QuadF.y srcB) +
            QuadF.ofRat srcB r3 * QuadF.ofRat srcB r4 := by ring
        _ = _ := by rw [hy2]; simp only [map_add, map_mul]
    rw [hLHS, ← map_mul]
    congr 1
    simp only [map_mul, map_neg, map_ofNat]
    field_simp [haQ, haD3, haD3s]
    have hcalc : (-2 * algebraMap (Polynomial K) (RatFunc K) X * algebraMap (Polynomial K) (RatFunc K) M3_poly *
            algebraMap (Polynomial K) (RatFunc K) Q_B_poly +
          algebraMap (Polynomial K) (RatFunc K) N3_poly * algebraMap (Polynomial K) (RatFunc K) Mpsi_poly *
            algebraMap (Polynomial K) (RatFunc K) D3_poly) *
          algebraMap (Polynomial K) (RatFunc K) D3s =
        algebraMap (Polynomial K) (RatFunc K) N3s *
          (algebraMap (Polynomial K) (RatFunc K) Q_B_poly * algebraMap (Polynomial K) (RatFunc K) D3_poly ^ 2 -
            4 * algebraMap (Polynomial K) (RatFunc K) (C AK) * algebraMap (Polynomial K) (RatFunc K) X ^ 2 *
              algebraMap (Polynomial K) (RatFunc K) N3_poly ^ 2) := by
      calc _ = algebraMap (Polynomial K) (RatFunc K) N3s *
            (algebraMap (Polynomial K) (RatFunc K) g3 * algebraMap (Polynomial K) (RatFunc K) D3s) := by
            rw [hnum_r]; ring
        _ = _ := by rw [← hden_r]
    linear_combination hcalc
  have hsq : (addPt psiBarPt phi3Pt).sqRat =
      algebraMap (Polynomial K) (RatFunc K) (N3s ^ 2) / algebraMap (Polynomial K) (RatFunc K) (D3s ^ 2) := by
    unfold Pt.sqRat; rw [hqX_eq, ← map_pow, QuadF.ofRat_c0, div_pow, map_pow, map_pow]
  rw [hsq, rfHeight_div_of_isCoprime (pow_ne_zero 2 hD3s_ne) hcop.pow]
  have hN_deg : N3s.natDegree = 3 := by
    have hlc : N3s.coeff 3 ≠ 0 := by
      intro h0; have := congrArg (fun z : K => z.re.re) h0
      simp [N3s, mkK] at this
    have hle : N3s.natDegree ≤ 3 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  have hD_deg : D3s.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hN_ne : N3s ≠ 0 := fun h0 => by rw [h0] at hN_deg; simp at hN_deg
  rw [Polynomial.natDegree_pow' (by simp [hN_ne]), hN_deg]
  have : (D3s ^ 2).natDegree ≤ 4 := le_trans Polynomial.natDegree_pow_le (by omega)
  omega

/-- **Exact Height Theorem for Conjecture 2:** `rfHeight (pt2 a b).sqRat = 2 * (2a^2 - 2ab + 3b^2)`. -/
theorem rfHeight_pt2_exact (a b : ℤ) :
    (rfHeight (pt2 a b).sqRat : ℤ) = 2 * (2 * a ^ 2 - 2 * a * b + 3 * b ^ 2) := by
  have h := quadratic_form_of_parallelogram (fun a b => rfHeight (pt2 a b).sqRat) 4 (-4) 6
    (fun a b => by
      have heq : (pt2 (-a) (-b)).sqRat = (negPt (pt2 a b)).sqRat :=
        Pt.sqRat_eq_of_subst_LA_eq (by
          simp only [subst_LA_pt2, subst_LA_negPt, Int.cast_sub, Int.cast_mul, Int.cast_neg,
            Int.cast_ofNat, map_neg, map_add, map_sub, map_mul]; ring)
      rw [heq]; simp [negPt, Pt.sqRat])
    (fun a1 b1 a2 b2 => by
      have hadd : (pt2 (a1 + a2) (b1 + b2)).sqRat = (addPt (pt2 a1 b1) (pt2 a2 b2)).sqRat :=
        Pt.sqRat_eq_of_subst_LA_eq (by
          simp only [subst_LA_pt2, subst_LA_addPt, Int.cast_add, Int.cast_sub, Int.cast_mul,
            Int.cast_ofNat, map_add, map_sub, map_mul]; ring)
      have hsub : (pt2 (a1 - a2) (b1 - b2)).sqRat = (addPt (pt2 a1 b1) (negPt (pt2 a2 b2))).sqRat :=
        Pt.sqRat_eq_of_subst_LA_eq (by
          simp only [subst_LA_pt2, subst_LA_addPt, subst_LA_negPt, Int.cast_sub, Int.cast_mul,
            Int.cast_ofNat, map_add, map_sub, map_mul]; ring)
      rw [hadd, hsub]; exact rfHeight_addPt_parallelogram _ _)
    (by exact_mod_cast rfHeight_pt2_zero_zero)
    (by exact_mod_cast rfHeight_pt2_one_zero)
    (by exact_mod_cast rfHeight_pt2_zero_one)
    (by rw [rfHeight_pt2_one_one]; norm_num)
    a b
  linarith

end Oeis179524Split
