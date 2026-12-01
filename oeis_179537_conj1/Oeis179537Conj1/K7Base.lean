/-
Copyright 2026 Chris Wiseman.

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

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# $\mathbb{Q}(\sqrt{-7})$ Clausen-Legendre and CM base lemmas for OEIS A179537 (`conjecture1`)

This module develops Legendre polynomials, the polynomial Clausen-Legendre identity,
and the arithmetic of $K_7 = \mathbb{Q}(\sqrt{-7})$ and its ring of integers
$\mathcal{O}_7$, supporting the split-prime supercongruence proof of
`OeisA179537.conjecture1` in `SplitPrimeC1.lean` and `SplitPrimeC2.lean`.
-/


namespace Oeis179537Conj1K7

open Polynomial Finset

/-! ### Part 1: Combinatorial identities, Legendre polynomials, and Clausen-Legendre -/

private lemma eval_map_intCast (P : Polynomial ℤ) (a : ℤ) :
    (P.map (Int.castRingHom ℚ)).eval (a : ℚ) = ((P.eval a : ℤ) : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp [ihP, ihQ]
  | monomial n c => simp

private lemma prime_not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (h : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero =>
    simp only [Nat.factorial_zero]
    exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) h h1
    · exact ih (by omega) h2

private lemma modEq_cancel_left_of_coprime {a b c m : ℤ} (hc : IsCoprime c m)
    (h : c * a ≡ c * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have h1 : m ∣ c * (b - a) := by simpa [mul_sub] using h
  exact hc.symm.dvd_of_dvd_mul_left h1

private lemma modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma coeff_one_sub_X_pow (n r : ℕ) :
    ((1 - X : Polynomial ℤ) ^ n).coeff r = (-1 : ℤ) ^ r * (n.choose r : ℤ) := by
  have h1 : (1 - X : Polynomial ℤ) = (-X : Polynomial ℤ) + 1 := by ring
  rw [h1, add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((-X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ)).coeff r =
        if k = r then (-1 : ℤ) ^ r * (n.choose r : ℤ) else 0 := by
    intro k _
    have hmul : (-X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ) =
        C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * X ^ k := by
      rw [one_pow, mul_one, neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases hkr : k = r
    · subst hkr; simp
    · have hne : r ≠ k := Ne.symm hkr
      simp [hkr, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hr : r ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]

private lemma coeff_one_add_X_pow (n r : ℕ) :
    ((1 + X : Polynomial ℤ) ^ n).coeff r = (n.choose r : ℤ) := by
  have h1 : (1 + X : Polynomial ℤ) = X + 1 := by ring
  rw [h1, add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ)).coeff r =
        if k = r then (n.choose r : ℤ) else 0 := by
    intro k _
    have hmul : (X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ) =
        C (n.choose k : ℤ) * X ^ k := by
      rw [one_pow, mul_one, map_natCast]; ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases hkr : k = r
    · subst hkr; simp
    · have hne : r ≠ k := Ne.symm hkr
      simp [hkr, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hr : r ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]

private lemma coeff_one_sub_X_sq_pow (n j : ℕ) :
    ((1 - X ^ 2 : Polynomial ℤ) ^ n).coeff (2 * j) = (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  have h1 : (1 - X ^ 2 : Polynomial ℤ) = (-(X ^ 2) : Polynomial ℤ) + 1 := by ring
  rw [h1, add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((-(X ^ 2) : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ)).coeff (2 * j) =
        if k = j then (-1 : ℤ) ^ j * (n.choose j : ℤ) else 0 := by
    intro k _
    have hmul : (-(X ^ 2) : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ) =
        C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * X ^ (2 * k) := by
      rw [one_pow, mul_one, neg_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · have h2 : 2 * j ≠ 2 * k := by omega
      simp [hkj, h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) j]
    simp [Finset.mem_range, hj]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) j]
    simp [Finset.mem_range, hj]

/-- Alternating sum of squared binomial coefficients:
$\sum_{r=0}^{2j} (-1)^r \binom{2j}{r}^2 = (-1)^j \binom{2j}{j}$. -/
lemma sum_neg_one_pow_choose_sq (j : ℕ) :
    ∑ r ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ r * ((2 * j).choose r : ℤ) ^ 2 =
      (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) := by
  have hpoly : ((1 - X : Polynomial ℤ) ^ (2 * j)) * ((1 + X : Polynomial ℤ) ^ (2 * j)) =
      (1 - X ^ 2 : Polynomial ℤ) ^ (2 * j) := by
    rw [← mul_pow]
    congr 1
    ring
  have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff (2 * j)) hpoly
  rw [coeff_one_sub_X_sq_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ((1 - X : Polynomial ℤ) ^ (2 * j)).coeff a *
      ((1 + X : Polynomial ℤ) ^ (2 * j)).coeff b)] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hrle : r ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [coeff_one_sub_X_pow, coeff_one_add_X_pow, Nat.choose_symm hrle]
  ring

/-- Vandermonde helper: $\sum_{t=0}^{d} \binom{m}{d - t} \binom{d}{t} = \binom{m + d}{d}$. -/
private lemma vandermonde_sum_choose (m d : ℕ) :
    ∑ t ∈ Finset.range (d + 1), m.choose (d - t) * d.choose t = (m + d).choose d := by
  have h := Nat.add_choose_eq m d d
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * d.choose j)] at h
  rw [h]
  rw [← Finset.sum_range_reflect (fun t => m.choose (d - t) * d.choose t) (d + 1)]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have htd : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hsub : d + 1 - 1 - t = d - t := by omega
  have hsub2 : d - (d - t) = t := by omega
  rw [hsub, hsub2]

/-! ### Part 2: Legendre polynomials, Clausen-Legendre identity, and central binomials mod $p^2$ -/

/-- Shifted Legendre polynomial $P_n(2u + 1) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k} u^k$. -/
noncomputable def legendrePolyU (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k * (n + k).choose k : ℕ) : ℚ) * X ^ k

/-- Classical Legendre polynomial $P_n(Y) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k} \left(\frac{Y-1}{2}\right)^k$. -/
noncomputable def legendrePoly (n : ℕ) : Polynomial ℚ :=
  (legendrePolyU n).comp ((1 / 2 : ℚ) • (X - 1))

/-- Cleared-denominator integer Legendre polynomial $2^n P_n(Y) = \sum_{k=0}^n \binom{n}{k}^2 (Y-1)^k (Y+1)^{n-k}$. -/
noncomputable def intLegendre (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℤ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)

lemma coeff_legendrePolyU (n k : ℕ) :
    (legendrePolyU n).coeff k = ((n.choose k * (n + k).choose k : ℕ) : ℚ) := by
  unfold legendrePolyU
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (C ((n.choose j * (n + j).choose j : ℕ) : ℚ) * X ^ j).coeff k =
        if j = k then ((n.choose k * (n + k).choose k : ℕ) : ℚ) else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k ≠ j := Ne.symm hjk
      simp [hjk, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]

lemma mul_choose_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h1 : Nat.choose 0 (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0, h1]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
      calc (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1))
          = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
              (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
              rw [h1, h2]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by rw [← h3]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

private lemma coeff_X_mul_eq (P : Polynomial ℚ) (k : ℕ) :
    (X * P).coeff k = if 1 ≤ k then P.coeff (k - 1) else 0 := by
  simpa using coeff_X_pow_mul' P 1 k

private lemma coeff_comp_neg_X_eq (P : Polynomial ℚ) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℚ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp [add_comp, ihP, ihQ, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow]
    have hneg : (-1 : Polynomial ℚ) ^ n = C ((-1 : ℚ) ^ n) := by simp
    have hmul : C c * (C ((-1 : ℚ) ^ n) * X ^ n) = C (c * (-1 : ℚ) ^ n) * X ^ n := by
      rw [map_mul]; ring
    rw [hneg, hmul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [hkn]

private lemma sum_choose_sq_mul_choose_sub (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), n.choose k * n.choose k * (n - k).choose (m - k) =
      n.choose m * (n + m).choose m := by
  by_cases hmn : m ≤ n
  · have hstep : ∑ k ∈ Finset.range (m + 1), n.choose k * n.choose k * (n - k).choose (m - k) =
        n.choose m * ∑ k ∈ Finset.range (m + 1), n.choose (m - k) * m.choose k := by
      rw [← Finset.sum_range_reflect (fun k => n.choose (m - k) * m.choose k) (m + 1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : n.choose m * m.choose k = n.choose k * (n - k).choose (m - k) :=
        Nat.choose_mul hkm
      have hsub1 : m + 1 - 1 - k = m - k := by omega
      have hsub2 : m - (m - k) = k := by omega
      rw [hsub1, hsub2, Nat.choose_symm hkm]
      calc n.choose k * n.choose k * (n - k).choose (m - k)
          = n.choose k * (n.choose k * (n - k).choose (m - k)) := by ring
        _ = n.choose k * (n.choose m * m.choose k) := by rw [h1]
        _ = n.choose m * (n.choose k * m.choose k) := by ring
    rw [hstep, vandermonde_sum_choose]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkn : k ≤ n
    · have hlt : n - k < m - k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]; ring
    · have hlt : n < k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]; ring

private lemma legendrePolyU_binomial_form (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) ^ 2) * X ^ k * (X + 1) ^ (n - k) =
      legendrePolyU n := by
  ext m
  rw [coeff_legendrePolyU, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (C ((n.choose k : ℚ) ^ 2) * X ^ k * (X + 1) ^ (n - k)).coeff m =
        if k ≤ m then ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) else 0 := by
    intro k _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]
      have hpow : ((X + 1 : Polynomial ℚ) ^ (n - k)).coeff (m - k) = ((n - k).choose (m - k) : ℚ) := by
        have hmap_pow : ((1 + X : Polynomial ℤ) ^ (n - k)).map (Int.castRingHom ℚ) =
            (X + 1 : Polynomial ℚ) ^ (n - k) := by
          simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
            add_comm]
        rw [← hmap_pow, coeff_map, coeff_one_add_X_pow]
        simp only [Int.coe_castRingHom, Int.cast_natCast]
      rw [hpow]; push_cast; ring
    · simp [hkm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmn : m ≤ n
  · have hsplit : n + 1 = (m + 1) + (n - m) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range (n - m),
        (if m + 1 + x ≤ m then ((n.choose (m + 1 + x) * n.choose (m + 1 + x) *
          (n - (m + 1 + x)).choose (m - (m + 1 + x)) : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _; simp [show ¬ m + 1 + x ≤ m by omega]
    rw [hz, add_zero]
    have h1 : ∑ k ∈ Finset.range (m + 1),
        (if k ≤ m then ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) else 0) =
        ∑ k ∈ Finset.range (m + 1), ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    rw [h1, ← Nat.cast_sum, sum_choose_sq_mul_choose_sub]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [show k ≤ m by omega, ↓reduceIte]
    have hlt : n - k < m - k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

lemma map_intLegendre (n : ℕ) :
    (intLegendre n).map (Int.castRingHom ℚ) = (2 : ℚ) ^ n • legendrePoly n := by
  unfold intLegendre legendrePoly
  rw [← legendrePolyU_binomial_form n, Polynomial.map_sum, Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, mul_comp, C_comp, pow_comp, X_comp, add_comp, one_comp]
  have h1 : (1 / 2 : ℚ) • (X - 1 : Polynomial ℚ) + 1 = (1 / 2 : ℚ) • (X + 1 : Polynomial ℚ) := by
    ext m; simp [coeff_smul, coeff_add, coeff_sub]; ring
  rw [h1, smul_pow, smul_pow, mul_assoc, mul_assoc, C_mul', C_mul', smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast]
  have hpow2 : (2 : ℚ) ^ n = (2 : ℚ) ^ k * (2 : ℚ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hpow2]
  have hhalf : ∀ a : ℕ, (1 / 2 : ℚ) ^ a = ((2 : ℚ) ^ a)⁻¹ := by
    intro a; rw [one_div, inv_pow]
  rw [hhalf k, hhalf (n - k)]
  field_simp

lemma intLegendre_comp_neg (n : ℕ) :
    (intLegendre n).comp (-X) = (-1 : ℤ) ^ n • intLegendre n := by
  unfold intLegendre
  rw [Polynomial.sum_comp, Finset.smul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hs1 : n + 1 - 1 - k = n - k := by omega
  have hs2 : n - (n - k) = k := by omega
  rw [hs1, hs2, Nat.choose_symm hkn]
  simp only [mul_comp, C_comp, pow_comp, sub_comp, add_comp, X_comp, one_comp]
  have ha : (-X - 1 : Polynomial ℤ) = (-1 : Polynomial ℤ) * (X + 1) := by ring
  have hb : (-X + 1 : Polynomial ℤ) = (-1 : Polynomial ℤ) * (X - 1) := by ring
  rw [ha, hb, mul_pow, mul_pow, ← C_mul']
  have hneg : ((-1 : Polynomial ℤ) ^ (n - k)) * ((-1 : Polynomial ℤ) ^ k) =
      C ((-1 : ℤ) ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel hkn, map_pow, map_neg, map_one]
  calc C ((n.choose k : ℤ) ^ 2) * ((-1) ^ (n - k) * (X + 1) ^ (n - k)) * ((-1) ^ k * (X - 1) ^ k)
      = ((-1 : Polynomial ℤ) ^ (n - k) * (-1 : Polynomial ℤ) ^ k) *
          (C ((n.choose k : ℤ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)) := by ring
    _ = C ((-1 : ℤ) ^ n) * (C ((n.choose k : ℤ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)) := by
          rw [hneg]

private lemma legendrePoly_comp_neg (n : ℕ) :
    (legendrePoly n).comp (-X) = (-1 : ℚ) ^ n • legendrePoly n := by
  have h2ne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hnegX : (-X : Polynomial ℚ) = (-X : Polynomial ℤ).map (Int.castRingHom ℚ) := by simp
  have h1 : (2 : ℚ) ^ n • (legendrePoly n).comp (-X) =
      (2 : ℚ) ^ n • ((-1 : ℚ) ^ n • legendrePoly n) := by
    rw [← smul_comp, ← map_intLegendre, hnegX, ← map_comp, intLegendre_comp_neg, ← C_mul',
      Polynomial.map_mul, map_C, C_mul', map_intLegendre, smul_comm]
    simp
  exact smul_right_injective (Polynomial ℚ) h2ne h1

private lemma legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  unfold legendrePoly legendrePolyU
  simp only [eval_comp, eval_smul, eval_sub, eval_X, eval_one, sub_self, smul_zero,
    eval_finsetSum, eval_mul, eval_C, eval_pow]
  rw [Finset.sum_range_succ']
  have hz : ∑ k ∈ Finset.range n,
      ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) * (0 : ℚ) ^ (k + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hz, zero_add]
  simp

private lemma intLegendre_eval_zero_odd (r : ℕ) :
    (intLegendre (2 * r + 1)).eval 0 = 0 := by
  have h := congrArg (fun P : Polynomial ℤ => P.eval 0) (intLegendre_comp_neg (2 * r + 1))
  simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_smul, smul_eq_mul] at h
  have hpow : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at h
  omega

private lemma intLegendre_eval_zero_even (r : ℕ) :
    (intLegendre (2 * r)).eval 0 = (-1 : ℤ) ^ r * ((2 * r).choose r : ℤ) := by
  unfold intLegendre
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    zero_sub, zero_add, one_pow, mul_one]
  rw [← sum_neg_one_pow_choose_sq r]
  refine Finset.sum_congr rfl ?_
  intro k _; ring

/-- Legendre differential equation in shifted variable $u = (Y - 1)/2$:
$u(u+1) P_u'' + (2u+1) P_u' = n(n+1) P_u$. -/
private lemma legendrePolyU_ode (n : ℕ) :
    (X * (X + 1)) * derivative (derivative (legendrePolyU n)) +
      (2 * X + 1) * derivative (legendrePolyU n) =
      C ((n * (n + 1) : ℕ) : ℚ) * legendrePolyU n := by
  set P := legendrePolyU n
  ext k
  have hX2 : X * (X + 1 : Polynomial ℚ) = X ^ 2 + X := by ring
  rw [hX2, coeff_add, add_mul, add_mul, coeff_add, coeff_add, coeff_X_pow_mul', coeff_X_mul_eq,
    coeff_C_mul]
  have h2X : (2 * X : Polynomial ℚ) * derivative P = C (2 : ℚ) * (X * derivative P) := by
    rw [map_ofNat]; ring
  rw [h2X, coeff_C_mul, coeff_X_mul_eq, one_mul]
  simp only [coeff_derivative]
  have ha_step :
      (((k + 1) ^ 2 : ℕ) : ℚ) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
      ((n * (n + 1) : ℕ) : ℚ) * ((n.choose k * (n + k).choose k : ℕ) : ℚ) -
        ((k * (k + 1) : ℕ) : ℚ) * ((n.choose k * (n + k).choose k : ℕ) : ℚ) := by
    by_cases hkn : k ≤ n
    · have h1 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
        have := Nat.choose_succ_right_eq n k; linarith
      have h2 : (k + 1) * (n + k + 1).choose (k + 1) = (n + k + 1) * (n + k).choose k :=
        mul_choose_succ (n + k) k
      have hnat : (k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)) =
          (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) := by
        have hadd : n + (k + 1) = n + k + 1 := by omega
        rw [hadd]
        calc (k + 1) ^ 2 * (n.choose (k + 1) * (n + k + 1).choose (k + 1))
            = ((k + 1) * n.choose (k + 1)) * ((k + 1) * (n + k + 1).choose (k + 1)) := by ring
          _ = ((n - k) * n.choose k) * ((n + k + 1) * (n + k).choose k) := by rw [h1, h2]
          _ = (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) := by ring
      have hq : (((k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)) : ℕ) : ℚ) =
          (((n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hkn] at hq ⊢
      linarith
    · have hlt1 : n < k + 1 := by omega
      have hlt2 : n < k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
      simp
  dsimp only [P]
  cases k with
  | zero =>
    simp only [Nat.not_le_of_lt (show 0 < 2 by omega), Nat.not_le_of_lt (show 0 < 1 by omega),
      ↓reduceIte, zero_add, Nat.cast_zero, mul_zero, zero_mul, add_zero, coeff_legendrePolyU] at ha_step ⊢
    push_cast at ha_step ⊢
    linarith
  | succ k =>
    cases k with
    | zero =>
      simp only [show ¬ 2 ≤ 1 by omega, show 1 ≤ 1 by omega, ↓reduceIte, Nat.sub_self,
        zero_add, coeff_legendrePolyU] at ha_step ⊢
      push_cast at ha_step ⊢
      linarith
    | succ k =>
      simp only [show 2 ≤ k + 2 by omega, show 1 ≤ k + 2 by omega, ↓reduceIte,
        show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega, coeff_legendrePolyU] at ha_step ⊢
      push_cast at ha_step ⊢
      linarith

/-- Classical Legendre differential equation:
$(Y^2 - 1) P_n''(Y) + 2 Y P_n'(Y) = n(n+1) P_n(Y)$. -/
private lemma legendrePoly_ode (n : ℕ) :
    (X ^ 2 - 1) * derivative (derivative (legendrePoly n)) +
      2 * X * derivative (legendrePoly n) =
      C ((n * (n + 1) : ℕ) : ℚ) * legendrePoly n := by
  set u : Polynomial ℚ := (1 / 2 : ℚ) • (X - 1)
  have hu_eq : u = C (1 / 2 : ℚ) * (X - 1) := by rw [C_mul']
  have hdu : derivative u = C (1 / 2 : ℚ) := by
    rw [hu_eq, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X,
      derivative_one, sub_zero, mul_one]
  have hd1 : derivative (legendrePoly n) =
      C (1 / 2 : ℚ) * (derivative (legendrePolyU n)).comp u := by
    unfold legendrePoly
    rw [derivative_comp, hdu]
  have hd2 : derivative (derivative (legendrePoly n)) =
      C (1 / 4 : ℚ) * (derivative (derivative (legendrePolyU n))).comp u := by
    rw [hd1, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, hdu]
    rw [← mul_assoc, ← map_mul]
    norm_num
  have hode := congrArg (fun R : Polynomial ℚ => R.comp u) (legendrePolyU_ode n)
  simp only [add_comp, mul_comp, C_comp, X_comp, one_comp, ofNat_comp, Nat.cast_ofNat] at hode
  have h2half : (2 : Polynomial ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hu1 : u * (u + 1) = C (1 / 4 : ℚ) * (X ^ 2 - 1) := by
    rw [hu_eq]
    have h4 : C (1 / 4 : ℚ) = C (1 / 2 : ℚ) * C (1 / 2 : ℚ) := by rw [← map_mul]; norm_num
    have h1 : (1 : Polynomial ℚ) = C (1 / 2 : ℚ) * 2 := by rw [mul_comm, h2half]
    rw [h4]
    calc C (1 / 2 : ℚ) * (X - 1) * (C (1 / 2 : ℚ) * (X - 1) + 1)
        = C (1 / 2 : ℚ) * (X - 1) * (C (1 / 2 : ℚ) * (X - 1) + C (1 / 2 : ℚ) * 2) := by rw [← h1]
      _ = C (1 / 2 : ℚ) * C (1 / 2 : ℚ) * (X ^ 2 - 1) := by ring
  have hu2 : 2 * u + 1 = X := by
    rw [hu_eq]
    calc 2 * (C (1 / 2 : ℚ) * (X - 1)) + 1
        = (2 * C (1 / 2 : ℚ)) * (X - 1) + 1 := by ring
      _ = 1 * (X - 1) + 1 := by rw [h2half]
      _ = X := by ring
  rw [hu1, hu2] at hode
  rw [hd2, hd1]
  have hhalf : (2 : Polynomial ℚ) * X * (C (1 / 2 : ℚ) * (derivative (legendrePolyU n)).comp u) =
      X * (derivative (legendrePolyU n)).comp u := by
    calc 2 * X * (C (1 / 2 : ℚ) * (derivative (legendrePolyU n)).comp u)
        = (2 * C (1 / 2 : ℚ)) * (X * (derivative (legendrePolyU n)).comp u) := by ring
      _ = X * (derivative (legendrePolyU n)).comp u := by rw [h2half, one_mul]
  rw [hhalf]
  calc (X ^ 2 - 1) * (C (1 / 4 : ℚ) * (derivative (derivative (legendrePolyU n))).comp u) +
        X * (derivative (legendrePolyU n)).comp u
      = C (1 / 4 : ℚ) * (X ^ 2 - 1) * (derivative (derivative (legendrePolyU n))).comp u +
        X * (derivative (legendrePolyU n)).comp u := by ring
    _ = C ((n * (n + 1) : ℕ) : ℚ) * legendrePoly n := hode

/-- Third-order ODE for the square $W = P^2$ of any solution $P$ of the Legendre ODE. -/
private lemma sq_ode_of_legendre_ode (P : Polynomial ℚ) (lam : ℚ)
    (hode : (X ^ 2 - 1) * derivative (derivative P) + 2 * X * derivative P = C lam * P) :
    let W := P ^ 2
    (X ^ 2 - 1) ^ 2 * derivative (derivative (derivative W)) +
      6 * X * (X ^ 2 - 1) * derivative (derivative W) +
      (2 * (X ^ 2 - 1) + 4 * X ^ 2 - 4 * C lam * (X ^ 2 - 1)) * derivative W -
      4 * C lam * X * W = 0 := by
  intro W
  have hP2 : (X ^ 2 - 1) * derivative (derivative P) = C lam * P - 2 * X * derivative P := by
    linear_combination hode
  have hC2 : C (2 : ℚ) = (2 : Polynomial ℚ) := map_ofNat C 2
  have hW1 : derivative W = 2 * P * derivative P := by
    simp only [W, derivative_pow, Nat.cast_ofNat, hC2]; ring
  have hW2 : derivative (derivative W) = 2 * (derivative P) ^ 2 + 2 * P * derivative (derivative P) := by
    rw [hW1, derivative_mul, derivative_mul, derivative_ofNat]
    ring
  have hkey : 2 * (X ^ 2 - 1) * (derivative P) ^ 2 =
      (X ^ 2 - 1) * derivative (derivative W) + 2 * X * derivative W - 2 * C lam * W := by
    rw [hW2, hW1]
    have hWdef : W = P ^ 2 := rfl
    rw [hWdef]
    linear_combination -2 * P * hP2
  have hdiff := congrArg derivative hkey
  have hdL : derivative (2 * (X ^ 2 - 1) * (derivative P) ^ 2) =
      4 * X * (derivative P) ^ 2 + 4 * (X ^ 2 - 1) * derivative P * derivative (derivative P) := by
    rw [derivative_mul, derivative_mul, derivative_ofNat, derivative_sub, derivative_pow,
      derivative_X, derivative_one, derivative_pow]
    simp only [Nat.cast_ofNat, hC2]
    ring
  have hdR : derivative ((X ^ 2 - 1) * derivative (derivative W) + 2 * X * derivative W -
      2 * C lam * W) =
      (X ^ 2 - 1) * derivative (derivative (derivative W)) +
        4 * X * derivative (derivative W) + (2 - 2 * C lam) * derivative W := by
    rw [derivative_sub, derivative_add, derivative_mul, derivative_mul, derivative_mul,
      derivative_sub, derivative_pow, derivative_X, derivative_one, derivative_mul,
      derivative_ofNat, derivative_mul, derivative_ofNat, derivative_C]
    simp only [Nat.cast_ofNat, hC2]
    ring
  rw [hdL, hdR] at hdiff
  have hL_simp : 4 * X * (derivative P) ^ 2 + 4 * (X ^ 2 - 1) * derivative P * derivative (derivative P) =
      -4 * X * (derivative P) ^ 2 + 2 * C lam * derivative W := by
    rw [hW1]
    linear_combination 4 * derivative P * hP2
  rw [hL_simp] at hdiff
  linear_combination (X ^ 2 - 1) * hdiff.symm - 2 * X * hkey

/-- Third-order Clausen differential operator on $F(z)$ where $W(Y) = F((Y^2 - 1)/4)$. -/
noncomputable def clausenOp (n : ℕ) (F : Polynomial ℚ) : Polynomial ℚ :=
  let lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
  X ^ 2 * (4 * X + 1) * derivative (derivative (derivative F)) +
    (18 * X ^ 2 + 3 * X) * derivative (derivative F) +
    ((12 - 4 * C lam) * X + 1) * derivative F -
    2 * C lam * F

private lemma clausenOp_sub (n : ℕ) (F G : Polynomial ℚ) :
    clausenOp n (F - G) = clausenOp n F - clausenOp n G := by
  unfold clausenOp
  simp only [derivative_sub]
  ring

private lemma clausenOp_eq_zero_of_comp_ode (n : ℕ) (F : Polynomial ℚ)
    (hode :
      let z : Polynomial ℚ := C (1 / 4 : ℚ) * (X ^ 2 - 1)
      let W := F.comp z
      let lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
      (X ^ 2 - 1) ^ 2 * derivative (derivative (derivative W)) +
        6 * X * (X ^ 2 - 1) * derivative (derivative W) +
        (2 * (X ^ 2 - 1) + 4 * X ^ 2 - 4 * C lam * (X ^ 2 - 1)) * derivative W -
        4 * C lam * X * W = 0) :
    clausenOp n F = 0 := by
  set z : Polynomial ℚ := C (1 / 4 : ℚ) * (X ^ 2 - 1)
  set lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
  have hC2 : C (2 : ℚ) = (2 : Polynomial ℚ) := map_ofNat C 2
  have hdz : derivative z = C (1 / 2 : ℚ) * X := by
    simp only [z, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_pow, derivative_X, derivative_one, Nat.cast_ofNat, hC2]
    have h : C (1 / 4 : ℚ) * (2 : Polynomial ℚ) = C (1 / 2 : ℚ) := by
      rw [← hC2, ← map_mul]; norm_num
    calc C (1 / 4 : ℚ) * (2 * X ^ (2 - 1) * 1 - 0) = (C (1 / 4 : ℚ) * 2) * X := by ring
      _ = C (1 / 2 : ℚ) * X := by rw [h]
  have hd1 : derivative (F.comp z) = C (1 / 2 : ℚ) * X * (derivative F).comp z := by
    rw [derivative_comp, hdz]
  have hd2 : derivative (derivative (F.comp z)) =
      C (1 / 2 : ℚ) * (derivative F).comp z +
        C (1 / 4 : ℚ) * X ^ 2 * (derivative (derivative F)).comp z := by
    rw [hd1, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, derivative_comp, hdz]
    have h4 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    calc C (1 / 2 : ℚ) * (derivative F).comp z +
          C (1 / 2 : ℚ) * X * (C (1 / 2 : ℚ) * X * (derivative (derivative F)).comp z)
        = C (1 / 2 : ℚ) * (derivative F).comp z +
          (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * X ^ 2 * (derivative (derivative F)).comp z := by ring
      _ = C (1 / 2 : ℚ) * (derivative F).comp z +
          C (1 / 4 : ℚ) * X ^ 2 * (derivative (derivative F)).comp z := by rw [h4]
  have hd3 : derivative (derivative (derivative (F.comp z))) =
      C (3 / 4 : ℚ) * X * (derivative (derivative F)).comp z +
        C (1 / 8 : ℚ) * X ^ 3 * (derivative (derivative (derivative F))).comp z := by
    rw [hd2, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, hdz, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, derivative_X, derivative_comp, hdz]
    have h4 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    have h8 : C (1 / 4 : ℚ) * C (1 / 2 : ℚ) = C (1 / 8 : ℚ) := by rw [← map_mul]; norm_num
    have h34 : C (1 / 4 : ℚ) + C (1 / 4 : ℚ) * 2 = C (3 / 4 : ℚ) := by
      rw [← hC2, ← map_mul, ← map_add]; norm_num
    simp only [Nat.cast_ofNat, hC2]
    calc C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * X * (derivative (derivative F)).comp z) +
          (C (1 / 4 : ℚ) * (2 * X ^ (2 - 1) * 1) * (derivative (derivative F)).comp z +
            C (1 / 4 : ℚ) * X ^ 2 * (C (1 / 2 : ℚ) * X * (derivative (derivative (derivative F))).comp z))
        = (C (1 / 2 : ℚ) * C (1 / 2 : ℚ) + C (1 / 4 : ℚ) * 2) * X * (derivative (derivative F)).comp z +
          (C (1 / 4 : ℚ) * C (1 / 2 : ℚ)) * X ^ 3 * (derivative (derivative (derivative F))).comp z := by ring
      _ = C (3 / 4 : ℚ) * X * (derivative (derivative F)).comp z +
          C (1 / 8 : ℚ) * X ^ 3 * (derivative (derivative (derivative F))).comp z := by rw [h4, h34, h8]
  have hz_sub : X ^ 2 - 1 = 4 * z := by
    have h4 : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    calc X ^ 2 - 1 = 1 * (X ^ 2 - 1) := by ring
      _ = (4 * C (1 / 4 : ℚ)) * (X ^ 2 - 1) := by rw [h4]
      _ = 4 * z := by simp only [z]; ring
  have hX2 : X ^ 2 = 4 * z + 1 := by linear_combination hz_sub
  have hcomp_zero : 2 * X * (clausenOp n F).comp z = 0 := by
    have hL : (clausenOp n F).comp z =
        z ^ 2 * (4 * z + 1) * (derivative (derivative (derivative F))).comp z +
          (18 * z ^ 2 + 3 * z) * (derivative (derivative F)).comp z +
          ((12 - 4 * C lam) * z + 1) * (derivative F).comp z -
          2 * C lam * F.comp z := by
      unfold clausenOp
      dsimp only
      simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, one_comp, ofNat_comp,
        Nat.cast_ofNat]
      rfl
    rw [hL]
    have hode' :
        (4 * z) ^ 2 * (C (3 / 4 : ℚ) * X * (derivative (derivative F)).comp z +
          C (1 / 8 : ℚ) * X ^ 3 * (derivative (derivative (derivative F))).comp z) +
        6 * X * (4 * z) * (C (1 / 2 : ℚ) * (derivative F).comp z +
          C (1 / 4 : ℚ) * X ^ 2 * (derivative (derivative F)).comp z) +
        (2 * (4 * z) + 4 * X ^ 2 - 4 * C lam * (4 * z)) * (C (1 / 2 : ℚ) * X * (derivative F).comp z) -
        4 * C lam * X * F.comp z = 0 := by
      have := hode
      dsimp only at this
      rw [hd3, hd2, hd1, hz_sub] at this
      exact this
    have hc34 : (16 : Polynomial ℚ) * C (3 / 4 : ℚ) = 12 := by
      rw [← map_ofNat C 16, ← map_ofNat C 12, ← map_mul]; norm_num
    have hc18 : (16 : Polynomial ℚ) * C (1 / 8 : ℚ) = 2 := by
      rw [← map_ofNat C 16, ← hC2, ← map_mul]; norm_num
    have hc12 : (2 : Polynomial ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [← hC2, ← map_mul]; norm_num
    have hc14 : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    have hX3 : X ^ 3 = X * (4 * z + 1) := by linear_combination X * hX2
    rw [hX3, hX2] at hode'
    linear_combination hode'
      - z ^ 2 * X * (derivative (derivative F)).comp z * hc34
      - z ^ 2 * X * (4 * z + 1) * (derivative (derivative (derivative F))).comp z * hc18
      - 6 * z * X * (4 * z + 1) * (derivative (derivative F)).comp z * hc14
      - (12 * z + (4 * z + 2 * (4 * z + 1) - 8 * C lam * z)) * X * (derivative F).comp z * hc12
  have h2Xne : (2 * X : Polynomial ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun R : Polynomial ℚ => R.coeff 1) h0
    simp at this
  have hcz : (clausenOp n F).comp z = 0 := (mul_eq_zero.mp hcomp_zero).resolve_left h2Xne
  by_contra hne
  have hinf : Set.Infinite (Set.range (fun k : ℕ => ((k : ℚ) ^ 2 - 1) / 4)) := by
    refine Set.infinite_range_of_injective ?_
    intro a b hab
    have hsq : (a : ℚ) ^ 2 = (b : ℚ) ^ 2 := by linarith
    have hnat : a * a = b * b := by
      have : ((a * a : ℕ) : ℚ) = ((b * b : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_injective this
    nlinarith
  have hsub : Set.range (fun k : ℕ => ((k : ℚ) ^ 2 - 1) / 4) ⊆ ((clausenOp n F).roots.toFinset : Set ℚ) := by
    rintro _ ⟨k, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    have he := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) hcz
    simp only [eval_comp, eval_zero, z, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one] at he
    convert he using 2; ring
  exact hinf (((clausenOp n F).roots.toFinset.finite_toSet).subset hsub)

private lemma coeff_clausenOp (n : ℕ) (F : Polynomial ℚ) (k : ℕ) :
    (clausenOp n F).coeff k =
      (((k + 1) ^ 3 : ℕ) : ℚ) * F.coeff (k + 1) +
        (2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - (n : ℚ) * ((n : ℚ) + 1))) * F.coeff k := by
  unfold clausenOp
  dsimp only
  set lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
  have h1 : X ^ 2 * (4 * X + 1) * derivative (derivative (derivative F)) =
      C (4 : ℚ) * (X ^ 3 * derivative (derivative (derivative F))) +
        X ^ 2 * derivative (derivative (derivative F)) := by
    rw [map_ofNat]; ring
  have h2 : (18 * X ^ 2 + 3 * X) * derivative (derivative F) =
      C (18 : ℚ) * (X ^ 2 * derivative (derivative F)) +
        C (3 : ℚ) * (X * derivative (derivative F)) := by
    simp only [map_ofNat]; ring
  have h3 : ((12 - 4 * C lam) * X + 1) * derivative F =
      C (12 - 4 * lam) * (X * derivative F) + derivative F := by
    simp only [map_sub, map_mul, map_ofNat]; ring
  have h4 : 2 * C lam * F = C (2 * lam) * F := by
    simp only [map_mul, map_ofNat]
  rw [h1, h2, h3, h4]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul_eq]
  cases k with
  | zero =>
    simp only [show ¬ 3 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, show ¬ 1 ≤ 0 by omega,
      ↓reduceIte, coeff_derivative, Nat.cast_zero, zero_add]
    simp only [lam]; push_cast; ring
  | succ k =>
    cases k with
    | zero =>
      simp only [show ¬ 3 ≤ 1 by omega, show ¬ 2 ≤ 1 by omega, show 1 ≤ 1 by omega,
        ↓reduceIte, Nat.sub_self, coeff_derivative]
      simp only [lam]; push_cast; ring
    | succ k =>
      cases k with
      | zero =>
        simp only [show ¬ 3 ≤ 2 by omega, show 2 ≤ 2 by omega, show 1 ≤ 2 by omega,
          ↓reduceIte, Nat.sub_self, show 2 - 1 = 1 by omega, coeff_derivative]
        simp only [lam]; push_cast; ring
      | succ k =>
        simp only [show 3 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 1 ≤ k + 3 by omega,
          ↓reduceIte, show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega,
          show k + 3 - 1 = k + 2 by omega, coeff_derivative]
        simp only [lam]; push_cast; ring

/-- The Clausen polynomial $Q_n(z) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\binom{2k}{k} z^k$. -/
noncomputable def clausenPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) * X ^ k

private lemma coeff_clausenPoly (n k : ℕ) :
    (clausenPoly n).coeff k = ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) := by
  unfold clausenPoly
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (C ((n.choose j * (n + j).choose j * (2 * j).choose j : ℕ) : ℚ) * X ^ j).coeff k =
        if j = k then ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k ≠ j := Ne.symm hjk
      simp [hjk, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul, Nat.cast_zero]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]

private lemma central_choose_succ_mul (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h3 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
    have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at hs
    rw [← hs]
    have h4 := mul_choose_succ (2 * k) k
    linarith
  have h4 : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
    have hadd : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hadd]
    have h5 := mul_choose_succ (2 * k + 1) k
    linarith
  have hmul : (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by
    calc (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1))
        = (k + 1) * ((2 * (k + 1)).choose (k + 1) * (k + 1)) := by ring
      _ = (k + 1) * ((2 * k + 2) * (2 * k + 1).choose k) := by rw [h4]
      _ = 2 * (k + 1) * ((2 * k + 1).choose k * (k + 1)) := by ring
      _ = 2 * (k + 1) * ((2 * k + 1) * (2 * k).choose k) := by rw [h3]
      _ = (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma clausenOp_clausenPoly (n : ℕ) : clausenOp n (clausenPoly n) = 0 := by
  ext k
  rw [coeff_clausenOp, coeff_clausenPoly, coeff_clausenPoly, coeff_zero]
  by_cases hkn : k ≤ n
  · have h1 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
      have := Nat.choose_succ_right_eq n k; linarith
    have h2 : (k + 1) * (n + k + 1).choose (k + 1) = (n + k + 1) * (n + k).choose k :=
      mul_choose_succ (n + k) k
    have h3 := central_choose_succ_mul k
    have hnat : (k + 1) ^ 3 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1) * (2 * (k + 1)).choose (k + 1)) =
        2 * (2 * k + 1) * (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k * (2 * k).choose k) := by
      have hadd : n + (k + 1) = n + k + 1 := by omega
      rw [hadd]
      calc (k + 1) ^ 3 * (n.choose (k + 1) * (n + k + 1).choose (k + 1) * (2 * (k + 1)).choose (k + 1))
          = ((k + 1) * n.choose (k + 1)) * ((k + 1) * (n + k + 1).choose (k + 1)) *
              ((k + 1) * (2 * (k + 1)).choose (k + 1)) := by ring
        _ = ((n - k) * n.choose k) * ((n + k + 1) * (n + k).choose k) *
              (2 * (2 * k + 1) * (2 * k).choose k) := by rw [h1, h2, h3]
        _ = 2 * (2 * k + 1) * (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k * (2 * k).choose k) := by ring
    have hq : (((k + 1) ^ 3 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1) *
        (2 * (k + 1)).choose (k + 1)) : ℕ) : ℚ) =
        ((2 * (2 * k + 1) * (n - k) * (n + k + 1) *
          (n.choose k * (n + k).choose k * (2 * k).choose k) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hkn] at hq ⊢
    linarith
  · have hlt1 : n < k + 1 := by omega
    have hlt2 : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma exists_comp_z_of_even (W : Polynomial ℚ) (heven : W.comp (-X) = W) :
    ∃ F : Polynomial ℚ, F.comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) = W := by
  set G : Polynomial ℚ :=
    ∑ k ∈ Finset.range (W.natDegree / 2 + 1), C (W.coeff (2 * k)) * X ^ k
  have hG : G.comp (X ^ 2) = W := by
    ext m
    rw [Polynomial.sum_comp, finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.range (W.natDegree / 2 + 1),
        ((C (W.coeff (2 * k)) * X ^ k).comp (X ^ 2)).coeff m =
          if 2 * k = m then W.coeff m else 0 := by
      intro k _
      simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
      by_cases hkm : 2 * k = m
      · subst hkm; simp
      · have hne : m ≠ 2 * k := Ne.symm hkm
        simp [hkm, hne]
    rw [Finset.sum_congr rfl hterm]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : m = 2 * r := by omega
      subst hm
      by_cases hrle : r ≤ W.natDegree / 2
      · have hsum : ∑ k ∈ Finset.range (W.natDegree / 2 + 1),
            (if 2 * k = 2 * r then W.coeff (2 * r) else 0) =
            ∑ k ∈ Finset.range (W.natDegree / 2 + 1),
            (if k = r then W.coeff (2 * r) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro k _; simp [show 2 * k = 2 * r ↔ k = r by omega]
        rw [hsum, Finset.sum_ite_eq' (Finset.range (W.natDegree / 2 + 1)) r]
        simp [Finset.mem_range, hrle]
      · have hgt : W.natDegree < 2 * r := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt]
        apply Finset.sum_eq_zero
        intro k hk
        have hkle : k ≤ W.natDegree / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [show 2 * k ≠ 2 * r by omega]
    · subst hr
      have hodd0 : W.coeff (2 * r + 1) = 0 := by
        have h := congrArg (fun R : Polynomial ℚ => R.coeff (2 * r + 1)) heven
        rw [coeff_comp_neg_X_eq] at h
        have hpow : (-1 : ℚ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow] at h
        linarith
      rw [hodd0]
      apply Finset.sum_eq_zero
      intro k _
      simp [show 2 * k ≠ 2 * r + 1 by omega]
  refine ⟨G.comp (4 * X + 1), ?_⟩
  rw [comp_assoc]
  have hcancel : (4 * X + 1 : Polynomial ℚ).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) = X ^ 2 := by
    simp only [add_comp, mul_comp, ofNat_comp, Nat.cast_ofNat, X_comp, one_comp]
    have h4 : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    calc 4 * (C (1 / 4 : ℚ) * (X ^ 2 - 1)) + 1 = (4 * C (1 / 4 : ℚ)) * (X ^ 2 - 1) + 1 := by ring
      _ = 1 * (X ^ 2 - 1) + 1 := by rw [h4]
      _ = X ^ 2 := by ring
  rw [hcancel, hG]

/-- **Polynomial Clausen-Legendre identity over $\mathbb{Q}$:**
$P_n(Y)^2 = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\binom{2k}{k} \left(\frac{Y^2 - 1}{4}\right)^k$. -/
theorem clausen_legendre_rat (n : ℕ) :
    (legendrePoly n) ^ 2 = (clausenPoly n).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) := by
  have heven : ((legendrePoly n) ^ 2).comp (-X) = (legendrePoly n) ^ 2 := by
    rw [pow_comp, legendrePoly_comp_neg, smul_pow]
    have h1 : ((-1 : ℚ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
    rw [h1, one_smul]
  obtain ⟨F, hF⟩ := exists_comp_z_of_even ((legendrePoly n) ^ 2) heven
  suffices hEQ : F = clausenPoly n by rw [← hF, hEQ]
  set E := F - clausenPoly n
  suffices hE0 : E = 0 by exact sub_eq_zero.mp hE0
  have hF_op : clausenOp n F = 0 := by
    apply clausenOp_eq_zero_of_comp_ode n F
    dsimp only
    rw [hF]
    exact sq_ode_of_legendre_ode (legendrePoly n) ((n * (n + 1) : ℕ) : ℚ) (legendrePoly_ode n)
  have hE_op : clausenOp n E = 0 := by
    rw [clausenOp_sub, hF_op, clausenOp_clausenPoly, sub_self]
  have hE0_coeff : E.coeff 0 = 0 := by
    have heF : F.eval 0 = 1 := by
      have h := congrArg (fun R : Polynomial ℚ => R.eval 1) hF
      simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one,
        one_pow, sub_self, mul_zero, legendrePoly_eval_one] at h
      exact h
    have heQ : (clausenPoly n).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_clausenPoly]
      simp
    rw [coeff_zero_eq_eval_zero, eval_sub, heF, heQ, sub_self]
  ext k
  rw [coeff_zero]
  induction k with
  | zero => exact hE0_coeff
  | succ k ih =>
    have hc := congrArg (fun R : Polynomial ℚ => R.coeff k) hE_op
    rw [coeff_clausenOp, coeff_zero, ih, mul_zero, add_zero] at hc
    have hne : (((k + 1) ^ 3 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_left hne

/-- **Integer Clausen-Legendre polynomial identity in $\mathbb{Z}[Y]$:**
$(2^n P_n(Y))^2 = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\binom{2k}{k} 4^{n-k} (Y^2 - 1)^k$. -/
theorem clausen_legendre_int (n : ℕ) :
    (intLegendre n) ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        C (((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℤ) * (4 : ℤ) ^ (n - k)) *
          (X ^ 2 - 1) ^ k := by
  have hmap_inj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply hmap_inj
  rw [Polynomial.map_pow, map_intLegendre, smul_pow, clausen_legendre_rat,
    Polynomial.map_sum]
  unfold clausenPoly
  rw [Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, mul_comp, C_comp, pow_comp, X_comp]
  rw [mul_pow, ← C_pow, ← mul_assoc, ← map_mul, C_mul', C_mul', smul_smul]
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have h4n : ((2 : ℚ) ^ n) ^ 2 = (4 : ℚ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4split : (4 : ℚ) ^ n = (4 : ℚ) ^ (n - k) * (4 : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [h4n, h4split, one_div, inv_pow]
  field_simp

/-- Central binomial congruence modulo $p^2$ for any odd prime $p = 2h + 1$ and $0 \le j \le h$:
$\binom{2j}{j}^2 \equiv (-16)^j \binom{h}{j} \binom{h+j}{j} \pmod{p^2}$. -/
lemma central_choose_sq_modEq_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ)
    (hj : j ≤ p / 2) :
    ((2 * j).choose j : ℤ) ^ 2 ≡
      (-16 : ℤ) ^ j * ((p / 2).choose j : ℤ) * ((p / 2 + j).choose j : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  induction j with
  | zero => simp [Int.ModEq.refl]
  | succ j ih =>
    have hih := ih (by omega)
    have hjp : j + 1 < p := by omega
    have hj_coprime : IsCoprime (((j + 1 : ℕ) : ℤ) ^ 2) ((p : ℤ) ^ 2) := by
      have hc : Nat.Coprime ((j + 1) ^ 2) (p ^ 2) := by
        refine Nat.Coprime.pow 2 2 ?_
        exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hjp)).symm
      exact_mod_cast hc.isCoprime
    apply modEq_cancel_left_of_coprime hj_coprime
    have hL : (((j + 1 : ℕ) : ℤ) ^ 2) * ((2 * (j + 1)).choose (j + 1) : ℤ) ^ 2 =
        4 * (2 * (j : ℤ) + 1) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
      have hnat : ((j + 1) * (2 * (j + 1)).choose (j + 1) : ℕ) = 2 * (2 * j + 1) * (2 * j).choose j :=
        central_choose_succ_mul j
      have hz : (((j + 1 : ℕ) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ)) =
          2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ) := by
        exact_mod_cast hnat
      calc (((j + 1 : ℕ) : ℤ) ^ 2) * ((2 * (j + 1)).choose (j + 1) : ℤ) ^ 2
          = (((j + 1 : ℕ) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ)) ^ 2 := by ring
        _ = (2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hz]
        _ = 4 * (2 * (j : ℤ) + 1) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by ring
    have hR : (((j + 1 : ℕ) : ℤ) ^ 2) *
        ((-16 : ℤ) ^ (j + 1) * (h.choose (j + 1) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ)) =
        (-4 : ℤ) * (4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1)) *
          ((-16 : ℤ) ^ j * (h.choose j : ℤ) * ((h + j).choose j : ℤ)) := by
      have h1 : (j + 1) * h.choose (j + 1) = (h - j) * h.choose j := by
        have := Nat.choose_succ_right_eq h j; linarith
      have h2 : (j + 1) * (h + j + 1).choose (j + 1) = (h + j + 1) * (h + j).choose j :=
        mul_choose_succ (h + j) j
      have hz1 : ((j + 1 : ℕ) : ℤ) * (h.choose (j + 1) : ℤ) = ((h : ℤ) - (j : ℤ)) * (h.choose j : ℤ) := by
        have hq : (((j + 1) * h.choose (j + 1) : ℕ) : ℤ) = (((h - j) * h.choose j : ℕ) : ℤ) := by
          exact_mod_cast h1
        push_cast [Nat.cast_sub (show j ≤ h by omega)] at hq
        exact hq
      have hz2 : ((j + 1 : ℕ) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ) =
          ((h : ℤ) + (j : ℤ) + 1) * ((h + j).choose j : ℤ) := by
        have hadd : h + (j + 1) = h + j + 1 := by omega
        rw [hadd]
        have hq : (((j + 1) * (h + j + 1).choose (j + 1) : ℕ) : ℤ) =
            (((h + j + 1) * (h + j).choose j : ℕ) : ℤ) := by
          exact_mod_cast h2
        push_cast at hq; exact hq
      rw [pow_succ (-16 : ℤ) j]
      calc (((j + 1 : ℕ) : ℤ) ^ 2) *
            ((-16 : ℤ) ^ j * (-16) * (h.choose (j + 1) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ))
          = (-16 : ℤ) * (-16 : ℤ) ^ j *
              (((j + 1 : ℕ) : ℤ) * (h.choose (j + 1) : ℤ)) *
              (((j + 1 : ℕ) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ)) := by ring
        _ = (-16 : ℤ) * (-16 : ℤ) ^ j *
              (((h : ℤ) - (j : ℤ)) * (h.choose j : ℤ)) *
              (((h : ℤ) + (j : ℤ) + 1) * ((h + j).choose j : ℤ)) := by rw [hz1, hz2]
        _ = (-4 : ℤ) * (4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1)) *
              ((-16 : ℤ) ^ j * (h.choose j : ℤ) * ((h + j).choose j : ℤ)) := by ring
    have hquad : 4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1) ≡
        -((2 * (j : ℤ) + 1) ^ 2) [ZMOD (p : ℤ) ^ 2] := by
      have hpz : (2 * (h : ℤ) + 1) = (p : ℤ) := by exact_mod_cast h2h
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      linear_combination (-(p : ℤ) - (2 * (h : ℤ) + 1)) * hpz
    rw [hL, hR]
    have h1 := hih.mul_left (4 * (2 * (j : ℤ) + 1) ^ 2)
    have h2 : (-4 : ℤ) * (4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1)) ≡
        4 * (2 * (j : ℤ) + 1) ^ 2 [ZMOD (p : ℤ) ^ 2] := by
      have hm := hquad.mul_left (-4 : ℤ)
      simpa [mul_neg, neg_neg] using hm
    exact h1.trans (h2.symm.mul_right _)

/-! ### Part 3: The quadratic extension $R[\sqrt{-7}]$, Landen transformation, and main theorem -/

/-- The quadratic ring extension $R[s]/(s^2 + 7)$ represented by pairs `(re, im)`. -/
@[ext]
structure QuadNeg7 (R : Type*) where
  re : R
  im : R

namespace QuadNeg7

section Ring

variable {R : Type*} [CommRing R]

instance : Zero (QuadNeg7 R) := ⟨⟨0, 0⟩⟩
instance : One (QuadNeg7 R) := ⟨⟨1, 0⟩⟩
instance : Add (QuadNeg7 R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (QuadNeg7 R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (QuadNeg7 R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (QuadNeg7 R) :=
  ⟨fun a b => ⟨a.re * b.re - 7 * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (QuadNeg7 R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadNeg7 R) := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_re : (0 : QuadNeg7 R).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadNeg7 R).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadNeg7 R).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadNeg7 R).im = 0 := rfl
@[simp] lemma add_re (a b : QuadNeg7 R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : QuadNeg7 R) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : QuadNeg7 R) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : QuadNeg7 R) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : QuadNeg7 R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : QuadNeg7 R) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : QuadNeg7 R) : (a * b).re = a.re * b.re - 7 * a.im * b.im := rfl
@[simp] lemma mul_im (a b : QuadNeg7 R) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QuadNeg7 R).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QuadNeg7 R).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : (z : QuadNeg7 R).re = z := rfl
@[simp] lemma intCast_im (z : ℤ) : (z : QuadNeg7 R).im = 0 := rfl

instance : CommRing (QuadNeg7 R) where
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

lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadNeg7 R).re = OfNat.ofNat n := rfl
lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadNeg7 R).im = 0 := rfl

/-- Canonical ring homomorphism $R \to R[\sqrt{-7}]$. -/
def toQuad (R : Type*) [CommRing R] : R →+* QuadNeg7 R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma toQuad_re (r : R) : (toQuad R r).re = r := rfl
@[simp] lemma toQuad_im (r : R) : (toQuad R r).im = 0 := rfl

lemma toQuad_ofNat (n : ℕ) [n.AtLeastTwo] :
    toQuad R (OfNat.ofNat n) = OfNat.ofNat n :=
  map_ofNat (toQuad R) n

/-- Functorial ring homomorphism $R[\sqrt{-7}] \to S[\sqrt{-7}]$ induced by $f : R \to+* S$. -/
def map {S : Type*} [CommRing S] (f : R →+* S) : QuadNeg7 R →+* QuadNeg7 S where
  toFun a := ⟨f a.re, f a.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [map_ofNat]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] lemma map_re {S : Type*} [CommRing S] (f : R →+* S) (a : QuadNeg7 R) :
    (map f a).re = f a.re := rfl
@[simp] lemma map_im {S : Type*} [CommRing S] (f : R →+* S) (a : QuadNeg7 R) :
    (map f a).im = f a.im := rfl

end Ring

private lemma sq_re_dvd_of_map_eq_zero (z : QuadNeg7 ℤ) (p : ℕ)
    (hz : QuadNeg7.map (Int.castRingHom (ZMod p)) z = 0) :
    (p : ℤ) ^ 2 ∣ (z * z).re := by
  have hre0 : (z.re : ZMod p) = 0 := by
    have := congrArg QuadNeg7.re hz
    simpa using this
  have him0 : (z.im : ZMod p) = 0 := by
    have := congrArg QuadNeg7.im hz
    simpa using this
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre0
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him0
  refine ⟨a ^ 2 - 7 * b ^ 2, ?_⟩
  simp only [mul_re, ha, hb]
  ring

private lemma charP_quadNeg7 (p : ℕ) : CharP (QuadNeg7 (ZMod p)) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : (n : ZMod p) = 0 := by
      have := congrArg QuadNeg7.re hn
      simpa using this
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    ext
    · simp [(ZMod.natCast_eq_zero_iff n p).mpr hdvd]
    · simp

private lemma mul_eq_zero_of_not_isSquare (p : ℕ) [Fact p.Prime]
    (hnsq : ¬ IsSquare (-7 : ZMod p)) {a b : QuadNeg7 (ZMod p)} (hab : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hnorm : a.re ^ 2 + 7 * a.im ^ 2 ≠ 0 := by
      intro h0
      by_cases him : a.im = 0
      · rw [him] at h0
        have hre2 : a.re ^ 2 = 0 := by simpa using h0
        have hre0 : a.re = 0 := eq_zero_of_pow_eq_zero hre2
        exact ha (by ext <;> assumption)
      · apply hnsq
        refine ⟨a.re * a.im⁻¹, ?_⟩
        have h1 : a.re ^ 2 = -7 * a.im ^ 2 := by linear_combination h0
        have him2 : a.im ^ 2 ≠ 0 := pow_ne_zero 2 him
        calc (-7 : ZMod p) = (-7 * a.im ^ 2) * (a.im ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ him2, mul_one]
          _ = a.re ^ 2 * (a.im ^ 2)⁻¹ := by rw [← h1]
          _ = (a.re * a.im⁻¹) * (a.re * a.im⁻¹) := by
              rw [sq, sq, mul_inv]; ring
    set conj_a : QuadNeg7 (ZMod p) := ⟨a.re, -a.im⟩
    have hmul : conj_a * a = toQuad (ZMod p) (a.re ^ 2 + 7 * a.im ^ 2) := by
      ext
      · simp only [mul_re, toQuad_re, conj_a]; ring
      · simp only [mul_im, toQuad_im, conj_a]; ring
    have hzero : toQuad (ZMod p) (a.re ^ 2 + 7 * a.im ^ 2) * b = 0 := by
      rw [← hmul, mul_assoc, hab, mul_zero]
    ext
    · have h := congrArg QuadNeg7.re hzero
      simp only [mul_re, toQuad_re, toQuad_im, mul_zero, zero_mul, sub_zero, zero_re] at h
      exact (mul_eq_zero.mp h).resolve_left hnorm
    · have h := congrArg QuadNeg7.im hzero
      simp only [mul_im, toQuad_re, toQuad_im, zero_mul, add_zero, zero_im] at h
      exact (mul_eq_zero.mp h).resolve_left hnorm

private lemma frobenius_eq_conj (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hneg7 : (-7 : ZMod p) ^ (p / 2) = -1) (x : QuadNeg7 (ZMod p)) :
    x ^ p = ⟨x.re, -x.im⟩ := by
  have : CharP (QuadNeg7 (ZMod p)) p := charP_quadNeg7 p
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  have hx : x = toQuad (ZMod p) x.re + toQuad (ZMod p) x.im * ⟨0, 1⟩ := by
    ext <;> simp
  have hto_pow : ∀ c : ZMod p, (toQuad (ZMod p) c) ^ p = toQuad (ZMod p) c := by
    intro c
    rw [← map_pow, ZMod.pow_card]
  have hs_sq : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ 2 = toQuad (ZMod p) (-7) := by
    ext <;> simp [sq]
  have hs_pow : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ p = ⟨0, -1⟩ := by
    have hstep : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ p = (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ (2 * (p / 2) + 1) :=
      congrArg ((⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ ·) h2h.symm
    rw [hstep, pow_succ, pow_mul, hs_sq, ← map_pow, hneg7]
    ext <;> simp
  rw [hx, add_pow_char, mul_pow, hto_pow, hto_pow, hs_pow]
  ext <;> simp

end QuadNeg7

/-! ### Part 4: Field $K_7 = \mathbb{Q}(\sqrt{-7})$, $\mathcal{O}_7$, and localization $R_{\mathfrak{p}}$ -/

abbrev K7 := QuadNeg7 ℚ

namespace K7

private lemma norm_ne_zero {a : K7} (ha : a ≠ 0) : a.re ^ 2 + 7 * a.im ^ 2 ≠ 0 := by
  intro h0
  apply ha
  ext
  · change a.re = 0
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  · change a.im = 0
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]

instance : Inv K7 := ⟨fun a => ⟨a.re / (a.re ^ 2 + 7 * a.im ^ 2), -a.im / (a.re ^ 2 + 7 * a.im ^ 2)⟩⟩

instance : Field K7 where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadNeg7.re h; norm_num at this⟩
  mul_inv_cancel a ha := by
    have hn : a.re ^ 2 + 7 * a.im ^ 2 ≠ 0 := norm_ne_zero ha
    ext
    · change a.re * (a.re / (a.re ^ 2 + 7 * a.im ^ 2)) -
        7 * a.im * (-a.im / (a.re ^ 2 + 7 * a.im ^ 2)) = 1
      field_simp
      ring
    · change a.re * (-a.im / (a.re ^ 2 + 7 * a.im ^ 2)) +
        a.im * (a.re / (a.re ^ 2 + 7 * a.im ^ 2)) = 0
      field_simp
      ring
  inv_zero := by
    ext
    · change (0 : ℚ) / ((0 : ℚ) ^ 2 + 7 * (0 : ℚ) ^ 2) = 0; simp
    · change -(0 : ℚ) / ((0 : ℚ) ^ 2 + 7 * (0 : ℚ) ^ 2) = 0; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharZero K7 where
  cast_injective _a _b hab := by
    have h := congrArg QuadNeg7.re hab
    exact Nat.cast_injective h

/-- The ring of integers $\mathcal{O}_7 = \mathbb{Z}[\pi]$ with $\pi = (1 + \sqrt{-7})/2$,
$\pi^2 = \pi - 2$. -/
@[ext]
structure O7 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace O7

instance : Zero O7 := ⟨⟨0, 0⟩⟩
instance : One O7 := ⟨⟨1, 0⟩⟩
instance : Add O7 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg O7 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub O7 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul O7 := ⟨fun x y => ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : NatCast O7 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast O7 := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_a : (0 : O7).a = 0 := rfl
@[simp] lemma zero_b : (0 : O7).b = 0 := rfl
@[simp] lemma one_a : (1 : O7).a = 1 := rfl
@[simp] lemma one_b : (1 : O7).b = 0 := rfl
@[simp] lemma add_a (x y : O7) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : O7) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : O7) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : O7) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : O7) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : O7) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : O7) : (x * y).a = x.a * y.a - 2 * x.b * y.b := rfl
@[simp] lemma mul_b (x y : O7) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : O7).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : O7).b = 0 := rfl
@[simp] lemma intCast_a (z : ℤ) : (z : O7).a = z := rfl
@[simp] lemma intCast_b (z : ℤ) : (z : O7).b = 0 := rfl

instance : CommRing O7 where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

/-- Algebraic norm $N(a + b\pi) = a^2 + ab + 2b^2$. -/
def normZ (x : O7) : ℤ := x.a ^ 2 + x.a * x.b + 2 * x.b ^ 2

def norm (x : O7) : ℕ := x.normZ.toNat

lemma normZ_nonneg (x : O7) : 0 ≤ x.normZ := by
  unfold normZ
  nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

lemma norm_coe (x : O7) : (x.norm : ℤ) = x.normZ :=
  Int.toNat_of_nonneg (normZ_nonneg x)

lemma normZ_mul (x y : O7) : (x * y).normZ = x.normZ * y.normZ := by
  simp only [normZ, mul_a, mul_b]; ring

lemma norm_mul (x y : O7) : (x * y).norm = x.norm * y.norm := by
  zify
  rw [norm_coe, norm_coe, norm_coe, normZ_mul]

lemma norm_eq_zero_iff (x : O7) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hz : x.normZ = 0 := by rw [← norm_coe, h]; rfl
    unfold normZ at hz
    have h4 : (2 * x.a + x.b) ^ 2 + 7 * x.b ^ 2 = 0 := by linarith
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    ext <;> assumption
  · rintro rfl; simp [norm, normZ]

lemma norm_pos_iff (x : O7) : 0 < x.norm ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, norm_eq_zero_iff]

/-- Ring homomorphism $\mathcal{O}_7 \hookrightarrow K_7 = \mathbb{Q}(\sqrt{-7})$. -/
def toK7 : O7 →+* K7 where
  toFun x := ⟨(x.a : ℚ) + (x.b : ℚ) / 2, (x.b : ℚ) / 2⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

lemma toK7_injective : Function.Injective toK7 := by
  intro x y h
  have hre := congrArg QuadNeg7.re h
  have him := congrArg QuadNeg7.im h
  simp only [toK7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hre him
  have hb : (x.b : ℚ) = (y.b : ℚ) := by linarith
  have ha : (x.a : ℚ) = (y.a : ℚ) := by linarith
  ext
  · exact Int.cast_injective ha
  · exact Int.cast_injective hb

/-- Every element of $K_7$ is a quotient of elements of $\mathcal{O}_7$ with positive integer denominator. -/
lemma exists_O7_div_nat (z : K7) :
    ∃ (num : O7) (den : ℕ), 0 < den ∧ z = toK7 num / toK7 (den : O7) := by
  -- Write z.re = p1/q1, z.im = p2/q2; multiply by 2*q1*q2 so 2*z.im is even in Z!
  set d : ℕ := z.re.den * z.im.den
  have hd_pos : 0 < d := Nat.mul_pos z.re.den_pos z.im.den_pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  -- Check (2 * d * z.im) ∈ ℤ and (d * z.re - d * z.im) ∈ ℤ:
  -- Actually multiply by d:
  --   z.re * d = z.re.num * z.im.den (in ℤ)
  --   z.im * d = z.im.num * z.re.den (in ℤ)
  -- Set b = 2 * (z.im.num * z.re.den), a = z.re.num * z.im.den - z.im.num * z.re.den!
  -- Then toK7 ⟨a, b⟩ = ⟨a + b/2, b/2⟩ = ⟨d * z.re, d * z.im⟩ = toK7 d * z!
  set a0 : ℤ := z.re.num * (z.im.den : ℤ) - z.im.num * (z.re.den : ℤ)
  set b0 : ℤ := 2 * (z.im.num * (z.re.den : ℤ))
  refine ⟨⟨a0, b0⟩, d, hd_pos, ?_⟩
  have hdK_ne : toK7 (d : O7) ≠ 0 := by
    intro h0
    have h1 := toK7_injective (h0.trans (map_zero toK7).symm)
    have h2 := congrArg O7.a h1
    simp at h2
    omega
  rw [eq_div_iff hdK_ne]
  have hre_rat : z.re * (d : ℚ) = (z.re.num : ℚ) * (z.im.den : ℚ) := by
    simp only [d, Nat.cast_mul]
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have him_rat : z.im * (d : ℚ) = (z.im.num : ℚ) * (z.re.den : ℚ) := by
    simp only [d, Nat.cast_mul]
    calc z.im * ((z.re.den : ℚ) * (z.im.den : ℚ))
        = (z.im * (z.im.den : ℚ)) * (z.re.den : ℚ) := by ring
      _ = (z.im.num : ℚ) * (z.re.den : ℚ) := by rw [Rat.mul_den_eq_num]
  ext
  · change z.re * ((d : ℚ) + 0 / 2) - 7 * z.im * (0 / 2) = (a0 : ℚ) + (b0 : ℚ) / 2
    simp only [a0, b0]; push_cast
    linarith
  · change z.re * (0 / 2) + z.im * ((d : ℚ) + 0 / 2) = (b0 : ℚ) / 2
    simp only [b0]; push_cast
    linarith

/-- Norm-Euclidean division in $\mathcal{O}_7$: for any $\alpha, \beta \in \mathcal{O}_7$
with $\beta \neq 0$, there exist $q, r \in \mathcal{O}_7$ with $\alpha = \beta q + r$ and
$N(r) < N(\beta)$. -/
lemma exists_div_mod (α β : O7) (hβ : β ≠ 0) :
    ∃ q r : O7, α = β * q + r ∧ r.norm < β.norm := by
  have hN_pos : (0 : ℚ) < (β.norm : ℚ) := by
    exact_mod_cast (norm_pos_iff β).mpr hβ
  have hN_eq : (β.norm : ℚ) = (β.a : ℚ) ^ 2 + (β.a : ℚ) * (β.b : ℚ) + 2 * (β.b : ℚ) ^ 2 := by
    rw [← Int.cast_natCast, norm_coe]; simp [normZ]
  -- Exact rational quotient α / β = q1_r + q2_r * π:
  -- Note conj(β) = (β.a + β.b) - β.b * π satisfies β * conj(β) = N(β).
  -- Compute α * conj(β):
  --   c1 = α.a * (β.a + β.b) + 2 * α.b * β.b
  --   c2 = α.b * β.a - α.a * β.b
  set q1_r : ℚ := ((α.a * (β.a + β.b) + 2 * α.b * β.b : ℤ) : ℚ) / (β.norm : ℚ)
  set q2_r : ℚ := ((α.b * β.a - α.a * β.b : ℤ) : ℚ) / (β.norm : ℚ)
  set q2 : ℤ := ⌊q2_r + 1 / 2⌋
  set q1 : ℤ := ⌊q1_r + (q2_r - (q2 : ℚ)) / 2 + 1 / 2⌋
  set q : O7 := ⟨q1, q2⟩
  set r : O7 := α - β * q
  refine ⟨q, r, by simp [r], ?_⟩
  set e2 : ℚ := q2_r - (q2 : ℚ)
  set e1 : ℚ := q1_r - (q1 : ℚ)
  have he2_lo : -(1 / 2 : ℚ) ≤ e2 := by
    have h := Int.floor_le (q2_r + 1 / 2)
    change (q2 : ℚ) ≤ q2_r + 1 / 2 at h
    dsimp only [e2]; linarith
  have he2_hi : e2 ≤ 1 / 2 := by
    have h := Int.lt_floor_add_one (q2_r + 1 / 2)
    change q2_r + 1 / 2 < (q2 : ℚ) + 1 at h
    dsimp only [e2]; linarith
  have he12_lo : -(1 / 2 : ℚ) ≤ e1 + e2 / 2 := by
    have h := Int.floor_le (q1_r + e2 / 2 + 1 / 2)
    change (q1 : ℚ) ≤ q1_r + e2 / 2 + 1 / 2 at h
    dsimp only [e1]; linarith
  have he12_hi : e1 + e2 / 2 ≤ 1 / 2 := by
    have h := Int.lt_floor_add_one (q1_r + e2 / 2 + 1 / 2)
    change q1_r + e2 / 2 + 1 / 2 < (q1 : ℚ) + 1 at h
    dsimp only [e1]; linarith
  have he2_sq : e2 ^ 2 ≤ 1 / 4 := by nlinarith
  have he12_sq : (e1 + e2 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  -- Relate r.norm to (e1^2 + e1*e2 + 2*e2^2) * β.norm!
  have hr_eq : (r.norm : ℚ) = ((e1 + e2 / 2) ^ 2 + 7 / 4 * e2 ^ 2) * (β.norm : ℚ) := by
    have hNr : (r.norm : ℚ) = (r.a : ℚ) ^ 2 + (r.a : ℚ) * (r.b : ℚ) + 2 * (r.b : ℚ) ^ 2 := by
      rw [← Int.cast_natCast, norm_coe]; simp [normZ]
    have hra : (r.a : ℚ) = (α.a : ℚ) - ((β.a : ℚ) * (q1 : ℚ) - 2 * (β.b : ℚ) * (q2 : ℚ)) := by
      simp [r, q]
    have hrb : (r.b : ℚ) = (α.b : ℚ) - ((β.a : ℚ) * (q2 : ℚ) + (β.b : ℚ) * (q1 : ℚ) + (β.b : ℚ) * (q2 : ℚ)) := by
      simp [r, q]
    have hN_ne : (β.norm : ℚ) ≠ 0 := ne_of_gt hN_pos
    rw [hNr, hra, hrb]
    simp only [e1, e2, q1_r, q2_r]
    push_cast
    field_simp [hN_ne]
    rw [hN_eq]
    ring
  have hlt_q : (r.norm : ℚ) < (β.norm : ℚ) := by
    rw [hr_eq]
    nlinarith
  exact_mod_cast hlt_q

/-- Every odd prime $p \neq 7$ with $(-7/p) = 1$ can be written as $p = x^2 + 7 y^2$
for some integers $x, y \in \mathbb{Z}$. -/
lemma exists_sq_add_seven_sq_eq_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hleg : legendreSym p (-7) = 1) :
    ∃ x y : ℤ, x ^ 2 + 7 * y ^ 2 = (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hneg7_ne0 : ((-7 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (-7 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-7) p).mp h0
    have h7 : p ∣ 7 := by
      have : (p : ℤ) ∣ (7 : ℤ) := by simpa using hdvd.neg_right
      exact_mod_cast this
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)
  obtain ⟨r0_mod, hr0_mod⟩ := (legendreSym.eq_one_iff p hneg7_ne0).mp hleg
  -- Lift r0_mod to an odd integer r0 with p ∣ r0^2 + 7
  set r0_raw : ℤ := (r0_mod.val : ℤ)
  have hr0_raw_dvd : (p : ℤ) ∣ r0_raw ^ 2 + 7 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hval : (r0_raw : ZMod p) = r0_mod := by simp [r0_raw]
    rw [hval, sq, ← hr0_mod]
    ring
  set r0 : ℤ := if r0_raw % 2 = 0 then r0_raw + (p : ℤ) else r0_raw
  have hr0_odd : r0 % 2 = 1 := by
    dsimp only [r0]
    split_ifs with h
    · have hp_mod : (p : ℤ) % 2 = 1 := by omega
      omega
    · omega
  have hr0_dvd : (p : ℤ) ∣ r0 ^ 2 + 7 := by
    dsimp only [r0]
    split_ifs with h
    · obtain ⟨k, hk⟩ := hr0_raw_dvd
      refine ⟨k + 2 * r0_raw + (p : ℤ), ?_⟩
      linear_combination hk
    · exact hr0_raw_dvd
  set m : ℤ := (r0 - 1) / 2
  have hm_eq : 2 * m + 1 = r0 := by omega
  have hm_dvd : (p : ℤ) ∣ m ^ 2 + m + 2 := by
    have h4 : (p : ℤ) ∣ 4 * (m ^ 2 + m + 2) := by
      have h1 : 4 * (m ^ 2 + m + 2) = r0 ^ 2 + 7 := by
        rw [← hm_eq]; ring
      rw [h1]; exact hr0_dvd
    have hcop : IsCoprime (p : ℤ) 4 := by
      have hc : Nat.Coprime p 4 := by
        have h2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun hd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
        exact h2.pow_right 2
      exact_mod_cast hc.isCoprime
    exact hcop.dvd_of_dvd_mul_left h4
  -- Ideal I = (p, m + π) in O7: every z ∈ I has p ∣ z.norm
  let inI (z : O7) : Prop := ∃ u v : O7, z = (p : O7) * u + ⟨m, 1⟩ * v
  have hinI_norm : ∀ z, inI z → p ∣ z.norm := by
    rintro z ⟨u, v, rfl⟩
    suffices h : (p : ℤ) ∣ ((p : O7) * u + ⟨m, 1⟩ * v).normZ by
      rw [← norm_coe] at h
      exact_mod_cast h
    have h1 : ((p : O7) * u + ⟨m, 1⟩ * v).normZ =
        (⟨m, 1⟩ * v).normZ + (p : ℤ) * (
          (p : ℤ) * u.normZ +
          2 * u.a * (⟨m, 1⟩ * v).a + u.a * (⟨m, 1⟩ * v).b +
          u.b * (⟨m, 1⟩ * v).a + 4 * u.b * (⟨m, 1⟩ * v).b) := by
      simp only [normZ, add_a, add_b, mul_a, mul_b, natCast_a, natCast_b]
      ring
    rw [h1, normZ_mul]
    have hmn : (⟨m, 1⟩ : O7).normZ = m ^ 2 + m + 2 := by simp [normZ]
    rw [hmn]
    exact dvd_add (dvd_mul_of_dvd_left hm_dvd _) (dvd_mul_right _ _)
  have hp_inI : inI (p : O7) := ⟨1, 0, by simp⟩
  have hm_inI : inI ⟨m, 1⟩ := ⟨0, 1, by simp⟩
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ z : O7, inI z ∧ z.norm = n :=
    ⟨((p : O7)).norm, (norm_pos_iff _).mpr (by intro h0; have := congrArg O7.a h0; simp at this; exact hp.ne_zero this),
      (p : O7), hp_inI, rfl⟩
  classical
  set n0 := Nat.find hex
  obtain ⟨hn0_pos, z0, hz0_inI, hz0_norm⟩ := Nat.find_spec hex
  have hz0_ne : z0 ≠ 0 := (norm_pos_iff z0).mp (by omega)
  have hmin : ∀ w : O7, inI w → w ≠ 0 → z0.norm ≤ w.norm := by
    intro w hw hwne
    rw [hz0_norm]
    exact Nat.find_min' hex ⟨(norm_pos_iff w).mpr hwne, w, hw, rfl⟩
  have hz0_dvd : ∀ w : O7, inI w → z0 ∣ w := by
    intro w hw
    obtain ⟨q, rem, hqr, hlt⟩ := exists_div_mod w z0 hz0_ne
    have hrem_inI : inI rem := by
      rcases hw with ⟨u1, v1, rfl⟩
      rcases hz0_inI with ⟨u2, v2, rfl⟩
      refine ⟨u1 - u2 * q, v1 - v2 * q, ?_⟩
      have hsub : rem = (p : O7) * u1 + ⟨m, 1⟩ * v1 - ((p : O7) * u2 + ⟨m, 1⟩ * v2) * q := by
        linear_combination -hqr
      rw [hsub]; ring
    by_cases hrem0 : rem = 0
    · exact ⟨q, by rw [hqr, hrem0, add_zero]⟩
    · exfalso
      have hle := hmin rem hrem_inI hrem0
      omega
  have hdvd_p : z0 ∣ (p : O7) := hz0_dvd (p : O7) hp_inI
  have hdvd_m : z0 ∣ ⟨m, 1⟩ := hz0_dvd ⟨m, 1⟩ hm_inI
  have hnorm_p : ((p : O7)).norm = p ^ 2 := by
    zify; rw [norm_coe]; simp [normZ]
  have hz0_norm_dvd : z0.norm ∣ p ^ 2 := by
    obtain ⟨c, hc⟩ := hdvd_p
    refine ⟨c.norm, ?_⟩
    rw [← hnorm_p, hc, norm_mul]
  have hp_dvd_z0 : p ∣ z0.norm := hinI_norm z0 hz0_inI
  -- Since p | z0.norm | p^2 and p is prime, z0.norm = p or z0.norm = p^2
  have hz0_norm_eq : z0.norm = p := by
    obtain ⟨k, hk⟩ := hp_dvd_z0
    rw [hk] at hz0_norm_dvd
    have hk_dvd : k ∣ p := by
      obtain ⟨c, hc⟩ := hz0_norm_dvd
      refine ⟨c, ?_⟩
      have : p * p = p * (k * c) := by linear_combination hc
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases (Nat.dvd_prime hp).mp hk_dvd with hk1 | hkp
    · rw [hk, hk1, mul_one]
    · exfalso
      -- z0.norm = p^2 => z0 is associate of p => p ∣ ⟨m, 1⟩ => p ∣ 1, contradiction!
      obtain ⟨c, hc⟩ := hdvd_p
      have hc_norm : c.norm = 1 := by
        have hmul : z0.norm * c.norm = p ^ 2 := by rw [← norm_mul, ← hc, hnorm_p]
        rw [hk, hkp] at hmul
        have hp2_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
        nlinarith
      -- c.norm = 1 => c = ±1 => (p : O7) ∣ z0 ∣ ⟨m, 1⟩
      have hc_pm : c = 1 ∨ c = -1 := by
        have hcz : c.a ^ 2 + c.a * c.b + 2 * c.b ^ 2 = 1 := by
          have := norm_coe c; rw [hc_norm] at this; exact this.symm
        have h4 : (2 * c.a + c.b) ^ 2 + 7 * c.b ^ 2 = 4 := by linarith
        have hcb : c.b = 0 := by nlinarith [sq_nonneg (2 * c.a + c.b), sq_nonneg c.b]
        rw [hcb] at hcz
        have hca : c.a = 1 ∨ c.a = -1 := by
          have hsq : c.a ^ 2 = 1 := by linarith
          exact sq_eq_one_iff.mp hsq
        rcases hca with h | h
        · left; ext <;> assumption
        · right; ext <;> assumption
      have hp_dvd_m : (p : O7) ∣ ⟨m, 1⟩ := by
        obtain ⟨d, hd⟩ := hdvd_m
        rcases hc_pm with rfl | rfl
        · exact ⟨d, by rw [mul_one] at hc; rw [hc]; exact hd⟩
        · exact ⟨-d, by
            have hz : z0 = -(p : O7) := by
              have h1 : (p : O7) = -z0 := by simpa using hc
              linear_combination h1
            rw [hz] at hd; linear_combination hd⟩
      obtain ⟨d, hd⟩ := hp_dvd_m
      have hb := congrArg O7.b hd
      simp only [O7.mul_b, O7.natCast_a, O7.natCast_b, zero_mul, add_zero] at hb
      have hp1 : (p : ℤ) ∣ 1 := ⟨d.b, hb⟩
      have hp1_nat : p ∣ 1 := by exact_mod_cast hp1
      exact hp.not_dvd_one hp1_nat
  -- From z0.a^2 + z0.a * z0.b + 2 * z0.b^2 = p (odd), z0.b must be even!
  have hnorm_z0 : z0.a ^ 2 + z0.a * z0.b + 2 * z0.b ^ 2 = (p : ℤ) := by
    have := norm_coe z0
    rw [hz0_norm_eq] at this
    exact this.symm
  have hb_even : 2 ∣ z0.b := by
    by_contra hnot
    have hbmod : z0.b % 2 = 1 := by omega
    have hprod_even : 2 ∣ z0.a * (z0.a + z0.b) := by
      rcases Int.even_or_odd z0.a with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (z0.a + z0.b), by rw [hk]; ring⟩
      · set b1 : ℤ := (z0.b + 1) / 2
        have hb2 : z0.b = 2 * b1 - 1 := by omega
        refine ⟨z0.a * (k + b1), ?_⟩
        rw [hk, hb2]; ring
    have hp_even : (2 : ℤ) ∣ (p : ℤ) := by
      obtain ⟨t, ht⟩ := hprod_even
      refine ⟨t + z0.b ^ 2, ?_⟩
      linear_combination -hnorm_z0 + ht
    have : 2 ∣ p := by exact_mod_cast hp_even
    omega
  obtain ⟨y, hy⟩ := hb_even
  refine ⟨z0.a + y, y, ?_⟩
  rw [hy] at hnorm_z0
  linear_combination hnorm_z0

end O7

/-- Hensel lift of $\sqrt{-7}$ from $\mathbb{Z}/p\mathbb{Z}$ to $\mathbb{Z}/p^2\mathbb{Z}$. -/
lemma exists_sqrt_neg_seven_zmod_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hleg : legendreSym p (-7) = 1) :
    ∃ r : ZMod (p ^ 2), r ^ 2 = -7 := by
  have hp : p.Prime := Fact.out
  have hneg7_ne0 : ((-7 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (-7 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-7) p).mp h0
    have h7 : p ∣ 7 := by
      have : (p : ℤ) ∣ (7 : ℤ) := by simpa using hdvd.neg_right
      exact_mod_cast this
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)
  obtain ⟨r0_mod, hr0_mod⟩ := (legendreSym.eq_one_iff p hneg7_ne0).mp hleg
  set r0 : ℤ := (r0_mod.val : ℤ)
  have hr0_dvd : (p : ℤ) ∣ r0 ^ 2 + 7 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hval : (r0 : ZMod p) = r0_mod := by simp [r0]
    rw [hval, sq, ← hr0_mod]; ring
  have h2r0_ne : (2 * r0 : ZMod p) ≠ 0 := by
    intro h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hr00 : (r0 : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
    have hval : (r0 : ZMod p) = r0_mod := by simp [r0]
    rw [hval] at hr00
    rw [hr00, mul_zero] at hr0_mod
    exact hneg7_ne0 hr0_mod
  have h2r0_unit : IsUnit ((2 * r0 : ℤ) : ZMod (p ^ 2)) := by
    have hcop : Nat.Coprime (2 * r0).natAbs (p ^ 2) := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right 2
      intro hdvd
      have hdvdZ : (p : ℤ) ∣ 2 * r0 := Int.natCast_dvd.mpr hdvd
      have h0 : ((2 * r0 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvdZ
      push_cast at h0
      exact h2r0_ne h0
    -- Use ZMod.isUnit_iff_coprime on natAbs or directly via sign
    have h1 : IsUnit (((2 * r0).natAbs : ℕ) : ZMod (p ^ 2)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have hr0_nonneg : 0 ≤ 2 * r0 := by
      have h0 : (0 : ℤ) ≤ r0 := Int.natCast_nonneg r0_mod.val
      linarith
    have hcast : (((2 * r0).natAbs : ℕ) : ZMod (p ^ 2)) = ((2 * r0 : ℤ) : ZMod (p ^ 2)) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr0_nonneg]
    rwa [← hcast]
  obtain ⟨u, hu⟩ := h2r0_unit
  set uinv : ZMod (p ^ 2) := (u⁻¹ : (ZMod (p ^ 2))ˣ).val
  set r : ZMod (p ^ 2) := (r0 : ZMod (p ^ 2)) - ((r0 : ZMod (p ^ 2)) ^ 2 + 7) * uinv
  refine ⟨r, ?_⟩
  have hp_sq : (((r0 : ZMod (p ^ 2)) ^ 2 + 7)) ^ 2 = 0 := by
    obtain ⟨k, hk⟩ := hr0_dvd
    have hcast : ((r0 : ZMod (p ^ 2)) ^ 2 + 7) = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hk
      simpa using this
    rw [hcast, mul_pow]
    have hp2_0 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hp2_0, zero_mul]
  have h2ru : (2 * (r0 : ZMod (p ^ 2))) * uinv = 1 := by
    have hu' : (u : ZMod (p ^ 2)) = 2 * (r0 : ZMod (p ^ 2)) := by simpa using hu
    rw [← hu']
    exact Units.mul_inv u
  dsimp only [r]
  linear_combination uinv ^ 2 * hp_sq - ((r0 : ZMod (p ^ 2)) ^ 2 + 7) * h2ru

/-! ### Localization of $K_7$ at a prime factor $\bar{\varpi} \in \mathcal{O}_7$ of $p$ -/

section Localization

/-- The prime factor $\bar{\varpi} = x - y\sqrt{-7} = (x + y) - 2y\pi \in \mathcal{O}_7$. -/
def wbar (x y : ℤ) : O7 := ⟨x + y, -2 * y⟩

/-- The conjugate prime factor $\varpi = x + y\sqrt{-7} = (x - y) + 2y\pi \in \mathcal{O}_7$. -/
def wconj (x y : ℤ) : O7 := ⟨x - y, 2 * y⟩

lemma wbar_mul_wconj (p : ℕ) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) :
    wbar x y * wconj x y = (p : O7) := by
  ext
  · simp only [wbar, wconj, O7.mul_a, O7.natCast_a]; linear_combination hxy
  · simp only [wbar, wconj, O7.mul_b, O7.natCast_b]; ring

lemma wbar_norm (p : ℕ) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) :
    (wbar x y).norm = p := by
  zify
  rw [O7.norm_coe]
  simp only [O7.normZ, wbar]
  linear_combination hxy

lemma wbar_toK7 (x y : ℤ) : O7.toK7 (wbar x y) = ⟨(x : ℚ), -(y : ℚ)⟩ := by
  ext
  · simp [O7.toK7, wbar]; ring
  · simp [O7.toK7, wbar]; ring

lemma wconj_toK7 (x y : ℤ) : O7.toK7 (wconj x y) = ⟨(x : ℚ), (y : ℚ)⟩ := by
  ext
  · simp [O7.toK7, wconj]
  · simp [O7.toK7, wconj]

private lemma two_mul_inv_zmod2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hdvd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd))).symm).pow_right 2
  exact ZMod.mul_inv_of_unit (2 : ZMod (p ^ 2)) ((ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr hcop)

/-- Ring homomorphism $\mathcal{O}_7 \to \mathbb{Z}/p^2\mathbb{Z}$ sending
$\pi \mapsto (1 + r_2)/2$. -/
noncomputable def evalO7 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) : O7 →+* ZMod (p ^ 2) where
  toFun z := (z.a : ZMod (p ^ 2)) + (z.b : ZMod (p ^ 2)) * ((1 + r2) * (2 : ZMod (p ^ 2))⁻¹)
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    have hp : p.Prime := Fact.out
    have h2 : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := two_mul_inv_zmod2 p hp hp2
    have hpi : ((1 + r2) * (2 : ZMod (p ^ 2))⁻¹) ^ 2 = (1 + r2) * (2 : ZMod (p ^ 2))⁻¹ - 2 := by
      have h4 : (4 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2))⁻¹) ^ 2 = 1 := by
        calc (4 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2))⁻¹) ^ 2
            = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h2, one_pow]
      linear_combination ((2 : ZMod (p ^ 2))⁻¹) ^ 2 * hr2 + (1 + r2) * (2 : ZMod (p ^ 2))⁻¹ * h2 - 2 * h4
    simp only [O7.mul_a, O7.mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(z.b : ZMod (p ^ 2)) * (w.b : ZMod (p ^ 2)) * hpi

lemma evalO7_wbar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) :
    evalO7 p hp2 r2 hr2 (wbar x y) = (x : ZMod (p ^ 2)) - (y : ZMod (p ^ 2)) * r2 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := two_mul_inv_zmod2 p hp hp2
  simp only [evalO7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, wbar, Int.cast_add,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination -(y : ZMod (p ^ 2)) * (1 + r2) * h2

lemma evalO7_wconj (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) :
    evalO7 p hp2 r2 hr2 (wconj x y) = (x : ZMod (p ^ 2)) + (y : ZMod (p ^ 2)) * r2 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := two_mul_inv_zmod2 p hp hp2
  simp only [evalO7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, wconj, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat]
  linear_combination (y : ZMod (p ^ 2)) * (1 + r2) * h2

/-- Reduction of `evalO7 z` modulo $p$ vanishes iff $\bar{\varpi} \mid z$ in $\mathcal{O}_7$. -/
lemma evalO7_cast_eq_zero_iff_wbar_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    (z : O7) :
    ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p) (evalO7 p hp2 r2 hr2 z) = 0 ↔
      wbar x y ∣ z := by
  have hp : p.Prime := Fact.out
  set castP := ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
  constructor
  · intro hz0
    have hwbar_ne : wbar x y ≠ 0 := by
      intro h0
      have hn := wbar_norm p x y hxy
      rw [h0, (O7.norm_eq_zero_iff 0).mpr rfl] at hn
      exact hp.ne_zero hn.symm
    obtain ⟨q, rem, hqr, hlt⟩ := O7.exists_div_mod z (wbar x y) hwbar_ne
    rw [wbar_norm p x y hxy] at hlt
    have hrem0 : castP (evalO7 p hp2 r2 hr2 rem) = 0 := by
      have h1 := congrArg (fun t => castP (evalO7 p hp2 r2 hr2 t)) hqr
      simp only [map_add, map_mul, hz0, hwbar_mod, zero_mul, zero_add] at h1
      exact h1.symm
    -- From castP (evalO7 rem) = 0, show p ∣ rem.norm!
    have hp_dvd_rem : p ∣ rem.norm := by
      -- Notice (evalO7 rem) * (evalO7 (conj rem)) = evalO7 (rem.norm) = rem.norm in ZMod (p^2)!
      set remc : O7 := ⟨rem.a + rem.b, -rem.b⟩
      have hmul_norm : rem * remc = (rem.norm : O7) := by
        ext
        · simp only [O7.mul_a, O7.natCast_a, remc]
          have h := O7.norm_coe rem
          simp only [O7.normZ] at h
          linear_combination -h
        · simp only [O7.mul_b, O7.natCast_b, remc]; ring
      have h0 : castP (evalO7 p hp2 r2 hr2 (rem * remc)) = 0 := by
        rw [map_mul, map_mul, hrem0, zero_mul]
      rw [hmul_norm, map_natCast, map_natCast] at h0
      exact (ZMod.natCast_eq_zero_iff rem.norm p).mp h0
    have hrem_norm0 : rem.norm = 0 := by
      obtain ⟨k, hk⟩ := hp_dvd_rem
      rcases k with _ | k
      · omega
      · nlinarith
    have hrem_eq0 : rem = 0 := (O7.norm_eq_zero_iff rem).mp hrem_norm0
    exact ⟨q, by rw [hqr, hrem_eq0, add_zero]⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_mul, hwbar_mod, zero_mul]

/-- An element of $\mathbb{Z}/p^2\mathbb{Z}$ is a unit iff its reduction mod $p$ is nonzero. -/
lemma isUnit_zmod_sq_iff (p : ℕ) [Fact p.Prime] (a : ZMod (p ^ 2)) :
    IsUnit a ↔ ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p) a ≠ 0 := by
  have hp : p.Prime := Fact.out
  set castP := ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : castP (u : ZMod (p ^ 2)) * castP ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hne
    have hcop : Nat.Coprime a.val (p ^ 2) := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right 2
      intro hdvd
      apply hne
      have hcast : castP a = (a.val : ZMod p) := by
        have h1 : (a.val : ZMod (p ^ 2)) = a := ZMod.natCast_zmod_val a
        conv_lhs => rw [← h1]
        rw [map_natCast]
      rw [hcast]
      exact (ZMod.natCast_eq_zero_iff a.val p).mpr hdvd
    have hu := (ZMod.isUnit_iff_coprime a.val (p ^ 2)).mpr hcop
    rwa [ZMod.natCast_zmod_val] at hu

/-- `wbar` is prime in `O7` (since its norm is prime `p`). -/
lemma wbar_dvd_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {a b : O7} (h : wbar x y ∣ a * b) : wbar x y ∣ a ∨ wbar x y ∣ b := by
  simp only [← evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod] at h ⊢
  rw [map_mul, map_mul] at h
  exact mul_eq_zero.mp h

/-- The localization subring $R_{\mathfrak{p}} \subset K_7$ of elements with denominator
not divisible by $\bar{\varpi}$. -/
def isPInt (x y : ℤ) (z : K7) : Prop :=
  ∃ a b : O7, ¬ wbar x y ∣ b ∧ z = O7.toK7 a / O7.toK7 b

lemma isPInt_zero (x y : ℤ) (p : ℕ) [Fact p.Prime] (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) :
    isPInt x y 0 := by
  have hp : p.Prime := Fact.out
  refine ⟨0, 1, ?_, by simp⟩
  rintro ⟨c, hc⟩
  have hn := congrArg O7.norm hc
  rw [O7.norm_mul, wbar_norm p x y hxy] at hn
  have h1 : (1 : O7).norm = 1 := by simp [O7.norm, O7.normZ]
  rw [h1] at hn
  have hp1 : p ∣ 1 := ⟨c.norm, hn⟩
  exact hp.not_dvd_one hp1

lemma isPInt_one (x y : ℤ) (p : ℕ) [Fact p.Prime] (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) :
    isPInt x y 1 := by
  have hp : p.Prime := Fact.out
  refine ⟨1, 1, ?_, by simp⟩
  rintro ⟨c, hc⟩
  have hn := congrArg O7.norm hc
  rw [O7.norm_mul, wbar_norm p x y hxy] at hn
  have h1 : (1 : O7).norm = 1 := by simp [O7.norm, O7.normZ]
  rw [h1] at hn
  exact hp.not_dvd_one ⟨c.norm, hn⟩

lemma isPInt_of_O7 (x y : ℤ) (p : ℕ) [Fact p.Prime] (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) (a : O7) :
    isPInt x y (O7.toK7 a) := by
  obtain ⟨_, b, hb, h1⟩ := isPInt_one x y p hxy
  refine ⟨a, 1, ?_, by simp⟩
  intro hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hn := congrArg O7.norm hc
  rw [O7.norm_mul, wbar_norm p x y hxy] at hn
  have h1n : (1 : O7).norm = 1 := by simp [O7.norm, O7.normZ]
  rw [h1n] at hn
  exact (Fact.out : p.Prime).not_dvd_one ⟨c.norm, hn⟩

lemma isPInt_add (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) : isPInt x y (z1 + z2) := by
  rcases h1 with ⟨a1, b1, hb1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, rfl⟩
  have hb1_ne : O7.toK7 b1 ≠ 0 := by
    intro h0; exact hb1 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hb2_ne : O7.toK7 b2 ≠ 0 := by
    intro h0; exact hb2 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, ?_, ?_⟩
  · intro hdvd
    rcases wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod hdvd with h | h
    · exact hb1 h
    · exact hb2 h
  · simp only [map_add, map_mul]
    field_simp [hb1_ne, hb2_ne]

lemma isPInt_neg {x y : ℤ} {z : K7} (h : isPInt x y z) : isPInt x y (-z) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by simp [neg_div]⟩

lemma isPInt_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) : isPInt x y (z1 * z2) := by
  rcases h1 with ⟨a1, b1, hb1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, ?_, ?_⟩
  · intro hdvd
    rcases wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod hdvd with h | h
    · exact hb1 h
    · exact hb2 h
  · simp only [map_mul]; ring

/-- Factorization of any nonzero element of `O7` into a power of `wbar` times a non-multiple. -/
lemma O7_factor_wbar (p : ℕ) [Fact p.Prime] (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (a : O7) (ha : a ≠ 0) :
    ∃ (k : ℕ) (u : O7), ¬ wbar x y ∣ u ∧ a = wbar x y ^ k * u := by
  have hp : p.Prime := Fact.out
  -- Strong induction on a.norm
  induction hn : a.norm using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hdvd : wbar x y ∣ a
    · obtain ⟨b, hb⟩ := hdvd
      have hb_ne : b ≠ 0 := by rintro rfl; simp at hb; exact ha hb
      have hb_norm : b.norm < n := by
        rw [← hn, hb, O7.norm_mul, wbar_norm p x y hxy]
        have hb_pos : 0 < b.norm := (O7.norm_pos_iff b).mpr hb_ne
        have hp_gt1 : 1 < p := hp.one_lt
        nlinarith
      obtain ⟨k, u, hu, hbu⟩ := ih b.norm hb_norm b hb_ne rfl
      refine ⟨k + 1, u, hu, ?_⟩
      rw [hb, hbu, pow_succ']; ring
    · exact ⟨0, a, hdvd, by simp⟩

/-- Factorization of any nonzero element of `K7` as $\bar{\varpi}^k \cdot u$ with $k \in \mathbb{Z}$
and $u, u^{-1} \in R_{\mathfrak{p}}$. -/
lemma K7_factor_wbar (p : ℕ) [Fact p.Prime] (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (z : K7) (hz : z ≠ 0) :
    ∃ (k : ℤ) (a b : O7), ¬ wbar x y ∣ a ∧ ¬ wbar x y ∣ b ∧
      z = O7.toK7 (wbar x y) ^ k * (O7.toK7 a / O7.toK7 b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨num, den, hden_pos, rfl⟩ := O7.exists_O7_div_nat z
  have hnum_ne : num ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hz; exact hz rfl
  have hden_ne : (den : O7) ≠ 0 := by
    intro h0; have := congrArg O7.a h0; simp at this; omega
  obtain ⟨k1, a, ha, hnum_eq⟩ := O7_factor_wbar p x y hxy num hnum_ne
  obtain ⟨k2, b, hb, hden_eq⟩ := O7_factor_wbar p x y hxy (den : O7) hden_ne
  have hw_ne : O7.toK7 (wbar x y) ≠ 0 := by
    intro h0
    have h1 := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm)
    have hn := wbar_norm p x y hxy
    rw [h1, (O7.norm_eq_zero_iff 0).mpr rfl] at hn
    exact hp.ne_zero hn.symm
  have hb_ne : O7.toK7 b ≠ 0 := by
    intro h0; exact hb (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  refine ⟨(k1 : ℤ) - (k2 : ℤ), a, b, ha, hb, ?_⟩
  rw [hnum_eq, hden_eq, map_mul, map_mul, map_pow, map_pow, zpow_sub₀ hw_ne,
    zpow_natCast, zpow_natCast]
  field_simp [hw_ne, hb_ne]

/-- The well-defined ring homomorphism $R_{\mathfrak{p}} \to \mathbb{Z}/p^2\mathbb{Z}$. -/
noncomputable def toZMod2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ)
    (z : K7) (hz : isPInt x y z) : ZMod (p ^ 2) :=
  evalO7 p hp2 r2 hr2 hz.choose * (evalO7 p hp2 r2 hr2 hz.choose_spec.choose)⁻¹

lemma toZMod2_eq_of_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) (a b : O7) (hb : ¬ wbar x y ∣ b)
    (hzeq : z = O7.toK7 a / O7.toK7 b) :
    toZMod2 p hp2 r2 hr2 x y z hz =
      evalO7 p hp2 r2 hr2 a * (evalO7 p hp2 r2 hr2 b)⁻¹ := by
  let a' : O7 := hz.choose
  let b' : O7 := hz.choose_spec.choose
  change evalO7 p hp2 r2 hr2 a' * (evalO7 p hp2 r2 hr2 b')⁻¹ =
    evalO7 p hp2 r2 hr2 a * (evalO7 p hp2 r2 hr2 b)⁻¹
  have hb' : ¬ wbar x y ∣ b' := hz.choose_spec.choose_spec.1
  have heq : O7.toK7 a / O7.toK7 b = O7.toK7 a' / O7.toK7 b' :=
    hzeq.symm.trans hz.choose_spec.choose_spec.2
  have hb_ne : O7.toK7 b ≠ 0 := by
    intro h0; exact hb (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hb'_ne : O7.toK7 b' ≠ 0 := by
    intro h0; exact hb' (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hcross : a * b' = a' * b := by
    apply O7.toK7_injective
    simp only [map_mul]
    rw [div_eq_div_iff hb_ne hb'_ne] at heq
    exact heq
  have hu_b : IsUnit (evalO7 p hp2 r2 hr2 b) :=
    (isUnit_zmod_sq_iff p _).mpr
      (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b).mp hb)
  have hu_b' : IsUnit (evalO7 p hp2 r2 hr2 b') :=
    (isUnit_zmod_sq_iff p _).mpr
      (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b').mp hb')
  have hbi : evalO7 p hp2 r2 hr2 b * (evalO7 p hp2 r2 hr2 b)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu_b
  have hb'i : evalO7 p hp2 r2 hr2 b' * (evalO7 p hp2 r2 hr2 b')⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu_b'
  have hcross_z := congrArg (evalO7 p hp2 r2 hr2) hcross
  simp only [map_mul] at hcross_z
  generalize evalO7 p hp2 r2 hr2 a = ea at hcross_z ⊢
  generalize evalO7 p hp2 r2 hr2 b = eb at hcross_z hbi ⊢
  generalize evalO7 p hp2 r2 hr2 a' = ea' at hcross_z ⊢
  generalize evalO7 p hp2 r2 hr2 b' = eb' at hcross_z hb'i ⊢
  calc ea' * eb'⁻¹
      = (ea' * (eb * eb⁻¹)) * eb'⁻¹ := by rw [hbi, mul_one]
    _ = (ea' * eb) * eb'⁻¹ * eb⁻¹ := by ring
    _ = (ea * eb') * eb'⁻¹ * eb⁻¹ := by rw [hcross_z]
    _ = ea * (eb' * eb'⁻¹) * eb⁻¹ := by ring
    _ = ea * eb⁻¹ := by rw [hb'i, mul_one]

lemma toZMod2_of_O7 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    (a : O7) (hz : isPInt x y (O7.toK7 a)) :
    toZMod2 p hp2 r2 hr2 x y (O7.toK7 a) hz = evalO7 p hp2 r2 hr2 a := by
  have hb1 : ¬ wbar x y ∣ 1 := by
    rintro ⟨c, hc⟩
    have hn := congrArg O7.norm hc
    rw [O7.norm_mul, wbar_norm p x y hxy] at hn
    have h1n : (1 : O7).norm = 1 := by simp [O7.norm, O7.normZ]
    rw [h1n] at hn
    exact (Fact.out : p.Prime).not_dvd_one ⟨c.norm, hn⟩
  rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod hz a 1 hb1 (by simp)]
  simp

lemma isPInt_sub (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) : isPInt x y (z1 - z2) := by
  rw [sub_eq_add_neg]
  exact isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod h1 (isPInt_neg h2)

lemma isPInt_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z : K7} (h : isPInt x y z) (n : ℕ) : isPInt x y (z ^ n) := by
  induction n with
  | zero => simpa using isPInt_of_O7 x y p hxy 1
  | succ n ih => rw [pow_succ]; exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod ih h

lemma isPInt_inv_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) : isPInt x y ((2 : K7)⁻¹) := by
  refine ⟨1, 2, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hn := congrArg O7.norm hc
    rw [O7.norm_mul, wbar_norm p x y hxy] at hn
    have h2n : (2 : O7).norm = 4 := by
      have : (2 : O7) = ⟨2, 0⟩ := rfl
      rw [this]; simp [O7.norm, O7.normZ]
    rw [h2n] at hn
    have hp_dvd : p ∣ 2 * 2 := ⟨c.norm, by omega⟩
    have hp_dvd2 : p ∣ 2 := ((Fact.out : p.Prime).dvd_mul.mp hp_dvd).elim id id
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hp_dvd2)
  · rw [map_one, map_ofNat, one_div]

lemma toZMod2_add (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (h12 : isPInt x y (z1 + z2)) :
    toZMod2 p hp2 r2 hr2 x y (z1 + z2) h12 =
      toZMod2 p hp2 r2 hr2 x y z1 h1 + toZMod2 p hp2 r2 hr2 x y z2 h2 := by
  have ⟨a1, b1, hb1, hz1⟩ := h1
  have ⟨a2, b2, hb2, hz2⟩ := h2
  have hb1_ne : O7.toK7 b1 ≠ 0 := by
    intro h0; exact hb1 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hb2_ne : O7.toK7 b2 ≠ 0 := by
    intro h0; exact hb2 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hsum_eq : z1 + z2 = O7.toK7 (a1 * b2 + a2 * b1) / O7.toK7 (b1 * b2) := by
    rw [hz1, hz2]; simp only [map_add, map_mul]; field_simp [hb1_ne, hb2_ne]
  have hb12 : ¬ wbar x y ∣ b1 * b2 := fun hd =>
    (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod hd).elim hb1 hb2
  rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod h1 a1 b1 hb1 hz1,
      toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod h2 a2 b2 hb2 hz2,
      toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod h12 (a1 * b2 + a2 * b1) (b1 * b2) hb12 hsum_eq]
  rw [map_add, map_mul, map_mul, map_mul]
  have hu1 : IsUnit (evalO7 p hp2 r2 hr2 b1) :=
    (isUnit_zmod_sq_iff p _).mpr
      (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b1).mp hb1)
  have hu2 : IsUnit (evalO7 p hp2 r2 hr2 b2) :=
    (isUnit_zmod_sq_iff p _).mpr
      (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b2).mp hb2)
  have hu12 : IsUnit (evalO7 p hp2 r2 hr2 b1 * evalO7 p hp2 r2 hr2 b2) := hu1.mul hu2
  have hi1 : evalO7 p hp2 r2 hr2 b1 * (evalO7 p hp2 r2 hr2 b1)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu1
  have hi2 : evalO7 p hp2 r2 hr2 b2 * (evalO7 p hp2 r2 hr2 b2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have hi12 : (evalO7 p hp2 r2 hr2 b1 * evalO7 p hp2 r2 hr2 b2) *
      (evalO7 p hp2 r2 hr2 b1 * evalO7 p hp2 r2 hr2 b2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu12
  generalize evalO7 p hp2 r2 hr2 a1 = ea1
  generalize evalO7 p hp2 r2 hr2 a2 = ea2
  generalize evalO7 p hp2 r2 hr2 b1 = eb1 at hi1 hi12 ⊢
  generalize evalO7 p hp2 r2 hr2 b2 = eb2 at hi2 hi12 ⊢
  have hinv_mul : (eb1 * eb2)⁻¹ = eb1⁻¹ * eb2⁻¹ := by
    calc (eb1 * eb2)⁻¹ = ((eb1 * eb1⁻¹) * (eb2 * eb2⁻¹)) * (eb1 * eb2)⁻¹ := by
          rw [hi1, hi2]; ring
      _ = (eb1⁻¹ * eb2⁻¹) * (eb1 * eb2 * (eb1 * eb2)⁻¹) := by ring
      _ = eb1⁻¹ * eb2⁻¹ := by rw [hi12, mul_one]
  rw [hinv_mul]
  calc (ea1 * eb2 + ea2 * eb1) * (eb1⁻¹ * eb2⁻¹)
      = ea1 * eb1⁻¹ * (eb2 * eb2⁻¹) + ea2 * eb2⁻¹ * (eb1 * eb1⁻¹) := by ring
    _ = ea1 * eb1⁻¹ + ea2 * eb2⁻¹ := by rw [hi1, hi2, mul_one, mul_one]

lemma toZMod2_neg (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) (hnz : isPInt x y (-z)) :
    toZMod2 p hp2 r2 hr2 x y (-z) hnz = -toZMod2 p hp2 r2 hr2 x y z hz := by
  have ⟨a, b, hb, hzeq⟩ := hz
  rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod hz a b hb hzeq,
      toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod hnz (-a) b hb (by rw [hzeq]; simp [neg_div])]
  simp

lemma toZMod2_sub (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (h12 : isPInt x y (z1 - z2)) :
    toZMod2 p hp2 r2 hr2 x y (z1 - z2) h12 =
      toZMod2 p hp2 r2 hr2 x y z1 h1 - toZMod2 p hp2 r2 hr2 x y z2 h2 := by
  have h12' : isPInt x y (z1 + (-z2)) := by rwa [← sub_eq_add_neg]
  have hsub : toZMod2 p hp2 r2 hr2 x y (z1 - z2) h12 =
      toZMod2 p hp2 r2 hr2 x y (z1 + (-z2)) h12' := by
    congr 1; exact sub_eq_add_neg z1 z2
  rw [hsub, toZMod2_add p hp2 r2 hr2 x y hxy hwbar_mod h1 (isPInt_neg h2) h12',
      toZMod2_neg p hp2 r2 hr2 x y hxy hwbar_mod h2 (isPInt_neg h2), sub_eq_add_neg]

lemma toZMod2_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (h12 : isPInt x y (z1 * z2)) :
    toZMod2 p hp2 r2 hr2 x y (z1 * z2) h12 =
      toZMod2 p hp2 r2 hr2 x y z1 h1 * toZMod2 p hp2 r2 hr2 x y z2 h2 := by
  have ⟨a1, b1, hb1, hz1⟩ := h1
  have ⟨a2, b2, hb2, hz2⟩ := h2
  have hprod_eq : z1 * z2 = O7.toK7 (a1 * a2) / O7.toK7 (b1 * b2) := by
    rw [hz1, hz2]; simp only [map_mul]; ring
  have hb12 : ¬ wbar x y ∣ b1 * b2 := fun hd =>
    (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod hd).elim hb1 hb2
  rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod h1 a1 b1 hb1 hz1,
      toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod h2 a2 b2 hb2 hz2,
      toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod h12 (a1 * a2) (b1 * b2) hb12 hprod_eq]
  rw [map_mul, map_mul]
  have hu1 : IsUnit (evalO7 p hp2 r2 hr2 b1) :=
    (isUnit_zmod_sq_iff p _).mpr
      (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b1).mp hb1)
  have hu2 : IsUnit (evalO7 p hp2 r2 hr2 b2) :=
    (isUnit_zmod_sq_iff p _).mpr
      (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b2).mp hb2)
  have hu12 : IsUnit (evalO7 p hp2 r2 hr2 b1 * evalO7 p hp2 r2 hr2 b2) := hu1.mul hu2
  have hi1 : evalO7 p hp2 r2 hr2 b1 * (evalO7 p hp2 r2 hr2 b1)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu1
  have hi2 : evalO7 p hp2 r2 hr2 b2 * (evalO7 p hp2 r2 hr2 b2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have hi12 : (evalO7 p hp2 r2 hr2 b1 * evalO7 p hp2 r2 hr2 b2) *
      (evalO7 p hp2 r2 hr2 b1 * evalO7 p hp2 r2 hr2 b2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu12
  generalize evalO7 p hp2 r2 hr2 a1 = ea1
  generalize evalO7 p hp2 r2 hr2 a2 = ea2
  generalize evalO7 p hp2 r2 hr2 b1 = eb1 at hi1 hi12 ⊢
  generalize evalO7 p hp2 r2 hr2 b2 = eb2 at hi2 hi12 ⊢
  have hinv_mul : (eb1 * eb2)⁻¹ = eb1⁻¹ * eb2⁻¹ := by
    calc (eb1 * eb2)⁻¹ = ((eb1 * eb1⁻¹) * (eb2 * eb2⁻¹)) * (eb1 * eb2)⁻¹ := by
          rw [hi1, hi2]; ring
      _ = (eb1⁻¹ * eb2⁻¹) * (eb1 * eb2 * (eb1 * eb2)⁻¹) := by ring
      _ = eb1⁻¹ * eb2⁻¹ := by rw [hi12, mul_one]
  rw [hinv_mul]; ring

lemma toZMod2_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) (n : ℕ) (hzn : isPInt x y (z ^ n)) :
    toZMod2 p hp2 r2 hr2 x y (z ^ n) hzn = (toZMod2 p hp2 r2 hr2 x y z hz) ^ n := by
  induction n with
  | zero =>
    have h1 : toZMod2 p hp2 r2 hr2 x y (O7.toK7 1) (isPInt_of_O7 x y p hxy 1) = 1 := by
      rw [toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod 1]; simp
    have hEq : z ^ 0 = O7.toK7 1 := by simp
    calc toZMod2 p hp2 r2 hr2 x y (z ^ 0) hzn
        = toZMod2 p hp2 r2 hr2 x y (O7.toK7 1) (isPInt_of_O7 x y p hxy 1) := by
          congr 1
      _ = 1 := h1
      _ = (toZMod2 p hp2 r2 hr2 x y z hz) ^ 0 := by simp
  | succ n ih =>
    have hzn' : isPInt x y (z ^ n) := isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod hz n
    have hEq : z ^ (n + 1) = z ^ n * z := pow_succ z n
    have hm : isPInt x y (z ^ n * z) := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod hzn' hz
    calc toZMod2 p hp2 r2 hr2 x y (z ^ (n + 1)) hzn
        = toZMod2 p hp2 r2 hr2 x y (z ^ n * z) hm := by congr 1
      _ = toZMod2 p hp2 r2 hr2 x y (z ^ n) hzn' * toZMod2 p hp2 r2 hr2 x y z hz :=
          toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod hzn' hz hm
      _ = (toZMod2 p hp2 r2 hr2 x y z hz) ^ n * toZMod2 p hp2 r2 hr2 x y z hz := by
          rw [ih hzn']
      _ = (toZMod2 p hp2 r2 hr2 x y z hz) ^ (n + 1) := (pow_succ _ n).symm

lemma cast_toZMod2_eq_zero_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) :
    ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y z hz) = 0 ↔
      isPInt x y (z / O7.toK7 (wbar x y)) := by
  have ⟨a, b, hb, hzeq⟩ := hz
  rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod hz a b hb hzeq, map_mul]
  have hu_b : IsUnit (evalO7 p hp2 r2 hr2 b) :=
    (isUnit_zmod_sq_iff p _).mpr
      (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod b).mp hb)
  have hbi : evalO7 p hp2 r2 hr2 b * (evalO7 p hp2 r2 hr2 b)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu_b
  have hbi_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 b) *
      ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      ((evalO7 p hp2 r2 hr2 b)⁻¹) = 1 := by
    rw [← map_mul, hbi, map_one]
  have hinv_ne : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      ((evalO7 p hp2 r2 hr2 b)⁻¹) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hbi_mod; exact zero_ne_one hbi_mod
  have hw_ne : O7.toK7 (wbar x y) ≠ 0 := by
    intro h0
    have h1 := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm)
    have hn := wbar_norm p x y hxy
    rw [h1, (O7.norm_eq_zero_iff 0).mpr rfl] at hn
    exact (Fact.out : p.Prime).ne_zero hn.symm
  have hb_ne : O7.toK7 b ≠ 0 := by
    intro h0; exact hb (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  constructor
  · intro h0
    have ha0 : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (evalO7 p hp2 r2 hr2 a) = 0 := (mul_eq_zero.mp h0).resolve_right hinv_ne
    obtain ⟨c, hc⟩ := (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod a).mp ha0
    refine ⟨c, b, hb, ?_⟩
    rw [hzeq, hc, map_mul]
    field_simp [hw_ne, hb_ne]
  · rintro ⟨c, d, hd, hdiv⟩
    have hd_ne : O7.toK7 d ≠ 0 := by
      intro h0; exact hd (by
        have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
    have hcross : a * d = wbar x y * (c * b) := by
      apply O7.toK7_injective
      simp only [map_mul]
      rw [hzeq, div_div, div_eq_div_iff (mul_ne_zero hb_ne hw_ne) hd_ne] at hdiv
      linear_combination hdiv
    have hwdvd : wbar x y ∣ a * d := ⟨c * b, hcross⟩
    have hwa : wbar x y ∣ a := (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod hwdvd).resolve_right hd
    have ha0 := (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod a).mpr hwa
    rw [ha0, zero_mul]

lemma isPInt_div_of_cast_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2)
    (hu : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y z2 h2) ≠ 0) :
    isPInt x y (z1 / z2) := by
  have ⟨a1, b1, hb1, hz1⟩ := h1
  have ⟨a2, b2, hb2, hz2⟩ := h2
  have ha2_not_dvd : ¬ wbar x y ∣ a2 := by
    intro hwa
    apply hu
    rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod h2 a2 b2 hb2 hz2, map_mul]
    rw [(evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod a2).mpr hwa, zero_mul]
  have hb1_ne : O7.toK7 b1 ≠ 0 := by
    intro h0; exact hb1 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have ha2_ne : O7.toK7 a2 ≠ 0 := by
    intro h0; exact ha2_not_dvd (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hb2_ne : O7.toK7 b2 ≠ 0 := by
    intro h0; exact hb2 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  refine ⟨a1 * b2, b1 * a2, fun hd =>
    (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod hd).elim hb1 ha2_not_dvd, ?_⟩
  rw [hz1, hz2]; simp only [map_mul]; field_simp [hb1_ne, ha2_ne, hb2_ne]

lemma evalO7_wbar_sq_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ)
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0) :
    evalO7 p hp2 r2 hr2 (wbar x y) ^ 2 = 0 := by
  have hp_dvd : (p : ℕ) ∣ (evalO7 p hp2 r2 hr2 (wbar x y)).val := by
    have hc := hwbar_mod
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hc
    exact hc
  obtain ⟨k, hk⟩ := hp_dvd
  have heq : evalO7 p hp2 r2 hr2 (wbar x y) = ((p * k : ℕ) : ZMod (p ^ 2)) := by
    rw [← hk, ZMod.natCast_zmod_val]
  rw [heq, ← Nat.cast_pow]
  have hdvd : p ^ 2 ∣ (p * k) ^ 2 := ⟨k ^ 2, by ring⟩
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

lemma toZMod2_eq_zero_of_isPInt_div_wbar_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) (hsq : isPInt x y (z / O7.toK7 (wbar x y) ^ 2)) :
    toZMod2 p hp2 r2 hr2 x y z hz = 0 := by
  have hw_ne : O7.toK7 (wbar x y) ≠ 0 := by
    intro h0
    have h1 := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm)
    have hn := wbar_norm p x y hxy
    rw [h1, (O7.norm_eq_zero_iff 0).mpr rfl] at hn
    exact (Fact.out : p.Prime).ne_zero hn.symm
  have hzeq : z = O7.toK7 (wbar x y ^ 2) * (z / O7.toK7 (wbar x y) ^ 2) := by
    rw [map_pow]; field_simp [hw_ne]
  have hw2 : isPInt x y (O7.toK7 (wbar x y ^ 2)) := isPInt_of_O7 x y p hxy (wbar x y ^ 2)
  have hm : isPInt x y (O7.toK7 (wbar x y ^ 2) * (z / O7.toK7 (wbar x y) ^ 2)) :=
    isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod hw2 hsq
  calc toZMod2 p hp2 r2 hr2 x y z hz
      = toZMod2 p hp2 r2 hr2 x y (O7.toK7 (wbar x y ^ 2) * (z / O7.toK7 (wbar x y) ^ 2)) hm := by
        congr 1
    _ = toZMod2 p hp2 r2 hr2 x y (O7.toK7 (wbar x y ^ 2)) hw2 *
          toZMod2 p hp2 r2 hr2 x y (z / O7.toK7 (wbar x y) ^ 2) hsq :=
        toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod hw2 hsq hm
    _ = evalO7 p hp2 r2 hr2 (wbar x y ^ 2) *
          toZMod2 p hp2 r2 hr2 x y (z / O7.toK7 (wbar x y) ^ 2) hsq := by
        rw [toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod]
    _ = 0 := by
        rw [map_pow, evalO7_wbar_sq_eq_zero p hp2 r2 hr2 x y hwbar_mod, zero_mul]

end Localization

end K7


/-! ### Part 5: Formal logarithm $L_u$, CM endomorphism, Euler addition, and height identity -/

@[simp] lemma k7_ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : K7).re = OfNat.ofNat n := rfl
@[simp] lemma k7_ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : K7).im = 0 := rfl

lemma legendrePolyU_three_term (n : ℕ) :
    C ((n + 2 : ℕ) : ℚ) * legendrePolyU (n + 2) =
      C ((2 * n + 3 : ℕ) : ℚ) * (2 * X + 1) * legendrePolyU (n + 1) -
      C ((n + 1 : ℕ) : ℚ) * legendrePolyU n := by
  ext k
  have h2x1 : C ((2 * n + 3 : ℕ) : ℚ) * (2 * X + 1) * legendrePolyU (n + 1) =
      C (2 * ((2 * n + 3 : ℕ) : ℚ)) * (X * legendrePolyU (n + 1)) +
      C ((2 * n + 3 : ℕ) : ℚ) * legendrePolyU (n + 1) := by
    rw [map_mul, map_ofNat]; ring
  rw [h2x1, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  cases k with
  | zero =>
    simp only [mul_coeff_zero, coeff_X_zero, coeff_legendrePolyU, Nat.choose_zero_right,
      mul_one, Nat.cast_one]
    push_cast; ring
  | succ k =>
    rw [coeff_X_mul, coeff_legendrePolyU, coeff_legendrePolyU, coeff_legendrePolyU, coeff_legendrePolyU]
    -- Multiply both sides by (k + 1)^2 and reduce everything to b(n+1, k) = C(n+1, k) * C(n+1+k, k)!
    have hk_ne : (((k + 1) ^ 2 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk_ne
    -- Identities in ℕ:
    -- (1) (k+1)^2 * C(n+1, k+1) * C(n+1+(k+1), k+1) = (n+1-k)*(n+2+k) * C(n+1, k) * C(n+1+k, k)
    have hid1 : (k + 1) ^ 2 * ((n + 1).choose (k + 1) * (n + 1 + (k + 1)).choose (k + 1)) =
        (n + 1 - k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by
      have ha : (k + 1) * (n + 1).choose (k + 1) = (n + 1 - k) * (n + 1).choose k := by
        have := Nat.choose_succ_right_eq (n + 1) k; linarith
      have hb : (k + 1) * (n + 1 + (k + 1)).choose (k + 1) = (n + 2 + k) * (n + 1 + k).choose k := by
        have h := mul_choose_succ (n + 1 + k) k
        have hadd : n + 1 + (k + 1) = n + 1 + k + 1 := by omega
        have hadd2 : n + 1 + k + 1 = n + 2 + k := by omega
        rw [hadd]; rw [hadd2] at h ⊢; exact h
      calc (k + 1) ^ 2 * ((n + 1).choose (k + 1) * (n + 1 + (k + 1)).choose (k + 1))
          = ((k + 1) * (n + 1).choose (k + 1)) * ((k + 1) * (n + 1 + (k + 1)).choose (k + 1)) := by ring
        _ = ((n + 1 - k) * (n + 1).choose k) * ((n + 2 + k) * (n + 1 + k).choose k) := by rw [ha, hb]
        _ = (n + 1 - k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by ring
    -- (2) (k+1)^2 * C(n+2, k+1) * C(n+2+(k+1), k+1) = (n+3+k)*(n+2+k) * C(n+1, k) * C(n+1+k, k)
    have hid2 : (k + 1) ^ 2 * ((n + 2).choose (k + 1) * (n + 2 + (k + 1)).choose (k + 1)) =
        (n + 3 + k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by
      have ha : (k + 1) * (n + 2).choose (k + 1) = (n + 2) * (n + 1).choose k :=
        mul_choose_succ (n + 1) k
      have hb : (k + 1) * (n + 2 + (k + 1)).choose (k + 1) = (n + 3 + k) * (n + 2 + k).choose k := by
        have h := mul_choose_succ (n + 2 + k) k
        have h1 : n + 2 + (k + 1) = n + 2 + k + 1 := by omega
        have h2 : n + 2 + k + 1 = n + 3 + k := by omega
        rw [h1]; rw [h2] at h ⊢; exact h
      -- Also (n + 2) * C(n + 2 + k, k) = (n + 2 + k) * C(n + 1 + k, k)!
      have hc : (n + 2) * (n + 2 + k).choose k = (n + 2 + k) * (n + 1 + k).choose k := by
        have h := mul_choose_succ (n + 1 + k) (n + 1)
        have hs1 : (n + 1 + k + 1).choose (n + 1 + 1) = (n + 2 + k).choose k := by
          have hs := Nat.choose_symm (show k ≤ n + 2 + k by omega)
          have hsub : n + 2 + k - k = n + 2 := by omega
          rw [hsub] at hs; simpa [show n + 1 + k + 1 = n + 2 + k by omega] using hs
        have hs2 : (n + 1 + k).choose (n + 1) = (n + 1 + k).choose k := by
          have hs := Nat.choose_symm (show k ≤ n + 1 + k by omega)
          have hsub : n + 1 + k - k = n + 1 := by omega
          rw [hsub] at hs; exact hs
        rw [hs1, hs2] at h
        simpa [show n + 1 + k + 1 = n + 2 + k by omega] using h
      calc (k + 1) ^ 2 * ((n + 2).choose (k + 1) * (n + 2 + (k + 1)).choose (k + 1))
          = ((k + 1) * (n + 2).choose (k + 1)) * ((k + 1) * (n + 2 + (k + 1)).choose (k + 1)) := by ring
        _ = ((n + 2) * (n + 1).choose k) * ((n + 3 + k) * (n + 2 + k).choose k) := by rw [ha, hb]
        _ = (n + 3 + k) * ((n + 2) * (n + 2 + k).choose k) * (n + 1).choose k := by ring
        _ = (n + 3 + k) * ((n + 2 + k) * (n + 1 + k).choose k) * (n + 1).choose k := by rw [hc]
        _ = (n + 3 + k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by ring
    -- (3) (k+1)^2 * C(n, k+1) * C(n+(k+1), k+1) = (n - k)*(n + 1 - k) * C(n+1, k) * C(n+1+k, k)
    have hid3 : (k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)) =
        (n - k) * (n + 1 - k) * ((n + 1).choose k * (n + 1 + k).choose k) := by
      by_cases hkn : k ≤ n
      · have ha : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
          have := Nat.choose_succ_right_eq n k; linarith
        have hb : (k + 1) * (n + (k + 1)).choose (k + 1) = (n + 1 + k) * (n + k).choose k := by
          have h := mul_choose_succ (n + k) k
          have h1 : n + (k + 1) = n + k + 1 := by omega
          have h2 : n + k + 1 = n + 1 + k := by omega
          rw [h1]; rw [h2] at h ⊢; exact h
        -- (n + 1) * C(n, k) = (n + 1 - k) * C(n + 1, k) and (n + 1 + k) * C(n + k, k) = (n + 1) * C(n + 1 + k, k)!
        have hc : (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
          have h := mul_choose_succ n (n - k)
          have hsub1 : n - k + 1 = n + 1 - k := by omega
          rw [hsub1] at h
          have hsym1 : (n + 1).choose (n + 1 - k) = (n + 1).choose k :=
            Nat.choose_symm (show k ≤ n + 1 by omega)
          have hsym2 : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
          rw [hsym1, hsym2] at h; linarith
        have hd : (n + 1) * (n + 1 + k).choose k = (n + 1 + k) * (n + k).choose k := by
          have h := mul_choose_succ (n + k) n
          have hs1 : (n + k + 1).choose (n + 1) = (n + 1 + k).choose k := by
            have hs := Nat.choose_symm (show k ≤ n + 1 + k by omega)
            have hsub : n + 1 + k - k = n + 1 := by omega
            rw [hsub] at hs; simpa [show n + k + 1 = n + 1 + k by omega] using hs
          have hs2 : (n + k).choose n = (n + k).choose k := by
            have hs := Nat.choose_symm (show k ≤ n + k by omega)
            have hsub : n + k - k = n := by omega
            rw [hsub] at hs; exact hs
          rw [hs1, hs2] at h
          simpa [show n + k + 1 = n + 1 + k by omega] using h
        have hprod : (n + 1) * ((k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1))) =
            (n + 1) * ((n - k) * (n + 1 - k) * ((n + 1).choose k * (n + 1 + k).choose k)) := by
          calc (n + 1) * ((k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)))
              = (n + 1) * (((k + 1) * n.choose (k + 1)) * ((k + 1) * (n + (k + 1)).choose (k + 1))) := by ring
            _ = (n + 1) * (((n - k) * n.choose k) * ((n + 1 + k) * (n + k).choose k)) := by rw [ha, hb]
            _ = (n - k) * ((n + 1) * n.choose k) * ((n + 1 + k) * (n + k).choose k) := by ring
            _ = (n - k) * ((n + 1 - k) * (n + 1).choose k) * ((n + 1) * (n + 1 + k).choose k) := by rw [hc, ← hd]
            _ = (n + 1) * ((n - k) * (n + 1 - k) * ((n + 1).choose k * (n + 1 + k).choose k)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hprod
      · have h0 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hsub0 : n - k = 0 := by omega
        simp [h0, hsub0]
    -- Cast all three to ℚ and close by linear_combination!
    have hq1 : (((k + 1) ^ 2 : ℕ) : ℚ) * (((n + 1).choose (k + 1) * (n + 1 + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((n + 1 - k : ℕ) : ℚ) * ((n + 2 + k : ℕ) : ℚ)) * (((n + 1).choose k * (n + 1 + k).choose k : ℕ) : ℚ) := by
      exact_mod_cast hid1
    have hq2 : (((k + 1) ^ 2 : ℕ) : ℚ) * (((n + 2).choose (k + 1) * (n + 2 + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((n + 3 + k : ℕ) : ℚ) * ((n + 2 + k : ℕ) : ℚ)) * (((n + 1).choose k * (n + 1 + k).choose k : ℕ) : ℚ) := by
      exact_mod_cast hid2
    have hq3 : (((k + 1) ^ 2 : ℕ) : ℚ) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((n - k : ℕ) : ℚ) * ((n + 1 - k : ℕ) : ℚ)) * (((n + 1).choose k * (n + 1 + k).choose k : ℕ) : ℚ) := by
      exact_mod_cast hid3
    -- Case split k ≤ n vs k = n + 1 vs k > n + 1 so Nat.cast_sub is clean!
    by_cases hkn : k ≤ n
    · push_cast [Nat.cast_sub hkn, Nat.cast_sub (show k ≤ n + 1 by omega)] at hq1 hq2 hq3 ⊢
      linear_combination ((n : ℚ) + 2) * hq2 - (2 * (n : ℚ) + 3) * hq1 + ((n : ℚ) + 1) * hq3
    · by_cases hkn1 : k = n + 1
      · subst hkn1
        have h0a : (n + 1 - (n + 1) : ℕ) = 0 := by omega
        have h0b : (n - (n + 1) : ℕ) = 0 := by omega
        rw [h0a] at hq1 hq3
        rw [h0b] at hq3
        push_cast at hq1 hq2 hq3 ⊢
        linear_combination ((n : ℚ) + 2) * hq2 - (2 * (n : ℚ) + 3) * hq1 + ((n : ℚ) + 1) * hq3
      · have hgt : n + 1 < k := by omega
        have h0 : (n + 1).choose k = 0 := Nat.choose_eq_zero_of_lt hgt
        rw [h0, zero_mul] at hq1 hq2 hq3 ⊢
        push_cast at hq1 hq2 hq3 ⊢
        linear_combination ((n : ℚ) + 2) * hq2 - (2 * (n : ℚ) + 3) * hq1 + ((n : ℚ) + 1) * hq3

/-- Classical three-term recurrence for Legendre polynomials:
$(n + 2) P_{n+2}(X) = (2n + 3) X P_{n+1}(X) - (n + 1) P_n(X)$. -/
lemma legendrePoly_three_term (n : ℕ) :
    C ((n + 2 : ℕ) : ℚ) * legendrePoly (n + 2) =
      C ((2 * n + 3 : ℕ) : ℚ) * X * legendrePoly (n + 1) -
      C ((n + 1 : ℕ) : ℚ) * legendrePoly n := by
  have h := congrArg (fun R : Polynomial ℚ => R.comp ((1 / 2 : ℚ) • (X - 1)))
    (legendrePolyU_three_term n)
  simp only [mul_comp, sub_comp, add_comp, C_comp, ofNat_comp, Nat.cast_ofNat, X_comp, one_comp] at h
  have h2u1 : (2 : Polynomial ℚ) * ((1 / 2 : ℚ) • (X - 1 : Polynomial ℚ)) + 1 = X := by
    rw [← C_mul']
    have h2 : (2 : Polynomial ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    calc 2 * (C (1 / 2 : ℚ) * (X - 1)) + 1 = (2 * C (1 / 2 : ℚ)) * (X - 1) + 1 := by ring
      _ = 1 * (X - 1) + 1 := by rw [h2]
      _ = X := by ring
  rw [h2u1] at h
  exact h

lemma legendrePoly_zero : legendrePoly 0 = 1 := by
  unfold legendrePoly legendrePolyU
  simp

lemma legendrePoly_one : legendrePoly 1 = X := by
  unfold legendrePoly legendrePolyU
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, mul_one, pow_zero, pow_one,
    add_comp, mul_comp, C_comp, X_comp]
  rw [← C_mul']
  have h2 : C ((2 : ℕ) : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc C (1 : ℚ) + C ((1 * 2 : ℕ) : ℚ) * (C (1 / 2 : ℚ) * (X - 1))
      = 1 + (C ((2 : ℕ) : ℚ) * C (1 / 2 : ℚ)) * (X - 1) := by
          simp only [one_mul, map_one]; ring
    _ = 1 + 1 * (X - 1) := by rw [h2]
    _ = X := by ring



/-! ### Part B2: Formal power series generating function & formal logarithm $L$ for $E_2 : Y^2 = 1 - 6\sqrt{-7} X^2 + X^4$ -/

def sqrtNeg7K7 : K7 := ⟨0, 1⟩
def t3sK7 : K7 := ⟨0, 3⟩
def a2K7 : K7 := ⟨0, 6⟩

lemma sqrtNeg7K7_sq : sqrtNeg7K7 ^ 2 = -7 := by
  ext <;> simp [sq, sqrtNeg7K7] <;> norm_num

lemma sqrtNeg7K7_ne_zero : sqrtNeg7K7 ≠ 0 := by
  intro h; have := congrArg QuadNeg7.im h; simp [sqrtNeg7K7] at this

lemma a2K7_eq : a2K7 = 6 * sqrtNeg7K7 := by
  ext <;> simp [a2K7, sqrtNeg7K7]

lemma two_mul_t3sK7 : 2 * t3sK7 = a2K7 := by
  ext <;> simp [t3sK7, a2K7] <;> norm_num

noncomputable def Acoeff (n : ℕ) : K7 :=
  (legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) t3sK7

lemma Acoeff_zero : Acoeff 0 = 1 := by
  simp [Acoeff, legendrePoly_zero]

lemma Acoeff_one : Acoeff 1 = t3sK7 := by
  simp [Acoeff, legendrePoly_one]
/-- Three-term recurrence for $P_n(-t_\alpha)$ evaluated in $K_7$. -/
private lemma eval_legendre_three_term (t : K7) (n : ℕ) :
    ((n + 2 : ℕ) : K7) * (legendrePoly (n + 2)).eval₂ (QuadNeg7.toQuad ℚ) t =
      ((2 * n + 3 : ℕ) : K7) * t * (legendrePoly (n + 1)).eval₂ (QuadNeg7.toQuad ℚ) t -
      ((n + 1 : ℕ) : K7) * (legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) t := by
  have h := congrArg (Polynomial.eval₂ (QuadNeg7.toQuad ℚ) t) (legendrePoly_three_term n)
  simp only [eval₂_mul, eval₂_sub, eval₂_C, eval₂_X] at h
  simp only [map_natCast] at h
  exact h

lemma ps_deriv_mul (f g : PowerSeries K7) :
    PowerSeries.derivative (R := K7) (f * g) =
      PowerSeries.derivative (R := K7) f * g + f * PowerSeries.derivative (R := K7) g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma ps_constantCoeff_subst_zero {a : PowerSeries K7}
    (ha0 : PowerSeries.constantCoeff a = 0) (f : PowerSeries K7) :
    PowerSeries.constantCoeff (PowerSeries.subst a f) = PowerSeries.constantCoeff f := by
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' ha f 0]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : PowerSeries.coeff 0 (a ^ d) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ha0, zero_pow hd]
    rw [h0, smul_zero]

lemma ps_subst_C {a : PowerSeries K7} (ha : PowerSeries.HasSubst a) (r : K7) :
    PowerSeries.subst a (PowerSeries.C r) = PowerSeries.C r := by
  simpa [PowerSeries.coe_substAlgHom ha] using AlgHom.commutes (PowerSeries.substAlgHom ha) r

/-- Helper: in `PowerSeries K7` (`CharZero`), a series with derivative 0 is constant. -/
lemma powerSeries_eq_C_of_deriv_eq_zero {f : PowerSeries K7}
    (hf : PowerSeries.derivative (R := K7) f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
    have h := congrArg (PowerSeries.coeff n) hf
    rw [PowerSeries.coeff_derivative, map_zero] at h
    have hne : ((n : K7) + 1) ≠ 0 := by
      have : ((n + 1 : ℕ) : K7) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa using this
    exact (mul_eq_zero.mp h).resolve_right hne

/-- Helper: in `PowerSeries K7`, `f^2 = 1` and `constantCoeff f = 1` implies `f = 1`. -/
lemma powerSeries_eq_one_of_sq_eq_one {f : PowerSeries K7} (hsq : f ^ 2 = 1)
    (h0 : PowerSeries.constantCoeff f = 1) : f = 1 := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa using h0
    | succ m =>
      have hc := congrArg (PowerSeries.coeff (m + 1)) hsq
      rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_one] at hc
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b f)] at hc
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hc
      have hmid : ∑ k ∈ Finset.range m, PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) f = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        have h1 := ih (k + 1) (by omega)
        rw [PowerSeries.coeff_one] at h1
        simp only [Nat.succ_ne_zero, ↓reduceIte] at h1
        rw [h1, zero_mul]
      rw [hmid, zero_add] at hc
      simp only [Nat.sub_self, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, h0, one_mul, mul_one] at hc
      have h2 : (2 : K7) * PowerSeries.coeff (m + 1) f = 0 := by linear_combination hc
      have h2ne : (2 : K7) ≠ 0 := by norm_num
      have hz := (mul_eq_zero.mp h2).resolve_left h2ne
      rw [PowerSeries.coeff_one]
      simp [hz]

/-- Generating function $F(z) = \sum_{n \ge 0} P_n(t) z^n \in K_7[[z]]$ satisfies
$(1 - 2 t z + z^2) F(z)^2 = 1$. -/
lemma legendre_gen_sq (t : K7) :
    let F : PowerSeries K7 := PowerSeries.mk fun n => (legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) t
    (1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2) * F ^ 2 = 1 := by
  intro F
  set Q : PowerSeries K7 := 1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2
  -- First show Q * F' = (C t - X) * F!
  have hode : Q * PowerSeries.derivative (R := K7) F = (PowerSeries.C t - PowerSeries.X) * F := by
    apply PowerSeries.ext
    intro n
    have hcoeff_F : ∀ k, PowerSeries.coeff k F = (legendrePoly k).eval₂ (QuadNeg7.toQuad ℚ) t := fun k => by
      simp [F]
    have hQ : Q = 1 + PowerSeries.C (-(2 * t)) * PowerSeries.X + PowerSeries.X ^ 2 := by
      simp only [Q, map_neg]; ring
    rw [hQ]
    simp only [add_mul, one_mul, sub_mul, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, hcoeff_F]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (show 2 ≠ 0 by decide),
        zero_mul, mul_zero, add_zero, sub_zero, zero_add, Nat.cast_zero, legendrePoly_zero,
        legendrePoly_one, eval₂_one, eval₂_X, mul_one]
    | succ m =>
      have hX2 : ∀ g : PowerSeries K7,
          PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * g) =
            if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
        intro g
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
        cases m with
        | zero => simp
        | succ r => simp [PowerSeries.coeff_succ_X_mul]
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hcoeff_F, hcoeff_F]
      cases m with
      | zero =>
        simp only [↓reduceIte, add_zero, Nat.cast_zero, zero_add, legendrePoly_zero,
          legendrePoly_one, eval₂_one, eval₂_X]
        have h2 := eval_legendre_three_term t 0
        simp only [zero_add, mul_zero, legendrePoly_zero, legendrePoly_one, eval₂_one, eval₂_X] at h2
        push_cast at h2 ⊢
        linear_combination h2
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_derivative,
          hcoeff_F]
        have hrec := eval_legendre_three_term t (r + 1)
        push_cast at hrec ⊢
        linear_combination hrec
  -- Differentiate Q * F^2:
  have hderiv : PowerSeries.derivative (R := K7) (Q * F ^ 2) = 0 := by
    have hdQ : PowerSeries.derivative (R := K7) Q = -(2 * PowerSeries.C t) + 2 * PowerSeries.X := by
      simp only [Q, map_add, map_sub, PowerSeries.derivative_one, ps_deriv_mul,
        PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow]
      simp only [zero_mul, zero_add, mul_one, map_mul, map_ofNat, Nat.cast_ofNat]
      ring
    have hdF2 : PowerSeries.derivative (R := K7) (F ^ 2) = 2 * F * PowerSeries.derivative (R := K7) F := by
      rw [PowerSeries.derivative_pow]; simp [Nat.cast_ofNat]
    rw [ps_deriv_mul, hdQ, hdF2]
    linear_combination 2 * F * hode
  have hconst := powerSeries_eq_C_of_deriv_eq_zero hderiv
  have hc0 : PowerSeries.constantCoeff (Q * F ^ 2) = 1 := by
    simp [Q, F, legendrePoly_zero]
  rw [hc0, map_one] at hconst
  exact hconst


/-- Formal series $L'(x) = \sum_{n \ge 0} P_n(3\sqrt{-7}) x^{2n} \in K_7[[x]]$. -/
noncomputable def LuDeriv : PowerSeries K7 :=
  PowerSeries.mk fun m => if m % 2 = 0 then Acoeff (m / 2) else 0

/-- Formal logarithm $L(x) = \sum_{n \ge 0} \frac{P_n(3\sqrt{-7})}{2n + 1} x^{2n+1} \in K_7[[x]]$. -/
noncomputable def Lu : PowerSeries K7 :=
  PowerSeries.mk fun m => if m % 2 = 1 then Acoeff (m / 2) / (m : K7) else 0

/-- Curve polynomial $F(x) = 1 - 6\sqrt{-7} x^2 + x^4 \in K_7[[x]]$. -/
noncomputable def curvePS (X : PowerSeries K7) : PowerSeries K7 :=
  1 - PowerSeries.C a2K7 * X ^ 2 + X ^ 4

/-- Formal series $y(x) = (1 - 6\sqrt{-7} x^2 + x^4) L'(x) \in K_7[[x]]$. -/
noncomputable def yPS : PowerSeries K7 :=
  curvePS PowerSeries.X * LuDeriv

lemma derivative_Lu : PowerSeries.derivative (R := K7) Lu = LuDeriv := by
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_derivative]
  simp only [Lu, LuDeriv, PowerSeries.coeff_mk]
  by_cases hm : m % 2 = 0
  · have hm1 : (m + 1) % 2 = 1 := by omega
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    have hne : ((m : K7) + 1) ≠ 0 := by
      have : ((m + 1 : ℕ) : K7) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simpa using this
    simp only [hm, hm1, ↓reduceIte, hdiv, Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ hne
  · have hm1 : ¬ (m + 1) % 2 = 1 := by omega
    simp [hm, hm1]

lemma constantCoeff_Lu : PowerSeries.constantCoeff Lu = 0 := by
  simp [Lu]

lemma constantCoeff_LuDeriv : PowerSeries.constantCoeff LuDeriv = 1 := by
  simp [LuDeriv, Acoeff_zero]

/-- Key square identity: $(1 - 6\sqrt{-7} x^2 + x^4) (L'(x))^2 = 1$ in $K_7[[x]]$. -/
lemma curve_mul_LuDeriv_sq :
    curvePS PowerSeries.X * LuDeriv ^ 2 = 1 := by
  set F : PowerSeries K7 := PowerSeries.mk fun n => (legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) t3sK7
  set g : PowerSeries K7 := PowerSeries.X ^ 2
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
  have hsubst_F : PowerSeries.subst g F = LuDeriv := by
    apply PowerSeries.ext
    intro m
    rw [PowerSeries.coeff_subst' hsub]
    simp only [LuDeriv, PowerSeries.coeff_mk]
    have hgp : ∀ d : ℕ, PowerSeries.coeff m (g ^ d) = if 2 * d = m then 1 else 0 := by
      intro d
      have h1 : g ^ d = PowerSeries.X ^ (2 * d) := by simp only [g, ← pow_mul]
      rw [h1, PowerSeries.coeff_X_pow]
      by_cases hdm : 2 * d = m
      · subst hdm; simp
      · simp [hdm, Ne.symm hdm]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]
      rw [finsum_eq_single _ (m / 2)]
      · rw [hgp, if_pos (by omega)]; simp [F, Acoeff]
      · intro d hd; rw [hgp, if_neg (by omega), smul_zero]
    · simp only [hm, ↓reduceIte]
      rw [finsum_eq_zero_of_forall_eq_zero]
      intro d; rw [hgp, if_neg (by omega), smul_zero]
  have hgen := congrArg (PowerSeries.substAlgHom hsub) (legendre_gen_sq t3sK7)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X hsub,
    PowerSeries.coe_substAlgHom hsub, ps_subst_C hsub] at hgen
  change (1 - PowerSeries.C 2 * PowerSeries.C t3sK7 * g + g ^ 2) * PowerSeries.subst g F ^ 2 = 1 at hgen
  rw [← map_mul, two_mul_t3sK7, hsubst_F] at hgen
  have hpoly_eq : (1 - PowerSeries.C a2K7 * g + g ^ 2) = curvePS PowerSeries.X := by
    simp only [curvePS, g]; ring
  rw [hpoly_eq] at hgen
  exact hgen

lemma yPS_mul_LuDeriv : yPS * LuDeriv = 1 := by
  unfold yPS
  calc curvePS PowerSeries.X * LuDeriv * LuDeriv
      = curvePS PowerSeries.X * LuDeriv ^ 2 := by ring
    _ = 1 := curve_mul_LuDeriv_sq

lemma yPS_sq : yPS ^ 2 = curvePS PowerSeries.X := by
  unfold yPS
  calc (curvePS PowerSeries.X * LuDeriv) ^ 2
      = curvePS PowerSeries.X * (curvePS PowerSeries.X * LuDeriv ^ 2) := by ring
    _ = curvePS PowerSeries.X := by rw [curve_mul_LuDeriv_sq, mul_one]

lemma constantCoeff_yPS : PowerSeries.constantCoeff yPS = 1 := by
  simp [yPS, curvePS, constantCoeff_LuDeriv]

lemma subst_LuDeriv_mul_eq_one {X Y : PowerSeries K7}
    (hX0 : PowerSeries.constantCoeff X = 0) (hY0 : PowerSeries.constantCoeff Y = 1)
    (hcurve : Y ^ 2 = curvePS X) :
    PowerSeries.subst X LuDeriv * Y = 1 := by
  have hsub : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero hX0
  have hsq : (PowerSeries.subst X LuDeriv * Y) ^ 2 = 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hsub) curve_mul_LuDeriv_sq
    simp only [curvePS, map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X hsub,
      PowerSeries.coe_substAlgHom hsub, ps_subst_C hsub] at h1
    calc (PowerSeries.subst X LuDeriv * Y) ^ 2
        = Y ^ 2 * PowerSeries.subst X LuDeriv ^ 2 := by ring
      _ = (1 - PowerSeries.C a2K7 * X ^ 2 + X ^ 4) * PowerSeries.subst X LuDeriv ^ 2 := by
            rw [hcurve, curvePS]
      _ = 1 := h1
  have h0 : PowerSeries.constantCoeff (PowerSeries.subst X LuDeriv * Y) = 1 := by
    rw [map_mul, ps_constantCoeff_subst_zero hX0, constantCoeff_LuDeriv, hY0, mul_one]
  exact powerSeries_eq_one_of_sq_eq_one hsq h0

lemma derivative_subst_Lu_mul {X Y : PowerSeries K7}
    (hX0 : PowerSeries.constantCoeff X = 0) (hY0 : PowerSeries.constantCoeff Y = 1)
    (hcurve : Y ^ 2 = curvePS X) :
    PowerSeries.derivative (R := K7) (PowerSeries.subst X Lu) * Y = PowerSeries.derivative (R := K7) X := by
  have hsub : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero hX0
  have hchain : PowerSeries.derivative (R := K7) (PowerSeries.subst X Lu) =
      PowerSeries.subst X (PowerSeries.derivative (R := K7) Lu) * PowerSeries.derivative (R := K7) X :=
    PowerSeries.derivative_subst hsub
  rw [hchain, derivative_Lu]
  calc PowerSeries.subst X LuDeriv * PowerSeries.derivative (R := K7) X * Y
      = (PowerSeries.subst X LuDeriv * Y) * PowerSeries.derivative (R := K7) X := by ring
    _ = 1 * PowerSeries.derivative (R := K7) X := by rw [subst_LuDeriv_mul_eq_one hX0 hY0 hcurve]
    _ = PowerSeries.derivative (R := K7) X := one_mul _

lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {X : PowerSeries R}
    (hX0 : PowerSeries.constantCoeff X = 0) :
    ∀ {d k : ℕ}, k < d → PowerSeries.coeff k (X ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases hb : ab.2 = 0
    · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff, hX0, mul_zero]
    · have ha : ab.1 < d := by omega
      rw [ih ha, zero_mul]

lemma subst_Lu_injective {X1 X2 : PowerSeries K7}
    (hX1 : PowerSeries.constantCoeff X1 = 0) (hX2 : PowerSeries.constantCoeff X2 = 0)
    (heq : PowerSeries.subst X1 Lu = PowerSeries.subst X2 Lu) :
    X1 = X2 := by
  have hsub1 : PowerSeries.HasSubst X1 := PowerSeries.HasSubst.of_constantCoeff_zero hX1
  have hsub2 : PowerSeries.HasSubst X2 := PowerSeries.HasSubst.of_constantCoeff_zero hX2
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hX1, hX2]
    | succ m =>
      have hc := congrArg (PowerSeries.coeff (m + 1)) heq
      rw [PowerSeries.coeff_subst' hsub1, PowerSeries.coeff_subst' hsub2] at hc
      have hfin : ∀ (X : PowerSeries K7) (hX0 : PowerSeries.constantCoeff X = 0),
          ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff (m + 1) (X ^ d) =
          PowerSeries.coeff (m + 1) X +
            ∑ d ∈ Finset.Ico 2 (m + 2), PowerSeries.coeff d Lu * PowerSeries.coeff (m + 1) (X ^ d) := by
        intro X hX0
        have hsupp : Function.support (fun d : ℕ => PowerSeries.coeff d Lu • PowerSeries.coeff (m + 1) (X ^ d)) ⊆
            (Finset.range (m + 2) : Set ℕ) := by
          intro d hd
          simp only [Function.mem_support, ne_eq] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          by_contra hge
          apply hd
          rw [coeff_pow_eq_zero_of_lt hX0 (by omega), smul_zero]
        rw [finsum_eq_sum_of_support_subset _ hsupp]
        have hsplit : Finset.range (m + 2) = {0} ∪ ({1} ∪ Finset.Ico 2 (m + 2)) := by
          ext d; simp [Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_union (by simp [Finset.mem_Ico]), Finset.sum_union (by simp [Finset.mem_Ico])]
        simp only [Finset.sum_singleton, smul_eq_mul, pow_zero, pow_one, PowerSeries.coeff_one,
          Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
        have hLu1 : PowerSeries.coeff 1 Lu = 1 := by simp [Lu, Acoeff_zero]
        rw [hLu1, one_mul]
      rw [hfin X1 hX1, hfin X2 hX2] at hc
      have hpow_eq : ∀ d ∈ Finset.Ico 2 (m + 2),
          PowerSeries.coeff (m + 1) (X1 ^ d) = PowerSeries.coeff (m + 1) (X2 ^ d) := by
        intro d hd
        have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hd).1
        have hpow_gen : ∀ (e : ℕ) (k : ℕ), 2 ≤ e → k ≤ m + 1 →
            PowerSeries.coeff k (X1 ^ e) = PowerSeries.coeff k (X2 ^ e) := by
          intro e
          induction e with
          | zero => intro k h; omega
          | succ e ihe =>
            intro k he hk
            rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl ?_
            intro ab hab
            have hsum := Finset.mem_antidiagonal.mp hab
            by_cases hb : ab.2 = 0
            · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff, hX1, hX2, mul_zero, mul_zero]
            · by_cases ha : ab.1 = 0
              · have he1 : 1 ≤ e := by omega
                rw [ha, coeff_pow_eq_zero_of_lt hX1 (by omega), coeff_pow_eq_zero_of_lt hX2 (by omega),
                  zero_mul, zero_mul]
              · have h2eq : PowerSeries.coeff ab.2 X1 = PowerSeries.coeff ab.2 X2 := ih ab.2 (by omega)
                have h1eq : PowerSeries.coeff ab.1 (X1 ^ e) = PowerSeries.coeff ab.1 (X2 ^ e) := by
                  by_cases he2 : 2 ≤ e
                  · exact ihe ab.1 he2 (by omega)
                  · have he1 : e = 1 := by omega
                    subst he1; rw [pow_one, pow_one]; exact ih ab.1 (by omega)
                rw [h1eq, h2eq]
        exact hpow_gen d (m + 1) hd2 le_rfl
      have hsum_eq : ∑ d ∈ Finset.Ico 2 (m + 2), PowerSeries.coeff d Lu * PowerSeries.coeff (m + 1) (X1 ^ d) =
          ∑ d ∈ Finset.Ico 2 (m + 2), PowerSeries.coeff d Lu * PowerSeries.coeff (m + 1) (X2 ^ d) := by
        refine Finset.sum_congr rfl ?_
        intro d hd; rw [hpow_eq d hd]
      rw [hsum_eq] at hc
      exact add_right_cancel hc
/-! ### Part B2b: Explicit CM endomorphism $\phi = [-\pi]$ and Euler addition $F_u$ in `PowerSeries K7` -/

/-- Inverse of any formal power series over $K_7$ with constant coefficient $1$. -/
noncomputable def psInvOfOne (D : PowerSeries K7) (hD : PowerSeries.constantCoeff D = 1) : PowerSeries K7 :=
  (((PowerSeries.isUnit_iff_constantCoeff (φ := D)).mpr (by rw [hD]; exact isUnit_one)).unit⁻¹ : (PowerSeries K7)ˣ)

lemma mul_psInvOfOne (D : PowerSeries K7) (hD : PowerSeries.constantCoeff D = 1) :
    D * psInvOfOne D hD = 1 := by
  let u := (PowerSeries.isUnit_iff_constantCoeff (φ := D)).mpr (by rw [hD]; exact isUnit_one)
  change (u.unit : PowerSeries K7) * (u.unit⁻¹ : (PowerSeries K7)ˣ) = 1
  exact u.unit.mul_inv

lemma constantCoeff_psInvOfOne (D : PowerSeries K7) (hD : PowerSeries.constantCoeff D = 1) :
    PowerSeries.constantCoeff (psInvOfOne D hD) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (mul_psInvOfOne D hD)
  rw [map_mul, hD, one_mul, map_one] at h
  exact h

/-- Quotient rule for formal power series: if `D * Dinv = 1`, then
`(N * Dinv)' = (N' * D - N * D') * Dinv^2`. -/
lemma derivative_mul_inv {N D Dinv : PowerSeries K7} (hDD : D * Dinv = 1) :
    PowerSeries.derivative (R := K7) (N * Dinv) =
      (PowerSeries.derivative (R := K7) N * D - N * PowerSeries.derivative (R := K7) D) * Dinv ^ 2 := by
  have hd0 : PowerSeries.derivative (R := K7) (D * Dinv) = 0 := by rw [hDD, PowerSeries.derivative_one]
  rw [ps_deriv_mul] at hd0
  have hdinv : PowerSeries.derivative (R := K7) Dinv = -(PowerSeries.derivative (R := K7) D * Dinv ^ 2) := by
    calc PowerSeries.derivative (R := K7) Dinv
        = (D * Dinv) * PowerSeries.derivative (R := K7) Dinv := by rw [hDD, one_mul]
      _ = Dinv * (D * PowerSeries.derivative (R := K7) Dinv) := by ring
      _ = Dinv * (-(PowerSeries.derivative (R := K7) D * Dinv)) := by
            congr 1; linear_combination hd0
      _ = -(PowerSeries.derivative (R := K7) D * Dinv ^ 2) := by ring
  rw [ps_deriv_mul, hdinv]
  calc PowerSeries.derivative (R := K7) N * Dinv + N * -(PowerSeries.derivative (R := K7) D * Dinv ^ 2)
      = PowerSeries.derivative (R := K7) N * (D * Dinv) * Dinv - N * PowerSeries.derivative (R := K7) D * Dinv ^ 2 := by
          rw [hDD, mul_one]; ring
    _ = (PowerSeries.derivative (R := K7) N * D - N * PowerSeries.derivative (R := K7) D) * Dinv ^ 2 := by ring


/-- The degree-7 CM endomorphism $[\sqrt{-7}]$ on $E_2 : Y^2 = 1 - 6\sqrt{-7} X^2 + X^4$:
$N_7(X) = \sqrt{-7} X - 21 X^3 - 5\sqrt{-7} X^5 + X^7$,
$D_7(X) = 1 - 5\sqrt{-7} X^2 - 21 X^4 + \sqrt{-7} X^6$,
$M_7(X) = 1 + 14\sqrt{-7} X^2 + 143 X^4 + 132\sqrt{-7} X^6 + 143 X^8 + 14\sqrt{-7} X^{10} + X^{12}$. -/
noncomputable def N7PS : PowerSeries K7 :=
  PowerSeries.C sqrtNeg7K7 * PowerSeries.X -
  PowerSeries.C (21 : K7) * PowerSeries.X ^ 3 -
  PowerSeries.C (5 * sqrtNeg7K7) * PowerSeries.X ^ 5 +
  PowerSeries.X ^ 7

noncomputable def D7PS : PowerSeries K7 :=
  1 - PowerSeries.C (5 * sqrtNeg7K7) * PowerSeries.X ^ 2 -
  PowerSeries.C (21 : K7) * PowerSeries.X ^ 4 +
  PowerSeries.C sqrtNeg7K7 * PowerSeries.X ^ 6

noncomputable def M7PS : PowerSeries K7 :=
  1 + PowerSeries.C (14 * sqrtNeg7K7) * PowerSeries.X ^ 2 +
  PowerSeries.C (143 : K7) * PowerSeries.X ^ 4 +
  PowerSeries.C (132 * sqrtNeg7K7) * PowerSeries.X ^ 6 +
  PowerSeries.C (143 : K7) * PowerSeries.X ^ 8 +
  PowerSeries.C (14 * sqrtNeg7K7) * PowerSeries.X ^ 10 +
  PowerSeries.X ^ 12

lemma constantCoeff_D7PS : PowerSeries.constantCoeff D7PS = 1 := by
  simp [D7PS]

noncomputable def phiPS : PowerSeries K7 :=
  N7PS * psInvOfOne D7PS constantCoeff_D7PS

noncomputable def yPhiPS : PowerSeries K7 :=
  M7PS * (psInvOfOne D7PS constantCoeff_D7PS) ^ 2 * yPS

lemma constantCoeff_phiPS : PowerSeries.constantCoeff phiPS = 0 := by
  simp [phiPS, N7PS]

lemma constantCoeff_yPhiPS : PowerSeries.constantCoeff yPhiPS = 1 := by
  simp [yPhiPS, M7PS, constantCoeff_psInvOfOne, constantCoeff_yPS]

private lemma C_sqrtNeg7_sq : PowerSeries.C sqrtNeg7K7 ^ 2 = PowerSeries.C (-7 : K7) := by
  rw [← map_pow, sqrtNeg7K7_sq]

lemma phiPS_curve : yPhiPS ^ 2 = curvePS phiPS := by
  set Di : PowerSeries K7 := psInvOfOne D7PS constantCoeff_D7PS
  have hDDi : D7PS * Di = 1 := mul_psInvOfOne D7PS constantCoeff_D7PS
  have hpoly : D7PS ^ 4 - PowerSeries.C a2K7 * N7PS ^ 2 * D7PS ^ 2 + N7PS ^ 4 =
      M7PS ^ 2 * curvePS PowerSeries.X := by
    simp only [D7PS, N7PS, M7PS, curvePS, a2K7_eq, map_mul, map_ofNat]
    have hs2 : PowerSeries.C sqrtNeg7K7 ^ 2 = -7 := by
      rw [← map_pow, sqrtNeg7K7_sq, map_neg, map_ofNat]
    have hs3 : PowerSeries.C sqrtNeg7K7 ^ 3 = -7 * PowerSeries.C sqrtNeg7K7 := by
      rw [pow_succ, hs2]
    have hs4 : PowerSeries.C sqrtNeg7K7 ^ 4 = 49 := by
      rw [show PowerSeries.C sqrtNeg7K7 ^ 4 = (PowerSeries.C sqrtNeg7K7 ^ 2) ^ 2 by ring, hs2]; norm_num
    have hs5 : PowerSeries.C sqrtNeg7K7 ^ 5 = 49 * PowerSeries.C sqrtNeg7K7 := by
      rw [pow_succ, hs4]
    ring_nf
    simp only [hs2, hs3, hs4, hs5]
    ring
  calc yPhiPS ^ 2
      = (M7PS ^ 2 * yPS ^ 2) * Di ^ 4 := by simp only [yPhiPS, Di]; ring
    _ = (M7PS ^ 2 * curvePS PowerSeries.X) * Di ^ 4 := by rw [yPS_sq]
    _ = (D7PS ^ 4 - PowerSeries.C a2K7 * N7PS ^ 2 * D7PS ^ 2 + N7PS ^ 4) * Di ^ 4 := by rw [← hpoly]
    _ = (D7PS * Di) ^ 4 - PowerSeries.C a2K7 * (N7PS * Di) ^ 2 * (D7PS * Di) ^ 2 + (N7PS * Di) ^ 4 := by ring
    _ = curvePS phiPS := by rw [hDDi]; simp only [curvePS, phiPS, Di, one_pow, mul_one]

/-- Exact CM logarithm identity: $L([\sqrt{-7}](x)) = \sqrt{-7} \cdot L(x)$ in $K_7[[x]]$. -/
lemma subst_phiPS_Lu :
    PowerSeries.subst phiPS Lu = PowerSeries.C sqrtNeg7K7 * Lu := by
  set Di : PowerSeries K7 := psInvOfOne D7PS constantCoeff_D7PS
  have hDDi : D7PS * Di = 1 := mul_psInvOfOne D7PS constantCoeff_D7PS
  have hd_phi : PowerSeries.derivative (R := K7) phiPS =
      PowerSeries.C sqrtNeg7K7 * M7PS * Di ^ 2 := by
    have h1 := derivative_mul_inv (N := N7PS) hDDi
    change PowerSeries.derivative (R := K7) phiPS = _ at h1
    rw [h1]
    have hdN : PowerSeries.derivative (R := K7) N7PS =
        PowerSeries.C sqrtNeg7K7 -
        3 * PowerSeries.C (21 : K7) * PowerSeries.X ^ 2 -
        5 * PowerSeries.C (5 * sqrtNeg7K7) * PowerSeries.X ^ 4 +
        7 * PowerSeries.X ^ 6 := by
      simp only [N7PS, map_add, map_sub, ps_deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add,
        PowerSeries.derivative_pow, PowerSeries.derivative_X]
      simp [Nat.cast_ofNat]; ring
    have hdD : PowerSeries.derivative (R := K7) D7PS =
        -2 * PowerSeries.C (5 * sqrtNeg7K7) * PowerSeries.X -
        4 * PowerSeries.C (21 : K7) * PowerSeries.X ^ 3 +
        6 * PowerSeries.C sqrtNeg7K7 * PowerSeries.X ^ 5 := by
      simp only [D7PS, map_add, map_sub, PowerSeries.derivative_one, ps_deriv_mul,
        PowerSeries.derivative_C, zero_mul, zero_add, PowerSeries.derivative_pow, PowerSeries.derivative_X]
      simp [Nat.cast_ofNat]; ring
    rw [hdN, hdD]
    have hW : (PowerSeries.C sqrtNeg7K7 - 3 * PowerSeries.C (21 : K7) * PowerSeries.X ^ 2 -
        5 * PowerSeries.C (5 * sqrtNeg7K7) * PowerSeries.X ^ 4 + 7 * PowerSeries.X ^ 6) * D7PS -
        N7PS * (-2 * PowerSeries.C (5 * sqrtNeg7K7) * PowerSeries.X -
        4 * PowerSeries.C (21 : K7) * PowerSeries.X ^ 3 +
        6 * PowerSeries.C sqrtNeg7K7 * PowerSeries.X ^ 5) =
        PowerSeries.C sqrtNeg7K7 * M7PS := by
      simp only [D7PS, N7PS, M7PS, map_mul, map_ofNat]
      have hs2 : PowerSeries.C sqrtNeg7K7 ^ 2 = -7 := by
        rw [← map_pow, sqrtNeg7K7_sq, map_neg, map_ofNat]
      ring_nf
      simp only [hs2]
      ring
    rw [hW]
  have hd_eq : PowerSeries.derivative (R := K7) (PowerSeries.subst phiPS Lu - PowerSeries.C sqrtNeg7K7 * Lu) = 0 := by
    have hmul_y : PowerSeries.derivative (R := K7) (PowerSeries.subst phiPS Lu) * yPhiPS =
        PowerSeries.derivative (R := K7) phiPS :=
      derivative_subst_Lu_mul constantCoeff_phiPS constantCoeff_yPhiPS phiPS_curve
    have hmul_rhs : PowerSeries.derivative (R := K7) (PowerSeries.C sqrtNeg7K7 * Lu) * yPhiPS =
        PowerSeries.derivative (R := K7) phiPS := by
      rw [ps_deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add, derivative_Lu, hd_phi]
      simp only [yPhiPS, Di]
      calc PowerSeries.C sqrtNeg7K7 * LuDeriv * (M7PS * Di ^ 2 * yPS)
          = PowerSeries.C sqrtNeg7K7 * M7PS * Di ^ 2 * (yPS * LuDeriv) := by ring
        _ = PowerSeries.C sqrtNeg7K7 * M7PS * Di ^ 2 := by rw [yPS_mul_LuDeriv, mul_one]
    have hprod0 : PowerSeries.derivative (R := K7) (PowerSeries.subst phiPS Lu - PowerSeries.C sqrtNeg7K7 * Lu) * yPhiPS = 0 := by
      rw [map_sub, sub_mul, hmul_y, hmul_rhs, sub_self]
    have hyinv : yPhiPS * psInvOfOne yPhiPS constantCoeff_yPhiPS = 1 :=
      mul_psInvOfOne yPhiPS constantCoeff_yPhiPS
    calc PowerSeries.derivative (R := K7) (PowerSeries.subst phiPS Lu - PowerSeries.C sqrtNeg7K7 * Lu)
        = PowerSeries.derivative (R := K7) (PowerSeries.subst phiPS Lu - PowerSeries.C sqrtNeg7K7 * Lu) *
            (yPhiPS * psInvOfOne yPhiPS constantCoeff_yPhiPS) := by rw [hyinv, mul_one]
      _ = (PowerSeries.derivative (R := K7) (PowerSeries.subst phiPS Lu - PowerSeries.C sqrtNeg7K7 * Lu) * yPhiPS) *
            psInvOfOne yPhiPS constantCoeff_yPhiPS := by ring
      _ = 0 := by rw [hprod0, zero_mul]
  have hconst := powerSeries_eq_C_of_deriv_eq_zero hd_eq
  have hc0 : PowerSeries.constantCoeff (PowerSeries.subst phiPS Lu - PowerSeries.C sqrtNeg7K7 * Lu) = 0 := by
    rw [map_sub, map_mul, ps_constantCoeff_subst_zero constantCoeff_phiPS, constantCoeff_Lu,
      mul_zero, sub_self]
  rw [hc0, map_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- Euler addition on `PowerSeries K7` for $E_2 : Y^2 = 1 - 6\sqrt{-7} X^2 + X^4$. -/
lemma euler_add_ps {X1 Y1 X2 Y2 : PowerSeries K7}
    (hX1 : PowerSeries.constantCoeff X1 = 0) (hY1 : PowerSeries.constantCoeff Y1 = 1)
    (hc1 : Y1 ^ 2 = curvePS X1)
    (hX2 : PowerSeries.constantCoeff X2 = 0) (hY2 : PowerSeries.constantCoeff Y2 = 1)
    (hc2 : Y2 ^ 2 = curvePS X2) :
    let D : PowerSeries K7 := 1 - X1 ^ 2 * X2 ^ 2
    have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, hX1]
    let Di : PowerSeries K7 := psInvOfOne D hD0
    let X3 : PowerSeries K7 := (X1 * Y2 + X2 * Y1) * Di
    let Y3 : PowerSeries K7 :=
      (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
        X1 * X2 * (PowerSeries.C a2K7 * (1 + X1 ^ 2 * X2 ^ 2) -
          2 * (X1 ^ 2 + X2 ^ 2))) * Di ^ 2
    PowerSeries.constantCoeff X3 = 0 ∧
    PowerSeries.constantCoeff Y3 = 1 ∧
    Y3 ^ 2 = curvePS X3 ∧
    PowerSeries.subst X3 Lu = PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu := by
  intro D hD0 Di X3 Y3
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  have hX3_0 : PowerSeries.constantCoeff X3 = 0 := by simp [X3, hX1, hX2]
  have hY3_0 : PowerSeries.constantCoeff Y3 = 1 := by
    simp [Y3, Di, hX1, hX2, hY1, hY2, constantCoeff_psInvOfOne]
  set A2 : PowerSeries K7 := PowerSeries.C a2K7
  have hY3_curve : Y3 ^ 2 = curvePS X3 := by
    have hpoly :
        (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
          X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) ^ 2 =
        D ^ 4 - A2 * (X1 * Y2 + X2 * Y1) ^ 2 * D ^ 2 + (X1 * Y2 + X2 * Y1) ^ 4 := by
      have h1 : Y1 ^ 2 = 1 - A2 * X1 ^ 2 + X1 ^ 4 := hc1
      have h2 : Y2 ^ 2 = 1 - A2 * X2 ^ 2 + X2 ^ 4 := hc2
      set A := 1 + X1 ^ 2 * X2 ^ 2
      set B := A2 * A - 2 * (X1 ^ 2 + X2 ^ 2)
      have hLHS : (Y1 * Y2 * A - X1 * X2 * B) ^ 2 =
          (Y1 ^ 2 * Y2 ^ 2 * A ^ 2 + X1 ^ 2 * X2 ^ 2 * B ^ 2) - 2 * X1 * X2 * A * B * (Y1 * Y2) := by ring
      have hRHS : D ^ 4 - A2 * (X1 * Y2 + X2 * Y1) ^ 2 * D ^ 2 + (X1 * Y2 + X2 * Y1) ^ 4 =
          (D ^ 4 - A2 * D ^ 2 * (X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2) +
            ((X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2) ^ 2 + 4 * X1 ^ 2 * X2 ^ 2 * Y1 ^ 2 * Y2 ^ 2)) +
          (-2 * A2 * D ^ 2 * X1 * X2 + 4 * X1 * X2 * (X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2)) * (Y1 * Y2) := by ring
      rw [hLHS, hRHS, h1, h2]
      simp only [A, B, D]
      ring
    calc Y3 ^ 2
        = (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
            X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) ^ 2 * Di ^ 4 := by
            simp only [Y3, A2]; ring
      _ = (D ^ 4 - A2 * (X1 * Y2 + X2 * Y1) ^ 2 * D ^ 2 + (X1 * Y2 + X2 * Y1) ^ 4) * Di ^ 4 := by rw [hpoly]
      _ = (D * Di) ^ 4 - A2 * ((X1 * Y2 + X2 * Y1) * Di) ^ 2 * (D * Di) ^ 2 + ((X1 * Y2 + X2 * Y1) * Di) ^ 4 := by ring
      _ = curvePS X3 := by rw [hDDi]; simp only [curvePS, X3, A2, one_pow, mul_one]
  have hlog : PowerSeries.subst X3 Lu = PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu := by
    have hY1_inv : Y1 * psInvOfOne Y1 hY1 = 1 := mul_psInvOfOne Y1 hY1
    have hY2_inv : Y2 * psInvOfOne Y2 hY2 = 1 := mul_psInvOfOne Y2 hY2
    have hY3_inv : Y3 * psInvOfOne Y3 hY3_0 = 1 := mul_psInvOfOne Y3 hY3_0
    have hdA2 : PowerSeries.derivative (R := K7) A2 = 0 := PowerSeries.derivative_C
    have hdY1 : Y1 * PowerSeries.derivative (R := K7) Y1 =
        (-A2 * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1 := by
      have h := congrArg (PowerSeries.derivative (R := K7)) hc1
      simp only [curvePS, PowerSeries.derivative_pow, ps_deriv_mul, map_add, map_sub,
        PowerSeries.derivative_one, PowerSeries.derivative_C, zero_mul, zero_add, zero_sub, Nat.cast_ofNat] at h
      have h2 : (2 : PowerSeries K7) * (Y1 * PowerSeries.derivative (R := K7) Y1) =
          (2 : PowerSeries K7) * ((-A2 * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1) := by
        linear_combination h
      have h2inv : PowerSeries.C (1 / 2 : K7) * (2 : PowerSeries K7) = 1 := by
        rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
      calc Y1 * PowerSeries.derivative (R := K7) Y1
          = PowerSeries.C (1 / 2 : K7) * ((2 : PowerSeries K7) * (Y1 * PowerSeries.derivative (R := K7) Y1)) := by
              rw [← mul_assoc, h2inv, one_mul]
        _ = PowerSeries.C (1 / 2 : K7) *
              ((2 : PowerSeries K7) * ((-A2 * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1)) := by rw [h2]
        _ = (-A2 * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1 := by rw [← mul_assoc, h2inv, one_mul]
    have hdY2 : Y2 * PowerSeries.derivative (R := K7) Y2 =
        (-A2 * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2 := by
      have h := congrArg (PowerSeries.derivative (R := K7)) hc2
      simp only [curvePS, PowerSeries.derivative_pow, ps_deriv_mul, map_add, map_sub,
        PowerSeries.derivative_one, PowerSeries.derivative_C, zero_mul, zero_add, zero_sub, Nat.cast_ofNat] at h
      have h2 : (2 : PowerSeries K7) * (Y2 * PowerSeries.derivative (R := K7) Y2) =
          (2 : PowerSeries K7) * ((-A2 * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2) := by
        linear_combination h
      have h2inv : PowerSeries.C (1 / 2 : K7) * (2 : PowerSeries K7) = 1 := by
        rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
      calc Y2 * PowerSeries.derivative (R := K7) Y2
          = PowerSeries.C (1 / 2 : K7) * ((2 : PowerSeries K7) * (Y2 * PowerSeries.derivative (R := K7) Y2)) := by
              rw [← mul_assoc, h2inv, one_mul]
        _ = PowerSeries.C (1 / 2 : K7) *
              ((2 : PowerSeries K7) * ((-A2 * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2)) := by rw [h2]
        _ = (-A2 * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2 := by rw [← mul_assoc, h2inv, one_mul]
    have hdX3_eq : PowerSeries.derivative (R := K7) X3 * Y1 * Y2 =
        Y3 * (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1) := by
      have hq := derivative_mul_inv (N := X1 * Y2 + X2 * Y1) hDDi
      change PowerSeries.derivative (R := K7) X3 = _ at hq
      have hdD : PowerSeries.derivative (R := K7) D =
          -2 * (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 + X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2) := by
        simp only [D, map_sub, PowerSeries.derivative_one, zero_sub, ps_deriv_mul,
          PowerSeries.derivative_pow, Nat.cast_ofNat]
        ring
      have hdN : PowerSeries.derivative (R := K7) (X1 * Y2 + X2 * Y1) =
          PowerSeries.derivative (R := K7) X1 * Y2 + X1 * PowerSeries.derivative (R := K7) Y2 +
          PowerSeries.derivative (R := K7) X2 * Y1 + X2 * PowerSeries.derivative (R := K7) Y1 := by
        simp only [map_add, ps_deriv_mul]; ring
      rw [hq, hdN, hdD]
      simp only [Y3, A2]
      suffices hnum :
          ((PowerSeries.derivative (R := K7) X1 * Y2 + X1 * PowerSeries.derivative (R := K7) Y2 +
            PowerSeries.derivative (R := K7) X2 * Y1 + X2 * PowerSeries.derivative (R := K7) Y1) * D -
           (X1 * Y2 + X2 * Y1) * (-2 * (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
            X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2))) * Y1 * Y2 =
          (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
            X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
          (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1) by
        calc ((PowerSeries.derivative (R := K7) X1 * Y2 + X1 * PowerSeries.derivative (R := K7) Y2 +
                PowerSeries.derivative (R := K7) X2 * Y1 + X2 * PowerSeries.derivative (R := K7) Y1) * D -
              (X1 * Y2 + X2 * Y1) * (-2 * (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
                X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2))) * Di ^ 2 * Y1 * Y2
            = (((PowerSeries.derivative (R := K7) X1 * Y2 + X1 * PowerSeries.derivative (R := K7) Y2 +
                PowerSeries.derivative (R := K7) X2 * Y1 + X2 * PowerSeries.derivative (R := K7) Y1) * D -
              (X1 * Y2 + X2 * Y1) * (-2 * (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
                X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2))) * Y1 * Y2) * Di ^ 2 := by ring
          _ = ((Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
                X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
              (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1)) * Di ^ 2 := by rw [hnum]
          _ = _ := by ring
      calc ((PowerSeries.derivative (R := K7) X1 * Y2 + X1 * PowerSeries.derivative (R := K7) Y2 +
              PowerSeries.derivative (R := K7) X2 * Y1 + X2 * PowerSeries.derivative (R := K7) Y1) * D -
            (X1 * Y2 + X2 * Y1) * (-2 * (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
              X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2))) * Y1 * Y2
          = PowerSeries.derivative (R := K7) X1 * Y1 * Y2 ^ 2 * D +
            X1 * Y1 * (Y2 * PowerSeries.derivative (R := K7) Y2) * D +
            PowerSeries.derivative (R := K7) X2 * Y1 ^ 2 * Y2 * D +
            X2 * Y2 * (Y1 * PowerSeries.derivative (R := K7) Y1) * D +
            2 * (X1 * Y2 ^ 2 * Y1 + X2 * Y1 ^ 2 * Y2) *
              (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 + X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2) := by ring
        _ = PowerSeries.derivative (R := K7) X1 * Y1 * (1 - A2 * X2 ^ 2 + X2 ^ 4) * D +
            X1 * Y1 * ((-A2 * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2) * D +
            PowerSeries.derivative (R := K7) X2 * (1 - A2 * X1 ^ 2 + X1 ^ 4) * Y2 * D +
            X2 * Y2 * ((-A2 * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1) * D +
            2 * (X1 * (1 - A2 * X2 ^ 2 + X2 ^ 4) * Y1 +
              X2 * (1 - A2 * X1 ^ 2 + X1 ^ 4) * Y2) *
              (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 + X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2) := by
              rw [hdY1, hdY2, hc1, hc2]; simp only [curvePS, A2]
        _ = (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
              X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
            (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1) := by
            have hR : (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
                X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
                (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1) =
                (Y2 ^ 2 * (1 + X1 ^ 2 * X2 ^ 2) * PowerSeries.derivative (R := K7) X1 -
                  X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2)) *
                    PowerSeries.derivative (R := K7) X2) * Y1 +
                (Y1 ^ 2 * (1 + X1 ^ 2 * X2 ^ 2) * PowerSeries.derivative (R := K7) X2 -
                  X1 * X2 * (A2 * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2)) *
                    PowerSeries.derivative (R := K7) X1) * Y2 := by ring
            rw [hR, hc1, hc2]
            simp only [curvePS, D, A2]; ring
    have hprod0 : PowerSeries.derivative (R := K7) (PowerSeries.subst X3 Lu -
        (PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu)) * (Y1 * Y2 * Y3) = 0 := by
      have hd1 := derivative_subst_Lu_mul hX1 hY1 hc1
      have hd2 := derivative_subst_Lu_mul hX2 hY2 hc2
      have hd3 := derivative_subst_Lu_mul hX3_0 hY3_0 hY3_curve
      rw [map_sub, map_add, sub_mul, add_mul]
      calc PowerSeries.derivative (R := K7) (PowerSeries.subst X3 Lu) * (Y1 * Y2 * Y3) -
            (PowerSeries.derivative (R := K7) (PowerSeries.subst X1 Lu) * (Y1 * Y2 * Y3) +
             PowerSeries.derivative (R := K7) (PowerSeries.subst X2 Lu) * (Y1 * Y2 * Y3))
          = (PowerSeries.derivative (R := K7) (PowerSeries.subst X3 Lu) * Y3) * Y1 * Y2 -
            ((PowerSeries.derivative (R := K7) (PowerSeries.subst X1 Lu) * Y1) * Y2 * Y3 +
             (PowerSeries.derivative (R := K7) (PowerSeries.subst X2 Lu) * Y2) * Y1 * Y3) := by ring
        _ = PowerSeries.derivative (R := K7) X3 * Y1 * Y2 -
            (PowerSeries.derivative (R := K7) X1 * Y2 * Y3 + PowerSeries.derivative (R := K7) X2 * Y1 * Y3) := by
              rw [hd3, hd1, hd2]
        _ = 0 := by linear_combination hdX3_eq
    have hd0 : PowerSeries.derivative (R := K7) (PowerSeries.subst X3 Lu -
        (PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu)) = 0 := by
      set E := PowerSeries.derivative (R := K7) (PowerSeries.subst X3 Lu -
        (PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu))
      calc E = E * ((Y1 * psInvOfOne Y1 hY1) * (Y2 * psInvOfOne Y2 hY2) * (Y3 * psInvOfOne Y3 hY3_0)) := by
              rw [hY1_inv, hY2_inv, hY3_inv]; ring
        _ = (E * (Y1 * Y2 * Y3)) * (psInvOfOne Y1 hY1 * psInvOfOne Y2 hY2 * psInvOfOne Y3 hY3_0) := by ring
        _ = 0 := by rw [hprod0, zero_mul]
    have hconst := powerSeries_eq_C_of_deriv_eq_zero hd0
    have hc0 : PowerSeries.constantCoeff (PowerSeries.subst X3 Lu -
        (PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu)) = 0 := by
      rw [map_sub, map_add, ps_constantCoeff_subst_zero hX3_0, ps_constantCoeff_subst_zero hX1,
        ps_constantCoeff_subst_zero hX2, constantCoeff_Lu]
      simp
    rw [hc0, map_zero] at hconst
    exact sub_eq_zero.mp hconst
  exact ⟨hX3_0, hY3_0, hY3_curve, hlog⟩

/-! ### Part B3: Exact Height Parallelogram Law on `RatFunc K7` (14-line polynomial proof!) -/

/-- Height of a rational function $f = N/D \in K(X)$ (coprime) is $\max(\deg N, \deg D)$. -/
noncomputable def rfHeight {K : Type*} [Field K] (f : RatFunc K) : ℕ :=
  max f.num.natDegree f.denom.natDegree

/-- **14-line Polynomial Height Identity (Claims A + B + C):**
If $s_1, s_2 \in K(X)$ satisfy $s_1 + s_2 = S_0 / D_0$ and $s_1 s_2 = P_0 / D_0$ with
$D_0 \neq 0$ and no irreducible polynomial dividing all three of $D_0, S_0, P_0$, then
$H(s_1) + H(s_2) = \max(\deg D_0, \deg S_0, \deg P_0)$. -/
lemma rfHeight_add_rfHeight_of_sum_mul {K : Type*} [Field K]
    (s1 s2 : RatFunc K) (D0 S0 P0 : Polynomial K) (hD0 : D0 ≠ 0)
    (hsum : s1 + s2 = algebraMap (Polynomial K) (RatFunc K) S0 /
      algebraMap (Polynomial K) (RatFunc K) D0)
    (hmul : s1 * s2 = algebraMap (Polynomial K) (RatFunc K) P0 /
      algebraMap (Polynomial K) (RatFunc K) D0)
    (hcop : ∀ q : Polynomial K, Irreducible q → q ∣ D0 → q ∣ S0 → q ∣ P0 → False) :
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
  -- Claim A: no irreducible divides all three of E, SE, PE!
  have hcopE : ∀ q : Polynomial K, Irreducible q → q ∣ E → q ∣ SE → q ∣ PE → False := by
    intro q hq hqE hqSE hqPE
    have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
    have hqd1_or_d2 : q ∣ d1 ∨ q ∣ d2 := hqp.dvd_or_dvd hqE
    have hq_both : q ∣ d1 ∧ q ∣ d2 := by
      rcases hqd1_or_d2 with h1 | h2
      · refine ⟨h1, ?_⟩
        have hq_nd : q ∣ n1 * d2 := by
          have : n1 * d2 = SE - n2 * d1 := by simp [SE]
          rw [this]; exact dvd_sub hqSE (dvd_mul_of_dvd_right h1 n2)
        rcases hqp.dvd_or_dvd hq_nd with hqn1 | hqd2
        · exact absurd (hc1.isUnit_of_dvd' hqn1 h1) hq.not_isUnit
        · exact hqd2
      · refine ⟨?_, h2⟩
        have hq_nd : q ∣ n2 * d1 := by
          have : n2 * d1 = SE - n1 * d2 := by simp [SE]
          rw [this]; exact dvd_sub hqSE (dvd_mul_of_dvd_right h2 n1)
        rcases hqp.dvd_or_dvd hq_nd with hqn2 | hqd1
        · exact absurd (hc2.isUnit_of_dvd' hqn2 h2) hq.not_isUnit
        · exact hqd1
    rcases hqp.dvd_or_dvd hqPE with hqn1 | hqn2
    · exact absurd (hc1.isUnit_of_dvd' hqn1 hq_both.1) hq.not_isUnit
    · exact absurd (hc2.isUnit_of_dvd' hqn2 hq_both.2) hq.not_isUnit
  -- Cross-multiply sum and mul identities into Polynomial K!
  have halg_inj : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    RatFunc.algebraMap_injective K
  have hE_alg : algebraMap (Polynomial K) (RatFunc K) E ≠ 0 := by
    intro h0; exact hE (halg_inj (h0.trans (map_zero _).symm))
  have hD0_alg : algebraMap (Polynomial K) (RatFunc K) D0 ≠ 0 := by
    intro h0; exact hD0 (halg_inj (h0.trans (map_zero _).symm))
  have hd1_alg : algebraMap (Polynomial K) (RatFunc K) d1 ≠ 0 := by
    intro h0; exact hd1 (halg_inj (h0.trans (map_zero _).symm))
  have hd2_alg : algebraMap (Polynomial K) (RatFunc K) d2 ≠ 0 := by
    intro h0; exact hd2 (halg_inj (h0.trans (map_zero _).symm))
  have hsum_poly : SE * D0 = S0 * E := by
    apply halg_inj
    have hs1 : s1 = algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1 :=
      (RatFunc.num_div_denom s1).symm
    have hs2 : s2 = algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2 :=
      (RatFunc.num_div_denom s2).symm
    rw [hs1, hs2] at hsum
    have hSE : algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1 +
        algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2 =
        algebraMap (Polynomial K) (RatFunc K) SE / algebraMap (Polynomial K) (RatFunc K) E := by
      simp only [SE, E, map_add, map_mul]
      field_simp [hd1_alg, hd2_alg]
    rw [hSE, div_eq_div_iff hE_alg hD0_alg] at hsum
    simpa only [map_mul] using hsum
  have hmul_poly : PE * D0 = P0 * E := by
    apply halg_inj
    have hs1 : s1 = algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1 :=
      (RatFunc.num_div_denom s1).symm
    have hs2 : s2 = algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2 :=
      (RatFunc.num_div_denom s2).symm
    rw [hs1, hs2] at hmul
    have hPE : (algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1) *
        (algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2) =
        algebraMap (Polynomial K) (RatFunc K) PE / algebraMap (Polynomial K) (RatFunc K) E := by
      simp only [PE, E, map_mul]
      field_simp [hd1_alg, hd2_alg]
    rw [hPE, div_eq_div_iff hE_alg hD0_alg] at hmul
    simpa only [map_mul] using hmul
  -- Claim B: D0 and E are associates (using EuclideanDomain.gcd)!
  set g := EuclideanDomain.gcd D0 E
  have hg_ne : g ≠ 0 := by
    intro h0
    have := EuclideanDomain.gcd_eq_zero_iff.mp h0
    exact hD0 this.1
  obtain ⟨D0', hD0'⟩ := EuclideanDomain.gcd_dvd_left D0 E
  obtain ⟨E', hE'⟩ := EuclideanDomain.gcd_dvd_right D0 E
  have hD0'_ne : D0' ≠ 0 := by rintro rfl; simp at hD0'; exact hD0 hD0'
  have hE'_ne : E' ≠ 0 := by rintro rfl; simp at hE'; exact hE hE'
  have hcop' : IsCoprime D0' E' := by
    -- g = a * D0 + b * E = g * (a * D0' + b * E') => 1 = a * D0' + b * E'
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
    have hqS0 : q ∣ S0 := by
      have hdvd : D0' ∣ S0 * E' := ⟨SE, by rw [← hS_cancel, mul_comm]⟩
      exact hqD0'.trans (hcop'.dvd_of_dvd_mul_right hdvd)
    have hqP0 : q ∣ P0 := by
      have hdvd : D0' ∣ P0 * E' := ⟨PE, by rw [← hP_cancel, mul_comm]⟩
      exact hqD0'.trans (hcop'.dvd_of_dvd_mul_right hdvd)
    exact hcop q hq hqD0 hqS0 hqP0
  have hE'_unit : IsUnit E' := by
    by_contra hnu
    obtain ⟨q, hq, hqE'⟩ := WfDvdMonoid.exists_irreducible_factor hnu hE'_ne
    have hqE : q ∣ E := hqE'.trans ⟨g, by rw [hE', mul_comm]⟩
    have hqSE : q ∣ SE := by
      have hdvd : E' ∣ SE * D0' := ⟨S0, by rw [hS_cancel, mul_comm]⟩
      exact hqE'.trans (hcop'.symm.dvd_of_dvd_mul_right hdvd)
    have hqPE : q ∣ PE := by
      have hdvd : E' ∣ PE * D0' := ⟨P0, by rw [hP_cancel, mul_comm]⟩
      exact hqE'.trans (hcop'.symm.dvd_of_dvd_mul_right hdvd)
    exact hcopE q hq hqE hqSE hqPE
  -- Units in Polynomial K have natDegree = 0, so D0, S0, P0 have the exact same natDegrees as E, SE, PE!
  have hdeg_unit : ∀ (u : Polynomial K), IsUnit u → ∀ (A : Polynomial K), (A * u).natDegree = A.natDegree := by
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
    rw [hdeg_unit D0' hD0'_unit SE, hdeg_unit E' hE'_unit S0] at h1
    exact h1.symm
  have hdegP : P0.natDegree = PE.natDegree := by
    have h1 := congrArg Polynomial.natDegree hP_cancel
    rw [hdeg_unit D0' hD0'_unit PE, hdeg_unit E' hE'_unit P0] at h1
    exact h1.symm
  rw [hdegD, hdegS, hdegP]
  -- Claim C: max (max (deg E) (deg SE)) (deg PE) = max (deg n1) (deg d1) + max (deg n2) (deg d2)!
  unfold rfHeight
  change max n1.natDegree d1.natDegree + max n2.natDegree d2.natDegree =
    max (max E.natDegree SE.natDegree) PE.natDegree
  have hdeg_E : E.natDegree = d1.natDegree + d2.natDegree :=
    Polynomial.natDegree_mul hd1 hd2
  have hdeg_PE_le : PE.natDegree ≤ n1.natDegree + n2.natDegree :=
    Polynomial.natDegree_mul_le
  have hdeg_SE_le : SE.natDegree ≤ max (n1.natDegree + d2.natDegree) (n2.natDegree + d1.natDegree) := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    exact max_le_max Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le
  apply le_antisymm
  · -- Goal: max n1 d1 + max n2 d2 ≤ max (max E SE) PE
    by_cases h1 : n1.natDegree ≤ d1.natDegree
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
            Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
            Polynomial.natDegree_mul hn2_ne hd1]
        have : d1.natDegree + n2.natDegree = SE.natDegree := by omega
        rw [this]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
    · push Not at h1
      have hn1_ne : n1 ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
      by_cases h2 : n2.natDegree ≤ d2.natDegree
      · rw [max_eq_left (le_of_lt h1), max_eq_right h2]
        have hlt : (n2 * d1).natDegree < (n1 * d2).natDegree := by
          rw [Polynomial.natDegree_mul hn1_ne hd2]
          exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        have hSE_eq : SE.natDegree = n1.natDegree + d2.natDegree := by
          rw [show SE = n1 * d2 + n2 * d1 from rfl,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
            Polynomial.natDegree_mul hn1_ne hd2]
        rw [← hSE_eq]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      · push Not at h2
        have hn2_ne : n2 ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
        rw [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h2),
          ← Polynomial.natDegree_mul hn1_ne hn2_ne]
        exact le_max_right _ _
  · -- Goal: max (max E SE) PE ≤ max n1 d1 + max n2 d2
    omega


end Oeis179537Conj1K7
