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
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Combinatorial reduction base for OEIS A179537 (`conjecture1`)

This module provides the Chu-Vandermonde and Pochhammer reduction modulo $p^2$
converting $\sum_{k=0}^{p-1} (-1)^k a(k)$ for
$a(k) = \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j$ to the truncated
sum $\sum_{j=0}^{(p-1)/2} \binom{2j}{j}^3 \pmod{p^2}$, supporting the proof of
`OeisA179537.conjecture1` in `SplitPrimeC2.lean`.
-/

@[expose] public section

namespace Oeis179537Conj1Comb

open Polynomial Finset

/-! ### Part 1: Combinatorial identities and telescoping polynomials -/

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

/-- Li Shanlan's identity in $\mathbb{N}$:
$\binom{k}{m}^2 = \sum_{r=0}^m \binom{m}{r}^2 \binom{k+r}{2m}$. -/
lemma choose_sq_eq_li_shanlan_nat (k m : ℕ) :
    k.choose m * k.choose m =
      ∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k + r).choose (2 * m) := by
  have hrhs :
      ∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k + r).choose (2 * m) =
      ∑ r ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (2 * m + 1),
        m.choose r * m.choose r * (k.choose a * r.choose (2 * m - a)) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Nat.add_choose_eq k r (2 * m), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => k.choose a * r.choose b), Finset.mul_sum]
  rw [hrhs, Finset.sum_comm]
  have hsplit : 2 * m + 1 = m + (m + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ a ∈ Finset.range m, ∑ r ∈ Finset.range (m + 1),
      m.choose r * m.choose r * (k.choose a * r.choose (2 * m - a)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have ham : a < m := Finset.mem_range.mp ha
    apply Finset.sum_eq_zero
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hlt : r < 2 * m - a := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    ring
  rw [hzero, zero_add]
  have hinner : ∀ t ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k.choose (m + t) * r.choose (2 * m - (m + t))) =
        k.choose (m + t) * (m + t).choose m * m.choose t := by
    intro t ht
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    set b := m - t
    have hb_eq : 2 * m - (m + t) = b := by omega
    rw [hb_eq]
    have hsplit2 : m + 1 = b + (t + 1) := by omega
    rw [hsplit2, Finset.sum_range_add]
    have hz2 : ∑ r ∈ Finset.range b,
        m.choose r * m.choose r * (k.choose (m + t) * r.choose b) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]
      ring
    rw [hz2, zero_add]
    have hstep : ∑ s ∈ Finset.range (t + 1),
        m.choose (b + s) * m.choose (b + s) * (k.choose (m + t) * (b + s).choose b) =
        k.choose (m + t) * m.choose b * ∑ s ∈ Finset.range (t + 1), m.choose (t - s) * t.choose s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hbsm : b + s ≤ m := by omega
      have h1 : m.choose (b + s) * (b + s).choose b = m.choose b * (m - b).choose (b + s - b) :=
        Nat.choose_mul (Nat.le_add_right b s)
      have hsub1 : m - b = t := by omega
      have hsub2 : b + s - b = s := by omega
      have hsub3 : m - (b + s) = t - s := by omega
      rw [hsub1, hsub2] at h1
      have hsym : m.choose (b + s) = m.choose (t - s) := by
        rw [← hsub3]; exact (Nat.choose_symm hbsm).symm
      calc m.choose (b + s) * m.choose (b + s) * (k.choose (m + t) * (b + s).choose b)
          = k.choose (m + t) * m.choose (b + s) * (m.choose (b + s) * (b + s).choose b) := by ring
        _ = k.choose (m + t) * m.choose (b + s) * (m.choose b * t.choose s) := by rw [h1]
        _ = k.choose (m + t) * m.choose b * (m.choose (t - s) * t.choose s) := by
              rw [hsym]; ring
    rw [hstep, vandermonde_sum_choose]
    have hsym_b : m.choose b = m.choose t := Nat.choose_symm htm
    have hsym_mt : (m + t).choose t = (m + t).choose m := by
      have h := Nat.choose_symm (Nat.le_add_left t m)
      have hsub : m + t - t = m := by omega
      rw [hsub] at h
      exact h.symm
    rw [hsym_b, hsym_mt]
    ring
  rw [Finset.sum_congr rfl hinner]
  by_cases hkm : m ≤ k
  · have hstep2 : ∑ t ∈ Finset.range (m + 1), k.choose (m + t) * (m + t).choose m * m.choose t =
        k.choose m * ∑ t ∈ Finset.range (m + 1), (k - m).choose t * m.choose (m - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have h1 : k.choose (m + t) * (m + t).choose m = k.choose m * (k - m).choose (m + t - m) :=
        Nat.choose_mul (Nat.le_add_right m t)
      have hsub : m + t - m = t := by omega
      rw [hsub] at h1
      rw [h1, ← Nat.choose_symm htm]
      ring
    rw [hstep2]
    have hv := Nat.add_choose_eq (k - m) m m
    rw [Nat.sub_add_cancel hkm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (k - m).choose a * m.choose b)] at hv
    rw [← hv]
  · have hlt : k < m := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro t _
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    ring

/-- The binomial polynomial $\binom{X}{m} \in \mathbb{Q}[X]$. -/
noncomputable def choosePoly (m : ℕ) : Polynomial ℚ :=
  ((m.factorial : ℚ)⁻¹) • descPochhammer ℚ m

private lemma choosePoly_eval_nat (m k : ℕ) :
    (choosePoly m).eval (k : ℚ) = (k.choose m : ℚ) := by
  simp only [choosePoly, eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial]
  have hfact : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : m.factorial ∣ k.descFactorial m := Nat.factorial_dvd_descFactorial k m
  rw [Nat.cast_div hdvd hfact]
  field_simp

private lemma natDegree_choosePoly (m : ℕ) : (choosePoly m).natDegree ≤ m := by
  unfold choosePoly
  refine le_trans (natDegree_smul_le _ _) ?_
  rw [descPochhammer_natDegree]

/-- Two rational polynomials agreeing on all natural numbers are equal. -/
private lemma eq_of_eval_nat_eq {P Q : Polynomial ℚ}
    (h : ∀ k : ℕ, P.eval (k : ℚ) = Q.eval (k : ℚ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite (Set.range (fun k : ℕ => (k : ℚ))) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub_roots : Set.range (fun k : ℕ => (k : ℚ)) ⊆ ((P - Q).roots.toFinset : Set ℚ) := by
    rintro _ ⟨k, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub]
    rw [h k, sub_self]
  exact hinf (((P - Q).roots.toFinset.finite_toSet).subset hsub_roots)

private lemma choosePoly_fwdDiff (m : ℕ) :
    (choosePoly (m + 1)).comp (X + 1) - choosePoly (m + 1) = choosePoly m := by
  apply eq_of_eval_nat_eq
  intro k
  simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one]
  rw [show (k : ℚ) + 1 = ((k + 1 : ℕ) : ℚ) by push_cast; ring]
  rw [choosePoly_eval_nat, choosePoly_eval_nat, choosePoly_eval_nat]
  rw [Nat.choose_succ_succ]
  push_cast
  ring

private lemma descPochhammer_symm (m : ℕ) :
    (descPochhammer ℚ m).comp (C ((m : ℚ) - 1) - X) = (-1 : ℚ) ^ m • descPochhammer ℚ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcomp : (descPochhammer ℚ (m + 1)).comp (C (((m + 1 : ℕ) : ℚ) - 1) - X) =
        (descPochhammer ℚ m).comp (C ((m : ℚ) - 1) - (X - 1)) * (C (m : ℚ) - X - C (m : ℚ)) := by
      rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp]
      have harg : C (((m + 1 : ℕ) : ℚ) - 1) - X = C ((m : ℚ) - 1) - (X - 1) := by
        push_cast; simp only [map_add, map_sub, map_one]; ring
      have harg2 : C (((m + 1 : ℕ) : ℚ) - 1) - X = C (m : ℚ) - X := by
        push_cast; ring
      rw [harg]
      congr 1
      rw [← harg, harg2, map_natCast]
    have hshift : (descPochhammer ℚ m).comp (C ((m : ℚ) - 1) - (X - 1)) =
        (-1 : ℚ) ^ m • (descPochhammer ℚ m).comp (X - 1) := by
      have h1 : C ((m : ℚ) - 1) - (X - 1) = (C ((m : ℚ) - 1) - X).comp (X - 1) := by
        simp [sub_comp]
      rw [h1, ← comp_assoc, ih, smul_comp]
    have hpoch_shift : (descPochhammer ℚ m).comp (X - 1) * X = descPochhammer ℚ (m + 1) := by
      rw [descPochhammer_succ_left, mul_comm]
    calc (descPochhammer ℚ (m + 1)).comp (C (((m + 1 : ℕ) : ℚ) - 1) - X)
        = ((-1 : ℚ) ^ m • (descPochhammer ℚ m).comp (X - 1)) * (C (m : ℚ) - X - C (m : ℚ)) := by
            rw [hcomp, hshift]
      _ = ((-1 : ℚ) ^ m • (descPochhammer ℚ m).comp (X - 1)) * (-X) := by
            congr 1; ring
      _ = (-1 : ℚ) ^ (m + 1) • ((descPochhammer ℚ m).comp (X - 1) * X) := by
            rw [pow_succ, mul_neg, smul_mul_assoc, ← neg_smul, show -((-1 : ℚ) ^ m) = (-1 : ℚ) ^ m * (-1) by ring]
      _ = (-1 : ℚ) ^ (m + 1) • descPochhammer ℚ (m + 1) := by rw [hpoch_shift]

private lemma choosePoly_symm (m : ℕ) :
    (choosePoly m).comp (C ((m : ℚ) - 1) - X) = (-1 : ℚ) ^ m • choosePoly m := by
  unfold choosePoly
  rw [smul_comp, descPochhammer_symm, smul_comm]

private lemma choosePoly_sq_eq_li_shanlan (m : ℕ) :
    (choosePoly m) ^ 2 =
      ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℚ) ^ 2) • (choosePoly (2 * m)).comp (X + C (r : ℚ)) := by
  apply eq_of_eval_nat_eq
  intro k
  simp only [eval_pow, eval_finsetSum, eval_smul, smul_eq_mul, eval_comp, eval_add, eval_X, eval_C]
  rw [choosePoly_eval_nat]
  have hnat := choose_sq_eq_li_shanlan_nat k m
  have hcast : ((k.choose m * k.choose m : ℕ) : ℚ) =
      ((∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k + r).choose (2 * m) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [sq, hcast]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [show (k : ℚ) + (r : ℚ) = ((k + r : ℕ) : ℚ) by push_cast; ring, choosePoly_eval_nat]
  ring

/-- Forward difference operator $\Delta P(X) = P(X + 1) - P(X)$. -/
noncomputable def fwdDiff (P : Polynomial ℚ) : Polynomial ℚ :=
  P.comp (X + 1) - P

private lemma fwdDiff_add (P Q : Polynomial ℚ) :
    fwdDiff (P + Q) = fwdDiff P + fwdDiff Q := by
  simp only [fwdDiff, add_comp]; ring

private lemma fwdDiff_smul (c : ℚ) (P : Polynomial ℚ) :
    fwdDiff (c • P) = c • fwdDiff P := by
  simp only [fwdDiff, smul_comp, smul_sub]

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    fwdDiff (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiff]
  | insert a s ha ih => rw [Finset.sum_insert ha, fwdDiff_add, ih, Finset.sum_insert ha]

private lemma fwdDiff_iterate_smul (t : ℕ) (c : ℚ) (P : Polynomial ℚ) :
    fwdDiff^[t] (c • P) = c • fwdDiff^[t] P := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_smul]

private lemma fwdDiff_iterate_sum {ι : Type*} (t : ℕ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    fwdDiff^[t] (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff^[t] (f i) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_sum]

private lemma fwdDiff_comp_add_C (P : Polynomial ℚ) (c : ℚ) :
    fwdDiff (P.comp (X + C c)) = (fwdDiff P).comp (X + C c) := by
  simp only [fwdDiff, sub_comp, comp_assoc]
  congr 2
  simp [add_comp, add_assoc, add_comm]

private lemma fwdDiff_iterate_comp_add_C (t : ℕ) (P : Polynomial ℚ) (c : ℚ) :
    fwdDiff^[t] (P.comp (X + C c)) = (fwdDiff^[t] P).comp (X + C c) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_comp_add_C]

private lemma fwdDiff_iterate_choosePoly (n t : ℕ) (ht : t ≤ n) :
    fwdDiff^[t] (choosePoly n) = choosePoly (n - t) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have hn : 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_succ_apply]
    have hstep : fwdDiff (choosePoly (m + 1)) = choosePoly m := choosePoly_fwdDiff m
    rw [hstep, ih m (by omega)]
    congr 1; omega

private lemma coeff_comp_X_add_one_natDegree (P : Polynomial ℚ) :
    (P.comp (X + 1)).coeff P.natDegree = P.coeff P.natDegree := by
  set d := P.natDegree
  have h1 : P.comp (X + 1) = ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * (X + 1) ^ i := by
    conv_lhs => rw [P.as_sum_range]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
  rw [h1, finsetSum_coeff, Finset.sum_range_succ]
  have hlower : ∑ i ∈ Finset.range d, (C (P.coeff i) * (X + 1) ^ i).coeff d = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    rw [hdeg1, mul_one]; exact hid
  rw [hlower, zero_add, coeff_C_mul]
  have hmo : (X + 1 : Polynomial ℚ).Monic := monic_X_add_C 1
  have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
  have hdd : ((X + 1 : Polynomial ℚ) ^ d).natDegree = d := by
    rw [hmo.natDegree_pow, hdeg1, mul_one]
  have hmon : ((X + 1 : Polynomial ℚ) ^ d).coeff d = 1 := by
    have hlc := (hmo.pow d).leadingCoeff
    rwa [leadingCoeff, hdd] at hlc
  rw [hmon, mul_one]

private lemma natDegree_fwdDiff_lt {P : Polynomial ℚ} (hP : 0 < P.natDegree) :
    (fwdDiff P).natDegree < P.natDegree := by
  set d := P.natDegree
  have hle : (fwdDiff P).natDegree ≤ d := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ le_rfl)
    rw [natDegree_comp]
    have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    rw [hdeg1, mul_one]
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hne : fwdDiff P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at heq; omega
  have hlc : (fwdDiff P).coeff d ≠ 0 := by
    rw [← heq]; exact leadingCoeff_ne_zero.mpr hne
  apply hlc
  unfold fwdDiff
  rw [coeff_sub, coeff_comp_X_add_one_natDegree, sub_self]

private lemma fwdDiff_of_natDegree_eq_zero {P : Polynomial ℚ} (hP : P.natDegree = 0) :
    fwdDiff P = 0 := by
  rw [eq_C_of_natDegree_eq_zero hP]
  simp [fwdDiff]

private lemma fwdDiff_iterate_eq_zero {P : Polynomial ℚ} {d : ℕ} (hP : P.natDegree ≤ d) :
    fwdDiff^[d + 1] P = 0 := by
  induction d generalizing P with
  | zero =>
    have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP
    simp [fwdDiff_of_natDegree_eq_zero h0]
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : P.natDegree = 0
    · rw [fwdDiff_of_natDegree_eq_zero h0]
      clear ih h0 hP P
      induction d + 1 with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk]; simp [fwdDiff]
    · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero h0
      have hlt : (fwdDiff P).natDegree < P.natDegree := natDegree_fwdDiff_lt hpos
      exact ih (by omega)

/-- Alternating polynomial antiderivative solving $G(X+1) + G(X) = P(X+1)$, i.e.
$G(X) + G(X-1) = P(X)$, for $\deg P \le d$. -/
noncomputable def altAntiDiff (d : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ t ∈ Finset.range (d + 1),
    ((1 / 2 : ℚ) * (-1 / 2 : ℚ) ^ t) • fwdDiff^[t] (P.comp (X + 1))

private lemma altAntiDiff_spec {P : Polynomial ℚ} {d : ℕ} (hP : P.natDegree ≤ d) :
    (altAntiDiff d P).comp (X + 1) + altAntiDiff d P = P.comp (X + 1) := by
  have hQ : (P.comp (X + 1)).natDegree ≤ d := by
    rw [natDegree_comp]
    have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    rw [hdeg1, mul_one]; exact hP
  have hrew : (altAntiDiff d P).comp (X + 1) + altAntiDiff d P =
      (2 : ℚ) • altAntiDiff d P + fwdDiff (altAntiDiff d P) := by
    unfold fwdDiff
    rw [two_smul]
    abel
  rw [hrew]
  unfold altAntiDiff
  rw [Finset.smul_sum, fwdDiff_sum]
  have h1 : ∑ t ∈ Finset.range (d + 1),
      (2 : ℚ) • (((1 / 2 : ℚ) * (-1 / 2 : ℚ) ^ t) • fwdDiff^[t] (P.comp (X + 1))) =
      ∑ t ∈ Finset.range (d + 1), (-1 / 2 : ℚ) ^ t • fwdDiff^[t] (P.comp (X + 1)) := by
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [smul_smul]; congr 1; ring
  have h2 : ∑ t ∈ Finset.range (d + 1),
      fwdDiff (((1 / 2 : ℚ) * (-1 / 2 : ℚ) ^ t) • fwdDiff^[t] (P.comp (X + 1))) =
      - ∑ t ∈ Finset.range (d + 1),
          (-1 / 2 : ℚ) ^ (t + 1) • fwdDiff^[t + 1] (P.comp (X + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [fwdDiff_smul, ← Function.iterate_succ_apply' fwdDiff t (P.comp (X + 1)), ← neg_smul]
    congr 1; ring
  rw [h1, h2, ← sub_eq_add_neg]
  have htele :
      (∑ t ∈ Finset.range (d + 1), (-1 / 2 : ℚ) ^ t • fwdDiff^[t] (P.comp (X + 1))) -
      (∑ t ∈ Finset.range (d + 1), (-1 / 2 : ℚ) ^ (t + 1) • fwdDiff^[t + 1] (P.comp (X + 1))) =
      (-1 / 2 : ℚ) ^ 0 • fwdDiff^[0] (P.comp (X + 1)) -
      (-1 / 2 : ℚ) ^ (d + 1) • fwdDiff^[d + 1] (P.comp (X + 1)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    abel
  rw [htele, fwdDiff_iterate_eq_zero hQ]
  simp

private lemma altAntiDiff_add_comp_sub_one {P : Polynomial ℚ} {d : ℕ} (hP : P.natDegree ≤ d) :
    altAntiDiff d P + (altAntiDiff d P).comp (X - 1) = P := by
  have h := congrArg (fun R : Polynomial ℚ => R.comp (X - 1)) (altAntiDiff_spec hP)
  rw [add_comp, comp_assoc, comp_assoc] at h
  have hcancel : (X + 1 : Polynomial ℚ).comp (X - 1) = X := by
    simp [add_comp]
  rw [hcancel, comp_X, comp_X] at h
  exact h

private lemma eq_zero_of_comp_add_one_add_eq_zero {H : Polynomial ℚ}
    (hH : H.comp (X + 1) + H = 0) : H = 0 := by
  by_contra hne
  have hlc : H.coeff H.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hcoeff := congrArg (fun R : Polynomial ℚ => R.coeff H.natDegree) hH
  rw [coeff_add, coeff_zero, coeff_comp_X_add_one_natDegree] at hcoeff
  apply hlc
  linarith

/-- For even $m = 2j$, the telescoping polynomial $G_{2j}$ solving $G(X) + G(X-1) = \binom{X}{2j}^2$. -/
noncomputable def telePoly (j : ℕ) : Polynomial ℚ :=
  altAntiDiff (4 * j) ((choosePoly (2 * j)) ^ 2)

private lemma natDegree_choosePoly_sq (m : ℕ) : ((choosePoly m) ^ 2).natDegree ≤ 2 * m := by
  refine le_trans natDegree_pow_le ?_
  have h := natDegree_choosePoly m
  omega

private lemma telePoly_spec (j : ℕ) :
    telePoly j + (telePoly j).comp (X - 1) = (choosePoly (2 * j)) ^ 2 := by
  have hdeg : ((choosePoly (2 * j)) ^ 2).natDegree ≤ 4 * j := by
    have h := natDegree_choosePoly_sq (2 * j); omega
  exact altAntiDiff_add_comp_sub_one hdeg

private lemma telePoly_symm (j : ℕ) :
    (telePoly j).comp (C ((2 * j : ℚ) - 2) - X) = telePoly j := by
  set G := telePoly j
  set H := G.comp (C ((2 * j : ℚ) - 2) - X) - G
  suffices h0 : H = 0 by exact sub_eq_zero.mp h0
  apply eq_zero_of_comp_add_one_add_eq_zero
  have hsym_f : ((choosePoly (2 * j)) ^ 2).comp (C ((2 * j : ℚ) - 1) - X) =
      (choosePoly (2 * j)) ^ 2 := by
    rw [pow_comp]
    have hs := choosePoly_symm (2 * j)
    push_cast at hs
    rw [hs, smul_pow]
    have hpow : ((-1 : ℚ) ^ (2 * j)) ^ 2 = 1 := by
      rw [← pow_mul]; norm_num
    rw [hpow, one_smul]
  have h1 : G.comp (C ((2 * j : ℚ) - 2) - (X + 1)) + G.comp (C ((2 * j : ℚ) - 2) - X) =
      ((choosePoly (2 * j)) ^ 2).comp (C ((2 * j : ℚ) - 2) - X) := by
    have h := congrArg (fun R : Polynomial ℚ => R.comp (C ((2 * j : ℚ) - 2) - X)) (telePoly_spec j)
    rw [add_comp, comp_assoc] at h
    have harg : (X - 1 : Polynomial ℚ).comp (C ((2 * j : ℚ) - 2) - X) =
        C ((2 * j : ℚ) - 2) - (X + 1) := by
      simp [sub_comp]; ring
    rw [harg, add_comm] at h
    exact h
  have h2 : G.comp (X + 1) + G = ((choosePoly (2 * j)) ^ 2).comp (X + 1) := by
    have hdeg : ((choosePoly (2 * j)) ^ 2).natDegree ≤ 4 * j := by
      have h := natDegree_choosePoly_sq (2 * j); omega
    exact altAntiDiff_spec hdeg
  have h3 : ((choosePoly (2 * j)) ^ 2).comp (C ((2 * j : ℚ) - 2) - X) =
      ((choosePoly (2 * j)) ^ 2).comp (X + 1) := by
    have harg : C ((2 * j : ℚ) - 2) - X = (C ((2 * j : ℚ) - 1) - X).comp (X + 1) := by
      simp only [sub_comp, C_comp, X_comp, one_comp, map_sub, map_one, map_ofNat]
      ring
    rw [harg, ← comp_assoc, hsym_f]
  have hHcomp : H.comp (X + 1) + H =
      (G.comp (C ((2 * j : ℚ) - 2) - (X + 1)) + G.comp (C ((2 * j : ℚ) - 2) - X)) -
      (G.comp (X + 1) + G) := by
    simp only [H, sub_comp, comp_assoc, C_comp, X_comp]
    ring
  rw [hHcomp, h1, h2, h3, sub_self]

private lemma telePoly_deriv_neg_one (j : ℕ) :
    (Polynomial.derivative (telePoly j)).eval (-1 : ℚ) = 0 := by
  set G := telePoly j
  have hspec := congrArg Polynomial.derivative (telePoly_spec j)
  rw [derivative_add, derivative_comp, derivative_sub, derivative_X, derivative_one, sub_zero,
    one_mul, derivative_pow] at hspec
  have hstep : ∀ k < 2 * j,
      (derivative G).eval (k : ℚ) + (derivative G).eval ((k : ℚ) - 1) = 0 := by
    intro k hk
    have he := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) hspec
    simp only [eval_add, eval_comp, eval_sub, eval_X, eval_one, eval_mul, eval_pow] at he
    rw [choosePoly_eval_nat, Nat.choose_eq_zero_of_lt hk] at he
    simpa using he
  have hind : ∀ n ≤ 2 * j,
      (derivative G).eval ((n : ℚ) - 1) = (-1 : ℚ) ^ n * (derivative G).eval (-1 : ℚ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      have hn : n < 2 * j := by omega
      have h1 := hstep n hn
      have h2 := ih (by omega)
      have hcast : (((n + 1 : ℕ) : ℚ) - 1) = (n : ℚ) := by push_cast; ring
      rw [hcast, pow_succ]
      linarith
  have hval1 : (derivative G).eval ((2 * j : ℚ) - 1) = (derivative G).eval (-1 : ℚ) := by
    have h := hind (2 * j) le_rfl
    push_cast at h
    have hpow : (-1 : ℚ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul] at h
    exact h
  have hsym := congrArg Polynomial.derivative (telePoly_symm j)
  rw [derivative_comp, derivative_sub, derivative_C, derivative_X, zero_sub] at hsym
  have hval2 := congrArg (fun R : Polynomial ℚ => R.eval (-1 : ℚ)) hsym
  simp only [eval_mul, eval_neg, eval_one, eval_comp, eval_sub, eval_C, eval_X] at hval2
  have harg : (2 * (j : ℚ) - 2) - (-1 : ℚ) = 2 * (j : ℚ) - 1 := by ring
  rw [harg] at hval2
  linarith

private lemma two_mul_telePoly_eval_neg_one (j : ℕ) :
    2 * (telePoly j).eval (-1 : ℚ) = (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) / (16 : ℚ) ^ j := by
  unfold telePoly altAntiDiff
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum]
  have h1 : ∑ t ∈ Finset.range (4 * j + 1),
      2 * (1 / 2 * (-1 / 2 : ℚ) ^ t * (fwdDiff^[t] (((choosePoly (2 * j)) ^ 2).comp (X + 1))).eval (-1)) =
      ∑ t ∈ Finset.range (4 * j + 1),
        (-1 / 2 : ℚ) ^ t * (fwdDiff^[t] ((choosePoly (2 * j)) ^ 2)).eval 0 := by
    refine Finset.sum_congr rfl ?_
    intro t _
    have hc : ((choosePoly (2 * j)) ^ 2).comp (X + 1) =
        ((choosePoly (2 * j)) ^ 2).comp (X + C (1 : ℚ)) := by simp
    rw [hc, fwdDiff_iterate_comp_add_C, eval_comp]
    simp only [eval_add, eval_X, eval_C]
    ring
  rw [h1, choosePoly_sq_eq_li_shanlan (2 * j)]
  have h2 : ∑ t ∈ Finset.range (4 * j + 1),
      (-1 / 2 : ℚ) ^ t *
        (fwdDiff^[t] (∑ r ∈ Finset.range (2 * j + 1),
          ((2 * j).choose r : ℚ) ^ 2 • (choosePoly (2 * (2 * j))).comp (X + C (r : ℚ)))).eval 0 =
      ∑ r ∈ Finset.range (2 * j + 1), ((2 * j).choose r : ℚ) ^ 2 *
        ∑ t ∈ Finset.range (4 * j + 1),
          (-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ) := by
    have hexp : ∀ t ∈ Finset.range (4 * j + 1),
        (-1 / 2 : ℚ) ^ t *
          (fwdDiff^[t] (∑ r ∈ Finset.range (2 * j + 1),
            ((2 * j).choose r : ℚ) ^ 2 • (choosePoly (2 * (2 * j))).comp (X + C (r : ℚ)))).eval 0 =
        ∑ r ∈ Finset.range (2 * j + 1), ((2 * j).choose r : ℚ) ^ 2 *
          ((-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ)) := by
      intro t ht
      have htle : t ≤ 4 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [fwdDiff_iterate_sum, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [fwdDiff_iterate_smul, fwdDiff_iterate_comp_add_C,
        show 2 * (2 * j) = 4 * j by omega,
        fwdDiff_iterate_choosePoly (4 * j) t htle,
        eval_smul, smul_eq_mul, eval_comp, eval_add, eval_X, eval_C, zero_add,
        choosePoly_eval_nat]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.mul_sum]
  rw [h2]
  have hinner : ∀ r ∈ Finset.range (2 * j + 1),
      ∑ t ∈ Finset.range (4 * j + 1), (-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ) =
        (-1 : ℚ) ^ r / (16 : ℚ) ^ j := by
    intro r hr
    have hrle : r ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have href : ∑ t ∈ Finset.range (4 * j + 1), (-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ) =
        ∑ u ∈ Finset.range (4 * j + 1), (-1 / 2 : ℚ) ^ (4 * j - u) * (r.choose u : ℚ) := by
      rw [← Finset.sum_range_reflect (fun u => (-1 / 2 : ℚ) ^ (4 * j - u) * (r.choose u : ℚ)) (4 * j + 1)]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have htle : t ≤ 4 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hs1 : 4 * j + 1 - 1 - t = 4 * j - t := by omega
      have hs2 : 4 * j - (4 * j - t) = t := by omega
      rw [hs1, hs2]
    rw [href]
    have hsplit : 4 * j + 1 = (r + 1) + (4 * j - r) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hz : ∑ u ∈ Finset.range (4 * j - r),
        (-1 / 2 : ℚ) ^ (4 * j - (r + 1 + u)) * (r.choose (r + 1 + u) : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hz, add_zero]
    have hpow16 : (16 : ℚ) ^ j = (2 : ℚ) ^ (4 * j) := by
      rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, ← pow_mul]
    have hpow_term : ∀ u ∈ Finset.range (r + 1),
        (-1 / 2 : ℚ) ^ (4 * j - u) * (r.choose u : ℚ) =
          (1 / (16 : ℚ) ^ j) * ((-2 : ℚ) ^ u * (1 : ℚ) ^ (r - u) * (r.choose u : ℚ)) := by
      intro u hu
      have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hu4j : u ≤ 4 * j := by omega
      have hne : (-1 / 2 : ℚ) ^ u ≠ 0 := pow_ne_zero u (by norm_num)
      have h4j_even : (-1 / 2 : ℚ) ^ (4 * j) = 1 / (16 : ℚ) ^ j := by
        rw [hpow16, div_pow]
        have hneg : (-1 : ℚ) ^ (4 * j) = 1 := by rw [pow_mul]; norm_num
        rw [hneg]
      have hdiv : (-1 / 2 : ℚ) ^ (4 * j - u) = (-1 / 2 : ℚ) ^ (4 * j) / (-1 / 2 : ℚ) ^ u := by
        rw [eq_div_iff hne, ← pow_add, Nat.sub_add_cancel hu4j]
      rw [hdiv, h4j_even, one_pow, mul_one]
      have hinv : (1 : ℚ) / (-1 / 2 : ℚ) ^ u = (-2 : ℚ) ^ u := by
        rw [one_div, ← inv_pow]; congr 1; norm_num
      calc (1 / (16 : ℚ) ^ j) / (-1 / 2 : ℚ) ^ u * (r.choose u : ℚ)
          = (1 / (16 : ℚ) ^ j) * ((1 / (-1 / 2 : ℚ) ^ u) * (r.choose u : ℚ)) := by ring
        _ = (1 / (16 : ℚ) ^ j) * ((-2 : ℚ) ^ u * (r.choose u : ℚ)) := by rw [hinv]
    rw [Finset.sum_congr rfl hpow_term, ← Finset.mul_sum, ← add_pow]
    have hneg2 : (-2 + 1 : ℚ) = -1 := by norm_num
    rw [hneg2]
    ring
  rw [Finset.sum_congr rfl (fun r hr => by rw [hinner r hr])]
  have hsum_int := sum_neg_one_pow_choose_sq j
  have hsum_rat : (∑ r ∈ Finset.range (2 * j + 1), (-1 : ℚ) ^ r * ((2 * j).choose r : ℚ) ^ 2) =
      (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) := by
    exact_mod_cast hsum_int
  calc ∑ r ∈ Finset.range (2 * j + 1), ((2 * j).choose r : ℚ) ^ 2 * ((-1 : ℚ) ^ r / (16 : ℚ) ^ j)
      = (∑ r ∈ Finset.range (2 * j + 1), (-1 : ℚ) ^ r * ((2 * j).choose r : ℚ) ^ 2) / (16 : ℚ) ^ j := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro r _; ring
    _ = (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) / (16 : ℚ) ^ j := by rw [hsum_rat]

/-- Integer forward difference operator on $\mathbb{Z}[X]$. -/
noncomputable def fwdDiffInt (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (X + 1) - P

private lemma map_fwdDiffInt (P : Polynomial ℤ) :
    (fwdDiffInt P).map (Int.castRingHom ℚ) = fwdDiff (P.map (Int.castRingHom ℚ)) := by
  simp only [fwdDiffInt, fwdDiff, Polynomial.map_sub, map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one]

private lemma map_fwdDiffInt_iterate (t : ℕ) (P : Polynomial ℤ) :
    (fwdDiffInt^[t] P).map (Int.castRingHom ℚ) = fwdDiff^[t] (P.map (Int.castRingHom ℚ)) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', map_fwdDiffInt, ih]

/-- Cleared-denominator integer telescoping polynomial $H_j \in \mathbb{Z}[X]$ whose image in
$\mathbb{Q}[X]$ equals $2^{4j+1} ((2j)!)^2 \cdot \mathrm{telePoly}(j)$. -/
noncomputable def telePolyInt (j : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (4 * j + 1),
    C ((-1 : ℤ) ^ t * (2 : ℤ) ^ (4 * j - t)) *
      fwdDiffInt^[t] (((descPochhammer ℤ (2 * j)) ^ 2).comp (X + 1))

private lemma map_descPochhammer_int (m : ℕ) :
    (descPochhammer ℤ m).map (Int.castRingHom ℚ) = descPochhammer ℚ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.map_mul, ih,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast]

private lemma map_telePolyInt (j : ℕ) :
    (telePolyInt j).map (Int.castRingHom ℚ) =
      (((2 : ℕ) ^ (4 * j + 1) * ((2 * j).factorial) ^ 2 : ℕ) : ℚ) • telePoly j := by
  unfold telePolyInt telePoly altAntiDiff choosePoly
  rw [Polynomial.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have htle : t ≤ 4 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [Polynomial.map_mul, map_C, map_fwdDiffInt_iterate, map_comp, Polynomial.map_pow,
    map_descPochhammer_int, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  rw [smul_pow, smul_comp, fwdDiff_iterate_smul, smul_smul, smul_smul, C_mul']
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hfact : (((2 * j).factorial : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hpow2 : (2 : ℚ) ^ (4 * j + 1) = (2 : ℚ) * (2 : ℚ) ^ (4 * j - t) * (2 : ℚ) ^ t := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel htle, pow_succ, mul_comm]
  rw [hpow2]
  have hneg : (-1 / 2 : ℚ) ^ t = (-1 : ℚ) ^ t / (2 : ℚ) ^ t := by
    rw [div_pow]
  rw [hneg, inv_pow]
  field_simp

/-- First-order Taylor congruence modulo $p^2$ for any integer polynomial. -/
private lemma poly_eval_add_modEq_sq (P : Polynomial ℤ) (a p : ℤ) :
    P.eval (a + p) ≡ P.eval a + p * (Polynomial.derivative P).eval a [ZMOD p ^ 2] := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [eval_add, derivative_add]
    have h := ihP.add ihQ
    simpa [mul_add, add_assoc, add_left_comm, add_comm] using h
  | monomial n c =>
    simp only [eval_monomial, derivative_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact Int.ModEq.refl _
    | succ n =>
      rw [add_comm a p, add_pow]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range n,
          p ^ (x + 1 + 1) * a ^ (n + 1 - (x + 1 + 1)) * ↑((n + 1).choose (x + 1 + 1)) ≡
          0 [ZMOD p ^ 2] := by
        rw [Int.modEq_zero_iff_dvd]
        refine Finset.dvd_sum ?_
        intro x _
        have hdvd : p ^ 2 ∣ p ^ (x + 1 + 1) := by
          rw [show x + 1 + 1 = 2 + x by omega, pow_add]
          exact dvd_mul_right _ _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hsum := htail.add_right (p ^ 1 * a ^ (n + 1 - 1) * ↑((n + 1).choose 1))
      have hsum2 := hsum.add_right (p ^ 0 * a ^ (n + 1 - 0) * ↑((n + 1).choose 0))
      have hmul := hsum2.mul_left c
      refine hmul.trans ?_
      have hchoose1 : ((n + 1).choose 1 : ℤ) = (n : ℤ) + 1 := by
        rw [Nat.choose_one_right]; push_cast; ring
      simp only [zero_add, pow_one, Nat.add_sub_cancel, hchoose1, pow_zero, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
      have heq : c * (p * a ^ n * ((n : ℤ) + 1) + a ^ (n + 1)) =
          c * a ^ (n + 1) + p * (c * ↑(n + 1) * a ^ n) := by push_cast; ring
      rw [heq]

/-- For any odd prime $p = 2h + 1$ and $0 \le j \le h$,
$(-16)^j \binom{2j}{j}^2 \sum_{k=0}^{p-1} (-1)^k \binom{k}{2j}^2 \equiv \binom{2j}{j}^3 \pmod{p^2}$. -/
private lemma sum_alt_choose_sq_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ)
    (hj : j ≤ p / 2) :
    (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) ≡
      ((2 * j).choose j : ℤ) ^ 3 [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have h2j_lt : 2 * j < p := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    omega
  set D : ℕ := 2 ^ (4 * j + 1) * ((2 * j).factorial) ^ 2
  have hD_coprime : Nat.Coprime D (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm.pow_left _
    · refine Nat.Coprime.pow_left 2 ?_
      exact (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp h2j_lt)).symm
  set H := telePolyInt j
  have hmap := map_telePolyInt j
  have hH_rec : ∀ k : ℕ, H.eval (k : ℤ) + H.eval ((k : ℤ) - 1) =
      (D : ℤ) * (k.choose (2 * j) : ℤ) ^ 2 := by
    intro k
    have hq : ((H.eval (k : ℤ) + H.eval ((k : ℤ) - 1) : ℤ) : ℚ) =
        (((D : ℤ) * (k.choose (2 * j) : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      have he1 : ((H.eval (k : ℤ) : ℤ) : ℚ) = (D : ℚ) * (telePoly j).eval (k : ℚ) := by
        rw [← eval_map_intCast H (k : ℤ)]
        have := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) hmap
        simpa [eval_smul, smul_eq_mul, D] using this
      have he2 : ((H.eval ((k : ℤ) - 1) : ℤ) : ℚ) = (D : ℚ) * (telePoly j).eval ((k : ℚ) - 1) := by
        rw [← eval_map_intCast H ((k : ℤ) - 1)]
        have := congrArg (fun R : Polynomial ℚ => R.eval ((k : ℚ) - 1)) hmap
        simpa [eval_smul, smul_eq_mul, D] using this
      rw [he1, he2, ← mul_add]
      have hsp := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) (telePoly_spec j)
      simp only [eval_add, eval_comp, eval_sub, eval_X, eval_one, eval_pow] at hsp
      rw [hsp, choosePoly_eval_nat]
    exact Int.cast_injective hq
  have hH_deriv : (Polynomial.derivative H).eval (-1 : ℤ) = 0 := by
    have hq : (((Polynomial.derivative H).eval (-1 : ℤ) : ℤ) : ℚ) = 0 := by
      rw [← eval_map_intCast (Polynomial.derivative H) (-1 : ℤ)]
      have hd := congrArg Polynomial.derivative hmap
      rw [derivative_map, derivative_smul] at hd
      have he := congrArg (fun R : Polynomial ℚ => R.eval (-1 : ℚ)) hd
      simpa [eval_smul, smul_eq_mul, telePoly_deriv_neg_one] using he
    exact Int.cast_injective hq
  have hH_val : 2 * H.eval (-1 : ℤ) * (16 : ℤ) ^ j =
      (D : ℤ) * (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) := by
    have hq : ((2 * H.eval (-1 : ℤ) * (16 : ℤ) ^ j : ℤ) : ℚ) =
        (((D : ℤ) * (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) : ℤ) : ℚ) := by
      push_cast
      have he1 : ((H.eval (-1 : ℤ) : ℤ) : ℚ) = (D : ℚ) * (telePoly j).eval (-1 : ℚ) := by
        rw [← eval_map_intCast H (-1 : ℤ)]
        have := congrArg (fun R : Polynomial ℚ => R.eval (-1 : ℚ)) hmap
        simpa [eval_smul, smul_eq_mul, D] using this
      rw [he1]
      have htwo := two_mul_telePoly_eval_neg_one j
      have h16 : (16 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      calc 2 * ((D : ℚ) * (telePoly j).eval (-1)) * (16 : ℚ) ^ j
          = (D : ℚ) * (2 * (telePoly j).eval (-1)) * (16 : ℚ) ^ j := by ring
        _ = (D : ℚ) * ((-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) / (16 : ℚ) ^ j) * (16 : ℚ) ^ j := by
              rw [htwo]
        _ = (D : ℚ) * (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) := by field_simp
    exact Int.cast_injective hq
  -- Telescoping sum: D * ∑_{k=0}^{n-1} (-1)^k C(k, 2j)^2 = H(-1) - (-1)^n * H(n - 1)
  have htele : ∀ n : ℕ,
      (D : ℤ) * (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) =
        H.eval (-1 : ℤ) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hr := hH_rec n
      have hcast : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
      rw [hcast]
      calc H.eval (-1) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) +
            (D : ℤ) * ((-1 : ℤ) ^ n * (n.choose (2 * j) : ℤ) ^ 2)
          = H.eval (-1) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) +
            (-1 : ℤ) ^ n * ((D : ℤ) * (n.choose (2 * j) : ℤ) ^ 2) := by ring
        _ = H.eval (-1) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) +
            (-1 : ℤ) ^ n * (H.eval (n : ℤ) + H.eval ((n : ℤ) - 1)) := by rw [hr]
        _ = H.eval (-1) - (-1 : ℤ) ^ (n + 1) * H.eval (n : ℤ) := by rw [pow_succ]; ring
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hneg_p : (-1 : ℤ) ^ p = -1 := hp_odd.neg_one_pow
  have htele_p : (D : ℤ) * (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) =
      H.eval ((p : ℤ) - 1) + H.eval (-1 : ℤ) := by
    rw [htele p, hneg_p]; ring
  have htaylor : H.eval ((p : ℤ) - 1) ≡ H.eval (-1 : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    have h := poly_eval_add_modEq_sq H (-1 : ℤ) (p : ℤ)
    rw [hH_deriv, mul_zero, add_zero, show (-1 : ℤ) + (p : ℤ) = (p : ℤ) - 1 by ring] at h
    exact h
  have hstep1 : (D : ℤ) * (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) ≡
      2 * H.eval (-1 : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [htele_p]
    have h := htaylor.add_right (H.eval (-1 : ℤ))
    simpa [two_mul] using h
  have hstep2 : (D : ℤ) * ((16 : ℤ) ^ j *
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) ≡
      (D : ℤ) * ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ)) [ZMOD (p : ℤ) ^ 2] := by
    have h := hstep1.mul_right ((16 : ℤ) ^ j)
    rw [hH_val] at h
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hD_isCoprime : IsCoprime (D : ℤ) ((p : ℤ) ^ 2) := by
    exact_mod_cast hD_coprime.isCoprime
  have hstep3 : (16 : ℤ) ^ j *
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2 ≡
      (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) [ZMOD (p : ℤ) ^ 2] :=
    modEq_cancel_left_of_coprime hD_isCoprime hstep2
  have hstep4 := hstep3.mul_left ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2)
  have hl : (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ((16 : ℤ) ^ j * ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) =
      (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2 := by
    rw [show (-16 : ℤ) = (-1 : ℤ) * 16 by norm_num, mul_pow]
    ring
  have hr : (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ)) = ((2 * j).choose j : ℤ) ^ 3 := by
    have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ))
        = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) * ((2 * j).choose j : ℤ) ^ 3 := by ring
      _ = ((2 * j).choose j : ℤ) ^ 3 := by rw [hsq, one_mul]
  rw [hl, hr] at hstep4
  exact hstep4

/-- Binomial rearrangement $\binom{k}{j} \binom{k - j}{j} = \binom{k}{2j} \binom{2j}{j}$. -/
private lemma choose_mul_choose_sub_eq (k j : ℕ) :
    k.choose j * (k - j).choose j = k.choose (2 * j) * (2 * j).choose j := by
  have h1 : k.choose (2 * j) * (2 * j).choose j = k.choose j * (k - j).choose (2 * j - j) :=
    Nat.choose_mul (show j ≤ 2 * j by omega)
  have h2 : 2 * j - j = j := by omega
  rw [h2] at h1
  exact h1.symm

/-- **Theorem A (Reduction to $\sum \binom{2j}{j}^3$):** For any odd prime $p = 2h + 1$,
$$
  \sum_{k=0}^{p-1} (-1)^k \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j
  \equiv \sum_{j=0}^{h} \binom{2j}{j}^3 \pmod{p^2}.
$$ -/
theorem sum_alt_a_modEq_sum_central_cube (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) ≡
      ∑ j ∈ Finset.range (p / 2 + 1), ((2 * j).choose j : ℤ) ^ 3 [ZMOD (p : ℤ) ^ 2] := by
  have hlhs :
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j =
      ∑ j ∈ Finset.range (p / 2 + 1), (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2 := by
    have hinner : ∀ k ∈ Finset.range p,
        (-1 : ℤ) ^ k *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j =
        ∑ j ∈ Finset.range (p / 2 + 1),
          (-1 : ℤ) ^ k * ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
      intro k hk
      have hkp : k < p := Finset.mem_range.mp hk
      rw [Finset.mul_sum]
      have hrewrite : ∀ j : ℕ,
          (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
            (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
        intro j
        have hnat : ((k.choose j * (k - j).choose j : ℕ) : ℤ) =
            ((k.choose (2 * j) * (2 * j).choose j : ℕ) : ℤ) := by
          exact_mod_cast choose_mul_choose_sub_eq k j
        push_cast at hnat
        calc (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2
            = ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 := by ring
          _ = ((k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hnat]
          _ = (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by ring
      have h1 : ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ k * ((k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ k * ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
        refine Finset.sum_congr rfl ?_
        intro j _; rw [hrewrite j]
      rw [h1]
      set f : ℕ → ℤ := fun j =>
        (-1 : ℤ) ^ k * ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j)
      have hf_zero : ∀ j, k / 2 < j → f j = 0 := by
        intro j hj
        simp only [f, Nat.choose_eq_zero_of_lt (show k < 2 * j by omega), Nat.cast_zero]
        ring
      have hsub1 : Finset.range (k / 2 + 1) ⊆ Finset.range (k + 1) :=
        Finset.range_mono (by omega)
      have hsub2 : Finset.range (k / 2 + 1) ⊆ Finset.range (p / 2 + 1) :=
        Finset.range_mono (by omega)
      have eq1 : ∑ j ∈ Finset.range (k + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
        (Finset.sum_subset hsub1 (fun j _ hj => hf_zero j (by
          simp only [Finset.mem_range] at hj; omega))).symm
      have eq2 : ∑ j ∈ Finset.range (p / 2 + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
        (Finset.sum_subset hsub2 (fun j _ hj => hf_zero j (by
          simp only [Finset.mem_range] at hj; omega))).symm
      exact eq1.trans eq2.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _; ring
  rw [hlhs]
  exact modEq_sum (Finset.range (p / 2 + 1)) _ _ _ (fun j hj =>
    sum_alt_choose_sq_modEq p hp2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))


end Oeis179537Conj1Comb
