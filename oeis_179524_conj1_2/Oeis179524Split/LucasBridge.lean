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

public import Oeis179524Split.CombModP2
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Polynomial Product Identity and Universal Mod-$p^2$ Lucas Bridges

This module proves three completely general identities that hold for every odd prime $p$
(without any CM hypothesis):

1. **Exact polynomial product identity in $\mathbb{Q}[X]$:**
   Let $c_n(X) = [z^{2n}](1 - 2z^2 + X z^4)^{-1/2}$ and
   $C_n(u) = 2^{-n} \sum_{m=0}^{\lfloor n/2 \rfloor}
   \binom{2n-2m}{n-m}\binom{2n-2m}{2m}\binom{2m}{m} (u/16)^m$.
   Then $c_n(X) c_n(1 - X) = C_n(4 X (1 - X))$ for every $n \in \mathbb{N}$.
   Moreover, for an odd prime $p$ with $h = (p-1)/2$, the reduction of $c_h(X)$ modulo $p$
   equals $[z^{2h}](1 - 2z^2 + X z^4)^h$.

2. **Universal Identity #1 in $(\mathbb{Z}/p^2\mathbb{Z})[u]$:**
   $F_1(u) + F_2(u) = 2 F_3(u)$, where $F_1(-1/4) = \sum_{k=0}^{p-1} a(k)$,
   $F_2(u) = (-1)^h \sum_{m=0}^h \binom{2m}{m}^2 \binom{4m}{2m} (u/256)^m$, and
   $F_3(u) = 4^h \left(\frac{2}{p}\right) C_h(u)$.

3. **Universal Identity #2 at $N = (p^2 - 1)/2$ in $\mathbb{Z}/p^2\mathbb{Z}$:**
   At $u_0 = -1/4$,
   $$C_N(u_0) - \left(\frac{2}{p}\right) C_h(u_0) F_3(u_0)
     = \left(\frac{2}{p}\right)\bigl(C_h(u_0) + 4 u_0 C_h'(u_0)\bigr)\bigl(F_2(u_0) - F_3(u_0)\bigr).$$
-/

@[expose] public section

namespace Oeis179524Split

open Polynomial Finset

/-! ### Part 1: Exact Polynomial Product Identity $c_n(X) c_n(1-X) = C_n(4X(1-X))$ in $\mathbb{Q}[X]$ -/

/-- Coefficient of $X^j$ in $c_n(X) = [z^{2n}](1 - 2z^2 + X z^4)^{-1/2}$. -/
def cCoeff (n j : ℕ) : ℚ :=
  if 2 * j ≤ n then
    (-1 : ℚ) ^ j * ((2 * (n - j)).factorial : ℚ) /
      ((2 : ℚ) ^ n * ((n - j).factorial : ℚ) * (j.factorial : ℚ) * ((n - 2 * j).factorial : ℚ))
  else 0

/-- The Legendre-type polynomial $c_n(X) \in \mathbb{Q}[X]$. -/
noncomputable def cPoly (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n / 2 + 1), C (cCoeff n j) * X ^ j

lemma coeff_cPoly (n j : ℕ) : (cPoly n).coeff j = cCoeff n j := by
  unfold cPoly
  rw [finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n / 2 + 1),
      (C (cCoeff n k) * X ^ k).coeff j = if k = j then cCoeff n j else 0 := by
    intro k _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n / 2 + 1)) j]
  by_cases hj : j ∈ Finset.range (n / 2 + 1)
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hgt : ¬ (2 * j ≤ n) := by
      rw [Finset.mem_range] at hj; omega
    simp [cCoeff, hgt]

lemma cPoly_zero : cPoly 0 = 1 := by
  ext j
  rw [coeff_cPoly]
  cases j with
  | zero => simp [cCoeff]
  | succ j => simp [cCoeff, coeff_one, show ¬ (2 * (j + 1) ≤ 0) by omega]

lemma cPoly_one : cPoly 1 = 1 := by
  ext j
  rw [coeff_cPoly]
  cases j with
  | zero => simp [cCoeff]
  | succ j => simp [cCoeff, coeff_one, show ¬ (2 * (j + 1) ≤ 1) by omega]

/-- Coefficient recurrence for $c_n(X)$: for all $n \ge 1$ and $j \in \mathbb{N}$,
$(n + 1) c_{n+1, j} = (2n + 1) c_{n, j} - n c_{n-1, j-1}$ (with $c_{n-1, -1} = 0$). -/
lemma cCoeff_rec {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ((n + 1 : ℕ) : ℚ) * cCoeff (n + 1) j =
      ((2 * n + 1 : ℕ) : ℚ) * cCoeff n j -
        if j = 0 then 0 else (n : ℚ) * cCoeff (n - 1) (j - 1) := by
  by_cases hle : 2 * j ≤ n
  · have hle1 : 2 * j ≤ n + 1 := by omega
    have h1 : cCoeff (n + 1) j =
        ((2 * n - 2 * j + 1 : ℕ) : ℚ) / ((n - 2 * j + 1 : ℕ) : ℚ) * cCoeff n j := by
      simp only [cCoeff, hle, hle1, ↓reduceIte]
      have heq1 : n + 1 - j = (n - j) + 1 := by omega
      have heq2 : n + 1 - 2 * j = (n - 2 * j) + 1 := by omega
      have heq3 : 2 * (n + 1 - j) = 2 * (n - j) + 2 := by omega
      rw [heq3, heq1, heq2, Nat.factorial_succ (2 * (n - j) + 1),
        Nat.factorial_succ (2 * (n - j)), Nat.factorial_succ (n - j),
        Nat.factorial_succ (n - 2 * j), pow_succ]
      have hf1 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : ((n - 2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hne1 : ((n - j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : ((n - 2 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hcast1 : ((2 * n - 2 * j + 1 : ℕ) : ℚ) = (2 * (n - j) + 1 : ℕ) := by
        exact_mod_cast (show 2 * n - 2 * j + 1 = 2 * (n - j) + 1 by omega)
      rw [hcast1]
      push_cast
      field_simp
      ring
    cases j with
    | zero =>
      simp only [↓reduceIte, sub_zero, Nat.mul_zero, Nat.sub_zero] at h1 ⊢
      rw [h1]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hle_prev : 2 * j ≤ n - 1 := by omega
      have h2 : cCoeff (n - 1) j =
          (-2 * ((j + 1 : ℕ) : ℚ)) / ((n - 2 * (j + 1) + 1 : ℕ) : ℚ) * cCoeff n (j + 1) := by
        simp only [cCoeff, hle, hle_prev, ↓reduceIte]
        have heq1 : n - 1 - j = n - (j + 1) := by omega
        have heq2 : n - 1 - 2 * j = (n - 2 * (j + 1)) + 1 := by omega
        rw [heq1, heq2, Nat.factorial_succ (n - 2 * (j + 1)), Nat.factorial_succ j,
          show (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hn],
          pow_succ (-1 : ℚ) j]
        have hf1 : ((n - (j + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((n - 2 * (j + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2p : (2 : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hne1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne2 : ((n - 2 * (j + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [h1, h2]
      have hne : ((n - 2 * (j + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hcast_a : ((2 * n - 2 * (j + 1) + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 2 * ((j + 1 : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have hcast_b : ((n - 2 * (j + 1) + 1 : ℕ) : ℚ) = (n : ℚ) - 2 * ((j + 1 : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have hne' : (n : ℚ) - 2 * ((j + 1 : ℕ) : ℚ) + 1 ≠ 0 := by rwa [← hcast_b]
      rw [hcast_a, hcast_b]
      push_cast at *
      field_simp
      ring
  · by_cases hle1 : 2 * j ≤ n + 1
    · -- Boundary case: 2 * j = n + 1
      have h2j : 2 * j = n + 1 := by omega
      cases j with
      | zero => omega
      | succ j =>
        have hn_eq : n = 2 * j + 1 := by omega
        have hle_prev : 2 * j ≤ n - 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cCoeff, hle, hle1, hle_prev]
        have heq1 : n + 1 - (j + 1) = j + 1 := by omega
        have heq2 : n + 1 - 2 * (j + 1) = 0 := by omega
        have heq3 : n - 1 - j = j := by omega
        have heq4 : n - 1 - 2 * j = 0 := by omega
        rw [heq1, heq2, heq3, heq4, hn_eq]
        simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, Nat.factorial_succ (2 * j + 1),
          Nat.factorial_succ (2 * j), Nat.factorial_succ j,
          show 2 * j + 1 + 1 = 2 * j + 2 by omega,
          show 2 * j + 1 - 1 = 2 * j by omega,
          pow_add (2 : ℚ) (2 * j) 2, pow_succ (-1 : ℚ) j]
        have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2p : (2 : ℚ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    · -- Both sides vanish: 2 * j > n + 1
      have hgt_prev : ∀ k, j = k + 1 → ¬ (2 * k ≤ n - 1) := by intro k hk; omega
      simp only [cCoeff, hle, hle1, ↓reduceIte, mul_zero]
      cases j with
      | zero => simp
      | succ k => simp [hgt_prev k rfl]

/-- Three-term polynomial recurrence for $c_n(X)$: for $n \ge 1$,
$(n + 1) c_{n+1}(X) = (2n + 1) c_n(X) - n X c_{n-1}(X)$. -/
lemma cPoly_rec {n : ℕ} (hn : 1 ≤ n) :
    C ((n + 1 : ℕ) : ℚ) * cPoly (n + 1) =
      C ((2 * n + 1 : ℕ) : ℚ) * cPoly n - C (n : ℚ) * X * cPoly (n - 1) := by
  ext j
  simp only [coeff_sub, coeff_C_mul, coeff_cPoly]
  have hX : (C (n : ℚ) * X * cPoly (n - 1)).coeff j =
      if j = 0 then 0 else (n : ℚ) * cCoeff (n - 1) (j - 1) := by
    rw [mul_assoc, coeff_C_mul]
    cases j with
    | zero => simp
    | succ j => simp [coeff_cPoly]
  rw [hX]
  exact cCoeff_rec hn j

/-- Coefficient of $v^m$ in $C_n(4v) = 2^{-n} \sum_{m=0}^{\lfloor n/2 \rfloor}
\binom{2n-2m}{n-m}\binom{2n-2m}{2m}\binom{2m}{m} (v/4)^m$. -/
def CCoeff (n m : ℕ) : ℚ :=
  if 2 * m ≤ n then
    (((2 * n - 2 * m).choose (n - m) : ℚ) * ((2 * n - 2 * m).choose (2 * m) : ℚ) *
      ((2 * m).choose m : ℚ)) / ((2 : ℚ) ^ n * (4 : ℚ) ^ m)
  else 0

/-- Factorial form of `CCoeff n m` for $2m \le n$. -/
lemma CCoeff_eq_factorial {n m : ℕ} (h : 2 * m ≤ n) :
    CCoeff n m = (((2 * n - 2 * m).factorial : ℚ) ^ 2) /
      (((n - m).factorial : ℚ) ^ 2 * (m.factorial : ℚ) ^ 2 *
        ((2 * n - 4 * m).factorial : ℚ) * (2 : ℚ) ^ n * (4 : ℚ) ^ m) := by
  simp only [CCoeff, h, ↓reduceIte]
  have h1 : (((2 * n - 2 * m).choose (n - m) : ℚ) * ((n - m).factorial : ℚ) *
      ((n - m).factorial : ℚ)) = ((2 * n - 2 * m).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n - m ≤ 2 * n - 2 * m by omega)
    rw [show 2 * n - 2 * m - (n - m) = n - m by omega] at this
    exact_mod_cast this
  have h2 : (((2 * n - 2 * m).choose (2 * m) : ℚ) * ((2 * m).factorial : ℚ) *
      ((2 * n - 4 * m).factorial : ℚ)) = ((2 * n - 2 * m).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 2 * n - 2 * m by omega)
    rw [show 2 * n - 2 * m - 2 * m = 2 * n - 4 * m by omega] at this
    exact_mod_cast this
  have h3 : (((2 * m).choose m : ℚ) * (m.factorial : ℚ) * (m.factorial : ℚ)) =
      ((2 * m).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at this
    exact_mod_cast this
  have hf1 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * n - 4 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h4p : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hc1 : ((2 * n - 2 * m).choose (n - m) : ℚ) =
      ((2 * n - 2 * m).factorial : ℚ) / (((n - m).factorial : ℚ) ^ 2) := by
    field_simp; linarith
  have hc2 : ((2 * n - 2 * m).choose (2 * m) : ℚ) =
      ((2 * n - 2 * m).factorial : ℚ) / (((2 * m).factorial : ℚ) * ((2 * n - 4 * m).factorial : ℚ)) := by
    field_simp; linarith
  have hc3 : ((2 * m).choose m : ℚ) = ((2 * m).factorial : ℚ) / ((m.factorial : ℚ) ^ 2) := by
    field_simp; linarith
  rw [hc1, hc2, hc3]
  field_simp

/-- Hypergeometric step ratio $C_{n+1, m} / C_{n, m}$ for $2m \le n$. -/
lemma CCoeff_succ_n {n m : ℕ} (h : 2 * m ≤ n) :
    CCoeff (n + 1) m =
      (((2 * n - 2 * m + 1 : ℕ) : ℚ) ^ 2) /
        (((n - 2 * m + 1 : ℕ) : ℚ) * ((2 * n - 4 * m + 1 : ℕ) : ℚ)) * CCoeff n m := by
  rw [CCoeff_eq_factorial (show 2 * m ≤ n + 1 by omega), CCoeff_eq_factorial h]
  have he1 : 2 * (n + 1) - 2 * m = (2 * n - 2 * m) + 2 := by omega
  have he2 : n + 1 - m = (n - m) + 1 := by omega
  have he3 : 2 * (n + 1) - 4 * m = (2 * n - 4 * m) + 2 := by omega
  rw [he1, he2, he3,
    Nat.factorial_succ ((2 * n - 2 * m) + 1), Nat.factorial_succ (2 * n - 2 * m),
    Nat.factorial_succ (n - m),
    Nat.factorial_succ ((2 * n - 4 * m) + 1), Nat.factorial_succ (2 * n - 4 * m),
    pow_succ (2 : ℚ) n]
  have hf1 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * n - 4 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h4p : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hne1 : ((n - 2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : ((2 * n - 4 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne3 : ((n - m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne4 : ((2 * n - 4 * m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hcast1 : ((2 * n - 2 * m + 2 : ℕ) : ℚ) = 2 * ((n - m + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 * n - 2 * m + 2 = 2 * (n - m + 1) by omega)
  have hcast2 : ((2 * n - 4 * m + 2 : ℕ) : ℚ) = 2 * ((n - 2 * m + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 * n - 4 * m + 2 = 2 * (n - 2 * m + 1) by omega)
  push_cast at *
  field_simp
  have h2' : ((2 * n - 4 * m : ℕ) : ℚ) + 1 + 1 = 2 * (((n - 2 * m : ℕ) : ℚ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h3' : ((2 * n - 2 * m : ℕ) : ℚ) + 1 + 1 = 2 * (((n - m : ℕ) : ℚ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [h2', h3']
  ring

/-- Hypergeometric ratio $C_{n-1, m-1} / C_{n, m}$ for $1 \le m$ and $2m \le n$. -/
lemma CCoeff_pred_nm {n m : ℕ} (hm : 1 ≤ m) (h : 2 * m ≤ n) :
    CCoeff (n - 1) (m - 1) =
      (4 * (m : ℚ) ^ 2) /
        (((n - 2 * m + 1 : ℕ) : ℚ) * ((2 * n - 4 * m + 1 : ℕ) : ℚ)) * CCoeff n m := by
  rw [CCoeff_eq_factorial (show 2 * (m - 1) ≤ n - 1 by omega), CCoeff_eq_factorial h]
  have he1 : 2 * (n - 1) - 2 * (m - 1) = 2 * n - 2 * m := by omega
  have he2 : n - 1 - (m - 1) = n - m := by omega
  have he3 : 2 * (n - 1) - 4 * (m - 1) = (2 * n - 4 * m) + 2 := by omega
  have he4 : m = (m - 1) + 1 := by omega
  rw [he1, he2, he3,
    Nat.factorial_succ ((2 * n - 4 * m) + 1), Nat.factorial_succ (2 * n - 4 * m),
    show (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
    show (4 : ℚ) ^ m = (4 : ℚ) ^ (m - 1) * 4 by rw [← pow_succ, Nat.sub_add_cancel hm]]
  have hmfac : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  rw [hmfac]
  have hf1 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * n - 4 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2p : (2 : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4p : (4 : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm_ne : (m : ℚ) ≠ 0 := by positivity
  have hne1 : ((n - 2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : ((2 * n - 4 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne3 : ((2 * n - 4 * m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at *
  field_simp
  have h2' : ((2 * n - 4 * m : ℕ) : ℚ) + 1 + 1 = 2 * (((n - 2 * m : ℕ) : ℚ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [h2']
  ring

/-- Boundary cancellation: $(2m)^2 C_{2m, m} = (2m - 1)^2 C_{2m - 2, m - 1}$ for $m \ge 1$. -/
lemma CCoeff_boundary {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m : ℕ) : ℚ) ^ 2 * CCoeff (2 * m) m =
      ((2 * m - 1 : ℕ) : ℚ) ^ 2 * CCoeff (2 * m - 2) (m - 1) := by
  rw [CCoeff_eq_factorial le_rfl, CCoeff_eq_factorial (show 2 * (m - 1) ≤ 2 * m - 2 by omega)]
  have he1 : 2 * (2 * m) - 2 * m = 2 * (m - 1) + 2 := by omega
  have he2 : 2 * m - m = (m - 1) + 1 := by omega
  have he3 : 2 * (2 * m) - 4 * m = 0 := by omega
  have he4 : 2 * (2 * m - 2) - 2 * (m - 1) = 2 * (m - 1) := by omega
  have he5 : 2 * m - 2 - (m - 1) = m - 1 := by omega
  have he6 : 2 * (2 * m - 2) - 4 * (m - 1) = 0 := by omega
  have he7 : 2 * m = (2 * m - 2) + 2 := by omega
  have he8 : m = (m - 1) + 1 := by omega
  have h2p_eq : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * m - 2) * 4 := by
    rw [he7, pow_add]; norm_num
  have h4p_eq : (4 : ℚ) ^ m = (4 : ℚ) ^ (m - 1) * 4 := by
    conv_lhs => rw [he8]
    rw [pow_succ]
  have hmf_eq : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  rw [he1, he2, he3, he4, he5, he6, Nat.factorial_zero, Nat.cast_one, mul_one,
    Nat.factorial_succ (2 * (m - 1) + 1), Nat.factorial_succ (2 * (m - 1)),
    Nat.factorial_succ (m - 1), h2p_eq, h4p_eq, hmf_eq]
  have hf1 : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2p : (2 : ℚ) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4p : (4 : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hm_ne : (((m - 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at *
  field_simp
  have ha : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hb : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by rw [Nat.cast_sub hm]; push_cast; ring
  rw [ha, hb]
  ring

/-- Auxiliary polynomial coefficients $M_{n, m}$ defined from $C_{n, m}$ for $n \ge 1$. -/
def MCoeff (n m : ℕ) : ℚ :=
  if n = 0 then 0 else
    (((2 * n + 1 : ℕ) : ℚ) ^ 2 * CCoeff n m +
      (if m = 0 then 0 else (n : ℚ) ^ 2 * CCoeff (n - 1) (m - 1)) -
      ((n + 1 : ℕ) : ℚ) ^ 2 * CCoeff (n + 1) m) /
    ((n : ℚ) * ((2 * n + 1 : ℕ) : ℚ))

lemma MCoeff_eq_zero_of_gt {n m : ℕ} (h : n < 2 * m) : MCoeff n m = 0 := by
  by_cases hn : n = 0
  · simp [MCoeff, hn]
  · simp only [MCoeff, hn, ↓reduceIte]
    have hC0 : CCoeff n m = 0 := by simp [CCoeff, show ¬ (2 * m ≤ n) by omega]
    by_cases hbd : 2 * m = n + 1
    · cases m with
      | zero => omega
      | succ m =>
        have hbd' : n + 1 = 2 * (m + 1) := by omega
        have hpred : n - 1 = 2 * (m + 1) - 2 := by omega
        have hn_eq : n = 2 * (m + 1) - 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hC0, mul_zero, zero_add]
        rw [hbd', hpred, hn_eq, CCoeff_boundary (Nat.succ_pos m)]
        simp
    · have hC1 : CCoeff (n + 1) m = 0 := by simp [CCoeff, show ¬ (2 * m ≤ n + 1) by omega]
      have hC2 : (if m = 0 then 0 else (n : ℚ) ^ 2 * CCoeff (n - 1) (m - 1)) = 0 := by
        cases m with
        | zero => simp
        | succ m => simp [CCoeff, show ¬ (2 * m ≤ n - 1) by omega]
      rw [hC0, hC1, hC2]; simp

/-- Key rational-function recurrence for `MCoeff` (Equation B): for all $n \ge 1$ and $m \in \mathbb{N}$,
$(n + 1) M_{n+1, m} - (n - 1) M_{n-1, m-1} = (2n + 1) C_{n, m} - 2(2n - 1) C_{n-1, m-1}$. -/
lemma MCoeff_rec {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((n + 1 : ℕ) : ℚ) * MCoeff (n + 1) m -
      (if m = 0 then 0 else ((n - 1 : ℕ) : ℚ) * MCoeff (n - 1) (m - 1)) =
    ((2 * n + 1 : ℕ) : ℚ) * CCoeff n m -
      (if m = 0 then 0 else 2 * ((2 * n - 1 : ℕ) : ℚ) * CCoeff (n - 1) (m - 1)) := by
  by_cases hgt : n + 1 < 2 * m
  · -- All four terms vanish!
    have hM1 : MCoeff (n + 1) m = 0 := MCoeff_eq_zero_of_gt hgt
    have hC0 : CCoeff n m = 0 := by simp [CCoeff, show ¬ (2 * m ≤ n) by omega]
    cases m with
    | zero => omega
    | succ m =>
      have hM2 : MCoeff (n - 1) m = 0 := MCoeff_eq_zero_of_gt (by omega)
      have hC1 : CCoeff (n - 1) m = 0 := by simp [CCoeff, show ¬ (2 * m ≤ n - 1) by omega]
      simp [hM1, hM2, hC0, hC1]
  · by_cases hbd : 2 * m = n + 1
    · -- Boundary case 2 * m = n + 1 (so m ≥ 1, n = 2*m - 1)
      cases m with
      | zero => omega
      | succ m =>
        set k := m + 1
        have hk : 1 ≤ k := Nat.succ_pos m
        have hn_eq : n = 2 * k - 1 := by omega
        have hC0 : CCoeff n k = 0 := by simp [CCoeff, show ¬ (2 * k ≤ n) by omega]
        set B := CCoeff (n - 1) (k - 1)
        have hleB : 2 * (k - 1) ≤ n - 1 := by omega
        have hC_np1 : CCoeff (n + 1) k = (((2 * k - 1 : ℕ) : ℚ) ^ 2 / (4 * (k : ℚ) ^ 2)) * B := by
          have hb := CCoeff_boundary hk
          have h1 : n + 1 = 2 * k := by omega
          have h2 : n - 1 = 2 * k - 2 := by omega
          rw [h1]
          have hB : B = CCoeff (2 * k - 2) (k - 1) := by simp [B, h2]
          rw [hB]
          have hk0 : (k : ℚ) ≠ 0 := by positivity
          have h2k : ((2 * k : ℕ) : ℚ) ^ 2 = 4 * (k : ℚ) ^ 2 := by push_cast; ring
          rw [h2k] at hb
          field_simp; linarith
        have hC_np2 : CCoeff (n + 2) k =
            (((2 * k + 1 : ℕ) : ℚ) ^ 2) * CCoeff (n + 1) k := by
          have hstep := CCoeff_succ_n (n := n + 1) (m := k) (by omega)
          rw [show 2 * (n + 1) - 2 * k + 1 = 2 * k + 1 by omega,
              show n + 1 - 2 * k + 1 = 1 by omega,
              show 2 * (n + 1) - 4 * k + 1 = 1 by omega] at hstep
          simpa using hstep
        have hC_nm1 : CCoeff n (k - 1) = (((2 * k - 1 : ℕ) : ℚ) ^ 2) * B := by
          have hstep := CCoeff_succ_n (n := n - 1) (m := k - 1) hleB
          rw [show n - 1 + 1 = n by omega,
              show 2 * (n - 1) - 2 * (k - 1) + 1 = 2 * k - 1 by omega,
              show n - 1 - 2 * (k - 1) + 1 = 1 by omega,
              show 2 * (n - 1) - 4 * (k - 1) + 1 = 1 by omega] at hstep
          simpa [B] using hstep
        have hC_nm2 : (if k - 1 = 0 then (0 : ℚ) else ((n - 1 : ℕ) : ℚ) ^ 2 * CCoeff (n - 2) (k - 2)) =
            ((n - 1 : ℕ) : ℚ) ^ 2 * (4 * ((k - 1 : ℕ) : ℚ) ^ 2) * B := by
          cases m with
          | zero => simp [k]
          | succ m' =>
            have hk2 : 1 ≤ k - 1 := by omega
            have hstep := CCoeff_pred_nm (n := n - 1) (m := k - 1) hk2 hleB
            rw [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega,
                show n - 1 - 2 * (k - 1) + 1 = 1 by omega,
                show 2 * (n - 1) - 4 * (k - 1) + 1 = 1 by omega] at hstep
            simp only [show k - 1 ≠ 0 by omega, ↓reduceIte]
            rw [hstep]; simp [B]; ring
        simp only [hC0, mul_zero, zero_sub]
        have hM1 : ((n + 1 : ℕ) : ℚ) * MCoeff (n + 1) k =
            (((2 * (n + 1) + 1 : ℕ) : ℚ) ^ 2 * CCoeff (n + 1) k +
              ((n + 1 : ℕ) : ℚ) ^ 2 * CCoeff n (k - 1) -
              ((n + 2 : ℕ) : ℚ) ^ 2 * CCoeff (n + 2) k) / ((2 * (n + 1) + 1 : ℕ) : ℚ) := by
          simp only [MCoeff, Nat.succ_ne_zero, show k ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
          have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have h2 : ((2 * (n + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp
        have hM2 : ((n - 1 : ℕ) : ℚ) * MCoeff (n - 1) (k - 1) =
            if n = 1 then 0 else
              (((2 * (n - 1) + 1 : ℕ) : ℚ) ^ 2 * B +
                ((n - 1 : ℕ) : ℚ) ^ 2 * (4 * ((k - 1 : ℕ) : ℚ) ^ 2) * B -
                (n : ℚ) ^ 2 * CCoeff n (k - 1)) / ((2 * (n - 1) + 1 : ℕ) : ℚ) := by
          by_cases hn1 : n = 1
          · subst hn1; simp [MCoeff]
          · simp only [hn1, ↓reduceIte, MCoeff, show n - 1 ≠ 0 by omega,
              show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega, Nat.sub_sub]
            rw [hC_nm2, show CCoeff (n - 1) (k - 1) = B from rfl]
            have h1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
              have : 0 < n - 1 := by omega
              exact_mod_cast this.ne'
            have h2 : ((2 * (n - 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp
        change ((n + 1 : ℕ) : ℚ) * MCoeff (n + 1) k -
            ((n - 1 : ℕ) : ℚ) * MCoeff (n - 1) (k - 1) =
            -(2 * ((2 * n - 1 : ℕ) : ℚ) * B)
        rw [hM1, hM2, hC_np2, hC_np1, hC_nm1]
        by_cases hn1 : n = 1
        · have hm0 : m = 0 := by omega
          subst hn1; subst hm0
          simp only [k, ↓reduceIte, sub_zero]
          norm_num; ring
        · simp only [hn1, ↓reduceIte]
          have hkq : (k : ℚ) ≠ 0 := by positivity
          have hq1 : ((2 * (n + 1) + 1 : ℕ) : ℚ) = 4 * (k : ℚ) + 1 := by
            exact_mod_cast (show 2 * (n + 1) + 1 = 4 * k + 1 by omega)
          have hq2 : ((2 * (n - 1) + 1 : ℕ) : ℚ) = 4 * (k : ℚ) - 3 := by
            rw [show 2 * (n - 1) + 1 = 4 * k - 3 by omega, Nat.cast_sub (by omega)]; push_cast; ring
          have hq3 : ((2 * n - 1 : ℕ) : ℚ) = 4 * (k : ℚ) - 3 := by
            rw [show 2 * n - 1 = 4 * k - 3 by omega, Nat.cast_sub (by omega)]; push_cast; ring
          have hq4 : ((n + 1 : ℕ) : ℚ) = 2 * (k : ℚ) := by
            exact_mod_cast (show n + 1 = 2 * k by omega)
          have hq5 : ((n + 2 : ℕ) : ℚ) = 2 * (k : ℚ) + 1 := by
            exact_mod_cast (show n + 2 = 2 * k + 1 by omega)
          have hq6 : (n : ℚ) = 2 * (k : ℚ) - 1 := by
            rw [show n = 2 * k - 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring
          have hq7 : ((n - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 2 := by
            rw [show n - 1 = 2 * k - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
          have hq8 : ((2 * k - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hq9 : ((2 * k + 1 : ℕ) : ℚ) = 2 * (k : ℚ) + 1 := by push_cast; ring
          have hq10 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hd1 : (4 * (k : ℚ) + 1) ≠ 0 := by positivity
          have hd2 : (4 * (k : ℚ) - 3) ≠ 0 := by
            have hk2 : 2 ≤ k := by omega
            have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
            linarith
          rw [hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10]
          field_simp
          ring
    · -- Main interior case: 2 * m ≤ n!
      have hle : 2 * m ≤ n := by omega
      set B := CCoeff n m
      set D1 : ℚ := ((n - 2 * m + 1 : ℕ) : ℚ) * ((2 * n - 4 * m + 1 : ℕ) : ℚ)
      set D2 : ℚ := ((n - 2 * m + 2 : ℕ) : ℚ) * ((2 * n - 4 * m + 3 : ℕ) : ℚ)
      have hD1_ne : D1 ≠ 0 := by positivity
      have hD2_ne : D2 ≠ 0 := by positivity
      have hC_np1 : CCoeff (n + 1) m = (((2 * n - 2 * m + 1 : ℕ) : ℚ) ^ 2 / D1) * B := by
        simpa [D1, B, div_eq_mul_inv] using CCoeff_succ_n hle
      have hC_np2 : CCoeff (n + 2) m =
          (((2 * n - 2 * m + 1 : ℕ) : ℚ) ^ 2 * ((2 * n - 2 * m + 3 : ℕ) : ℚ) ^ 2 / (D1 * D2)) * B := by
        have hstep := CCoeff_succ_n (n := n + 1) (m := m) (by omega)
        rw [show 2 * (n + 1) - 2 * m + 1 = 2 * n - 2 * m + 3 by omega,
            show n + 1 - 2 * m + 1 = n - 2 * m + 2 by omega,
            show 2 * (n + 1) - 4 * m + 1 = 2 * n - 4 * m + 3 by omega] at hstep
        rw [hstep, hC_np1]; simp only [D1, D2]; field_simp
      have hC_pred : (if m = 0 then (0 : ℚ) else CCoeff (n - 1) (m - 1)) =
          (4 * (m : ℚ) ^ 2 / D1) * B := by
        cases m with
        | zero => simp
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          simpa [D1, B] using CCoeff_pred_nm (Nat.succ_pos m') hle
      have hC_nm1 : (if m = 0 then (0 : ℚ) else CCoeff n (m - 1)) =
          (4 * (m : ℚ) ^ 2 * ((2 * n - 2 * m + 1 : ℕ) : ℚ) ^ 2 / (D1 * D2)) * B := by
        cases m with
        | zero => simp
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hstep := CCoeff_succ_n (n := n - 1) (m := m') (by omega)
          rw [show n - 1 + 1 = n by omega,
              show 2 * (n - 1) - 2 * m' + 1 = 2 * n - 2 * (m' + 1) + 1 by omega,
              show n - 1 - 2 * m' + 1 = n - 2 * (m' + 1) + 2 by omega,
              show 2 * (n - 1) - 4 * m' + 1 = 2 * n - 4 * (m' + 1) + 3 by omega] at hstep
          have hp := CCoeff_pred_nm (n := n) (m := m' + 1) (Nat.succ_pos m') hle
          simp only [Nat.add_sub_cancel] at hp
          rw [hstep, hp]; simp only [D1, D2, B]; field_simp
      have hC_nm2 : (if m = 0 then (0 : ℚ) else if m - 1 = 0 then 0 else CCoeff (n - 2) (m - 2)) =
          (16 * (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / (D1 * D2)) * B := by
        rcases m with _ | _ | m''
        · simp
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hstep := CCoeff_pred_nm (n := n - 1) (m := m'' + 1) (Nat.succ_pos m'') (by omega)
          rw [show n - 1 - 1 = n - 2 by omega, show m'' + 1 - 1 = m'' by omega,
              show n - 1 - 2 * (m'' + 1) + 1 = n - 2 * (m'' + 2) + 2 by omega,
              show 2 * (n - 1) - 4 * (m'' + 1) + 1 = 2 * n - 4 * (m'' + 2) + 3 by omega] at hstep
          have hp := CCoeff_pred_nm (n := n) (m := m'' + 2) (by omega) hle
          rw [show m'' + 2 - 1 = m'' + 1 by omega] at hp
          rw [show m'' + 1 + 1 - 2 = m'' by omega, hstep, hp]; simp only [D1, D2, B]; push_cast; field_simp; ring
      have hM1 : ((n + 1 : ℕ) : ℚ) * MCoeff (n + 1) m =
          (((2 * (n + 1) + 1 : ℕ) : ℚ) ^ 2 * CCoeff (n + 1) m +
            ((n + 1 : ℕ) : ℚ) ^ 2 * (if m = 0 then 0 else CCoeff n (m - 1)) -
            ((n + 2 : ℕ) : ℚ) ^ 2 * CCoeff (n + 2) m) / ((2 * (n + 1) + 1 : ℕ) : ℚ) := by
        simp only [MCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((2 * (n + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        split_ifs
        · field_simp; ring
        · field_simp
      have hM2 : (if m = 0 then (0 : ℚ) else ((n - 1 : ℕ) : ℚ) * MCoeff (n - 1) (m - 1)) =
          (((2 * n - 1 : ℕ) : ℚ) ^ 2 * (if m = 0 then 0 else CCoeff (n - 1) (m - 1)) +
            ((n - 1 : ℕ) : ℚ) ^ 2 * (if m = 0 then 0 else if m - 1 = 0 then 0 else CCoeff (n - 2) (m - 2)) -
            (n : ℚ) ^ 2 * (if m = 0 then 0 else CCoeff n (m - 1))) / ((2 * n - 1 : ℕ) : ℚ) := by
        cases m with
        | zero => simp
        | succ m' =>
          have hn2 : 2 ≤ n := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, MCoeff,
            show n - 1 ≠ 0 by omega, show n - 1 + 1 = n by omega,
            show n - 1 - 1 = n - 2 by omega, show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
          have h1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
            have : 0 < n - 1 := by omega
            exact_mod_cast this.ne'
          have h2 : ((2 * n - 1 : ℕ) : ℚ) ≠ 0 := by
            have : 0 < 2 * n - 1 := by omega
            exact_mod_cast this.ne'
          cases m' with
          | zero => simp; field_simp
          | succ m'' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show m'' + 1 + 1 - 2 = m'' by omega]
            field_simp
      have hRHS_rew : (if m = 0 then (0 : ℚ) else 2 * ((2 * n - 1 : ℕ) : ℚ) * CCoeff (n - 1) (m - 1)) =
          2 * ((2 * n - 1 : ℕ) : ℚ) * (if m = 0 then 0 else CCoeff (n - 1) (m - 1)) := by
        split_ifs <;> ring
      rw [hM1, hM2, hRHS_rew, hC_np1, hC_np2, hC_pred, hC_nm1, hC_nm2]
      -- Express all Nat casts in terms of (n : ℚ) and (m : ℚ)
      have ha1 : ((2 * n - 2 * m + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 2 * (m : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have ha2 : ((2 * n - 2 * m + 3 : ℕ) : ℚ) = 2 * (n : ℚ) - 2 * (m : ℚ) + 3 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have ha3 : ((n - 2 * m + 1 : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have ha4 : ((2 * n - 4 * m + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 4 * (m : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have ha5 : ((n - 2 * m + 2 : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have ha6 : ((2 * n - 4 * m + 3 : ℕ) : ℚ) = 2 * (n : ℚ) - 4 * (m : ℚ) + 3 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have ha7 : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have ha8 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hd1 : (2 * ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
      have hd2 : (2 * (n : ℚ) - 1) ≠ 0 := by
        have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        linarith
      have hD1_eq : D1 = ((n : ℚ) - 2 * (m : ℚ) + 1) * (2 * (n : ℚ) - 4 * (m : ℚ) + 1) := by
        simp only [D1, ha3, ha4]
      have hD2_eq : D2 = ((n : ℚ) - 2 * (m : ℚ) + 2) * (2 * (n : ℚ) - 4 * (m : ℚ) + 3) := by
        simp only [D2, ha5, ha6]
      rw [ha1, ha2, ha7, ha8]
      push_cast
      field_simp [hD1_ne, hD2_ne, hd1, hd2]
      rw [hD1_eq, hD2_eq]
      ring

/-- The polynomial $C_n(4v) = \sum_{m=0}^{\lfloor n/2 \rfloor} C_{n, m} v^m \in \mathbb{Q}[v]$. -/
noncomputable def CPoly (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (n / 2 + 1), C (CCoeff n m) * X ^ m

/-- The auxiliary polynomial $M_n(v) = \sum_{m=0}^{\lfloor n/2 \rfloor} M_{n, m} v^m \in \mathbb{Q}[v]$. -/
noncomputable def MPoly (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (n / 2 + 1), C (MCoeff n m) * X ^ m

lemma coeff_CPoly (n m : ℕ) : (CPoly n).coeff m = CCoeff n m := by
  unfold CPoly
  rw [finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n / 2 + 1),
      (C (CCoeff n k) * X ^ k).coeff m = if k = m then CCoeff n m else 0 := by
    intro k _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, Ne.symm hkm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n / 2 + 1)) m]
  by_cases hm : m ∈ Finset.range (n / 2 + 1)
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rw [Finset.mem_range] at hm
    simp [CCoeff, show ¬ (2 * m ≤ n) by omega]

lemma coeff_MPoly (n m : ℕ) : (MPoly n).coeff m = MCoeff n m := by
  unfold MPoly
  rw [finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n / 2 + 1),
      (C (MCoeff n k) * X ^ k).coeff m = if k = m then MCoeff n m else 0 := by
    intro k _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, Ne.symm hkm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n / 2 + 1)) m]
  by_cases hm : m ∈ Finset.range (n / 2 + 1)
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rw [Finset.mem_range] at hm
    exact (MCoeff_eq_zero_of_gt (by omega)).symm

lemma CPoly_zero : CPoly 0 = 1 := by
  ext m; rw [coeff_CPoly]
  cases m with
  | zero => simp [CCoeff]
  | succ m => simp [CCoeff, coeff_one, show ¬ (2 * (m + 1) ≤ 0) by omega]

lemma CPoly_one : CPoly 1 = 1 := by
  ext m; rw [coeff_CPoly]
  cases m with
  | zero => simp [CCoeff]
  | succ m => simp [CCoeff, coeff_one, show ¬ (2 * (m + 1) ≤ 1) by omega]

lemma MPoly_one : MPoly 1 = 1 := by
  ext m; rw [coeff_MPoly]
  cases m with
  | zero =>
    simp [MCoeff, CCoeff]
    norm_num [Nat.choose]
  | succ m =>
    rw [MCoeff_eq_zero_of_gt (by omega)]
    simp [coeff_one]

lemma CPoly_rec_A {n : ℕ} (hn : 1 ≤ n) :
    C (((n + 1 : ℕ) : ℚ) ^ 2) * CPoly (n + 1) =
      C (((2 * n + 1 : ℕ) : ℚ) ^ 2) * CPoly n -
        C ((n : ℚ) * ((2 * n + 1 : ℕ) : ℚ)) * MPoly n +
        C ((n : ℚ) ^ 2) * X * CPoly (n - 1) := by
  ext m
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_CPoly, coeff_MPoly]
  have hX : (C ((n : ℚ) ^ 2) * X * CPoly (n - 1)).coeff m =
      if m = 0 then 0 else (n : ℚ) ^ 2 * CCoeff (n - 1) (m - 1) := by
    rw [mul_assoc, coeff_C_mul]
    cases m with
    | zero => simp
    | succ m => simp [coeff_CPoly]
  rw [hX]
  simp only [MCoeff, show n ≠ 0 by omega, ↓reduceIte]
  have hne : (n : ℚ) * ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  ring

lemma MPoly_rec_B {n : ℕ} (hn : 1 ≤ n) :
    C ((n + 1 : ℕ) : ℚ) * MPoly (n + 1) - C ((n - 1 : ℕ) : ℚ) * X * MPoly (n - 1) =
      C ((2 * n + 1 : ℕ) : ℚ) * CPoly n - C (2 * ((2 * n - 1 : ℕ) : ℚ)) * X * CPoly (n - 1) := by
  ext m
  simp only [coeff_sub, coeff_C_mul, coeff_CPoly, coeff_MPoly]
  have hX1 : (C ((n - 1 : ℕ) : ℚ) * X * MPoly (n - 1)).coeff m =
      if m = 0 then 0 else ((n - 1 : ℕ) : ℚ) * MCoeff (n - 1) (m - 1) := by
    rw [mul_assoc, coeff_C_mul]
    cases m with
    | zero => simp
    | succ m => simp [coeff_MPoly]
  have hX2 : (C (2 * ((2 * n - 1 : ℕ) : ℚ)) * X * CPoly (n - 1)).coeff m =
      if m = 0 then 0 else 2 * ((2 * n - 1 : ℕ) : ℚ) * CCoeff (n - 1) (m - 1) := by
    rw [mul_assoc, coeff_C_mul]
    cases m with
    | zero => simp
    | succ m => simp [coeff_CPoly]
  rw [hX1, hX2]
  exact MCoeff_rec hn m

/-- **Main Polynomial Identity (Part 1):**
For every $n \in \mathbb{N}$,
$$c_n(X) \cdot c_n(1 - X) = C_n\bigl(4 X (1 - X)\bigr)$$
in $\mathbb{Q}[X]$ (here `CPoly n` already encodes $C_n(4v)$ as a polynomial in $v = X(1-X)$). -/
theorem cPoly_mul_comp_one_sub (n : ℕ) :
    cPoly n * (cPoly n).comp (1 - X) = (CPoly n).comp (X * (1 - X)) := by
  let f : ℕ → Polynomial ℚ := cPoly
  let g : ℕ → Polynomial ℚ := fun k => (cPoly k).comp (1 - X)
  let P : ℕ → Polynomial ℚ := fun k => f k * g k
  let M : ℕ → Polynomial ℚ := fun k => X * f (k - 1) * g k + (1 - X) * f k * g (k - 1)
  let S : ℕ → Polynomial ℚ := fun k => f k * g (k - 1) + f (k - 1) * g k
  let v : Polynomial ℚ := X * (1 - X)
  have hg_rec : ∀ k, 1 ≤ k →
      C ((k + 1 : ℕ) : ℚ) * g (k + 1) =
        C ((2 * k + 1 : ℕ) : ℚ) * g k - C (k : ℚ) * (1 - X) * g (k - 1) := by
    intro k hk
    have h := congrArg (fun p : Polynomial ℚ => p.comp (1 - X)) (cPoly_rec hk)
    simpa [g, mul_comp, sub_comp, C_comp, X_comp] using h
  have hP_rec : ∀ k, 1 ≤ k →
      C (((k + 1 : ℕ) : ℚ) ^ 2) * P (k + 1) =
        C (((2 * k + 1 : ℕ) : ℚ) ^ 2) * P k -
          C ((k : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) * M k +
          C ((k : ℚ) ^ 2) * v * P (k - 1) := by
    intro k hk
    have hf := cPoly_rec hk
    have hg := hg_rec k hk
    have hmul := congrArg₂ (· * ·) hf hg
    simp only [map_pow, map_mul]
    calc C ((k + 1 : ℕ) : ℚ) ^ 2 * P (k + 1)
        = (C ((k + 1 : ℕ) : ℚ) * f (k + 1)) * (C ((k + 1 : ℕ) : ℚ) * g (k + 1)) := by
            simp only [P]; ring
      _ = (C ((2 * k + 1 : ℕ) : ℚ) * f k - C (k : ℚ) * X * f (k - 1)) *
          (C ((2 * k + 1 : ℕ) : ℚ) * g k - C (k : ℚ) * (1 - X) * g (k - 1)) := hmul
      _ = C ((2 * k + 1 : ℕ) : ℚ) ^ 2 * P k -
          (C (k : ℚ) * C ((2 * k + 1 : ℕ) : ℚ)) * M k +
          C (k : ℚ) ^ 2 * v * P (k - 1) := by
            simp only [P, M, v]; ring
  have hM_rec : ∀ k, 1 ≤ k →
      C ((k + 1 : ℕ) : ℚ) * M (k + 1) =
        C ((2 * k + 1 : ℕ) : ℚ) * P k - C (k : ℚ) * v * S k := by
    intro k hk
    have hf := cPoly_rec hk
    have hg := hg_rec k hk
    calc C ((k + 1 : ℕ) : ℚ) * M (k + 1)
        = X * f k * (C ((k + 1 : ℕ) : ℚ) * g (k + 1)) +
          (1 - X) * g k * (C ((k + 1 : ℕ) : ℚ) * f (k + 1)) := by
            simp only [M, Nat.add_sub_cancel]; ring
      _ = X * f k * (C ((2 * k + 1 : ℕ) : ℚ) * g k - C (k : ℚ) * (1 - X) * g (k - 1)) +
          (1 - X) * g k * (C ((2 * k + 1 : ℕ) : ℚ) * f k - C (k : ℚ) * X * f (k - 1)) := by
            rw [hf, hg]
      _ = C ((2 * k + 1 : ℕ) : ℚ) * P k - C (k : ℚ) * v * S k := by
            simp only [P, S, v]; ring
  have hS_rec : ∀ k, 1 ≤ k →
      C ((k + 1 : ℕ) : ℚ) * S (k + 1) =
        C (2 * ((2 * k + 1 : ℕ) : ℚ)) * P k - C (k : ℚ) * M k := by
    intro k hk
    have hf := cPoly_rec hk
    have hg := hg_rec k hk
    calc C ((k + 1 : ℕ) : ℚ) * S (k + 1)
        = f k * (C ((k + 1 : ℕ) : ℚ) * g (k + 1)) +
          g k * (C ((k + 1 : ℕ) : ℚ) * f (k + 1)) := by
            simp only [S, Nat.add_sub_cancel]; ring
      _ = f k * (C ((2 * k + 1 : ℕ) : ℚ) * g k - C (k : ℚ) * (1 - X) * g (k - 1)) +
          g k * (C ((2 * k + 1 : ℕ) : ℚ) * f k - C (k : ℚ) * X * f (k - 1)) := by
            rw [hf, hg]
      _ = C (2 * ((2 * k + 1 : ℕ) : ℚ)) * P k - C (k : ℚ) * M k := by
            simp only [P, M, map_mul, map_ofNat]; ring
  have hMB : ∀ k, 1 ≤ k →
      C ((k + 1 : ℕ) : ℚ) * M (k + 1) - C ((k - 1 : ℕ) : ℚ) * v * M (k - 1) =
        C ((2 * k + 1 : ℕ) : ℚ) * P k - C (2 * ((2 * k - 1 : ℕ) : ℚ)) * v * P (k - 1) := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      have h1 := hM_rec 1 le_rfl
      have hS1 : S 1 = 2 * P 0 := by
        simp [S, P, f, g, cPoly_zero, cPoly_one]; ring
      rw [h1, hS1]
      simp only [Nat.sub_self, Nat.cast_zero, map_zero, zero_mul, sub_zero, Nat.cast_one, map_one,
        one_mul, map_mul, map_ofNat]
      norm_num; ring
    · have hk2 : 1 ≤ k - 1 := by omega
      have h1 := hM_rec k hk
      have h2 := hS_rec (k - 1) hk2
      rw [show k - 1 + 1 = k by omega, show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at h2
      calc C ((k + 1 : ℕ) : ℚ) * M (k + 1) - C ((k - 1 : ℕ) : ℚ) * v * M (k - 1)
          = C ((2 * k + 1 : ℕ) : ℚ) * P k - v * (C (k : ℚ) * S k) -
              C ((k - 1 : ℕ) : ℚ) * v * M (k - 1) := by rw [h1]; ring
        _ = C ((2 * k + 1 : ℕ) : ℚ) * P k -
              v * (C (2 * ((2 * k - 1 : ℕ) : ℚ)) * P (k - 1) - C ((k - 1 : ℕ) : ℚ) * M (k - 1)) -
              C ((k - 1 : ℕ) : ℚ) * v * M (k - 1) := by rw [h2]
        _ = C ((2 * k + 1 : ℕ) : ℚ) * P k -
              C (2 * ((2 * k - 1 : ℕ) : ℚ)) * v * P (k - 1) := by ring
  -- Strong induction proving P k = (CPoly k).comp v and (1 ≤ k → M k = (MPoly k).comp v)
  have hmain : ∀ k, P k = (CPoly k).comp v ∧ (1 ≤ k → M k = (MPoly k).comp v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · exact ⟨by simp [P, f, g, cPoly_zero, CPoly_zero], fun h => by omega⟩
      · refine ⟨by simp [P, f, g, cPoly_one, CPoly_one], fun _ => ?_⟩
        simp [M, f, g, cPoly_zero, cPoly_one, MPoly_one]
      · have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        have hP_step : P (k + 2) = (CPoly (k + 2)).comp v := by
          have hL := hP_rec (k + 1) (by omega)
          have hR := congrArg (fun p : Polynomial ℚ => p.comp v) (CPoly_rec_A (n := k + 1) (by omega))
          simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, Nat.add_sub_cancel] at hL hR
          rw [ih1.1, ih1.2 (by omega), ih0.1] at hL
          have heq : C (((k + 2 : ℕ) : ℚ) ^ 2) * P (k + 2) =
              C (((k + 2 : ℕ) : ℚ) ^ 2) * (CPoly (k + 2)).comp v := by
            rw [hL, ← hR]
          have hne : C (((k + 2 : ℕ) : ℚ) ^ 2) ≠ 0 := by
            rw [ne_eq, C_eq_zero]; positivity
          exact mul_left_cancel₀ hne heq
        have hM_step : M (k + 2) = (MPoly (k + 2)).comp v := by
          have hL := hMB (k + 1) (by omega)
          have hR := congrArg (fun p : Polynomial ℚ => p.comp v) (MPoly_rec_B (n := k + 1) (by omega))
          simp only [sub_comp, mul_comp, C_comp, X_comp] at hR
          have hMprev : C ((k : ℕ) : ℚ) * v * M k = C ((k : ℕ) : ℚ) * v * (MPoly k).comp v := by
            cases k with
            | zero => simp
            | succ k' => rw [ih0.2 (by omega)]
          simp only [Nat.add_sub_cancel] at hL hR
          rw [ih1.1, ih0.1, hMprev] at hL
          have heq : C ((k + 2 : ℕ) : ℚ) * M (k + 2) =
              C ((k + 2 : ℕ) : ℚ) * (MPoly (k + 2)).comp v := by
            linear_combination hL - hR
          have hne : C ((k + 2 : ℕ) : ℚ) ≠ 0 := by
            rw [ne_eq, C_eq_zero]; positivity
          exact mul_left_cancel₀ hne heq
        exact ⟨hP_step, fun _ => hM_step⟩
  exact (hmain n).1

/-! ### Part 2: Reduction of $c_h(X)$ and $C_h(4v)$ Modulo $p$ -/

/-- Exact mod-$p$ formula for $c_h(X)$ coefficients: for an odd prime $p = 2h + 1$ and $2j \le h$,
the rational coefficient `cCoeff h j` reduces to $\binom{h}{2j}\binom{2j}{j}(-2)^{h-2j}$ in $\mathbb{F}_p$. -/
lemma cCoeff_mod_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {j : ℕ} (hj : 2 * j ≤ p / 2) :
    let h := p / 2
    ((2 : ZMod p) ^ h * ((h - j).factorial : ZMod p) * (j.factorial : ZMod p) *
      ((h - 2 * j).factorial : ZMod p)) *
      ((h.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) * (-2 : ZMod p) ^ (h - 2 * j)) =
    (-1 : ZMod p) ^ j * ((2 * (h - j)).factorial : ZMod p) := by
  intro h
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  -- First prove the double-factorial congruence: for any m ≤ h,
  -- (2m)! * j! ≡ (-2)^m * 2^m * m! * (h! / (h-m)!) ... specifically:
  -- (2m)! = 2^m * m! * ∏_{r=0}^{m-1} (2r + 1), and 2r + 1 ≡ -2 * (h - r) (mod p)!
  have hdouble : ∀ m ≤ h,
      ((2 * m).factorial : ZMod p) =
        (-4 : ZMod p) ^ m * (m.factorial : ZMod p) *
          ∏ r ∈ Finset.range m, ((h - r : ℕ) : ZMod p) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ (2 * m + 1),
        Nat.factorial_succ (2 * m), Nat.factorial_succ m,
        Finset.prod_range_succ, pow_succ (-4 : ZMod p) m]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ih (by omega)]
      have h2m1 : ((2 * m + 1 : ℕ) : ZMod p) = -2 * ((h - m : ℕ) : ZMod p) := by
        have hnat : (2 * m + 1) + 2 * (h - m) = p := by omega
        have hq := congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hq
        rw [ZMod.natCast_self] at hq
        push_cast; linear_combination hq
      have h2m2 : ((2 * m + 1 + 1 : ℕ) : ZMod p) = 2 * ((m + 1 : ℕ) : ZMod p) := by
        push_cast; ring
      rw [h2m2, h2m1]
      ring
  have hprod_fac : (∏ r ∈ Finset.range (h - j), ((h - r : ℕ) : ZMod p)) * (j.factorial : ZMod p) =
      (h.factorial : ZMod p) := by
    have hnat : (∏ r ∈ Finset.range (h - j), (h - r)) * j.factorial = h.factorial := by
      have h1 : ∏ r ∈ Finset.range (h - j), (h - r) = h.descFactorial (h - j) := by
        rw [Nat.descFactorial_eq_prod_range]
      rw [h1, Nat.descFactorial_eq_div (by omega)]
      rw [show h - (h - j) = j by omega]
      exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
    simpa [Nat.cast_mul, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ZMod p) hnat
  have hch_prod : (h.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) *
      (j.factorial : ZMod p) * (j.factorial : ZMod p) * ((h - 2 * j).factorial : ZMod p) =
      (h.factorial : ZMod p) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ h by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h2
    have hnat : h.choose (2 * j) * (2 * j).choose j * j.factorial * j.factorial * (h - 2 * j).factorial =
        h.factorial := by
      calc h.choose (2 * j) * (2 * j).choose j * j.factorial * j.factorial * (h - 2 * j).factorial
          = h.choose (2 * j) * ((2 * j).choose j * j.factorial * j.factorial) * (h - 2 * j).factorial := by ring
        _ = h.choose (2 * j) * (2 * j).factorial * (h - 2 * j).factorial := by rw [h2]
        _ = h.factorial := h1
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
  have hpow : (-1 : ZMod p) ^ j * (-4 : ZMod p) ^ (h - j) =
      (2 : ZMod p) ^ h * (-2 : ZMod p) ^ (h - 2 * j) := by
    have h4 : (-4 : ZMod p) = (-1 : ZMod p) * (2 : ZMod p) ^ 2 := by ring
    have h2m : (-2 : ZMod p) = (-1 : ZMod p) * (2 : ZMod p) := by ring
    rw [h4, h2m, mul_pow, mul_pow, ← pow_mul]
    have hneg1 : (-1 : ZMod p) ^ j * (-1 : ZMod p) ^ (h - j) = (-1 : ZMod p) ^ (h - 2 * j) := by
      rw [← pow_add, show j + (h - j) = (h - 2 * j) + 2 * j by omega, pow_add, pow_mul]; norm_num
    have h2p : (2 : ZMod p) ^ (2 * (h - j)) = (2 : ZMod p) ^ h * (2 : ZMod p) ^ (h - 2 * j) := by
      rw [← pow_add, show h + (h - 2 * j) = 2 * (h - j) by omega]
    calc (-1 : ZMod p) ^ j * ((-1 : ZMod p) ^ (h - j) * (2 : ZMod p) ^ (2 * (h - j)))
        = ((-1 : ZMod p) ^ j * (-1 : ZMod p) ^ (h - j)) * (2 : ZMod p) ^ (2 * (h - j)) := by ring
      _ = (-1 : ZMod p) ^ (h - 2 * j) * ((2 : ZMod p) ^ h * (2 : ZMod p) ^ (h - 2 * j)) := by rw [hneg1, h2p]
      _ = _ := by ring
  have hfj_ne : (j.factorial : ZMod p) ≠ 0 := by
    have hu := (isUnit_factorial_zmod_sq hp (show j < p by omega)).map
      (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p))
    simpa only [map_natCast] using hu.ne_zero
  apply mul_right_cancel₀ hfj_ne
  rw [hdouble (h - j) (by omega)]
  calc ((2 : ZMod p) ^ h * ((h - j).factorial : ZMod p) * (j.factorial : ZMod p) *
          ((h - 2 * j).factorial : ZMod p)) *
          ((h.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) * (-2 : ZMod p) ^ (h - 2 * j)) *
          (j.factorial : ZMod p)
      = ((2 : ZMod p) ^ h * (-2 : ZMod p) ^ (h - 2 * j)) * ((h - j).factorial : ZMod p) *
          ((h.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) *
            (j.factorial : ZMod p) * (j.factorial : ZMod p) * ((h - 2 * j).factorial : ZMod p)) := by ring
    _ = ((-1 : ZMod p) ^ j * (-4 : ZMod p) ^ (h - j)) * ((h - j).factorial : ZMod p) *
          (h.factorial : ZMod p) := by rw [← hpow, hch_prod]
    _ = ((-1 : ZMod p) ^ j * (-4 : ZMod p) ^ (h - j)) * ((h - j).factorial : ZMod p) *
          ((∏ r ∈ Finset.range (h - j), ((h - r : ℕ) : ZMod p)) * (j.factorial : ZMod p)) := by
            rw [← hprod_fac]
    _ = (-1 : ZMod p) ^ j *
          ((-4 : ZMod p) ^ (h - j) * ((h - j).factorial : ZMod p) *
            ∏ r ∈ Finset.range (h - j), ((h - r : ℕ) : ZMod p)) * (j.factorial : ZMod p) := by ring

/-! ### Part 3: Universal Identity #1 ($F_1(u) + F_2(u) = 2 F_3(u)$ in $\mathbb{Z}/p^2\mathbb{Z}$) -/

/-- Kernel of `ZMod.castHom : ZMod (p ^ 2) →+* ZMod p` is the ideal `(p)`. -/
lemma zmod_castHom_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ZMod (p ^ 2)) :
    ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) x = 0 ↔
      ∃ c : ZMod (p ^ 2), x = (p : ZMod (p ^ 2)) * c := by
  constructor
  · intro h
    have hval : (x.val : ZMod p) = 0 := by
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p))
        (ZMod.natCast_zmod_val x)
      rw [map_natCast, h] at h1
      exact h1
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hval
    refine ⟨(k : ZMod (p ^ 2)), ?_⟩
    have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hk
    rw [ZMod.natCast_zmod_val, Nat.cast_mul] at hcast
    exact hcast
  · rintro ⟨c, rfl⟩
    simp

/-- Legendre symbol $\left(\frac{2}{p}\right)$ cast into `ZMod (p ^ 2)`. -/
def leg2 (p : ℕ) [Fact p.Prime] : ZMod (p ^ 2) := (legendreSym p 2 : ZMod (p ^ 2))

lemma leg2_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (leg2 p) ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hsq := legendreSym.sq_one (p := p) (a := 2) (by simpa using h2ne)
  have hcast := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hsq
  simpa [leg2] using hcast

lemma two_pow_h_sub_leg2_dvd {p : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2) :
    ∃ c : ZMod (p ^ 2), (2 : ZMod (p ^ 2)) ^ (p / 2) = leg2 p + (p : ZMod (p ^ 2)) * c := by
  have heuler := legendreSym.eq_pow p 2
  push_cast at heuler
  have hcast : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
      ((2 : ZMod (p ^ 2)) ^ (p / 2) - leg2 p) = 0 := by
    simp only [map_sub, map_pow, map_ofNat, leg2, map_intCast]
    rw [heuler, sub_self]
  obtain ⟨c, hc⟩ := (zmod_castHom_eq_zero_iff _).mp hcast
  refine ⟨c, ?_⟩
  linear_combination hc

/-- $m$-th coefficient of $F_1(u)$ in `ZMod (p ^ 2)`. -/
noncomputable def termF1 (p m : ℕ) : ZMod (p ^ 2) :=
  let h := p / 2
  let inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
  let inv4 : ZMod (p ^ 2) := inv2 ^ 2
  (-4 : ZMod (p ^ 2)) ^ h * ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 *
    (poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
     poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
     poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
     ((m.factorial : ZMod (p ^ 2)) *
      poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
      poch (1 - (p : ZMod (p ^ 2))) m)⁻¹)

/-- $m$-th coefficient of $S_h(u) = \sum_{m=0}^h \binom{2m}{m}^2 \binom{4m}{2m} 256^{-m} u^m$
in `ZMod (p ^ 2)`. -/
noncomputable def termS (p m : ℕ) : ZMod (p ^ 2) :=
  (((2 * m).choose m : ZMod (p ^ 2)) ^ 2 * ((4 * m).choose (2 * m) : ZMod (p ^ 2))) *
    ((256 : ZMod (p ^ 2))⁻¹) ^ m

/-- $m$-th coefficient of $F_2(u) = (-1)^h S_h(u)$ in `ZMod (p ^ 2)`. -/
noncomputable def termF2 (p m : ℕ) : ZMod (p ^ 2) :=
  (-1 : ZMod (p ^ 2)) ^ (p / 2) * termS p m

/-- $m$-th coefficient of $C_n(u) = 2^{-n} \sum_{m=0}^{\lfloor n/2 \rfloor}
\binom{2n-2m}{n-m}\binom{2n-2m}{2m}\binom{2m}{m} (u/16)^m$ in `ZMod (p ^ 2)`. -/
noncomputable def termCN (p n m : ℕ) : ZMod (p ^ 2) :=
  if 2 * m ≤ n then
    (((2 * n - 2 * m).choose (n - m) : ZMod (p ^ 2)) *
     ((2 * n - 2 * m).choose (2 * m) : ZMod (p ^ 2)) *
     ((2 * m).choose m : ZMod (p ^ 2))) *
      ((2 : ZMod (p ^ 2))⁻¹) ^ n * ((16 : ZMod (p ^ 2))⁻¹) ^ m
  else 0

/-- $m$-th coefficient of $F_3(u) = 4^h \left(\frac{2}{p}\right) C_h(u)$ in `ZMod (p ^ 2)`. -/
noncomputable def termF3 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ 2) :=
  (4 : ZMod (p ^ 2)) ^ (p / 2) * leg2 p * termCN p (p / 2) m

/-- Polynomial evaluations in `ZMod (p ^ 2)`. -/
noncomputable def polyF1 (p : ℕ) (u : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  ∑ m ∈ Finset.range (p / 2 + 1), termF1 p m * u ^ m

noncomputable def polyS (p : ℕ) (u : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  ∑ m ∈ Finset.range (p / 2 + 1), termS p m * u ^ m

noncomputable def polyF2 (p : ℕ) (u : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  ∑ m ∈ Finset.range (p / 2 + 1), termF2 p m * u ^ m

noncomputable def polyC (p n : ℕ) (u : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  ∑ m ∈ Finset.range (n / 2 + 1), termCN p n m * u ^ m

noncomputable def polyCDeriv (p n : ℕ) (u : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  ∑ m ∈ Finset.range (n / 2 + 1), (m : ZMod (p ^ 2)) * termCN p n m * u ^ m

noncomputable def polyF3 (p : ℕ) [Fact p.Prime] (u : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  ∑ m ∈ Finset.range (p / 2 + 1), termF3 p m * u ^ m

lemma polyF1_eval_neg_inv4 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    polyF1 p (-((2 : ZMod (p ^ 2))⁻¹ ^ 2)) =
      ∑ k ∈ Finset.range p, (a179524 k : ZMod (p ^ 2)) := by
  rw [sum_a179524_zmod_sq p hp hp2, polyF1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold termF1
  ring

lemma polyF3_eq {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) :
    polyF3 p u = (4 : ZMod (p ^ 2)) ^ (p / 2) * leg2 p * polyC p (p / 2) u := by
  unfold polyF3 polyC termF3
  rw [Finset.mul_sum]
  have hsub : Finset.range ((p / 2) / 2 + 1) ⊆ Finset.range (p / 2 + 1) := by
    intro m hm
    simp only [Finset.mem_range] at hm ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ => by ring
  · intro m hm hnot
    simp only [Finset.mem_range] at hm hnot
    simp [termCN, show ¬ (2 * m ≤ p / 2) by omega]

private lemma inv4_eq_sq_inv2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (4 : ZMod (p ^ 2))⁻¹ = (2 : ZMod (p ^ 2))⁻¹ ^ 2 := by
  have h2 := two_mul_inv_zmod_sq hp hp2
  have h4u : IsUnit (4 : ZMod (p ^ 2)) := by
    refine isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (p ^ 2))⁻¹ ^ 2, ?_⟩
    calc (4 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 2 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h2, one_pow]
  have h4inv := ZMod.mul_inv_of_unit (4 : ZMod (p ^ 2)) h4u
  apply h4u.mul_left_cancel
  rw [h4inv]
  symm
  calc (4 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 2 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 2 := by ring
    _ = 1 := by rw [h2, one_pow]

private lemma inv16_eq_pow4_inv2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (16 : ZMod (p ^ 2))⁻¹ = (2 : ZMod (p ^ 2))⁻¹ ^ 4 := by
  have h2 := two_mul_inv_zmod_sq hp hp2
  have h16u : IsUnit (16 : ZMod (p ^ 2)) := by
    refine isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (p ^ 2))⁻¹ ^ 4, ?_⟩
    calc (16 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 4 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 4 := by ring
      _ = 1 := by rw [h2, one_pow]
  apply h16u.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ h16u]
  symm
  calc (16 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 4 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 4 := by ring
    _ = 1 := by rw [h2, one_pow]

private lemma inv256_eq_pow8_inv2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (256 : ZMod (p ^ 2))⁻¹ = (2 : ZMod (p ^ 2))⁻¹ ^ 8 := by
  have h2 := two_mul_inv_zmod_sq hp hp2
  have h256u : IsUnit (256 : ZMod (p ^ 2)) := by
    refine isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (p ^ 2))⁻¹ ^ 8, ?_⟩
    calc (256 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 8 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 8 := by ring
      _ = 1 := by rw [h2, one_pow]
  apply h256u.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ h256u]
  symm
  calc (256 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 8 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 8 := by ring
    _ = 1 := by rw [h2, one_pow]

private lemma isUnit_256_zmod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsUnit (256 : ZMod (p ^ 2)) := by
  have h2 := two_mul_inv_zmod_sq hp hp2
  refine isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (p ^ 2))⁻¹ ^ 8, ?_⟩
  calc (256 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 8 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 8 := by ring
    _ = 1 := by rw [h2, one_pow]

/-- Exact hypergeometric step for `termF1` in `ZMod (p ^ 2)`. -/
lemma termF1_step {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : m + 1 ≤ p / 2) :
    termF1 p (m + 1) * (256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2 =
      termF1 p m *
        ((4 * (m : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 2 - 2 * (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 4 - 2 * (p : ZMod (p ^ 2)))) := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
  set inv4 : ZMod (p ^ 2) := inv2 ^ 2
  have h2inv := two_mul_inv_zmod_sq hp hp2
  have hp2z := p_sq_eq_zero_zmod_sq p
  have h4inv : (4 : ZMod (p ^ 2)) * inv4 = 1 := by
    calc (4 : ZMod (p ^ 2)) * inv2 ^ 2 = ((2 : ZMod (p ^ 2)) * inv2) ^ 2 := by ring
      _ = 1 := by rw [h2inv, one_pow]
  have hu_den_m : IsUnit ((m.factorial : ZMod (p ^ 2)) *
      poch (1 - (p : ZMod (p ^ 2)) * inv2) m * poch (1 - (p : ZMod (p ^ 2))) m) :=
    ((isUnit_factorial_zmod_sq hp (by omega)).mul
      (isUnit_poch_one_sub_half_p hp hp2 (by omega))).mul
      (isUnit_poch_one_sub_p hp hp2 (by omega))
  have hu_den_s : IsUnit (((m + 1).factorial : ZMod (p ^ 2)) *
      poch (1 - (p : ZMod (p ^ 2)) * inv2) (m + 1) * poch (1 - (p : ZMod (p ^ 2))) (m + 1)) :=
    ((isUnit_factorial_zmod_sq hp (by omega)).mul
      (isUnit_poch_one_sub_half_p hp hp2 hm)).mul
      (isUnit_poch_one_sub_p hp hp2 hm)
  have hden_rel :
      ((m + 1).factorial : ZMod (p ^ 2)) *
        poch (1 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
        poch (1 - (p : ZMod (p ^ 2))) (m + 1) =
      ((m.factorial : ZMod (p ^ 2)) *
        poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (1 - (p : ZMod (p ^ 2))) m) *
      (((m + 1 : ℕ) : ZMod (p ^ 2)) *
        (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) *
        (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2)))) := by
    rw [Nat.factorial_succ, Nat.cast_mul, poch_succ, poch_succ]; ring
  apply hu_den_s.mul_left_cancel
  unfold termF1
  have hinv_s := ZMod.mul_inv_of_unit _ hu_den_s
  have hinv_m := ZMod.mul_inv_of_unit _ hu_den_m
  -- Rewrite LHS using hinv_s and RHS using hden_rel + hinv_m
  have hsq : ((m + 1 : ℕ) : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2))) =
      (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) ^ 2 := by
    push_cast
    linear_combination -(inv2 ^ 2) * hp2z + ((m : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * h2inv
  have hf1 : (4 : ZMod (p ^ 2)) * (inv4 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) =
      4 * (m : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)) := by
    linear_combination h4inv - 2 * (p : ZMod (p ^ 2)) * h2inv
  have hf2 : (4 : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) =
      4 * (m : ZMod (p ^ 2)) + 2 - 2 * (p : ZMod (p ^ 2)) := by
    linear_combination 2 * h2inv - 2 * (p : ZMod (p ^ 2)) * h2inv
  have hf3 : (4 : ZMod (p ^ 2)) * (3 * inv4 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) =
      4 * (m : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2)) := by
    linear_combination 3 * h4inv - 2 * (p : ZMod (p ^ 2)) * h2inv
  have hf4 : (4 : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) =
      4 * (m : ZMod (p ^ 2)) + 4 - 2 * (p : ZMod (p ^ 2)) := by
    linear_combination -2 * (p : ZMod (p ^ 2)) * h2inv
  have hstep_den :
      ((m + 1 : ℕ) : ZMod (p ^ 2)) * (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) =
      (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) ^ 2 := by
    rw [← hsq]; push_cast; ring
  calc (((m + 1).factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
          poch (1 - (p : ZMod (p ^ 2))) (m + 1)) *
        ((-4 : ZMod (p ^ 2)) ^ (p / 2) * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 *
          (poch (inv4 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
           poch (inv2 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
           poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
           (((m + 1).factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
            poch (1 - (p : ZMod (p ^ 2))) (m + 1))⁻¹) *
          256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 * (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2)
      = (-4 : ZMod (p ^ 2)) ^ (p / 2) * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 *
        poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        ((((m + 1).factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
          poch (1 - (p : ZMod (p ^ 2))) (m + 1)) *
         (((m + 1).factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) (m + 1) *
          poch (1 - (p : ZMod (p ^ 2))) (m + 1))⁻¹) *
        (4 * (inv4 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) *
        (4 * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) *
        (4 * (3 * inv4 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) *
        (4 * (((m + 1 : ℕ) : ZMod (p ^ 2)) * (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)))) ^ 2) := by
          rw [poch_succ (inv4 - (p : ZMod (p ^ 2)) * inv2),
            poch_succ (inv2 - (p : ZMod (p ^ 2)) * inv2),
            poch_succ (3 * inv4 - (p : ZMod (p ^ 2)) * inv2)]; ring
    _ = (-4 : ZMod (p ^ 2)) ^ (p / 2) * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 *
        poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        (4 * (m : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) *
        (4 * (m : ZMod (p ^ 2)) + 2 - 2 * (p : ZMod (p ^ 2))) *
        (4 * (m : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2))) *
        (4 * (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) *
        (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) ^ 3 := by
          rw [hinv_s, mul_one, hf1, hf2, hf3, hstep_den]; ring
    _ = (-4 : ZMod (p ^ 2)) ^ (p / 2) * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 *
        poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        (((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (1 - (p : ZMod (p ^ 2))) m) *
         ((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (1 - (p : ZMod (p ^ 2))) m)⁻¹) *
        (((m + 1 : ℕ) : ZMod (p ^ 2)) *
          (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) *
          (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2)))) *
        ((4 * (m : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 2 - 2 * (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 4 - 2 * (p : ZMod (p ^ 2)))) := by
          rw [hinv_m, mul_one, hf4, show ((m + 1 : ℕ) : ZMod (p ^ 2)) *
            (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) *
            (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2))) =
            ((m + 1 : ℕ) : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2))) *
            (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) by ring, hsq]; ring
    _ = _ := by rw [hden_rel]; ring

/-- Exact hypergeometric step for `termS` (and hence `termF2`) in `ZMod (p ^ 2)`. -/
lemma termS_step {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    termS p (m + 1) * (256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4 =
      termS p m *
        ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
         (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4)) := by
  -- First prove the exact ℕ identity:
  -- C(2m+2, m+1)^2 * C(4m+4, 2m+2) * (m+1)^4 = C(2m, m)^2 * C(4m, 2m) * (4m+1)(4m+2)(4m+3)(4m+4)
  have hnat : ((2 * (m + 1)).choose (m + 1)) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1))) * (m + 1) ^ 4 =
      ((2 * m).choose m) ^ 2 * ((4 * m).choose (2 * m)) *
        ((4 * m + 1) * (4 * m + 2) * (4 * m + 3) * (4 * m + 4)) := by
    have h1 : (2 * (m + 1)).choose (m + 1) * (m + 1) = (2 * m).choose m * (2 * (2 * m + 1)) := by
      have ha := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
      have hb := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega,
          show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ (2 * m + 1),
          Nat.factorial_succ (2 * m), Nat.factorial_succ m] at ha
      rw [show 2 * m - m = m by omega] at hb
      have hc : (2 * (m + 1)).choose (m + 1) * (m + 1) * ((m + 1) * m.factorial * m.factorial) =
          (2 * m).choose m * (2 * (2 * m + 1)) * ((m + 1) * m.factorial * m.factorial) := by
        calc _ = ((2 * m + 2).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial)) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by omega]; ring
          _ = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := ha
          _ = (2 * m + 2) * ((2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial)) := by rw [hb]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hc
    -- Direct factorial verification over ℕ:
    have ha := Nat.choose_mul_factorial_mul_factorial (show 2 * (m + 1) ≤ 4 * (m + 1) by omega)
    have hb := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 4 * m by omega)
    rw [show 4 * (m + 1) - 2 * (m + 1) = 2 * (m + 1) by omega,
        show 4 * (m + 1) = 4 * m + 4 by omega,
        Nat.factorial_succ (4 * m + 3), Nat.factorial_succ (4 * m + 2),
        Nat.factorial_succ (4 * m + 1), Nat.factorial_succ (4 * m),
        show 2 * (m + 1) = 2 * m + 2 by omega,
        Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)] at ha
    rw [show 4 * m - 2 * m = 2 * m by omega] at hb
    have h2' : (4 * (m + 1)).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1)) ^ 2 =
        (4 * m).choose (2 * m) * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) := by
      have hc : (4 * (m + 1)).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1)) ^ 2 *
            ((2 * m).factorial * (2 * m).factorial) =
          (4 * m).choose (2 * m) * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) *
            ((2 * m).factorial * (2 * m).factorial) := by
        calc _ = (4 * m + 4).choose (2 * m + 2) * ((2 * m + 2) * ((2 * m + 1) * (2 * m).factorial)) *
              ((2 * m + 2) * ((2 * m + 1) * (2 * m).factorial)) := by
                rw [show 4 * (m + 1) = 4 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]; ring
          _ = (4 * m + 4) * ((4 * m + 3) * ((4 * m + 2) * ((4 * m + 1) * (4 * m).factorial))) := ha
          _ = (4 * m + 4) * ((4 * m + 3) * ((4 * m + 2) * ((4 * m + 1) *
              ((4 * m).choose (2 * m) * (2 * m).factorial * (2 * m).factorial)))) := by rw [hb]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hc
    have hmul : ((2 * (m + 1)).choose (m + 1)) ^ 2 * ((4 * (m + 1)).choose (2 * (m + 1))) * (m + 1) ^ 4 *
          ((2 * m + 2) * (2 * m + 1)) ^ 2 =
        ((2 * m).choose m) ^ 2 * ((4 * m).choose (2 * m)) *
          ((4 * m + 1) * (4 * m + 2) * (4 * m + 3) * (4 * m + 4)) *
          ((2 * m + 2) * (2 * m + 1)) ^ 2 := by
      calc _ = ((2 * (m + 1)).choose (m + 1) * (m + 1)) ^ 2 *
            ((4 * (m + 1)).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1)) ^ 2) * (m + 1) ^ 2 := by ring
        _ = ((2 * m).choose m * (2 * (2 * m + 1))) ^ 2 *
            ((4 * m).choose (2 * m) * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))) *
            (m + 1) ^ 2 := by rw [h1, h2']
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
  push_cast at hcast
  have h256inv := ZMod.mul_inv_of_unit _ (isUnit_256_zmod_sq hp hp2)
  unfold termS
  rw [pow_succ ((256 : ZMod (p ^ 2))⁻¹) m]
  calc (((2 * (m + 1)).choose (m + 1) : ZMod (p ^ 2)) ^ 2 *
          ((4 * (m + 1)).choose (2 * (m + 1)) : ZMod (p ^ 2))) *
          (((256 : ZMod (p ^ 2))⁻¹) ^ m * (256 : ZMod (p ^ 2))⁻¹) *
          256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4
      = (((2 * (m + 1)).choose (m + 1) : ZMod (p ^ 2)) ^ 2 *
          ((4 * (m + 1)).choose (2 * (m + 1)) : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2)) + 1) ^ 4) *
        ((256 : ZMod (p ^ 2)) * (256 : ZMod (p ^ 2))⁻¹) * ((256 : ZMod (p ^ 2))⁻¹) ^ m := by
          push_cast; ring
    _ = (((2 * m).choose m : ZMod (p ^ 2)) ^ 2 * ((4 * m).choose (2 * m) : ZMod (p ^ 2)) *
          ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
           (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4))) *
        1 * ((256 : ZMod (p ^ 2))⁻¹) ^ m := by rw [hcast, h256inv]
    _ = _ := by ring

lemma termF2_step {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    termF2 p (m + 1) * (256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4 =
      termF2 p m *
        ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
         (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4)) := by
  unfold termF2
  have h := termS_step (m := m) hp hp2
  linear_combination (-1 : ZMod (p ^ 2)) ^ (p / 2) * h

/-- General exact hypergeometric step for `termCN p n` in `ZMod (p ^ 2)` (holds for ALL $n, m$
with $m + 1 \le n$, including across the boundary $2m \le n < 2(m+1)$!). -/
lemma termCN_step {p n m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmn : m + 1 ≤ n) :
    termCN p n (m + 1) * (64 : ZMod (p ^ 2)) * ((2 * n - 2 * m - 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
        ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 =
      termCN p n m *
        (((2 * n - 4 * m : ℕ) : ZMod (p ^ 2)) * ((2 * n - 4 * m - 1 : ℕ) : ZMod (p ^ 2)) *
         ((2 * n - 4 * m - 2 : ℕ) : ZMod (p ^ 2)) * ((2 * n - 4 * m - 3 : ℕ) : ZMod (p ^ 2))) := by
  by_cases hle1 : 2 * (m + 1) ≤ n
  · have hle0 : 2 * m ≤ n := by omega
    -- Exact ℕ identity:
    -- C(2n-2m-2, n-m-1) C(2n-2m-2, 2m+2) C(2m+2, m+1) * 4 * (2n-2m-1)^2 * (m+1)^2 =
    -- C(2n-2m, n-m) C(2n-2m, 2m) C(2m, m) * (2n-4m)(2n-4m-1)(2n-4m-2)(2n-4m-3)
    have hnat :
        ((2 * n - 2 * (m + 1)).choose (n - (m + 1)) * (2 * n - 2 * (m + 1)).choose (2 * (m + 1)) *
          (2 * (m + 1)).choose (m + 1)) * 4 * (2 * n - 2 * m - 1) ^ 2 * (m + 1) ^ 2 =
        ((2 * n - 2 * m).choose (n - m) * (2 * n - 2 * m).choose (2 * m) * (2 * m).choose m) *
          ((2 * n - 4 * m) * (2 * n - 4 * m - 1) * (2 * n - 4 * m - 2) * (2 * n - 4 * m - 3)) := by
      -- Prove in ℚ via CCoeff_eq_factorial!
      have hq :
          (((2 * n - 2 * (m + 1)).choose (n - (m + 1)) : ℚ) *
           ((2 * n - 2 * (m + 1)).choose (2 * (m + 1)) : ℚ) *
           ((2 * (m + 1)).choose (m + 1) : ℚ)) * 4 * ((2 * n - 2 * m - 1 : ℕ) : ℚ) ^ 2 *
           ((m + 1 : ℕ) : ℚ) ^ 2 =
          (((2 * n - 2 * m).choose (n - m) : ℚ) * ((2 * n - 2 * m).choose (2 * m) : ℚ) *
           ((2 * m).choose m : ℚ)) *
           (((2 * n - 4 * m : ℕ) : ℚ) * ((2 * n - 4 * m - 1 : ℕ) : ℚ) *
            ((2 * n - 4 * m - 2 : ℕ) : ℚ) * ((2 * n - 4 * m - 3 : ℕ) : ℚ)) := by
        have hC0 := CCoeff_eq_factorial hle0
        have hC1 := CCoeff_eq_factorial hle1
        simp only [CCoeff, hle0, hle1, ↓reduceIte] at hC0 hC1
        have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        have h4p : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        have h4p1 : (4 : ℚ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
        have hL0 : ((2 * n - 2 * m).choose (n - m) : ℚ) * ((2 * n - 2 * m).choose (2 * m) : ℚ) *
            ((2 * m).choose m : ℚ) =
            ((2 * n - 2 * m).factorial : ℚ) ^ 2 /
              (((n - m).factorial : ℚ) ^ 2 * (m.factorial : ℚ) ^ 2 * ((2 * n - 4 * m).factorial : ℚ)) := by
          have := congrArg (· * ((2 : ℚ) ^ n * (4 : ℚ) ^ m)) hC0
          field_simp at this ⊢; linarith
        have hL1 : ((2 * n - 2 * (m + 1)).choose (n - (m + 1)) : ℚ) *
            ((2 * n - 2 * (m + 1)).choose (2 * (m + 1)) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) =
            ((2 * n - 2 * (m + 1)).factorial : ℚ) ^ 2 /
              (((n - (m + 1)).factorial : ℚ) ^ 2 * ((m + 1).factorial : ℚ) ^ 2 *
                ((2 * n - 4 * (m + 1)).factorial : ℚ)) := by
          have := congrArg (· * ((2 : ℚ) ^ n * (4 : ℚ) ^ (m + 1))) hC1
          field_simp at this ⊢; linarith
        rw [hL0, hL1]
        have he1 : 2 * n - 2 * m = (2 * n - 2 * (m + 1)) + 2 := by omega
        have he2 : n - m = (n - (m + 1)) + 1 := by omega
        have he3 : 2 * n - 4 * m = (2 * n - 4 * (m + 1)) + 4 := by omega
        have hc1 : 2 * n - 2 * m - 1 = (2 * n - 2 * (m + 1)) + 1 := by omega
        have hc2 : 2 * n - 2 * (m + 1) + 2 = 2 * (n - (m + 1) + 1) := by omega
        have hc4 : 2 * n - 4 * m - 1 = (2 * n - 4 * (m + 1)) + 3 := by omega
        have hc5 : 2 * n - 4 * m - 2 = (2 * n - 4 * (m + 1)) + 2 := by omega
        have hc6 : 2 * n - 4 * m - 3 = (2 * n - 4 * (m + 1)) + 1 := by omega
        rw [hc1, hc4, hc5, hc6, he1, he2, he3,
          Nat.factorial_succ ((2 * n - 2 * (m + 1)) + 1), Nat.factorial_succ (2 * n - 2 * (m + 1)),
          Nat.factorial_succ (n - (m + 1)), Nat.factorial_succ m,
          Nat.factorial_succ ((2 * n - 4 * (m + 1)) + 3),
          Nat.factorial_succ ((2 * n - 4 * (m + 1)) + 2),
          Nat.factorial_succ ((2 * n - 4 * (m + 1)) + 1),
          Nat.factorial_succ (2 * n - 4 * (m + 1))]
        have hf1 : ((n - (m + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((2 * n - 4 * (m + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne1 : ((n - (m + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne3 : ((2 * n - 4 * (m + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne4 : ((2 * n - 4 * (m + 1) + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne5 : ((2 * n - 4 * (m + 1) + 3 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne6 : ((2 * n - 4 * (m + 1) + 4 : ℕ) : ℚ) ≠ 0 := by positivity
        have hc2q : ((2 * n - 2 * (m + 1) : ℕ) : ℚ) + 1 + 1 = 2 * (((n - (m + 1) : ℕ) : ℚ) + 1) := by
          have : (2 * n - 2 * (m + 1)) + 2 = 2 * (n - (m + 1) + 1) := hc2
          have := congrArg (Nat.cast : ℕ → ℚ) this; push_cast at this; linarith
        push_cast at *
        rw [hc2q]
        field_simp
        ring
      exact_mod_cast hq
    have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    have h16inv : (16 : ZMod (p ^ 2)) * (16 : ZMod (p ^ 2))⁻¹ = 1 := by
      rw [inv16_eq_pow4_inv2 hp hp2]
      calc (16 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 4 = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ 4 := by ring
        _ = 1 := by rw [two_mul_inv_zmod_sq hp hp2, one_pow]
    simp only [termCN, hle0, hle1, ↓reduceIte, pow_succ ((16 : ZMod (p ^ 2))⁻¹) m]
    calc (((2 * n - 2 * (m + 1)).choose (n - (m + 1)) : ZMod (p ^ 2)) *
            ((2 * n - 2 * (m + 1)).choose (2 * (m + 1)) : ZMod (p ^ 2)) *
            ((2 * (m + 1)).choose (m + 1) : ZMod (p ^ 2))) *
            ((2 : ZMod (p ^ 2))⁻¹) ^ n * (((16 : ZMod (p ^ 2))⁻¹) ^ m * (16 : ZMod (p ^ 2))⁻¹) *
            64 * ((2 * n - 2 * m - 1 : ℕ) : ZMod (p ^ 2)) ^ 2 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2
        = ((((2 * n - 2 * (m + 1)).choose (n - (m + 1)) : ZMod (p ^ 2)) *
            ((2 * n - 2 * (m + 1)).choose (2 * (m + 1)) : ZMod (p ^ 2)) *
            ((2 * (m + 1)).choose (m + 1) : ZMod (p ^ 2))) * 4 *
            ((2 * n - 2 * m - 1 : ℕ) : ZMod (p ^ 2)) ^ 2 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2) *
          ((16 : ZMod (p ^ 2)) * (16 : ZMod (p ^ 2))⁻¹) *
          ((2 : ZMod (p ^ 2))⁻¹) ^ n * ((16 : ZMod (p ^ 2))⁻¹) ^ m := by ring
      _ = _ := by rw [hcast, h16inv]; ring
  · -- Either 2*m > n (both 0) or 2*m ≤ n < 2*(m+1) (so 2n - 4m ∈ {0, 1, 2, 3}, product is 0!)
    simp only [termCN, hle1, ↓reduceIte, zero_mul]
    by_cases hle0 : 2 * m ≤ n
    · simp only [hle0, ↓reduceIte]
      have hsmall : 2 * n - 4 * m ≤ 3 := by omega
      have hzero : ((2 * n - 4 * m : ℕ) : ZMod (p ^ 2)) *
          ((2 * n - 4 * m - 1 : ℕ) : ZMod (p ^ 2)) *
          ((2 * n - 4 * m - 2 : ℕ) : ZMod (p ^ 2)) *
          ((2 * n - 4 * m - 3 : ℕ) : ZMod (p ^ 2)) = 0 := by
        interval_cases (2 * n - 4 * m) <;> simp
      rw [hzero, mul_zero]
    · simp [hle0]

/-- Exact hypergeometric step for `termF3` in `ZMod (p ^ 2)`. -/
lemma termF3_step {p m : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : p ≠ 2) (hm : m + 1 ≤ p / 2) :
    termF3 p (m + 1) * (256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 3 *
        (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) =
      termF3 p m *
        ((4 * (m : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 3 - (p : ZMod (p ^ 2))) *
         (4 * (m : ZMod (p ^ 2)) + 4 - (p : ZMod (p ^ 2)))) := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  have hp2z := p_sq_eq_zero_zmod_sq p
  have hstep := termCN_step (n := p / 2) (m := m) hp hp2 hm
  unfold termF3
  have hsq : ((2 * (p / 2) - 2 * m - 1 : ℕ) : ZMod (p ^ 2)) ^ 2 =
      4 * ((m + 1 : ℕ) : ZMod (p ^ 2)) * (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) := by
    have hnat : (2 * (p / 2) - 2 * m - 1) + 2 * (m + 1) = p := by omega
    have hq := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
    push_cast at hq
    have hlin : ((2 * (p / 2) - 2 * m - 1 : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) - 2 * ((m + 1 : ℕ) : ZMod (p ^ 2)) := by
      push_cast; linear_combination hq
    rw [hlin]
    linear_combination hp2z
  by_cases hle1 : 2 * (m + 1) ≤ p / 2
  · have ha : ((2 * (p / 2) - 4 * m : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (4 * (m : ZMod (p ^ 2)) + 1) := by
      have : (2 * (p / 2) - 4 * m) + (4 * m + 1) = p := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) this; push_cast at h; linear_combination h
    have hb : ((2 * (p / 2) - 4 * m - 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (4 * (m : ZMod (p ^ 2)) + 2) := by
      have : (2 * (p / 2) - 4 * m - 1) + (4 * m + 2) = p := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) this; push_cast at h; linear_combination h
    have hc : ((2 * (p / 2) - 4 * m - 2 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (4 * (m : ZMod (p ^ 2)) + 3) := by
      have : (2 * (p / 2) - 4 * m - 2) + (4 * m + 3) = p := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) this; push_cast at h; linear_combination h
    have hd : ((2 * (p / 2) - 4 * m - 3 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (4 * (m : ZMod (p ^ 2)) + 4) := by
      have : (2 * (p / 2) - 4 * m - 3) + (4 * m + 4) = p := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) this; push_cast at h; linear_combination h
    rw [hsq, ha, hb, hc, hd] at hstep
    linear_combination (4 : ZMod (p ^ 2)) ^ (p / 2) * leg2 p * hstep
  · -- 2 * (m + 1) > p / 2: LHS = 0!
    simp only [termCN, hle1, ↓reduceIte, mul_zero, zero_mul]
    by_cases hle0 : 2 * m ≤ p / 2
    · -- Crossing step: 4m + 1 ≤ p ≤ 4m + 4, so one of the 4 factors on RHS is 0!
      have hrange : 4 * m + 1 ≤ p ∧ p ≤ 4 * m + 4 := by omega
      have hzero : (4 * (m : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) *
          (4 * (m : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) *
          (4 * (m : ZMod (p ^ 2)) + 3 - (p : ZMod (p ^ 2))) *
          (4 * (m : ZMod (p ^ 2)) + 4 - (p : ZMod (p ^ 2))) = 0 := by
        have hcases : p = 4 * m + 1 ∨ p = 4 * m + 2 ∨ p = 4 * m + 3 ∨ p = 4 * m + 4 := by omega
        rcases hcases with h | h | h | h <;> (rw [h]; push_cast; ring)
      rw [hzero, mul_zero]
    · simp [hle0]

/-- Mod-$p$ congruence $\binom{p-1}{k} \equiv (-1)^k \pmod p$ for $k < p$. -/
lemma choose_p_sub_one_mod_p {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : ((p - 1).choose k : ZMod p) * (k.factorial : ZMod p) =
      (-1 : ZMod p) ^ k * (k.factorial : ZMod p) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (p - 1) k
    have hq := congrArg (Nat.cast : ℕ → ZMod p) hd
    rw [Nat.cast_mul, mul_comm, Nat.descFactorial_eq_prod_range, Nat.cast_prod] at hq
    rw [← hq]
    have hfac : (k.factorial : ZMod p) = ∏ i ∈ Finset.range k, ((i + 1 : ℕ) : ZMod p) := by
      have hfn : ∀ n : ℕ, n.factorial = ∏ i ∈ Finset.range n, (i + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [Nat.factorial_succ, Finset.prod_range_succ, ihn, mul_comm]
      rw [hfn k, Nat.cast_prod]
    rw [hfac, show (-1 : ZMod p) ^ k = ∏ _i ∈ Finset.range k, (-1 : ZMod p) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hnat : (p - 1 - i) + (i + 1) = p := by omega
    have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
    push_cast at h
    rw [ZMod.natCast_self] at h
    push_cast
    linear_combination h
  have hne : (k.factorial : ZMod p) ≠ 0 := by
    have hu := (isUnit_factorial_zmod_sq hp hk).map
      (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p))
    simpa only [map_natCast] using hu.ne_zero
  exact mul_right_cancel₀ hne hmul

/-- **Universal Identity #1 (term-by-term):**
For every odd prime $p$ and every $m \le h = (p-1)/2$:
1. `termF3 p m ^ 2 = termF1 p m * termF2 p m` in `ZMod (p ^ 2)`,
2. `termF1 p m + termF2 p m = 2 * termF3 p m` in `ZMod (p ^ 2)`,
3. for $2m \le h$, `termF1 p m - termF2 p m` is divisible by $p$,
   and for $h < 2m \le 2h$, `termF2 p m` is divisible by $p$ and `termF1 p m = -termF2 p m`. -/
theorem termF1_add_termF2_eq_two_termF3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ m ≤ p / 2,
      termF3 p m ^ 2 = termF1 p m * termF2 p m ∧
      termF1 p m + termF2 p m = 2 * termF3 p m ∧
      (2 * m ≤ p / 2 → ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
        (termF3 p m - termF2 p m) = 0 ∧ IsUnit (termF2 p m)) ∧
      (p / 2 < 2 * m → ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
        (termF2 p m) = 0) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  have hp2z := p_sq_eq_zero_zmod_sq p
  have h2inv := two_mul_inv_zmod_sq hp hp2
  set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  intro m hm
  induction m with
  | zero =>
    have ht1 : termF1 p 0 = (-4 : ZMod (p ^ 2)) ^ (p / 2) * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 := by
      simp [termF1, poch]
    have ht2 : termF2 p 0 = (-1 : ZMod (p ^ 2)) ^ (p / 2) := by
      simp [termF2, termS]
    have ht3 : termF3 p 0 = (2 : ZMod (p ^ 2)) ^ (p / 2) * leg2 p * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) := by
      simp only [termF3, termCN, Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, show 2 * (p / 2) = p - 1 by omega]
      have h42 : (4 : ZMod (p ^ 2)) ^ (p / 2) * ((2 : ZMod (p ^ 2))⁻¹) ^ (p / 2) =
          (2 : ZMod (p ^ 2)) ^ (p / 2) := by
        rw [← mul_pow, show (4 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ =
          2 * ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) by ring, h2inv, mul_one]
      calc (4 : ZMod (p ^ 2)) ^ (p / 2) * leg2 p *
            (((p - 1).choose (p / 2) : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2))⁻¹) ^ (p / 2))
          = ((4 : ZMod (p ^ 2)) ^ (p / 2) * ((2 : ZMod (p ^ 2))⁻¹) ^ (p / 2)) * leg2 p *
            ((p - 1).choose (p / 2) : ZMod (p ^ 2)) := by ring
        _ = _ := by rw [h42]
    have hsq : termF3 p 0 ^ 2 = termF1 p 0 * termF2 p 0 := by
      rw [ht1, ht2, ht3]
      calc ((2 : ZMod (p ^ 2)) ^ (p / 2) * leg2 p * ((p - 1).choose (p / 2) : ZMod (p ^ 2))) ^ 2
          = ((2 : ZMod (p ^ 2)) ^ 2) ^ (p / 2) * (leg2 p) ^ 2 *
              ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 := by rw [← pow_mul, mul_comm 2]; ring
        _ = (4 : ZMod (p ^ 2)) ^ (p / 2) * 1 * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 := by
              rw [leg2_sq hp2]; norm_num
        _ = ((-4 : ZMod (p ^ 2)) ^ (p / 2) * ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2) *
              (-1 : ZMod (p ^ 2)) ^ (p / 2) := by
              rw [show (-4 : ZMod (p ^ 2)) = (-1 : ZMod (p ^ 2)) * 4 by ring, mul_pow]
              have hneg : ((-1 : ZMod (p ^ 2)) ^ (p / 2)) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm]; norm_num
              linear_combination -(4 : ZMod (p ^ 2)) ^ (p / 2) *
                ((p - 1).choose (p / 2) : ZMod (p ^ 2)) ^ 2 * hneg
    have hmodp : π (termF3 p 0 - termF2 p 0) = 0 := by
      obtain ⟨c, hc⟩ := two_pow_h_sub_leg2_dvd (p := p) hp2
      have hleg2p : π (leg2 p) ^ 2 = 1 := by
        rw [← map_pow, leg2_sq hp2, map_one]
      have h2p : π ((2 : ZMod (p ^ 2)) ^ (p / 2)) = π (leg2 p) := by
        rw [hc, map_add, map_mul]
        have : π (p : ZMod (p ^ 2)) = 0 := by simp [π]
        rw [this, zero_mul, add_zero]
      rw [ht3, ht2, map_sub, map_mul, map_mul, h2p, map_natCast,
        choose_p_sub_one_mod_p hp (by omega), map_pow, map_neg, map_one]
      linear_combination (-1 : ZMod p) ^ (p / 2) * hleg2p
    have hu2 : IsUnit (termF2 p 0) := by
      rw [ht2]; exact (isUnit_one.neg).pow (p / 2)
    have hlin : termF1 p 0 + termF2 p 0 = 2 * termF3 p 0 := by
      obtain ⟨d, hd⟩ := (zmod_castHom_eq_zero_iff _).mp hmodp
      have hdiff_sq : (termF3 p 0 - termF2 p 0) ^ 2 = 0 := by
        rw [hd, mul_pow, hp2z, zero_mul]
      apply hu2.mul_left_cancel
      linear_combination hdiff_sq - hsq
    refine ⟨hsq, hlin, fun _ => ⟨hmodp, hu2⟩, fun h => by omega⟩
  | succ m ih =>
    obtain ⟨ih_sq, ih_lin, ih_le, ih_gt⟩ := ih (by omega)
    have hs1 := termF1_step (m := m) hp hp2 hm
    have hs2 := termF2_step (m := m) hp hp2
    have hs3 := termF3_step (m := m) hp hp2 hm
    have hu256 := isUnit_256_zmod_sq hp hp2
    have hum1 : IsUnit (((m + 1 : ℕ) : ZMod (p ^ 2))) := isUnit_natCast_zmod_sq hp (by omega) (by omega)
    have hum1p : IsUnit (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) := by
      have := isUnit_add_p_mul_zmod_sq (b := -1) hum1
      convert this using 1; ring
    have hu_den1 : IsUnit ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) :=
      (hu256.mul (hum1.pow 2)).mul (hum1p.pow 2)
    have hu_den2 : IsUnit ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4) :=
      hu256.mul (hum1.pow 4)
    have hu_den3 : IsUnit ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 3 *
        (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)))) :=
      (hu256.mul (hum1.pow 3)).mul hum1p
    -- 1. Prove termF3 (m+1)^2 = termF1 (m+1) * termF2 (m+1) directly by squaring hs3 vs hs1 * hs2!
    have hsq : termF3 p (m + 1) ^ 2 = termF1 p (m + 1) * termF2 p (m + 1) := by
      apply (hu_den3.pow 2).mul_right_cancel
      have hfac : ∀ j : ZMod (p ^ 2),
          (4 * (m : ZMod (p ^ 2)) + j - (p : ZMod (p ^ 2))) ^ 2 =
          (4 * (m : ZMod (p ^ 2)) + j - 2 * (p : ZMod (p ^ 2))) * (4 * (m : ZMod (p ^ 2)) + j) := by
        intro j; linear_combination hp2z
      calc termF3 p (m + 1) ^ 2 * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 3 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)))) ^ 2
          = (termF3 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 3 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)))) ^ 2 := by ring
        _ = (termF3 p m *
              ((4 * (m : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 3 - (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 4 - (p : ZMod (p ^ 2))))) ^ 2 := by rw [hs3]
        _ = termF3 p m ^ 2 *
              ((4 * (m : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) ^ 2 *
               (4 * (m : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) ^ 2 *
               (4 * (m : ZMod (p ^ 2)) + 3 - (p : ZMod (p ^ 2))) ^ 2 *
               (4 * (m : ZMod (p ^ 2)) + 4 - (p : ZMod (p ^ 2))) ^ 2) := by ring
        _ = (termF1 p m *
              ((4 * (m : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 2 - 2 * (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 4 - 2 * (p : ZMod (p ^ 2))))) *
            (termF2 p m *
              ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
               (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4))) := by
              rw [ih_sq, hfac 1, hfac 2, hfac 3, hfac 4]; ring
        _ = (termF1 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) *
            (termF2 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4) := by rw [← hs1, ← hs2]
        _ = termF1 p (m + 1) * termF2 p (m + 1) *
              ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 3 *
                (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)))) ^ 2 := by ring
    -- Case split on whether 2*(m+1) ≤ p/2 or p/2 < 2*(m+1)
    by_cases hle : 2 * (m + 1) ≤ p / 2
    · obtain ⟨hmod_m, hu2_m⟩ := ih_le (by omega)
      -- All 4 factors 4m+1..4m+4 are < p, hence units!
      have huf : IsUnit ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
          (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4)) := by
        have h1 : IsUnit (((4 * m + 1 : ℕ) : ZMod (p ^ 2))) := isUnit_natCast_zmod_sq hp (by omega) (by omega)
        have h2 : IsUnit (((4 * m + 2 : ℕ) : ZMod (p ^ 2))) := isUnit_natCast_zmod_sq hp (by omega) (by omega)
        have h3 : IsUnit (((4 * m + 3 : ℕ) : ZMod (p ^ 2))) := isUnit_natCast_zmod_sq hp (by omega) (by omega)
        have h4 : IsUnit (((4 * m + 4 : ℕ) : ZMod (p ^ 2))) := isUnit_natCast_zmod_sq hp (by omega) (by omega)
        push_cast at h1 h2 h3 h4
        exact ((h1.mul h2).mul h3).mul h4
      have hu2_s : IsUnit (termF2 p (m + 1)) := by
        have hmul : IsUnit (termF2 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4)) := by
          rw [show termF2 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4) =
            termF2 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4 by ring, hs2]
          exact hu2_m.mul huf
        exact isUnit_of_mul_isUnit_left hmul
      have hmod_s : π (termF3 p (m + 1) - termF2 p (m + 1)) = 0 := by
        have hp0 : π (p : ZMod (p ^ 2)) = 0 := by simp [π]
        have hπ3 := congrArg π hs3
        have hπ2 := congrArg π hs2
        simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_one, map_ofNat, hp0, sub_zero] at hπ3 hπ2
        have hden_ne : (256 : ZMod p) * ((m + 1 : ℕ) : ZMod p) ^ 4 ≠ 0 := by
          have := hu_den2.map π
          simp only [map_mul, map_pow, map_natCast, map_ofNat] at this
          exact this.ne_zero
        have heq_m : π (termF3 p m) = π (termF2 p m) := sub_eq_zero.mp (by simpa [map_sub] using hmod_m)
        have hdiff : (π (termF3 p (m + 1)) - π (termF2 p (m + 1))) *
            ((256 : ZMod p) * ((m + 1 : ℕ) : ZMod p) ^ 4) = 0 := by
          have h3' : π (termF3 p (m + 1)) * ((256 : ZMod p) * ((m + 1 : ℕ) : ZMod p) ^ 4) =
              π (termF3 p m) * ((4 * (m : ZMod p) + 1) * (4 * (m : ZMod p) + 2) *
                (4 * (m : ZMod p) + 3) * (4 * (m : ZMod p) + 4)) := by
            linear_combination hπ3
          have h2' : π (termF2 p (m + 1)) * ((256 : ZMod p) * ((m + 1 : ℕ) : ZMod p) ^ 4) =
              π (termF2 p m) * ((4 * (m : ZMod p) + 1) * (4 * (m : ZMod p) + 2) *
                (4 * (m : ZMod p) + 3) * (4 * (m : ZMod p) + 4)) := by
            linear_combination hπ2
          linear_combination h3' - h2' + heq_m * ((4 * (m : ZMod p) + 1) * (4 * (m : ZMod p) + 2) *
            (4 * (m : ZMod p) + 3) * (4 * (m : ZMod p) + 4))
        rw [map_sub]
        exact (mul_eq_zero.mp hdiff).resolve_right hden_ne
      have hlin : termF1 p (m + 1) + termF2 p (m + 1) = 2 * termF3 p (m + 1) := by
        obtain ⟨d, hd⟩ := (zmod_castHom_eq_zero_iff _).mp hmod_s
        have hdiff_sq : (termF3 p (m + 1) - termF2 p (m + 1)) ^ 2 = 0 := by
          rw [hd, mul_pow, hp2z, zero_mul]
        apply hu2_s.mul_left_cancel
        linear_combination hdiff_sq - hsq
      exact ⟨hsq, hlin, fun _ => ⟨hmod_s, hu2_s⟩, fun h => by omega⟩
    · -- Tail case: p / 2 < 2 * (m + 1), so termF3 (m + 1) = 0!
      have ht3_zero : termF3 p (m + 1) = 0 := by simp [termF3, termCN, hle]
      -- Subcase A: crossing step 2*m ≤ p/2; Subcase B: already in tail 2*m > p/2!
      by_cases hcross : 2 * m ≤ p / 2
      · obtain ⟨hmod_m, _⟩ := ih_le hcross
        -- One of 4m+1, 4m+2, 4m+3, 4m+4 equals p!
        have hp_cases : p = 4 * m + 1 ∨ p = 4 * m + 2 ∨ p = 4 * m + 3 ∨ p = 4 * m + 4 := by omega
        have hprod_neg :
            ∃ w : ZMod (p ^ 2),
              ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
               (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4)) = (p : ZMod (p ^ 2)) * w ∧
              ((4 * (m : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 2 - 2 * (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2))) *
               (4 * (m : ZMod (p ^ 2)) + 4 - 2 * (p : ZMod (p ^ 2)))) = -(p : ZMod (p ^ 2)) * w := by
          rcases hp_cases with h1 | h2 | h3 | h4
          · have h1c : 4 * (m : ZMod (p ^ 2)) + 1 = (p : ZMod (p ^ 2)) := by
              have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h1; push_cast at this; exact this.symm
            refine ⟨(4 * (m : ZMod (p ^ 2)) + 2) * (4 * (m : ZMod (p ^ 2)) + 3) *
              (4 * (m : ZMod (p ^ 2)) + 4), ?_, ?_⟩
            · rw [h1c]; ring
            · rw [h1c]
              linear_combination (2 * (4 * (m : ZMod (p ^ 2)) + 2) * (4 * (m : ZMod (p ^ 2)) + 3) +
                2 * (4 * (m : ZMod (p ^ 2)) + 2) * (4 * (m : ZMod (p ^ 2)) + 4) +
                2 * (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4) -
                4 * (p : ZMod (p ^ 2)) * ((4 * (m : ZMod (p ^ 2)) + 2) + (4 * (m : ZMod (p ^ 2)) + 3) +
                  (4 * (m : ZMod (p ^ 2)) + 4)) + 8 * (p : ZMod (p ^ 2)) ^ 2) * hp2z
          · have h2c : 4 * (m : ZMod (p ^ 2)) + 2 = (p : ZMod (p ^ 2)) := by
              have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h2; push_cast at this; exact this.symm
            refine ⟨(4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 3) *
              (4 * (m : ZMod (p ^ 2)) + 4), ?_, ?_⟩
            · rw [h2c]; ring
            · rw [h2c]
              linear_combination (2 * (4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 3) +
                2 * (4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 4) +
                2 * (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4) -
                4 * (p : ZMod (p ^ 2)) * ((4 * (m : ZMod (p ^ 2)) + 1) + (4 * (m : ZMod (p ^ 2)) + 3) +
                  (4 * (m : ZMod (p ^ 2)) + 4)) + 8 * (p : ZMod (p ^ 2)) ^ 2) * hp2z
          · have h3c : 4 * (m : ZMod (p ^ 2)) + 3 = (p : ZMod (p ^ 2)) := by
              have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h3; push_cast at this; exact this.symm
            refine ⟨(4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
              (4 * (m : ZMod (p ^ 2)) + 4), ?_, ?_⟩
            · rw [h3c]; ring
            · rw [h3c]
              linear_combination (2 * (4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) +
                2 * (4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 4) +
                2 * (4 * (m : ZMod (p ^ 2)) + 2) * (4 * (m : ZMod (p ^ 2)) + 4) -
                4 * (p : ZMod (p ^ 2)) * ((4 * (m : ZMod (p ^ 2)) + 1) + (4 * (m : ZMod (p ^ 2)) + 2) +
                  (4 * (m : ZMod (p ^ 2)) + 4)) + 8 * (p : ZMod (p ^ 2)) ^ 2) * hp2z
          · have h4c : 4 * (m : ZMod (p ^ 2)) + 4 = (p : ZMod (p ^ 2)) := by
              have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h4; push_cast at this; exact this.symm
            refine ⟨(4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
              (4 * (m : ZMod (p ^ 2)) + 3), ?_, ?_⟩
            · rw [h4c]; ring
            · rw [h4c]
              linear_combination (2 * (4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) +
                2 * (4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 3) +
                2 * (4 * (m : ZMod (p ^ 2)) + 2) * (4 * (m : ZMod (p ^ 2)) + 3) -
                4 * (p : ZMod (p ^ 2)) * ((4 * (m : ZMod (p ^ 2)) + 1) + (4 * (m : ZMod (p ^ 2)) + 2) +
                  (4 * (m : ZMod (p ^ 2)) + 3)) + 8 * (p : ZMod (p ^ 2)) ^ 2) * hp2z
        obtain ⟨w, hw2, hw1⟩ := hprod_neg
        have hF2_p : π (termF2 p (m + 1)) = 0 := by
          have hπ2 := congrArg π hs2
          rw [hw2] at hπ2
          have hp0 : π (p : ZMod (p ^ 2)) = 0 := by simp [π]
          simp only [map_mul, map_pow, map_natCast, hp0, zero_mul, mul_zero] at hπ2
          have hden_ne : (π 256 * ((m + 1 : ℕ) : ZMod p) ^ 4) ≠ 0 := by
            have := hu_den2.map π; simp only [map_mul, map_pow, map_natCast] at this; exact this.ne_zero
          have : π (termF2 p (m + 1)) * (π 256 * ((m + 1 : ℕ) : ZMod p) ^ 4) = 0 := by
            linear_combination hπ2
          exact (mul_eq_zero.mp this).resolve_right hden_ne
        have hF1_eq_m : ∃ c : ZMod (p ^ 2), termF1 p m = termF2 p m + (p : ZMod (p ^ 2)) * c := by
          obtain ⟨d, hd⟩ := (zmod_castHom_eq_zero_iff _).mp hmod_m
          refine ⟨2 * d, ?_⟩
          linear_combination ih_lin + 2 * hd
        obtain ⟨c1, hc1⟩ := hF1_eq_m
        have hF2_div : ∃ b : ZMod (p ^ 2), termF2 p (m + 1) = (p : ZMod (p ^ 2)) * b :=
          (zmod_castHom_eq_zero_iff _).mp hF2_p
        obtain ⟨b2, hb2⟩ := hF2_div
        have hlin : termF1 p (m + 1) + termF2 p (m + 1) = 2 * termF3 p (m + 1) := by
          rw [ht3_zero, mul_zero]
          apply hu_den1.mul_right_cancel
          rw [zero_mul]
          rw [hw1] at hs1
          rw [hw2] at hs2
          have h1' : termF1 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
              -(p : ZMod (p ^ 2)) * w * termF2 p m := by
            rw [show termF1 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
              termF1 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2 by ring, hs1, hc1]
            linear_combination -c1 * w * hp2z
          have h2' : termF2 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
              (p : ZMod (p ^ 2)) * w * termF2 p m := by
            have hd_eq : termF2 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
                termF2 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4 := by
              rw [hb2]
              linear_combination b2 * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                ((p : ZMod (p ^ 2)) - 2 * ((m + 1 : ℕ) : ZMod (p ^ 2))) * hp2z
            rw [hd_eq, hs2]; ring
          linear_combination h1' + h2'
        exact ⟨hsq, hlin, fun h => by omega, fun _ => hF2_p⟩
      · -- Already in tail: p/2 < 2*m, so p ∣ termF2 m and termF1 m = -termF2 m!
        have hF2m_p : π (termF2 p m) = 0 := ih_gt (by omega)
        obtain ⟨b, hb⟩ := (zmod_castHom_eq_zero_iff _).mp hF2m_p
        have ht3m : termF3 p m = 0 := by simp [termF3, termCN, hcross]
        have hF1m : termF1 p m = -(p : ZMod (p ^ 2)) * b := by
          rw [ht3m, mul_zero] at ih_lin
          linear_combination ih_lin - hb
        have hF2_p : π (termF2 p (m + 1)) = 0 := by
          have hπ2 := congrArg π hs2
          rw [hb] at hπ2
          have hp0 : π (p : ZMod (p ^ 2)) = 0 := by simp [π]
          simp only [map_mul, map_pow, map_natCast, hp0, zero_mul] at hπ2
          have hden_ne : (π 256 * ((m + 1 : ℕ) : ZMod p) ^ 4) ≠ 0 := by
            have := hu_den2.map π; simp only [map_mul, map_pow, map_natCast] at this; exact this.ne_zero
          have : π (termF2 p (m + 1)) * (π 256 * ((m + 1 : ℕ) : ZMod p) ^ 4) = 0 := by
            linear_combination hπ2
          exact (mul_eq_zero.mp this).resolve_right hden_ne
        obtain ⟨b2, hb2⟩ := (zmod_castHom_eq_zero_iff _).mp hF2_p
        have hlin : termF1 p (m + 1) + termF2 p (m + 1) = 2 * termF3 p (m + 1) := by
          rw [ht3_zero, mul_zero]
          apply hu_den1.mul_right_cancel
          rw [zero_mul]
          have h1' : termF1 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
              -(p : ZMod (p ^ 2)) * b *
                ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
                 (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4)) := by
            rw [show termF1 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
              termF1 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2 by ring, hs1, hF1m]
            -- Expand product mod p^2: every term with p^2 kills!
            set a1 := 4 * (m : ZMod (p ^ 2)) + 1
            set a2 := 4 * (m : ZMod (p ^ 2)) + 2
            set a3 := 4 * (m : ZMod (p ^ 2)) + 3
            set a4 := 4 * (m : ZMod (p ^ 2)) + 4
            linear_combination (b * (2 * (a1*a2*a3 + a1*a2*a4 + a1*a3*a4 + a2*a3*a4) -
              4 * (p : ZMod (p ^ 2)) * (a1*a2 + a1*a3 + a1*a4 + a2*a3 + a2*a4 + a3*a4) +
              8 * (p : ZMod (p ^ 2)) ^ 2 * (a1 + a2 + a3 + a4) - 16 * (p : ZMod (p ^ 2)) ^ 3)) * hp2z
          have h2' : termF2 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
              (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
              (p : ZMod (p ^ 2)) * b *
                ((4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 2) *
                 (4 * (m : ZMod (p ^ 2)) + 3) * (4 * (m : ZMod (p ^ 2)) + 4)) := by
            have hd_eq : termF2 p (m + 1) * ((256 : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                (((m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2) =
                termF2 p (m + 1) * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 4 := by
              rw [hb2]
              linear_combination b2 * 256 * ((m + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                ((p : ZMod (p ^ 2)) - 2 * ((m + 1 : ℕ) : ZMod (p ^ 2))) * hp2z
            rw [hd_eq, hs2, hb]
          linear_combination h1' + h2'
        exact ⟨hsq, hlin, fun h => by omega, fun _ => hF2_p⟩

/-- **Universal Identity #1:** For every odd prime $p$ and every $u \in \mathbb{Z}/p^2\mathbb{Z}$,
$F_1(u) + F_2(u) = 2 F_3(u)$. -/
theorem polyF1_add_polyF2_eq_two_polyF3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u : ZMod (p ^ 2)) :
    polyF1 p u + polyF2 p u = 2 * polyF3 p u := by
  unfold polyF1 polyF2 polyF3
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmh : m ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h := (termF1_add_termF2_eq_two_termF3 hp2 m hmh).2.1
  linear_combination u ^ m * h

/-! ### Part 4: Universal Identity #2 (Granville–Lucas at $N = (p^2 - 1) / 2$) -/

/-- Harmonic sum $H_k = \sum_{r=1}^k r^{-1} \in \mathbb{F}_p$. -/
noncomputable def harmModP (p k : ℕ) : ZMod p :=
  ∑ r ∈ Finset.range k, ((r + 1 : ℕ) : ZMod p)⁻¹

/-- Full harmonic sum vanishes modulo $p$: $\sum_{r=1}^{p-1} r^{-1} = 0$ in $\mathbb{F}_p$. -/
lemma harmModP_p_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    harmModP p (p - 1) = 0 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have href : harmModP p (p - 1) = -harmModP p (p - 1) := by
    have hp2' : 2 ≤ p := hp.two_le
    unfold harmModP
    conv_lhs => rw [← Finset.sum_range_reflect (fun r => ((r + 1 : ℕ) : ZMod p)⁻¹) (p - 1)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hlt : r < p - 1 := Finset.mem_range.mp hr
    have hnat : (p - 1 - 1 - r + 1) + (r + 1) = p := by omega
    have hq := congrArg (Nat.cast : ℕ → ZMod p) hnat
    push_cast at hq
    rw [ZMod.natCast_self] at hq
    have hneg : ((p - 1 - 1 - r + 1 : ℕ) : ZMod p) = -((r + 1 : ℕ) : ZMod p) := by
      push_cast; linear_combination hq
    rw [hneg, inv_neg]
  have h2 : (2 : ZMod p) * harmModP p (p - 1) = 0 := by linear_combination href
  exact (mul_eq_zero.mp h2).resolve_left h2ne

/-- Lehmer's congruence: in $\mathbb{Z}/p^2\mathbb{Z}$,
$2^{p-1} - 1 = -p \cdot \frac{1}{2} H_h$ (written equivalently as
$2 \cdot (2^{p-1} - 1) + p \cdot \tilde{H}_h = 0$, or via `q_p(2)` in `ZMod p`). -/
lemma lehmer_fermat_quotient_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ H_lift : ZMod (p ^ 2),
      ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) H_lift = harmModP p (p / 2) ∧
      (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ (p - 1) - 1) + (p : ZMod (p ^ 2)) * H_lift = 0 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  -- Pick canonical lift of harmModP p (p / 2) in ZMod (p^2)
  let H_lift : ZMod (p ^ 2) := ∑ r ∈ Finset.range (p / 2), ((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹
  have hπH : π H_lift = harmModP p (p / 2) := by
    simp only [H_lift, harmModP, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < p / 2 := Finset.mem_range.mp hr
    have hu := isUnit_natCast_zmod_sq hp (show 0 < r + 1 by omega) (show r + 1 < p by omega)
    have hinv := congrArg π (ZMod.mul_inv_of_unit _ hu)
    simp only [map_mul, map_natCast, map_one] at hinv
    have hne : ((r + 1 : ℕ) : ZMod p) ≠ 0 := by
      have := (hu.map π).ne_zero; simpa using this
    exact (eq_inv_of_mul_eq_one_right hinv)
  refine ⟨H_lift, hπH, ?_⟩
  -- Compute 2^p - 2 = ∑_{k=1}^{p-1} C(p, k) in ZMod (p^2)
  have hbinom : (2 : ZMod (p ^ 2)) ^ p - 2 =
      ∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : ZMod (p ^ 2)) := by
    have hnat : 2 ^ p = ∑ k ∈ Finset.range (p + 1), p.choose k := by
      have := add_pow (1 : ℕ) 1 p
      simpa using this
    rw [Finset.sum_range_succ, Nat.choose_self, show p = (p - 1) + 1 by omega,
      Finset.sum_range_succ', Nat.choose_zero_right] at hnat
    have hsum : ∑ k ∈ Finset.range (p - 1), p.choose (k + 1) + 2 = 2 ^ p := by
      have : ((p - 1) + 1 : ℕ) = p := by omega
      rw [this] at hnat
      linarith
    have hq := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hsum
    push_cast at hq
    linear_combination -hq
  -- For 1 ≤ k ≤ p - 1, C(p, k) = p * (-1)^(k-1) * k⁻¹ in ZMod (p^2)!
  have hterm : ∀ k ∈ Finset.range (p - 1),
      (p.choose (k + 1) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ k * ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹ := by
    intro k hk
    have hkp : k < p - 1 := Finset.mem_range.mp hk
    have hu := isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (show k + 1 < p by omega)
    apply hu.mul_right_cancel
    have hinv := ZMod.mul_inv_of_unit _ hu
    have hmul_nat : p.choose (k + 1) * (k + 1) = p * (p - 1).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ p by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ p - 1 by omega)
      have hsub : p - (k + 1) = p - 1 - k := by omega
      rw [hsub] at h1
      have hpf : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred hp.ne_zero).symm
      rw [hpf, Nat.factorial_succ k] at h1
      have h3 : (p.choose (k + 1) * (k + 1)) * (k.factorial * (p - 1 - k).factorial) =
          (p * (p - 1).choose k) * (k.factorial * (p - 1 - k).factorial) := by
        calc _ = p.choose (k + 1) * ((k + 1) * k.factorial) * (p - 1 - k).factorial := by ring
          _ = p * (p - 1).factorial := h1
          _ = p * ((p - 1).choose k * k.factorial * (p - 1 - k).factorial) := by rw [← h2]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h3
    have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hmul_nat
    simp only [Nat.cast_mul] at hcast
    rw [hcast]
    have hmodp : π (((p - 1).choose k : ZMod (p ^ 2)) - (-1 : ZMod (p ^ 2)) ^ k) = 0 := by
      simp only [map_sub, map_natCast, map_pow, map_neg, map_one]
      rw [choose_p_sub_one_mod_p hp (by omega), sub_self]
    obtain ⟨c, hc⟩ := (zmod_castHom_eq_zero_iff _).mp hmodp
    have hch : ((p - 1).choose k : ZMod (p ^ 2)) = (-1 : ZMod (p ^ 2)) ^ k + (p : ZMod (p ^ 2)) * c := by
      linear_combination hc
    rw [hch]
    have hp2z := p_sq_eq_zero_zmod_sq p
    calc (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ k + (p : ZMod (p ^ 2)) * c)
        = (p : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ k := by linear_combination c * hp2z
      _ = (p : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ k *
            (((k + 1 : ℕ) : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹) := by rw [hinv, mul_one]
      _ = _ := by ring
  -- Evaluate alternating harmonic sum mod p: ∑_{k=0}^{p-2} (-1)^k (k+1)⁻¹ = -H_h in ZMod p!
  let A_lift : ZMod (p ^ 2) := ∑ k ∈ Finset.range (p - 1),
    (-1 : ZMod (p ^ 2)) ^ k * ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹
  have h2p_eq : (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ (p - 1) - 1) =
      (p : ZMod (p ^ 2)) * A_lift := by
    have hpow : (2 : ZMod (p ^ 2)) ^ p - 2 = (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ (p - 1) - 1) := by
      rw [show (2 : ZMod (p ^ 2)) ^ p = 2 * (2 : ZMod (p ^ 2)) ^ (p - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hp.pos]]; ring
    rw [← hpow, hbinom, Finset.sum_congr rfl hterm]
    simp only [A_lift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hπA : π (A_lift + H_lift) = 0 := by
    have hA_mod : π A_lift = ∑ k ∈ Finset.range (p - 1), (-1 : ZMod p) ^ k * ((k + 1 : ℕ) : ZMod p)⁻¹ := by
      simp only [A_lift, map_sum, map_mul, map_pow, map_neg, map_one]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkp : k < p - 1 := Finset.mem_range.mp hk
      have hu := isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (show k + 1 < p by omega)
      have hinv := congrArg π (ZMod.mul_inv_of_unit _ hu)
      simp only [map_mul, map_natCast, map_one] at hinv
      rw [eq_inv_of_mul_eq_one_right hinv]
    rw [map_add, hA_mod, hπH]
    -- Split ∑_{k=0}^{2h-1} (-1)^k (k+1)⁻¹ into even k=2j and odd k=2j+1:
    -- ∑_{k=0}^{2h-1} (1 - (-1)^k) * (k+1)⁻¹ = 2 * ∑_{j=0}^{h-1} (2j+2)⁻¹ = ∑_{j=0}^{h-1} (j+1)⁻¹ = H_h!
    have hsplit : harmModP p (p - 1) -
        ∑ k ∈ Finset.range (p - 1), (-1 : ZMod p) ^ k * ((k + 1 : ℕ) : ZMod p)⁻¹ =
        harmModP p (p / 2) := by
      unfold harmModP
      rw [← Finset.sum_sub_distrib, show p - 1 = 2 * (p / 2) by omega]
      have hpair : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n),
          (((k + 1 : ℕ) : ZMod p)⁻¹ - (-1 : ZMod p) ^ k * ((k + 1 : ℕ) : ZMod p)⁻¹) =
          ∑ j ∈ Finset.range n, (2 : ZMod p) * ((2 * j + 2 : ℕ) : ZMod p)⁻¹ := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ihn]
          have hev : (-1 : ZMod p) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
          have hod : (-1 : ZMod p) ^ (2 * n + 1) = -1 := by rw [pow_succ, hev]; ring
          rw [hev, hod]
          ring
      rw [hpair (p / 2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      have h2j : ((2 * j + 2 : ℕ) : ZMod p) = 2 * ((j + 1 : ℕ) : ZMod p) := by push_cast; ring
      rw [h2j, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    rw [harmModP_p_sub_one hp2, zero_sub] at hsplit
    linear_combination -hsplit
  obtain ⟨c, hc⟩ := (zmod_castHom_eq_zero_iff _).mp hπA
  rw [h2p_eq]
  have hp2z := p_sq_eq_zero_zmod_sq p
  linear_combination (p : ZMod (p ^ 2)) * hc + c * hp2z

/-- Block product lemma mod $p^2$: for any integers $A, B$ and odd prime $p$,
$\prod_{r=1}^{p-1} (A p + r) = (p - 1)!$ in `ZMod (p ^ 2)`. -/
lemma prod_block_p_zmod_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod (p ^ 2)) :
    ∏ r ∈ Finset.range (p - 1), (c * (p : ZMod (p ^ 2)) + ((r + 1 : ℕ) : ZMod (p ^ 2))) =
      ((p - 1).factorial : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have hp2z := p_sq_eq_zero_zmod_sq p
  set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  -- Expand ∏ (r + c*p) = (p-1)! * (1 + c * p * ∑ (r+1)⁻¹) using induction on k!
  have hexp : ∀ k ≤ p - 1,
      ∏ r ∈ Finset.range k, (c * (p : ZMod (p ^ 2)) + ((r + 1 : ℕ) : ZMod (p ^ 2))) =
        (k.factorial : ZMod (p ^ 2)) *
          (1 + c * (p : ZMod (p ^ 2)) * ∑ r ∈ Finset.range k, ((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih (by omega), Nat.factorial_succ, Nat.cast_mul,
        Finset.sum_range_succ]
      have hu := isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (show k + 1 < p by omega)
      have hinv := ZMod.mul_inv_of_unit _ hu
      linear_combination -(k.factorial : ZMod (p ^ 2)) * c * (p : ZMod (p ^ 2)) * hinv +
        (k.factorial : ZMod (p ^ 2)) * c ^ 2 *
          (∑ x ∈ Finset.range k, ((x + 1 : ℕ) : ZMod (p ^ 2))⁻¹) * hp2z
  rw [hexp (p - 1) le_rfl]
  have hsum_p : π (∑ r ∈ Finset.range (p - 1), ((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
    rw [map_sum]
    have heq : ∑ r ∈ Finset.range (p - 1), π (((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = harmModP p (p - 1) := by
      unfold harmModP
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < p - 1 := Finset.mem_range.mp hr
      have hu := isUnit_natCast_zmod_sq hp (show 0 < r + 1 by omega) (show r + 1 < p by omega)
      have hinv := congrArg π (ZMod.mul_inv_of_unit _ hu)
      simp only [map_mul, map_natCast, map_one] at hinv
      exact eq_inv_of_mul_eq_one_right hinv
    rw [heq, harmModP_p_sub_one hp2]
  obtain ⟨d, hd⟩ := (zmod_castHom_eq_zero_iff _).mp hsum_p
  rw [hd]
  linear_combination ((p - 1).factorial : ZMod (p ^ 2)) * c * d * hp2z

/-- Half-block product lemma mod $p^2$: for $h = (p-1)/2$,
$\prod_{r=1}^h (c p + r) = h! \cdot (1 + c p H_h)$ in `ZMod (p ^ 2)`. -/
lemma prod_half_block_p_zmod_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod (p ^ 2)) :
    ∏ r ∈ Finset.range (p / 2), (c * (p : ZMod (p ^ 2)) + ((r + 1 : ℕ) : ZMod (p ^ 2))) =
      ((p / 2).factorial : ZMod (p ^ 2)) *
        (1 + c * (p : ZMod (p ^ 2)) * ∑ r ∈ Finset.range (p / 2), ((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hp2z := p_sq_eq_zero_zmod_sq p
  have hexp : ∀ k ≤ p / 2,
      ∏ r ∈ Finset.range k, (c * (p : ZMod (p ^ 2)) + ((r + 1 : ℕ) : ZMod (p ^ 2))) =
        (k.factorial : ZMod (p ^ 2)) *
          (1 + c * (p : ZMod (p ^ 2)) * ∑ r ∈ Finset.range k, ((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih (by omega), Nat.factorial_succ, Nat.cast_mul,
        Finset.sum_range_succ]
      have hu := isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (show k + 1 < p by omega)
      have hinv := ZMod.mul_inv_of_unit _ hu
      linear_combination -(k.factorial : ZMod (p ^ 2)) * c * (p : ZMod (p ^ 2)) * hinv +
        (k.factorial : ZMod (p ^ 2)) * c ^ 2 *
          (∑ x ∈ Finset.range k, ((x + 1 : ℕ) : ZMod (p ^ 2))⁻¹) * hp2z
  exact hexp (p / 2) le_rfl

/-- Splitting a factorial $(q p + s)!$ into multiples of $p$ and non-multiples of $p$ in $\mathbb{N}$:
$(q p)! = p^q \cdot q! \cdot \prod_{j=0}^{q-1} \prod_{r=0}^{p-2} (j p + r + 1)$. -/
private lemma factorial_mul_p_split (p q : ℕ) (hp : 0 < p) :
    (q * p).factorial =
      p ^ q * q.factorial *
        ∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * p = q * p + p by ring, Finset.prod_range_succ,
      Nat.factorial_succ q, pow_succ p q]
    have hstep : (q * p + p).factorial =
        (q * p).factorial * (q * p + p) * ∏ r ∈ Finset.range (p - 1), (q * p + (r + 1)) := by
      have hprod : ∀ s, (q * p + s).factorial =
          (q * p).factorial * ∏ r ∈ Finset.range s, (q * p + (r + 1)) := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          rw [show q * p + (s + 1) = (q * p + s) + 1 by omega, Nat.factorial_succ,
            Finset.prod_range_succ, ihs]
          ring
      rw [show q * p + p = (q * p + (p - 1)) + 1 by omega, Nat.factorial_succ, hprod (p - 1)]
      have : q * p + (p - 1) + 1 = q * p + p := by omega
      rw [this]; ring
    rw [hstep, ih]
    have hq1 : q * p + p = (q + 1) * p := by ring
    rw [hq1]; ring

/-- Splitting a shifted descending product of length $q p$ into multiples of $p$ and blocks of size $p - 1$:
for $A \ge q$, $\prod_{k=0}^{q p - 1} (A p - k) = p^q \cdot \frac{A!}{(A-q)!} \cdot \prod_{j=0}^{q-1} \prod_{r=0}^{p-2} ((A - j) p - (r + 1))$
— stated equivalently for $(A p)! / ((A - q) p)!$. -/
private lemma binom_mul_p_mod_p2 {p A B : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hBA : B ≤ A) :
    ((A * p).choose (B * p) : ZMod (p ^ 2)) = (A.choose B : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  -- (A*p).choose (B*p) * (B*p)! * ((A-B)*p)! = (A*p)!
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hBA)
  rw [← Nat.sub_mul] at h1
  rw [factorial_mul_p_split p A hp.pos, factorial_mul_p_split p B hp.pos,
    factorial_mul_p_split p (A - B) hp.pos] at h1
  have hp_pow : p ^ B * p ^ (A - B) = p ^ A := by rw [← pow_add, Nat.add_sub_of_le hBA]
  have hchA := Nat.choose_mul_factorial_mul_factorial hBA
  -- Cancel p^A * B! * (A-B)! in ℕ!
  have hnat_cancel : (A * p).choose (B * p) *
      ((∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
       (∏ j ∈ Finset.range (A - B), ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)))) =
      A.choose B * ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by
    have hmul : (A * p).choose (B * p) *
        ((∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
         (∏ j ∈ Finset.range (A - B), ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)))) *
        (p ^ A * B.factorial * (A - B).factorial) =
      A.choose B * (∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
        (p ^ A * B.factorial * (A - B).factorial) := by
      calc _ = (A * p).choose (B * p) *
            (p ^ B * B.factorial * ∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
            (p ^ (A - B) * (A - B).factorial *
              ∏ j ∈ Finset.range (A - B), ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) := by
              rw [← hp_pow]; ring
        _ = p ^ A * A.factorial *
            ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := h1
        _ = p ^ A * (A.choose B * B.factorial * (A - B).factorial) *
            ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by rw [← hchA]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)) hmul
  -- Cast to ZMod (p^2): every block product equals (p-1)!, which is a unit!
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat_cancel
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hcast
  have hblk : ∀ q : ℕ,
      (∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1),
        ((j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((r + 1 : ℕ) : ZMod (p ^ 2)))) =
      ((p - 1).factorial : ZMod (p ^ 2)) ^ q := by
    intro q
    calc _ = ∏ _j ∈ Finset.range q, ((p - 1).factorial : ZMod (p ^ 2)) :=
            Finset.prod_congr rfl fun j _ => prod_block_p_zmod_sq hp2 (j : ZMod (p ^ 2))
      _ = _ := by simp
  have hblk' : ∀ q : ℕ,
      (∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1),
        ((j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((r : ZMod (p ^ 2)) + 1))) =
      ((p - 1).factorial : ZMod (p ^ 2)) ^ q := by
    intro q; simpa only [Nat.cast_add, Nat.cast_one] using hblk q
  rw [hblk' B, hblk' (A - B), hblk' A, ← pow_add, Nat.add_sub_of_le hBA] at hcast
  have hu : IsUnit (((p - 1).factorial : ZMod (p ^ 2)) ^ A) :=
    (isUnit_factorial_zmod_sq hp (Nat.sub_lt hp.pos Nat.one_pos)).pow A
  exact hu.mul_right_cancel hcast

/-- Binomial mod-$p^2$ split for $\binom{A p - 1}{B p} = \binom{A - 1}{B}$ (when $B < A$). -/
private lemma binom_mul_p_sub_one_mod_p2 {p A B : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hBA : B < A) :
    ((A * p - 1).choose (B * p) : ZMod (p ^ 2)) = ((A - 1).choose B : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have hfac_sub1 : ∀ q : ℕ, 1 ≤ q →
      (q * p - 1).factorial =
        p ^ (q - 1) * (q - 1).factorial *
          ∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by
    intro q hq
    have h1 := factorial_mul_p_split p q hp.pos
    have h2 : (q * p).factorial = (q * p) * (q * p - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.mul_pos (by omega) hp.pos).ne').symm
    have hq_fac : q.factorial = q * (q - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    rw [h2, show p ^ q = p * p ^ (q - 1) by rw [← pow_succ', Nat.sub_add_cancel hq], hq_fac] at h1
    have h1' : (q * p - 1).factorial * (q * p) =
        (p ^ (q - 1) * (q - 1).factorial *
          ∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) * (q * p) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) hp.pos) h1'
  have hBp_lt : B * p < A * p := Nat.mul_lt_mul_of_pos_right hBA hp.pos
  have h1 := Nat.choose_mul_factorial_mul_factorial (show B * p ≤ A * p - 1 by omega)
  rw [show A * p - 1 - B * p = (A - B) * p - 1 by rw [Nat.sub_mul]; omega] at h1
  rw [hfac_sub1 A (by omega), factorial_mul_p_split p B hp.pos, hfac_sub1 (A - B) (by omega)] at h1
  have hp_pow : p ^ B * p ^ (A - B - 1) = p ^ (A - 1) := by
    rw [← pow_add]; congr 1; omega
  have hchA := Nat.choose_mul_factorial_mul_factorial (show B ≤ A - 1 by omega)
  rw [show A - 1 - B = A - B - 1 by omega] at hchA
  have hnat_cancel : (A * p - 1).choose (B * p) *
      ((∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
       (∏ j ∈ Finset.range (A - B), ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)))) =
      (A - 1).choose B * ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by
    have hmul : (A * p - 1).choose (B * p) *
        ((∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
         (∏ j ∈ Finset.range (A - B), ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)))) *
        (p ^ (A - 1) * B.factorial * (A - B - 1).factorial) =
      (A - 1).choose B * (∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
        (p ^ (A - 1) * B.factorial * (A - B - 1).factorial) := by
      calc _ = (A * p - 1).choose (B * p) *
            (p ^ B * B.factorial * ∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
            (p ^ (A - B - 1) * (A - B - 1).factorial *
              ∏ j ∈ Finset.range (A - B), ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) := by
              rw [← hp_pow]; ring
        _ = p ^ (A - 1) * (A - 1).factorial *
            ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := h1
        _ = p ^ (A - 1) * ((A - 1).choose B * B.factorial * (A - B - 1).factorial) *
            ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by rw [← hchA]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)) hmul
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat_cancel
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hcast
  have hblk : ∀ q : ℕ,
      (∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1),
        ((j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((r : ZMod (p ^ 2)) + 1))) =
      ((p - 1).factorial : ZMod (p ^ 2)) ^ q := by
    intro q
    calc _ = ∏ _j ∈ Finset.range q, ((p - 1).factorial : ZMod (p ^ 2)) :=
            Finset.prod_congr rfl fun j _ => by
              simpa only [Nat.cast_add, Nat.cast_one] using prod_block_p_zmod_sq hp2 (j : ZMod (p ^ 2))
      _ = _ := by simp
  rw [hblk B, hblk (A - B), hblk A, ← pow_add, Nat.add_sub_of_le (le_of_lt hBA)] at hcast
  have hu : IsUnit (((p - 1).factorial : ZMod (p ^ 2)) ^ A) :=
    (isUnit_factorial_zmod_sq hp (Nat.sub_lt hp.pos Nat.one_pos)).pow A
  exact hu.mul_right_cancel hcast

/-- Half-block binomial split mod $p^2$: for $h = (p-1)/2$, $N = (p^2-1)/2$, and $2a \le h$,
$\binom{p^2 - 1 - 2ap}{N - ap} = (-1)^h \binom{2h - 2a}{h - a} (1 + 2 a p H_h)$ in `ZMod (p ^ 2)`. -/
private lemma binom_central_N_ap_mod_p2 {p a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ha : 2 * a ≤ p / 2) :
    let h := p / 2
    let N := (p ^ 2 - 1) / 2
    let H_lift : ZMod (p ^ 2) := ∑ r ∈ Finset.range h, ((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹
    ((p ^ 2 - 1 - 2 * a * p).choose (N - a * p) : ZMod (p ^ 2)) =
      (-1 : ZMod (p ^ 2)) ^ h * ((2 * h - 2 * a).choose (h - a) : ZMod (p ^ 2)) *
        (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift) := by
  intro h N H_lift
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have hN_eq : N = h * p + h := by
    have : p ^ 2 = 2 * (h * p + h) + 1 := by nlinarith
    omega
  have hp2z := p_sq_eq_zero_zmod_sq p
  -- (q*p + h)! = (q*p)! * ∏_{r=0}^{h-1} (q*p + r + 1)
  have hfac_h : ∀ q : ℕ, (q * p + h).factorial =
      (q * p).factorial * ∏ r ∈ Finset.range h, (q * p + (r + 1)) := by
    intro q
    have hprod : ∀ s, (q * p + s).factorial =
        (q * p).factorial * ∏ r ∈ Finset.range s, (q * p + (r + 1)) := by
      intro s
      induction s with
      | zero => simp
      | succ s ihs =>
        rw [show q * p + (s + 1) = (q * p + s) + 1 by omega, Nat.factorial_succ,
          Finset.prod_range_succ, ihs]; ring
    exact hprod h
  have hfac_sub1 : ∀ q : ℕ, 1 ≤ q →
      (q * p - 1).factorial =
        p ^ (q - 1) * (q - 1).factorial *
          ∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by
    intro q hq
    have h1 := factorial_mul_p_split p q hp.pos
    have h2 : (q * p).factorial = (q * p) * (q * p - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.mul_pos (by omega) hp.pos).ne').symm
    have hq_fac : q.factorial = q * (q - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    rw [h2, show p ^ q = p * p ^ (q - 1) by rw [← pow_succ', Nat.sub_add_cancel hq], hq_fac] at h1
    have h1' : (q * p - 1).factorial * (q * p) =
        (p ^ (q - 1) * (q - 1).factorial *
          ∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) * (q * p) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) hp.pos) h1'
  set A := p - 2 * a
  set B := h - a
  have h2ap_lt : 2 * a * p < p ^ 2 := by
    have : 2 * a < p := by omega
    calc 2 * a * p < p * p := Nat.mul_lt_mul_of_pos_right this hp.pos
      _ = p ^ 2 := (sq p).symm
  have hap_le : a * p ≤ h * p := Nat.mul_le_mul_right p (by omega)
  have hA_eq : p ^ 2 - 1 - 2 * a * p = A * p - 1 := by
    rw [show A * p = p ^ 2 - 2 * a * p by rw [Nat.sub_mul, sq]]; omega
  have hB_eq : N - a * p = B * p + h := by
    rw [hN_eq, show B * p = h * p - a * p by rw [Nat.sub_mul]]; omega
  have hsym : A * p - 1 - (B * p + h) = B * p + h := by
    have : 2 * B + 1 = A := by omega
    have h1 : A * p = 2 * B * p + p := by nlinarith
    have h2 : 2 * B * p = 2 * (B * p) := by ring
    omega
  rw [hA_eq, hB_eq]
  have h1 := Nat.choose_mul_factorial_mul_factorial (show B * p + h ≤ A * p - 1 by
    have : 2 * B + 1 = A := by omega
    have hAp : A * p = 2 * (B * p) + p := by nlinarith
    omega)
  rw [hsym, hfac_sub1 A (by omega), hfac_h B, factorial_mul_p_split p B hp.pos] at h1
  have hp_pow : p ^ B * p ^ B = p ^ (A - 1) := by
    rw [← pow_add]; congr 1; omega
  have hchA := Nat.choose_mul_factorial_mul_factorial (show B ≤ 2 * h - 2 * a by omega)
  rw [show 2 * h - 2 * a = A - 1 by omega, show A - 1 - B = B by omega] at hchA
  have hnat_cancel : (A * p - 1).choose (B * p + h) *
      ((∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) ^ 2 *
       (∏ r ∈ Finset.range h, (B * p + (r + 1))) ^ 2) =
      (2 * h - 2 * a).choose B *
        ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by
    have hmul : (A * p - 1).choose (B * p + h) *
        ((∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) ^ 2 *
         (∏ r ∈ Finset.range h, (B * p + (r + 1))) ^ 2) *
        (p ^ (A - 1) * B.factorial * B.factorial) =
      (2 * h - 2 * a).choose B *
        (∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
        (p ^ (A - 1) * B.factorial * B.factorial) := by
      calc _ = (A * p - 1).choose (B * p + h) *
            (p ^ B * B.factorial * (∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
              ∏ r ∈ Finset.range h, (B * p + (r + 1))) *
            (p ^ B * B.factorial * (∏ j ∈ Finset.range B, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1))) *
              ∏ r ∈ Finset.range h, (B * p + (r + 1))) := by rw [← hp_pow]; ring
        _ = p ^ (A - 1) * (A - 1).factorial *
            ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := h1
        _ = p ^ (A - 1) * ((A - 1).choose B * B.factorial * B.factorial) *
            ∏ j ∈ Finset.range A, ∏ r ∈ Finset.range (p - 1), (j * p + (r + 1)) := by rw [← hchA]
        _ = _ := by rw [show A - 1 = 2 * h - 2 * a by omega]; ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)) hmul
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat_cancel
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hcast
  have hblk : ∀ q : ℕ,
      (∏ j ∈ Finset.range q, ∏ r ∈ Finset.range (p - 1),
        ((j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((r : ZMod (p ^ 2)) + 1))) =
      ((p - 1).factorial : ZMod (p ^ 2)) ^ q := by
    intro q
    calc _ = ∏ _j ∈ Finset.range q, ((p - 1).factorial : ZMod (p ^ 2)) :=
            Finset.prod_congr rfl fun j _ => by
              simpa only [Nat.cast_add, Nat.cast_one] using prod_block_p_zmod_sq hp2 (j : ZMod (p ^ 2))
      _ = _ := by simp
  have hhalf : (∏ r ∈ Finset.range h, ((B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((r : ZMod (p ^ 2)) + 1))) =
      (h.factorial : ZMod (p ^ 2)) * (1 + (B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift) := by
    simpa only [H_lift, h, Nat.cast_add, Nat.cast_one] using prod_half_block_p_zmod_sq hp2 (B : ZMod (p ^ 2))
  rw [hblk B, hblk A, hhalf] at hcast
  -- Note (p - 1)! = (-1)^h * (h!)^2 * (1 - p * H_h) in ZMod (p^2)!
  -- Proof: (p - 1)! = ∏_{r=1}^h r * ∏_{r=1}^h (p - r) = h! * (-1)^h * ∏_{r=1}^h (-p + r)
  --       = (-1)^h * (h!)^2 * (1 - p * H_h)!
  have hpm1_fac : ((p - 1).factorial : ZMod (p ^ 2)) =
      (-1 : ZMod (p ^ 2)) ^ h * (h.factorial : ZMod (p ^ 2)) ^ 2 *
        (1 - (p : ZMod (p ^ 2)) * H_lift) := by
    have hsplit : (p - 1).factorial = h.factorial * ∏ r ∈ Finset.range h, (p - (r + 1)) := by
      have h1 : (p - 1).factorial = h.factorial * ∏ r ∈ Finset.range h, (h + (r + 1)) := by
        have hprod : ∀ s, (h + s).factorial = h.factorial * ∏ r ∈ Finset.range s, (h + (r + 1)) := by
          intro s
          induction s with
          | zero => simp
          | succ s ihs =>
            rw [show h + (s + 1) = (h + s) + 1 by omega, Nat.factorial_succ,
              Finset.prod_range_succ, ihs]; ring
        rw [show p - 1 = h + h by omega]; exact hprod h
      rw [h1]
      congr 1
      rw [← Finset.prod_range_reflect (fun r => h + (r + 1)) h]
      refine Finset.prod_congr rfl fun r hr => ?_
      have : r < h := Finset.mem_range.mp hr
      omega
    have hq := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hsplit
    rw [Nat.cast_mul, Nat.cast_prod] at hq
    rw [hq]
    have hneg_prod : (∏ r ∈ Finset.range h, ((p - (r + 1) : ℕ) : ZMod (p ^ 2))) =
        (-1 : ZMod (p ^ 2)) ^ h *
          ∏ r ∈ Finset.range h, ((-1 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((r + 1 : ℕ) : ZMod (p ^ 2))) := by
      rw [show (-1 : ZMod (p ^ 2)) ^ h = ∏ _r ∈ Finset.range h, (-1 : ZMod (p ^ 2)) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have : r < h := Finset.mem_range.mp hr
      have hnat : (p - (r + 1)) + (r + 1) = p := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
      push_cast at hc ⊢
      linear_combination hc
    rw [hneg_prod, prod_half_block_p_zmod_sq hp2 (-1 : ZMod (p ^ 2))]
    ring
  -- Also A = 2 * B + 1, so ((p-1)!)^A = (((p-1)!)^B)^2 * (p-1)!
  have hA_pow : ((p - 1).factorial : ZMod (p ^ 2)) ^ A =
      (((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2 * ((p - 1).factorial : ZMod (p ^ 2)) := by
    rw [← pow_mul, ← pow_succ, show B * 2 + 1 = A by omega]
  rw [hA_pow] at hcast
  have hcast' : ((A * p - 1).choose (B * p + h) : ZMod (p ^ 2)) *
      ((((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2 *
        ((h.factorial : ZMod (p ^ 2)) * (1 + (B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift)) ^ 2) =
      ((2 * h - 2 * a).choose B : ZMod (p ^ 2)) *
        ((((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2 *
          ((-1 : ZMod (p ^ 2)) ^ h * (h.factorial : ZMod (p ^ 2)) ^ 2 *
            (1 - (p : ZMod (p ^ 2)) * H_lift))) := by
    rw [hcast, ← hpm1_fac]
  -- Now cancel units: (((p-1)!)^B)^2 * (h!)^2 * (1 + B*p*H_lift)^2!
  -- Notice (1 - p*H_lift) = (1 + 2*B*p*H_lift) * (1 + 2*a*p*H_lift) because 2*B + 2*a = 2*h = p - 1 ≡ -1 (mod p)!
  have hlin_H : (1 - (p : ZMod (p ^ 2)) * H_lift) =
      (1 + (B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift) ^ 2 *
        (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift) := by
    have h2Ba : 2 * (B : ZMod (p ^ 2)) + 2 * (a : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 1 := by
      have : 2 * B + 2 * a + 1 = p := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) this; push_cast at hc; linear_combination hc
    linear_combination -H_lift * (p : ZMod (p ^ 2)) * h2Ba -
      H_lift ^ 2 * ((B : ZMod (p ^ 2)) ^ 2 + 4 * (a : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) +
        2 * (a : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) ^ 2 * (p : ZMod (p ^ 2)) * H_lift) * hp2z -
      H_lift * hp2z
  have hu_all : IsUnit ((((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2 *
      ((h.factorial : ZMod (p ^ 2)) * (1 + (B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift)) ^ 2) := by
    have hu1 : IsUnit ((((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2) :=
      ((isUnit_factorial_zmod_sq hp (Nat.sub_lt hp.pos Nat.one_pos)).pow B).pow 2
    have hu2 : IsUnit (h.factorial : ZMod (p ^ 2)) := isUnit_factorial_zmod_sq hp (by omega)
    have hu3 : IsUnit (1 + (B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift) := by
      have := isUnit_add_p_mul_zmod_sq (a := (1 : ZMod (p ^ 2))) (b := (B : ZMod (p ^ 2)) * H_lift) isUnit_one
      convert this using 1; ring
    exact hu1.mul ((hu2.mul hu3).pow 2)
  apply hu_all.mul_right_cancel
  calc ((A * p - 1).choose (B * p + h) : ZMod (p ^ 2)) *
        ((((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2 *
          ((h.factorial : ZMod (p ^ 2)) * (1 + (B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift)) ^ 2)
      = ((2 * h - 2 * a).choose B : ZMod (p ^ 2)) *
          ((((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2 *
            ((-1 : ZMod (p ^ 2)) ^ h * (h.factorial : ZMod (p ^ 2)) ^ 2 *
              (1 - (p : ZMod (p ^ 2)) * H_lift))) := hcast'
    _ = ((2 * h - 2 * a).choose B : ZMod (p ^ 2)) *
          ((((p - 1).factorial : ZMod (p ^ 2)) ^ B) ^ 2 *
            ((-1 : ZMod (p ^ 2)) ^ h * (h.factorial : ZMod (p ^ 2)) ^ 2 *
              ((1 + (B : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift) ^ 2 *
                (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_lift)))) := by rw [hlin_H]
    _ = _ := by ring

/-- Exact base case $b = 0$ for `termCN p N (a * p)` in `ZMod (p ^ 2)`:
for every $0 \le a \le \lfloor h/2 \rfloor$,
`termCN p N (a * p) * (-1/4)^(a * p) = r0 * termCN p h a * (-1/4)^a * (-1)^h * ((1 + 2a) termF2 0 - 2a termF1 0)`. -/
lemma termCN_N_mul_p {p a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ha : 2 * a ≤ p / 2) :
    let h := p / 2
    let N := (p ^ 2 - 1) / 2
    let u0 : ZMod (p ^ 2) := -((2 : ZMod (p ^ 2))⁻¹ ^ 2)
    let r0 : ZMod (p ^ 2) := (-1 : ZMod (p ^ 2)) ^ h * leg2 p
    termCN p N (a * p) * u0 ^ (a * p) =
      r0 * termCN p h a * u0 ^ a *
        ((-1 : ZMod (p ^ 2)) ^ h *
          ((1 + 2 * (a : ZMod (p ^ 2))) * termF2 p 0 - 2 * (a : ZMod (p ^ 2)) * termF1 p 0)) := by
  intro h N u0 r0
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have hN_eq : N = h * p + h := by
    have : p ^ 2 = 2 * (h * p + h) + 1 := by nlinarith
    omega
  have hp2_eq : p ^ 2 = 2 * (h * p + h) + 1 := by nlinarith
  have h2N : 2 * N = p ^ 2 - 1 := by omega
  have h2ap : 2 * (a * p) ≤ N := by
    rw [hN_eq]
    have h1 : 2 * a * p ≤ h * p := Nat.mul_le_mul_right p ha
    have h2 : 2 * (a * p) = 2 * a * p := by ring
    omega
  have hp2z := p_sq_eq_zero_zmod_sq p
  have h2inv := two_mul_inv_zmod_sq hp hp2
  obtain ⟨H_lift, hπH, hLehmer⟩ := lehmer_fermat_quotient_two (p := p) hp2
  -- First show H_lift equals canonical sum mod p, so p * H_lift = p * canonical_H in ZMod (p^2)!
  set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  set H0 : ZMod (p ^ 2) := ∑ r ∈ Finset.range h, ((r + 1 : ℕ) : ZMod (p ^ 2))⁻¹
  have hπH0 : π H0 = harmModP p h := by
    simp only [H0, harmModP, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < h := Finset.mem_range.mp hr
    have hu := isUnit_natCast_zmod_sq hp (show 0 < r + 1 by omega) (show r + 1 < p by omega)
    have hinv := congrArg π (ZMod.mul_inv_of_unit _ hu)
    simp only [map_mul, map_natCast, map_one] at hinv
    exact eq_inv_of_mul_eq_one_right hinv
  have hpH_eq : (p : ZMod (p ^ 2)) * H0 = (p : ZMod (p ^ 2)) * H_lift := by
    have h0 : π (H0 - H_lift) = 0 := by rw [map_sub, hπH0, hπH, sub_self]
    obtain ⟨c, hc⟩ := (zmod_castHom_eq_zero_iff _).mp h0
    linear_combination (p : ZMod (p ^ 2)) * hc + c * hp2z
  -- So 2 * (2^(p-1) - 1) = -p * H0 in ZMod (p^2)!
  have hLehmer0 : (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ (p - 1) - 1) = -(p : ZMod (p ^ 2)) * H0 := by
    linear_combination hLehmer + hpH_eq
  -- Express (2^(p-1) - 1) = -p * inv2 * H0
  have h2pm1 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ * H0 := by
    have h := congrArg ((2 : ZMod (p ^ 2))⁻¹ * ·) hLehmer0
    have hmul : (2 : ZMod (p ^ 2))⁻¹ * ((2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ (p - 1) - 1)) =
        (2 : ZMod (p ^ 2)) ^ (p - 1) - 1 := by
      rw [← mul_assoc, mul_comm (2 : ZMod (p ^ 2))⁻¹, h2inv, one_mul]
    rw [hmul] at h
    linear_combination h
  -- Express 2^(N - h) = 2^(p*h) = leg2 p in ZMod (p^2)!
  have h2ph : (2 : ZMod (p ^ 2)) ^ (p * h) = leg2 p := by
    obtain ⟨c, hc⟩ := two_pow_h_sub_leg2_dvd (p := p) hp2
    rw [mul_comm, pow_mul, hc]
    -- (leg2 p + p * c)^p = (leg2 p)^p + p * (p*c) * ... = (leg2 p)^p = leg2 p (since p odd & leg2^2 = 1)!
    rw [add_pow]
    have hzero : ∀ m ∈ Finset.range (p + 1), m ≠ p →
        (leg2 p) ^ m * ((p : ZMod (p ^ 2)) * c) ^ (p - m) * (p.choose m : ZMod (p ^ 2)) = 0 := by
      intro m hm hmp
      have hmp' : m < p := by have := Finset.mem_range.mp hm; omega
      by_cases hm1 : p - m = 1
      · have hmeq : m = p - 1 := by omega
        subst hmeq
        rw [hm1, pow_one, show p.choose (p - 1) = p by
          rw [← Nat.choose_symm (Nat.sub_le p 1), Nat.sub_sub_self hp.pos, Nat.choose_one_right]]
        linear_combination (leg2 p) ^ (p - 1) * c * hp2z
      · have hk2 : 2 ≤ p - m := by omega
        have hp_pow : ((p : ZMod (p ^ 2)) * c) ^ (p - m) = 0 := by
          rw [mul_pow, show p - m = (p - m - 2) + 2 by omega, pow_add, hp2z, mul_zero, zero_mul]
        rw [hp_pow, mul_zero, zero_mul]
    rw [Finset.sum_eq_single p (fun m hm hne => hzero m hm hne) (by simp)]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    calc (leg2 p) ^ p = (leg2 p) ^ (2 * h + 1) := congrArg (leg2 p ^ ·) h2h.symm
      _ = ((leg2 p) ^ 2) ^ h * leg2 p := by rw [pow_succ _ (2 * h), pow_mul _ 2 h]
      _ = leg2 p := by rw [leg2_sq hp2, one_pow, one_mul]
  -- Compute C(p-1, h) = (-1)^h * (1 - p * H0) in ZMod (p^2)!
  have hCh_eq : ((p - 1).choose h : ZMod (p ^ 2)) = (-1 : ZMod (p ^ 2)) ^ h * (1 - (p : ZMod (p ^ 2)) * H0) := by
    have hnat : (p - 1).choose h * h.factorial = ∏ r ∈ Finset.range h, (p - (r + 1)) := by
      have hd := Nat.descFactorial_eq_factorial_mul_choose (p - 1) h
      rw [mul_comm] at hd
      rw [← hd, Nat.descFactorial_eq_prod_range]
      refine Finset.prod_congr rfl fun r hr => ?_
      have : r < h := Finset.mem_range.mp hr; omega
    have hq := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
    rw [Nat.cast_mul, Nat.cast_prod] at hq
    have hneg : (∏ r ∈ Finset.range h, ((p - (r + 1) : ℕ) : ZMod (p ^ 2))) =
        (-1 : ZMod (p ^ 2)) ^ h *
          ∏ r ∈ Finset.range h, ((-1 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + ((r + 1 : ℕ) : ZMod (p ^ 2))) := by
      rw [show (-1 : ZMod (p ^ 2)) ^ h = ∏ _r ∈ Finset.range h, (-1 : ZMod (p ^ 2)) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have : r < h := Finset.mem_range.mp hr
      have h1 : (p - (r + 1)) + (r + 1) = p := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h1
      push_cast at hc ⊢
      linear_combination hc
    rw [hneg, prod_half_block_p_zmod_sq hp2 (-1 : ZMod (p ^ 2))] at hq
    have hu := isUnit_factorial_zmod_sq hp (by omega : h < p)
    apply hu.mul_right_cancel
    rw [hq]; ring
  -- Compute (-1)^h * ((1 + 2a)*termF2 0 - 2a*termF1 0) = 1 + 5*a*p*H0!
  have hRHS_fac : (-1 : ZMod (p ^ 2)) ^ h *
      ((1 + 2 * (a : ZMod (p ^ 2))) * termF2 p 0 - 2 * (a : ZMod (p ^ 2)) * termF1 p 0) =
      1 + 5 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0 := by
    have ht1 : termF1 p 0 = (-1 : ZMod (p ^ 2)) ^ h * (2 : ZMod (p ^ 2)) ^ (p - 1) *
        ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 := by
      simp only [termF1, poch, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero,
        Nat.cast_one, mul_one]
      rw [ZMod.mul_inv_of_unit (1 : ZMod (p ^ 2)) isUnit_one, mul_one]
      rw [show (-4 : ZMod (p ^ 2)) = (-1 : ZMod (p ^ 2)) * 2 ^ 2 by ring, mul_pow, ← pow_mul,
        show 2 * (p / 2) = p - 1 by omega]
    have ht2 : termF2 p 0 = (-1 : ZMod (p ^ 2)) ^ h := by
      simp only [termF2, termS, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one,
        one_pow, pow_zero, mul_one]
      rfl
    have hneg_sq : ((-1 : ZMod (p ^ 2)) ^ h) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; norm_num
    rw [ht1, ht2, hCh_eq, h2pm1]
    have h1_prod : (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ * H0) *
        (1 - (p : ZMod (p ^ 2)) * H0) ^ 2 =
        1 - 5 * (2 : ZMod (p ^ 2))⁻¹ * (p : ZMod (p ^ 2)) * H0 := by
      have h5 : (5 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 2 + (2 : ZMod (p ^ 2))⁻¹ := by
        linear_combination 2 * h2inv
      rw [h5]
      linear_combination (H0 ^ 2 * (1 + 2 * (2 : ZMod (p ^ 2))⁻¹ -
        (2 : ZMod (p ^ 2))⁻¹ * (p : ZMod (p ^ 2)) * H0)) * hp2z
    have h2_mul : 2 * (5 * (2 : ZMod (p ^ 2))⁻¹) = (5 : ZMod (p ^ 2)) := by
      linear_combination 5 * h2inv
    calc (-1 : ZMod (p ^ 2)) ^ h *
          ((1 + 2 * (a : ZMod (p ^ 2))) * (-1 : ZMod (p ^ 2)) ^ h -
           2 * (a : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ h *
             (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ * H0) *
             ((-1 : ZMod (p ^ 2)) ^ h * (1 - (p : ZMod (p ^ 2)) * H0)) ^ 2))
        = ((-1 : ZMod (p ^ 2)) ^ h) ^ 2 * (1 + 2 * (a : ZMod (p ^ 2)) -
            2 * (a : ZMod (p ^ 2)) * (((-1 : ZMod (p ^ 2)) ^ h) ^ 2 *
              ((1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ * H0) *
               (1 - (p : ZMod (p ^ 2)) * H0) ^ 2))) := by ring
      _ = 1 * (1 + 2 * (a : ZMod (p ^ 2)) -
            2 * (a : ZMod (p ^ 2)) * (1 * (1 - 5 * (2 : ZMod (p ^ 2))⁻¹ * (p : ZMod (p ^ 2)) * H0))) := by
            rw [hneg_sq, h1_prod]
      _ = 1 + (2 * (5 * (2 : ZMod (p ^ 2))⁻¹)) * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0 := by ring
      _ = 1 + 5 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0 := by rw [h2_mul]
  -- Now evaluate LHS binomials and powers of 2!
  have hb1 := binom_central_N_ap_mod_p2 (p := p) (a := a) hp2 ha
  have hb2 : ((2 * N - 2 * (a * p)).choose (2 * (a * p)) : ZMod (p ^ 2)) =
      ((2 * h - 2 * a).choose (2 * a) : ZMod (p ^ 2)) := by
    have h1 : 2 * N - 2 * (a * p) = (p - 2 * a) * p - 1 := by
      have hlt : 2 * a * p < p ^ 2 := by
        calc 2 * a * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
          _ = p ^ 2 := (sq p).symm
      have heq : 2 * (a * p) = 2 * a * p := by ring
      rw [h2N, heq, show (p - 2 * a) * p = p ^ 2 - 2 * a * p by rw [Nat.sub_mul, sq]]; omega
    rw [h1, show 2 * (a * p) = (2 * a) * p by ring]
    simpa [show p - 2 * a - 1 = 2 * h - 2 * a by omega] using
      binom_mul_p_sub_one_mod_p2 (p := p) (A := p - 2 * a) (B := 2 * a) hp2 (by omega)
  have hb3 : ((2 * (a * p)).choose (a * p) : ZMod (p ^ 2)) = ((2 * a).choose a : ZMod (p ^ 2)) := by
    rw [show 2 * (a * p) = (2 * a) * p by ring]
    exact binom_mul_p_mod_p2 (p := p) (A := 2 * a) (B := a) hp2 (by omega)
  -- Express powers of 2⁻¹ and (-1) in LHS:
  -- u0^(a*p) = (-1)^(a*p) * (2⁻¹)^(2*a*p), and (-1)^(a*p) = (-1)^a (since p is odd!)
  -- 16⁻¹^(a*p) * u0^(a*p) = (-1)^a * 16⁻¹^a * u0^a * (2⁻¹)^(6 * a * (p - 1))!
  -- And (2⁻¹)^(6 * a * (p - 1)) = (2^(p-1))⁻¹^(6*a) = (1 + p*inv2*H0)^(6*a) = 1 + 3*a*p*H0!
  have h2inv_pm1 : ((2 : ZMod (p ^ 2))⁻¹) ^ (p - 1) =
      1 + (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ * H0 := by
    have hu : IsUnit ((2 : ZMod (p ^ 2)) ^ (p - 1)) :=
      (isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (p ^ 2))⁻¹, h2inv⟩).pow (p - 1)
    apply hu.mul_left_cancel
    rw [← mul_pow, h2inv, one_pow, h2pm1]
    linear_combination ((2 : ZMod (p ^ 2))⁻¹ ^ 2 * H0 ^ 2) * hp2z
  have h2inv_6a : ((2 : ZMod (p ^ 2))⁻¹) ^ (6 * a * (p - 1)) =
      1 + 3 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0 := by
    rw [mul_comm (6 * a), pow_mul, h2inv_pm1]
    -- (1 + p * x)^n = 1 + n * p * x in ZMod (p^2)!
    have hpow_lin : ∀ (n : ℕ) (x : ZMod (p ^ 2)),
        (1 + (p : ZMod (p ^ 2)) * x) ^ n = 1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * x := by
      intro n x
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ _ n, ihn]
        push_cast
        linear_combination (n : ZMod (p ^ 2)) * x ^ 2 * hp2z
    rw [show (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ * H0 =
      (p : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2))⁻¹ * H0) by ring, hpow_lin (6 * a)]
    push_cast
    linear_combination 3 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0 * h2inv
  have h2inv_N : ((2 : ZMod (p ^ 2))⁻¹) ^ N = leg2 p * ((2 : ZMod (p ^ 2))⁻¹) ^ h := by
    have hu : IsUnit ((2 : ZMod (p ^ 2)) ^ (p * h)) :=
      (isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (p ^ 2))⁻¹, h2inv⟩).pow (p * h)
    apply hu.mul_left_cancel
    rw [hN_eq, show h * p + h = p * h + h by ring, pow_add]
    calc (2 : ZMod (p ^ 2)) ^ (p * h) * (((2 : ZMod (p ^ 2))⁻¹) ^ (p * h) * ((2 : ZMod (p ^ 2))⁻¹) ^ h)
        = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) ^ (p * h) * ((2 : ZMod (p ^ 2))⁻¹) ^ h := by
            rw [mul_pow]; ring
      _ = ((2 : ZMod (p ^ 2))⁻¹) ^ h := by rw [h2inv, one_pow, one_mul]
      _ = (leg2 p) ^ 2 * ((2 : ZMod (p ^ 2))⁻¹) ^ h := by rw [leg2_sq hp2, one_mul]
      _ = (2 : ZMod (p ^ 2)) ^ (p * h) * (leg2 p * ((2 : ZMod (p ^ 2))⁻¹) ^ h) := by
            rw [h2ph]; ring
  have hneg_ap : (-1 : ZMod (p ^ 2)) ^ (a * p) = (-1 : ZMod (p ^ 2)) ^ a := by
    have hsq1 : ((-1 : ZMod (p ^ 2)) ^ a) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (-1 : ZMod (p ^ 2)) ^ (a * p)
        = ((-1 : ZMod (p ^ 2)) ^ a) ^ p := pow_mul _ a p
      _ = ((-1 : ZMod (p ^ 2)) ^ a) ^ (2 * h + 1) := congrArg (((-1 : ZMod (p ^ 2)) ^ a) ^ ·) h2h.symm
      _ = (((-1 : ZMod (p ^ 2)) ^ a) ^ 2) ^ h * (-1 : ZMod (p ^ 2)) ^ a := by
          rw [pow_succ _ (2 * h), pow_mul _ 2 h]
      _ = (-1 : ZMod (p ^ 2)) ^ a := by rw [hsq1, one_pow, one_mul]
  have hprod_H : (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0) *
      (1 + 3 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0) =
      1 + 5 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0 := by
    linear_combination 6 * (a : ZMod (p ^ 2)) ^ 2 * H0 ^ 2 * hp2z
  -- Combine everything!
  rw [hRHS_fac]
  have ha_h : 2 * a ≤ h := ha
  simp only [termCN, h2ap, ha_h, ↓reduceIte, u0]
  have hsub_eq : 2 * N - 2 * (a * p) = p ^ 2 - 1 - 2 * a * p := by
    have : 2 * (a * p) = 2 * a * p := by ring
    omega
  rw [hsub_eq] at hb2 ⊢
  rw [hb1, hb2, hb3, h2inv_N, inv16_eq_pow4_inv2 hp hp2]
  have hu_pow : ∀ k : ℕ, (-((2 : ZMod (p ^ 2))⁻¹ ^ 2)) ^ k =
      (-1 : ZMod (p ^ 2)) ^ k * ((2 : ZMod (p ^ 2))⁻¹) ^ (2 * k) := by
    intro k
    rw [show -((2 : ZMod (p ^ 2))⁻¹ ^ 2) = (-1 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2))⁻¹) ^ 2 by ring,
      mul_pow, ← pow_mul]
  rw [hu_pow (a * p), hu_pow a, hneg_ap]
  have h2pow_comb : (((2 : ZMod (p ^ 2))⁻¹) ^ 4) ^ (a * p) * ((2 : ZMod (p ^ 2))⁻¹) ^ (2 * (a * p)) =
      (((2 : ZMod (p ^ 2))⁻¹) ^ 4) ^ a * ((2 : ZMod (p ^ 2))⁻¹) ^ (2 * a) *
        ((2 : ZMod (p ^ 2))⁻¹) ^ (6 * a * (p - 1)) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    have h1 : 1 ≤ p := hp.pos
    zify [h1]; ring
  calc ((-1 : ZMod (p ^ 2)) ^ h * ((2 * h - 2 * a).choose (h - a) : ZMod (p ^ 2)) *
          (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0) *
        ((2 * h - 2 * a).choose (2 * a) : ZMod (p ^ 2)) *
        ((2 * a).choose a : ZMod (p ^ 2))) *
        (leg2 p * ((2 : ZMod (p ^ 2))⁻¹) ^ h) * (((2 : ZMod (p ^ 2))⁻¹) ^ 4) ^ (a * p) *
        ((-1 : ZMod (p ^ 2)) ^ a * ((2 : ZMod (p ^ 2))⁻¹) ^ (2 * (a * p)))
      = r0 * ((((2 * h - 2 * a).choose (h - a) : ZMod (p ^ 2)) *
          ((2 * h - 2 * a).choose (2 * a) : ZMod (p ^ 2)) * ((2 * a).choose a : ZMod (p ^ 2))) *
          ((2 : ZMod (p ^ 2))⁻¹) ^ h) * (-1 : ZMod (p ^ 2)) ^ a *
        ((((2 : ZMod (p ^ 2))⁻¹) ^ 4) ^ (a * p) * ((2 : ZMod (p ^ 2))⁻¹) ^ (2 * (a * p))) *
        (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0) := by simp only [r0]; ring
    _ = r0 * ((((2 * h - 2 * a).choose (h - a) : ZMod (p ^ 2)) *
          ((2 * h - 2 * a).choose (2 * a) : ZMod (p ^ 2)) * ((2 * a).choose a : ZMod (p ^ 2))) *
          ((2 : ZMod (p ^ 2))⁻¹) ^ h * (((2 : ZMod (p ^ 2))⁻¹) ^ 4) ^ a) *
        ((-1 : ZMod (p ^ 2)) ^ a * ((2 : ZMod (p ^ 2))⁻¹) ^ (2 * a)) *
        ((1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0) *
          (1 + 3 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H0)) := by
          rw [h2pow_comb, h2inv_6a]; ring
    _ = _ := by rw [hprod_H]

/-- Step-in-$b$ exact formula for `termCN p N (a * p + b)` for ALL $0 \le a \le \lfloor h/2 \rfloor$
and ALL $0 \le b \le h$:
`termCN p N (a * p + b) * u0^(a * p + b) = r0 * termCN p h a * u0^a * (-1)^h * ((1 + 2a) termF2 b - 2a termF1 b) * u0^b`. -/
lemma termCN_N_ap_add_b {p a b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 2 * a ≤ p / 2) (hb : b ≤ p / 2) :
    let h := p / 2
    let N := (p ^ 2 - 1) / 2
    let u0 : ZMod (p ^ 2) := -((2 : ZMod (p ^ 2))⁻¹ ^ 2)
    let r0 : ZMod (p ^ 2) := (-1 : ZMod (p ^ 2)) ^ h * leg2 p
    termCN p N (a * p + b) * u0 ^ (a * p + b) =
      r0 * termCN p h a * u0 ^ a *
        ((-1 : ZMod (p ^ 2)) ^ h *
          ((1 + 2 * (a : ZMod (p ^ 2))) * termF2 p b - 2 * (a : ZMod (p ^ 2)) * termF1 p b)) *
        u0 ^ b := by
  intro h N u0 r0
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have hp2_eq : p ^ 2 = 2 * (h * p + h) + 1 := by nlinarith
  have hN_eq : N = h * p + h := by omega
  have h2N : 2 * N = p ^ 2 - 1 := by omega
  have hp2z := p_sq_eq_zero_zmod_sq p
  set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  induction b with
  | zero =>
    simpa [pow_zero, mul_one] using termCN_N_mul_p (p := p) (a := a) hp2 ha
  | succ b ih =>
    have ihb := ih (by omega)
    by_cases hleN_b : 2 * (a * p + (b + 1)) ≤ N
    · -- Main case: 2 * (a*p + b + 1) ≤ N, so 4 * (a*p + b) + 4 ≤ p^2!
      have hmn : a * p + b + 1 ≤ N := by omega
      have hstepN := termCN_step (n := N) (m := a * p + b) hp hp2 hmn
      have hleN : 4 * (a * p + b) + 4 ≤ p ^ 2 := by omega
      have hdenN : ((2 * N - 2 * (a * p + b) - 1 : ℕ) : ZMod (p ^ 2)) ^ 2 =
          4 * (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 2 := by
        have hnat : (2 * N - 2 * (a * p + b) - 1) + 2 * (b + 1 + a * p) = p ^ 2 := by omega
        have hq := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
        push_cast at hq
        rw [hp2z] at hq
        have hlin : ((2 * N - 2 * (a * p + b) - 1 : ℕ) : ZMod (p ^ 2)) =
            -2 * (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
          push_cast; linear_combination hq
        rw [hlin]; ring
      have hnumN : ∀ j ≤ 3, ((2 * N - 4 * (a * p + b) - j : ℕ) : ZMod (p ^ 2)) =
          -(4 * (b : ZMod (p ^ 2)) + ((j + 1 : ℕ) : ZMod (p ^ 2)) + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
        intro j hj
        have h4ap : 4 * (a * p + b) = 4 * a * p + 4 * b := by ring
        have hnat : (2 * N - 4 * (a * p + b) - j) + (4 * b + (j + 1) + 4 * a * p) = p ^ 2 := by omega
        have hq := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
        push_cast at hq
        rw [hp2z] at hq
        push_cast; linear_combination hq
      have hnumN0 : ((2 * N - 4 * (a * p + b) : ℕ) : ZMod (p ^ 2)) =
          -(4 * (b : ZMod (p ^ 2)) + ((1 : ℕ) : ZMod (p ^ 2)) + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
        simpa only [Nat.sub_zero, Nat.zero_add] using hnumN 0 (by omega)
      rw [hdenN, hnumN0, hnumN 1 (by omega), hnumN 2 (by omega), hnumN 3 (by omega)] at hstepN
      simp only [Nat.cast_one] at hstepN
      have hstepN' : termCN p N (a * p + (b + 1)) * (256 : ZMod (p ^ 2)) *
            (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4 =
          termCN p N (a * p + b) *
            ((4 * (b : ZMod (p ^ 2)) + 1 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 2 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 3 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) := by
        rw [show a * p + (b + 1) = a * p + b + 1 by omega]
        have hcast_m : ((a * p + b + 1 : ℕ) : ZMod (p ^ 2)) =
            ((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          push_cast; ring
        rw [hcast_m] at hstepN
        linear_combination hstepN
      -- Now cancel unit 256 * (b + 1 + a*p)^4!
      have hu_b1 : IsUnit (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
        have := isUnit_add_p_mul_zmod_sq (b := (a : ZMod (p ^ 2)))
          (isUnit_natCast_zmod_sq hp (show 0 < b + 1 by omega) (show b + 1 < p by omega))
        convert this using 1; ring
      have hu_den : IsUnit ((256 : ZMod (p ^ 2)) *
          (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4) :=
        (isUnit_256_zmod_sq hp hp2).mul (hu_b1.pow 4)
      apply hu_den.mul_right_cancel
      -- Show R(a, b+1) * 256*(b+1+ap)^4 = R(a, b) * ∏(4b+j+4ap)!
      let R : ℕ → ZMod (p ^ 2) := fun k =>
        (1 + 2 * (a : ZMod (p ^ 2))) * termF2 p k - 2 * (a : ZMod (p ^ 2)) * termF1 p k
      have hR_step : R (b + 1) * (256 : ZMod (p ^ 2)) *
            (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4 =
          R b *
            ((4 * (b : ZMod (p ^ 2)) + 1 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 2 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 3 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) := by
        have hs1 := termF1_step (m := b) hp hp2 hb
        have hs2 := termF2_step (m := b) hp hp2
        set b1 : ZMod (p ^ 2) := ((b + 1 : ℕ) : ZMod (p ^ 2))
        set a1 : ZMod (p ^ 2) := 4 * (b : ZMod (p ^ 2)) + 1
        set a2 : ZMod (p ^ 2) := 4 * (b : ZMod (p ^ 2)) + 2
        set a3 : ZMod (p ^ 2) := 4 * (b : ZMod (p ^ 2)) + 3
        set a4 : ZMod (p ^ 2) := 4 * (b : ZMod (p ^ 2)) + 4
        set U1 : ZMod (p ^ 2) := 256 * b1 ^ 3
        set V1 : ZMod (p ^ 2) := a1*a2*a3 + a1*a2*a4 + a1*a3*a4 + a2*a3*a4
        have hU_m2 : (256 : ZMod (p ^ 2)) * b1 ^ 2 * (b1 - (p : ZMod (p ^ 2))) ^ 2 =
            256 * b1 ^ 4 - 2 * (p : ZMod (p ^ 2)) * U1 := by
          simp only [U1]; linear_combination 256 * b1 ^ 2 * hp2z
        have hU_p4a : (256 : ZMod (p ^ 2)) * (b1 + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4 =
            256 * b1 ^ 4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * U1 := by
          simp only [U1]
          linear_combination 256 * (a : ZMod (p ^ 2)) ^ 2 *
            (6 * b1 ^ 2 + 4 * b1 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) +
              (a : ZMod (p ^ 2)) ^ 2 * (p : ZMod (p ^ 2)) ^ 2) * hp2z
        have hV_m2 : (a1 - 2 * (p : ZMod (p ^ 2))) * (a2 - 2 * (p : ZMod (p ^ 2))) *
            (a3 - 2 * (p : ZMod (p ^ 2))) * (a4 - 2 * (p : ZMod (p ^ 2))) =
            a1 * a2 * a3 * a4 - 2 * (p : ZMod (p ^ 2)) * V1 := by
          simp only [V1]
          linear_combination (4 * (a1*a2 + a1*a3 + a1*a4 + a2*a3 + a2*a4 + a3*a4) -
            8 * (p : ZMod (p ^ 2)) * (a1 + a2 + a3 + a4) + 16 * (p : ZMod (p ^ 2)) ^ 2) * hp2z
        have hV_p4a : (a1 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (a2 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (a3 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (a4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
            a1 * a2 * a3 * a4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * V1 := by
          simp only [V1]
          linear_combination (16 * (a : ZMod (p ^ 2)) ^ 2 * (a1*a2 + a1*a3 + a1*a4 + a2*a3 + a2*a4 + a3*a4) +
            64 * (a : ZMod (p ^ 2)) ^ 3 * (p : ZMod (p ^ 2)) * (a1 + a2 + a3 + a4) +
            256 * (a : ZMod (p ^ 2)) ^ 4 * (p : ZMod (p ^ 2)) ^ 2) * hp2z
        have hs1' : termF1 p (b + 1) * (256 * b1 ^ 4 - 2 * (p : ZMod (p ^ 2)) * U1) =
            termF1 p b * (a1 * a2 * a3 * a4 - 2 * (p : ZMod (p ^ 2)) * V1) := by
          rw [← hU_m2, ← hV_m2]; linear_combination hs1
        have hs2' : termF2 p (b + 1) * (256 * b1 ^ 4) = termF2 p b * (a1 * a2 * a3 * a4) := by
          linear_combination hs2
        have hp_R_eq : ∀ k ≤ h, (p : ZMod (p ^ 2)) * R k = (p : ZMod (p ^ 2)) * termF1 p k := by
          intro k hk
          have hall := termF1_add_termF2_eq_two_termF3 hp2 k hk
          by_cases h2k : 2 * k ≤ h
          · obtain ⟨hmod, _⟩ := hall.2.2.1 h2k
            obtain ⟨d, hd⟩ := (zmod_castHom_eq_zero_iff _).mp hmod
            have hdiff : termF2 p k - termF1 p k = -2 * (p : ZMod (p ^ 2)) * d := by
              linear_combination -hall.2.1 - 2 * hd
            simp only [R]
            linear_combination (1 + 2 * (a : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) * hdiff +
              (-2 * d * (1 + 2 * (a : ZMod (p ^ 2)))) * hp2z
          · have hmod := hall.2.2.2 (by omega)
            obtain ⟨d, hd⟩ := (zmod_castHom_eq_zero_iff _).mp hmod
            have ht3 : termF3 p k = 0 := by simp [termF3, termCN, show ¬ (2 * k ≤ p / 2) by omega]
            have ht1 : termF1 p k = -(p : ZMod (p ^ 2)) * d := by
              rw [ht3, mul_zero] at hall; linear_combination hall.2.1 - hd
            simp only [R]
            rw [hd, ht1]
            linear_combination ((1 + 4 * (a : ZMod (p ^ 2))) * d + d) * hp2z
        have hL_eq : R (b + 1) * (256 * (b1 + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4) =
            (1 + 2 * (a : ZMod (p ^ 2))) * (termF2 p (b + 1) * (256 * b1 ^ 4)) -
            2 * (a : ZMod (p ^ 2)) * (termF1 p (b + 1) * (256 * b1 ^ 4 - 2 * (p : ZMod (p ^ 2)) * U1)) := by
          rw [hU_p4a]
          have h1 := hp_R_eq (b + 1) hb
          simp only [R] at h1 ⊢
          linear_combination 4 * (a : ZMod (p ^ 2)) * U1 * h1
        have hR_eq : R b * ((a1 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (a2 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (a3 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (a4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) =
            (1 + 2 * (a : ZMod (p ^ 2))) * (termF2 p b * (a1 * a2 * a3 * a4)) -
            2 * (a : ZMod (p ^ 2)) * (termF1 p b * (a1 * a2 * a3 * a4 - 2 * (p : ZMod (p ^ 2)) * V1)) := by
          rw [hV_p4a]
          have h1 := hp_R_eq b (by omega)
          simp only [R] at h1 ⊢
          linear_combination 4 * (a : ZMod (p ^ 2)) * V1 * h1
        rw [mul_assoc (R (b + 1)), hL_eq, hs2', hs1', ← hR_eq]
      -- Combine hstepN', ihb, and hR_step!
      rw [show a * p + (b + 1) = (a * p + b) + 1 by omega, pow_succ u0 (a * p + b), pow_succ u0 b]
      calc termCN p N (a * p + b + 1) * (u0 ^ (a * p + b) * u0) *
            (256 * (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4)
          = (termCN p N (a * p + (b + 1)) * 256 *
              (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4) *
              u0 ^ (a * p + b) * u0 := by rw [show a * p + (b + 1) = a * p + b + 1 by omega]; ring
        _ = (termCN p N (a * p + b) * u0 ^ (a * p + b)) * u0 *
            ((4 * (b : ZMod (p ^ 2)) + 1 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 2 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 3 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
             (4 * (b : ZMod (p ^ 2)) + 4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) := by
            rw [hstepN']; ring
        _ = r0 * termCN p h a * u0 ^ a * (-1 : ZMod (p ^ 2)) ^ h * u0 ^ b * u0 *
            (R b *
              ((4 * (b : ZMod (p ^ 2)) + 1 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
               (4 * (b : ZMod (p ^ 2)) + 2 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
               (4 * (b : ZMod (p ^ 2)) + 3 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
               (4 * (b : ZMod (p ^ 2)) + 4 + 4 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))))) := by
            rw [ihb]; simp only [R]; ring
        _ = r0 * termCN p h a * u0 ^ a * (-1 : ZMod (p ^ 2)) ^ h * u0 ^ b * u0 *
            (R (b + 1) * 256 *
              (((b + 1 : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 4) := by
            rw [← hR_step]
        _ = _ := by simp only [R]; ring
    · -- Overflow case: 2 * (a*p + b + 1) > N, which forces 2*a = h and 2*(b+1) > h, so BOTH sides are 0!
      have h2a_eq : 2 * a = h := by
        by_contra hne
        have hlt : 2 * a + 1 ≤ h := by omega
        have hmul : (2 * a + 1) * p ≤ h * p := Nat.mul_le_mul_right p hlt
        have hmul' : 2 * (a * p) + p ≤ h * p := by linarith
        have hb' : 2 * (b + 1) ≤ p + h := by omega
        have : 2 * (a * p + (b + 1)) ≤ N := by omega
        exact hleN_b this
      have h2b_gt : h < 2 * (b + 1) := by
        have h1 : 2 * (a * p) = h * p := by
          calc 2 * (a * p) = (2 * a) * p := by ring
            _ = h * p := by rw [h2a_eq]
        omega
      have hLHS : termCN p N (a * p + (b + 1)) = 0 := by simp [termCN, hleN_b]
      have hall := termF1_add_termF2_eq_two_termF3 hp2 (b + 1) hb
      have ht3 : termF3 p (b + 1) = 0 := by simp [termF3, termCN, show ¬ (2 * (b + 1) ≤ p / 2) by omega]
      have hmod := hall.2.2.2 (show p / 2 < 2 * (b + 1) by omega)
      obtain ⟨d, hd⟩ := (zmod_castHom_eq_zero_iff _).mp hmod
      have ht1 : termF1 p (b + 1) = -(p : ZMod (p ^ 2)) * d := by
        rw [ht3, mul_zero] at hall; linear_combination hall.2.1 - hd
      have h14a : (1 + 4 * (a : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) := by
        have hnat : 1 + 4 * a = p := by omega
        simpa using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
      have hR0 : (1 + 2 * (a : ZMod (p ^ 2))) * termF2 p (b + 1) -
          2 * (a : ZMod (p ^ 2)) * termF1 p (b + 1) = 0 := by
        rw [hd, ht1]
        linear_combination d * (p : ZMod (p ^ 2)) * h14a + d * hp2z
      rw [hLHS, zero_mul, hR0, mul_zero, mul_zero, zero_mul]

/-- Tail vanishing in `ZMod (p ^ 2)`: for $m \le N / 2$ with $m \bmod p > h$,
`termCN p N m = 0` in `ZMod (p ^ 2)` (via Legendre's formula `padicValNat_factorial` for $n < p^2$). -/
lemma termCN_N_eq_zero_of_mod_gt {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 2 * m ≤ (p ^ 2 - 1) / 2) (hmod : p / 2 < m % p) :
    termCN p ((p ^ 2 - 1) / 2) m = 0 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  set N := (p ^ 2 - 1) / 2
  have h2h : 2 * h + 1 = p := by omega
  have hp2_eq : p ^ 2 = 2 * (h * p + h) + 1 := by nlinarith
  have hN_eq : N = h * p + h := by omega
  have h2N : 2 * N = p ^ 2 - 1 := by omega
  simp only [termCN, hm, ↓reduceIte]
  -- Show p^2 ∣ C(2N-2m, N-m) * C(2N-2m, 2m) * C(2m, m) via padicValNat!
  set P := (2 * N - 2 * m).choose (N - m) * (2 * N - 2 * m).choose (2 * m) * (2 * m).choose m
  have hP_pos : 0 < P := by
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
    · exact Nat.choose_pos (by omega)
    · exact Nat.choose_pos (by omega)
    · exact Nat.choose_pos (by omega)
  have hvp_fac : ∀ n < p ^ 2, padicValNat p n.factorial = n / p := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [padicValNat_factorial (b := 2) (Nat.log_lt_of_lt_pow hn0 hn),
        show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  have hvp_eq : padicValNat p P +
      (2 * ((N - m) / p) + (2 * N - 4 * m) / p + 2 * (m / p)) =
      2 * ((2 * N - 2 * m) / p) := by
    -- P * (N-m)!^2 * (2N-4m)! * m!^2 = (2N-2m)!^2
    have h1 := Nat.choose_mul_factorial_mul_factorial (show N - m ≤ 2 * N - 2 * m by omega)
    rw [show 2 * N - 2 * m - (N - m) = N - m by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 2 * N - 2 * m by omega)
    rw [show 2 * N - 2 * m - 2 * m = 2 * N - 4 * m by omega] at h2
    have h3 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h3
    have hid : P * ((N - m).factorial ^ 2 * (2 * N - 4 * m).factorial * m.factorial ^ 2) * (2 * m).factorial =
        (2 * N - 2 * m).factorial ^ 2 * (2 * m).factorial := by
      calc P * ((N - m).factorial ^ 2 * (2 * N - 4 * m).factorial * m.factorial ^ 2) * (2 * m).factorial
          = ((2 * N - 2 * m).choose (N - m) * (N - m).factorial * (N - m).factorial) *
            ((2 * N - 2 * m).choose (2 * m) * (2 * m).factorial * (2 * N - 4 * m).factorial) *
            ((2 * m).choose m * m.factorial * m.factorial) := by simp only [P]; ring
        _ = (2 * N - 2 * m).factorial * (2 * N - 2 * m).factorial * (2 * m).factorial := by rw [h1, h2, h3]
        _ = _ := by ring
    have hid' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2 * m)) hid
    have hvp := congrArg (padicValNat p) hid'
    have hne1 : (N - m).factorial ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.factorial_ne_zero _)
    have hne2 : (2 * N - 4 * m).factorial ≠ 0 := Nat.factorial_ne_zero _
    have hne3 : m.factorial ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.factorial_ne_zero _)
    rw [padicValNat.mul hP_pos.ne' (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
      padicValNat.mul (mul_ne_zero hne1 hne2) hne3,
      padicValNat.mul hne1 hne2,
      sq, sq, sq,
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      hvp_fac (N - m) (by omega),
      hvp_fac (2 * N - 4 * m) (by omega),
      hvp_fac m (by omega),
      hvp_fac (2 * N - 2 * m) (by omega)] at hvp
    omega
  -- Compute quotients by p for m = a*p + b with h < b < p!
  set a := m / p
  set b := m % p
  have hm_eq : m = a * p + b := by rw [mul_comm]; exact (Nat.div_add_mod m p).symm
  have hb_lt : b < p := Nat.mod_lt m hp.pos
  have ha_le : 2 * a ≤ h := by
    by_contra hgt
    have h1 : (h + 1) * p ≤ (2 * a) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (2 * a) * p = 2 * (a * p) := by ring
    have h3 : (h + 1) * p = h * p + p := by ring
    omega
  have hq1 : (N - m) / p = h - a - 1 := by
    have hdiv : N - m = (p + h - b) + (h - a - 1) * p := by
      have : a + 1 ≤ h := by omega
      have h1 : (h - a - 1) * p + p = (h - a) * p := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show h - a - 1 + 1 = h - a by omega]
      rw [hN_eq, hm_eq]
      have h2 : a * p ≤ h * p := Nat.mul_le_mul_right p (by omega)
      have h3 : (h - a) * p = h * p - a * p := Nat.sub_mul h a p
      omega
    rw [hdiv, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hq2 : (2 * N - 2 * m) / p = 2 * h - 2 * a - 1 := by
    have hdiv : 2 * N - 2 * m = (2 * p - 1 - 2 * b) + (2 * h - 2 * a - 1) * p := by
      have h1 : (2 * h - 2 * a - 1) * p + 2 * p = (2 * h - 2 * a + 1) * p := by
        rw [← add_mul, show (2 * h - 2 * a - 1) + 2 = 2 * h - 2 * a + 1 by omega]
      have h2 : (2 * h - 2 * a + 1) * p + (2 * a) * p = p ^ 2 := by
        rw [← add_mul, show (2 * h - 2 * a + 1) + 2 * a = p by omega, sq]
      have h3 : 2 * (a * p + b) = (2 * a) * p + 2 * b := by ring
      rw [h2N, hm_eq, h3]
      omega
    rw [hdiv, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hq3 : (2 * N - 4 * m) / p ≤ 2 * h - 4 * a - 2 := by
    have h4a_lt : 4 * a + 1 ≤ 2 * h := by
      by_contra hge
      have h1 : (2 * h) * p ≤ (4 * a) * p := Nat.mul_le_mul_right p (by omega)
      have h2 : 4 * m = (4 * a) * p + 4 * b := by rw [hm_eq]; ring
      have h3 : 2 * N = (2 * h) * p + 2 * h := by rw [hN_eq]; ring
      omega
    have hlt : 2 * N - 4 * m < (2 * h - 4 * a - 1) * p := by
      have h1 : (2 * h - 4 * a - 1) * p + (4 * a) * p + p = (2 * h) * p := by
        rw [← add_mul, show (2 * h - 4 * a - 1) + 4 * a = 2 * h - 1 by omega,
          ← Nat.succ_mul, Nat.succ_eq_add_one, show 2 * h - 1 + 1 = 2 * h by omega]
      have h2 : 4 * m = (4 * a) * p + 4 * b := by rw [hm_eq]; ring
      have h3 : 2 * N = (2 * h) * p + 2 * h := by rw [hN_eq]; ring
      omega
    have hlt' : 2 * N - 4 * m < p * (2 * h - 4 * a - 1) := by rw [mul_comm p]; exact hlt
    have hdiv : (2 * N - 4 * m) / p < 2 * h - 4 * a - 1 := Nat.div_lt_of_lt_mul hlt'
    omega
  have hvp_ge2 : 2 ≤ padicValNat p P := by
    have h4a_le : 4 * a + 2 ≤ 2 * h := by
      by_contra hge
      have h1 : (2 * h) * p ≤ (4 * a) * p := Nat.mul_le_mul_right p (by omega)
      have h2 : 4 * m = (4 * a) * p + 4 * b := by rw [hm_eq]; ring
      have h3 : 2 * N = (2 * h) * p + 2 * h := by rw [hN_eq]; ring
      omega
    rw [hq1, hq2] at hvp_eq
    omega
  have hdvd : p ^ 2 ∣ P := by
    rw [padicValNat_dvd_iff_le hP_pos.ne']
    exact hvp_ge2
  have hzero : (P : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff P (p ^ 2)).mpr hdvd
  simp only [P, Nat.cast_mul] at hzero
  rw [hzero, zero_mul, zero_mul]

/-- **Universal Identity #2 (Granville–Lucas at $N = (p^2 - 1)/2$):**
For every odd prime $p$, setting $h = (p-1)/2$, $N = (p^2-1)/2$, and $u_0 = -1/4$ in `ZMod (p ^ 2)`,
$$C_N(u_0) - \left(\frac{2}{p}\right) C_h(u_0) F_3(u_0)
  = \left(\frac{2}{p}\right)\bigl(C_h(u_0) + 4 u_0 C_h'(u_0)\bigr)\bigl(F_2(u_0) - F_3(u_0)\bigr).$$ -/
theorem polyC_N_neg_inv4_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let h := p / 2
    let N := (p ^ 2 - 1) / 2
    let u0 : ZMod (p ^ 2) := -((2 : ZMod (p ^ 2))⁻¹ ^ 2)
    polyC p N u0 - leg2 p * polyC p h u0 * polyF3 p u0 =
      leg2 p * (polyC p h u0 + 4 * polyCDeriv p h u0) * (polyF2 p u0 - polyF3 p u0) := by
  intro h N u0
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have hN_eq : N = h * p + h := by
    have : p ^ 2 = 2 * (h * p + h) + 1 := by nlinarith
    omega
  set r0 : ZMod (p ^ 2) := (-1 : ZMod (p ^ 2)) ^ h * leg2 p
  -- First show polyC p N u0 = ∑ a ∈ range (h/2 + 1), ∑ b ∈ range (h + 1), termCN p N (a*p + b) * u0^(a*p + b)!
  have hsum_split : polyC p N u0 =
      ∑ a ∈ Finset.range (h / 2 + 1), ∑ b ∈ Finset.range (h + 1),
        termCN p N (a * p + b) * u0 ^ (a * p + b) := by
    unfold polyC
    -- Expand range (N/2 + 1) into range ((h/2 + 1) * p) since any extra term has 2*m > N (termCN = 0)!
    have hsub1 : Finset.range (N / 2 + 1) ⊆ Finset.range ((h / 2 + 1) * p) := by
      intro m hm
      rw [Finset.mem_range] at hm ⊢
      have : N / 2 < (h / 2 + 1) * p := by
        rw [hN_eq]
        have h1 : 2 * (h / 2 + 1) ≥ h + 1 := by omega
        have h2 : 2 * ((h * p + h) / 2) ≤ h * p + h := by omega
        nlinarith [hp.pos]
      omega
    rw [Finset.sum_subset hsub1 (by
      intro m _ hnot
      rw [Finset.mem_range] at hnot
      simp [termCN, show ¬ (2 * m ≤ N) by omega])]
    -- Reindex ∑_{m < (h/2 + 1) * p} = ∑_{a < h/2 + 1} ∑_{b < p} f(a * p + b)
    have hprod_sum : ∀ (K : ℕ) (f : ℕ → ZMod (p ^ 2)),
        ∑ m ∈ Finset.range (K * p), f m =
          ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range p, f (a * p + b) := by
      intro K f
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Nat.succ_mul, Finset.sum_range_add, ihK, Finset.sum_range_succ]
    rw [hprod_sum (h / 2 + 1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ h / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsub_b : Finset.range (h + 1) ⊆ Finset.range p := by
      intro b hb; rw [Finset.mem_range] at hb ⊢; omega
    rw [← Finset.sum_subset hsub_b]
    intro b hb hnot
    rw [Finset.mem_range] at hb hnot
    by_cases hle : 2 * (a * p + b) ≤ N
    · have hmod : (a * p + b) % p = b := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
      rw [termCN_N_eq_zero_of_mod_gt hp2 hle (by rw [hmod]; omega), zero_mul]
    · simp [termCN, hle]
  rw [hsum_split]
  -- Substitute termCN_N_ap_add_b in every term!
  have hsubst : ∑ a ∈ Finset.range (h / 2 + 1), ∑ b ∈ Finset.range (h + 1),
        termCN p N (a * p + b) * u0 ^ (a * p + b) =
      ∑ a ∈ Finset.range (h / 2 + 1), ∑ b ∈ Finset.range (h + 1),
        r0 * termCN p h a * u0 ^ a *
          ((-1 : ZMod (p ^ 2)) ^ h *
            ((1 + 2 * (a : ZMod (p ^ 2))) * termF2 p b - 2 * (a : ZMod (p ^ 2)) * termF1 p b)) *
          u0 ^ b := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha' : 2 * a ≤ h := by have := Finset.mem_range.mp ha; omega
    have hb' : b ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    exact termCN_N_ap_add_b hp2 ha' hb'
  rw [hsubst]
  -- Factor out sums over a and b!
  have hfac : (∑ a ∈ Finset.range (h / 2 + 1), ∑ b ∈ Finset.range (h + 1),
        r0 * termCN p h a * u0 ^ a *
          ((-1 : ZMod (p ^ 2)) ^ h *
            ((1 + 2 * (a : ZMod (p ^ 2))) * termF2 p b - 2 * (a : ZMod (p ^ 2)) * termF1 p b)) *
          u0 ^ b) =
      leg2 p * (polyC p h u0 * polyF2 p u0 + 2 * polyCDeriv p h u0 * (polyF2 p u0 - polyF1 p u0)) := by
    have hr0_neg : r0 * (-1 : ZMod (p ^ 2)) ^ h = leg2 p := by
      simp only [r0]
      have hneg : ((-1 : ZMod (p ^ 2)) ^ h) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
      linear_combination leg2 p * hneg
    have hinner : ∀ a ∈ Finset.range (h / 2 + 1),
        (∑ b ∈ Finset.range (h + 1),
          r0 * termCN p h a * u0 ^ a *
            ((-1 : ZMod (p ^ 2)) ^ h *
              ((1 + 2 * (a : ZMod (p ^ 2))) * termF2 p b - 2 * (a : ZMod (p ^ 2)) * termF1 p b)) *
            u0 ^ b) =
        leg2 p * (termCN p h a * u0 ^ a * polyF2 p u0 +
          2 * ((a : ZMod (p ^ 2)) * termCN p h a * u0 ^ a) * (polyF2 p u0 - polyF1 p u0)) := by
      intro a _
      unfold polyF1 polyF2
      change ∑ b ∈ Finset.range (h + 1), _ =
        leg2 p * (termCN p h a * u0 ^ a * (∑ m ∈ Finset.range (h + 1), termF2 p m * u0 ^ m) +
          2 * ((a : ZMod (p ^ 2)) * termCN p h a * u0 ^ a) *
            ((∑ m ∈ Finset.range (h + 1), termF2 p m * u0 ^ m) -
             (∑ m ∈ Finset.range (h + 1), termF1 p m * u0 ^ m)))
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      linear_combination termCN p h a * u0 ^ a *
        ((1 + 2 * (a : ZMod (p ^ 2))) * termF2 p b - 2 * (a : ZMod (p ^ 2)) * termF1 p b) * u0 ^ b * hr0_neg
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h2sum : (∑ a ∈ Finset.range (h / 2 + 1),
        2 * ((a : ZMod (p ^ 2)) * termCN p h a * u0 ^ a) * (polyF2 p u0 - polyF1 p u0)) =
        2 * polyCDeriv p h u0 * (polyF2 p u0 - polyF1 p u0) := by
      unfold polyCDeriv
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h2sum]
    rfl
  rw [hfac]
  have hu1 := polyF1_add_polyF2_eq_two_polyF3 (p := p) hp2 u0
  linear_combination -2 * leg2 p * polyCDeriv p h u0 * hu1

end Oeis179524Split
