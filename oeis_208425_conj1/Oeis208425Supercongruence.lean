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

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Supercongruence for OEIS A208425 Conjecture 1

Let $a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k}$.
For every prime $p > 3$ and every positive integer $n$, this file proves Zhi-Wei Sun's
conjecture that $(a(p n) - a(n)) / (p n)^3$ is a $p$-adic integer, i.e.
$$p^{3 v_p(p n)} \mid a(p n) - a(n).$$

The proof has two elementary parts:
1. A gamma-expansion identity valid in any commutative ring $R$,
   $$\sum_{k=0}^n \binom{n}{k}^3 x^k
     = \sum_{j=0}^n \binom{n}{j} \binom{n-j}{j} \binom{n+j}{j} x^j (1 + x)^{n - 2j},$$
   evaluated at a primitive cube root of unity $\omega \in \mathbb{Z}[\omega]$ gives
   $a(n) = \sum_{k=0}^n \binom{n}{k}^3 (-\omega)^n \omega^k$.
2. A self-contained Kazandzidis-type binomial supercongruence in $\mathbb{Z}/q^3\mathbb{Z}$
   ($q = p^{m+1}$): for $p > 3$ prime and $p^m \mid B, C$,
   $$p^{3m + 3 + v_p\binom{B+C}{B}} \mid \binom{p(B+C)}{p B} - \binom{B+C}{B},$$
   which yields termwise divisibility $p^{3 v_p(p n)} \mid \binom{p n}{p j}^3 - \binom{n}{j}^3$
   for all $j$ and $p^{3 v_p(p n)} \mid \binom{p n}{k}^3$ for all $p \nmid k$.
-/

@[expose] public section

namespace Oeis208425Supercongruence

open Finset

/-- The OEIS A208425 sequence $a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k}$. -/
def a208425 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k

/-! ### Part 1: Binomial Gamma-Expansion and Eisenstein Integer Identity -/

private lemma vandermonde_range (m n k : ℕ) :
    (m + n).choose k = ∑ r ∈ Finset.range (k + 1), m.choose r * n.choose (k - r) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma choose_mul_choose_swap (a b c : ℕ) :
    a.choose b * (a - b).choose c = a.choose c * (a - c).choose b := by
  by_cases h : b + c ≤ a
  · have h1 := Nat.choose_mul (n := a) (k := b + c) (s := b) (Nat.le_add_right b c)
    have h2 := Nat.choose_mul (n := a) (k := b + c) (s := c) (Nat.le_add_left c b)
    have hs : (b + c).choose b = (b + c).choose c := by
      rw [← Nat.choose_symm (Nat.le_add_right b c), Nat.add_sub_cancel_left]
    rw [Nat.add_sub_cancel_left] at h1
    rw [Nat.add_sub_cancel] at h2
    rw [← h1, hs, h2]
  · by_cases hba : b ≤ a
    · by_cases hca : c ≤ a
      · rw [Nat.choose_eq_zero_of_lt (by omega : a - b < c),
          Nat.choose_eq_zero_of_lt (by omega : a - c < b), mul_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < c), zero_mul,
          Nat.choose_eq_zero_of_lt (by omega : a - b < c), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < b), zero_mul]
      by_cases hca : c ≤ a
      · rw [Nat.choose_eq_zero_of_lt (by omega : a - c < b), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < c), zero_mul]

private lemma choose_sq_eq_sum (n k : ℕ) (hk : k ≤ n) :
    (n.choose k) ^ 2 =
      ∑ j ∈ Finset.range (k + 1), (n + j).choose j * k.choose j * (n - k).choose j := by
  have h1 : ∀ j ∈ Finset.range (k + 1),
      (n + j).choose j = ∑ r ∈ Finset.range (k + 1), n.choose r * j.choose r := by
    intro j hj
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    rw [vandermonde_range n j j]
    have hsym : ∑ r ∈ Finset.range (j + 1), n.choose r * j.choose (j - r) =
        ∑ r ∈ Finset.range (j + 1), n.choose r * j.choose r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hr)]
    rw [hsym]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjk)) fun r _ hr => ?_
    have hgt : j < r := by
      simp only [Finset.mem_range] at hr
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
  have hstep :
      ∑ j ∈ Finset.range (k + 1), (n + j).choose j * k.choose j * (n - k).choose j =
        ∑ r ∈ Finset.range (k + 1), n.choose r * k.choose r *
          ∑ j ∈ Finset.range (k + 1), (n - k).choose j * (k - r).choose (k - j) := by
    trans ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1),
        n.choose r * (k.choose j * j.choose r) * (n - k).choose j
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [h1 j hj, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Finset.mem_range_succ_iff.mp hr
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
      have hmul : k.choose j * j.choose r = k.choose r * (k - r).choose (k - j) := by
        by_cases hrj : r ≤ j
        · rw [Nat.choose_mul hrj]
          congr 1
          rw [← Nat.choose_symm (by omega : j - r ≤ k - r)]
          congr 1
          omega
        · rw [Nat.choose_eq_zero_of_lt (by omega : j < r),
            Nat.choose_eq_zero_of_lt (by omega : k - r < k - j), mul_zero, mul_zero]
      rw [hmul]
      ring
  rw [hstep]
  have hinner : ∀ r ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (k + 1), (n - k).choose j * (k - r).choose (k - j) = (n - r).choose k := by
    intro r hr
    have hrk : r ≤ k := Finset.mem_range_succ_iff.mp hr
    rw [← vandermonde_range (n - k) (k - r) k, show (n - k) + (k - r) = n - r by omega]
  calc (n.choose k) ^ 2
      = n.choose k * ((n - k) + k).choose k := by rw [Nat.sub_add_cancel hk, sq]
    _ = n.choose k * ∑ r ∈ Finset.range (k + 1), (n - k).choose r * k.choose (k - r) := by
        rw [vandermonde_range]
    _ = ∑ r ∈ Finset.range (k + 1), n.choose k * (n - k).choose r * k.choose r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hr), mul_assoc]
    _ = ∑ r ∈ Finset.range (k + 1), n.choose r * k.choose r * (n - r).choose k := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [choose_mul_choose_swap n k r]
        ring
    _ = ∑ r ∈ Finset.range (k + 1), n.choose r * k.choose r *
          ∑ j ∈ Finset.range (k + 1), (n - k).choose j * (k - r).choose (k - j) := by
        refine Finset.sum_congr rfl fun r hr => by rw [hinner r hr]

private lemma choose_cube_eq_sum (n k : ℕ) (hk : k ≤ n) :
    (n.choose k) ^ 3 =
      ∑ j ∈ Finset.range (k + 1),
        n.choose j * (n - j).choose j * (n + j).choose j * (n - 2 * j).choose (k - j) := by
  rw [pow_succ, choose_sq_eq_sum n k hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
  have h1 : n.choose k * k.choose j = n.choose j * (n - j).choose (k - j) :=
    Nat.choose_mul hjk
  have h2 : (n - j).choose (k - j) * (n - k).choose j =
      (n - j).choose j * (n - 2 * j).choose (k - j) := by
    have hsub1 : (n - j) - (k - j) = n - k := by omega
    have hsub2 : (n - j) - j = n - 2 * j := by omega
    simpa [hsub1, hsub2] using choose_mul_choose_swap (n - j) (k - j) j
  calc (n + j).choose j * k.choose j * (n - k).choose j * n.choose k
      = (n + j).choose j * ((n.choose k * k.choose j) * (n - k).choose j) := by ring
    _ = (n + j).choose j * (n.choose j * ((n - j).choose (k - j) * (n - k).choose j)) := by
        rw [h1, mul_assoc]
    _ = n.choose j * (n - j).choose j * (n + j).choose j * (n - 2 * j).choose (k - j) := by
        rw [h2]; ring

private lemma franel_gamma_expansion {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : R) ^ 3 * x ^ k =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j * (n - j).choose j * (n + j).choose j : ℕ) : R) * x ^ j * (1 + x) ^ (n - 2 * j) := by
  have hexp : ∀ j ∈ Finset.range (n + 1),
      ((n.choose j * (n - j).choose j * (n + j).choose j : ℕ) : R) * x ^ j * (1 + x) ^ (n - 2 * j) =
        ∑ k ∈ Finset.range (n + 1),
          if j ≤ k then
            ((n.choose j * (n - j).choose j * (n + j).choose j * (n - 2 * j).choose (k - j) : ℕ) : R) * x ^ k
          else 0 := by
    intro j hj
    have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
    by_cases h2j : 2 * j ≤ n
    · rw [add_comm (1 : R) x, add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.mul_sum]
      have hsub :
          ∑ k ∈ Finset.range (n + 1),
            (if j ≤ k then
              ((n.choose j * (n - j).choose j * (n + j).choose j * (n - 2 * j).choose (k - j) : ℕ) : R) * x ^ k
            else 0) =
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => j ≤ k ∧ k ≤ n - j),
            ((n.choose j * (n - j).choose j * (n + j).choose j * (n - 2 * j).choose (k - j) : ℕ) : R) * x ^ k := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter] at hk ⊢
          exact ⟨hk.1, hk.2.1⟩
        · intro k hk hnot
          simp only [Finset.mem_filter, Finset.mem_range] at hk hnot
          have hgt : n - 2 * j < k - j := by omega
          rw [Nat.choose_eq_zero_of_lt hgt, mul_zero, Nat.cast_zero, zero_mul]
      rw [hsub]
      symm
      refine Finset.sum_nbij' (fun k => k - j) (fun m => m + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        omega
      · intro m _
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        push_cast
        rw [show x ^ k = x ^ j * x ^ (k - j) by rw [← pow_add, show j + (k - j) = k by omega]]
        ring
    · have hzero : (n - j).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hzero]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfilt :
      ∑ j ∈ Finset.range (n + 1),
        (if j ≤ k then
          ((n.choose j * (n - j).choose j * (n + j).choose j * (n - 2 * j).choose (k - j) : ℕ) : R) * x ^ k
        else 0) =
      ∑ j ∈ Finset.range (k + 1),
        ((n.choose j * (n - j).choose j * (n + j).choose j * (n - 2 * j).choose (k - j) : ℕ) : R) * x ^ k := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, ← Finset.sum_mul, ← Nat.cast_sum, ← choose_cube_eq_sum n k hkn, Nat.cast_pow]

/-- Eisenstein integers $\mathbb{Z}[\omega]$ with $\omega^2 + \omega + 1 = 0$, stored as `re + im * ω`. -/
@[ext]
private structure EisenZ where
  re : ℤ
  im : ℤ

private instance : Zero EisenZ := ⟨⟨0, 0⟩⟩
private instance : One EisenZ := ⟨⟨1, 0⟩⟩
private instance : Add EisenZ := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg EisenZ := ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance : Sub EisenZ := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul EisenZ := ⟨fun a b =>
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩⟩
private instance : NatCast EisenZ := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
private instance : IntCast EisenZ := ⟨fun z => ⟨z, 0⟩⟩

@[simp] private lemma EisenZ.zero_re : (0 : EisenZ).re = 0 := rfl
@[simp] private lemma EisenZ.zero_im : (0 : EisenZ).im = 0 := rfl
@[simp] private lemma EisenZ.one_re : (1 : EisenZ).re = 1 := rfl
@[simp] private lemma EisenZ.one_im : (1 : EisenZ).im = 0 := rfl
@[simp] private lemma EisenZ.add_re (a b : EisenZ) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma EisenZ.add_im (a b : EisenZ) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma EisenZ.neg_re (a : EisenZ) : (-a).re = -a.re := rfl
@[simp] private lemma EisenZ.neg_im (a : EisenZ) : (-a).im = -a.im := rfl
@[simp] private lemma EisenZ.sub_re (a b : EisenZ) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma EisenZ.sub_im (a b : EisenZ) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma EisenZ.mul_re (a b : EisenZ) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma EisenZ.mul_im (a b : EisenZ) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl
@[simp] private lemma EisenZ.natCast_re (n : ℕ) : (n : EisenZ).re = (n : ℤ) := rfl
@[simp] private lemma EisenZ.natCast_im (n : ℕ) : (n : EisenZ).im = 0 := rfl
@[simp] private lemma EisenZ.intCast_re (z : ℤ) : (z : EisenZ).re = z := rfl
@[simp] private lemma EisenZ.intCast_im (z : ℤ) : (z : EisenZ).im = 0 := rfl

private instance : CommRing EisenZ where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  npow := npowRec
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

private def omega : EisenZ := ⟨0, 1⟩

private lemma omega_cube : omega ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]
  ext <;> simp [omega]

private lemma one_add_omega_sq : (1 + omega) ^ 2 = omega := by
  rw [sq]
  ext <;> simp [omega]

private lemma one_add_omega_mul_neg_omega : (1 + omega) * (-omega) = 1 := by
  ext <;> simp [omega]

private lemma omega_pow_mod3 (m : ℕ) : omega ^ m = omega ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, omega_cube, one_pow, one_mul]

private lemma a208425_eq_eisenstein_sum (n : ℕ) :
    (a208425 n : EisenZ) =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ n * omega ^ k := by
  have hgamma := franel_gamma_expansion (R := EisenZ) n omega
  have hrhs :
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j * (n - j).choose j * (n + j).choose j : ℕ) : EisenZ) * omega ^ j * (1 + omega) ^ (n - 2 * j) =
      (a208425 n : EisenZ) * (1 + omega) ^ n := by
    rw [a208425, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h2j : 2 * j ≤ n
    · rw [mul_assoc, show omega ^ j = (1 + omega) ^ (2 * j) by rw [pow_mul, one_add_omega_sq],
        ← pow_add, show 2 * j + (n - 2 * j) = n by omega]
    · have h0 : (n - j).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  rw [hrhs] at hgamma
  have hmul := congrArg (· * (-omega) ^ n) hgamma
  rw [mul_assoc, ← mul_pow, one_add_omega_mul_neg_omega, one_pow, mul_one] at hmul
  rw [← hmul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ### Part 2: Self-Contained Kazandzidis-Jacobsthal Supercongruence -/

private lemma prod_one_add_mul_of_cube_eq_zero {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (x : R) (hx : x ^ 3 = 0) (f : α → R) :
    2 * ∏ a ∈ s, (1 + x * f a) =
      2 + 2 * x * (∑ a ∈ s, f a) + x ^ 2 * ((∑ a ∈ s, f a) ^ 2 - ∑ a ∈ s, (f a) ^ 2) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    linear_combination (1 + x * f a) * ih +
      (f a * ((∑ b ∈ s, f b) ^ 2 - ∑ b ∈ s, f b ^ 2)) * hx

private lemma zmod_inv_eq_unit_inv {N : ℕ} (u : (ZMod N)ˣ) :
    ((u : ZMod N)⁻¹) = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have h1 : (u : ZMod N) * (u : ZMod N)⁻¹ = 1 := ZMod.mul_inv_of_unit _ u.isUnit
  calc (u : ZMod N)⁻¹
      = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * (u : ZMod N)⁻¹) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [h1, mul_one]

private lemma zmod_castHom_inv_of_isUnit {M q : ℕ} (hd : q ∣ M) {a : ZMod M} (ha : IsUnit a) :
    ZMod.castHom hd (ZMod q) (a⁻¹) = (ZMod.castHom hd (ZMod q) a)⁻¹ := by
  have ha' : IsUnit (ZMod.castHom hd (ZMod q) a) := ha.map (ZMod.castHom hd (ZMod q))
  have h1 : ZMod.castHom hd (ZMod q) a * ZMod.castHom hd (ZMod q) (a⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ ha, map_one]
  have h2 : ZMod.castHom hd (ZMod q) a * (ZMod.castHom hd (ZMod q) a)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ha'
  exact ha'.mul_left_cancel (h1.trans h2.symm)

private lemma zmod_mul_eq_zero_of_castHom_eq_zero {M q k : ℕ} (hM : M = q * k)
    (hq : 0 < q) (hk : 0 < k) (hd : q ∣ M)
    (x : ZMod M) (hx : ZMod.castHom hd (ZMod q) x = 0) :
    (k : ZMod M) * x = 0 := by
  subst hM
  have : NeZero (q * k) := ⟨Nat.mul_ne_zero hq.ne' hk.ne'⟩
  have hval : ((x.val : ℕ) : ZMod q) = 0 := by
    rw [← map_natCast (ZMod.castHom hd (ZMod q)), ZMod.natCast_zmod_val, hx]
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff x.val q).mp hval
  have hdvd : q * k ∣ k * x.val := ⟨t, by rw [ht]; ring⟩
  have h0 : ((k * x.val : ℕ) : ZMod (q * k)) = 0 := (ZMod.natCast_eq_zero_iff (k * x.val) (q * k)).mpr hdvd
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h0

private lemma isUnit_two_zmod_pow {M p e : ℕ} (hM : M = p ^ e) (hp : p.Prime) (hp3 : 3 < p) :
    IsUnit (2 : ZMod M) := by
  subst hM
  have hcop : Nat.Coprime 2 (p ^ e) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right e
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [← Nat.cast_ofNat]
  exact (ZMod.isUnit_iff_coprime 2 (p ^ e)).mpr hcop

private lemma isUnit_three_zmod_pow {M p e : ℕ} (hM : M = p ^ e) (hp : p.Prime) (hp3 : 3 < p) :
    IsUnit (3 : ZMod M) := by
  subst hM
  have hcop : Nat.Coprime 3 (p ^ e) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right e
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [← Nat.cast_ofNat]
  exact (ZMod.isUnit_iff_coprime 3 (p ^ e)).mpr hcop

private lemma sum_units_inv_sq_eq_zero {p e : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    ∑ u : (ZMod (p ^ e))ˣ, ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2 = 0 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  set S : ZMod (p ^ e) := ∑ u : (ZMod (p ^ e))ˣ, ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2
  have h2u : IsUnit (2 : ZMod (p ^ e)) := isUnit_two_zmod_pow rfl hp hp3
  have h3u : IsUnit (3 : ZMod (p ^ e)) := isUnit_three_zmod_pow rfl hp hp3
  let u2 : (ZMod (p ^ e))ˣ := h2u.unit
  have hreidx : S = 4 * S := by
    calc S = ∑ u : (ZMod (p ^ e))ˣ, (((u2⁻¹ * u)⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2 := by
          symm
          exact Equiv.sum_comp (Equiv.mulLeft u2⁻¹)
            (fun u : (ZMod (p ^ e))ˣ => ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2)
      _ = ∑ u : (ZMod (p ^ e))ˣ, (u2 : ZMod (p ^ e)) ^ 2 * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
      _ = (u2 : ZMod (p ^ e)) ^ 2 * S := by rw [← Finset.mul_sum]
      _ = 4 * S := by
          rw [h2u.unit_spec]
          norm_num
  have h3S : (3 : ZMod (p ^ e)) * S = 0 := by linear_combination -hreidx
  exact h3u.mul_left_cancel (by simpa using h3S)

private lemma sum_coprime_range_inv_sq_eq_zero {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let q := p ^ (m + 1)
    ∑ r ∈ (Finset.range q).filter (fun r => ¬ p ∣ r), ((r : ZMod q)⁻¹) ^ 2 = 0 := by
  intro q
  have hq_pos : 0 < q := pow_pos hp.pos _
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hcop : ∀ r, ¬ p ∣ r → Nat.Coprime r q := fun r hr =>
    (hp.coprime_iff_not_dvd.mpr hr).symm.pow_right (m + 1)
  have hsum :
      ∑ r ∈ (Finset.range q).filter (fun r => ¬ p ∣ r), ((r : ZMod q)⁻¹) ^ 2 =
        ∑ u : (ZMod q)ˣ, ((u⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 := by
    refine Finset.sum_nbij'
      (fun r => if hr : ¬ p ∣ r then ((ZMod.isUnit_iff_coprime r q).mpr (hcop r hr)).unit else 1)
      (fun u => (u : ZMod q).val) ?_ ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt _, ?_⟩
      intro hd
      have hcu : Nat.Coprime (u : ZMod q).val q :=
        (ZMod.isUnit_iff_coprime (u : ZMod q).val q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero m)
      have h1 : p ∣ Nat.gcd (u : ZMod q).val q := Nat.dvd_gcd hd hpq
      rw [hcu.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [dif_pos hr.2, IsUnit.unit_spec, ZMod.val_natCast_of_lt hr.1]
    · intro u _
      have hnd : ¬ p ∣ (u : ZMod q).val := by
        intro hd
        have hcu : Nat.Coprime (u : ZMod q).val q :=
          (ZMod.isUnit_iff_coprime (u : ZMod q).val q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
        have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero m)
        have h1 : p ∣ Nat.gcd (u : ZMod q).val q := Nat.dvd_gcd hd hpq
        rw [hcu.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      rw [dif_pos hnd]
      apply Units.ext
      rw [IsUnit.unit_spec, ZMod.natCast_zmod_val]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [dif_pos hr.2]
      set u := ((ZMod.isUnit_iff_coprime r q).mpr (hcop r hr.2)).unit
      have hu : (u : ZMod q) = (r : ZMod q) := IsUnit.unit_spec _
      rw [← hu, zmod_inv_eq_unit_inv]
  rw [hsum]
  exact sum_units_inv_sq_eq_zero hp hp3

private lemma sum_coprime_Icc_inv_sq_eq_zero {p m b : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let q := p ^ (m + 1)
    ∑ j ∈ (Finset.Icc 1 (b * q)).filter (fun j => ¬ p ∣ j), ((j : ZMod q)⁻¹) ^ 2 = 0 := by
  intro q
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero m)
  induction b with
  | zero => simp
  | succ b ih =>
    have hsplit :
        (Finset.Icc 1 ((b + 1) * q)).filter (fun j => ¬ p ∣ j) =
          (Finset.Icc 1 (b * q)).filter (fun j => ¬ p ∣ j) ∪
          (Finset.Icc (b * q + 1) ((b + 1) * q)).filter (fun j => ¬ p ∣ j) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨⟨h1, h2⟩, hnd⟩
        by_cases hle : j ≤ b * q
        · exact Or.inl ⟨⟨h1, hle⟩, hnd⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hnd⟩
      · rintro (⟨⟨h1, h2⟩, hnd⟩ | ⟨⟨h1, h2⟩, hnd⟩)
        · exact ⟨⟨h1, by nlinarith⟩, hnd⟩
        · exact ⟨⟨by omega, h2⟩, hnd⟩
    have hdisj : Disjoint
        ((Finset.Icc 1 (b * q)).filter (fun j => ¬ p ∣ j))
        ((Finset.Icc (b * q + 1) ((b + 1) * q)).filter (fun j => ¬ p ∣ j)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, zero_add]
    have hblk :
        ∑ j ∈ (Finset.Icc (b * q + 1) ((b + 1) * q)).filter (fun j => ¬ p ∣ j), ((j : ZMod q)⁻¹) ^ 2 =
        ∑ r ∈ (Finset.range q).filter (fun r => ¬ p ∣ r), ((r : ZMod q)⁻¹) ^ 2 := by
      refine Finset.sum_nbij' (fun j => j - b * q) (fun r => b * q + r) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
        have hne : j ≠ (b + 1) * q := by
          intro heq
          apply hj.2
          rw [heq]
          exact dvd_mul_of_dvd_right hpq (b + 1)
        have hbq : (b + 1) * q = b * q + q := by ring
        refine ⟨by omega, fun hd => hj.2 ?_⟩
        rw [show j = b * q + (j - b * q) by omega]
        exact dvd_add (dvd_mul_of_dvd_right hpq b) hd
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢
        have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => hr.2 (by rw [h0]; exact dvd_zero p)
        refine ⟨⟨by omega, by nlinarith⟩, fun hd => hr.2 ?_⟩
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hpq b)).mp hd
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        omega
      · intro r _
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        have hcast : (j : ZMod q) = ((j - b * q : ℕ) : ZMod q) := by
          conv_lhs => rw [show j = b * q + (j - b * q) by omega]
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
        rw [hcast]
    rw [hblk]
    exact sum_coprime_range_inv_sq_eq_zero hp hp3

private lemma sum_coprime_Icc_inv_eq_zero_mod_q2 {p m b : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let q := p ^ (m + 1)
    ∑ j ∈ (Finset.Icc 1 (b * q)).filter (fun j => ¬ p ∣ j), ((j : ZMod (q ^ 2))⁻¹) = 0 := by
  intro q
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero m)
  set I := (Finset.Icc 1 (b * q)).filter (fun j => ¬ p ∣ j)
  set S1 : ZMod (q ^ 2) := ∑ j ∈ I, (j : ZMod (q ^ 2))⁻¹
  have hunit_q2 : ∀ j ∈ I, IsUnit (j : ZMod (q ^ 2)) := by
    intro j hj
    simp only [I, Finset.mem_filter] at hj
    have hcop : Nat.Coprime j (q ^ 2) := by
      rw [show q ^ 2 = p ^ (2 * (m + 1)) by dsimp [q]; rw [← pow_mul, mul_comm]]
      exact (hp.coprime_iff_not_dvd.mpr hj.2).symm.pow_right _
    exact (ZMod.isUnit_iff_coprime j (q ^ 2)).mpr hcop
  have hinv_mem : ∀ j ∈ I, b * q - j ∈ I := by
    intro j hj
    simp only [I, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    have hlt : j < b * q := by
      refine lt_of_le_of_ne hj.1.2 fun heq => hj.2 ?_
      rw [heq]; exact dvd_mul_of_dvd_right hpq b
    refine ⟨⟨by omega, by omega⟩, fun hd => hj.2 ?_⟩
    have hsum : b * q - j + j = b * q := Nat.sub_add_cancel hj.1.2
    exact (Nat.dvd_add_right hd).mp (by rw [hsum]; exact dvd_mul_of_dvd_right hpq b)
  have hreidx : S1 = ∑ j ∈ I, ((b * q - j : ℕ) : ZMod (q ^ 2))⁻¹ := by
    refine Finset.sum_nbij' (fun j => b * q - j) (fun j => b * q - j) ?_ ?_ ?_ ?_ ?_
    · exact hinv_mem
    · exact hinv_mem
    · intro j hj; simp only [I, Finset.mem_filter, Finset.mem_Icc] at hj; omega
    · intro j hj; simp only [I, Finset.mem_filter, Finset.mem_Icc] at hj; omega
    · intro j hj; simp only [I, Finset.mem_filter, Finset.mem_Icc] at hj; rw [Nat.sub_sub_self hj.1.2]
  set T : ZMod (q ^ 2) := ∑ j ∈ I, (j : ZMod (q ^ 2))⁻¹ * ((b * q - j : ℕ) : ZMod (q ^ 2))⁻¹
  have h2S1 : 2 * S1 = (b : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * T) := by
    calc 2 * S1 = S1 + S1 := by ring
      _ = ∑ j ∈ I, ((j : ZMod (q ^ 2))⁻¹ + ((b * q - j : ℕ) : ZMod (q ^ 2))⁻¹) := by
          conv_lhs => rhs; rw [hreidx]
          rw [← Finset.sum_add_distrib]
      _ = ∑ j ∈ I, ((b * q : ℕ) : ZMod (q ^ 2)) *
            ((j : ZMod (q ^ 2))⁻¹ * ((b * q - j : ℕ) : ZMod (q ^ 2))⁻¹) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ b * q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
          have hu1 := hunit_q2 j hj
          have hu2 := hunit_q2 (b * q - j) (hinv_mem j hj)
          have h1 : (j : ZMod (q ^ 2)) * (j : ZMod (q ^ 2))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu1
          have h2 : ((b * q - j : ℕ) : ZMod (q ^ 2)) * ((b * q - j : ℕ) : ZMod (q ^ 2))⁻¹ = 1 :=
            ZMod.mul_inv_of_unit _ hu2
          have hadd : ((b * q : ℕ) : ZMod (q ^ 2)) = (j : ZMod (q ^ 2)) + ((b * q - j : ℕ) : ZMod (q ^ 2)) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hj_le]
          rw [hadd]
          linear_combination -(((b * q - j : ℕ) : ZMod (q ^ 2))⁻¹ * h1 + (j : ZMod (q ^ 2))⁻¹ * h2)
      _ = ((b * q : ℕ) : ZMod (q ^ 2)) * T := by rw [← Finset.mul_sum]
      _ = (b : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * T) := by rw [Nat.cast_mul, mul_assoc]
  have hd_q2 : q ∣ q ^ 2 := by rw [sq]; exact dvd_mul_right q q
  have hcastT : ZMod.castHom hd_q2 (ZMod q) T = 0 := by
    rw [map_sum]
    have hterm : ∀ j ∈ I,
        ZMod.castHom hd_q2 (ZMod q) ((j : ZMod (q ^ 2))⁻¹ * ((b * q - j : ℕ) : ZMod (q ^ 2))⁻¹) =
        -((j : ZMod q)⁻¹) ^ 2 := by
      intro j hj
      have hj_le : j ≤ b * q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      rw [map_mul, zmod_castHom_inv_of_isUnit hd_q2 (hunit_q2 j hj),
        zmod_castHom_inv_of_isUnit hd_q2 (hunit_q2 (b * q - j) (hinv_mem j hj)),
        map_natCast, map_natCast]
      have hneg : ((b * q - j : ℕ) : ZMod q) = -(j : ZMod q) := by
        have hsum : (j : ZMod q) + ((b * q - j : ℕ) : ZMod q) = 0 := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hj_le, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        linear_combination hsum
      rw [hneg]
      have huj : IsUnit (j : ZMod q) :=
        by simpa only [map_natCast] using (hunit_q2 j hj).map (ZMod.castHom hd_q2 (ZMod q))
      have hinv_neg : (-(j : ZMod q))⁻¹ = -(j : ZMod q)⁻¹ := by
        apply (huj.neg).mul_left_cancel
        rw [ZMod.mul_inv_of_unit _ huj.neg, neg_mul_neg, ZMod.mul_inv_of_unit _ huj]
      rw [hinv_neg]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
      sum_coprime_Icc_inv_sq_eq_zero hp hp3, neg_zero]
  have hqT : (q : ZMod (q ^ 2)) * T = 0 :=
    zmod_mul_eq_zero_of_castHom_eq_zero (sq q) hq_pos hq_pos hd_q2 T hcastT
  rw [hqT, mul_zero] at h2S1
  have h2u : IsUnit (2 : ZMod (q ^ 2)) :=
    isUnit_two_zmod_pow (show q ^ 2 = p ^ (2 * (m + 1)) by dsimp [q]; rw [← pow_mul, mul_comm]) hp hp3
  exact h2u.mul_left_cancel (by simpa using h2S1)

private lemma prod_shift_congr_mod_q3 {p m B C : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hB : p ^ m ∣ B) (hC : p ^ m ∣ C) :
    let q := p ^ (m + 1)
    let I := (Finset.Icc 1 (p * B)).filter (fun j => ¬ p ∣ j)
    (∏ j ∈ I, ((p * C + j : ℕ) : ZMod (q ^ 3))) = ∏ j ∈ I, (j : ZMod (q ^ 3)) := by
  intro q I
  have hq_pos : 0 < q := pow_pos hp.pos _
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨c, rfl⟩ := hC
  have hpB : p * (p ^ m * b) = b * q := by dsimp [q]; rw [pow_succ]; ring
  have hpC : p * (p ^ m * c) = c * q := by dsimp [q]; rw [pow_succ]; ring
  have hI_eq : I = (Finset.Icc 1 (b * q)).filter (fun j => ¬ p ∣ j) := by
    dsimp [I]; rw [hpB]
  set x : ZMod (q ^ 3) := ((c * q : ℕ) : ZMod (q ^ 3))
  have hx3 : x ^ 3 = 0 := by
    rw [show x = (c : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) by simp [x, Nat.cast_mul],
      mul_pow, ← Nat.cast_pow q 3, ZMod.natCast_self, mul_zero]
  have hunit_q3 : ∀ j ∈ I, IsUnit (j : ZMod (q ^ 3)) := by
    intro j hj
    simp only [I, Finset.mem_filter] at hj
    have hcop : Nat.Coprime j (q ^ 3) := by
      rw [show q ^ 3 = p ^ (3 * (m + 1)) by dsimp [q]; rw [← pow_mul, mul_comm]]
      exact (hp.coprime_iff_not_dvd.mpr hj.2).symm.pow_right _
    exact (ZMod.isUnit_iff_coprime j (q ^ 3)).mpr hcop
  have hfac :
      ∏ j ∈ I, ((p * (p ^ m * c) + j : ℕ) : ZMod (q ^ 3)) =
        (∏ j ∈ I, (j : ZMod (q ^ 3))) * ∏ j ∈ I, (1 + x * (j : ZMod (q ^ 3))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hpC, Nat.cast_add]
    have h1 : (j : ZMod (q ^ 3)) * (j : ZMod (q ^ 3))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (hunit_q3 j hj)
    linear_combination -(x * h1)
  rw [hfac]
  set P : ZMod (q ^ 3) := ∏ j ∈ I, (1 + x * (j : ZMod (q ^ 3))⁻¹)
  set S1 : ZMod (q ^ 3) := ∑ j ∈ I, (j : ZMod (q ^ 3))⁻¹
  set S2 : ZMod (q ^ 3) := ∑ j ∈ I, ((j : ZMod (q ^ 3))⁻¹) ^ 2
  have hexp := prod_one_add_mul_of_cube_eq_zero I x hx3 (fun j => (j : ZMod (q ^ 3))⁻¹)
  -- Show `x * S1 = 0` via `castHom : ZMod (q^3) →+* ZMod (q^2)`!
  have hd_q2_q3 : q ^ 2 ∣ q ^ 3 := ⟨q, by ring⟩
  have hcastS1_q2 : ZMod.castHom hd_q2_q3 (ZMod (q ^ 2)) S1 = 0 := by
    rw [map_sum]
    have hterm : ∀ j ∈ I, ZMod.castHom hd_q2_q3 (ZMod (q ^ 2)) ((j : ZMod (q ^ 3))⁻¹) =
        (j : ZMod (q ^ 2))⁻¹ := fun j hj => by
      rw [zmod_castHom_inv_of_isUnit hd_q2_q3 (hunit_q3 j hj), map_natCast]
    rw [Finset.sum_congr rfl hterm, hI_eq]
    exact sum_coprime_Icc_inv_eq_zero_mod_q2 hp hp3
  have hqS1 : (q : ZMod (q ^ 3)) * S1 = 0 :=
    zmod_mul_eq_zero_of_castHom_eq_zero (show q ^ 3 = q ^ 2 * q by ring)
      (pow_pos hq_pos 2) hq_pos hd_q2_q3 S1 hcastS1_q2
  have hxS1 : x * S1 = 0 := by
    rw [show x = (c : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) by simp [x, Nat.cast_mul],
      mul_assoc, hqS1, mul_zero]
  -- Show `x^2 * (S1^2 - S2) = 0` via `castHom : ZMod (q^3) →+* ZMod q`!
  have hd_q_q3 : q ∣ q ^ 3 := ⟨q ^ 2, by ring⟩
  have hd_q_q2 : q ∣ q ^ 2 := ⟨q, by ring⟩
  have hcastS1_q : ZMod.castHom hd_q_q3 (ZMod q) S1 = 0 := by
    rw [← ZMod.castHom_comp hd_q_q2 hd_q2_q3, RingHom.comp_apply, hcastS1_q2, map_zero]
  have hcastS2_q : ZMod.castHom hd_q_q3 (ZMod q) S2 = 0 := by
    rw [map_sum]
    have hterm : ∀ j ∈ I, ZMod.castHom hd_q_q3 (ZMod q) (((j : ZMod (q ^ 3))⁻¹) ^ 2) =
        ((j : ZMod q)⁻¹) ^ 2 := fun j hj => by
      rw [map_pow, zmod_castHom_inv_of_isUnit hd_q_q3 (hunit_q3 j hj), map_natCast]
    rw [Finset.sum_congr rfl hterm, hI_eq]
    exact sum_coprime_Icc_inv_sq_eq_zero hp hp3
  have hq2_diff : (q : ZMod (q ^ 3)) ^ 2 * (S1 ^ 2 - S2) = 0 := by
    have hcast_diff : ZMod.castHom hd_q_q3 (ZMod q) (S1 ^ 2 - S2) = 0 := by
      rw [map_sub, map_pow, hcastS1_q, hcastS2_q]; ring
    rw [← Nat.cast_pow q 2]
    exact zmod_mul_eq_zero_of_castHom_eq_zero (show q ^ 3 = q * q ^ 2 by ring)
      hq_pos (pow_pos hq_pos 2) hd_q_q3 (S1 ^ 2 - S2) hcast_diff
  have hx2_diff : x ^ 2 * (S1 ^ 2 - S2) = 0 := by
    rw [show x = (c : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) by simp [x, Nat.cast_mul],
      mul_pow, mul_assoc, hq2_diff, mul_zero]
  have h2P : (2 : ZMod (q ^ 3)) * P = 2 := by
    change 2 * P = 2 + 2 * x * S1 + x ^ 2 * (S1 ^ 2 - S2) at hexp
    rw [mul_assoc 2 x S1, hxS1, mul_zero, add_zero, hx2_diff, add_zero] at hexp
    exact hexp
  have h2u : IsUnit (2 : ZMod (q ^ 3)) :=
    isUnit_two_zmod_pow (show q ^ 3 = p ^ (3 * (m + 1)) by dsimp [q]; rw [← pow_mul, mul_comm]) hp hp3
  have hP1 : P = 1 := h2u.mul_left_cancel (by simpa using h2P)
  rw [hP1, mul_one]

private lemma prod_Icc_shift_mul_factorial (A B : ℕ) :
    (∏ j ∈ Finset.Icc 1 B, (A + j)) * A.factorial = (A + B).factorial := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), mul_assoc, ih, show A + (B + 1) = (A + B) + 1 by omega,
      Nat.factorial_succ]

private lemma choose_mul_prod_coprime {p : ℕ} (hp : 0 < p) (B C : ℕ) :
    (p * (B + C)).choose (p * B) * ∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => ¬ p ∣ j), j =
      (B + C).choose B * ∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => ¬ p ∣ j), (p * C + j) := by
  have hsplit1 := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * B)) (fun j => p ∣ j) (fun j => j)).symm
  have hsplit2 := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * B)) (fun j => p ∣ j) (fun j => p * C + j)).symm
  have hdiv1 : ∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => p ∣ j), j = p ^ B * B.factorial := by
    have hbij : ∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => p ∣ j), j =
        ∏ r ∈ Finset.Icc 1 B, (p * r) := by
      refine Finset.prod_nbij' (fun j => j / p) (fun r => p * r) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        obtain ⟨k, rfl⟩ := hj.2
        have hk1 : 1 ≤ k := by nlinarith
        have hkB : k ≤ B := by nlinarith
        rw [Nat.mul_div_cancel_left k hp]
        exact ⟨hk1, hkB⟩
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        exact ⟨⟨by nlinarith, Nat.mul_le_mul_left p hr.2⟩, dvd_mul_right p r⟩
      · intro j hj
        simp only [Finset.mem_filter] at hj
        exact Nat.mul_div_cancel' hj.2
      · intro r _; exact Nat.mul_div_cancel_left r hp
      · intro j hj
        simp only [Finset.mem_filter] at hj
        exact (Nat.mul_div_cancel' hj.2).symm
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have hfac : ∏ r ∈ Finset.Icc 1 B, r = B.factorial := by
      simpa using prod_Icc_shift_mul_factorial 0 B
    rw [hfac, show B + 1 - 1 = B by omega]
  have hdiv2 : (∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => p ∣ j), (p * C + j)) * C.factorial =
      p ^ B * (B + C).factorial := by
    have hbij : ∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => p ∣ j), (p * C + j) =
        ∏ r ∈ Finset.Icc 1 B, (p * (C + r)) := by
      refine Finset.prod_nbij' (fun j => j / p) (fun r => p * r) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        obtain ⟨k, rfl⟩ := hj.2
        rw [Nat.mul_div_cancel_left k hp]
        exact ⟨by nlinarith, by nlinarith⟩
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        exact ⟨⟨by nlinarith, Nat.mul_le_mul_left p hr.2⟩, dvd_mul_right p r⟩
      · intro j hj; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
      · intro r _; exact Nat.mul_div_cancel_left r hp
      · intro j hj
        have hd := (Finset.mem_filter.mp hj).2
        rw [mul_add, Nat.mul_div_cancel' hd]
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show B + 1 - 1 = B by omega, mul_assoc, prod_Icc_shift_mul_factorial C B, add_comm C B]
  have hall1 : ∏ j ∈ Finset.Icc 1 (p * B), j = (p * B).factorial := by
    simpa using prod_Icc_shift_mul_factorial 0 (p * B)
  have hall2 : (∏ j ∈ Finset.Icc 1 (p * B), (p * C + j)) * (p * C).factorial = (p * (B + C)).factorial := by
    rw [prod_Icc_shift_mul_factorial (p * C) (p * B), show p * C + p * B = p * (B + C) by ring]
  have hch1 : (p * (B + C)).choose (p * B) * (p * B).factorial * (p * C).factorial =
      (p * (B + C)).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p (Nat.le_add_right B C))
    rwa [show p * (B + C) - p * B = p * C by rw [mul_add, Nat.add_sub_cancel_left]] at this
  have hch2 : (B + C).choose B * B.factorial * C.factorial = (B + C).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right B C)
    rwa [Nat.add_sub_cancel_left] at this
  set P1 := ∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => ¬ p ∣ j), j
  set P2 := ∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => ¬ p ∣ j), (p * C + j)
  have heq : (p * (B + C)).choose (p * B) * P1 * (p ^ B * B.factorial * C.factorial * (p * C).factorial) =
      (B + C).choose B * P2 * (p ^ B * B.factorial * C.factorial * (p * C).factorial) := by
    have hL : (p * (B + C)).choose (p * B) * P1 * (p ^ B * B.factorial * C.factorial * (p * C).factorial) =
        (p * (B + C)).factorial * C.factorial := by
      calc _ = ((p * (B + C)).choose (p * B) * (p ^ B * B.factorial * P1) * (p * C).factorial) * C.factorial := by ring
        _ = ((p * (B + C)).choose (p * B) * (p * B).factorial * (p * C).factorial) * C.factorial := by
            rw [← hdiv1, ← hsplit1, hall1]
        _ = (p * (B + C)).factorial * C.factorial := by rw [hch1]
    have hR : (B + C).choose B * P2 * (p ^ B * B.factorial * C.factorial * (p * C).factorial) =
        (p * (B + C)).factorial * C.factorial := by
      calc _ = ((B + C).choose B * B.factorial * C.factorial) * (p ^ B * P2 * (p * C).factorial) := by ring
        _ = (B + C).factorial * (p ^ B * P2 * (p * C).factorial) := by rw [hch2]
        _ = (p ^ B * (B + C).factorial) * (P2 * (p * C).factorial) := by ring
        _ = ((∏ j ∈ (Finset.Icc 1 (p * B)).filter (fun j => p ∣ j), (p * C + j)) * P2) *
              (p * C).factorial * C.factorial := by rw [← hdiv2]; ring
        _ = (∏ j ∈ Finset.Icc 1 (p * B), (p * C + j)) * (p * C).factorial * C.factorial := by
            rw [← hsplit2]
        _ = (p * (B + C)).factorial * C.factorial := by rw [hall2]
    exact hL.trans hR.symm
  have hne : p ^ B * B.factorial * C.factorial * (p * C).factorial ≠ 0 := by
    positivity
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) heq

private lemma nat_coprime_prod_right {ι : Type*} [DecidableEq ι] {a : ℕ} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x s)).mul_right
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma choose_cube_sub_dvd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n j : ℕ) (hj : j ≤ n) :
    let r := padicValNat p n
    ((p ^ (3 * r + 3) : ℕ) : ℤ) ∣ (((p * n).choose (p * j) : ℤ) ^ 3 - (n.choose j : ℤ) ^ 3) := by
  intro r
  by_cases hj0 : j = 0
  · subst hj0; simp
  by_cases hjn : j = n
  · subst hjn; simp
  have : Fact p.Prime := ⟨hp⟩
  have hpos_j : 0 < j := Nat.pos_of_ne_zero hj0
  have hlt_jn : j < n := lt_of_le_of_ne hj hjn
  have hn_pos : 0 < n := lt_trans hpos_j hlt_jn
  set C := n - j
  have hBC : j + C = n := Nat.add_sub_of_le hj
  have hpos_C : 0 < C := by omega
  set t := padicValNat p (n.choose j)
  set m := r - t
  have hch_pos : 0 < n.choose j := Nat.choose_pos hj
  have hpt_dvd : p ^ t ∣ n.choose j := pow_padicValNat_dvd
  -- Show `p^m ∣ j` and `p^m ∣ C` from `j * C(n, j) = n * C(n - 1, j - 1)`!
  have hpm_j : p ^ m ∣ j := by
    have hmul : j * n.choose j = n * (n - 1).choose (j - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
      rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hpos_j, mul_comm (n.choose j)] at this
      exact this.symm
    have hpr : p ^ r ∣ j * n.choose j := by
      rw [hmul]
      exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
    by_cases htr : t ≤ r
    · have hv : r ≤ padicValNat p (j * n.choose j) :=
        (padicValNat_dvd_iff_le (Nat.mul_ne_zero hj0 hch_pos.ne')).mp hpr
      rw [padicValNat.mul hj0 hch_pos.ne'] at hv
      exact (padicValNat_dvd_iff_le hj0).mpr (by omega)
    · have hm0 : m = 0 := by omega
      rw [hm0, pow_zero]; exact one_dvd j
  have hpm_C : p ^ m ∣ C := by
    have hC_ch : n.choose C = n.choose j := by rw [← Nat.choose_symm hj]
    have hmul : C * n.choose j = n * (n - 1).choose (C - 1) := by
      rw [← hC_ch]
      have := Nat.add_one_mul_choose_eq (n - 1) (C - 1)
      rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hpos_C, mul_comm (n.choose C)] at this
      exact this.symm
    have hpr : p ^ r ∣ C * n.choose j := by
      rw [hmul]
      exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
    by_cases htr : t ≤ r
    · have hv : r ≤ padicValNat p (C * n.choose j) :=
        (padicValNat_dvd_iff_le (Nat.mul_ne_zero hpos_C.ne' hch_pos.ne')).mp hpr
      rw [padicValNat.mul hpos_C.ne' hch_pos.ne'] at hv
      exact (padicValNat_dvd_iff_le hpos_C.ne').mpr (by omega)
    · have hm0 : m = 0 := by omega
      rw [hm0, pow_zero]; exact one_dvd C
  -- Exact identity in ℕ: `C(pn, pj) * P1 = C(n, j) * P2`!
  set I := (Finset.Icc 1 (p * j)).filter (fun k => ¬ p ∣ k)
  set P1 : ℕ := ∏ k ∈ I, k
  set P2 : ℕ := ∏ k ∈ I, (p * C + k)
  have hnat_id : (p * n).choose (p * j) * P1 = n.choose j * P2 := by
    simpa only [hBC] using choose_mul_prod_coprime hp.pos j C
  have hcop_P1 : Nat.Coprime p P1 :=
    nat_coprime_prod_right I id fun k hk => hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hk).2
  -- Show `p^t ∣ C(pn, pj)` from `hnat_id`!
  have hpt_pn : p ^ t ∣ (p * n).choose (p * j) := by
    have hd : p ^ t ∣ (p * n).choose (p * j) * P1 := by
      rw [hnat_id]; exact dvd_mul_of_dvd_left hpt_dvd P2
    exact (hcop_P1.pow_left t).dvd_of_dvd_mul_right hd
  -- Show `p^(3m + 3) ∣ (P2 : ℤ) - (P1 : ℤ)` via `prod_shift_congr_mod_q3`!
  set q := p ^ (m + 1)
  have hq3_eq : q ^ 3 = p ^ (3 * m + 3) := by
    dsimp [q]; rw [← pow_mul]; congr 1; ring
  have hmod_P : ((P2 : ℤ) : ZMod (q ^ 3)) = ((P1 : ℤ) : ZMod (q ^ 3)) := by
    rw [Int.cast_natCast, Int.cast_natCast]
    simpa only [P1, P2, I, Nat.cast_prod] using prod_shift_congr_mod_q3 hp hp3 hpm_j hpm_C
  have hdvd_P : ((p ^ (3 * m + 3) : ℕ) : ℤ) ∣ (P2 : ℤ) - (P1 : ℤ) := by
    rw [← hq3_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hmod_P
  -- Therefore `p^(3m + t + 3) ∣ C(pn, pj) - C(n, j)`!
  have hdvd_sub1 : ((p ^ (3 * m + t + 3) : ℕ) : ℤ) ∣ ((p * n).choose (p * j) : ℤ) - (n.choose j : ℤ) := by
    have hid_Z : (((p * n).choose (p * j) : ℤ) - (n.choose j : ℤ)) * (P1 : ℤ) =
        (n.choose j : ℤ) * ((P2 : ℤ) - (P1 : ℤ)) := by
      have hZ : ((p * n).choose (p * j) : ℤ) * (P1 : ℤ) = (n.choose j : ℤ) * (P2 : ℤ) := by
        exact_mod_cast hnat_id
      linear_combination hZ
    have hd_rhs : ((p ^ (3 * m + t + 3) : ℕ) : ℤ) ∣ (n.choose j : ℤ) * ((P2 : ℤ) - (P1 : ℤ)) := by
      rw [show 3 * m + t + 3 = t + (3 * m + 3) by omega, pow_add, Nat.cast_mul]
      exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hpt_dvd) hdvd_P
    rw [← hid_Z] at hd_rhs
    have hd_nat : p ^ (3 * m + t + 3) ∣ (((p * n).choose (p * j) : ℤ) - (n.choose j : ℤ)).natAbs * P1 := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp hd_rhs
    exact Int.natCast_dvd.mpr ((hcop_P1.pow_left _).dvd_of_dvd_mul_right hd_nat)
  -- And `p^(2*t) ∣ C(pn, pj)^2 + C(pn, pj)*C(n, j) + C(n, j)^2`!
  have hdvd_quad : ((p ^ (2 * t) : ℕ) : ℤ) ∣
      ((p * n).choose (p * j) : ℤ) ^ 2 +
        ((p * n).choose (p * j) : ℤ) * (n.choose j : ℤ) + (n.choose j : ℤ) ^ 2 := by
    have h1 : ((p ^ t : ℕ) : ℤ) ∣ ((p * n).choose (p * j) : ℤ) := Int.natCast_dvd_natCast.mpr hpt_pn
    have h2 : ((p ^ t : ℕ) : ℤ) ∣ (n.choose j : ℤ) := Int.natCast_dvd_natCast.mpr hpt_dvd
    rw [show 2 * t = t + t by omega, pow_add, Nat.cast_mul]
    exact dvd_add (dvd_add (by rw [sq]; exact mul_dvd_mul h1 h1) (mul_dvd_mul h1 h2))
      (by rw [sq]; exact mul_dvd_mul h2 h2)
  -- Multiply together: `p^(3*(m+t)+3) ∣ C(pn,pj)^3 - C(n,j)^3`, and `3*r + 3 ≤ 3*(m+t) + 3`!
  have hdvd_cube : ((p ^ (3 * (m + t) + 3) : ℕ) : ℤ) ∣
      (((p * n).choose (p * j) : ℤ) ^ 3 - (n.choose j : ℤ) ^ 3) := by
    have hfac_cube :
        ((p * n).choose (p * j) : ℤ) ^ 3 - (n.choose j : ℤ) ^ 3 =
          (((p * n).choose (p * j) : ℤ) - (n.choose j : ℤ)) *
            (((p * n).choose (p * j) : ℤ) ^ 2 +
              ((p * n).choose (p * j) : ℤ) * (n.choose j : ℤ) + (n.choose j : ℤ) ^ 2) := by ring
    rw [hfac_cube, show 3 * (m + t) + 3 = (3 * m + t + 3) + (2 * t) by omega, pow_add, Nat.cast_mul]
    exact mul_dvd_mul hdvd_sub1 hdvd_quad
  have hle : 3 * r + 3 ≤ 3 * (m + t) + 3 := by omega
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle)) hdvd_cube

/-! ### Part 3: Full Supercongruence and $p$-adic Valuation Conclusion -/

private lemma a208425_sub_dvd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    let r := padicValNat p n
    ((p ^ (3 * r + 3) : ℕ) : ℤ) ∣ ((a208425 (p * n) : ℤ) - (a208425 n : ℤ)) := by
  intro r
  have : Fact p.Prime := ⟨hp⟩
  set M : ℤ := ((p ^ (3 * r + 3) : ℕ) : ℤ)
  -- Split `a208425 (p * n)` in `EisenZ` into `p ∣ k` and `¬ p ∣ k`!
  have hsplit :
      (a208425 (p * n) : EisenZ) =
        (∑ k ∈ (Finset.range (p * n + 1)).filter (fun k => p ∣ k),
          (((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k) +
        (∑ k ∈ (Finset.range (p * n + 1)).filter (fun k => ¬ p ∣ k),
          (((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k) := by
    rw [a208425_eq_eisenstein_sum (p * n), Finset.sum_filter_add_sum_filter_not]
  -- Every `¬ p ∣ k` term has `M ∣ C(pn, k)^3`!
  have hndiv_term : ∀ k ∈ (Finset.range (p * n + 1)).filter (fun k => ¬ p ∣ k),
      M ∣ ((((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k).re := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hk.2 (by rw [h0]; exact dvd_zero p)
    have hpn_pos : 0 < p * n := lt_of_lt_of_le hk0 (Nat.lt_succ_iff.mp hk.1)
    have hmul : k * (p * n).choose k = (p * n) * (p * n - 1).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (p * n - 1) (k - 1)
      rw [Nat.sub_add_cancel hpn_pos, Nat.sub_add_cancel hk0, mul_comm ((p * n).choose k)] at this
      exact this.symm
    have hp_r1 : p ^ (r + 1) ∣ p * n := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left p pow_padicValNat_dvd
    have hcop_k : Nat.Coprime (p ^ (r + 1)) k :=
      (hp.coprime_iff_not_dvd.mpr hk.2).pow_left (r + 1)
    have hch_dvd : p ^ (r + 1) ∣ (p * n).choose k :=
      hcop_k.dvd_of_dvd_mul_left (by rw [hmul]; exact dvd_mul_of_dvd_left hp_r1 _)
    have hcube_dvd : p ^ (3 * r + 3) ∣ ((p * n).choose k) ^ 3 := by
      rw [show 3 * r + 3 = (r + 1) * 3 by ring, pow_mul]
      exact pow_dvd_pow_of_dvd hch_dvd 3
    set z : EisenZ := (-omega) ^ (p * n) * omega ^ k
    have hre : ((((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k).re =
        ((((p * n).choose k) ^ 3 : ℕ) : ℤ) * z.re := by
      rw [mul_assoc, ← Nat.cast_pow]
      change ((((p * n).choose k) ^ 3 : ℕ) : ℤ) * z.re - 0 * z.im = _
      ring
    rw [hre]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hcube_dvd) z.re
  -- Reindex the `p ∣ k` sum as `j ∈ range (n + 1)` with `(-omega)^n * omega^j`!
  have hdiv_sum :
      ∑ k ∈ (Finset.range (p * n + 1)).filter (fun k => p ∣ k),
        (((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k =
      ∑ j ∈ Finset.range (n + 1),
        (((p * n).choose (p * j) : ℕ) : EisenZ) ^ 3 * (-omega) ^ n * omega ^ j := by
    have hbij :
        ∑ k ∈ (Finset.range (p * n + 1)).filter (fun k => p ∣ k),
          (((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k =
        ∑ j ∈ Finset.range (n + 1),
          (((p * n).choose (p * j) : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ (p * j) := by
      refine Finset.sum_nbij' (fun k => k / p) (fun j => p * j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        obtain ⟨j, rfl⟩ := hk.2
        rw [Nat.mul_div_cancel_left j hp.pos]
        have : j ≤ n := by nlinarith
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨by nlinarith, dvd_mul_right p j⟩
      · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
      · intro j _; exact Nat.mul_div_cancel_left j hp.pos
      · intro k hk
        have hd := (Finset.mem_filter.mp hk).2
        rw [Nat.mul_div_cancel' hd]
    rw [hbij]
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnd3 : ¬ 3 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h; omega
      omega
    have hneg_pow : ∀ m : ℕ, (-omega) ^ m = (-1 : EisenZ) ^ m * omega ^ m := fun m => by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hneg_p : (-1 : EisenZ) ^ (p * n) = (-1 : EisenZ) ^ n := by
      rw [pow_mul, show p = 2 * (p / 2) + 1 by omega, pow_add, pow_mul]
      simp
    rcases hp_mod3 with h1 | h2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hneg_pow (p * n), hneg_pow n, hneg_p]
      simp only [mul_assoc, ← pow_add]
      rw [omega_pow_mod3 (p * n + p * j), omega_pow_mod3 (n + j)]
      congr 3
      rw [← mul_add, Nat.mul_mod, h1, one_mul, Nat.mod_mod]
    · -- For `p ≡ 2 (mod 3)`, reindex `j ↦ n - j`!
      refine Finset.sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j hj; simp only [Finset.mem_range] at hj; omega
      · intro j hj; simp only [Finset.mem_range] at hj; omega
      · intro j hj
        have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
        have hsym : (p * n).choose (p * j) = (p * n).choose (p * (n - j)) := by
          rw [← Nat.choose_symm (Nat.mul_le_mul_left p hjn), ← Nat.mul_sub]
        rw [hsym, hneg_pow (p * n), hneg_pow n, hneg_p]
        simp only [mul_assoc, ← pow_add]
        rw [omega_pow_mod3 (p * n + p * j), omega_pow_mod3 (n + (n - j))]
        congr 3
        have hmod_eq : (p * n + p * j) % 3 = (n + (n - j)) % 3 := by
          rw [← mul_add, Nat.mul_mod, h2]
          omega
        exact hmod_eq
  -- Combine in `EisenZ` and take `.re`!
  have hdiff_E :
      (a208425 (p * n) : EisenZ) - (a208425 n : EisenZ) =
        (∑ j ∈ Finset.range (n + 1),
          ((((p * n).choose (p * j) : ℕ) : EisenZ) ^ 3 - ((n.choose j : ℕ) : EisenZ) ^ 3) *
            (-omega) ^ n * omega ^ j) +
        (∑ k ∈ (Finset.range (p * n + 1)).filter (fun k => ¬ p ∣ k),
          (((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k) := by
    rw [hsplit, hdiv_sum, a208425_eq_eisenstein_sum n, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_re : ∀ (s : Finset ℕ) (f : ℕ → EisenZ),
      (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
    intro s f
    induction s using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EisenZ.add_re, ih]
  have hre_eq :
      ((a208425 (p * n) : ℤ) - (a208425 n : ℤ)) =
        (∑ j ∈ Finset.range (n + 1),
          (((((p * n).choose (p * j) : ℕ) : EisenZ) ^ 3 - ((n.choose j : ℕ) : EisenZ) ^ 3) *
            (-omega) ^ n * omega ^ j).re) +
        (∑ k ∈ (Finset.range (p * n + 1)).filter (fun k => ¬ p ∣ k),
          ((((p * n).choose k : ℕ) : EisenZ) ^ 3 * (-omega) ^ (p * n) * omega ^ k).re) := by
    have := congrArg EisenZ.re hdiff_E
    simpa only [EisenZ.sub_re, EisenZ.add_re, EisenZ.natCast_re, hsum_re] using this
  rw [hre_eq]
  refine dvd_add (Finset.dvd_sum fun j hj => ?_) (Finset.dvd_sum hndiv_term)
  have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
  set z : EisenZ := (-omega) ^ n * omega ^ j
  have hre_j :
      (((((p * n).choose (p * j) : ℕ) : EisenZ) ^ 3 - ((n.choose j : ℕ) : EisenZ) ^ 3) *
        (-omega) ^ n * omega ^ j).re =
      (((p * n).choose (p * j) : ℤ) ^ 3 - (n.choose j : ℤ) ^ 3) * z.re := by
    have hcast :
        (((p * n).choose (p * j) : ℕ) : EisenZ) ^ 3 - ((n.choose j : ℕ) : EisenZ) ^ 3 =
          ((((p * n).choose (p * j) : ℤ) ^ 3 - (n.choose j : ℤ) ^ 3 : ℤ) : EisenZ) := by
      push_cast; rfl
    rw [mul_assoc, hcast]
    change (((p * n).choose (p * j) : ℤ) ^ 3 - (n.choose j : ℤ) ^ 3) * z.re - 0 * z.im = _
    ring
  rw [hre_j]
  exact dvd_mul_of_dvd_left (choose_cube_sub_dvd hp hp3 n j hjn) z.re

/-- Main theorem for **OEIS A208425 Conjecture 1**: for any prime $p > 3$ and positive integer $n$,
$(a(p n) - a(n)) / (p n)^3$ is a $p$-adic integer. -/
theorem conjecture_1_main (p : ℕ) (hp : p.Prime) (hpgt3 : 3 < p) (n : ℕ) (hn : 0 < n) :
    0 ≤ padicValRat p (((a208425 (p * n) : ℚ) - (a208425 n : ℚ)) / ((p * n : ℚ) ^ 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  set d : ℤ := (a208425 (p * n) : ℤ) - (a208425 n : ℤ)
  have hnum_eq : ((a208425 (p * n) : ℚ) - (a208425 n : ℚ)) = (d : ℚ) := by
    simp [d]
  rw [hnum_eq]
  by_cases hd0 : d = 0
  · simp [hd0]
  have hden_ne : ((p * n : ℚ) ^ 3) ≠ 0 := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact pow_ne_zero 3 (mul_ne_zero hp0 hn0)
  have hnum_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.pow,
    show (p * n : ℚ) = ((p * n : ℕ) : ℚ) by push_cast; rfl, padicValRat.of_nat,
    padicValNat.mul hp.ne_zero hn.ne', padicValNat.self hp.one_lt]
  have hdvd : ((p ^ (3 * padicValNat p n + 3) : ℕ) : ℤ) ∣ d := a208425_sub_dvd hp hpgt3 n
  have hdvd_nat : p ^ (3 * padicValNat p n + 3) ∣ d.natAbs := Int.natCast_dvd.mp hdvd
  have hv : 3 * padicValNat p n + 3 ≤ padicValNat p d.natAbs :=
    (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hd0)).mp hdvd_nat
  change 0 ≤ (padicValNat p d.natAbs : ℤ) - (3 : ℤ) * ((1 + padicValNat p n : ℕ) : ℤ)
  omega

end Oeis208425Supercongruence
