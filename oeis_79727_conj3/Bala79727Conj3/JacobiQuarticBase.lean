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

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Bala79727Conj3.InertSupercong

/-!
# Jacobi Quartic Multiplication-by-$p$ Structure for $Y^2 = 1 - 2 t_B X^2 + X^4$

We construct the Jacobi quartic $E_B : Y^2 = 1 - 2 t_B X^2 + X^4$ over $K_7 = \mathbb{Q}(\sqrt{-7})$
with $t_B = 3\sqrt{-7}$, its formal logarithm $L(X) = \sum_{n \ge 0} \frac{P_n(t_B)}{2n+1} X^{2n+1}$,
Euler addition on formal power series and rational functions, the exact height formula
$H([n](X)^2) = 2 n^2$, and the 2-torsion involution $\tau(X, Y) = (1/X, -Y/X^2)$.

The main export `pt_p_poly_structure` proves that for every odd prime $p$, the multiplication-by-$p$
map $g(X) = [p](X) = N(X) / D(X) \in K_7(X)$ (in lowest terms) satisfies:
- $D(0) \neq 0$, $D \cdot g = N$ in $K_7[[X]]$,
- $\deg N = p^2$, $\deg D \le p^2 - 1$,
- $N_{p^2} = \pm D_0$, and
- $D_j = (D_0 / N_{p^2}) \cdot N_{p^2 - j}$ for all $j \le p^2$.
-/

@[expose] public section

namespace Bala79727Conj3

open Polynomial Finset

/-! ### Part 1: Field $K_7 = \mathbb{Q}(\sqrt{-7})$, $\mathbb{Z}[\sqrt{-7}]$, and $\mathbb{Z}[\sqrt{-7}][1/2]$ -/

/-- The quadratic field $K_7 = \mathbb{Q}(\sqrt{-7})$. -/
abbrev K7 := QuadNeg7 ℚ

/-- The integer order $\mathbb{Z}[\sqrt{-7}] \subset K_7$. -/
abbrev Z7 := QuadNeg7 ℤ

/-- Canonical ring inclusion $\mathbb{Z}[\sqrt{-7}] \hookrightarrow \mathbb{Q}(\sqrt{-7})$. -/
def Z7.toK7 : Z7 →+* K7 := QuadNeg7.map (Int.castRingHom ℚ)

@[simp] lemma Z7.toK7_re (a : Z7) : (Z7.toK7 a).re = (a.re : ℚ) := rfl
@[simp] lemma Z7.toK7_im (a : Z7) : (Z7.toK7 a).im = (a.im : ℚ) := rfl

lemma Z7.toK7_injective : Function.Injective Z7.toK7 := by
  intro a b h
  ext
  · exact Int.cast_injective (congrArg QuadNeg7.re h)
  · exact Int.cast_injective (congrArg QuadNeg7.im h)

private lemma k7_norm_ne_zero {a : K7} (ha : a ≠ 0) : a.re ^ 2 + 7 * a.im ^ 2 ≠ 0 := by
  intro h0
  apply ha
  ext
  · change a.re = 0
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  · change a.im = 0
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]

instance : Inv K7 :=
  ⟨fun a => ⟨a.re / (a.re ^ 2 + 7 * a.im ^ 2), -a.im / (a.re ^ 2 + 7 * a.im ^ 2)⟩⟩

instance : Field K7 where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadNeg7.re h; norm_num at this⟩
  mul_inv_cancel a ha := by
    have hn : a.re ^ 2 + 7 * a.im ^ 2 ≠ 0 := k7_norm_ne_zero ha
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

@[simp] lemma k7_ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : K7).re = OfNat.ofNat n := rfl
@[simp] lemma k7_ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : K7).im = 0 := rfl

lemma two_ne_zero_K7 : (2 : K7) ≠ 0 := by
  intro h; have := congrArg QuadNeg7.re h; simp at this

/-- The CM evaluation point $t_B = 3\sqrt{-7} \in K_7$. -/
def tBK7 : K7 := ⟨0, 3⟩

/-- Legendre coefficient $P_n(t_B) \in K_7$. -/
noncomputable def Pcoeff (n : ℕ) : K7 :=
  (legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) tBK7

/-- Elements of $\mathbb{Z}[\sqrt{-7}][1/2] \subset K_7$ (only powers of $2$ in the denominator). -/
def isHalfZ7 (z : K7) : Prop :=
  ∃ (k : ℕ) (a : Z7), z = Z7.toK7 a / (2 : K7) ^ k

lemma isHalfZ7_of_Z7 (a : Z7) : isHalfZ7 (Z7.toK7 a) :=
  ⟨0, a, by simp⟩

lemma isHalfZ7_zero : isHalfZ7 0 := by
  simpa using isHalfZ7_of_Z7 0

lemma isHalfZ7_one : isHalfZ7 1 := by
  simpa using isHalfZ7_of_Z7 1

lemma isHalfZ7_natCast (n : ℕ) : isHalfZ7 (n : K7) := by
  simpa using isHalfZ7_of_Z7 (n : Z7)

lemma isHalfZ7_neg {z : K7} (hz : isHalfZ7 z) : isHalfZ7 (-z) := by
  rcases hz with ⟨k, a, rfl⟩
  exact ⟨k, -a, by simp [neg_div]⟩

lemma isHalfZ7_add {z1 z2 : K7} (h1 : isHalfZ7 z1) (h2 : isHalfZ7 z2) :
    isHalfZ7 (z1 + z2) := by
  rcases h1 with ⟨k1, a1, rfl⟩
  rcases h2 with ⟨k2, a2, rfl⟩
  refine ⟨k1 + k2, a1 * (2 : Z7) ^ k2 + a2 * (2 : Z7) ^ k1, ?_⟩
  have h2ne : (2 : K7) ≠ 0 := two_ne_zero_K7
  have h2k : ∀ k : ℕ, Z7.toK7 ((2 : Z7) ^ k) = (2 : K7) ^ k := by
    intro k; rw [map_pow, map_ofNat]
  simp only [map_add, map_mul, h2k, pow_add]
  field_simp [h2ne]

lemma isHalfZ7_sub {z1 z2 : K7} (h1 : isHalfZ7 z1) (h2 : isHalfZ7 z2) :
    isHalfZ7 (z1 - z2) := by
  rw [sub_eq_add_neg]; exact isHalfZ7_add h1 (isHalfZ7_neg h2)

lemma isHalfZ7_mul {z1 z2 : K7} (h1 : isHalfZ7 z1) (h2 : isHalfZ7 z2) :
    isHalfZ7 (z1 * z2) := by
  rcases h1 with ⟨k1, a1, rfl⟩
  rcases h2 with ⟨k2, a2, rfl⟩
  refine ⟨k1 + k2, a1 * a2, ?_⟩
  simp only [map_mul, pow_add]; ring

lemma isHalfZ7_pow {z : K7} (hz : isHalfZ7 z) (n : ℕ) : isHalfZ7 (z ^ n) := by
  induction n with
  | zero => simpa using isHalfZ7_one
  | succ n ih => rw [pow_succ]; exact isHalfZ7_mul ih hz

lemma isHalfZ7_sum {ι : Type*} (s : Finset ι) (f : ι → K7)
    (hf : ∀ i ∈ s, isHalfZ7 (f i)) : isHalfZ7 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHalfZ7_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHalfZ7_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isHalfZ7_tBK7 : isHalfZ7 tBK7 := by
  refine ⟨0, ⟨0, 3⟩, ?_⟩
  simp only [pow_zero, div_one]
  ext <;> simp [Z7.toK7, tBK7]

lemma intLegendre_eval_Z7_eq (n : ℕ) :
    Z7.toK7 ((intLegendre n).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩) = (2 : K7) ^ n * Pcoeff n := by
  have hmap := congrArg (Polynomial.eval₂ (QuadNeg7.toQuad ℚ) tBK7) (map_intLegendre n)
  rw [eval₂_map] at hmap
  have hhom : Z7.toK7.comp (QuadNeg7.toQuad ℤ) =
      (QuadNeg7.toQuad ℚ).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  have hL : Z7.toK7 ((intLegendre n).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩) =
      (intLegendre n).eval₂ ((QuadNeg7.toQuad ℚ).comp (Int.castRingHom ℚ)) tBK7 := by
    have ht : Z7.toK7 ⟨0, 3⟩ = tBK7 := by ext <;> simp [Z7.toK7, tBK7]
    rw [Polynomial.hom_eval₂, hhom, ht]
  have hR : ((2 : ℚ) ^ n • legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) tBK7 =
      (2 : K7) ^ n * Pcoeff n := by
    rw [← C_mul', eval₂_mul, eval₂_C]
    simp only [map_pow, map_ofNat]
    rfl
  rw [hL, hmap, hR]

lemma isHalfZ7_Pcoeff (n : ℕ) : isHalfZ7 (Pcoeff n) := by
  refine ⟨n, (intLegendre n).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩, ?_⟩
  rw [intLegendre_eval_Z7_eq, mul_div_cancel_left₀ _ (pow_ne_zero n two_ne_zero_K7)]

/-! ### Part 2: Three-term recurrence & generating function for Legendre polynomials -/

private lemma coeff_legendrePolyU_local (n k : ℕ) :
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
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]; simp [Finset.mem_range, hkn]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero,
      Finset.sum_ite_eq' (Finset.range (n + 1)) k]; simp [Finset.mem_range, hkn]

private lemma mul_choose_succ_local (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega),
        Nat.choose_eq_zero_of_lt (show 0 < k + 1 by omega)]; simp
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

private lemma legendrePolyU_three_term (n : ℕ) :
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
    simp only [mul_coeff_zero, coeff_X_zero, coeff_legendrePolyU_local, Nat.choose_zero_right,
      mul_one, Nat.cast_one]
    push_cast; ring
  | succ k =>
    rw [coeff_X_mul, coeff_legendrePolyU_local, coeff_legendrePolyU_local,
      coeff_legendrePolyU_local, coeff_legendrePolyU_local]
    have hk_ne : (((k + 1) ^ 2 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk_ne
    have hid1 : (k + 1) ^ 2 * ((n + 1).choose (k + 1) * (n + 1 + (k + 1)).choose (k + 1)) =
        (n + 1 - k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by
      have ha : (k + 1) * (n + 1).choose (k + 1) = (n + 1 - k) * (n + 1).choose k := by
        have := Nat.choose_succ_right_eq (n + 1) k; linarith
      have hb : (k + 1) * (n + 1 + (k + 1)).choose (k + 1) = (n + 2 + k) * (n + 1 + k).choose k := by
        have h := mul_choose_succ_local (n + 1 + k) k
        rw [show n + 1 + (k + 1) = n + 1 + k + 1 by omega]
        rw [show n + 1 + k + 1 = n + 2 + k by omega] at h ⊢; exact h
      calc (k + 1) ^ 2 * ((n + 1).choose (k + 1) * (n + 1 + (k + 1)).choose (k + 1))
          = ((k + 1) * (n + 1).choose (k + 1)) * ((k + 1) * (n + 1 + (k + 1)).choose (k + 1)) := by ring
        _ = ((n + 1 - k) * (n + 1).choose k) * ((n + 2 + k) * (n + 1 + k).choose k) := by rw [ha, hb]
        _ = (n + 1 - k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by ring
    have hid2 : (k + 1) ^ 2 * ((n + 2).choose (k + 1) * (n + 2 + (k + 1)).choose (k + 1)) =
        (n + 3 + k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by
      have ha : (k + 1) * (n + 2).choose (k + 1) = (n + 2) * (n + 1).choose k :=
        mul_choose_succ_local (n + 1) k
      have hb : (k + 1) * (n + 2 + (k + 1)).choose (k + 1) = (n + 3 + k) * (n + 2 + k).choose k := by
        have h := mul_choose_succ_local (n + 2 + k) k
        rw [show n + 2 + (k + 1) = n + 2 + k + 1 by omega]
        rw [show n + 2 + k + 1 = n + 3 + k by omega] at h ⊢; exact h
      have hc : (n + 2) * (n + 2 + k).choose k = (n + 2 + k) * (n + 1 + k).choose k := by
        have h := mul_choose_succ_local (n + 1 + k) (n + 1)
        have hs1 : (n + 1 + k + 1).choose (n + 1 + 1) = (n + 2 + k).choose k := by
          have hs := Nat.choose_symm (show k ≤ n + 2 + k by omega)
          rw [show n + 2 + k - k = n + 2 by omega] at hs
          simpa [show n + 1 + k + 1 = n + 2 + k by omega] using hs
        have hs2 : (n + 1 + k).choose (n + 1) = (n + 1 + k).choose k := by
          have hs := Nat.choose_symm (show k ≤ n + 1 + k by omega)
          rw [show n + 1 + k - k = n + 1 by omega] at hs; exact hs
        rw [hs1, hs2] at h
        simpa [show n + 1 + k + 1 = n + 2 + k by omega] using h
      calc (k + 1) ^ 2 * ((n + 2).choose (k + 1) * (n + 2 + (k + 1)).choose (k + 1))
          = ((k + 1) * (n + 2).choose (k + 1)) * ((k + 1) * (n + 2 + (k + 1)).choose (k + 1)) := by ring
        _ = ((n + 2) * (n + 1).choose k) * ((n + 3 + k) * (n + 2 + k).choose k) := by rw [ha, hb]
        _ = (n + 3 + k) * ((n + 2) * (n + 2 + k).choose k) * (n + 1).choose k := by ring
        _ = (n + 3 + k) * ((n + 2 + k) * (n + 1 + k).choose k) * (n + 1).choose k := by rw [hc]
        _ = (n + 3 + k) * (n + 2 + k) * ((n + 1).choose k * (n + 1 + k).choose k) := by ring
    have hid3 : (k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)) =
        (n - k) * (n + 1 - k) * ((n + 1).choose k * (n + 1 + k).choose k) := by
      by_cases hkn : k ≤ n
      · have ha : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
          have := Nat.choose_succ_right_eq n k; linarith
        have hb : (k + 1) * (n + (k + 1)).choose (k + 1) = (n + 1 + k) * (n + k).choose k := by
          have h := mul_choose_succ_local (n + k) k
          rw [show n + (k + 1) = n + k + 1 by omega]
          rw [show n + k + 1 = n + 1 + k by omega] at h ⊢; exact h
        have hc : (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
          have h := mul_choose_succ_local n (n - k)
          rw [show n - k + 1 = n + 1 - k by omega] at h
          have hsym1 : (n + 1).choose (n + 1 - k) = (n + 1).choose k :=
            Nat.choose_symm (show k ≤ n + 1 by omega)
          have hsym2 : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
          rw [hsym1, hsym2] at h; linarith
        have hd : (n + 1) * (n + 1 + k).choose k = (n + 1 + k) * (n + k).choose k := by
          have h := mul_choose_succ_local (n + k) n
          have hs1 : (n + k + 1).choose (n + 1) = (n + 1 + k).choose k := by
            have hs := Nat.choose_symm (show k ≤ n + 1 + k by omega)
            rw [show n + 1 + k - k = n + 1 by omega] at hs
            simpa [show n + k + 1 = n + 1 + k by omega] using hs
          have hs2 : (n + k).choose n = (n + k).choose k := by
            have hs := Nat.choose_symm (show k ≤ n + k by omega)
            rw [show n + k - k = n by omega] at hs; exact hs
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
      · rw [Nat.choose_eq_zero_of_lt (by omega), show n - k = 0 by omega]; simp
    have hq1 : (((k + 1) ^ 2 : ℕ) : ℚ) * (((n + 1).choose (k + 1) * (n + 1 + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((n + 1 - k : ℕ) : ℚ) * ((n + 2 + k : ℕ) : ℚ)) * (((n + 1).choose k * (n + 1 + k).choose k : ℕ) : ℚ) := by
      exact_mod_cast hid1
    have hq2 : (((k + 1) ^ 2 : ℕ) : ℚ) * (((n + 2).choose (k + 1) * (n + 2 + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((n + 3 + k : ℕ) : ℚ) * ((n + 2 + k : ℕ) : ℚ)) * (((n + 1).choose k * (n + 1 + k).choose k : ℕ) : ℚ) := by
      exact_mod_cast hid2
    have hq3 : (((k + 1) ^ 2 : ℕ) : ℚ) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((n - k : ℕ) : ℚ) * ((n + 1 - k : ℕ) : ℚ)) * (((n + 1).choose k * (n + 1 + k).choose k : ℕ) : ℚ) := by
      exact_mod_cast hid3
    by_cases hkn : k ≤ n
    · push_cast [Nat.cast_sub hkn, Nat.cast_sub (show k ≤ n + 1 by omega)] at hq1 hq2 hq3 ⊢
      linear_combination ((n : ℚ) + 2) * hq2 - (2 * (n : ℚ) + 3) * hq1 + ((n : ℚ) + 1) * hq3
    · by_cases hkn1 : k = n + 1
      · subst hkn1
        rw [show n + 1 - (n + 1) = 0 by omega] at hq1 hq3
        rw [show n - (n + 1) = 0 by omega] at hq3
        push_cast at hq1 hq2 hq3 ⊢
        linear_combination ((n : ℚ) + 2) * hq2 - (2 * (n : ℚ) + 3) * hq1 + ((n : ℚ) + 1) * hq3
      · rw [Nat.choose_eq_zero_of_lt (show n + 1 < k by omega), zero_mul] at hq1 hq2 hq3 ⊢
        push_cast at hq1 hq2 hq3 ⊢
        linear_combination ((n : ℚ) + 2) * hq2 - (2 * (n : ℚ) + 3) * hq1 + ((n : ℚ) + 1) * hq3

private lemma legendrePoly_three_term (n : ℕ) :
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
  unfold legendrePoly legendrePolyU; simp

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

lemma Pcoeff_zero : Pcoeff 0 = 1 := by
  simp [Pcoeff, legendrePoly_zero]

private lemma eval_legendre_three_term (t : K7) (n : ℕ) :
    ((n + 2 : ℕ) : K7) * (legendrePoly (n + 2)).eval₂ (QuadNeg7.toQuad ℚ) t =
      ((2 * n + 3 : ℕ) : K7) * t * (legendrePoly (n + 1)).eval₂ (QuadNeg7.toQuad ℚ) t -
      ((n + 1 : ℕ) : K7) * (legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) t := by
  have h := congrArg (Polynomial.eval₂ (QuadNeg7.toQuad ℚ) t) (legendrePoly_three_term n)
  simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at h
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
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b f)] at hc
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hc
      have hmid : ∑ k ∈ Finset.range m,
          PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) f = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        have h1 := ih (k + 1) (by omega)
        rw [PowerSeries.coeff_one] at h1
        simp only [Nat.succ_ne_zero, ↓reduceIte] at h1
        rw [h1, zero_mul]
      rw [hmid, zero_add] at hc
      simp only [Nat.sub_self, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, h0, one_mul,
        mul_one] at hc
      have h2 : (2 : K7) * PowerSeries.coeff (m + 1) f = 0 := by linear_combination hc
      have hz := (mul_eq_zero.mp h2).resolve_left two_ne_zero_K7
      rw [PowerSeries.coeff_one]; simp [hz]

/-- Generating function $F(z) = \sum_{n \ge 0} P_n(t) z^n \in K_7[[z]]$ satisfies
$(1 - 2 t z + z^2) F(z)^2 = 1$. -/
lemma legendre_gen_sq (t : K7) :
    let F : PowerSeries K7 := PowerSeries.mk fun n => (legendrePoly n).eval₂ (QuadNeg7.toQuad ℚ) t
    (1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2) * F ^ 2 = 1 := by
  intro F
  set Q : PowerSeries K7 := 1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2
  have hode : Q * PowerSeries.derivative (R := K7) F = (PowerSeries.C t - PowerSeries.X) * F := by
    apply PowerSeries.ext
    intro n
    have hcoeff_F : ∀ k, PowerSeries.coeff k F = (legendrePoly k).eval₂ (QuadNeg7.toQuad ℚ) t :=
      fun k => by simp [F]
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

/-! ### Part 3: Formal logarithm $L(x)$ and Euler addition on $Y^2 = 1 - 2 t_B X^2 + X^4$ -/

/-- Formal series $L'(x) = \sum_{n \ge 0} P_n(t_B) x^{2n} \in K_7[[x]]$. -/
noncomputable def LuDeriv : PowerSeries K7 :=
  PowerSeries.mk fun m => if m % 2 = 0 then Pcoeff (m / 2) else 0

/-- Formal logarithm $L(x) = \sum_{n \ge 0} \frac{P_n(t_B)}{2n + 1} x^{2n+1} \in K_7[[x]]$. -/
noncomputable def Lu : PowerSeries K7 :=
  PowerSeries.mk fun m => if m % 2 = 1 then Pcoeff (m / 2) / (m : K7) else 0

/-- Formal series $y(x) = (1 - 2 t_B x^2 + x^4) L'(x) \in K_7[[x]]$. -/
noncomputable def yPS : PowerSeries K7 :=
  (1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * LuDeriv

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
  simp [LuDeriv, Pcoeff_zero]

lemma curve_mul_LuDeriv_sq :
    (1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * LuDeriv ^ 2 = 1 := by
  set F : PowerSeries K7 := PowerSeries.mk fun n => Pcoeff n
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
      · rw [hgp, if_pos (by omega)]; simp [F]
      · intro d hd; rw [hgp, if_neg (by omega), smul_zero]
    · simp only [hm, ↓reduceIte]
      rw [finsum_eq_zero_of_forall_eq_zero]
      intro d; rw [hgp, if_neg (by omega), smul_zero]
  have hgen := congrArg (PowerSeries.substAlgHom hsub) (legendre_gen_sq tBK7)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X hsub,
    PowerSeries.coe_substAlgHom hsub, ps_subst_C hsub] at hgen
  have hC2 : PowerSeries.C (2 : K7) * PowerSeries.C tBK7 = PowerSeries.C (2 * tBK7) :=
    (map_mul PowerSeries.C (2 : K7) tBK7).symm
  rw [hC2] at hgen
  change (1 - PowerSeries.C (2 * tBK7) * g + g ^ 2) * PowerSeries.subst g F ^ 2 = 1 at hgen
  rw [hsubst_F] at hgen
  have hg2 : g ^ 2 = PowerSeries.X ^ 4 := by simp only [g]; ring
  rw [hg2] at hgen
  exact hgen

lemma yPS_mul_LuDeriv : yPS * LuDeriv = 1 := by
  unfold yPS
  calc (1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * LuDeriv * LuDeriv
      = (1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * LuDeriv ^ 2 := by ring
    _ = 1 := curve_mul_LuDeriv_sq

lemma yPS_sq : yPS ^ 2 = 1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
  unfold yPS
  calc ((1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * LuDeriv) ^ 2
      = (1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
          ((1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * LuDeriv ^ 2) := by ring
    _ = 1 - PowerSeries.C (2 * tBK7) * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
          rw [curve_mul_LuDeriv_sq, mul_one]

lemma constantCoeff_yPS : PowerSeries.constantCoeff yPS = 1 := by
  simp [yPS, constantCoeff_LuDeriv]

lemma subst_LuDeriv_mul_eq_one {X Y : PowerSeries K7}
    (hX0 : PowerSeries.constantCoeff X = 0) (hY0 : PowerSeries.constantCoeff Y = 1)
    (hcurve : Y ^ 2 = 1 - PowerSeries.C (2 * tBK7) * X ^ 2 + X ^ 4) :
    PowerSeries.subst X LuDeriv * Y = 1 := by
  have hsub : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero hX0
  apply powerSeries_eq_one_of_sq_eq_one
  · have h1 := congrArg (PowerSeries.substAlgHom hsub) curve_mul_LuDeriv_sq
    simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X hsub,
      PowerSeries.coe_substAlgHom hsub, ps_subst_C hsub] at h1
    have hC2 : PowerSeries.C (2 : K7) * PowerSeries.C tBK7 = PowerSeries.C (2 * tBK7) :=
      (map_mul PowerSeries.C (2 : K7) tBK7).symm
    rw [hC2] at h1
    rw [mul_pow, hcurve]
    linear_combination h1
  · rw [map_mul, hY0, mul_one, ps_constantCoeff_subst_zero hX0, constantCoeff_LuDeriv]

lemma derivative_subst_Lu_mul {X Y : PowerSeries K7}
    (hX0 : PowerSeries.constantCoeff X = 0) (hY0 : PowerSeries.constantCoeff Y = 1)
    (hcurve : Y ^ 2 = 1 - PowerSeries.C (2 * tBK7) * X ^ 2 + X ^ 4) :
    PowerSeries.derivative (R := K7) (PowerSeries.subst X Lu) * Y =
      PowerSeries.derivative (R := K7) X := by
  have hsub : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero hX0
  rw [PowerSeries.derivative_subst hsub, derivative_Lu]
  calc PowerSeries.subst X LuDeriv * PowerSeries.derivative (R := K7) X * Y
      = (PowerSeries.subst X LuDeriv * Y) * PowerSeries.derivative (R := K7) X := by ring
    _ = PowerSeries.derivative (R := K7) X := by rw [subst_LuDeriv_mul_eq_one hX0 hY0 hcurve, one_mul]

lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {X : PowerSeries R}
    (hX0 : PowerSeries.constantCoeff X = 0) :
    ∀ d j : ℕ, j < d → PowerSeries.coeff j (X ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    intro j hj
    rw [pow_succ', PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have hsum : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
    cases hab1 : ab.1 with
    | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff, hX0, zero_mul]
    | succ a =>
      have hbd : ab.2 < d := by omega
      rw [ih ab.2 hbd, mul_zero]

lemma subst_Lu_injective {X1 X2 : PowerSeries K7}
    (hX1 : PowerSeries.constantCoeff X1 = 0) (hX2 : PowerSeries.constantCoeff X2 = 0)
    (heq : PowerSeries.subst X1 Lu = PowerSeries.subst X2 Lu) : X1 = X2 := by
  have hsub1 : PowerSeries.HasSubst X1 := PowerSeries.HasSubst.of_constantCoeff_zero hX1
  have hsub2 : PowerSeries.HasSubst X2 := PowerSeries.HasSubst.of_constantCoeff_zero hX2
  have hpow_agree : ∀ n, (∀ m < n, PowerSeries.coeff m X1 = PowerSeries.coeff m X2) →
      ∀ d ≥ 1, ∀ j ≤ n, (j < n ∨ d ≥ 2) →
        PowerSeries.coeff j (X1 ^ d) = PowerSeries.coeff j (X2 ^ d) := by
    intro n hagree d hd
    induction d with
    | zero => omega
    | succ d ih =>
      intro j hj hjd
      cases d with
      | zero => rw [zero_add, pow_one, pow_one]; exact hagree j (by omega)
      | succ d =>
        rw [pow_succ' X1 (d + 1), pow_succ' X2 (d + 1), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hsum : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
        cases hab1 : ab.1 with
        | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff, hX1, hX2, zero_mul]
        | succ a =>
          by_cases hab2 : ab.2 = 0
          · rw [hab2, coeff_pow_eq_zero_of_lt hX1 (d + 1) 0 (by omega),
              coeff_pow_eq_zero_of_lt hX2 (d + 1) 0 (by omega), mul_zero, mul_zero]
          · rw [hagree (a + 1) (by omega), ih (by omega) ab.2 (by omega) (Or.inl (by omega))]
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff, hX1, hX2]
    | succ m =>
      have hc := congrArg (PowerSeries.coeff (m + 1)) heq
      rw [PowerSeries.coeff_subst' hsub1, PowerSeries.coeff_subst' hsub2] at hc
      have hfin : ∀ X : PowerSeries K7, PowerSeries.constantCoeff X = 0 →
          ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff (m + 1) (X ^ d) =
          ∑ d ∈ Finset.range (m + 2), PowerSeries.coeff d Lu • PowerSeries.coeff (m + 1) (X ^ d) := by
        intro X hX0
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 2))]
        intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hd (by rw [coeff_pow_eq_zero_of_lt hX0 d (m + 1) (by omega), smul_zero])
      rw [hfin X1 hX1, hfin X2 hX2] at hc
      have hsplit : ∀ f : ℕ → K7,
          ∑ d ∈ Finset.range (m + 2), f d = f 0 + f 1 + ∑ k ∈ Finset.range m, f (k + 2) := by
        intro f; rw [Finset.sum_range_succ', Finset.sum_range_succ']; ring
      rw [hsplit, hsplit] at hc
      have htail : ∑ k ∈ Finset.range m,
          PowerSeries.coeff (k + 2) Lu • PowerSeries.coeff (m + 1) (X1 ^ (k + 2)) =
          ∑ k ∈ Finset.range m,
          PowerSeries.coeff (k + 2) Lu • PowerSeries.coeff (m + 1) (X2 ^ (k + 2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hpow_agree (m + 1) ih (k + 2) (by omega) (m + 1) (le_refl _) (Or.inr (by omega))]
      rw [htail] at hc
      have hLu0 : PowerSeries.coeff 0 Lu = 0 := by simp [Lu]
      have hLu1 : PowerSeries.coeff 1 Lu = 1 := by simp [Lu, Pcoeff_zero]
      simp only [hLu0, hLu1, zero_smul, one_smul, pow_one, zero_add] at hc
      exact add_right_cancel hc

/-- Inverse of any formal power series over $K_7$ with constant coefficient $1$. -/
noncomputable def psInvOfOne (D : PowerSeries K7) (hD : PowerSeries.constantCoeff D = 1) :
    PowerSeries K7 :=
  (((PowerSeries.isUnit_iff_constantCoeff (φ := D)).mpr (by rw [hD]; exact isUnit_one)).unit⁻¹ :
    (PowerSeries K7)ˣ)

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

lemma derivative_mul_inv {N D Dinv : PowerSeries K7} (hDD : D * Dinv = 1) :
    PowerSeries.derivative (R := K7) (N * Dinv) =
      (PowerSeries.derivative (R := K7) N * D - N * PowerSeries.derivative (R := K7) D) * Dinv ^ 2 := by
  have hd0 : PowerSeries.derivative (R := K7) (D * Dinv) = 0 := by rw [hDD, PowerSeries.derivative_one]
  rw [ps_deriv_mul] at hd0
  have hdinv : PowerSeries.derivative (R := K7) Dinv = -(PowerSeries.derivative (R := K7) D * Dinv ^ 2) := by
    calc PowerSeries.derivative (R := K7) Dinv
        = (D * Dinv) * PowerSeries.derivative (R := K7) Dinv := by rw [hDD, one_mul]
      _ = Dinv * (D * PowerSeries.derivative (R := K7) Dinv) := by ring
      _ = Dinv * (-(PowerSeries.derivative (R := K7) D * Dinv)) := by congr 1; linear_combination hd0
      _ = -(PowerSeries.derivative (R := K7) D * Dinv ^ 2) := by ring
  rw [ps_deriv_mul, hdinv]
  calc PowerSeries.derivative (R := K7) N * Dinv + N * -(PowerSeries.derivative (R := K7) D * Dinv ^ 2)
      = PowerSeries.derivative (R := K7) N * (D * Dinv) * Dinv -
          N * PowerSeries.derivative (R := K7) D * Dinv ^ 2 := by rw [hDD, mul_one]; ring
    _ = (PowerSeries.derivative (R := K7) N * D - N * PowerSeries.derivative (R := K7) D) * Dinv ^ 2 := by ring

/-- Euler addition on `PowerSeries K7` for the Jacobi quartic $Y^2 = 1 - 2 t_B X^2 + X^4$. -/
lemma euler_add_ps {X1 Y1 X2 Y2 : PowerSeries K7}
    (hX1 : PowerSeries.constantCoeff X1 = 0) (hY1 : PowerSeries.constantCoeff Y1 = 1)
    (hc1 : Y1 ^ 2 = 1 - PowerSeries.C (2 * tBK7) * X1 ^ 2 + X1 ^ 4)
    (hX2 : PowerSeries.constantCoeff X2 = 0) (hY2 : PowerSeries.constantCoeff Y2 = 1)
    (hc2 : Y2 ^ 2 = 1 - PowerSeries.C (2 * tBK7) * X2 ^ 2 + X2 ^ 4) :
    let D : PowerSeries K7 := 1 - X1 ^ 2 * X2 ^ 2
    have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, hX1]
    let Di : PowerSeries K7 := psInvOfOne D hD0
    let X3 : PowerSeries K7 := (X1 * Y2 + X2 * Y1) * Di
    let Y3 : PowerSeries K7 :=
      (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
        X1 * X2 * (PowerSeries.C (2 * tBK7) * (1 + X1 ^ 2 * X2 ^ 2) -
          2 * (X1 ^ 2 + X2 ^ 2))) * Di ^ 2
    PowerSeries.constantCoeff X3 = 0 ∧
    PowerSeries.constantCoeff Y3 = 1 ∧
    Y3 ^ 2 = 1 - PowerSeries.C (2 * tBK7) * X3 ^ 2 + X3 ^ 4 ∧
    PowerSeries.subst X3 Lu = PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu := by
  intro D hD0 Di X3 Y3
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  have hX3_0 : PowerSeries.constantCoeff X3 = 0 := by simp [X3, hX1, hX2]
  have hY3_0 : PowerSeries.constantCoeff Y3 = 1 := by
    simp [Y3, Di, hX1, hX2, hY1, hY2, constantCoeff_psInvOfOne]
  set T : PowerSeries K7 := PowerSeries.C (2 * tBK7)
  have hY3_curve : Y3 ^ 2 = 1 - T * X3 ^ 2 + X3 ^ 4 := by
    have hpoly :
        (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
          X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) ^ 2 =
        D ^ 4 - T * D ^ 2 * (X1 * Y2 + X2 * Y1) ^ 2 + (X1 * Y2 + X2 * Y1) ^ 4 := by
      set A := 1 + X1 ^ 2 * X2 ^ 2
      set B := T * A - 2 * (X1 ^ 2 + X2 ^ 2)
      have hLHS : (Y1 * Y2 * A - X1 * X2 * B) ^ 2 =
          (Y1 ^ 2 * Y2 ^ 2 * A ^ 2 + X1 ^ 2 * X2 ^ 2 * B ^ 2) - 2 * X1 * X2 * A * B * (Y1 * Y2) := by
        ring
      have hRHS : D ^ 4 - T * D ^ 2 * (X1 * Y2 + X2 * Y1) ^ 2 + (X1 * Y2 + X2 * Y1) ^ 4 =
          (D ^ 4 - T * D ^ 2 * (X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2) +
            ((X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2) ^ 2 + 4 * X1 ^ 2 * X2 ^ 2 * Y1 ^ 2 * Y2 ^ 2)) +
          (-2 * T * D ^ 2 * X1 * X2 + 4 * X1 * X2 * (X1 ^ 2 * Y2 ^ 2 + X2 ^ 2 * Y1 ^ 2)) * (Y1 * Y2) := by
        ring
      rw [hLHS, hRHS, hc1, hc2]
      simp only [A, B, D, T]; ring
    calc Y3 ^ 2
        = (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
            X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) ^ 2 * Di ^ 4 := by
            simp only [Y3, T]; ring
      _ = (D ^ 4 - T * D ^ 2 * (X1 * Y2 + X2 * Y1) ^ 2 + (X1 * Y2 + X2 * Y1) ^ 4) * Di ^ 4 := by
            rw [hpoly]
      _ = (D * Di) ^ 4 - T * (D * Di) ^ 2 * ((X1 * Y2 + X2 * Y1) * Di) ^ 2 +
            ((X1 * Y2 + X2 * Y1) * Di) ^ 4 := by ring
      _ = 1 - T * X3 ^ 2 + X3 ^ 4 := by rw [hDDi, one_pow, one_pow, mul_one]
  have hlog : PowerSeries.subst X3 Lu = PowerSeries.subst X1 Lu + PowerSeries.subst X2 Lu := by
    have hY1_inv : Y1 * psInvOfOne Y1 hY1 = 1 := mul_psInvOfOne Y1 hY1
    have hY2_inv : Y2 * psInvOfOne Y2 hY2 = 1 := mul_psInvOfOne Y2 hY2
    have hY3_inv : Y3 * psInvOfOne Y3 hY3_0 = 1 := mul_psInvOfOne Y3 hY3_0
    have hdT : PowerSeries.derivative (R := K7) T = 0 := PowerSeries.derivative_C
    have h2inv : PowerSeries.C (1 / 2 : K7) * (2 : PowerSeries K7) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have hdY1 : Y1 * PowerSeries.derivative (R := K7) Y1 =
        (-T * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1 := by
      have h := congrArg (PowerSeries.derivative (R := K7)) hc1
      simp only [PowerSeries.derivative_pow, ps_deriv_mul, map_add, map_sub,
        PowerSeries.derivative_one, hdT, zero_mul, zero_add, zero_sub, Nat.cast_ofNat] at h
      have h2 : (2 : PowerSeries K7) * (Y1 * PowerSeries.derivative (R := K7) Y1) =
          (2 : PowerSeries K7) * ((-T * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1) := by
        linear_combination h
      calc Y1 * PowerSeries.derivative (R := K7) Y1
          = PowerSeries.C (1 / 2 : K7) * ((2 : PowerSeries K7) * (Y1 * PowerSeries.derivative (R := K7) Y1)) := by
              rw [← mul_assoc, h2inv, one_mul]
        _ = PowerSeries.C (1 / 2 : K7) *
              ((2 : PowerSeries K7) * ((-T * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1)) := by
              rw [h2]
        _ = (-T * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1 := by
              rw [← mul_assoc, h2inv, one_mul]
    have hdY2 : Y2 * PowerSeries.derivative (R := K7) Y2 =
        (-T * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2 := by
      have h := congrArg (PowerSeries.derivative (R := K7)) hc2
      simp only [PowerSeries.derivative_pow, ps_deriv_mul, map_add, map_sub,
        PowerSeries.derivative_one, hdT, zero_mul, zero_add, zero_sub, Nat.cast_ofNat] at h
      have h2 : (2 : PowerSeries K7) * (Y2 * PowerSeries.derivative (R := K7) Y2) =
          (2 : PowerSeries K7) * ((-T * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2) := by
        linear_combination h
      calc Y2 * PowerSeries.derivative (R := K7) Y2
          = PowerSeries.C (1 / 2 : K7) * ((2 : PowerSeries K7) * (Y2 * PowerSeries.derivative (R := K7) Y2)) := by
              rw [← mul_assoc, h2inv, one_mul]
        _ = PowerSeries.C (1 / 2 : K7) *
              ((2 : PowerSeries K7) * ((-T * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2)) := by
              rw [h2]
        _ = (-T * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2 := by
              rw [← mul_assoc, h2inv, one_mul]
    have hdX3_eq : PowerSeries.derivative (R := K7) X3 * Y1 * Y2 =
        Y3 * (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1) := by
      have hq := derivative_mul_inv (N := X1 * Y2 + X2 * Y1) hDDi
      change PowerSeries.derivative (R := K7) X3 = _ at hq
      have hdD : PowerSeries.derivative (R := K7) D =
          -2 * (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
            X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2) := by
        simp only [D, map_sub, PowerSeries.derivative_one, zero_sub, ps_deriv_mul,
          PowerSeries.derivative_pow, Nat.cast_ofNat]; ring
      have hdN : PowerSeries.derivative (R := K7) (X1 * Y2 + X2 * Y1) =
          PowerSeries.derivative (R := K7) X1 * Y2 + X1 * PowerSeries.derivative (R := K7) Y2 +
          PowerSeries.derivative (R := K7) X2 * Y1 + X2 * PowerSeries.derivative (R := K7) Y1 := by
        simp only [map_add, ps_deriv_mul]; ring
      rw [hq, hdN, hdD]
      simp only [Y3]
      suffices hnum :
          ((PowerSeries.derivative (R := K7) X1 * Y2 + X1 * PowerSeries.derivative (R := K7) Y2 +
            PowerSeries.derivative (R := K7) X2 * Y1 + X2 * PowerSeries.derivative (R := K7) Y1) * D -
           (X1 * Y2 + X2 * Y1) * (-2 * (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
            X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2))) * Y1 * Y2 =
          (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
            X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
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
                X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
              (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1)) * Di ^ 2 := by
                rw [hnum]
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
              (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
                X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2) := by ring
        _ = PowerSeries.derivative (R := K7) X1 * Y1 * (1 - T * X2 ^ 2 + X2 ^ 4) * D +
            X1 * Y1 * ((-T * X2 + 2 * X2 ^ 3) * PowerSeries.derivative (R := K7) X2) * D +
            PowerSeries.derivative (R := K7) X2 * (1 - T * X1 ^ 2 + X1 ^ 4) * Y2 * D +
            X2 * Y2 * ((-T * X1 + 2 * X1 ^ 3) * PowerSeries.derivative (R := K7) X1) * D +
            2 * (X1 * (1 - T * X2 ^ 2 + X2 ^ 4) * Y1 +
              X2 * (1 - T * X1 ^ 2 + X1 ^ 4) * Y2) *
              (X1 * PowerSeries.derivative (R := K7) X1 * X2 ^ 2 +
                X1 ^ 2 * X2 * PowerSeries.derivative (R := K7) X2) := by
              rw [hdY1, hdY2, hc1, hc2]
        _ = (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
              X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
            (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1) := by
            have hR : (Y1 * Y2 * (1 + X1 ^ 2 * X2 ^ 2) -
                X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2))) *
                (PowerSeries.derivative (R := K7) X1 * Y2 + PowerSeries.derivative (R := K7) X2 * Y1) =
                (Y2 ^ 2 * (1 + X1 ^ 2 * X2 ^ 2) * PowerSeries.derivative (R := K7) X1 -
                  X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2)) *
                    PowerSeries.derivative (R := K7) X2) * Y1 +
                (Y1 ^ 2 * (1 + X1 ^ 2 * X2 ^ 2) * PowerSeries.derivative (R := K7) X2 -
                  X1 * X2 * (T * (1 + X1 ^ 2 * X2 ^ 2) - 2 * (X1 ^ 2 + X2 ^ 2)) *
                    PowerSeries.derivative (R := K7) X1) * Y2 := by ring
            rw [hR, hc1, hc2]
            simp only [D, T]; ring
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

/-! ### Part 4: `isHalfZ7PS`, odd/even series, `MatchesPS`, `QuadF`, and `Pt` -/

/-- Formal power series with all coefficients in $\mathbb{Z}[\sqrt{-7}][1/2]$. -/
def isHalfZ7PS (f : PowerSeries K7) : Prop :=
  ∀ n : ℕ, isHalfZ7 (PowerSeries.coeff n f)

lemma isHalfZ7PS_zero : isHalfZ7PS 0 := fun _ => by simp [isHalfZ7_zero]
lemma isHalfZ7PS_one : isHalfZ7PS 1 := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs <;> [exact isHalfZ7_one; exact isHalfZ7_zero]
lemma isHalfZ7PS_C {c : K7} (hc : isHalfZ7 c) : isHalfZ7PS (PowerSeries.C c) := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs <;> [exact hc; exact isHalfZ7_zero]
lemma isHalfZ7PS_X : isHalfZ7PS PowerSeries.X := fun n => by
  rw [PowerSeries.coeff_X]; split_ifs <;> [exact isHalfZ7_one; exact isHalfZ7_zero]
lemma isHalfZ7PS_neg {f : PowerSeries K7} (hf : isHalfZ7PS f) : isHalfZ7PS (-f) := fun n => by
  rw [map_neg]; exact isHalfZ7_neg (hf n)
lemma isHalfZ7PS_add {f g : PowerSeries K7} (hf : isHalfZ7PS f) (hg : isHalfZ7PS g) :
    isHalfZ7PS (f + g) := fun n => by rw [map_add]; exact isHalfZ7_add (hf n) (hg n)
lemma isHalfZ7PS_sub {f g : PowerSeries K7} (hf : isHalfZ7PS f) (hg : isHalfZ7PS g) :
    isHalfZ7PS (f - g) := fun n => by rw [map_sub]; exact isHalfZ7_sub (hf n) (hg n)
lemma isHalfZ7PS_mul {f g : PowerSeries K7} (hf : isHalfZ7PS f) (hg : isHalfZ7PS g) :
    isHalfZ7PS (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact isHalfZ7_sum _ _ (fun ab _ => isHalfZ7_mul (hf ab.1) (hg ab.2))
lemma isHalfZ7PS_pow {f : PowerSeries K7} (hf : isHalfZ7PS f) (k : ℕ) : isHalfZ7PS (f ^ k) := by
  induction k with
  | zero => simpa using isHalfZ7PS_one
  | succ k ih => rw [pow_succ]; exact isHalfZ7PS_mul ih hf

lemma isHalfZ7PS_psInvOfOne {D : PowerSeries K7} (hD0 : PowerSeries.constantCoeff D = 1)
    (hD : isHalfZ7PS D) : isHalfZ7PS (psInvOfOne D hD0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_psInvOfOne]
      exact isHalfZ7_one
    | succ m =>
      have hmul := congrArg (PowerSeries.coeff (m + 1)) (mul_psInvOfOne D hD0)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a D * PowerSeries.coeff b (psInvOfOne D hD0)),
        Finset.sum_range_succ'] at hmul
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hD0, one_mul] at hmul
      have heq : PowerSeries.coeff (m + 1) (psInvOfOne D hD0) =
          - ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) D * PowerSeries.coeff (m + 1 - (k + 1)) (psInvOfOne D hD0) :=
        eq_neg_of_add_eq_zero_right hmul
      rw [heq]
      apply isHalfZ7_neg
      apply isHalfZ7_sum
      intro k hk
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      exact isHalfZ7_mul (hD (k + 1)) (ih (m + 1 - (k + 1)) (by omega))

lemma isHalfZ7PS_LuDeriv : isHalfZ7PS LuDeriv := fun n => by
  simp only [LuDeriv, PowerSeries.coeff_mk]
  split_ifs
  · exact isHalfZ7_Pcoeff (n / 2)
  · exact isHalfZ7_zero

lemma isHalfZ7PS_yPS : isHalfZ7PS yPS := by
  unfold yPS
  exact isHalfZ7PS_mul
    (isHalfZ7PS_add
      (isHalfZ7PS_sub isHalfZ7PS_one
        (isHalfZ7PS_mul (isHalfZ7PS_C (isHalfZ7_mul (isHalfZ7_natCast 2) isHalfZ7_tBK7))
          (isHalfZ7PS_pow isHalfZ7PS_X 2)))
      (isHalfZ7PS_pow isHalfZ7PS_X 4))
    isHalfZ7PS_LuDeriv

/-- Odd formal power series over $K_7$. -/
def isOddPS (f : PowerSeries K7) : Prop :=
  ∀ n : ℕ, n % 2 = 0 → PowerSeries.coeff n f = 0

/-- Even formal power series over $K_7$. -/
def isEvenPS (f : PowerSeries K7) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → PowerSeries.coeff n f = 0

lemma isOddPS_zero : isOddPS 0 := fun _ _ => by simp
lemma isOddPS_X : isOddPS PowerSeries.X := fun n hn => by
  rw [PowerSeries.coeff_X]; split_ifs with h <;> [omega; rfl]
lemma isEvenPS_one : isEvenPS 1 := fun n hn => by
  rw [PowerSeries.coeff_one]; split_ifs with h <;> [omega; rfl]
lemma isEvenPS_C (c : K7) : isEvenPS (PowerSeries.C c) := fun n hn => by
  rw [PowerSeries.coeff_C]; split_ifs with h <;> [omega; rfl]
lemma isOddPS_neg {f : PowerSeries K7} (hf : isOddPS f) : isOddPS (-f) := fun n hn => by
  rw [map_neg, hf n hn, neg_zero]
lemma isOddPS_add {f g : PowerSeries K7} (hf : isOddPS f) (hg : isOddPS g) : isOddPS (f + g) :=
  fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]
lemma isEvenPS_add {f g : PowerSeries K7} (hf : isEvenPS f) (hg : isEvenPS g) : isEvenPS (f + g) :=
  fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]
lemma isEvenPS_sub {f g : PowerSeries K7} (hf : isEvenPS f) (hg : isEvenPS g) : isEvenPS (f - g) :=
  fun n hn => by rw [map_sub, hf n hn, hg n hn, sub_zero]

lemma isOddPS_mul_even {f g : PowerSeries K7} (hf : isOddPS f) (hg : isEvenPS g) :
    isOddPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases ha : ab.1 % 2 = 0
  · rw [hf ab.1 ha, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isOddPS_mul_odd {f g : PowerSeries K7} (hf : isOddPS f) (hg : isOddPS g) :
    isEvenPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases ha : ab.1 % 2 = 0
  · rw [hf ab.1 ha, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isEvenPS_mul_even {f g : PowerSeries K7} (hf : isEvenPS f) (hg : isEvenPS g) :
    isEvenPS (f * g) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases ha : ab.1 % 2 = 1
  · rw [hf ab.1 ha, zero_mul]
  · rw [hg ab.2 (by omega), mul_zero]

lemma isEvenPS_sq_of_odd {f : PowerSeries K7} (hf : isOddPS f) : isEvenPS (f ^ 2) := by
  rw [sq]; exact isOddPS_mul_odd hf hf

lemma isEvenPS_sq_of_even {f : PowerSeries K7} (hf : isEvenPS f) : isEvenPS (f ^ 2) := by
  rw [sq]; exact isEvenPS_mul_even hf hf

lemma isEvenPS_psInvOfOne {D : PowerSeries K7} (hD0 : PowerSeries.constantCoeff D = 1)
    (hD : isEvenPS D) : isEvenPS (psInvOfOne D hD0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ m =>
      have hmul := congrArg (PowerSeries.coeff (m + 1)) (mul_psInvOfOne D hD0)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a D * PowerSeries.coeff b (psInvOfOne D hD0)),
        Finset.sum_range_succ'] at hmul
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hD0, one_mul] at hmul
      have hzero : ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff (k + 1) D * PowerSeries.coeff (m + 1 - (k + 1)) (psInvOfOne D hD0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        by_cases hk1 : (k + 1) % 2 = 1
        · rw [hD (k + 1) hk1, zero_mul]
        · rw [ih (m + 1 - (k + 1)) (by omega) (by omega), mul_zero]
      rw [hzero, zero_add] at hmul
      exact hmul

lemma isEvenPS_LuDeriv : isEvenPS LuDeriv := fun n hn => by
  simp only [LuDeriv, PowerSeries.coeff_mk]
  rw [if_neg (by omega)]

lemma isEvenPS_yPS : isEvenPS yPS := by
  unfold yPS
  have hX4 : (PowerSeries.X : PowerSeries K7) ^ 4 = (PowerSeries.X ^ 2) ^ 2 := by ring
  rw [hX4]
  exact isEvenPS_mul_even
    (isEvenPS_add
      (isEvenPS_sub isEvenPS_one (isEvenPS_mul_even (isEvenPS_C (2 * tBK7)) (isEvenPS_sq_of_odd isOddPS_X)))
      (isEvenPS_sq_of_even (isEvenPS_sq_of_odd isOddPS_X)))
    isEvenPS_LuDeriv

lemma subst_neg_Lu {X : PowerSeries K7} (hX0 : PowerSeries.constantCoeff X = 0) :
    PowerSeries.subst (-X) Lu = -PowerSeries.subst X Lu := by
  have hnegX0 : PowerSeries.constantCoeff (-X) = 0 := by rw [map_neg, hX0, neg_zero]
  have hsub1 : PowerSeries.HasSubst (-X) := PowerSeries.HasSubst.of_constantCoeff_zero hnegX0
  have hsub2 : PowerSeries.HasSubst X := PowerSeries.HasSubst.of_constantCoeff_zero hX0
  apply PowerSeries.ext
  intro m
  rw [map_neg, PowerSeries.coeff_subst' hsub1, PowerSeries.coeff_subst' hsub2, ← finsum_neg_distrib]
  refine finsum_congr fun d => ?_
  by_cases hd : d % 2 = 1
  · have hpow : (-X) ^ d = -(X ^ d) := by
      rw [neg_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hd), neg_one_mul]
    rw [hpow, map_neg, smul_neg]
  · have hLu0 : PowerSeries.coeff d Lu = 0 := by simp only [Lu, PowerSeries.coeff_mk, if_neg hd]
    rw [hLu0, zero_smul, zero_smul, neg_zero]

/-- A rational function $r \in K_7(X)$ matches a formal power series $f \in K_7[[X]]$
at $0$ if $r = N / D$ with $D(0) \neq 0$ and $D \cdot f = N$ in $K_7[[X]]$. -/
def MatchesPS (r : RatFunc K7) (f : PowerSeries K7) : Prop :=
  ∃ (N D : Polynomial K7), D.eval 0 ≠ 0 ∧
    r = algebraMap (Polynomial K7) (RatFunc K7) N / algebraMap (Polynomial K7) (RatFunc K7) D ∧
    (D : PowerSeries K7) * f = (N : PowerSeries K7)

lemma poly_alg_ne_zero_of_eval_zero {D : Polynomial K7} (hD : D.eval 0 ≠ 0) :
    algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := by
  intro h0
  have hD0 : D = 0 := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  rw [hD0, Polynomial.eval_zero] at hD; exact hD rfl

private lemma poly_ps_unit_of_eval_zero {D : Polynomial K7} (hD : D.eval 0 ≠ 0) :
    IsUnit (D : PowerSeries K7) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hcc : PowerSeries.constantCoeff (D : PowerSeries K7) = D.eval 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  rw [hcc]; exact isUnit_iff_ne_zero.mpr hD

lemma MatchesPS_poly (P : Polynomial K7) :
    MatchesPS (algebraMap (Polynomial K7) (RatFunc K7) P) (P : PowerSeries K7) :=
  ⟨P, 1, by simp, by simp, by simp⟩

lemma MatchesPS_zero : MatchesPS 0 0 := by simpa using MatchesPS_poly 0
lemma MatchesPS_one : MatchesPS 1 1 := by simpa using MatchesPS_poly 1
lemma MatchesPS_C (c : K7) :
    MatchesPS (algebraMap (Polynomial K7) (RatFunc K7) (C c)) (PowerSeries.C c) := by
  simpa [Polynomial.coe_C] using MatchesPS_poly (C c)
lemma MatchesPS_X : MatchesPS (algebraMap (Polynomial K7) (RatFunc K7) X) PowerSeries.X := by
  simpa [Polynomial.coe_X] using MatchesPS_poly X

lemma MatchesPS_neg {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) :
    MatchesPS (-r) (-f) := by
  rcases h with ⟨N, D, hD0, hr, hps⟩
  exact ⟨-N, D, hD0, by rw [hr, map_neg, ← neg_div], by rw [Polynomial.coe_neg, mul_neg, hps]⟩

lemma MatchesPS_add {r1 r2 : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) : MatchesPS (r1 + r2) (f1 + f2) := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  have ha1 := poly_alg_ne_zero_of_eval_zero hD1
  have ha2 := poly_alg_ne_zero_of_eval_zero hD2
  refine ⟨N1 * D2 + N2 * D1, D1 * D2, by simp [hD1, hD2], ?_, ?_⟩
  · rw [hr1, hr2, map_add, map_mul, map_mul, map_mul]; field_simp [ha1, ha2]
  · simp only [Polynomial.coe_add, Polynomial.coe_mul]
    calc (D1 : PowerSeries K7) * (D2 : PowerSeries K7) * (f1 + f2)
        = (D2 : PowerSeries K7) * ((D1 : PowerSeries K7) * f1) +
            (D1 : PowerSeries K7) * ((D2 : PowerSeries K7) * f2) := by ring
      _ = (D2 : PowerSeries K7) * (N1 : PowerSeries K7) +
            (D1 : PowerSeries K7) * (N2 : PowerSeries K7) := by rw [hps1, hps2]
      _ = (N1 : PowerSeries K7) * (D2 : PowerSeries K7) +
            (N2 : PowerSeries K7) * (D1 : PowerSeries K7) := by ring

lemma MatchesPS_sub {r1 r2 : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) : MatchesPS (r1 - r2) (f1 - f2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact MatchesPS_add h1 (MatchesPS_neg h2)

lemma MatchesPS_mul {r1 r2 : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r1 f1) (h2 : MatchesPS r2 f2) : MatchesPS (r1 * r2) (f1 * f2) := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  refine ⟨N1 * N2, D1 * D2, by simp [hD1, hD2], by rw [hr1, hr2, map_mul, map_mul]; ring, ?_⟩
  simp only [Polynomial.coe_mul]
  calc (D1 : PowerSeries K7) * (D2 : PowerSeries K7) * (f1 * f2)
      = ((D1 : PowerSeries K7) * f1) * ((D2 : PowerSeries K7) * f2) := by ring
    _ = (N1 : PowerSeries K7) * (N2 : PowerSeries K7) := by rw [hps1, hps2]

lemma MatchesPS_pow {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) (n : ℕ) :
    MatchesPS (r ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using MatchesPS_one
  | succ n ih => rw [pow_succ, pow_succ]; exact MatchesPS_mul ih h

lemma MatchesPS_inv {r : RatFunc K7} {f fi : PowerSeries K7}
    (h : MatchesPS r f) (hfi : f * fi = 1) : MatchesPS r⁻¹ fi := by
  rcases h with ⟨N, D, hD0, hr, hps⟩
  have hN0 : N.eval 0 ≠ 0 := by
    have hcc := congrArg PowerSeries.constantCoeff hps
    have hccD : PowerSeries.constantCoeff (D : PowerSeries K7) = D.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    have hccN : PowerSeries.constantCoeff (N : PowerSeries K7) = N.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
      intro h0
      have h1 := congrArg PowerSeries.constantCoeff hfi
      rw [map_mul, h0, zero_mul, map_one] at h1; exact zero_ne_one h1
    rw [map_mul, hccD, hccN] at hcc; rw [← hcc]; exact mul_ne_zero hD0 hf0
  refine ⟨D, N, hN0, by rw [hr, inv_div], ?_⟩
  calc (N : PowerSeries K7) * fi = ((D : PowerSeries K7) * f) * fi := by rw [hps]
    _ = (D : PowerSeries K7) * (f * fi) := by ring
    _ = (D : PowerSeries K7) := by rw [hfi, mul_one]

lemma MatchesPS_unique_rat {r1 r2 : RatFunc K7} {f : PowerSeries K7}
    (h1 : MatchesPS r1 f) (h2 : MatchesPS r2 f) : r1 = r2 := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  have hpoly_ps : ((N1 * D2 : Polynomial K7) : PowerSeries K7) =
      ((N2 * D1 : Polynomial K7) : PowerSeries K7) := by
    simp only [Polynomial.coe_mul]
    calc (N1 : PowerSeries K7) * (D2 : PowerSeries K7)
        = ((D1 : PowerSeries K7) * f) * (D2 : PowerSeries K7) := by rw [hps1]
      _ = ((D2 : PowerSeries K7) * f) * (D1 : PowerSeries K7) := by ring
      _ = (N2 : PowerSeries K7) * (D1 : PowerSeries K7) := by rw [hps2]
  have hpoly : N1 * D2 = N2 * D1 := Polynomial.coe_injective K7 hpoly_ps
  rw [hr1, hr2, div_eq_div_iff (poly_alg_ne_zero_of_eval_zero hD1) (poly_alg_ne_zero_of_eval_zero hD2)]
  simpa only [map_mul] using congrArg (algebraMap (Polynomial K7) (RatFunc K7)) hpoly

lemma MatchesPS_unique_ps {r : RatFunc K7} {f1 f2 : PowerSeries K7}
    (h1 : MatchesPS r f1) (h2 : MatchesPS r f2) : f1 = f2 := by
  rcases h1 with ⟨N1, D1, hD1, hr1, hps1⟩
  rcases h2 with ⟨N2, D2, hD2, hr2, hps2⟩
  have hpoly : N1 * D2 = N2 * D1 := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul]; rw [hr1] at hr2
    exact (div_eq_div_iff (poly_alg_ne_zero_of_eval_zero hD1) (poly_alg_ne_zero_of_eval_zero hD2)).mp hr2
  have hprod : ((D1 * D2 : Polynomial K7) : PowerSeries K7) * (f1 - f2) = 0 := by
    simp only [Polynomial.coe_mul]
    calc (D1 : PowerSeries K7) * (D2 : PowerSeries K7) * (f1 - f2)
        = ((D1 : PowerSeries K7) * f1) * (D2 : PowerSeries K7) -
            ((D2 : PowerSeries K7) * f2) * (D1 : PowerSeries K7) := by ring
      _ = (N1 : PowerSeries K7) * (D2 : PowerSeries K7) -
            (N2 : PowerSeries K7) * (D1 : PowerSeries K7) := by rw [hps1, hps2]
      _ = ((N1 * D2 : Polynomial K7) : PowerSeries K7) -
            ((N2 * D1 : Polynomial K7) : PowerSeries K7) := by simp [Polynomial.coe_mul]
      _ = 0 := by rw [hpoly, sub_self]
  obtain ⟨u, hu_eq⟩ := poly_ps_unit_of_eval_zero (by simp [hD1, hD2] : (D1 * D2).eval 0 ≠ 0)
  have hsub : f1 - f2 = 0 := by
    calc f1 - f2 = (u⁻¹ : (PowerSeries K7)ˣ) * ((u : PowerSeries K7) * (f1 - f2)) := by
          rw [← mul_assoc]; simp
      _ = (u⁻¹ : (PowerSeries K7)ˣ) * 0 := by rw [hu_eq, hprod]
      _ = 0 := mul_zero _
  exact sub_eq_zero.mp hsub

lemma MatchesPS_num_denom {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) :
    r.denom.eval 0 ≠ 0 ∧ (r.denom : PowerSeries K7) * f = (r.num : PowerSeries K7) := by
  rcases h with ⟨N, D, hD0, hr, hps⟩
  have haD := poly_alg_ne_zero_of_eval_zero hD0
  have haDen : algebraMap (Polynomial K7) (RatFunc K7) r.denom ≠ 0 := by
    intro h0; exact r.denom_ne_zero (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hcross : r.num * D = N * r.denom := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul]
    have hnd : r = algebraMap (Polynomial K7) (RatFunc K7) r.num /
        algebraMap (Polynomial K7) (RatFunc K7) r.denom := (RatFunc.num_div_denom r).symm
    rw [hnd] at hr; exact (div_eq_div_iff haDen haD).mp hr
  have hden0 : r.denom.eval 0 ≠ 0 := by
    intro h0
    have hX_dvd_den : (X : Polynomial K7) ∣ r.denom := by simpa using Polynomial.dvd_iff_isRoot.mpr h0
    have hX_irr : Irreducible (X : Polynomial K7) := Polynomial.irreducible_X
    have hX_prime : Prime (X : Polynomial K7) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hX_irr
    have hX_dvd_prod : (X : Polynomial K7) ∣ r.num * D := by
      rw [hcross]; exact dvd_mul_of_dvd_right hX_dvd_den N
    rcases hX_prime.dvd_or_dvd hX_dvd_prod with hXn | hXD
    · exact hX_irr.not_isUnit (r.isCoprime_num_denom.isUnit_of_dvd' hXn hX_dvd_den)
    · exact hD0 (Polynomial.dvd_iff_isRoot.mp (by simpa using hXD))
  refine ⟨hden0, ?_⟩
  have hmul : (D : PowerSeries K7) * ((r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7)) = 0 := by
    calc (D : PowerSeries K7) * ((r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7))
        = (r.denom : PowerSeries K7) * ((D : PowerSeries K7) * f) -
            ((r.num * D : Polynomial K7) : PowerSeries K7) := by simp [Polynomial.coe_mul]; ring
      _ = (r.denom : PowerSeries K7) * (N : PowerSeries K7) -
            ((N * r.denom : Polynomial K7) : PowerSeries K7) := by rw [hps, hcross]
      _ = 0 := by simp [Polynomial.coe_mul]; ring
  obtain ⟨u, hu⟩ := poly_ps_unit_of_eval_zero hD0
  have hsub : (r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7) = 0 := by
    calc (r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7)
        = (u⁻¹ : (PowerSeries K7)ˣ) *
            ((u : PowerSeries K7) * ((r.denom : PowerSeries K7) * f - (r.num : PowerSeries K7))) := by
          rw [← mul_assoc]; simp
      _ = (u⁻¹ : (PowerSeries K7)ˣ) * 0 := by rw [hu, hmul]
      _ = 0 := mul_zero _
  exact sub_eq_zero.mp hsub

/-- The quartic curve polynomial $F_B(X) = 1 - 2 t_B X^2 + X^4 \in K_7[X]$. -/
noncomputable def F_poly : Polynomial K7 :=
  1 - C (2 * tBK7) * X ^ 2 + X ^ 4

/-- $F_B(X)$ viewed in $K_7(X)$. -/
noncomputable def F_rat : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) F_poly

lemma MatchesPS_F_rat : MatchesPS F_rat (yPS ^ 2) := by
  have h : (F_poly : PowerSeries K7) = yPS ^ 2 := by
    rw [yPS_sq, F_poly]
    simp [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [← h]; exact MatchesPS_poly F_poly

/-- $F_B(X) = 1 - 2 t_B X^2 + X^4$ is not a square in $K_7(X)$ (since $t_B = 3\sqrt{-7} \notin \{\pm 1\}$). -/
lemma F_rat_not_square (c : RatFunc K7) : c ^ 2 ≠ F_rat := by
  intro hsq
  set N := c.num
  set D := c.denom
  have hD : D ≠ 0 := c.denom_ne_zero
  have hcop : IsCoprime N D := c.isCoprime_num_denom
  have haD : algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := by
    intro h0; exact hD (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hpoly : N ^ 2 = F_poly * D ^ 2 := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul, map_pow]
    have hc : c = algebraMap (Polynomial K7) (RatFunc K7) N /
        algebraMap (Polynomial K7) (RatFunc K7) D := (RatFunc.num_div_denom c).symm
    rw [hc, div_pow] at hsq
    simpa [F_rat] using (div_eq_iff (pow_ne_zero 2 haD)).mp hsq
  have hD2_dvd_N2 : D ^ 2 ∣ N ^ 2 := ⟨F_poly, by rw [hpoly, mul_comm]⟩
  have hcop2 : IsCoprime (N ^ 2) (D ^ 2) := (hcop.pow_left).pow_right
  have hD2_unit : IsUnit (D ^ 2) := hcop2.isUnit_of_dvd' hD2_dvd_N2 (dvd_refl _)
  have hD_unit : IsUnit D := (isUnit_pow_iff (show 2 ≠ 0 by decide)).mp hD2_unit
  obtain ⟨u, hu_unit, hDu⟩ := Polynomial.isUnit_iff.mp hD_unit
  set Q : Polynomial K7 := C u⁻¹ * N
  have hQ_sq : Q ^ 2 = F_poly := by
    have hu_ne : u ≠ 0 := hu_unit.ne_zero
    have hCu_ne : C u ≠ (0 : Polynomial K7) := Polynomial.C_ne_zero.mpr hu_ne
    apply mul_left_cancel₀ (pow_ne_zero 2 hCu_ne)
    calc C u ^ 2 * Q ^ 2 = (C u * Q) ^ 2 := by ring
      _ = N ^ 2 := by simp only [Q, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu_ne, map_one, one_mul]
      _ = F_poly * D ^ 2 := hpoly
      _ = C u ^ 2 * F_poly := by rw [← hDu]; ring
  have hF_deg : F_poly.natDegree = 4 := by
    have hlt : (1 - C (2 * tBK7) * X ^ 2 : Polynomial K7).natDegree < (X ^ 4 : Polynomial K7).natDegree := by
      have h1 : (1 - C (2 * tBK7) * X ^ 2 : Polynomial K7).natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      rw [Polynomial.natDegree_X_pow]; omega
    unfold F_poly
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ_deg : Q.natDegree = 2 := by
    have h := congrArg Polynomial.natDegree hQ_sq
    rw [Polynomial.natDegree_pow, hF_deg] at h; omega
  have hQ_coeff : ∀ j > 2, Q.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hF0 : F_poly.coeff 0 = 1 := by simp [F_poly]
  have hF1 : F_poly.coeff 1 = 0 := by
    simp only [F_poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  have hF2 : F_poly.coeff 2 = -(2 * tBK7) := by
    simp only [F_poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  have hF4 : F_poly.coeff 4 = 1 := by
    simp only [F_poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  have h0 : Q.coeff 0 ^ 2 = 1 := by
    have h := congrArg (fun P : Polynomial K7 => P.coeff 0) hQ_sq
    rw [sq, Polynomial.mul_coeff_zero, hF0] at h; simpa [sq] using h
  have h1 : 2 * Q.coeff 0 * Q.coeff 1 = 0 := by
    have h := congrArg (fun P : Polynomial K7 => P.coeff 1) hQ_sq
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hF1] at h
    dsimp only at h
    linear_combination h
  have h4 : Q.coeff 2 ^ 2 = 1 := by
    have h := congrArg (fun P : Polynomial K7 => P.coeff 4) hQ_sq
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hF4] at h
    dsimp only at h
    have hsum : ∑ k ∈ Finset.range 5, Q.coeff k * Q.coeff (4 - k) = Q.coeff 2 * Q.coeff 2 := by
      rw [Finset.sum_eq_single 2]
      · intro k hk hne
        have hlt : k < 5 := Finset.mem_range.mp hk
        by_cases hgt : k > 2
        · rw [hQ_coeff k hgt, zero_mul]
        · rw [hQ_coeff (4 - k) (by omega), mul_zero]
      · intro h2; exact absurd (Finset.mem_range.mpr (by omega)) h2
    rw [hsum] at h; simpa [sq] using h
  have h2 : 2 * Q.coeff 0 * Q.coeff 2 + Q.coeff 1 ^ 2 = -(2 * tBK7) := by
    have h := congrArg (fun P : Polynomial K7 => P.coeff 2) hQ_sq
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hF2] at h
    dsimp only at h
    linear_combination h
  have hq0_ne : Q.coeff 0 ≠ 0 := by intro h0'; rw [h0'] at h0; simp at h0
  have hq1_zero : Q.coeff 1 = 0 :=
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero_K7 hq0_ne)
  rw [hq1_zero, zero_pow (show 2 ≠ 0 by decide), add_zero] at h2
  have hq0_pm : Q.coeff 0 = 1 ∨ Q.coeff 0 = -1 := sq_eq_one_iff.mp h0
  have hq2_pm : Q.coeff 2 = 1 ∨ Q.coeff 2 = -1 := sq_eq_one_iff.mp h4
  have him := congrArg QuadNeg7.im h2
  rcases hq0_pm with ha | ha <;> rcases hq2_pm with hb | hb <;>
    (rw [ha, hb] at him; simp [tBK7] at him)

/-- Elements $c_0 + c_1 y$ of the quadratic function field $K_7(X)[y]/(y^2 - F_B(X))$. -/
@[ext]
structure QuadF where
  c0 : RatFunc K7
  c1 : RatFunc K7

namespace QuadF

noncomputable instance : Zero QuadF := ⟨⟨0, 0⟩⟩
noncomputable instance : One QuadF := ⟨⟨1, 0⟩⟩
noncomputable instance : Add QuadF := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
noncomputable instance : Neg QuadF := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
noncomputable instance : Sub QuadF := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
noncomputable instance : Mul QuadF :=
  ⟨fun a b => ⟨a.c0 * b.c0 + F_rat * a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩⟩
noncomputable instance : NatCast QuadF := ⟨fun n => ⟨n, 0⟩⟩
noncomputable instance : IntCast QuadF := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_c0 : (0 : QuadF).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : QuadF).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : QuadF).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : QuadF).c1 = 0 := rfl
@[simp] lemma add_c0 (a b : QuadF) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : QuadF) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma neg_c0 (a : QuadF) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : QuadF) : (-a).c1 = -a.c1 := rfl
@[simp] lemma sub_c0 (a b : QuadF) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : QuadF) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma mul_c0 (a b : QuadF) : (a * b).c0 = a.c0 * b.c0 + F_rat * a.c1 * b.c1 := rfl
@[simp] lemma mul_c1 (a b : QuadF) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : QuadF).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : QuadF).c1 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : QuadF).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : QuadF).c1 = 0 := rfl

noncomputable instance : CommRing QuadF where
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

private lemma norm_ne_zero {a : QuadF} (ha : a ≠ 0) : a.c0 ^ 2 - F_rat * a.c1 ^ 2 ≠ 0 := by
  intro h0
  by_cases hc1 : a.c1 = 0
  · rw [hc1, zero_pow (show 2 ≠ 0 by decide), mul_zero, sub_zero] at h0
    exact ha (by ext <;> simp [sq_eq_zero_iff.mp h0, hc1])
  · apply F_rat_not_square (a.c0 / a.c1)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hc1)]
    linear_combination h0

noncomputable instance : Inv QuadF :=
  ⟨fun a => ⟨a.c0 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2), -a.c1 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)⟩⟩

noncomputable instance : Field QuadF where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadF.c0 h; simp at this⟩
  mul_inv_cancel a ha := by
    have hn : a.c0 ^ 2 - F_rat * a.c1 ^ 2 ≠ 0 := norm_ne_zero ha
    ext
    · change a.c0 * (a.c0 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) +
        F_rat * a.c1 * (-a.c1 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) = 1
      field_simp [hn]; ring
    · change a.c0 * (-a.c1 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) +
        a.c1 * (a.c0 / (a.c0 ^ 2 - F_rat * a.c1 ^ 2)) = 0
      field_simp [hn]; ring
  inv_zero := by
    ext
    · change (0 : RatFunc K7) / ((0 : RatFunc K7) ^ 2 - F_rat * (0 : RatFunc K7) ^ 2) = 0; simp
    · change -(0 : RatFunc K7) / ((0 : RatFunc K7) ^ 2 - F_rat * (0 : RatFunc K7) ^ 2) = 0; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[simp] lemma ofNat_c0 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadF).c0 = OfNat.ofNat n := rfl
@[simp] lemma ofNat_c1 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadF).c1 = 0 := rfl

noncomputable def ofRat : RatFunc K7 →+* QuadF where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma ofRat_c0 (r : RatFunc K7) : (ofRat r).c0 = r := rfl
@[simp] lemma ofRat_c1 (r : RatFunc K7) : (ofRat r).c1 = 0 := rfl

noncomputable def y : QuadF := ⟨0, 1⟩

@[simp] lemma y_c0 : y.c0 = 0 := rfl
@[simp] lemma y_c1 : y.c1 = 1 := rfl

lemma inv_ofRat (r : RatFunc K7) : (ofRat r)⁻¹ = ofRat r⁻¹ := by
  by_cases hr : r = 0
  · subst hr; simp
  · apply mul_left_cancel₀ (show ofRat r ≠ 0 by intro h; exact hr (congrArg QuadF.c0 h))
    rw [mul_inv_cancel₀ (show ofRat r ≠ 0 by intro h; exact hr (congrArg QuadF.c0 h)),
      ← map_mul, mul_inv_cancel₀ hr, map_one]

end QuadF

/-- Matching between $q = c_0 + c_1 y \in \mathrm{QuadF}$ and $f \in K_7[[X]]$. -/
def MatchesQuadF (q : QuadF) (f : PowerSeries K7) : Prop :=
  ∃ (f0 f1 : PowerSeries K7), MatchesPS q.c0 f0 ∧ MatchesPS q.c1 f1 ∧ f = f0 + f1 * yPS

lemma MatchesQuadF_ofRat {r : RatFunc K7} {f : PowerSeries K7} (h : MatchesPS r f) :
    MatchesQuadF (QuadF.ofRat r) f := ⟨f, 0, h, MatchesPS_zero, by simp⟩
lemma MatchesQuadF_y : MatchesQuadF QuadF.y yPS := ⟨0, 1, MatchesPS_zero, MatchesPS_one, by simp⟩
lemma MatchesQuadF_zero : MatchesQuadF 0 0 := MatchesQuadF_ofRat MatchesPS_zero
lemma MatchesQuadF_one : MatchesQuadF 1 1 := MatchesQuadF_ofRat MatchesPS_one

lemma MatchesQuadF_neg {q : QuadF} {f : PowerSeries K7} (h : MatchesQuadF q f) :
    MatchesQuadF (-q) (-f) := by
  rcases h with ⟨f0, f1, h0, h1, rfl⟩
  exact ⟨-f0, -f1, MatchesPS_neg h0, MatchesPS_neg h1, by ring⟩

lemma MatchesQuadF_add {q1 q2 : QuadF} {f1 f2 : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) : MatchesQuadF (q1 + q2) (f1 + f2) := by
  rcases h1 with ⟨a0, a1, ha0, ha1, rfl⟩
  rcases h2 with ⟨b0, b1, hb0, hb1, rfl⟩
  exact ⟨a0 + b0, a1 + b1, MatchesPS_add ha0 hb0, MatchesPS_add ha1 hb1, by ring⟩

lemma MatchesQuadF_sub {q1 q2 : QuadF} {f1 f2 : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) : MatchesQuadF (q1 - q2) (f1 - f2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact MatchesQuadF_add h1 (MatchesQuadF_neg h2)

lemma MatchesQuadF_mul {q1 q2 : QuadF} {f1 f2 : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) : MatchesQuadF (q1 * q2) (f1 * f2) := by
  rcases h1 with ⟨a0, a1, ha0, ha1, rfl⟩
  rcases h2 with ⟨b0, b1, hb0, hb1, rfl⟩
  refine ⟨a0 * b0 + yPS ^ 2 * a1 * b1, a0 * b1 + a1 * b0, ?_, ?_, by ring⟩
  · exact MatchesPS_add (MatchesPS_mul ha0 hb0) (MatchesPS_mul (MatchesPS_mul MatchesPS_F_rat ha1) hb1)
  · exact MatchesPS_add (MatchesPS_mul ha0 hb1) (MatchesPS_mul ha1 hb0)

lemma MatchesQuadF_pow {q : QuadF} {f : PowerSeries K7} (h : MatchesQuadF q f) (n : ℕ) :
    MatchesQuadF (q ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using MatchesQuadF_one
  | succ n ih => rw [pow_succ, pow_succ]; exact MatchesQuadF_mul ih h

lemma MatchesQuadF_pure {q : QuadF} {f : PowerSeries K7} (h : MatchesQuadF q f) (hc1 : q.c1 = 0) :
    MatchesPS q.c0 f := by
  rcases h with ⟨f0, f1, h0, h1, rfl⟩
  rw [hc1] at h1
  have hf1 : f1 = 0 := MatchesPS_unique_ps h1 MatchesPS_zero
  rw [hf1, zero_mul, add_zero]; exact h0

lemma MatchesQuadF_div_pure {q1 q2 : QuadF} {f1 f2 f2i : PowerSeries K7}
    (h1 : MatchesQuadF q1 f1) (h2 : MatchesQuadF q2 f2) (hc1 : q2.c1 = 0) (hi : f2 * f2i = 1) :
    MatchesQuadF (q1 / q2) (f1 * f2i) := by
  have hq2 : q2 = QuadF.ofRat q2.c0 := by ext <;> simp [hc1]
  rw [div_eq_mul_inv, hq2, QuadF.inv_ofRat]
  exact MatchesQuadF_mul h1 (MatchesQuadF_ofRat (MatchesPS_inv (MatchesQuadF_pure h2 hc1) hi))

lemma MatchesQuadF_unique {q1 q2 : QuadF} {f : PowerSeries K7}
    (h1 : MatchesQuadF q1 f) (h2 : MatchesQuadF q2 f) : q1 = q2 := by
  have hdiff : MatchesQuadF (q1 - q2) 0 := by simpa [sub_self] using MatchesQuadF_sub h1 h2
  rcases hdiff with ⟨f0, f1, hf0, hf1, hsum⟩
  have hf0_eq : f0 = -(f1 * yPS) := by linear_combination -hsum
  have hsq_ps : f0 ^ 2 = f1 ^ 2 * yPS ^ 2 := by rw [hf0_eq]; ring
  have hm_lhs : MatchesPS ((q1 - q2).c0 ^ 2) (f0 ^ 2) := MatchesPS_pow hf0 2
  have hm_rhs : MatchesPS ((q1 - q2).c1 ^ 2 * F_rat) (f1 ^ 2 * yPS ^ 2) :=
    MatchesPS_mul (MatchesPS_pow hf1 2) MatchesPS_F_rat
  rw [← hsq_ps] at hm_rhs
  have hrat := MatchesPS_unique_rat hm_lhs hm_rhs
  have hc1_zero : (q1 - q2).c1 = 0 := by
    by_contra hne
    apply F_rat_not_square ((q1 - q2).c0 / (q1 - q2).c1)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hne), hrat, mul_comm]
  have hc0_zero : (q1 - q2).c0 = 0 := by
    rw [hc1_zero, zero_pow (show 2 ≠ 0 by decide), zero_mul] at hrat
    exact sq_eq_zero_iff.mp hrat
  exact sub_eq_zero.mp (by ext <;> simp [hc0_zero, hc1_zero])

/-- A point on $E_B : Y^2 = 1 - 2 t_B X^2 + X^4$ carrying both formal power series and `QuadF` coordinates. -/
structure Pt where
  X : PowerSeries K7
  Y : PowerSeries K7
  hX0 : PowerSeries.constantCoeff X = 0
  hY0 : PowerSeries.constantCoeff Y = 1
  hcurve : Y ^ 2 = 1 - PowerSeries.C (2 * tBK7) * X ^ 2 + X ^ 4
  hX_odd : isOddPS X
  hY_even : isEvenPS Y
  hX_half : isHalfZ7PS X
  hY_half : isHalfZ7PS Y
  qX : QuadF
  qY : QuadF
  hX_match : MatchesQuadF qX X
  hY_match : MatchesQuadF qY Y
  par : Bool
  hpar : if par then (qX.c0 = 0 ∧ qY.c1 = 0) else (qX.c1 = 0 ∧ qY.c0 = 0)

/-- The constant $2 t_B$ viewed in `QuadF`. -/
noncomputable def twoTBQuadF : QuadF :=
  QuadF.ofRat (algebraMap (Polynomial K7) (RatFunc K7) (C (2 * tBK7)))

lemma MatchesQuadF_twoTBQuadF : MatchesQuadF twoTBQuadF (PowerSeries.C (2 * tBK7)) :=
  MatchesQuadF_ofRat (MatchesPS_C (2 * tBK7))

lemma Pt.qcurve (P : Pt) :
    P.qY ^ 2 = 1 - twoTBQuadF * P.qX ^ 2 + P.qX ^ 4 := by
  apply MatchesQuadF_unique (MatchesQuadF_pow P.hY_match 2)
  rw [P.hcurve]
  exact MatchesQuadF_add
    (MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul MatchesQuadF_twoTBQuadF (MatchesQuadF_pow P.hX_match 2)))
    (MatchesQuadF_pow P.hX_match 4)

lemma Pt.qX_sq_c1 (P : Pt) : (P.qX ^ 2).c1 = 0 := by
  have h := P.hpar
  cases hp : P.par <;> rw [hp] at h <;> simp at h <;> simp [sq, h.1]

/-- The rational function $S(P) = X(P)^2 \in K_7(X)$. -/
noncomputable def Pt.sqRat (P : Pt) : RatFunc K7 := (P.qX ^ 2).c0

lemma Pt.sqRat_matches (P : Pt) : MatchesPS P.sqRat (P.X ^ 2) :=
  MatchesQuadF_pure (MatchesQuadF_pow P.hX_match 2) P.qX_sq_c1

/-- Origin $O = (0, 1)$. -/
noncomputable def zeroPt : Pt where
  X := 0
  Y := 1
  hX0 := by simp
  hY0 := by simp
  hcurve := by simp
  hX_odd := isOddPS_zero
  hY_even := isEvenPS_one
  hX_half := isHalfZ7PS_zero
  hY_half := isHalfZ7PS_one
  qX := 0
  qY := 1
  hX_match := MatchesQuadF_zero
  hY_match := MatchesQuadF_one
  par := true
  hpar := ⟨rfl, rfl⟩

/-- Generator $P_1 = (x, y)$. -/
noncomputable def onePt : Pt where
  X := PowerSeries.X
  Y := yPS
  hX0 := by simp
  hY0 := constantCoeff_yPS
  hcurve := yPS_sq
  hX_odd := isOddPS_X
  hY_even := isEvenPS_yPS
  hX_half := isHalfZ7PS_X
  hY_half := isHalfZ7PS_yPS
  qX := QuadF.ofRat (algebraMap (Polynomial K7) (RatFunc K7) X)
  qY := QuadF.y
  hX_match := MatchesQuadF_ofRat MatchesPS_X
  hY_match := MatchesQuadF_y
  par := false
  hpar := ⟨rfl, rfl⟩

/-- Negation $-P = (-X, Y)$. -/
noncomputable def negPt (P : Pt) : Pt where
  X := -P.X
  Y := P.Y
  hX0 := by rw [map_neg, P.hX0, neg_zero]
  hY0 := P.hY0
  hcurve := by rw [neg_sq, show (-P.X) ^ 4 = P.X ^ 4 by ring]; exact P.hcurve
  hX_odd := isOddPS_neg P.hX_odd
  hY_even := P.hY_even
  hX_half := isHalfZ7PS_neg P.hX_half
  hY_half := P.hY_half
  qX := -P.qX
  qY := P.qY
  hX_match := MatchesQuadF_neg P.hX_match
  hY_match := P.hY_match
  par := P.par
  hpar := by
    have h := P.hpar
    cases hp : P.par <;> rw [hp] at h <;> simp at h <;> simp [h.1, h.2]

/-- Euler addition $P + Q$ on $E_B$. -/
noncomputable def addPt (P Q : Pt) : Pt :=
  let D : PowerSeries K7 := 1 - P.X ^ 2 * Q.X ^ 2
  have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, P.hX0]
  let Di : PowerSeries K7 := psInvOfOne D hD0
  let X3 : PowerSeries K7 := (P.X * Q.Y + Q.X * P.Y) * Di
  let Y3 : PowerSeries K7 :=
    (P.Y * Q.Y * (1 + P.X ^ 2 * Q.X ^ 2) -
      P.X * Q.X * (PowerSeries.C (2 * tBK7) * (1 + P.X ^ 2 * Q.X ^ 2) -
        2 * (P.X ^ 2 + Q.X ^ 2))) * Di ^ 2
  have he := euler_add_ps P.hX0 P.hY0 P.hcurve Q.hX0 Q.hY0 Q.hcurve
  have hD_even : isEvenPS D :=
    isEvenPS_sub isEvenPS_one (isEvenPS_mul_even (isEvenPS_sq_of_odd P.hX_odd) (isEvenPS_sq_of_odd Q.hX_odd))
  have hDi_even : isEvenPS Di := isEvenPS_psInvOfOne hD0 hD_even
  have hD_half : isHalfZ7PS D :=
    isHalfZ7PS_sub isHalfZ7PS_one (isHalfZ7PS_mul (isHalfZ7PS_pow P.hX_half 2) (isHalfZ7PS_pow Q.hX_half 2))
  have hDi_half : isHalfZ7PS Di := isHalfZ7PS_psInvOfOne hD0 hD_half
  have hA_even : isEvenPS (1 + P.X ^ 2 * Q.X ^ 2) :=
    isEvenPS_add isEvenPS_one (isEvenPS_mul_even (isEvenPS_sq_of_odd P.hX_odd) (isEvenPS_sq_of_odd Q.hX_odd))
  have hA_half : isHalfZ7PS (1 + P.X ^ 2 * Q.X ^ 2) :=
    isHalfZ7PS_add isHalfZ7PS_one (isHalfZ7PS_mul (isHalfZ7PS_pow P.hX_half 2) (isHalfZ7PS_pow Q.hX_half 2))
  let qD : QuadF := 1 - P.qX ^ 2 * Q.qX ^ 2
  let qX3 : QuadF := (P.qX * Q.qY + Q.qX * P.qY) / qD
  let qY3 : QuadF :=
    (P.qY * Q.qY * (1 + P.qX ^ 2 * Q.qX ^ 2) -
      P.qX * Q.qX * (twoTBQuadF * (1 + P.qX ^ 2 * Q.qX ^ 2) -
        2 * (P.qX ^ 2 + Q.qX ^ 2))) / qD ^ 2
  have hqD_c1 : qD.c1 = 0 := by
    simp only [qD, QuadF.sub_c1, QuadF.one_c1, QuadF.mul_c1, P.qX_sq_c1, Q.qX_sq_c1]; ring
  have hqD_match : MatchesQuadF qD D :=
    MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul (MatchesQuadF_pow P.hX_match 2) (MatchesQuadF_pow Q.hX_match 2))
  have hqD2_c1 : (qD ^ 2).c1 = 0 := by simp [sq, hqD_c1]
  have hqD2_match : MatchesQuadF (qD ^ 2) (D ^ 2) := MatchesQuadF_pow hqD_match 2
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  have hD2Di2 : D ^ 2 * Di ^ 2 = 1 := by rw [← mul_pow, hDDi, one_pow]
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
        (isEvenPS_mul_even (isEvenPS_mul_even P.hY_even Q.hY_even) hA_even)
        (isEvenPS_mul_even (isOddPS_mul_odd P.hX_odd Q.hX_odd)
          (isEvenPS_sub
            (isEvenPS_mul_even (isEvenPS_C (2 * tBK7)) hA_even)
            (isEvenPS_mul_even
              (by rw [show (2 : PowerSeries K7) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
                  exact isEvenPS_C 2)
              (isEvenPS_add (isEvenPS_sq_of_odd P.hX_odd) (isEvenPS_sq_of_odd Q.hX_odd))))))
      (isEvenPS_sq_of_even hDi_even)
    hX_half := isHalfZ7PS_mul
      (isHalfZ7PS_add (isHalfZ7PS_mul P.hX_half Q.hY_half) (isHalfZ7PS_mul Q.hX_half P.hY_half))
      hDi_half
    hY_half := isHalfZ7PS_mul
      (isHalfZ7PS_sub
        (isHalfZ7PS_mul (isHalfZ7PS_mul P.hY_half Q.hY_half) hA_half)
        (isHalfZ7PS_mul (isHalfZ7PS_mul P.hX_half Q.hX_half)
          (isHalfZ7PS_sub
            (isHalfZ7PS_mul (isHalfZ7PS_C (isHalfZ7_mul (isHalfZ7_natCast 2) isHalfZ7_tBK7)) hA_half)
            (isHalfZ7PS_mul
              (by rw [show (2 : PowerSeries K7) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm]
                  exact isHalfZ7PS_C (isHalfZ7_natCast 2))
              (isHalfZ7PS_add (isHalfZ7PS_pow P.hX_half 2) (isHalfZ7PS_pow Q.hX_half 2))))))
      (isHalfZ7PS_pow hDi_half 2)
    qX := qX3
    qY := qY3
    hX_match := MatchesQuadF_div_pure
      (MatchesQuadF_add (MatchesQuadF_mul P.hX_match Q.hY_match)
        (MatchesQuadF_mul Q.hX_match P.hY_match))
      hqD_match hqD_c1 hDDi
    hY_match := by
      have h2m : MatchesQuadF (2 : QuadF) (2 : PowerSeries K7) := by
        rw [show (2 : QuadF) = 1 + 1 by norm_num, show (2 : PowerSeries K7) = 1 + 1 by norm_num]
        exact MatchesQuadF_add MatchesQuadF_one MatchesQuadF_one
      exact MatchesQuadF_div_pure
        (MatchesQuadF_sub
          (MatchesQuadF_mul (MatchesQuadF_mul P.hY_match Q.hY_match)
            (MatchesQuadF_add MatchesQuadF_one
              (MatchesQuadF_mul (MatchesQuadF_pow P.hX_match 2) (MatchesQuadF_pow Q.hX_match 2))))
          (MatchesQuadF_mul (MatchesQuadF_mul P.hX_match Q.hX_match)
            (MatchesQuadF_sub
              (MatchesQuadF_mul MatchesQuadF_twoTBQuadF
                (MatchesQuadF_add MatchesQuadF_one
                  (MatchesQuadF_mul (MatchesQuadF_pow P.hX_match 2) (MatchesQuadF_pow Q.hX_match 2))))
              (MatchesQuadF_mul h2m
                (MatchesQuadF_add (MatchesQuadF_pow P.hX_match 2) (MatchesQuadF_pow Q.hX_match 2))))))
        hqD2_match hqD2_c1 hD2Di2
    par := (P.par == Q.par)
    hpar := by
      have hqD_inv_c1 : (qD⁻¹).c1 = 0 := by
        have hqD_eq : qD = QuadF.ofRat qD.c0 := by ext <;> simp [hqD_c1]
        rw [hqD_eq, QuadF.inv_ofRat]; rfl
      have hqD2_inv_c1 : ((qD ^ 2)⁻¹).c1 = 0 := by
        have hqD2_eq : qD ^ 2 = QuadF.ofRat (qD ^ 2).c0 := by ext <;> simp [hqD2_c1]
        rw [hqD2_eq, QuadF.inv_ofRat]; rfl
      have hA_c1 : (1 + P.qX ^ 2 * Q.qX ^ 2).c1 = 0 := by
        simp only [QuadF.add_c1, QuadF.one_c1, QuadF.mul_c1, P.qX_sq_c1, Q.qX_sq_c1]; ring
      have hB_c1 : (twoTBQuadF * (1 + P.qX ^ 2 * Q.qX ^ 2) - 2 * (P.qX ^ 2 + Q.qX ^ 2)).c1 = 0 := by
        simp only [QuadF.sub_c1, QuadF.mul_c1, QuadF.add_c1, QuadF.one_c1, QuadF.ofNat_c1,
          twoTBQuadF, QuadF.ofRat_c1, P.qX_sq_c1, Q.qX_sq_c1]; ring
      have hP := P.hpar
      have hQ := Q.hpar
      cases hPp : P.par <;> cases hQp : Q.par <;> simp [hPp, hQp] at hP hQ ⊢
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c0, QuadF.add_c0, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c1, QuadF.sub_c1, QuadF.mul_c0,
            hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c1, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c0, QuadF.sub_c0, QuadF.sub_c1,
            QuadF.mul_c1, hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c1, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c0, QuadF.sub_c0, QuadF.sub_c1,
            QuadF.mul_c1, hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring
      · obtain ⟨hPx, hPy⟩ := hP; obtain ⟨hQx, hQy⟩ := hQ
        refine ⟨?_, ?_⟩
        · simp only [qX3, div_eq_mul_inv, QuadF.mul_c0, QuadF.add_c0, QuadF.add_c1,
            hPx, hPy, hQx, hQy, hqD_inv_c1]; ring
        · simp only [qY3, div_eq_mul_inv, QuadF.mul_c1, QuadF.sub_c1, QuadF.mul_c0,
            hPx, hPy, hQx, hQy, hA_c1, hB_c1, hqD2_inv_c1]; ring }

lemma subst_Lu_zeroPt : PowerSeries.subst zeroPt.X Lu = 0 :=
  PowerSeries.subst_zero_of_constantCoeff_zero constantCoeff_Lu

lemma subst_Lu_onePt : PowerSeries.subst onePt.X Lu = Lu :=
  PowerSeries.X_subst Lu

lemma subst_Lu_negPt (P : Pt) :
    PowerSeries.subst (negPt P).X Lu = -PowerSeries.subst P.X Lu :=
  subst_neg_Lu P.hX0

lemma subst_Lu_addPt (P Q : Pt) :
    PowerSeries.subst (addPt P Q).X Lu =
      PowerSeries.subst P.X Lu + PowerSeries.subst Q.X Lu :=
  (euler_add_ps P.hX0 P.hY0 P.hcurve Q.hX0 Q.hY0 Q.hcurve).2.2.2

/-- Natural-number scalar multiplication $[n] P$ on `Pt`. -/
noncomputable def nsmulPt : ℕ → Pt → Pt
  | 0, _ => zeroPt
  | n + 1, P => addPt (nsmulPt n P) P

lemma subst_Lu_nsmulPt (n : ℕ) (P : Pt) :
    PowerSeries.subst (nsmulPt n P).X Lu = PowerSeries.C (n : K7) * PowerSeries.subst P.X Lu := by
  induction n with
  | zero => simp [nsmulPt, subst_Lu_zeroPt]
  | succ n ih =>
    simp only [nsmulPt, subst_Lu_addPt, ih, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

lemma pt_sqRat_eq_of_Lu_eq {P Q : Pt}
    (h : PowerSeries.subst P.X Lu = PowerSeries.subst Q.X Lu) : P.sqRat = Q.sqRat := by
  have hX : P.X = Q.X := subst_Lu_injective P.hX0 Q.hX0 h
  have h1 := P.sqRat_matches
  rw [hX] at h1
  exact MatchesPS_unique_rat h1 Q.sqRat_matches

lemma nsmulPt_par_onePt (n : ℕ) : (nsmulPt n onePt).par = decide (n % 2 = 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((nsmulPt n onePt).par == onePt.par) = decide ((n + 1) % 2 = 0)
    rw [ih, show onePt.par = false from rfl]
    by_cases hn : n % 2 = 0
    · simp [hn, show (n + 1) % 2 ≠ 0 by omega]
    · simp [hn, show (n + 1) % 2 = 0 by omega]

lemma nsmulPt_qX_c1_eq_zero_of_odd {n : ℕ} (hodd : n % 2 = 1) :
    (nsmulPt n onePt).qX.c1 = 0 := by
  have hp := (nsmulPt n onePt).hpar
  rw [nsmulPt_par_onePt, decide_eq_false (by omega)] at hp
  exact hp.1

end Bala79727Conj3
