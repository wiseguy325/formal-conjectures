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

public import Mathlib.Order.Lattice.Nat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathoverflow513363

/-- Conway's nim-multiplication of natural numbers. -/
noncomputable def nimMul (a b : ℕ) : ℕ :=
  sInf {z : ℕ | ∀ a' : Fin a, ∀ b' : Fin b,
    z ≠ Nat.xor (Nat.xor (nimMul a' b) (nimMul a b')) (nimMul a' b')}
termination_by a + b
decreasing_by all_goals omega

/-- The integer matrix $(i\otimes j)_{1\le i,j\le n}$. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (nimMul (i + 1) (j + 1) : ℤ)

section Proof

/-! ### Bitwise XOR helpers -/

private lemma x_comm (a b : ℕ) : Nat.xor a b = Nat.xor b a := Nat.xor_comm a b

private lemma x_assoc (a b c : ℕ) :
    Nat.xor (Nat.xor a b) c = Nat.xor a (Nat.xor b c) := Nat.xor_assoc a b c

private lemma x_self (a : ℕ) : Nat.xor a a = 0 := Nat.xor_self a

private lemma x_zero (a : ℕ) : Nat.xor a 0 = a := Nat.xor_zero a

private lemma zero_x (a : ℕ) : Nat.xor 0 a = a := Nat.zero_xor a

private lemma xor_left_comm (a b c : ℕ) :
    Nat.xor a (Nat.xor b c) = Nat.xor b (Nat.xor a c) := by
  rw [← x_assoc, x_comm a b, x_assoc]

private lemma xor_cancel_left (a b : ℕ) :
    Nat.xor a (Nat.xor a b) = b := by
  rw [← x_assoc, x_self, zero_x]

private lemma xor_eq_zero_iff (a b : ℕ) : Nat.xor a b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (Nat.xor a) h
    rw [xor_cancel_left, x_zero] at this
    exact this.symm
  · rintro rfl
    exact x_self a

private lemma xor_lt_pow {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    Nat.xor a b < 2 ^ m :=
  Nat.xor_lt_two_pow ha hb

private lemma testBit_mul_pow_add : ∀ (m q r i : ℕ), r < 2 ^ m →
    (2 ^ m * q + r).testBit i = if i < m then r.testBit i else q.testBit (i - m)
  | 0, q, r, i, hr => by
    have : r = 0 := by simpa using hr
    subst this
    simp
  | m + 1, q, r, 0, _ => by
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hmod : (2 ^ (m + 1) * q + r) % 2 = r % 2 := by
      rw [hpow, mul_assoc]
      omega
    simp [hmod]
  | m + 1, q, r, i + 1, hr => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hdiv : (2 ^ (m + 1) * q + r) / 2 = 2 ^ m * q + r / 2 := by
      rw [hpow, mul_assoc]
      omega
    have hr2 : r / 2 < 2 ^ m := by
      rw [hpow] at hr
      omega
    rw [hdiv, testBit_mul_pow_add m q (r / 2) i hr2]
    simp [Nat.succ_sub_succ_eq_sub]

private lemma xor_split {m a1 a0 b1 b0 : ℕ} (ha0 : a0 < 2 ^ m) (hb0 : b0 < 2 ^ m) :
    Nat.xor (2 ^ m * a1 + a0) (2 ^ m * b1 + b0) =
      2 ^ m * Nat.xor a1 b1 + Nat.xor a0 b0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h0 : Nat.xor a0 b0 < 2 ^ m := xor_lt_pow ha0 hb0
  change ((2 ^ m * a1 + a0) ^^^ (2 ^ m * b1 + b0)).testBit i = _
  rw [Nat.testBit_xor, testBit_mul_pow_add m a1 a0 i ha0,
    testBit_mul_pow_add m b1 b0 i hb0, testBit_mul_pow_add m _ _ i h0]
  split_ifs
  · exact (Nat.testBit_xor a0 b0 i).symm
  · exact (Nat.testBit_xor a1 b1 (i - m)).symm

private lemma mul_add_div_pow {Q q r : ℕ} (hr : r < Q) : (Q * q + r) / Q = q := by
  have hQ : 0 < Q := Nat.zero_lt_of_lt hr
  rw [Nat.mul_add_div hQ, Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_pow {Q q r : ℕ} (hr : r < Q) : (Q * q + r) % Q = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma xor_div_pow (m a b : ℕ) :
    Nat.xor a b / 2 ^ m = Nat.xor (a / 2 ^ m) (b / 2 ^ m) := by
  have hQ : 0 < 2 ^ m := Nat.two_pow_pos m
  have ha : a = 2 ^ m * (a / 2 ^ m) + a % 2 ^ m := (Nat.div_add_mod a (2 ^ m)).symm
  have hb : b = 2 ^ m * (b / 2 ^ m) + b % 2 ^ m := (Nat.div_add_mod b (2 ^ m)).symm
  conv_lhs => rw [ha, hb]
  rw [xor_split (Nat.mod_lt a hQ) (Nat.mod_lt b hQ)]
  exact mul_add_div_pow (xor_lt_pow (Nat.mod_lt a hQ) (Nat.mod_lt b hQ))

private lemma xor_mod_pow (m a b : ℕ) :
    Nat.xor a b % 2 ^ m = Nat.xor (a % 2 ^ m) (b % 2 ^ m) := by
  have hQ : 0 < 2 ^ m := Nat.two_pow_pos m
  have ha : a = 2 ^ m * (a / 2 ^ m) + a % 2 ^ m := (Nat.div_add_mod a (2 ^ m)).symm
  have hb : b = 2 ^ m * (b / 2 ^ m) + b % 2 ^ m := (Nat.div_add_mod b (2 ^ m)).symm
  conv_lhs => rw [ha, hb]
  rw [xor_split (Nat.mod_lt a hQ) (Nat.mod_lt b hQ)]
  exact mul_add_mod_pow (xor_lt_pow (Nat.mod_lt a hQ) (Nat.mod_lt b hQ))

private lemma xor_mex_aux : ∀ s p q z : ℕ, p + q = s → z < Nat.xor p q →
    Nat.xor z q < p ∨ Nat.xor p z < q := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p q z hs hz
    have hd : ∀ u v : ℕ, Nat.xor u v / 2 = Nat.xor (u / 2) (v / 2) := by
      intro u v; simpa using xor_div_pow 1 u v
    have hm : ∀ u v : ℕ, Nat.xor u v % 2 = Nat.xor (u % 2) (v % 2) := by
      intro u v; simpa using xor_mod_pow 1 u v
    by_cases hlt : z / 2 < Nat.xor p q / 2
    · rw [hd] at hlt
      have hpos : 0 < p / 2 + q / 2 := by
        by_contra h0
        have hp0 : p / 2 = 0 := by omega
        have hq0 : q / 2 = 0 := by omega
        simp [hp0, hq0] at hlt
      rcases ih (p / 2 + q / 2) (by omega) (p / 2) (q / 2) (z / 2) rfl hlt with h1 | h2
      · left; have := hd z q; omega
      · right; have := hd p z; omega
    · have heq : z / 2 = Nat.xor (p / 2) (q / 2) := by
        have := hd p q; omega
      have hz0 : z % 2 = 0 := by omega
      have hpq1 : Nat.xor (p % 2) (q % 2) = 1 := by
        have := hm p q; omega
      have hzq_d : Nat.xor z q / 2 = p / 2 := by
        rw [hd, heq, x_assoc, x_self, x_zero]
      have hpz_d : Nat.xor p z / 2 = q / 2 := by
        rw [hd, heq, xor_cancel_left]
      rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with hp | hp <;>
        rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with hq | hq
      · simp [hp, hq] at hpq1
      · right
        have hpz_m : Nat.xor p z % 2 = 0 := by rw [hm, hp, hz0]; rfl
        omega
      · left
        have hzq_m : Nat.xor z q % 2 = 0 := by rw [hm, hz0, hq]; rfl
        omega
      · simp [hp, hq] at hpq1

private lemma xor_mex {p q z : ℕ} (hz : z < Nat.xor p q) :
    Nat.xor z q < p ∨ Nat.xor p z < q :=
  xor_mex_aux (p + q) p q z rfl hz

private lemma xor_mul_add {m q r : ℕ} (hr : r < 2 ^ m) :
    Nat.xor (2 ^ m * q) r = 2 ^ m * q + r := by
  have h := xor_split (m := m) (a1 := q) (a0 := 0) (b1 := 0) (b0 := r)
    (Nat.two_pow_pos m) hr
  simpa [x_zero, zero_x] using h

private lemma mod_mul_self_split {Q a : ℕ} (hQ : 0 < Q) :
    a % (Q * Q) = Q * ((a / Q) % Q) + a % Q := by
  have h1 : a = Q * Q * (a / Q / Q) + (Q * ((a / Q) % Q) + a % Q) := by
    have ha := (Nat.div_add_mod a Q).symm
    have hq := (Nat.div_add_mod (a / Q) Q).symm
    calc a = Q * (a / Q) + a % Q := ha
      _ = Q * (Q * (a / Q / Q) + (a / Q) % Q) + a % Q := by rw [← hq]
      _ = Q * Q * (a / Q / Q) + (Q * ((a / Q) % Q) + a % Q) := by ring
  have hlt : Q * ((a / Q) % Q) + a % Q < Q * Q := by
    have hq1 : (a / Q) % Q + 1 ≤ Q := Nat.mod_lt _ hQ
    have hr1 : a % Q < Q := Nat.mod_lt _ hQ
    calc Q * ((a / Q) % Q) + a % Q < Q * ((a / Q) % Q) + Q := by omega
      _ = Q * ((a / Q) % Q + 1) := by ring
      _ ≤ Q * Q := Nat.mul_le_mul_left Q hq1
  conv_lhs => rw [h1]
  exact mul_add_mod_pow hlt

private lemma mul_add_lt_mul {Q q r B : ℕ} (hq : q < B) (hr : r < Q) :
    Q * q + r < Q * B := by
  calc Q * q + r < Q * q + Q := by omega
    _ = Q * (q + 1) := by ring
    _ ≤ Q * B := Nat.mul_le_mul_left Q hq

/-! ### Conway's Fermat 2-power tower -/

private def extMul (m : ℕ) (f : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  let Q := 2 ^ m
  let H := 2 ^ (m - 1)
  let a1 := a / Q
  let a0 := a % Q
  let b1 := b / Q
  let b0 := b % Q
  let p11 := f a1 b1
  Q * Nat.xor (Nat.xor p11 (f a1 b0)) (f a0 b1) + Nat.xor (f H p11) (f a0 b0)

private def nm : ℕ → ℕ → ℕ → ℕ
  | 0 => fun a b => (a % 2) * (b % 2)
  | k + 1 => extMul (2 ^ k) (nm k)

private structure IsTower (m : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  m_pos : 1 ≤ m
  lt : ∀ a b, f a b < 2 ^ m
  comm : ∀ a b, f a b = f b a
  assoc : ∀ a b c, f (f a b) c = f a (f b c)
  zero_left : ∀ a, f 0 a = 0
  one_left : ∀ a, f 1 a = a % 2 ^ m
  xor_left : ∀ a b c, f (Nat.xor a b) c = Nat.xor (f a c) (f b c)
  as_lt : ∀ x, Nat.xor (f x x) (x % 2 ^ m) < 2 ^ (m - 1)
  inv : ∀ a, 0 < a → a < 2 ^ m → ∃ b, b < 2 ^ m ∧ f a b = 1
  sqrt : ∀ y, y < 2 ^ m → ∃ x, x < 2 ^ m ∧ f x x = y
  invAS : ∀ z, z < 2 ^ (m - 1) → ∃ x, x < 2 ^ m ∧ Nat.xor (f x x) x = z
  surj : ∀ a b z, a < 2 ^ m → b < 2 ^ m → z < f a b →
    ∃ a' b', a' < a ∧ b' < b ∧ f (Nat.xor a a') (Nat.xor b b') = Nat.xor (f a b) z

private lemma IsTower.zero_right {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a : ℕ) :
    f a 0 = 0 := by
  rw [h.comm, h.zero_left]

private lemma IsTower.one_right {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a : ℕ) :
    f a 1 = a % 2 ^ m := by
  rw [h.comm, h.one_left]

private lemma IsTower.one_mul_of_lt {m a : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (ha : a < 2 ^ m) : f 1 a = a := by
  rw [h.one_left, Nat.mod_eq_of_lt ha]

private lemma IsTower.mul_one_of_lt {m a : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (ha : a < 2 ^ m) : f a 1 = a := by
  rw [h.one_right, Nat.mod_eq_of_lt ha]

private lemma IsTower.xor_right {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a b c : ℕ) :
    f a (Nat.xor b c) = Nat.xor (f a b) (f a c) := by
  rw [h.comm, h.xor_left, h.comm b a, h.comm c a]

private lemma IsTower.mul_left_comm {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (a b c : ℕ) : f a (f b c) = f b (f a c) := by
  rw [← h.assoc, h.comm a b, h.assoc]

private lemma IsTower.mul_mul_mul_comm {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (a b c d : ℕ) : f (f a b) (f c d) = f (f a c) (f b d) := by
  simp only [h.assoc, h.mul_left_comm]

private lemma IsTower.mul_eq_zero_iff {m a b : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (ha : a < 2 ^ m) (hb : b < 2 ^ m) : f a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro hab
    by_contra hne
    rcases not_or.1 hne with ⟨ha0, hb0⟩
    rcases h.inv a (Nat.pos_of_ne_zero ha0) ha with ⟨u, _, hu⟩
    rcases h.inv b (Nat.pos_of_ne_zero hb0) hb with ⟨v, _, hv⟩
    have h1 : f (f a b) (f u v) = 1 := by
      rw [h.mul_mul_mul_comm, hu, hv, h.one_left]
      have : 1 < 2 ^ m := Nat.one_lt_two_pow (by have := h.m_pos; omega)
      exact Nat.mod_eq_of_lt this
    rw [hab, h.zero_left] at h1
    omega
  · rintro (rfl | rfl)
    · exact h.zero_left b
    · exact h.zero_right a

private lemma isTower_zero : IsTower 1 (nm 0) where
  m_pos := le_rfl
  lt a b := by
    change (a % 2) * (b % 2) < 2
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
      rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
      simp [ha, hb]
  comm a b := by change (a % 2) * (b % 2) = (b % 2) * (a % 2); ring
  assoc a b c := by
    change ((a % 2) * (b % 2)) % 2 * (c % 2) = (a % 2) * (((b % 2) * (c % 2)) % 2)
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
      rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
      rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with hc | hc <;>
      simp [ha, hb, hc]
  zero_left a := by simp [nm]
  one_left a := by simp [nm]
  xor_left a b c := by
    change (Nat.xor a b % 2) * (c % 2) = Nat.xor ((a % 2) * (c % 2)) ((b % 2) * (c % 2))
    have hm : Nat.xor a b % 2 = Nat.xor (a % 2) (b % 2) := by simpa using xor_mod_pow 1 a b
    rw [hm]
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
      rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
      rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with hc | hc <;>
      simp [ha, hb, hc]
  as_lt x := by
    change Nat.xor ((x % 2) * (x % 2)) (x % 2) < 1
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;> simp [hx]
  inv a ha0 ha2 := ⟨1, by omega, by
    have : a = 1 := by omega
    subst this; rfl⟩
  sqrt y hy := ⟨y, hy, by
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> rfl⟩
  invAS z hz := ⟨0, by omega, by
    have : z = 0 := by omega
    subst this; rfl⟩
  surj a b z ha hb hz := by
    change z < (a % 2) * (b % 2) at hz
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simp at hz
    · simp at hz
    · simp at hz
    · have : z = 0 := by simp at hz; omega
      subst this
      exact ⟨0, 0, by omega, by omega, rfl⟩

private lemma extMul_mk {m : ℕ} (f : ℕ → ℕ → ℕ) {a1 a0 b1 b0 : ℕ}
    (ha0 : a0 < 2 ^ m) (hb0 : b0 < 2 ^ m) :
    extMul m f (2 ^ m * a1 + a0) (2 ^ m * b1 + b0) =
      2 ^ m * Nat.xor (Nat.xor (f a1 b1) (f a1 b0)) (f a0 b1) +
        Nat.xor (f (2 ^ (m - 1)) (f a1 b1)) (f a0 b0) := by
  simp only [extMul, mul_add_div_pow ha0, mul_add_mod_pow ha0,
    mul_add_div_pow hb0, mul_add_mod_pow hb0]

private lemma extMul_sq {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) {a1 a0 : ℕ}
    (ha0 : a0 < 2 ^ m) :
    extMul m f (2 ^ m * a1 + a0) (2 ^ m * a1 + a0) =
      2 ^ m * f a1 a1 + Nat.xor (f (2 ^ (m - 1)) (f a1 a1)) (f a0 a0) := by
  rw [extMul_mk f ha0 ha0, h.comm a0 a1, x_assoc, x_self, x_zero]

private lemma extMul_hi_lt {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a1 a0 b1 b0 : ℕ) :
    Nat.xor (Nat.xor (f a1 b1) (f a1 b0)) (f a0 b1) < 2 ^ m :=
  xor_lt_pow (xor_lt_pow (h.lt _ _) (h.lt _ _)) (h.lt _ _)

private lemma extMul_lo_lt {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a1 a0 b1 b0 : ℕ) :
    Nat.xor (f (2 ^ (m - 1)) (f a1 b1)) (f a0 b0) < 2 ^ m :=
  xor_lt_pow (h.lt _ _) (h.lt _ _)

private lemma extMul_xor_left {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a b c : ℕ) :
    extMul m f (Nat.xor a b) c = Nat.xor (extMul m f a c) (extMul m f b c) := by
  simp only [extMul, xor_div_pow, xor_mod_pow]
  rw [xor_split (extMul_lo_lt h _ _ _ _) (extMul_lo_lt h _ _ _ _)]
  congr 1
  · congr 1
    simp only [h.xor_left, x_comm, xor_left_comm]
  · simp only [h.xor_left, h.xor_right, x_comm, xor_left_comm]

private lemma extMul_comm {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a b : ℕ) :
    extMul m f a b = extMul m f b a := by
  simp only [extMul, h.comm, x_comm, xor_left_comm]

private lemma extMul_surj_split_left {m a1 a0 b : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (ha0 : a0 < 2 ^ m)
    (hhi : ∀ z, z < extMul m f (2 ^ m * a1) b →
      ∃ a' b', a' < 2 ^ m * a1 ∧ b' < b ∧
        extMul m f (Nat.xor (2 ^ m * a1) a') (Nat.xor b b') =
          Nat.xor (extMul m f (2 ^ m * a1) b) z)
    (hlo : ∀ z, z < extMul m f a0 b →
      ∃ a' b', a' < a0 ∧ b' < b ∧
        extMul m f (Nat.xor a0 a') (Nat.xor b b') =
          Nat.xor (extMul m f a0 b) z)
    (z : ℕ) (hz : z < extMul m f (2 ^ m * a1 + a0) b) :
    ∃ a' b', a' < 2 ^ m * a1 + a0 ∧ b' < b ∧
      extMul m f (Nat.xor (2 ^ m * a1 + a0) a') (Nat.xor b b') =
        Nat.xor (extMul m f (2 ^ m * a1 + a0) b) z := by
  have hsplit : extMul m f (2 ^ m * a1 + a0) b =
      Nat.xor (extMul m f (2 ^ m * a1) b) (extMul m f a0 b) := by
    rw [← xor_mul_add ha0, extMul_xor_left h]
  rw [hsplit] at hz ⊢
  rcases xor_mex hz with h1 | h2
  · rcases hhi _ h1 with ⟨u', b', hu', hb', heq⟩
    refine ⟨Nat.xor u' a0, b', ?_, hb', ?_⟩
    · have hQ : 0 < 2 ^ m := Nat.two_pow_pos m
      have hu_eq : u' = 2 ^ m * (u' / 2 ^ m) + u' % 2 ^ m :=
        (Nat.div_add_mod u' (2 ^ m)).symm
      have ha0_eq : a0 = 2 ^ m * 0 + a0 := by omega
      have hdiv_lt : u' / 2 ^ m < a1 := by
        by_contra hge
        have : 2 ^ m * a1 ≤ 2 ^ m * (u' / 2 ^ m) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hx : Nat.xor u' a0 = 2 ^ m * (u' / 2 ^ m) + Nat.xor (u' % 2 ^ m) a0 := by
        conv_lhs => rw [hu_eq, ha0_eq]
        rw [xor_split (Nat.mod_lt u' hQ) ha0, x_zero]
      rw [hx]
      have := mul_add_lt_mul hdiv_lt (xor_lt_pow (Nat.mod_lt u' hQ) ha0)
      omega
    · have hxa : Nat.xor (2 ^ m * a1 + a0) (Nat.xor u' a0) = Nat.xor (2 ^ m * a1) u' := by
        rw [← xor_mul_add ha0]
        simp only [x_assoc, x_comm, xor_left_comm, xor_cancel_left]
      rw [hxa, heq]
      simp only [x_assoc, x_comm]
  · rcases hlo _ h2 with ⟨v', b', hv', hb', heq⟩
    refine ⟨2 ^ m * a1 + v', b', by omega, hb', ?_⟩
    have hxa : Nat.xor (2 ^ m * a1 + a0) (2 ^ m * a1 + v') = Nat.xor a0 v' := by
      rw [xor_split ha0 (by omega), x_self, mul_zero, zero_add]
    rw [hxa, heq]
    simp only [x_comm, xor_left_comm]

private lemma extMul_surj_hi_lo {m a1 b0 z : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (ha1 : a1 < 2 ^ m) (hb0 : b0 < 2 ^ m) (hz : z < extMul m f (2 ^ m * a1) b0) :
    ∃ a' b', a' < 2 ^ m * a1 ∧ b' < b0 ∧
      extMul m f (Nat.xor (2 ^ m * a1) a') (Nat.xor b0 b') =
        Nat.xor (extMul m f (2 ^ m * a1) b0) z := by
  have hQ : 0 < 2 ^ m := Nat.two_pow_pos m
  have hval : extMul m f (2 ^ m * a1) b0 = 2 ^ m * f a1 b0 + 0 := by
    have := extMul_mk f (a1 := a1) (a0 := 0) (b1 := 0) (b0 := b0) hQ hb0
    simpa [h.zero_left, h.zero_right, x_zero, zero_x] using this
  rw [hval] at hz ⊢
  have hz_eq : z = 2 ^ m * (z / 2 ^ m) + z % 2 ^ m := (Nat.div_add_mod z (2 ^ m)).symm
  have hz0 : z % 2 ^ m < 2 ^ m := Nat.mod_lt z hQ
  have hz1 : z / 2 ^ m < f a1 b0 := by
    by_contra hge
    have : 2 ^ m * f a1 b0 ≤ 2 ^ m * (z / 2 ^ m) := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases h.surj a1 b0 (z / 2 ^ m) ha1 hb0 hz1 with ⟨a1', b', ha1', hb', hpeq⟩
  have hdb_lt : Nat.xor b0 b' < 2 ^ m := xor_lt_pow hb0 (by omega)
  have hdb_pos : 0 < Nat.xor b0 b' :=
    Nat.pos_of_ne_zero (fun h0 => by have := (xor_eq_zero_iff _ _).1 h0; omega)
  rcases h.inv (Nat.xor b0 b') hdb_pos hdb_lt with ⟨e, _, he⟩
  refine ⟨2 ^ m * a1' + f (z % 2 ^ m) e, b', mul_add_lt_mul ha1' (h.lt _ _), hb', ?_⟩
  have hxa : Nat.xor (2 ^ m * a1) (2 ^ m * a1' + f (z % 2 ^ m) e) =
      2 ^ m * Nat.xor a1 a1' + f (z % 2 ^ m) e := by
    have := xor_split (m := m) (a1 := a1) (a0 := 0) (b1 := a1')
      (b0 := f (z % 2 ^ m) e) hQ (h.lt _ _)
    simpa [zero_x] using this
  rw [hxa]
  have hlhs := extMul_mk f (a1 := Nat.xor a1 a1') (a0 := f (z % 2 ^ m) e)
    (b1 := 0) (b0 := Nat.xor b0 b') (h.lt _ _) hdb_lt
  simp only [mul_zero, zero_add, h.zero_right, x_zero, zero_x] at hlhs
  rw [hlhs, hpeq, h.assoc, h.comm e (Nat.xor b0 b'), he, h.mul_one_of_lt hz0]
  conv_rhs => rw [hz_eq]
  rw [xor_split hQ hz0, zero_x]

private lemma extMul_surj_hi_hi {m a1 b1 z : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f)
    (ha1 : a1 < 2 ^ m) (hb1 : b1 < 2 ^ m)
    (hz : z < extMul m f (2 ^ m * a1) (2 ^ m * b1)) :
    ∃ a' b', a' < 2 ^ m * a1 ∧ b' < 2 ^ m * b1 ∧
      extMul m f (Nat.xor (2 ^ m * a1) a') (Nat.xor (2 ^ m * b1) b') =
        Nat.xor (extMul m f (2 ^ m * a1) (2 ^ m * b1)) z := by
  have hQ : 0 < 2 ^ m := Nat.two_pow_pos m
  have hH_lt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by have := h.m_pos; omega)
  set H := 2 ^ (m - 1)
  set p := f a1 b1
  have hp : p < 2 ^ m := h.lt a1 b1
  have hval : extMul m f (2 ^ m * a1) (2 ^ m * b1) = 2 ^ m * p + f H p := by
    have := extMul_mk f (a1 := a1) (a0 := 0) (b1 := b1) (b0 := 0) hQ hQ
    simpa [p, H, h.zero_left, h.zero_right, x_zero, zero_x] using this
  rw [hval] at hz ⊢
  set z1 := z / 2 ^ m
  set z0 := z % 2 ^ m
  have hz_eq : z = 2 ^ m * z1 + z0 := (Nat.div_add_mod z (2 ^ m)).symm
  have hz0 : z0 < 2 ^ m := Nat.mod_lt z hQ
  have hxor_hi : ∀ q q' r : ℕ, r < 2 ^ m →
      Nat.xor (2 ^ m * q) (2 ^ m * q' + r) = 2 ^ m * Nat.xor q q' + r := by
    intro q q' r hr
    have := xor_split (m := m) (a1 := q) (a0 := 0) (b1 := q') (b0 := r) hQ hr
    simpa [zero_x] using this
  by_cases hz1 : z1 < p
  · rcases h.surj a1 b1 z1 ha1 hb1 hz1 with ⟨a1', b1', ha1', hb1', hde⟩
    set d1 := Nat.xor a1 a1'
    set e1 := Nat.xor b1 b1'
    have hdp_lt : Nat.xor p z1 < 2 ^ m := xor_lt_pow hp (by omega)
    have hdp_pos : 0 < Nat.xor p z1 :=
      Nat.pos_of_ne_zero (fun h0 => by have := (xor_eq_zero_iff _ _).1 h0; omega)
    rcases h.inv (Nat.xor p z1) hdp_pos hdp_lt with ⟨w, _, hw⟩
    set rhs := Nat.xor (Nat.xor (f H (Nat.xor p z1)) (f H p)) z0
    have hrhs : rhs < 2 ^ m := xor_lt_pow (xor_lt_pow (h.lt _ _) (h.lt _ _)) hz0
    rcases h.sqrt (f rhs w) (h.lt _ _) with ⟨u, _, hu⟩
    refine ⟨2 ^ m * a1' + f d1 u, 2 ^ m * b1' + f e1 u,
      mul_add_lt_mul ha1' (h.lt _ _), mul_add_lt_mul hb1' (h.lt _ _), ?_⟩
    rw [hxor_hi _ _ _ (h.lt _ _), hxor_hi _ _ _ (h.lt _ _),
      extMul_mk f (h.lt _ _) (h.lt _ _)]
    conv_rhs => rw [hz_eq]
    rw [xor_split (h.lt _ _) hz0]
    congr 1
    · congr 1
      have hmid : f (f d1 u) e1 = f d1 (f e1 u) := by
        rw [h.assoc, h.comm u e1]
      rw [hmid, x_assoc, x_self, x_zero, hde]
    · have hprod : f (f d1 u) (f e1 u) = rhs := by
        rw [h.mul_mul_mul_comm, hde, hu, h.comm rhs w, ← h.assoc, hw, h.one_mul_of_lt hrhs]
      rw [hprod, hde]
      simp only [rhs, H, p, x_assoc, xor_cancel_left]
  · have hz1_eq : z1 = p := by
      by_contra hne
      have hge : p + 1 ≤ z1 := by omega
      have h1 : 2 ^ m * (p + 1) ≤ 2 ^ m * z1 := Nat.mul_le_mul_left _ hge
      have h2 : f H p < 2 ^ m := h.lt H p
      have h3 : 2 ^ m * p + 2 ^ m = 2 ^ m * (p + 1) := by ring
      omega
    have hz0_lt : z0 < f H p := by rw [hz_eq, hz1_eq] at hz; omega
    rcases h.surj H p z0 hH_lt hp hz0_lt with ⟨h', p', hh', hp', hhp⟩
    rcases h.surj a1 b1 p' ha1 hb1 hp' with ⟨a1', b1', ha1', hb1', hde⟩
    rcases h.invAS h' hh' with ⟨u, hu_lt, hu⟩
    set d1 := Nat.xor a1 a1'
    set e1 := Nat.xor b1 b1'
    refine ⟨2 ^ m * a1' + f d1 u, 2 ^ m * b1' + f e1 (Nat.xor u 1),
      mul_add_lt_mul ha1' (h.lt _ _), mul_add_lt_mul hb1' (h.lt _ _), ?_⟩
    rw [hxor_hi _ _ _ (h.lt _ _), hxor_hi _ _ _ (h.lt _ _),
      extMul_mk f (h.lt _ _) (h.lt _ _)]
    conv_rhs => rw [hz_eq]
    rw [xor_split (h.lt _ _) hz0, hz1_eq, x_self]
    congr 1
    · congr 1
      have h1 : f d1 (f e1 (Nat.xor u 1)) = Nat.xor (f (f d1 e1) u) (f d1 e1) := by
        rw [← h.assoc, h.xor_right, h.mul_one_of_lt (h.lt _ _)]
      have h2 : f (f d1 u) e1 = f (f d1 e1) u := by
        rw [h.assoc, h.comm u e1, ← h.assoc]
      rw [h1, h2]
      simp only [x_comm, xor_left_comm, x_self, x_zero]
      exact x_self _
    · have hprod : f (f d1 u) (f e1 (Nat.xor u 1)) = f h' (f d1 e1) := by
        rw [h.mul_mul_mul_comm, h.xor_right u u 1, h.mul_one_of_lt hu_lt, hu, h.comm]
      rw [hprod, ← h.xor_left, hde, hhp]

private lemma extMul_assoc {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) (a b c : ℕ) :
    extMul m f (extMul m f a b) c = extMul m f a (extMul m f b c) := by
  simp only [extMul,
    mul_add_div_pow (extMul_lo_lt h _ _ _ _),
    mul_add_mod_pow (extMul_lo_lt h _ _ _ _)]
  generalize a / 2 ^ m = a1, a % 2 ^ m = a0, b / 2 ^ m = b1,
    b % 2 ^ m = b0, c / 2 ^ m = c1, c % 2 ^ m = c0, 2 ^ (m - 1) = H
  congr 1
  · congr 1
    simp only [h.xor_left, h.xor_right, h.assoc, h.comm, h.mul_left_comm]
    simp only [x_comm, xor_left_comm]
  · simp only [h.xor_left, h.xor_right, h.assoc, h.comm, h.mul_left_comm]
    simp only [x_comm, xor_left_comm]

private lemma isTower_step {m : ℕ} {f : ℕ → ℕ → ℕ} (h : IsTower m f) :
    IsTower (2 * m) (extMul m f) := by
  have hm : 1 ≤ m := h.m_pos
  have hQ : 0 < 2 ^ m := Nat.two_pow_pos m
  have hQ2 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  have hQQ : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  have hQH : 2 ^ (2 * m - 1) = 2 ^ m * 2 ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2H : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    ring
  have hH_lt : 2 ^ (m - 1) < 2 ^ m := by
    have := Nat.two_pow_pos (m - 1); omega
  refine
    { m_pos := by omega
      lt := fun a b => by
        rw [hQQ]
        exact mul_add_lt_mul (extMul_hi_lt h _ _ _ _) (extMul_lo_lt h _ _ _ _)
      comm := extMul_comm h
      assoc := extMul_assoc h
      zero_left := fun a => by
        simp [extMul, h.zero_left, h.zero_right]
      one_left := fun a => by
        rw [hQQ, mod_mul_self_split hQ]
        simp only [extMul, Nat.div_eq_of_lt hQ2, Nat.mod_eq_of_lt hQ2,
          h.zero_left, h.zero_right, h.one_left, x_zero, zero_x,
          Nat.mod_mod]
      xor_left := extMul_xor_left h
      as_lt := fun x => by
        rw [hQQ, hQH, mod_mul_self_split hQ]
        have hx : x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := (Nat.div_add_mod x (2 ^ m)).symm
        conv_lhs => arg 1; rw [hx]
        rw [extMul_sq h (Nat.mod_lt x hQ),
          xor_split (xor_lt_pow (h.lt _ _) (h.lt _ _)) (Nat.mod_lt x hQ)]
        exact mul_add_lt_mul (h.as_lt (x / 2 ^ m))
          (xor_lt_pow (xor_lt_pow (h.lt _ _) (h.lt _ _)) (Nat.mod_lt x hQ))
      inv := fun a ha0 ha => by
        rw [hQQ] at ha
        set a1 := a / 2 ^ m
        set a0 := a % 2 ^ m
        have ha_eq : a = 2 ^ m * a1 + a0 := (Nat.div_add_mod a (2 ^ m)).symm
        have ha0_lt : a0 < 2 ^ m := Nat.mod_lt a hQ
        have ha1_lt : a1 < 2 ^ m := by
          by_contra hge
          have : 2 ^ m * 2 ^ m ≤ 2 ^ m * a1 := Nat.mul_le_mul_left _ (by omega)
          omega
        by_cases ha1z : a1 = 0
        · have ha0_pos : 0 < a0 := by rw [ha_eq, ha1z] at ha0; omega
          rcases h.inv a0 ha0_pos ha0_lt with ⟨b0, hb0, hab0⟩
          refine ⟨b0, by rw [hQQ]; simpa using mul_add_lt_mul hQ hb0, ?_⟩
          rw [ha_eq, ha1z]
          have := extMul_mk f (a1 := 0) (a0 := a0) (b1 := 0) (b0 := b0) ha0_lt hb0
          simpa [h.zero_left, h.zero_right, x_zero, zero_x, hab0] using this
        · set H := 2 ^ (m - 1)
          set N := Nat.xor (Nat.xor (f a0 a0) (f a0 a1)) (f H (f a1 a1))
          have hN_lt : N < 2 ^ m :=
            xor_lt_pow (xor_lt_pow (h.lt _ _) (h.lt _ _)) (h.lt _ _)
          have hN_pos : 0 < N := by
            apply Nat.pos_of_ne_zero
            intro hN0
            rcases h.inv a1 (Nat.pos_of_ne_zero ha1z) ha1_lt with ⟨u, _, hu⟩
            set t := f a0 u
            have ht_lt : t < 2 ^ m := h.lt a0 u
            have hmul : f N (f u u) = 0 := by rw [hN0, h.zero_left]
            have h1 : f (f a0 a0) (f u u) = f t t := h.mul_mul_mul_comm a0 a0 u u
            have h2 : f (f a0 a1) (f u u) = t := by
              rw [h.mul_mul_mul_comm, hu, h.mul_one_of_lt ht_lt]
            have h3 : f (f H (f a1 a1)) (f u u) = H := by
              rw [h.assoc, h.mul_mul_mul_comm, hu, h.one_mul_of_lt hQ2,
                h.mul_one_of_lt hH_lt]
            simp only [N, h.xor_left, h1, h2, h3] at hmul
            have heq := (xor_eq_zero_iff _ _).1 hmul
            have hlt := h.as_lt t
            rw [Nat.mod_eq_of_lt ht_lt, heq] at hlt
            exact Nat.lt_irrefl _ hlt
          rcases h.inv N hN_pos hN_lt with ⟨v, _, hv⟩
          refine ⟨2 ^ m * f a1 v + f (Nat.xor a1 a0) v,
            by rw [hQQ]; exact mul_add_lt_mul (h.lt _ _) (h.lt _ _), ?_⟩
          rw [ha_eq, extMul_mk f ha0_lt (h.lt _ _)]
          have hhi : Nat.xor (Nat.xor (f a1 (f a1 v)) (f a1 (f (Nat.xor a1 a0) v)))
              (f a0 (f a1 v)) = 0 := by
            rw [h.xor_left, h.xor_right, h.mul_left_comm a0 a1 v]
            simp only [x_self, xor_cancel_left]
          have hlo : Nat.xor (f H (f a1 (f a1 v))) (f a0 (f (Nat.xor a1 a0) v)) = 1 := by
            have heq : Nat.xor (f H (f a1 (f a1 v))) (f a0 (f (Nat.xor a1 a0) v)) =
                f N v := by
              simp only [N, h.xor_left, h.xor_right, h.assoc, h.comm, h.mul_left_comm,
                x_comm, xor_left_comm]
            rw [heq, hv]
          rw [hhi, hlo, mul_zero, zero_add]
      sqrt := fun y hy => by
        rw [hQQ] at hy
        set y1 := y / 2 ^ m
        set y0 := y % 2 ^ m
        have hy0 : y0 < 2 ^ m := Nat.mod_lt y hQ
        have hy1 : y1 < 2 ^ m := by
          by_contra hge
          have : 2 ^ m * 2 ^ m ≤ 2 ^ m * y1 := Nat.mul_le_mul_left _ (by omega)
          have hdm : 2 ^ m * y1 + y0 = y := Nat.div_add_mod y (2 ^ m)
          omega
        rcases h.sqrt y1 hy1 with ⟨x1, hx1, hx1s⟩
        rcases h.sqrt (Nat.xor y0 (f (2 ^ (m - 1)) y1))
          (xor_lt_pow hy0 (h.lt _ _)) with ⟨x0, hx0, hx0s⟩
        refine ⟨2 ^ m * x1 + x0, by rw [hQQ]; exact mul_add_lt_mul hx1 hx0, ?_⟩
        rw [extMul_sq h hx0, hx1s, hx0s, x_comm y0, xor_cancel_left]
        exact Nat.div_add_mod y (2 ^ m)
      invAS := fun z hz => by
        rw [hQH] at hz
        set H := 2 ^ (m - 1)
        set z1 := z / 2 ^ m
        set z0 := z % 2 ^ m
        have hz0 : z0 < 2 ^ m := Nat.mod_lt z hQ
        have hz1 : z1 < H := by
          by_contra hge
          have : 2 ^ m * H ≤ 2 ^ m * z1 := Nat.mul_le_mul_left _ (by omega)
          have hdm : 2 ^ m * z1 + z0 = z := Nat.div_add_mod z (2 ^ m)
          omega
        rcases h.invAS z1 hz1 with ⟨r, hr, hrs⟩
        set w := Nat.xor z0 (f H (f r r))
        have hw_lt : w < 2 ^ m := xor_lt_pow hz0 (h.lt _ _)
        by_cases hw : w < H
        · rcases h.invAS w hw with ⟨x0, hx0, hx0s⟩
          refine ⟨2 ^ m * r + x0, by rw [hQQ]; exact mul_add_lt_mul hr hx0, ?_⟩
          rw [extMul_sq h hx0, xor_split (xor_lt_pow (h.lt _ _) (h.lt _ _)) hx0,
            hrs, x_assoc, hx0s]
          simp only [w, H, x_comm z0, xor_cancel_left]
          exact Nat.div_add_mod z (2 ^ m)
        · have hwH : Nat.xor w H < H := by
            have hwm : w = H * 1 + (w - H) := by omega
            have hsp := xor_split (m := m - 1) (a1 := 1) (a0 := w - H)
              (b1 := 1) (b0 := 0) (by omega) (Nat.two_pow_pos (m - 1))
            simp only [x_self, mul_zero, zero_add, x_zero, mul_one,
              add_zero] at hsp
            have : Nat.xor w H = w - H := by
              conv_lhs => rw [hwm, mul_one]
              exact hsp
            omega
          rcases h.invAS (Nat.xor w H) hwH with ⟨x0, hx0, hx0s⟩
          set r' := Nat.xor r 1
          have hr' : r' < 2 ^ m := xor_lt_pow hr hQ2
          have hr'sq : f r' r' = Nat.xor (f r r) 1 := by
            simp only [r', h.xor_left, h.xor_right, h.one_mul_of_lt hr,
              h.mul_one_of_lt hr, h.one_mul_of_lt hQ2]
            simp only [x_assoc, xor_cancel_left]
          have hr'as : Nat.xor (f r' r') r' = z1 := by
            rw [hr'sq]
            simp only [r']
            have : Nat.xor (Nat.xor (f r r) 1) (Nat.xor r 1) = Nat.xor (f r r) r := by
              simp only [x_comm, xor_left_comm, x_self, x_zero]
            rw [this, hrs]
          refine ⟨2 ^ m * r' + x0, by rw [hQQ]; exact mul_add_lt_mul hr' hx0, ?_⟩
          rw [extMul_sq h hx0, xor_split (xor_lt_pow (h.lt _ _) (h.lt _ _)) hx0,
            hr'as, x_assoc, hx0s, hr'sq, h.xor_right, h.mul_one_of_lt hH_lt]
          have hlo : Nat.xor (Nat.xor (f H (f r r)) H) (Nat.xor w H) = z0 := by
            simp only [w, x_comm, xor_left_comm, x_self, zero_x]
          rw [hlo]
          exact Nat.div_add_mod z (2 ^ m)
      surj := fun a b z ha hb hz => by
        rw [hQQ] at ha hb
        have ha1 : a / 2 ^ m < 2 ^ m := by
          by_contra hge
          have : 2 ^ m * 2 ^ m ≤ 2 ^ m * (a / 2 ^ m) := Nat.mul_le_mul_left _ (by omega)
          have := Nat.div_add_mod a (2 ^ m); omega
        have hb1 : b / 2 ^ m < 2 ^ m := by
          by_contra hge
          have : 2 ^ m * 2 ^ m ≤ 2 ^ m * (b / 2 ^ m) := Nat.mul_le_mul_left _ (by omega)
          have := Nat.div_add_mod b (2 ^ m); omega
        have ha0 : a % 2 ^ m < 2 ^ m := Nat.mod_lt a hQ
        have hb0 : b % 2 ^ m < 2 ^ m := Nat.mod_lt b hQ
        have hswap : ∀ u v,
            (∀ w, w < extMul m f u v → ∃ u' v', u' < u ∧ v' < v ∧
              extMul m f (Nat.xor u u') (Nat.xor v v') = Nat.xor (extMul m f u v) w) →
            (∀ w, w < extMul m f v u → ∃ v' u', v' < v ∧ u' < u ∧
              extMul m f (Nat.xor v v') (Nat.xor u u') = Nat.xor (extMul m f v u) w) := by
          intro u v huv w hw
          rw [extMul_comm h] at hw
          rcases huv w hw with ⟨u', v', hu', hv', heq⟩
          exact ⟨v', u', hv', hu', by rw [extMul_comm h, heq, extMul_comm h]⟩
        have hlo_lo : ∀ w, w < extMul m f (a % 2 ^ m) (b % 2 ^ m) →
            ∃ a' b', a' < a % 2 ^ m ∧ b' < b % 2 ^ m ∧
              extMul m f (Nat.xor (a % 2 ^ m) a') (Nat.xor (b % 2 ^ m) b') =
                Nat.xor (extMul m f (a % 2 ^ m) (b % 2 ^ m)) w := by
          intro w hw
          have he : ∀ u v, u < 2 ^ m → v < 2 ^ m → extMul m f u v = f u v := by
            intro u v hu hv
            have := extMul_mk f (a1 := 0) (a0 := u) (b1 := 0) (b0 := v) hu hv
            simpa [h.zero_left, h.zero_right, x_zero, zero_x] using this
          rw [he _ _ ha0 hb0] at hw
          rcases h.surj _ _ w ha0 hb0 hw with ⟨a', b', ha', hb', heq⟩
          refine ⟨a', b', ha', hb', ?_⟩
          rw [he _ _ (xor_lt_pow ha0 (by omega)) (xor_lt_pow hb0 (by omega)),
            he _ _ ha0 hb0, heq]
        have h_for_hi : ∀ w, w < extMul m f (2 ^ m * (a / 2 ^ m)) b →
            ∃ a' b', a' < 2 ^ m * (a / 2 ^ m) ∧ b' < b ∧
              extMul m f (Nat.xor (2 ^ m * (a / 2 ^ m)) a') (Nat.xor b b') =
                Nat.xor (extMul m f (2 ^ m * (a / 2 ^ m)) b) w := by
          apply hswap
          rw [← Nat.div_add_mod b (2 ^ m)]
          exact extMul_surj_split_left h hb0
            (fun w hw => extMul_surj_hi_hi h hb1 ha1 hw)
            (hswap _ _ (fun w hw => extMul_surj_hi_lo h ha1 hb0 hw))
        have h_for_lo : ∀ w, w < extMul m f (a % 2 ^ m) b →
            ∃ a' b', a' < a % 2 ^ m ∧ b' < b ∧
              extMul m f (Nat.xor (a % 2 ^ m) a') (Nat.xor b b') =
                Nat.xor (extMul m f (a % 2 ^ m) b) w := by
          apply hswap
          rw [← Nat.div_add_mod b (2 ^ m)]
          exact extMul_surj_split_left h hb0
            (fun w hw => extMul_surj_hi_lo h hb1 ha0 hw)
            (hswap _ _ hlo_lo)
        have ha_eq := (Nat.div_add_mod a (2 ^ m)).symm
        rw [ha_eq] at hz ⊢
        exact extMul_surj_split_left h ha0 h_for_hi h_for_lo z hz }

private lemma isTower_nm : ∀ k, IsTower (2 ^ k) (nm k)
  | 0 => isTower_zero
  | k + 1 => by
    have hk := isTower_step (isTower_nm k)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow]
    exact hk

private lemma nimMul_eq_nm4_aux : ∀ s a b : ℕ, a + b = s → a < 65536 → b < 65536 →
    nimMul a b = nm 4 a b := by
  have t4 : IsTower 16 (nm 4) := isTower_nm 4
  have h16 : (2 : ℕ) ^ 16 = 65536 := by decide
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb
    rw [nimMul]
    set S : Set ℕ := {z : ℕ | ∀ a' : Fin a, ∀ b' : Fin b,
      z ≠ Nat.xor (Nat.xor (nimMul a' b) (nimMul a b')) (nimMul a' b')}
    have hexp : ∀ a' b' : ℕ,
        nm 4 (Nat.xor a a') (Nat.xor b b') =
          Nat.xor (nm 4 a b)
            (Nat.xor (Nat.xor (nm 4 a' b) (nm 4 a b')) (nm 4 a' b')) := by
      intro a' b'
      simp only [t4.xor_left, t4.xor_right, x_assoc, x_comm]
    have hmem : nm 4 a b ∈ S := by
      intro a' b' heq
      rw [ih (a'.val + b) (by omega) a'.val b rfl (by omega) hb,
        ih (a + b'.val) (by omega) a b'.val rfl ha (by omega),
        ih (a'.val + b'.val) (by omega) a'.val b'.val rfl (by omega) (by omega)] at heq
      have h0 : nm 4 (Nat.xor a a'.val) (Nat.xor b b'.val) = 0 := by
        rw [hexp, ← heq, x_self]
      have hda : Nat.xor a a'.val < 2 ^ 16 := xor_lt_pow (by omega) (by omega)
      have hdb : Nat.xor b b'.val < 2 ^ 16 := xor_lt_pow (by omega) (by omega)
      rcases (t4.mul_eq_zero_iff hda hdb).1 h0 with h1 | h2
      · have := (xor_eq_zero_iff _ _).1 h1; omega
      · have := (xor_eq_zero_iff _ _).1 h2; omega
    have hle : ∀ z ∈ S, nm 4 a b ≤ z := by
      intro z hz
      by_contra hlt
      rcases t4.surj a b z (by omega) (by omega) (by omega) with ⟨a', b', ha', hb', heq⟩
      rw [hexp] at heq
      have hz_eq : z = Nat.xor (Nat.xor (nm 4 a' b) (nm 4 a b')) (nm 4 a' b') := by
        have := congrArg (Nat.xor (nm 4 a b)) heq
        rw [xor_cancel_left, xor_cancel_left] at this
        exact this.symm
      apply hz ⟨a', ha'⟩ ⟨b', hb'⟩
      rw [ih (a' + b) (by omega) a' b rfl (by omega) hb,
        ih (a + b') (by omega) a b' rfl ha (by omega),
        ih (a' + b') (by omega) a' b' rfl (by omega) (by omega)]
      exact hz_eq
    exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ hle)

private lemma nimMul_eq_nm4 {a b : ℕ} (ha : a < 65536) (hb : b < 65536) :
    nimMul a b = nm 4 a b :=
  nimMul_eq_nm4_aux (a + b) a b rfl ha hb

/-! ### Four-nibble expansion and the 16-element nimber field -/

private lemma t2 : IsTower 4 (nm 2) := isTower_nm 2

private def m16 (a b : Fin 16) : Fin 16 := ⟨nm 2 a.val b.val, t2.lt a.val b.val⟩

private def x16 (a b : Fin 16) : Fin 16 :=
  ⟨Nat.xor a.val b.val, xor_lt_pow (m := 4) a.isLt b.isLt⟩

private lemma m16_comm (a b : Fin 16) : m16 a b = m16 b a :=
  Fin.ext (t2.comm a.val b.val)

private lemma m16_assoc (a b c : Fin 16) : m16 (m16 a b) c = m16 a (m16 b c) :=
  Fin.ext (t2.assoc a.val b.val c.val)

private lemma m16_zero_left (a : Fin 16) : m16 0 a = 0 :=
  Fin.ext (t2.zero_left a.val)

private lemma m16_zero_right (a : Fin 16) : m16 a 0 = 0 :=
  Fin.ext (t2.zero_right a.val)

private lemma m16_one_left (a : Fin 16) : m16 1 a = a :=
  Fin.ext (t2.one_mul_of_lt a.isLt)

private lemma m16_xor_left (a b c : Fin 16) :
    m16 (x16 a b) c = x16 (m16 a c) (m16 b c) :=
  Fin.ext (t2.xor_left a.val b.val c.val)

private lemma m16_xor_right (a b c : Fin 16) :
    m16 a (x16 b c) = x16 (m16 a b) (m16 a c) :=
  Fin.ext (t2.xor_right a.val b.val c.val)

private lemma m16_ne_zero {a b : Fin 16} (ha : a ≠ 0) (hb : b ≠ 0) : m16 a b ≠ 0 := by
  intro h0
  have hv : nm 2 a.val b.val = 0 := congrArg Fin.val h0
  rcases (t2.mul_eq_zero_iff a.isLt b.isLt).1 hv with h1 | h2
  · exact ha (Fin.ext h1)
  · exact hb (Fin.ext h2)

private lemma nm4_nibbles (x y z a b c : Fin 16) :
    nm 4 (256 * x.val + 16 * y.val + z.val) (256 * a.val + 16 * b.val + c.val) =
      4096 * (x16 (m16 x b) (m16 y a)).val +
      256 * (x16 (m16 (x16 x z) a) (m16 x c)).val +
      16 * (x16 (x16 (m16 (m16 8 x) a) (m16 (x16 y z) b)) (m16 y c)).val +
      (x16 (m16 (m16 8 y) b) (m16 z c)).val := by
  have hnm3 : ∀ u1 u0 v1 v0 : ℕ, u0 < 16 → v0 < 16 →
      nm 3 (16 * u1 + u0) (16 * v1 + v0) =
        16 * Nat.xor (Nat.xor (nm 2 u1 v1) (nm 2 u1 v0)) (nm 2 u0 v1) +
          Nat.xor (nm 2 8 (nm 2 u1 v1)) (nm 2 u0 v0) := by
    intro u1 u0 v1 v0 hu0 hv0
    exact extMul_mk (m := 4) (nm 2) hu0 hv0
  have hxs : ∀ u1 u0 v1 v0 : ℕ, u0 < 16 → v0 < 16 →
      Nat.xor (16 * u1 + u0) (16 * v1 + v0) =
        16 * Nat.xor u1 v1 + Nat.xor u0 v0 := by
    intro u1 u0 v1 v0 hu0 hv0
    exact xor_split (m := 4) hu0 hv0
  have hlt : ∀ u v : ℕ, nm 2 u v < 16 := fun u v => t2.lt u v
  have hr : 16 * y.val + z.val < 256 := by omega
  have hs : 16 * b.val + c.val < 256 := by omega
  have hmain : nm 4 (256 * x.val + (16 * y.val + z.val))
      (256 * a.val + (16 * b.val + c.val)) =
      256 * Nat.xor (Nat.xor (nm 3 x.val a.val) (nm 3 x.val (16 * b.val + c.val)))
          (nm 3 (16 * y.val + z.val) a.val) +
        Nat.xor (nm 3 128 (nm 3 x.val a.val))
          (nm 3 (16 * y.val + z.val) (16 * b.val + c.val)) :=
    extMul_mk (m := 8) (nm 3) hr hs
  have hxa : nm 3 x.val a.val = 16 * 0 + nm 2 x.val a.val := by
    have := hnm3 0 x.val 0 a.val x.isLt a.isLt
    simpa [t2.zero_left, t2.zero_right, x_zero, zero_x] using this
  have hxbc : nm 3 x.val (16 * b.val + c.val) =
      16 * nm 2 x.val b.val + nm 2 x.val c.val := by
    have := hnm3 0 x.val b.val c.val x.isLt c.isLt
    simpa [t2.zero_left, t2.zero_right, x_zero, zero_x] using this
  have hyza : nm 3 (16 * y.val + z.val) a.val =
      16 * nm 2 y.val a.val + nm 2 z.val a.val := by
    have := hnm3 y.val z.val 0 a.val z.isLt a.isLt
    simpa [t2.zero_left, t2.zero_right, x_zero, zero_x] using this
  have h128 : nm 3 128 (16 * 0 + nm 2 x.val a.val) =
      16 * nm 2 8 (nm 2 x.val a.val) + 0 := by
    have := hnm3 8 0 0 (nm 2 x.val a.val) (by omega) (hlt _ _)
    simpa [t2.zero_left, t2.zero_right, x_zero, zero_x] using this
  have hyzbc := hnm3 y.val z.val b.val c.val z.isLt c.isLt
  rw [add_assoc (256 * x.val), add_assoc (256 * a.val), hmain,
    hxa, hxbc, hyza, h128, hyzbc]
  rw [hxs _ _ _ _ (hlt _ _) (hlt _ _),
    hxs _ _ _ _ (xor_lt_pow (m := 4) (hlt _ _) (hlt _ _)) (hlt _ _),
    hxs _ _ _ _ (by omega) (xor_lt_pow (m := 4) (hlt _ _) (hlt _ _))]
  have hn2 : Nat.xor (Nat.xor (nm 2 x.val a.val) (nm 2 x.val c.val)) (nm 2 z.val a.val) =
      Nat.xor (nm 2 (Nat.xor x.val z.val) a.val) (nm 2 x.val c.val) := by
    simp only [t2.xor_left, x_assoc, x_comm, xor_left_comm]
  have hn1 : Nat.xor (nm 2 8 (nm 2 x.val a.val))
      (Nat.xor (Nat.xor (nm 2 y.val b.val) (nm 2 y.val c.val)) (nm 2 z.val b.val)) =
      Nat.xor (Nat.xor (nm 2 (nm 2 8 x.val) a.val)
        (nm 2 (Nat.xor y.val z.val) b.val)) (nm 2 y.val c.val) := by
    simp only [t2.xor_left, t2.assoc, x_assoc, x_comm, xor_left_comm]
  have hn0 : nm 2 8 (nm 2 y.val b.val) = nm 2 (nm 2 8 y.val) b.val :=
    (t2.assoc 8 y.val b.val).symm
  simp only [zero_x, hn2, hn1, hn0, m16, x16]
  rw [show (8 : Fin 16).val = 8 from rfl]
  ring

/-! ### Explicit 15-term Walsh nullvector for `M 4007` -/

private def inv16 (a : Fin 16) : Fin 16 :=
  match a.val with
  | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 15 | 5 => 12 | 6 => 9 | 7 => 11 | 8 => 10
  | 9 => 6 | 10 => 8 | 11 => 7 | 12 => 5 | 13 => 14 | 14 => 13 | 15 => 4 | _ => 0

private lemma inv16_zero : inv16 0 = 0 := rfl

private lemma m16_mul_inv16 : ∀ a : Fin 16, a ≠ 0 → m16 a (inv16 a) = 1 := by decide

private lemma m16_inv16_mul {a : Fin 16} (ha : a ≠ 0) : m16 (inv16 a) a = 1 := by
  rw [m16_comm, m16_mul_inv16 a ha]

private lemma m16_left_cancel {u a b : Fin 16} (hu : u ≠ 0) :
    m16 u a = m16 u b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (m16 (inv16 u)) h
    simpa [← m16_assoc, m16_inv16_mul hu, m16_one_left] using this
  · rintro rfl; rfl

private lemma inv16_inv16 (a : Fin 16) : inv16 (inv16 a) = a := by
  revert a; decide

private lemma inv16_mul (a b : Fin 16) : inv16 (m16 a b) = m16 (inv16 a) (inv16 b) := by
  by_cases ha : a = 0
  · subst ha; simp [m16_zero_left, inv16_zero]
  · by_cases hb : b = 0
    · subst hb; simp [m16_zero_right, inv16_zero]
    · apply (m16_left_cancel (m16_ne_zero ha hb)).1
      rw [m16_mul_inv16 _ (m16_ne_zero ha hb)]
      have : m16 (m16 a b) (m16 (inv16 a) (inv16 b)) =
          m16 (m16 a (inv16 a)) (m16 b (inv16 b)) :=
        Fin.ext (t2.mul_mul_mul_comm _ _ _ _)
      rw [this, m16_mul_inv16 a ha, m16_mul_inv16 b hb, m16_one_left]

private def sgn (n : Fin 16) : ℤ := if n.val % 2 = 0 then 1 else -1

private def psi (u v : Fin 16) : ℤ := sgn (m16 u v)

private lemma sgn_xor (a b : Fin 16) : sgn (x16 a b) = sgn a * sgn b := by
  simp only [sgn, x16]
  have hm : Nat.xor a.val b.val % 2 = Nat.xor (a.val % 2) (b.val % 2) := by
    simpa using xor_mod_pow 1 a.val b.val
  simp only [hm]
  rcases (show a.val % 2 = 0 ∨ a.val % 2 = 1 by omega) with ha | ha <;>
    rcases (show b.val % 2 = 0 ∨ b.val % 2 = 1 by omega) with hb | hb <;>
    simp [ha, hb]

private lemma psi_zero_left (v : Fin 16) : psi 0 v = 1 := by
  simp [psi, m16_zero_left, sgn]

private lemma psi_zero_right (u : Fin 16) : psi u 0 = 1 := by
  simp [psi, m16_zero_right, sgn]

private lemma psi_xor_left (u v a : Fin 16) :
    psi (x16 u v) a = psi u a * psi v a := by
  simp only [psi, m16_xor_left, sgn_xor]

private lemma psi_xor_right (u a b : Fin 16) :
    psi u (x16 a b) = psi u a * psi u b := by
  simp only [psi, m16_xor_right, sgn_xor]

private lemma psi_mul_right (u v a : Fin 16) :
    psi u (m16 v a) = psi (m16 u v) a := by
  simp only [psi, m16_assoc]

private lemma psi_sum_eq_zero {u : Fin 16} (hu : u ≠ 0) :
    ∑ a : Fin 16, psi u a = 0 := by
  let e : Fin 16 ≃ Fin 16 :=
    { toFun := fun a => x16 a (inv16 u)
      invFun := fun a => x16 a (inv16 u)
      left_inv := fun a => Fin.ext (by
        simp only [x16, x_assoc, x_self, x_zero])
      right_inv := fun a => Fin.ext (by
        simp only [x16, x_assoc, x_self, x_zero]) }
  have hneg : ∑ a : Fin 16, psi u a = -∑ a : Fin 16, psi u a := by
    conv_lhs => rw [← Equiv.sum_comp e (fun a => psi u a)]
    have hinv : psi u (inv16 u) = -1 := by
      simp [psi, m16_mul_inv16 u hu, sgn]
    simp [e, psi_xor_right, hinv, Finset.sum_neg_distrib]
  omega

private lemma psi_orth (u v : Fin 16) :
    ∑ a : Fin 16, psi u a * psi v a = if u = v then 16 else 0 := by
  by_cases huv : u = v
  · subst huv
    have hx : x16 u u = 0 := Fin.ext (x_self u.val)
    simp [← psi_xor_left, hx, psi_zero_left]
  · have hx : x16 u v ≠ 0 := by
      intro h0
      exact huv (Fin.ext ((xor_eq_zero_iff _ _).1 (congrArg Fin.val h0)))
    simp [huv, ← psi_xor_left, psi_sum_eq_zero hx]

private lemma two_mul_eq_psi : ∀ n : Fin 16,
    2 * (n.val : ℤ) =
      15 - (psi 1 n + 2 * psi 2 n + 4 * psi 12 n + 8 * psi 4 n) := by decide

private def coeff (p : Fin 16) : ℤ :=
  match p.val with
  | 0 => 0
  | 1 => 1044478
  | 2 => 4196353
  | 3 => -2098172
  | 4 => 267386368
  | 5 => -4177912
  | 6 => -268566592
  | 7 => 16711648
  | 8 => 1074266368
  | 9 => 67141648
  | 10 => -16785412
  | 11 => 134283008
  | 12 => -537132032
  | 13 => -66846592
  | 14 => -33570752
  | _ => 8392688

private def blockS (q b c : Fin 16) : ℤ :=
  ((if b = 0 then 1 else 0) - (if b = inv16 q then 1 else 0)) *
    (psi (m16 9 q) c + psi (m16 10 q) c)

private def blockT (q m l : Fin 16) : ℤ :=
  (1 - psi m (inv16 q)) *
    ((if l = m16 9 q then 1 else 0) + (if l = m16 10 q then 1 else 0))

private def vecV (a b c : Fin 16) : ℤ :=
  ∑ p : Fin 16, coeff p * psi p a * (blockS p b c - 4 * blockS (m16 5 p) b c)

private lemma blockS_sum_b (q c : Fin 16) : ∑ b : Fin 16, blockS q b c = 0 := by
  simp [blockS, ← Finset.sum_mul, Finset.sum_sub_distrib]

private lemma blockS_sum_c (q b : Fin 16) : ∑ c : Fin 16, blockS q b c = 0 := by
  by_cases hq : q = 0
  · subst hq; by_cases hb : b = 0 <;> simp [blockS, inv16_zero, hb]
  · have h9 : m16 9 q ≠ 0 := m16_ne_zero (by decide) hq
    have h10 : m16 10 q ≠ 0 := m16_ne_zero (by decide) hq
    simp [blockS, ← Finset.mul_sum, Finset.sum_add_distrib,
      psi_sum_eq_zero h9, psi_sum_eq_zero h10]

private lemma vecV_sum_a (b c : Fin 16) : ∑ a : Fin 16, vecV a b c = 0 := by
  simp only [vecV]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p = 0
  · subst hp; simp [coeff]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, psi_sum_eq_zero hp, mul_zero, zero_mul]

private lemma vecV_sum_b (a c : Fin 16) : ∑ b : Fin 16, vecV a b c = 0 := by
  simp only [vecV]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    blockS_sum_b, blockS_sum_b]
  ring

private lemma vecV_sum_c (a b : Fin 16) : ∑ c : Fin 16, vecV a b c = 0 := by
  simp only [vecV]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    blockS_sum_c, blockS_sum_c]
  ring

private lemma blockS_fourier (q m l : Fin 16) :
    ∑ b : Fin 16, ∑ c : Fin 16, blockS q b c * (psi m b * psi l c) =
      16 * blockT q m l := by
  have hfac : ∀ b c : Fin 16, blockS q b c * (psi m b * psi l c) =
      (((if b = 0 then (1 : ℤ) else 0) - (if b = inv16 q then 1 else 0)) * psi m b) *
        ((psi (m16 9 q) c + psi (m16 10 q) c) * psi l c) := by
    intro b c; simp only [blockS]; ring
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  have hb : ∑ b : Fin 16,
      ((if b = 0 then (1 : ℤ) else 0) - (if b = inv16 q then 1 else 0)) * psi m b =
      1 - psi m (inv16 q) := by
    simp [sub_mul, Finset.sum_sub_distrib, psi_zero_right]
  have hc : ∑ c : Fin 16, (psi (m16 9 q) c + psi (m16 10 q) c) * psi l c =
      16 * ((if l = m16 9 q then 1 else 0) + (if l = m16 10 q then 1 else 0)) := by
    simp only [add_mul, Finset.sum_add_distrib, psi_orth]
    simp only [eq_comm (a := m16 9 q) (b := l), eq_comm (a := m16 10 q) (b := l)]
    split_ifs <;> rfl
  rw [hb, hc, blockT]
  ring

private lemma vecV_fourier (h m l : Fin 16) :
    ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      vecV a b c * (psi h a * psi m b * psi l c) =
      256 * coeff h * (blockT h m l - 4 * blockT (m16 5 h) m l) := by
  have hinner : ∀ p : Fin 16,
      ∑ b : Fin 16, ∑ c : Fin 16,
        (blockS p b c - 4 * blockS (m16 5 p) b c) * (psi m b * psi l c) =
        16 * (blockT p m l - 4 * blockT (m16 5 p) m l) := by
    intro p
    simp_rw [sub_mul, mul_assoc (4 : ℤ), Finset.sum_sub_distrib, ← Finset.mul_sum,
      blockS_fourier]
    ring
  have hswap : ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      vecV a b c * (psi h a * psi m b * psi l c) =
      ∑ p : Fin 16, coeff p * (∑ a : Fin 16, psi p a * psi h a) *
        (∑ b : Fin 16, ∑ c : Fin 16,
          (blockS p b c - 4 * blockS (m16 5 p) b c) * (psi m b * psi l c)) := by
    calc _ = ∑ a : Fin 16, ∑ p : Fin 16,
          (coeff p * (psi p a * psi h a)) *
            (∑ b : Fin 16, ∑ c : Fin 16,
              (blockS p b c - 4 * blockS (m16 5 p) b c) * (psi m b * psi l c)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [vecV, Finset.sum_mul, Finset.mul_sum]
          calc _ = ∑ b : Fin 16, ∑ p : Fin 16, ∑ c : Fin 16,
                coeff p * psi p a * (blockS p b c - 4 * blockS (m16 5 p) b c) *
                  (psi h a * psi m b * psi l c) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ =>
                  Finset.sum_congr rfl fun b _ =>
                    Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  simp_rw [psi_orth, hinner]
  have hterm : ∀ p : Fin 16,
      coeff p * (if p = h then (16 : ℤ) else 0) *
        (16 * (blockT p m l - 4 * blockT (m16 5 p) m l)) =
      if p = h then 256 * coeff p * (blockT p m l - 4 * blockT (m16 5 p) m l) else 0 := by
    intro p; split_ifs <;> ring
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma blockT_scale {u : Fin 16} (hu : u ≠ 0) (q m l : Fin 16) :
    blockT (m16 u q) (m16 u m) (m16 u l) = blockT q m l := by
  have hpsi : psi (m16 u m) (inv16 (m16 u q)) = psi m (inv16 q) := by
    simp only [psi, inv16_mul]
    have : m16 (m16 u m) (m16 (inv16 u) (inv16 q)) =
        m16 (m16 u (inv16 u)) (m16 m (inv16 q)) :=
      Fin.ext (t2.mul_mul_mul_comm _ _ _ _)
    rw [this, m16_mul_inv16 u hu, m16_one_left]
  have h9 : (m16 u l = m16 9 (m16 u q)) ↔ (l = m16 9 q) := by
    rw [show m16 9 (m16 u q) = m16 u (m16 9 q) from Fin.ext (t2.mul_left_comm _ _ _)]
    exact m16_left_cancel hu
  have h10 : (m16 u l = m16 10 (m16 u q)) ↔ (l = m16 10 q) := by
    rw [show m16 10 (m16 u q) = m16 u (m16 10 q) from Fin.ext (t2.mul_left_comm _ _ _)]
    exact m16_left_cancel hu
  simp only [blockT, hpsi, h9, h10]

private lemma coeff_sum_zero : ∀ x : Fin 16, x.val < 15 →
    coeff (m16 1 (m16 8 x)) + 2 * coeff (m16 2 (m16 8 x)) +
      4 * coeff (m16 12 (m16 8 x)) + 8 * coeff (m16 4 (m16 8 x)) = 0 := by decide

private lemma vecV_n1_sum_zero (x y z : Fin 16)
    (hi : 256 * x.val + 16 * y.val + z.val ≤ 4007) :
    ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      vecV a b c *
        ((x16 (x16 (m16 (m16 8 x) a) (m16 (x16 y z) b)) (m16 y c)).val : ℤ) = 0 := by
  set n1 : Fin 16 → Fin 16 → Fin 16 → Fin 16 :=
    fun a b c => x16 (x16 (m16 (m16 8 x) a) (m16 (x16 y z) b)) (m16 y c)
  set D : ℤ := blockT (m16 8 x) (x16 y z) y - 4 * blockT (m16 5 (m16 8 x)) (x16 y z) y
  have hmode : ∀ u : Fin 16, u ≠ 0 →
      ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16, vecV a b c * psi u (n1 a b c) =
        256 * coeff (m16 u (m16 8 x)) * D := by
    intro u hu
    have hsplit : ∀ a b c : Fin 16, psi u (n1 a b c) =
        psi (m16 u (m16 8 x)) a * psi (m16 u (x16 y z)) b * psi (m16 u y) c := by
      intro a b c
      simp only [n1, psi_xor_right, psi_mul_right]
    simp_rw [hsplit]
    rw [vecV_fourier,
      show m16 5 (m16 u (m16 8 x)) = m16 u (m16 5 (m16 8 x)) from
        Fin.ext (t2.mul_left_comm _ _ _),
      blockT_scale hu, blockT_scale hu]
  have hsum0 : ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16, vecV a b c = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c _ => vecV_sum_a b c
  have htwo : 2 * (∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      vecV a b c * ((n1 a b c).val : ℤ)) =
      -256 * (coeff (m16 1 (m16 8 x)) + 2 * coeff (m16 2 (m16 8 x)) +
        4 * coeff (m16 12 (m16 8 x)) + 8 * coeff (m16 4 (m16 8 x))) * D := by
    have hpt : ∀ a b c : Fin 16,
        2 * (vecV a b c * ((n1 a b c).val : ℤ)) =
          15 * vecV a b c -
            (vecV a b c * psi 1 (n1 a b c) +
              2 * (vecV a b c * psi 2 (n1 a b c)) +
              4 * (vecV a b c * psi 12 (n1 a b c)) +
              8 * (vecV a b c * psi 4 (n1 a b c))) := by
      intro a b c
      have h := two_mul_eq_psi (n1 a b c)
      calc 2 * (vecV a b c * ((n1 a b c).val : ℤ))
          = vecV a b c * (2 * ((n1 a b c).val : ℤ)) := by ring
        _ = _ := by rw [h]; ring
    simp_rw [Finset.mul_sum, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hsum0, hmode 1 (by decide), hmode 2 (by decide),
      hmode 12 (by decide), hmode 4 (by decide)]
    ring
  have hrhs : -256 * (coeff (m16 1 (m16 8 x)) + 2 * coeff (m16 2 (m16 8 x)) +
      4 * coeff (m16 12 (m16 8 x)) + 8 * coeff (m16 4 (m16 8 x))) * D = 0 := by
    by_cases hx : x.val < 15
    · rw [coeff_sum_zero x hx]; ring
    · have hx15 : x = 15 := Fin.ext (by omega)
      have hy : y.val < 11 := by omega
      have hD0 : D = 0 := by
        have h1 : y ≠ m16 9 (m16 8 15) := by
          rw [show m16 9 (m16 8 15) = 14 by decide]
          intro he; have := congrArg Fin.val he; simp at this; omega
        have h2 : y ≠ m16 10 (m16 8 15) := by
          rw [show m16 10 (m16 8 15) = 15 by decide]
          intro he; have := congrArg Fin.val he; simp at this; omega
        have h3 : y ≠ m16 9 (m16 5 (m16 8 15)) := by
          rw [show m16 9 (m16 5 (m16 8 15)) = 11 by decide]
          intro he; have := congrArg Fin.val he; simp at this; omega
        have h4 : y ≠ m16 10 (m16 5 (m16 8 15)) := by
          rw [show m16 10 (m16 5 (m16 8 15)) = 14 by decide]
          intro he; have := congrArg Fin.val he; simp at this; omega
        simp [D, hx15, blockT, h1, h2, h3, h4]
      rw [hD0, mul_zero]
  rw [hrhs] at htwo
  change ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16, vecV a b c * ((n1 a b c).val : ℤ) = 0
  omega

private lemma vecV_row_sum_zero (x y z : Fin 16)
    (hi : 256 * x.val + 16 * y.val + z.val ≤ 4007) :
    ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      (nm 4 (256 * x.val + 16 * y.val + z.val)
        (256 * a.val + 16 * b.val + c.val) : ℤ) * vecV a b c = 0 := by
  have hpt : ∀ a b c : Fin 16,
      (nm 4 (256 * x.val + 16 * y.val + z.val)
        (256 * a.val + 16 * b.val + c.val) : ℤ) * vecV a b c =
      4096 * (((x16 (m16 x b) (m16 y a)).val : ℤ) * vecV a b c) +
      256 * (((x16 (m16 (x16 x z) a) (m16 x c)).val : ℤ) * vecV a b c) +
      16 * (vecV a b c *
        ((x16 (x16 (m16 (m16 8 x) a) (m16 (x16 y z) b)) (m16 y c)).val : ℤ)) +
      ((x16 (m16 (m16 8 y) b) (m16 z c)).val : ℤ) * vecV a b c := by
    intro a b c
    rw [nm4_nibbles]
    push_cast
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ a : Fin 16, ∑ b : Fin 16,
      ((x16 (m16 x b) (m16 y a)).val : ℤ) * ∑ c : Fin 16, vecV a b c = 0 := by
    simp [vecV_sum_c]
  have h2 : ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      ((x16 (m16 (x16 x z) a) (m16 x c)).val : ℤ) * vecV a b c = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, vecV_sum_b]
  have h0 : ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      ((x16 (m16 (m16 8 y) b) (m16 z c)).val : ℤ) * vecV a b c = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, vecV_sum_a]
  rw [h3, h2, vecV_n1_sum_zero x y z hi, h0]
  ring

private lemma vecV_of_b_ne_zero (a b c : Fin 16) (hb : b ≠ 0) :
    vecV a b c =
      -(coeff (inv16 b) * psi (inv16 b) a -
          4 * coeff (m16 12 (inv16 b)) * psi (m16 12 (inv16 b)) a) *
        (psi (m16 9 (inv16 b)) c + psi (m16 10 (inv16 b)) c) := by
  have h1 : ∀ p : Fin 16, (b = inv16 p) ↔ (p = inv16 b) := by
    intro p
    constructor
    · rintro rfl; exact (inv16_inv16 p).symm
    · rintro rfl; exact (inv16_inv16 b).symm
  have h2 : ∀ p : Fin 16, (b = inv16 (m16 5 p)) ↔ (p = m16 12 (inv16 b)) := by
    intro p
    rw [h1]
    constructor
    · intro hp
      have := congrArg (m16 12) hp
      rwa [← m16_assoc, show m16 12 5 = 1 by decide, m16_one_left] at this
    · rintro rfl
      rw [← m16_assoc, show m16 5 12 = 1 by decide, m16_one_left]
  have hs1 : ∑ p : Fin 16, coeff p * psi p a * blockS p b c =
      -(coeff (inv16 b) * psi (inv16 b) a) *
        (psi (m16 9 (inv16 b)) c + psi (m16 10 (inv16 b)) c) := by
    have ht : ∀ p : Fin 16, coeff p * psi p a * blockS p b c =
        if p = inv16 b then
          -(coeff p * psi p a) * (psi (m16 9 p) c + psi (m16 10 p) c)
        else 0 := by
      intro p; simp only [blockS, hb, ↓reduceIte, h1]; split_ifs <;> ring
    simp [ht]
  have hs2 : ∑ p : Fin 16, coeff p * psi p a * (4 * blockS (m16 5 p) b c) =
      -(4 * coeff (m16 12 (inv16 b)) * psi (m16 12 (inv16 b)) a) *
        (psi (m16 9 (inv16 b)) c + psi (m16 10 (inv16 b)) c) := by
    have ht : ∀ p : Fin 16, coeff p * psi p a * (4 * blockS (m16 5 p) b c) =
        if p = m16 12 (inv16 b) then
          -(4 * coeff p * psi p a) *
            (psi (m16 9 (m16 5 p)) c + psi (m16 10 (m16 5 p)) c)
        else 0 := by
      intro p; simp only [blockS, hb, ↓reduceIte, h2]; split_ifs <;> ring
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← m16_assoc 5 12, show m16 5 12 = 1 by decide, m16_one_left]
  simp only [vecV, mul_sub, Finset.sum_sub_distrib, hs1, hs2]
  ring

private lemma coeff_cancel_15 : ∀ b : Fin 16, 11 ≤ b.val →
    coeff (inv16 b) * psi (inv16 b) 15 -
      4 * coeff (m16 12 (inv16 b)) * psi (m16 12 (inv16 b)) 15 = 0 := by decide

private lemma psi_cancel_10 : ∀ c : Fin 16, 8 ≤ c.val →
    psi (m16 9 (inv16 10)) c + psi (m16 10 (inv16 10)) c = 0 := by decide

private lemma vecV_tail_zero (b c : Fin 16) (hbc : 168 ≤ 16 * b.val + c.val) :
    vecV 15 b c = 0 := by
  have hb : b ≠ 0 := by intro h; subst h; simp at hbc; omega
  rw [vecV_of_b_ne_zero 15 b c hb]
  by_cases hb11 : 11 ≤ b.val
  · rw [coeff_cancel_15 b hb11]; ring
  · have hb10 : b = 10 := Fin.ext (by omega)
    subst hb10
    rw [psi_cancel_10 c (by simp at hbc; omega), mul_zero]

private lemma vecV_4007_eq : vecV 15 10 7 = 4297065472 := by
  rw [vecV_of_b_ne_zero 15 10 7 (by decide)]
  decide

private def vecNat (j : ℕ) : ℤ :=
  vecV ⟨j / 256 % 16, by omega⟩ ⟨j / 16 % 16, by omega⟩ ⟨j % 16, by omega⟩

private lemma sum_range_4096_eq (g : ℕ → ℤ) :
    ∑ j ∈ Finset.range 4096, g j =
      ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
        g (256 * a.val + 16 * b.val + c.val) := by
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin 16 × Fin 16 × Fin 16 ≃ Fin 4096 :=
    { toFun := fun ⟨a, b, c⟩ => ⟨256 * a.val + 16 * b.val + c.val, by omega⟩
      invFun := fun j =>
        (⟨j.val / 256, by omega⟩, ⟨j.val / 16 % 16, by omega⟩, ⟨j.val % 16, by omega⟩)
      left_inv := fun ⟨a, b, c⟩ => by
        ext <;> dsimp <;> omega
      right_inv := fun j => by
        ext; dsimp; omega }
  rw [← Equiv.sum_comp e (fun j : Fin 4096 => g j.val)]
  simp [e, Fintype.sum_prod_type]

open scoped Matrix in
private lemma det_M_4007_eq_zero : (M 4007).det = 0 := by
  let v : Fin 4007 → ℤ := fun j => vecNat (j.val + 1)
  have hmv : M 4007 *ᵥ v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply, v]
    set r := i.val + 1
    have hr : r ≤ 4007 := by omega
    set g : ℕ → ℤ := fun j => (nm 4 r j : ℤ) * vecNat j
    have h1 : ∑ j : Fin 4007, (nimMul r (j.val + 1) : ℤ) * vecNat (j.val + 1) =
        ∑ j ∈ Finset.range 4007, g (j + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]
      rw [nimMul_eq_nm4 (by omega) (by omega)]
    have hg0 : g 0 = 0 := by
      simp [g, (isTower_nm 4).zero_right]
    have h2 : ∑ j ∈ Finset.range 4007, g (j + 1) = ∑ j ∈ Finset.range 4008, g j := by
      rw [Finset.sum_range_succ' g 4007, hg0, add_zero]
    have h3 : ∑ j ∈ Finset.range 4096, g j = ∑ j ∈ Finset.range 4008, g j := by
      rw [show (4096 : ℕ) = 4008 + 88 by omega, Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range 88, g (4008 + k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k < 88 := Finset.mem_range.1 hk
        have ha : (⟨(4008 + k) / 256 % 16, by omega⟩ : Fin 16) = 15 :=
          Fin.ext (by dsimp; omega)
        simp only [g, vecNat, ha]
        rw [vecV_tail_zero _ _ (by dsimp; omega), mul_zero]
      rw [htail, add_zero]
    have h4 : ∑ j ∈ Finset.range 4096, g j = 0 := by
      rw [sum_range_4096_eq]
      let x : Fin 16 := ⟨r / 256, by omega⟩
      let y : Fin 16 := ⟨r / 16 % 16, by omega⟩
      let z : Fin 16 := ⟨r % 16, by omega⟩
      have hr_eq : r = 256 * x.val + 16 * y.val + z.val := by dsimp [x, y, z]; omega
      have hvn : ∀ a b c : Fin 16,
          vecNat (256 * a.val + 16 * b.val + c.val) = vecV a b c := by
        intro a b c
        have ha : (⟨(256 * a.val + 16 * b.val + c.val) / 256 % 16, by omega⟩ : Fin 16) = a :=
          Fin.ext (by dsimp; omega)
        have hb : (⟨(256 * a.val + 16 * b.val + c.val) / 16 % 16, by omega⟩ : Fin 16) = b :=
          Fin.ext (by dsimp; omega)
        have hc : (⟨(256 * a.val + 16 * b.val + c.val) % 16, by omega⟩ : Fin 16) = c :=
          Fin.ext (by dsimp; omega)
        simp only [vecNat, ha, hb, hc]
      simp only [g, hvn, hr_eq]
      exact vecV_row_sum_zero x y z (by omega)
    rw [h1, h2, ← h3, h4]
  have hadj : (M 4007).det • v = 0 := by
    calc (M 4007).det • v
        = ((M 4007).det • (1 : Matrix (Fin 4007) (Fin 4007) ℤ)) *ᵥ v := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((M 4007).adjugate * M 4007) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = (M 4007).adjugate *ᵥ (M 4007 *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  have hval := congrFun hadj ⟨4006, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hv_ne : v ⟨4006, by omega⟩ = 4297065472 := by
    change vecV ⟨4007 / 256 % 16, _⟩ ⟨4007 / 16 % 16, _⟩ ⟨4007 % 16, _⟩ = _
    exact vecV_4007_eq
  rw [hv_ne] at hval
  omega

end Proof

/-- The matrix $M_n$ is nonsingular for all $1162\le n\le 65538$, and the next singular
interval is exactly $[65539,131068]$.

Disproved: $M_{4007}$ is singular. -/
theorem mathoverflow_513363 :
    ¬ ((∀ n : ℕ, 1162 ≤ n → n ≤ 65538 → (M n).det ≠ 0) ∧
      (∀ n : ℕ, 65539 ≤ n → n ≤ 131068 → (M n).det = 0) ∧
      (M 131069).det ≠ 0) := by
  intro h
  exact h.1 4007 (by omega) (by omega) det_M_4007_eq_zero

end Mathoverflow513363
