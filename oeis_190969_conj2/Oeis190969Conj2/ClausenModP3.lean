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

public import Oeis190969Conj2.Base

@[expose] public section

/-!
# Modulo $p^3$ Clausen-Legendre Expansion, $\mathbb{Z}/p^3\mathbb{Z}$ Localization, and Cancellation Identity

This file builds three self-contained ingredients for the modulo $p^3$ split-prime
supercongruence on OEIS A190969 (`OeisA190969.conjecture_2`):
1. Hensel lift of $\sqrt{-7}$ to $\mathbb{Z}/p^3\mathbb{Z}$ and the localization map
   `toZMod3 : isPInt x y z → ZMod (p ^ 3)` with vanishing on $\bar{\varpi}^3 R_{\mathfrak{p}}$.
2. Exact modulo $p^3$ Clausen-Legendre expansion of `sMod p 3` into
   $P_h(t_\alpha)^2 + p^2 \sum_{k=0}^h \binom{2k}{k}^3 z_\alpha^k H_k^{(2,\mathrm{odd})}$.
3. The exact polynomial identity in $\mathbb{F}_p[t]$:
   $$2 \sum_{m=0}^{h-1} \frac{P_m(t)^2}{(2m+1)^2}
     = \sum_{k=0}^h \binom{2k}{k}^3 \left(\frac{1 - t^2}{64}\right)^k H_k^{(2,\mathrm{odd})},$$
   proved via Clausen's identity, $Q_k((2m+1)^2) = \binom{m}{k}\binom{m+k}{k}$, and
   power-sum vanishing in $\mathbb{F}_p$.
-/

namespace Oeis190969Conj2

open Polynomial Finset Oeis190969Conj2.K7

private lemma prime_not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (h : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) h h1
    · exact ih (by omega) h2

/-! ### Section 1: Basic `ZMod (p ^ 3)` arithmetic, Hensel lift, and `toZMod3` -/

lemma isUnit_zmod_cube_iff (p : ℕ) [Fact p.Prime] (a : ZMod (p ^ 3)) :
    IsUnit a ↔ ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) a ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hcast : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) a = (a.val : ZMod p) := by
    have h1 : a = (a.val : ZMod (p ^ 3)) := (ZMod.natCast_zmod_val a).symm
    conv_lhs => rw [h1]
    exact map_natCast _ a.val
  rw [hcast, ne_eq, ZMod.natCast_eq_zero_iff]
  have ha_eq : a = (a.val : ZMod (p ^ 3)) := (ZMod.natCast_zmod_val a).symm
  conv_lhs => rw [ha_eq]
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro hcop hdvd
    have hcop1 : Nat.Coprime a.val p := hcop.coprime_dvd_right (dvd_pow_self p (show 3 ≠ 0 by decide))
    exact hp.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))
  · intro hndvd
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 3

lemma p_sq_mul_eq_of_cast_p3 {p : ℕ} [Fact p.Prime] {x y : ZMod (p ^ 3)}
    (h : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) x =
      ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) y) :
    (p : ZMod (p ^ 3)) ^ 2 * x = (p : ZMod (p ^ 3)) ^ 2 * y := by
  have hsub : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  have hval : ((x - y).val : ZMod p) = 0 := by
    have h1 : x - y = ((x - y).val : ZMod (p ^ 3)) := (ZMod.natCast_zmod_val _).symm
    rw [h1, map_natCast] at hsub
    exact hsub
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (x - y).val p).mp hval
  have hxy : x - y = (p : ZMod (p ^ 3)) * (c : ZMod (p ^ 3)) := by
    have h1 : x - y = ((x - y).val : ZMod (p ^ 3)) := (ZMod.natCast_zmod_val _).symm
    rw [h1, hc, Nat.cast_mul]
  have h0 : (p : ZMod (p ^ 3)) ^ 2 * (x - y) = 0 := by
    rw [hxy, ← mul_assoc, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact sub_eq_zero.mp (by linear_combination h0)

lemma two_mul_inv_zmod3 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 :=
  two_mul_inv_zmod_pow (m := 3) hp hp2

lemma exists_sqrt_neg_seven_zmod_cube (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hleg : legendreSym p (-7) = 1) :
    ∃ r : ZMod (p ^ 3), r ^ 2 = -7 := by
  have hp : p.Prime := Fact.out
  obtain ⟨r2, hr2⟩ := exists_sqrt_neg_seven_zmod_sq p hp2 hp7 hleg
  set r0 : ℤ := (r2.val : ℤ)
  have hr0_mod2 : (r0 : ZMod (p ^ 2)) = r2 := by simp [r0]
  have hr0_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ r0 ^ 2 + 7 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr0_mod2, hr2]
    ring
  have h2r0_ne : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (2 * (r0 : ZMod (p ^ 3))) ≠ 0 := by
    intro h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    rw [map_mul, map_ofNat, map_intCast] at h0
    have hr0_p : (r0 : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
    have hsq := congrArg (ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)) hr2
    rw [← hr0_mod2, map_pow, map_intCast, hr0_p, zero_pow (by decide), map_neg, map_ofNat] at hsq
    have h7 : ((7 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.mp hsq.symm
    have hdvd := (ZMod.natCast_eq_zero_iff 7 p).mp h7
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hdvd)
  have hu : IsUnit (2 * (r0 : ZMod (p ^ 3))) := (isUnit_zmod_cube_iff p _).mpr h2r0_ne
  set uinv : ZMod (p ^ 3) := (2 * (r0 : ZMod (p ^ 3)))⁻¹
  have h2ru : (2 * (r0 : ZMod (p ^ 3))) * uinv = 1 := ZMod.mul_inv_of_unit _ hu
  have hsq0 : ((r0 : ZMod (p ^ 3)) ^ 2 + 7) ^ 2 = 0 := by
    obtain ⟨k, hk⟩ := hr0_dvd
    have hcast : (r0 : ZMod (p ^ 3)) ^ 2 + 7 = (p : ZMod (p ^ 3)) ^ 2 * (k : ZMod (p ^ 3)) := by
      have h1 := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) hk
      simpa using h1
    rw [hcast, mul_pow]
    have hp4 : ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = 0 := by
      have h3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      calc ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = (p : ZMod (p ^ 3)) ^ 3 * (p : ZMod (p ^ 3)) := by ring
        _ = 0 := by rw [h3, zero_mul]
    rw [hp4, zero_mul]
  refine ⟨(r0 : ZMod (p ^ 3)) - ((r0 : ZMod (p ^ 3)) ^ 2 + 7) * uinv, ?_⟩
  linear_combination uinv ^ 2 * hsq0 - ((r0 : ZMod (p ^ 3)) ^ 2 + 7) * h2ru

/-- Ring homomorphism `QuadNeg7 (ZMod (p ^ 3)) →+* ZMod (p ^ 3)` sending `⟨a, b⟩ ↦ a + b * r3`. -/
def phiR3 (p : ℕ) (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) :
    QuadNeg7 (ZMod (p ^ 3)) →+* ZMod (p ^ 3) where
  toFun z := z.re + z.im * r3
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadNeg7.mul_re, QuadNeg7.mul_im]
    linear_combination -(a.im * b.im) * hr3

/-- Ring homomorphism $\mathcal{O}_7 \to \mathbb{Z}/p^3\mathbb{Z}$ sending
$\pi \mapsto (1 + r_3)/2$. -/
noncomputable def evalO7_3 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) : O7 →+* ZMod (p ^ 3) where
  toFun z := (z.a : ZMod (p ^ 3)) + (z.b : ZMod (p ^ 3)) * ((1 + r3) * (2 : ZMod (p ^ 3))⁻¹)
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    have hp : p.Prime := Fact.out
    have h2 : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := two_mul_inv_zmod3 p hp hp2
    have hpi : ((1 + r3) * (2 : ZMod (p ^ 3))⁻¹) ^ 2 = (1 + r3) * (2 : ZMod (p ^ 3))⁻¹ - 2 := by
      have h4 : (4 : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹) ^ 2 = 1 := by
        calc (4 : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹) ^ 2
            = ((2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h2, one_pow]
      linear_combination ((2 : ZMod (p ^ 3))⁻¹) ^ 2 * hr3 + (1 + r3) * (2 : ZMod (p ^ 3))⁻¹ * h2 - 2 * h4
    simp only [O7.mul_a, O7.mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(z.b : ZMod (p ^ 3)) * (w.b : ZMod (p ^ 3)) * hpi

lemma evalO7_3_wbar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) :
    evalO7_3 p hp2 r3 hr3 (wbar x y) = (x : ZMod (p ^ 3)) - (y : ZMod (p ^ 3)) * r3 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := two_mul_inv_zmod3 p hp hp2
  simp only [evalO7_3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, wbar, Int.cast_add,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination -(y : ZMod (p ^ 3)) * (1 + r3) * h2

lemma evalO7_3_wconj (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) :
    evalO7_3 p hp2 r3 hr3 (wconj x y) = (x : ZMod (p ^ 3)) + (y : ZMod (p ^ 3)) * r3 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := two_mul_inv_zmod3 p hp hp2
  simp only [evalO7_3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, wconj, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat]
  linear_combination (y : ZMod (p ^ 3)) * (1 + r3) * h2

lemma cast23_evalO7_3 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (z : O7) :
    ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) (evalO7_3 p hp2 r3 hr3 z) =
      evalO7 p hp2 (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) r3)
        (by rw [← map_pow, hr3, map_neg, map_ofNat]) z := by
  have hp : p.Prime := Fact.out
  set f := ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2))
  have h2_3 : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := two_mul_inv_zmod3 p hp hp2
  have h2_2 : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := two_mul_inv_zmod_pow (m := 2) hp hp2
  have hinv : f ((2 : ZMod (p ^ 3))⁻¹) = (2 : ZMod (p ^ 2))⁻¹ := by
    have hmul : (2 : ZMod (p ^ 2)) * f ((2 : ZMod (p ^ 3))⁻¹) = 1 := by
      have := congrArg f h2_3
      simpa [map_mul, map_ofNat, map_one] using this
    calc f ((2 : ZMod (p ^ 3))⁻¹)
        = (2 : ZMod (p ^ 2))⁻¹ * ((2 : ZMod (p ^ 2)) * f ((2 : ZMod (p ^ 3))⁻¹)) := by
            rw [← mul_assoc, mul_comm ((2 : ZMod (p ^ 2))⁻¹), h2_2, one_mul]
      _ = (2 : ZMod (p ^ 2))⁻¹ := by rw [hmul, mul_one]
  change f ((z.a : ZMod (p ^ 3)) + (z.b : ZMod (p ^ 3)) * ((1 + r3) * (2 : ZMod (p ^ 3))⁻¹)) =
    (z.a : ZMod (p ^ 2)) + (z.b : ZMod (p ^ 2)) * ((1 + f r3) * (2 : ZMod (p ^ 2))⁻¹)
  simp only [map_add, map_mul, map_intCast, map_one, hinv]

lemma castP3_evalO7_3_eq_castP2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (z : O7) :
    ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) (evalO7_3 p hp2 r3 hr3 z) =
      ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (evalO7 p hp2 (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) r3)
          (by rw [← map_pow, hr3, map_neg, map_ofNat]) z) := by
  rw [← cast23_evalO7_3 p hp2 r3 hr3 z]
  have hcomp :
      (ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)).comp
        (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2))) =
      ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) := by
    exact ZMod.castHom_comp _ _
  exact (RingHom.congr_fun hcomp (evalO7_3 p hp2 r3 hr3 z)).symm

lemma evalO7_3_cast_eq_zero_iff_wbar_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    (z : O7) :
    ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) (evalO7_3 p hp2 r3 hr3 z) = 0 ↔
      wbar x y ∣ z := by
  rw [castP3_evalO7_3_eq_castP2 p hp2 r3 hr3 z]
  have hw2 : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) r3)
        (by rw [← map_pow, hr3, map_neg, map_ofNat]) (wbar x y)) = 0 := by
    rw [← castP3_evalO7_3_eq_castP2 p hp2 r3 hr3 (wbar x y)]; exact hwbar_mod
  exact evalO7_cast_eq_zero_iff_wbar_dvd p hp2 _ _ x y hxy hw2 z

/-- The well-defined ring homomorphism $R_{\mathfrak{p}} \to \mathbb{Z}/p^3\mathbb{Z}$. -/
noncomputable def toZMod3 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ)
    (z : K7) (hz : isPInt x y z) : ZMod (p ^ 3) :=
  evalO7_3 p hp2 r3 hr3 hz.choose * (evalO7_3 p hp2 r3 hr3 hz.choose_spec.choose)⁻¹

lemma toZMod3_congr (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (heq : z1 = z2) :
    toZMod3 p hp2 r3 hr3 x y z1 h1 = toZMod3 p hp2 r3 hr3 x y z2 h2 := by
  subst heq; rfl

lemma toZMod3_eq_of_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) (a b : O7) (hb : ¬ wbar x y ∣ b)
    (hzeq : z = O7.toK7 a / O7.toK7 b) :
    toZMod3 p hp2 r3 hr3 x y z hz =
      evalO7_3 p hp2 r3 hr3 a * (evalO7_3 p hp2 r3 hr3 b)⁻¹ := by
  let a' : O7 := hz.choose
  let b' : O7 := hz.choose_spec.choose
  change evalO7_3 p hp2 r3 hr3 a' * (evalO7_3 p hp2 r3 hr3 b')⁻¹ =
    evalO7_3 p hp2 r3 hr3 a * (evalO7_3 p hp2 r3 hr3 b)⁻¹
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
  have hu_b : IsUnit (evalO7_3 p hp2 r3 hr3 b) :=
    (isUnit_zmod_cube_iff p _).mpr
      (mt (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod b).mp hb)
  have hu_b' : IsUnit (evalO7_3 p hp2 r3 hr3 b') :=
    (isUnit_zmod_cube_iff p _).mpr
      (mt (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod b').mp hb')
  have hbi : evalO7_3 p hp2 r3 hr3 b * (evalO7_3 p hp2 r3 hr3 b)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu_b
  have hb'i : evalO7_3 p hp2 r3 hr3 b' * (evalO7_3 p hp2 r3 hr3 b')⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu_b'
  have hcross_z := congrArg (evalO7_3 p hp2 r3 hr3) hcross
  simp only [map_mul] at hcross_z
  generalize evalO7_3 p hp2 r3 hr3 a = ea at hcross_z ⊢
  generalize evalO7_3 p hp2 r3 hr3 b = eb at hcross_z hbi ⊢
  generalize evalO7_3 p hp2 r3 hr3 a' = ea' at hcross_z ⊢
  generalize evalO7_3 p hp2 r3 hr3 b' = eb' at hcross_z hb'i ⊢
  calc ea' * eb'⁻¹
      = (ea' * (eb * eb⁻¹)) * eb'⁻¹ := by rw [hbi, mul_one]
    _ = (ea' * eb) * eb'⁻¹ * eb⁻¹ := by ring
    _ = (ea * eb') * eb'⁻¹ * eb⁻¹ := by rw [hcross_z]
    _ = ea * (eb' * eb'⁻¹) * eb⁻¹ := by ring
    _ = ea * eb⁻¹ := by rw [hb'i, mul_one]

lemma toZMod3_of_O7 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    (a : O7) (hz : isPInt x y (O7.toK7 a)) :
    toZMod3 p hp2 r3 hr3 x y (O7.toK7 a) hz = evalO7_3 p hp2 r3 hr3 a := by
  have hb1 : ¬ wbar x y ∣ 1 := by
    rintro ⟨c, hc⟩
    have hn := congrArg O7.norm hc
    rw [O7.norm_mul, wbar_norm p x y hxy] at hn
    have h1n : (1 : O7).norm = 1 := by simp [O7.norm, O7.normZ]
    rw [h1n] at hn
    exact (Fact.out : p.Prime).not_dvd_one ⟨c.norm, hn⟩
  rw [toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod hz a 1 hb1 (by simp)]
  simp

lemma toZMod3_add (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (h12 : isPInt x y (z1 + z2)) :
    toZMod3 p hp2 r3 hr3 x y (z1 + z2) h12 =
      toZMod3 p hp2 r3 hr3 x y z1 h1 + toZMod3 p hp2 r3 hr3 x y z2 h2 := by
  have ⟨a1, b1, hb1, hz1⟩ := h1
  have ⟨a2, b2, hb2, hz2⟩ := h2
  have hb1_ne : O7.toK7 b1 ≠ 0 := by
    intro h0; exact hb1 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hb2_ne : O7.toK7 b2 ≠ 0 := by
    intro h0; exact hb2 (by
      have := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm); rw [this]; exact dvd_zero _)
  have hb12 : ¬ wbar x y ∣ b1 * b2 := by
    intro hd
    have h0 := (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod _).mpr hd
    rw [map_mul, map_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hb1 ((evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod _).mp h)
    · exact hb2 ((evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod _).mp h)
  have hsum_eq : z1 + z2 = O7.toK7 (a1 * b2 + a2 * b1) / O7.toK7 (b1 * b2) := by
    rw [hz1, hz2, div_add_div _ _ hb1_ne hb2_ne, map_add, map_mul, map_mul, map_mul]
    ring
  rw [toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod h12 _ _ hb12 hsum_eq,
    toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod h1 a1 b1 hb1 hz1,
    toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod h2 a2 b2 hb2 hz2]
  have hu1 : IsUnit (evalO7_3 p hp2 r3 hr3 b1) :=
    (isUnit_zmod_cube_iff p _).mpr
      (mt (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod b1).mp hb1)
  have hu2 : IsUnit (evalO7_3 p hp2 r3 hr3 b2) :=
    (isUnit_zmod_cube_iff p _).mpr
      (mt (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod b2).mp hb2)
  have hu12 : IsUnit (evalO7_3 p hp2 r3 hr3 (b1 * b2)) := by rw [map_mul]; exact hu1.mul hu2
  have hi1 : evalO7_3 p hp2 r3 hr3 b1 * (evalO7_3 p hp2 r3 hr3 b1)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu1
  have hi2 : evalO7_3 p hp2 r3 hr3 b2 * (evalO7_3 p hp2 r3 hr3 b2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have hi12 : evalO7_3 p hp2 r3 hr3 (b1 * b2) * (evalO7_3 p hp2 r3 hr3 (b1 * b2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu12
  simp only [map_add, map_mul] at hi12 ⊢
  generalize evalO7_3 p hp2 r3 hr3 a1 = ea1
  generalize evalO7_3 p hp2 r3 hr3 a2 = ea2
  generalize evalO7_3 p hp2 r3 hr3 b1 = eb1 at hi1 hi12 ⊢
  generalize evalO7_3 p hp2 r3 hr3 b2 = eb2 at hi2 hi12 ⊢
  have hinv_mul : (eb1 * eb2)⁻¹ = eb1⁻¹ * eb2⁻¹ := by
    calc (eb1 * eb2)⁻¹ = (eb1⁻¹ * eb2⁻¹) * ((eb1 * eb2) * (eb1 * eb2)⁻¹) := by
          linear_combination -(eb1 * eb2)⁻¹ * eb2⁻¹ * eb2 * hi1 - (eb1 * eb2)⁻¹ * hi2
      _ = eb1⁻¹ * eb2⁻¹ := by rw [hi12, mul_one]
  rw [hinv_mul]
  linear_combination ea1 * eb1⁻¹ * hi2 + ea2 * eb2⁻¹ * hi1

lemma toZMod3_neg (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) (hneg : isPInt x y (-z)) :
    toZMod3 p hp2 r3 hr3 x y (-z) hneg = -toZMod3 p hp2 r3 hr3 x y z hz := by
  have ⟨a, b, hb, hzeq⟩ := hz
  have hnegeq : -z = O7.toK7 (-a) / O7.toK7 b := by rw [hzeq, map_neg, neg_div]
  rw [toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod hneg (-a) b hb hnegeq,
    toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod hz a b hb hzeq, map_neg, neg_mul]

lemma toZMod3_sub (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (h12 : isPInt x y (z1 - z2)) :
    toZMod3 p hp2 r3 hr3 x y (z1 - z2) h12 =
      toZMod3 p hp2 r3 hr3 x y z1 h1 - toZMod3 p hp2 r3 hr3 x y z2 h2 := by
  have h12' : isPInt x y (z1 + -z2) := by rwa [← sub_eq_add_neg]
  have heq : toZMod3 p hp2 r3 hr3 x y (z1 - z2) h12 = toZMod3 p hp2 r3 hr3 x y (z1 + -z2) h12' :=
    toZMod3_congr p hp2 r3 hr3 x y h12 h12' (sub_eq_add_neg z1 z2)
  rw [heq, toZMod3_add p hp2 r3 hr3 x y hxy hwbar_mod h1 (isPInt_neg h2) h12',
    toZMod3_neg p hp2 r3 hr3 x y hxy hwbar_mod h2 (isPInt_neg h2), sub_eq_add_neg]

lemma toZMod3_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (h12 : isPInt x y (z1 * z2)) :
    toZMod3 p hp2 r3 hr3 x y (z1 * z2) h12 =
      toZMod3 p hp2 r3 hr3 x y z1 h1 * toZMod3 p hp2 r3 hr3 x y z2 h2 := by
  have ⟨a1, b1, hb1, hz1⟩ := h1
  have ⟨a2, b2, hb2, hz2⟩ := h2
  have hb12 : ¬ wbar x y ∣ b1 * b2 := by
    intro hd
    have h0 := (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod _).mpr hd
    rw [map_mul, map_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hb1 ((evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod _).mp h)
    · exact hb2 ((evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod _).mp h)
  have hmul_eq : z1 * z2 = O7.toK7 (a1 * a2) / O7.toK7 (b1 * b2) := by
    rw [hz1, hz2, div_mul_div_comm, map_mul, map_mul]
  rw [toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod h12 _ _ hb12 hmul_eq,
    toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod h1 a1 b1 hb1 hz1,
    toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod h2 a2 b2 hb2 hz2]
  have hu1 : IsUnit (evalO7_3 p hp2 r3 hr3 b1) :=
    (isUnit_zmod_cube_iff p _).mpr
      (mt (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod b1).mp hb1)
  have hu2 : IsUnit (evalO7_3 p hp2 r3 hr3 b2) :=
    (isUnit_zmod_cube_iff p _).mpr
      (mt (evalO7_3_cast_eq_zero_iff_wbar_dvd p hp2 r3 hr3 x y hxy hwbar_mod b2).mp hb2)
  have hu12 : IsUnit (evalO7_3 p hp2 r3 hr3 (b1 * b2)) := by rw [map_mul]; exact hu1.mul hu2
  have hi1 : evalO7_3 p hp2 r3 hr3 b1 * (evalO7_3 p hp2 r3 hr3 b1)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu1
  have hi2 : evalO7_3 p hp2 r3 hr3 b2 * (evalO7_3 p hp2 r3 hr3 b2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have hi12 : evalO7_3 p hp2 r3 hr3 (b1 * b2) * (evalO7_3 p hp2 r3 hr3 (b1 * b2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu12
  simp only [map_mul] at hi12 ⊢
  generalize evalO7_3 p hp2 r3 hr3 a1 = ea1
  generalize evalO7_3 p hp2 r3 hr3 a2 = ea2
  generalize evalO7_3 p hp2 r3 hr3 b1 = eb1 at hi1 hi12 ⊢
  generalize evalO7_3 p hp2 r3 hr3 b2 = eb2 at hi2 hi12 ⊢
  have hinv_mul : (eb1 * eb2)⁻¹ = eb1⁻¹ * eb2⁻¹ := by
    calc (eb1 * eb2)⁻¹ = (eb1⁻¹ * eb2⁻¹) * ((eb1 * eb2) * (eb1 * eb2)⁻¹) := by
          linear_combination -(eb1 * eb2)⁻¹ * eb2⁻¹ * eb2 * hi1 - (eb1 * eb2)⁻¹ * hi2
      _ = eb1⁻¹ * eb2⁻¹ := by rw [hi12, mul_one]
  rw [hinv_mul]
  ring

lemma toZMod3_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z) (n : ℕ) (hzn : isPInt x y (z ^ n)) :
    toZMod3 p hp2 r3 hr3 x y (z ^ n) hzn = (toZMod3 p hp2 r3 hr3 x y z hz) ^ n := by
  have hr2 : (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) r3) ^ 2 = -7 := by
    rw [← map_pow, hr3, map_neg, map_ofNat]
  have hw2 : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 _ hr2 (wbar x y)) = 0 := by
    rw [← castP3_evalO7_3_eq_castP2 p hp2 r3 hr3 (wbar x y)]; exact hwbar_mod
  revert hzn
  induction n with
  | zero =>
    intro hzn
    have h1 : toZMod3 p hp2 r3 hr3 x y (O7.toK7 1) (isPInt_of_O7 x y p hxy 1) = 1 := by
      rw [toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod 1]; simp
    simpa [pow_zero] using (toZMod3_congr p hp2 r3 hr3 x y hzn (isPInt_of_O7 x y p hxy 1) (by simp)).trans h1
  | succ n ih =>
    intro hzn
    have hzn' : isPInt x y (z ^ n) := isPInt_pow p hp2 _ hr2 x y hxy hw2 hz n
    have hm : isPInt x y (z ^ n * z) := isPInt_mul p hp2 _ hr2 x y hxy hw2 hzn' hz
    have hc := toZMod3_congr p hp2 r3 hr3 x y hzn hm (pow_succ z n)
    rw [hc, toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hzn' hz hm, ih hzn',
      pow_succ (toZMod3 p hp2 r3 hr3 x y z hz) n]

lemma toZMod3_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → K7)
    (hf : ∀ i, isPInt x y (f i)) (hsum : isPInt x y (∑ i ∈ s, f i)) :
    toZMod3 p hp2 r3 hr3 x y (∑ i ∈ s, f i) hsum =
      ∑ i ∈ s, toZMod3 p hp2 r3 hr3 x y (f i) (hf i) := by
  classical
  have hr2 : (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) r3) ^ 2 = -7 := by
    rw [← map_pow, hr3, map_neg, map_ofNat]
  have hw2 : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 _ hr2 (wbar x y)) = 0 := by
    rw [← castP3_evalO7_3_eq_castP2 p hp2 r3 hr3 (wbar x y)]; exact hwbar_mod
  revert hsum
  induction s using Finset.induction_on with
  | empty =>
    intro hsum
    have h0 : toZMod3 p hp2 r3 hr3 x y (O7.toK7 0) (isPInt_of_O7 x y p hxy 0) = 0 := by
      rw [toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod 0]; simp
    simp only [Finset.sum_empty] at hsum ⊢
    exact (toZMod3_congr p hp2 r3 hr3 x y hsum (isPInt_of_O7 x y p hxy 0) (by simp)).trans h0
  | insert a s ha ih =>
    intro hsum
    have hrest : isPInt x y (∑ i ∈ s, f i) := by
      clear hsum ih ha
      induction s using Finset.induction_on with
      | empty => simpa using isPInt_zero x y p hxy
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact isPInt_add p hp2 _ hr2 x y hxy hw2 (hf b) iht
    have hadd : isPInt x y (f a + ∑ i ∈ s, f i) :=
      isPInt_add p hp2 _ hr2 x y hxy hw2 (hf a) hrest
    have h1 := toZMod3_congr p hp2 r3 hr3 x y hsum hadd (Finset.sum_insert ha)
    rw [h1, toZMod3_add p hp2 r3 hr3 x y hxy hwbar_mod (hf a) hrest hadd,
      ih hrest, Finset.sum_insert ha]

lemma evalO7_3_wbar_cube_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ)
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0) :
    (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 3 = 0 := by
  set w := evalO7_3 p hp2 r3 hr3 (wbar x y)
  have hval : (w.val : ZMod p) = 0 := by
    have h1 : w = (w.val : ZMod (p ^ 3)) := (ZMod.natCast_zmod_val w).symm
    rw [h1, map_natCast] at hwbar_mod
    exact hwbar_mod
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff w.val p).mp hval
  have hw_eq : w = (p : ZMod (p ^ 3)) * (c : ZMod (p ^ 3)) := by
    have h1 : w = (w.val : ZMod (p ^ 3)) := (ZMod.natCast_zmod_val w).symm
    rw [h1, hc, Nat.cast_mul]
  rw [hw_eq, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

lemma toZMod3_eq_zero_of_isPInt_div_wbar_cube (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0)
    {z : K7} (hz : isPInt x y z)
    (hdiv : isPInt x y (z / O7.toK7 (wbar x y) ^ 3)) :
    toZMod3 p hp2 r3 hr3 x y z hz = 0 := by
  have hw_ne : O7.toK7 (wbar x y) ≠ 0 := by
    intro h0
    have h1 := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm)
    have hn := wbar_norm p x y hxy
    rw [h1, (O7.norm_eq_zero_iff 0).mpr rfl] at hn
    exact (Fact.out : p.Prime).ne_zero hn.symm
  have hz_eq : z = (z / O7.toK7 (wbar x y) ^ 3) * O7.toK7 (wbar x y ^ 3) := by
    rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hw_ne)]
  have hmul : isPInt x y ((z / O7.toK7 (wbar x y) ^ 3) * O7.toK7 (wbar x y ^ 3)) := by
    rw [← hz_eq]; exact hz
  rw [toZMod3_congr p hp2 r3 hr3 x y hz hmul hz_eq,
    toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hdiv (isPInt_of_O7 x y p hxy (wbar x y ^ 3)) hmul,
    toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod, map_pow,
    evalO7_3_wbar_cube_eq_zero p hp2 r3 hr3 x y hwbar_mod, mul_zero]

/-! ### Section 2: Exact modulo $p^3$ Clausen-Legendre expansion of `sMod p 3` -/

/-- Odd inverse-square partial sum $H_k^{(2,\mathrm{odd})} = \sum_{j=0}^{k-1} (2j+1)^{-2}$
in $\mathbb{Z}/p^3\mathbb{Z}$. -/
noncomputable def H2odd3 (p k : ℕ) : ZMod (p ^ 3) :=
  ∑ j ∈ Finset.range k, (((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹

/-- Odd inverse-square partial sum $H_k^{(2,\mathrm{odd})}$ in $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def H2oddP (p k : ℕ) : ZMod p :=
  ∑ j ∈ Finset.range k, (((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹

lemma castP3_H2odd3 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ p / 2) :
    ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p) (H2odd3 p k) = H2oddP p k := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  unfold H2odd3 H2oddP
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hlt : 2 * j + 1 < p := by omega
  have hne : ((2 * j + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (2 * j + 1) p).mp h0
    exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hdvd
  have hsq_ne : (((2 * j + 1 : ℕ) : ZMod p) ^ 2) ≠ 0 := pow_ne_zero 2 hne
  have hu : IsUnit (((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) := by
    rw [isUnit_zmod_cube_iff, map_pow, map_natCast]
    exact hsq_ne
  have hmul : (((2 * j + 1 : ℕ) : ZMod p) ^ 2) *
      ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
        ((((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹) = 1 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p))
      (ZMod.mul_inv_of_unit _ hu)
    rw [map_mul, map_pow, map_natCast, map_one] at h1
    exact h1
  exact mul_left_cancel₀ hsq_ne (by rw [hmul, mul_inv_cancel₀ hsq_ne])

/-- Exact integer product identity:
$4^k (k!)^2 \binom{n}{k} \binom{n+k}{k} = \prod_{j=0}^{k-1} ((2n+1)^2 - (2j+1)^2)$. -/
lemma choose_mul_choose_add_prod_int (n k : ℕ) :
    (4 : ℤ) ^ k * (k.factorial : ℤ) ^ 2 * ((n.choose k * (n + k).choose k : ℕ) : ℤ) =
      ∏ j ∈ Finset.range k, ((2 * (n : ℤ) + 1) ^ 2 - (2 * (j : ℤ) + 1) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hc1 : ((k + 1 : ℕ) : ℤ) * (n.choose (k + 1) : ℤ) =
        ((n : ℤ) - (k : ℤ)) * (n.choose k : ℤ) := by
      by_cases hkn : k ≤ n
      · have h1 : (n - k) * n.choose k = (k + 1) * n.choose (k + 1) := by
          have := Nat.choose_succ_right_eq n k
          linarith
        have hcast := congrArg (Nat.cast : ℕ → ℤ) h1
        push_cast [Nat.cast_sub hkn] at hcast
        push_cast
        exact hcast.symm
      · have h0a : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h0b : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0a, h0b]
    have hc2 : ((k + 1 : ℕ) : ℤ) * ((n + (k + 1)).choose (k + 1) : ℤ) =
        ((n : ℤ) + (k : ℤ) + 1) * ((n + k).choose k : ℤ) := by
      have h1 : (n + k + 1) * (n + k).choose k = (k + 1) * (n + (k + 1)).choose (k + 1) := by
        have hf1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
        have hf2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + (k + 1) by omega)
        have hsub1 : n + k - k = n := by omega
        have hsub2 : n + (k + 1) - (k + 1) = n := by omega
        rw [hsub1] at hf1
        rw [hsub2] at hf2
        have hpos : 0 < k.factorial * n.factorial :=
          Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos n)
        apply Nat.eq_of_mul_eq_mul_right hpos
        have hfac_lhs : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
          rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
        calc (n + k + 1) * (n + k).choose k * (k.factorial * n.factorial)
            = (n + k + 1) * ((n + k).choose k * k.factorial * n.factorial) := by ring
          _ = (n + k + 1) * (n + k).factorial := by rw [hf1]
          _ = (n + (k + 1)).factorial := hfac_lhs.symm
          _ = (n + (k + 1)).choose (k + 1) * (k + 1).factorial * n.factorial := hf2.symm
          _ = (k + 1) * (n + (k + 1)).choose (k + 1) * (k.factorial * n.factorial) := by
                rw [Nat.factorial_succ]; ring
      have hcast := congrArg (Nat.cast : ℕ → ℤ) h1
      push_cast at hcast
      push_cast
      exact hcast.symm
    have hfac : ((k + 1).factorial : ℤ) = ((k + 1 : ℕ) : ℤ) * (k.factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [pow_succ, hfac]
    push_cast
    calc (4 : ℤ) ^ k * 4 * (((k : ℤ) + 1) * (k.factorial : ℤ)) ^ 2 *
          ((n.choose (k + 1) : ℤ) * ((n + (k + 1)).choose (k + 1) : ℤ))
        = (4 : ℤ) ^ k * (k.factorial : ℤ) ^ 2 * 4 *
          (((k + 1 : ℕ) : ℤ) * (n.choose (k + 1) : ℤ)) *
          (((k + 1 : ℕ) : ℤ) * ((n + (k + 1)).choose (k + 1) : ℤ)) := by push_cast; ring
      _ = (4 : ℤ) ^ k * (k.factorial : ℤ) ^ 2 * 4 *
          (((n : ℤ) - (k : ℤ)) * (n.choose k : ℤ)) *
          (((n : ℤ) + (k : ℤ) + 1) * ((n + k).choose k : ℤ)) := by rw [hc1, hc2]
      _ = (4 : ℤ) ^ k * (k.factorial : ℤ) ^ 2 * ((n.choose k : ℤ) * ((n + k).choose k : ℤ)) *
          ((2 * (n : ℤ) + 1) ^ 2 - (2 * (k : ℤ) + 1) ^ 2) := by ring

/-- Exact factorial identity $2^k \prod_{j=0}^{k-1} (2j+1) = k! \binom{2k}{k}$. -/
lemma odd_prod_mul_two_pow (k : ℕ) :
    2 ^ k * (∏ j ∈ Finset.range k, (2 * j + 1)) = k.factorial * (2 * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hch : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      have hsub1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
      have hsub2 : 2 * k - k = k := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]; ring
      rw [hfac2, ← h2] at h1
      have hfac1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hpos : 0 < k.factorial * k.factorial := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
      have h3 : (k + 1) * (2 * (k + 1)).choose (k + 1) * ((k + 1) * (k.factorial * k.factorial)) =
          2 * (2 * k + 1) * (2 * k).choose k * ((k + 1) * (k.factorial * k.factorial)) := by
        calc (k + 1) * (2 * (k + 1)).choose (k + 1) * ((k + 1) * (k.factorial * k.factorial))
            = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by ring
          _ = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by rw [← hfac1]
          _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := h1
          _ = 2 * (2 * k + 1) * (2 * k).choose k * ((k + 1) * (k.factorial * k.factorial)) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.succ_pos k) hpos) h3
    calc 2 ^ k * 2 * ((∏ j ∈ Finset.range k, (2 * j + 1)) * (2 * k + 1))
        = 2 * (2 * k + 1) * (2 ^ k * ∏ j ∈ Finset.range k, (2 * j + 1)) := by ring
      _ = 2 * (2 * k + 1) * (k.factorial * (2 * k).choose k) := by rw [ih]
      _ = k.factorial * (2 * (2 * k + 1) * (2 * k).choose k) := by ring
      _ = k.factorial * ((k + 1) * (2 * (k + 1)).choose (k + 1)) := by rw [hch]
      _ = (k + 1).factorial * (2 * (k + 1)).choose (k + 1) := by rw [Nat.factorial_succ]; ring

/-- Modulo $p^3$ central-binomial identity for $0 \le k \le (p-1)/2$:
$\binom{h}{k}\binom{h+k}{k} = (-16^{-1})^k \binom{2k}{k}^2 (1 - p^2 H_k^{(2,\mathrm{odd})})$
in $\mathbb{Z}/p^3\mathbb{Z}$. -/
lemma choose_half_mul_mod_p3 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ p / 2) :
    let h := p / 2
    let inv2 : ZMod (p ^ 3) := (2 : ZMod (p ^ 3))⁻¹
    ((h.choose k * (h + k).choose k : ℕ) : ZMod (p ^ 3)) =
      (-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2 *
        (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k) := by
  intro h inv2
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have h2inv : (2 : ZMod (p ^ 3)) * inv2 = 1 := two_mul_inv_zmod3 p hp hp2
  have hprod_z :
      (4 : ZMod (p ^ 3)) ^ k * (k.factorial : ZMod (p ^ 3)) ^ 2 *
        ((h.choose k * (h + k).choose k : ℕ) : ZMod (p ^ 3)) =
      ∏ j ∈ Finset.range k, ((p : ZMod (p ^ 3)) ^ 2 - ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) := by
    have hz := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (choose_mul_choose_add_prod_int h k)
    have h2hz : (2 * (h : ℤ) + 1 : ℤ) = (p : ℤ) := by omega
    simp only [h2hz, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_prod, Int.cast_sub, Int.cast_add, Int.cast_one] at hz
    have hprod_eq :
        ∏ j ∈ Finset.range k, ((p : ZMod (p ^ 3)) ^ 2 - (2 * (j : ZMod (p ^ 3)) + 1) ^ 2) =
        ∏ j ∈ Finset.range k, ((p : ZMod (p ^ 3)) ^ 2 - ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [← hprod_eq]
    exact hz
  have hprod_exp :
      ∏ j ∈ Finset.range k, ((p : ZMod (p ^ 3)) ^ 2 - ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) =
      (-1 : ZMod (p ^ 3)) ^ k * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
        (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k) := by
    have hp4 : ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = 0 := by
      have h3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      calc ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = (p : ZMod (p ^ 3)) ^ 3 * (p : ZMod (p ^ 3)) := by ring
        _ = 0 := by rw [h3, zero_mul]
    clear hprod_z
    induction k with
    | zero => simp [H2odd3]
    | succ m ih =>
      have hm_le : m ≤ p / 2 := by omega
      have hlt : 2 * m + 1 < p := by omega
      have ha_ne : ((2 * m + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) hlt ((ZMod.natCast_eq_zero_iff _ p).mp h0)
      have ha_u : IsUnit (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) := by
        rw [isUnit_zmod_cube_iff, map_pow, map_natCast]
        exact pow_ne_zero 2 ha_ne
      have ha_inv : (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
          ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹) = 1 := ZMod.mul_inv_of_unit _ ha_u
      have hH : H2odd3 p (m + 1) = H2odd3 p m + (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹ :=
        Finset.sum_range_succ _ m
      rw [Finset.prod_range_succ, ih hm_le, Finset.prod_range_succ,
        pow_succ (-1 : ZMod (p ^ 3)) m, hH]
      change (-1 : ZMod (p ^ 3)) ^ m *
          (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
          (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p m) *
          ((p : ZMod (p ^ 3)) ^ 2 - ((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) =
        (-1 : ZMod (p ^ 3)) ^ m * (-1) *
          ((∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
            ((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
          (1 - (p : ZMod (p ^ 3)) ^ 2 * (H2odd3 p m + (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹))
      have hrearr : (-1 : ZMod (p ^ 3)) ^ m * (-1) *
          ((∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
            ((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) =
          -((-1 : ZMod (p ^ 3)) ^ m *
            ∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
            ((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 := by ring
      rw [hrearr]
      generalize (-1 : ZMod (p ^ 3)) ^ m *
        (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) = P
      generalize H2odd3 p m = S
      generalize ((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 = A at ha_inv ⊢
      linear_combination -P * S * hp4 - P * (p : ZMod (p ^ 3)) ^ 2 * ha_inv
  have hodd_sq :
      (4 : ZMod (p ^ 3)) ^ k * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) =
      (k.factorial : ZMod (p ^ 3)) ^ 2 * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2 := by
    have h1 := congrArg (fun n : ℕ => ((n : ZMod (p ^ 3)) ^ 2)) (odd_prod_mul_two_pow k)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, mul_pow] at h1
    rw [← Finset.prod_pow] at h1
    have h24 : ((2 : ZMod (p ^ 3)) ^ k) ^ 2 = (4 : ZMod (p ^ 3)) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rwa [h24] at h1
  -- Cancel the unit (4^k * (k!)^2) in ZMod (p^3)!
  have hkfac_ne : (k.factorial : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff k.factorial p).mp h0
    exact prime_not_dvd_factorial_of_lt hp (by omega) hdvd
  have hkfac_u : IsUnit ((k.factorial : ZMod (p ^ 3)) ^ 2) := by
    rw [isUnit_zmod_cube_iff, map_pow, map_natCast]
    exact pow_ne_zero 2 hkfac_ne
  have h4_u : IsUnit ((4 : ZMod (p ^ 3)) ^ k) := by
    have h4inv : (4 : ZMod (p ^ 3)) * inv2 ^ 2 = 1 := by
      calc (4 : ZMod (p ^ 3)) * inv2 ^ 2 = ((2 : ZMod (p ^ 3)) * inv2) ^ 2 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    exact (isUnit_iff_exists_inv.mpr ⟨inv2 ^ 2, h4inv⟩).pow k
  have hunit_mul : ((4 : ZMod (p ^ 3)) ^ k * (k.factorial : ZMod (p ^ 3)) ^ 2) *
      ((h.choose k * (h + k).choose k : ℕ) : ZMod (p ^ 3)) =
      ((4 : ZMod (p ^ 3)) ^ k * (k.factorial : ZMod (p ^ 3)) ^ 2) *
      ((-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2 *
        (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k)) := by
    rw [hprod_z, hprod_exp]
    have h4_16 : (4 : ZMod (p ^ 3)) ^ k * (4 : ZMod (p ^ 3)) ^ k * (-(inv2 ^ 4)) ^ k =
        (-1 : ZMod (p ^ 3)) ^ k := by
      rw [← mul_pow, ← mul_pow]
      have h1 : (4 : ZMod (p ^ 3)) * 4 * -(inv2 ^ 4) = -1 := by
        calc (4 : ZMod (p ^ 3)) * 4 * -(inv2 ^ 4)
            = -(((2 : ZMod (p ^ 3)) * inv2) ^ 4) := by ring
          _ = -1 := by rw [h2inv, one_pow]
      rw [h1]
    have hstep : (4 : ZMod (p ^ 3)) ^ k * (k.factorial : ZMod (p ^ 3)) ^ 2 *
        ((-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2) =
        (-1 : ZMod (p ^ 3)) ^ k * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) := by
      calc (4 : ZMod (p ^ 3)) ^ k * (k.factorial : ZMod (p ^ 3)) ^ 2 *
            ((-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2)
          = (4 : ZMod (p ^ 3)) ^ k * (-(inv2 ^ 4)) ^ k *
            ((k.factorial : ZMod (p ^ 3)) ^ 2 * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2) := by ring
        _ = (4 : ZMod (p ^ 3)) ^ k * (-(inv2 ^ 4)) ^ k *
            ((4 : ZMod (p ^ 3)) ^ k * ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) := by
              rw [← hodd_sq]
        _ = ((4 : ZMod (p ^ 3)) ^ k * (4 : ZMod (p ^ 3)) ^ k * (-(inv2 ^ 4)) ^ k) *
            ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 := by ring
        _ = (-1 : ZMod (p ^ 3)) ^ k *
            ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2 := by rw [h4_16]
    calc (-1 : ZMod (p ^ 3)) ^ k *
          (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
          (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k)
        = ((4 : ZMod (p ^ 3)) ^ k * (k.factorial : ZMod (p ^ 3)) ^ 2 *
            ((-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2)) *
          (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k) := by rw [← hstep]
      _ = (4 : ZMod (p ^ 3)) ^ k * (k.factorial : ZMod (p ^ 3)) ^ 2 *
          ((-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2 *
            (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k)) := by ring
  exact (h4_u.mul hkfac_u).mul_left_cancel hunit_mul

/-- Truncated sum equals `sMod p 3` for any odd prime $p$. -/
lemma sMod_cube_eq_range_half (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    sMod p 3 =
      ∑ k ∈ Finset.range (p / 2 + 1),
        (a190969 (4 * k) : ZMod (p ^ 3)) * ((2 * k).choose k : ZMod (p ^ 3)) ^ 3 *
          ((-4096 : ZMod (p ^ 3)) ^ k)⁻¹ := by
  unfold sMod
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hsub : Finset.range (p / 2 + 1) ⊆ Finset.range p := Finset.range_mono (by omega)
  symm
  refine Finset.sum_subset hsub ?_
  intro k hkp hknot
  have hlt : k < p := Finset.mem_range.mp hkp
  have hgt : p / 2 < k := by simp only [Finset.mem_range] at hknot; omega
  have hdvd : p ∣ (2 * k).choose k := prime_dvd_central_choose_of_gt_half hp hgt hlt
  have hdvd3 : p ^ 3 ∣ ((2 * k).choose k) ^ 3 := pow_dvd_pow_of_dvd hdvd 3
  have hzero : (((2 * k).choose k : ZMod (p ^ 3)) ^ 3) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ (p ^ 3)).mpr hdvd3
  rw [hzero, mul_zero, zero_mul]

/-- Normalized Legendre polynomial evaluation $P_n(t) = 2^{-n} \cdot \mathrm{intLegendre}_n(t)$
in any commutative ring with an inverse `inv2` of `2`. -/
noncomputable def legEval {R : Type*} [CommRing R] (inv2 : R) (n : ℕ) (t : R) : R :=
  inv2 ^ n * (intLegendre n).eval₂ (Int.castRingHom R) t

lemma legEval_sq_eq_clausen {R : Type*} [CommRing R] {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    (n : ℕ) (t : R) :
    (legEval inv2 n t) ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : R) *
          (inv2 ^ 2 * (t ^ 2 - 1)) ^ k := by
  unfold legEval
  rw [mul_pow, ← eval₂_pow, clausen_legendre_int n, eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have h4inv : (4 : R) * inv2 ^ 2 = 1 := by
    calc (4 : R) * inv2 ^ 2 = ((2 : R) * inv2) ^ 2 := by ring
      _ = 1 := by rw [h2, one_pow]
  have hinv_pow : (inv2 ^ n) ^ 2 * (4 : R) ^ (n - k) = (inv2 ^ 2) ^ k := by
    have hsplit : (inv2 ^ n) ^ 2 = (inv2 ^ 2) ^ (n - k) * (inv2 ^ 2) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn, ← pow_mul, mul_comm n 2, pow_mul]
    rw [hsplit]
    calc (inv2 ^ 2) ^ (n - k) * (inv2 ^ 2) ^ k * (4 : R) ^ (n - k)
        = ((4 : R) * inv2 ^ 2) ^ (n - k) * (inv2 ^ 2) ^ k := by rw [mul_pow]; ring
      _ = (inv2 ^ 2) ^ k := by rw [h4inv, one_pow, one_mul]
  rw [mul_pow]
  calc (inv2 ^ n) ^ 2 * (((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : R) *
        (4 : R) ^ (n - k) * (t ^ 2 - 1) ^ k)
      = ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : R) *
        ((inv2 ^ n) ^ 2 * (4 : R) ^ (n - k)) * (t ^ 2 - 1) ^ k := by ring
    _ = ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : R) *
        ((inv2 ^ 2) ^ k * (t ^ 2 - 1) ^ k) := by rw [hinv_pow]; ring

/-- **Step 1 (Clausen modulo $p^3$):**
In $\mathrm{QuadNeg7}(\mathbb{Z}/p^3\mathbb{Z})$ with $t_\alpha = (15 + 3\sqrt{-7})/16$ and
$z_\alpha = (1 - t_\alpha^2)/64$:
$$\mathrm{sMod}\ p\ 3 = 2 \cdot \mathrm{im}\left(P_h(t_\alpha)^2 + p^2 \sum_{k=0}^h \binom{2k}{k}^3 z_\alpha^k H_k^{(2,\mathrm{odd})}\right).$$ -/
lemma sMod_cube_eq_clausen_plus_corr (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let h := p / 2
    let inv2 : ZMod (p ^ 3) := (2 : ZMod (p ^ 3))⁻¹
    let inv2Q : QuadNeg7 (ZMod (p ^ 3)) := QuadNeg7.toQuad (ZMod (p ^ 3)) inv2
    let tAlpha : QuadNeg7 (ZMod (p ^ 3)) := ⟨15 * inv2 ^ 4, 3 * inv2 ^ 4⟩
    let zAlpha : QuadNeg7 (ZMod (p ^ 3)) := inv2Q ^ 6 * (1 - tAlpha ^ 2)
    let Ph : QuadNeg7 (ZMod (p ^ 3)) := legEval inv2Q h tAlpha
    let Corr : QuadNeg7 (ZMod (p ^ 3)) :=
      ∑ k ∈ Finset.range (h + 1),
        QuadNeg7.toQuad (ZMod (p ^ 3)) (((2 * k).choose k : ZMod (p ^ 3)) ^ 3 * H2odd3 p k) *
          zAlpha ^ k
    sMod p 3 = 2 * (Ph ^ 2 + QuadNeg7.toQuad (ZMod (p ^ 3)) ((p : ZMod (p ^ 3)) ^ 2) * Corr).im := by
  intro h inv2 inv2Q tAlpha zAlpha Ph Corr
  have hp : p.Prime := Fact.out
  have h2inv : (2 : ZMod (p ^ 3)) * inv2 = 1 := two_mul_inv_zmod3 p hp hp2
  have h2Q : (2 : QuadNeg7 (ZMod (p ^ 3))) * inv2Q = 1 := by
    rw [← QuadNeg7.toQuad_ofNat, ← map_mul, h2inv, map_one]
  -- Relate zAlpha to ⟨5, 1⟩^4!
  have ht_id : tAlpha ^ 2 - 1 =
      QuadNeg7.toQuad (ZMod (p ^ 3)) (inv2 ^ 10) * (⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ 4 := by
    have h2_8 : (2 : ZMod (p ^ 3)) ^ 8 * inv2 ^ 8 = 1 := by rw [← mul_pow, h2inv, one_pow]
    have hpow4 : (⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ 4 = ⟨-376, 360⟩ := by
      ext <;> simp [pow_succ] <;> ring
    rw [hpow4]
    have h2 : (4 : ZMod (p ^ 3)) * inv2 ^ 10 = inv2 ^ 8 := by
      have h22 : (4 : ZMod (p ^ 3)) * inv2 ^ 2 = 1 := by
        calc (4 : ZMod (p ^ 3)) * inv2 ^ 2 = ((2 : ZMod (p ^ 3)) * inv2) ^ 2 := by ring
          _ = 1 := by rw [h2inv, one_pow]
      calc (4 : ZMod (p ^ 3)) * inv2 ^ 10 = ((4 : ZMod (p ^ 3)) * inv2 ^ 2) * inv2 ^ 8 := by ring
        _ = inv2 ^ 8 := by rw [h22, one_mul]
    ext
    · simp only [sq, QuadNeg7.sub_re, QuadNeg7.mul_re, QuadNeg7.one_re, QuadNeg7.toQuad_re,
        QuadNeg7.toQuad_im, mul_zero, zero_mul, sub_zero, tAlpha]
      have h1 : (15 * inv2 ^ 4) * (15 * inv2 ^ 4) - 7 * (3 * inv2 ^ 4) * (3 * inv2 ^ 4) - 1 =
          162 * inv2 ^ 8 - 1 := by ring
      rw [h1]
      linear_combination h2_8 + 94 * h2
    · simp only [sq, QuadNeg7.sub_im, QuadNeg7.mul_im, QuadNeg7.one_im, QuadNeg7.toQuad_re,
        QuadNeg7.toQuad_im, zero_mul, add_zero, sub_zero, tAlpha]
      linear_combination -90 * h2
  have hz_eq : zAlpha =
      QuadNeg7.toQuad (ZMod (p ^ 3)) (-(inv2 ^ 16)) * (⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ 4 := by
    have hneg : 1 - tAlpha ^ 2 = -(tAlpha ^ 2 - 1) := by ring
    dsimp only [zAlpha]
    rw [hneg, ht_id]
    have h1 : inv2Q ^ 6 * -(QuadNeg7.toQuad (ZMod (p ^ 3)) (inv2 ^ 10) *
        (⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ 4) =
        -(inv2Q ^ 6 * QuadNeg7.toQuad (ZMod (p ^ 3)) (inv2 ^ 10)) *
          (⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ 4 := by ring
    rw [h1]
    congr 1
    dsimp only [inv2Q]
    rw [← map_pow, ← map_mul, ← map_neg, ← pow_add]
  have hpow_inv : ∀ k : ℕ, ((-4096 : ZMod (p ^ 3)) ^ k)⁻¹ = (-(inv2 ^ 12)) ^ k := by
    intro k
    have hmul : ((-4096 : ZMod (p ^ 3)) ^ k) * ((-(inv2 ^ 12)) ^ k) = 1 := by
      rw [← mul_pow]
      have h12 : (2 : ZMod (p ^ 3)) ^ 12 * inv2 ^ 12 = 1 := by rw [← mul_pow, h2inv, one_pow]
      have h1 : (-4096 : ZMod (p ^ 3)) * (-(inv2 ^ 12)) = 1 := by
        calc (-4096 : ZMod (p ^ 3)) * (-(inv2 ^ 12)) = (2 : ZMod (p ^ 3)) ^ 12 * inv2 ^ 12 := by ring
          _ = 1 := h12
      rw [h1, one_pow]
    have hu : IsUnit ((-4096 : ZMod (p ^ 3)) ^ k) := isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
    have h1 := ZMod.mul_inv_of_unit ((-4096 : ZMod (p ^ 3)) ^ k) hu
    calc ((-4096 : ZMod (p ^ 3)) ^ k)⁻¹
        = (-(inv2 ^ 12)) ^ k * (((-4096 : ZMod (p ^ 3)) ^ k) * ((-4096 : ZMod (p ^ 3)) ^ k)⁻¹) := by
            rw [← mul_assoc, mul_comm ((-(inv2 ^ 12)) ^ k), hmul, one_mul]
      _ = (-(inv2 ^ 12)) ^ k := by rw [h1, mul_one]
  -- Expand Ph^2 + p^2 * Corr via legEval_sq_eq_clausen + choose_half_mul_mod_p3!
  have hsum_eq : Ph ^ 2 + QuadNeg7.toQuad (ZMod (p ^ 3)) ((p : ZMod (p ^ 3)) ^ 2) * Corr =
      ∑ k ∈ Finset.range (h + 1),
        QuadNeg7.toQuad (ZMod (p ^ 3)) (((2 * k).choose k : ZMod (p ^ 3)) ^ 3) * zAlpha ^ k := by
    rw [legEval_sq_eq_clausen h2Q h tAlpha]
    dsimp only [Corr]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch := choose_half_mul_mod_p3 p hp2 k hkh
    dsimp only at hch
    have hcast_ch : (((h.choose k * (h + k).choose k * (2 * k).choose k : ℕ) : QuadNeg7 (ZMod (p ^ 3)))) =
        QuadNeg7.toQuad (ZMod (p ^ 3))
          (((h.choose k * (h + k).choose k : ℕ) : ZMod (p ^ 3)) * ((2 * k).choose k : ZMod (p ^ 3))) := by
      rw [map_mul, map_natCast, map_natCast, Nat.cast_mul]
    rw [hcast_ch, hch]
    have hpow_z : QuadNeg7.toQuad (ZMod (p ^ 3)) ((-(inv2 ^ 4)) ^ k) * (inv2Q ^ 2 * (tAlpha ^ 2 - 1)) ^ k =
        zAlpha ^ k := by
      have h1 : QuadNeg7.toQuad (ZMod (p ^ 3)) (-(inv2 ^ 4)) * (inv2Q ^ 2 * (tAlpha ^ 2 - 1)) = zAlpha := by
        dsimp only [zAlpha, inv2Q]
        rw [map_neg, map_pow]
        ring
      rw [map_pow, ← mul_pow, h1]
    have hterm1 :
        QuadNeg7.toQuad (ZMod (p ^ 3))
          ((-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod (p ^ 3)) ^ 2 *
            (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k) * ((2 * k).choose k : ZMod (p ^ 3))) *
          (inv2Q ^ 2 * (tAlpha ^ 2 - 1)) ^ k =
        QuadNeg7.toQuad (ZMod (p ^ 3))
          (((2 * k).choose k : ZMod (p ^ 3)) ^ 3 * (1 - (p : ZMod (p ^ 3)) ^ 2 * H2odd3 p k)) *
          zAlpha ^ k := by
      rw [← hpow_z]
      simp only [map_mul, map_pow]
      ring
    rw [hterm1]
    simp only [map_mul, map_sub, map_one]
    ring
  rw [hsum_eq, sMod_cube_eq_range_half p hp hp2]
  have him_sum : ∀ (s : Finset ℕ) (f : ℕ → QuadNeg7 (ZMod (p ^ 3))),
      (∑ k ∈ s, f k).im = ∑ k ∈ s, (f k).im := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [him_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow_inv k, hz_eq, mul_pow, ← pow_mul]
  have hbinet : (a190969 (4 * k) : ZMod (p ^ 3)) =
      2 * (inv2 ^ (4 * k)) * (((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im) := by
    have hb := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (a190969_binet_int (4 * k))
    have hpow_z : (((⟨5, 1⟩ : QuadNeg7 ℤ) ^ (4 * k)).im : ZMod (p ^ 3)) =
        ((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im := by
      have hmap : QuadNeg7.map (Int.castRingHom (ZMod (p ^ 3))) ((⟨5, 1⟩ : QuadNeg7 ℤ) ^ (4 * k)) =
          (⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k) := by
        rw [map_pow]
        congr 1
        ext <;> simp
      have him := congrArg QuadNeg7.im hmap
      simpa only [QuadNeg7.map_im, Int.coe_castRingHom] using him
    have h2pow : (2 : ZMod (p ^ 3)) ^ (4 * k) * inv2 ^ (4 * k) = 1 := by
      rw [← mul_pow, h2inv, one_pow]
    have hb' : (2 : ZMod (p ^ 3)) ^ (4 * k) * (a190969 (4 * k) : ZMod (p ^ 3)) =
        2 * (((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im) := by
      have := hb
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at this
      rw [hpow_z] at this
      linear_combination -this
    calc (a190969 (4 * k) : ZMod (p ^ 3))
        = inv2 ^ (4 * k) * ((2 : ZMod (p ^ 3)) ^ (4 * k) * (a190969 (4 * k) : ZMod (p ^ 3))) := by
            rw [← mul_assoc, mul_comm (inv2 ^ (4 * k)), h2pow, one_mul]
      _ = inv2 ^ (4 * k) * (2 * (((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im)) := by rw [hb']
      _ = 2 * inv2 ^ (4 * k) * (((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im) := by ring
  rw [hbinet, ← map_pow (QuadNeg7.toQuad (ZMod (p ^ 3)))]
  simp only [QuadNeg7.mul_im, QuadNeg7.toQuad_re, QuadNeg7.toQuad_im, zero_mul, add_zero]
  have hexp : inv2 ^ (4 * k) * (-(inv2 ^ 12)) ^ k = (-(inv2 ^ 16)) ^ k := by
    rw [pow_mul, ← mul_pow]
    congr 1
    ring
  calc 2 * inv2 ^ (4 * k) * ((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im *
        ((2 * k).choose k : ZMod (p ^ 3)) ^ 3 * (-(inv2 ^ 12)) ^ k
      = 2 * (((2 * k).choose k : ZMod (p ^ 3)) ^ 3 *
        ((inv2 ^ (4 * k) * (-(inv2 ^ 12)) ^ k) *
          ((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im)) := by ring
    _ = 2 * (((2 * k).choose k : ZMod (p ^ 3)) ^ 3 *
        ((-(inv2 ^ 16)) ^ k * ((⟨5, 1⟩ : QuadNeg7 (ZMod (p ^ 3))) ^ (4 * k)).im)) := by
          rw [hexp]

/-! ### Section 3: Exact polynomial identity in $\mathbb{F}_p[t]$ (Step 3) -/

/-- Power-sum vanishing in $\mathbb{F}_p$: for $0 < e < p - 1$,
$\sum_{a=1}^{p-1} a^e = 0$ in $\mathbb{Z}/p\mathbb{Z}$. -/
lemma sum_pow_units_zmod_eq_zero (p : ℕ) [Fact p.Prime] {e : ℕ} (he0 : 0 < e) (he : e < p - 1) :
    ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ e) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hge_ne : (g : ZMod p) ^ e ≠ 1 := by
    intro h1
    have hg_one : g ^ e = 1 := Units.ext (by simpa using h1)
    have hdvd : orderOf g ∣ e := orderOf_dvd_of_pow_eq_one hg_one
    rw [hord] at hdvd
    exact Nat.not_dvd_of_pos_of_lt he0 he hdvd
  have hshift : ((g : ZMod p) ^ e) * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
    simp [mul_pow]
  have hmul : ((g : ZMod p) ^ e - 1) * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hge_ne)

/-- Doubling trick: $2 \sum_{m=0}^{(p-3)/2} ((2m+1)^2)^e = \sum_{u \in \mathbb{F}_p^\times} u^{2e}$. -/
lemma two_mul_sum_odd_sq_pow_eq_units (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (e : ℕ) :
    2 * ∑ m ∈ Finset.range (p / 2), (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ e =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (2 * e) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  -- Rewrite RHS as sum over Finset.Ico 1 p
  have hunits : ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (2 * e) =
      ∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ (2 * e) := by
    have h1 : ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (2 * e) =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x ^ (2 * e) := by
      refine Finset.sum_nbij' (fun u => (u : ZMod p))
        (fun x => if hx : x = 0 then 1 else Units.mk0 x hx) ?_ ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [u.ne_zero]
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [hx0]
      · intro _ _; rfl
    rw [h1]
    refine Finset.sum_nbij' (fun x => x.val) (fun a => (a : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 (by
        have := ZMod.natCast_zmod_val x; rw [h0, Nat.cast_zero] at this; exact this.symm))
      exact Finset.mem_Ico.mpr ⟨hpos, x.val_lt⟩
    · intro a ha
      obtain ⟨ha1, hap⟩ := Finset.mem_Ico.mp ha
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      exact Nat.not_dvd_of_pos_of_lt ha1 hap ((ZMod.natCast_eq_zero_iff a p).mp h0)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro a ha
      obtain ⟨_, hap⟩ := Finset.mem_Ico.mp ha
      exact ZMod.val_natCast_of_lt hap
    · intro x _; rw [ZMod.natCast_zmod_val]
  rw [hunits]
  -- Partition Ico 1 p into odd numbers {2m+1 : m < h} and even numbers {p - (2m+1) : m < h}!
  have hpart : Finset.Ico 1 p =
      (Finset.range h).image (fun m => 2 * m + 1) ∪
      (Finset.range h).image (fun m => p - (2 * m + 1)) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ha1, hap⟩
      by_cases ha_odd : a % 2 = 1
      · left; exact ⟨a / 2, by omega, by omega⟩
      · right; exact ⟨(p - a) / 2, by omega, by omega⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range h).image (fun m => 2 * m + 1))
      ((Finset.range h).image (fun m => p - (2 * m + 1))) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨m2, hm2, heq⟩ := Finset.mem_image.mp ha2
    omega
  rw [hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun m1 _ m2 _ heq => by omega),
    Finset.sum_image (fun m1 hm1 m2 hm2 heq => by
      have := Finset.mem_range.mp hm1
      have := Finset.mem_range.mp hm2
      omega)]
  have heven_eq : ∑ m ∈ Finset.range h, ((p - (2 * m + 1) : ℕ) : ZMod p) ^ (2 * e) =
      ∑ m ∈ Finset.range h, ((2 * m + 1 : ℕ) : ZMod p) ^ (2 * e) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmh : m < h := Finset.mem_range.mp hm
    have hsub : ((p - (2 * m + 1) : ℕ) : ZMod p) = -((2 * m + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hsub, pow_mul, neg_sq, ← pow_mul]
  rw [heven_eq, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← pow_mul]

lemma two_mul_sum_odd_inv_sq_eq_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    2 * ∑ m ∈ Finset.range (p / 2), (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hrew : ∑ m ∈ Finset.range (p / 2), (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
      ∑ m ∈ Finset.range (p / 2), (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ ((p - 3) / 2) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmh : m < p / 2 := Finset.mem_range.mp hm
    have hne : ((2 * m + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    have hsq_ne : (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ≠ 0 := pow_ne_zero 2 hne
    apply mul_left_cancel₀ hsq_ne
    rw [mul_inv_cancel₀ hsq_ne, ← pow_succ', ← pow_mul]
    have hexp : 2 * ((p - 3) / 2 + 1) = p - 1 := by omega
    rw [hexp]
    exact (ZMod.pow_card_sub_one_eq_one hne).symm
  rw [hrew, two_mul_sum_odd_sq_pow_eq_units p hp2 ((p - 3) / 2)]
  exact sum_pow_units_zmod_eq_zero p (by omega) (by omega)

lemma two_mul_sum_odd_sq_pow_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {e : ℕ}
    (he0 : 0 < e) (he : e < p / 2) :
    2 * ∑ m ∈ Finset.range (p / 2), (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ e = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rw [two_mul_sum_odd_sq_pow_eq_units p hp2 e]
  exact sum_pow_units_zmod_eq_zero p (by omega) (by omega)

/-- The monic odd-square-root polynomial $R_k(X) = \prod_{j=0}^{k-1} (X - (2j+1)^2) \in \mathbb{F}_p[X]$. -/
noncomputable def oddSqPoly (p k : ℕ) : Polynomial (ZMod p) :=
  ∏ j ∈ Finset.range k, (X - C (((2 * j + 1 : ℕ) : ZMod p) ^ 2))

lemma oddSqPoly_natDegree_le (p k : ℕ) : (oddSqPoly p k).natDegree ≤ k := by
  induction k with
  | zero => simp [oddSqPoly]
  | succ k ih =>
    unfold oddSqPoly at ih ⊢
    rw [Finset.prod_range_succ]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hdeg1 : (X - C (((2 * k + 1 : ℕ) : ZMod p) ^ 2)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le X (C (((2 * k + 1 : ℕ) : ZMod p) ^ 2))) ?_
      simp only [Polynomial.natDegree_X_le, Polynomial.natDegree_C, max_le_iff, Nat.zero_le, and_true]
    omega

lemma oddSqPoly_coeff_zero (p k : ℕ) :
    (oddSqPoly p k).coeff 0 = (-1 : ZMod p) ^ k * ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p) ^ 2 := by
  induction k with
  | zero => simp [oddSqPoly]
  | succ k ih =>
    unfold oddSqPoly at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, ih, Polynomial.coeff_sub,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, Finset.prod_range_succ, pow_succ]
    ring

lemma oddSqPoly_coeff_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ p / 2) :
    (oddSqPoly p k).coeff 1 = -(oddSqPoly p k).coeff 0 * H2oddP p k := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  induction k with
  | zero => simp [oddSqPoly, H2oddP, Polynomial.coeff_one]
  | succ k ih =>
    have hkle : k ≤ p / 2 := by omega
    have hlt : 2 * k + 1 < p := by omega
    have hne : ((2 * k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) hlt ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    have hsq_ne : (((2 * k + 1 : ℕ) : ZMod p) ^ 2) ≠ 0 := pow_ne_zero 2 hne
    have hstep_c0 : (oddSqPoly p (k + 1)).coeff 0 =
        -((oddSqPoly p k).coeff 0) * (((2 * k + 1 : ℕ) : ZMod p) ^ 2) := by
      rw [oddSqPoly_coeff_zero, oddSqPoly_coeff_zero, pow_succ, Finset.prod_range_succ]; ring
    have hstep_c1 : (oddSqPoly p (k + 1)).coeff 1 =
        (oddSqPoly p k).coeff 0 - (oddSqPoly p k).coeff 1 * (((2 * k + 1 : ℕ) : ZMod p) ^ 2) := by
      have hrec : oddSqPoly p (k + 1) =
          oddSqPoly p k * (X - C (((2 * k + 1 : ℕ) : ZMod p) ^ 2)) :=
        Finset.prod_range_succ _ k
      rw [hrec, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have hH : H2oddP p (k + 1) = H2oddP p k + (((2 * k + 1 : ℕ) : ZMod p) ^ 2)⁻¹ :=
      Finset.sum_range_succ _ k
    rw [hstep_c1, ih hkle, hstep_c0, hH]
    change (oddSqPoly p k).coeff 0 - -((oddSqPoly p k).coeff 0) * H2oddP p k *
        ((2 * k + 1 : ℕ) : ZMod p) ^ 2 =
      -(-((oddSqPoly p k).coeff 0) * ((2 * k + 1 : ℕ) : ZMod p) ^ 2) *
        (H2oddP p k + (((2 * k + 1 : ℕ) : ZMod p) ^ 2)⁻¹)
    have hinv : (((2 * k + 1 : ℕ) : ZMod p) ^ 2) * (((2 * k + 1 : ℕ) : ZMod p) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ hsq_ne
    linear_combination -((oddSqPoly p k).coeff 0) * hinv

/-- Key scalar cancellation identity in $\mathbb{Z}/p\mathbb{Z}$ for every $0 \le k \le (p-1)/2$:
$$2 \sum_{m=0}^{h-1} \frac{\binom{m}{k}\binom{m+k}{k}}{(2m+1)^2}
  = \left(-\frac{1}{16}\right)^k \binom{2k}{k}^2 H_k^{(2,\mathrm{odd})}.$$ -/
lemma scalar_cancel_mod_p (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (k : ℕ) (hk : k ≤ p / 2) :
    2 * ∑ m ∈ Finset.range (p / 2),
        ((m.choose k * (m + k).choose k : ℕ) : ZMod p) * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
      (-((2 : ZMod p)⁻¹ ^ 4)) ^ k * ((2 * k).choose k : ZMod p) ^ 2 * H2oddP p k := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hkfac_ne : (k.factorial : ZMod p) ≠ 0 := by
    intro h0
    exact prime_not_dvd_factorial_of_lt hp (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have h4k_ne : (4 : ZMod p) ^ k ≠ 0 := by
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2ne
    exact pow_ne_zero k h4ne
  have hscale_ne : (4 : ZMod p) ^ k * (k.factorial : ZMod p) ^ 2 ≠ 0 :=
    mul_ne_zero h4k_ne (pow_ne_zero 2 hkfac_ne)
  apply mul_left_cancel₀ hscale_ne
  -- Rewrite LHS using oddSqPoly!
  have hLHS : ((4 : ZMod p) ^ k * (k.factorial : ZMod p) ^ 2) *
      (2 * ∑ m ∈ Finset.range h,
        ((m.choose k * (m + k).choose k : ℕ) : ZMod p) * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) =
      2 * ∑ m ∈ Finset.range h,
        (oddSqPoly p k).eval (((2 * m + 1 : ℕ) : ZMod p) ^ 2) *
          (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have heval : (oddSqPoly p k).eval (((2 * m + 1 : ℕ) : ZMod p) ^ 2) =
        (4 : ZMod p) ^ k * (k.factorial : ZMod p) ^ 2 *
          ((m.choose k * (m + k).choose k : ℕ) : ZMod p) := by
      unfold oddSqPoly
      rw [Polynomial.eval_prod]
      have hz := congrArg (Int.cast : ℤ → ZMod p) (choose_mul_choose_add_prod_int m k)
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_prod, Int.cast_sub, Int.cast_add] at hz
      rw [hz]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [heval]
    ring
  rw [hLHS]
  -- Expand oddSqPoly as sum of coefficients!
  have hpoly_sum :
      2 * ∑ m ∈ Finset.range h,
        (oddSqPoly p k).eval (((2 * m + 1 : ℕ) : ZMod p) ^ 2) *
          (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
      -((oddSqPoly p k).coeff 1) := by
    have hexpand : ∀ m ∈ Finset.range h,
        (oddSqPoly p k).eval (((2 * m + 1 : ℕ) : ZMod p) ^ 2) *
          (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
        ∑ r ∈ Finset.range (k + 1),
          (oddSqPoly p k).coeff r *
            ((((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ r * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) := by
      intro m _
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (oddSqPoly_natDegree_le p k) (Nat.lt_succ_self k)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.mul_sum]
    -- Split r = 0, r = 1, r ≥ 2
    rw [Finset.sum_range_succ']
    have hr0 : 2 * ∑ m ∈ Finset.range h, (oddSqPoly p k).coeff 0 *
        ((((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ 0 * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) = 0 := by
      simp only [pow_zero, one_mul, ← Finset.mul_sum]
      calc 2 * ((oddSqPoly p k).coeff 0 *
            ∑ m ∈ Finset.range h, (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹)
          = (oddSqPoly p k).coeff 0 *
            (2 * ∑ m ∈ Finset.range h, (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) := by ring
        _ = 0 := by rw [two_mul_sum_odd_inv_sq_eq_zero p hp5, mul_zero]
    rw [hr0, add_zero]
    cases k with
    | zero =>
      simp [oddSqPoly, Polynomial.coeff_one]
    | succ k' =>
      rw [Finset.sum_range_succ']
      have hr_hi : ∑ r ∈ Finset.range k', 2 * ∑ m ∈ Finset.range h,
          (oddSqPoly p (k' + 1)).coeff (r + 1 + 1) *
            ((((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ (r + 1 + 1) *
              (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt : r < k' := Finset.mem_range.mp hr
        have hterm_eq : ∀ m ∈ Finset.range h,
            (oddSqPoly p (k' + 1)).coeff (r + 1 + 1) *
              ((((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ (r + 1 + 1) *
                (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) =
            (oddSqPoly p (k' + 1)).coeff (r + 1 + 1) *
              (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ (r + 1) := by
          intro m hm
          have hmh : m < h := Finset.mem_range.mp hm
          have hmne : ((2 * m + 1 : ℕ) : ZMod p) ≠ 0 := by
            intro h0
            exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hmne), mul_one]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
        calc 2 * ((oddSqPoly p (k' + 1)).coeff (r + 1 + 1) *
              ∑ m ∈ Finset.range h, (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ (r + 1))
            = (oddSqPoly p (k' + 1)).coeff (r + 1 + 1) *
              (2 * ∑ m ∈ Finset.range h, (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ (r + 1)) := by ring
          _ = 0 := by rw [two_mul_sum_odd_sq_pow_eq_zero p hp2 (by omega) (by omega), mul_zero]
      rw [hr_hi, zero_add]
      have hr1 : ∀ m ∈ Finset.range h,
          (oddSqPoly p (k' + 1)).coeff 1 *
            ((((2 * m + 1 : ℕ) : ZMod p) ^ 2) ^ 1 * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) =
          (oddSqPoly p (k' + 1)).coeff 1 := by
        intro m hm
        have hmh : m < h := Finset.mem_range.mp hm
        have hmne : ((2 * m + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        rw [pow_one, mul_inv_cancel₀ (pow_ne_zero 2 hmne), mul_one]
      rw [Finset.sum_congr rfl hr1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2h_z : (2 : ZMod p) * (h : ZMod p) = -1 := by
        have hcast : ((2 * h + 1 : ℕ) : ZMod p) = 0 := by rw [h2h, ZMod.natCast_self]
        push_cast at hcast
        linear_combination hcast
      calc 2 * ((h : ZMod p) * (oddSqPoly p (k' + 1)).coeff 1)
          = (2 * (h : ZMod p)) * (oddSqPoly p (k' + 1)).coeff 1 := by ring
        _ = -((oddSqPoly p (k' + 1)).coeff 1) := by rw [h2h_z, neg_one_mul]
  rw [hpoly_sum, oddSqPoly_coeff_one p hp2 k hk, neg_mul, neg_neg, oddSqPoly_coeff_zero]
  -- Compare (-1)^k * prod (2j+1)^2 * H2oddP with 4^k * (k!)^2 * (-inv2^4)^k * C(2k,k)^2 * H2oddP!
  have hodd_sq :
      (4 : ZMod p) ^ k * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p) ^ 2) =
      (k.factorial : ZMod p) ^ 2 * ((2 * k).choose k : ZMod p) ^ 2 := by
    have h1 := congrArg (fun n : ℕ => ((n : ZMod p) ^ 2)) (odd_prod_mul_two_pow k)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, mul_pow] at h1
    rw [← Finset.prod_pow] at h1
    have h24 : ((2 : ZMod p) ^ k) ^ 2 = (4 : ZMod p) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rwa [h24] at h1
  have h4_16 : (4 : ZMod p) ^ k * (4 : ZMod p) ^ k * (-((2 : ZMod p)⁻¹ ^ 4)) ^ k =
      (-1 : ZMod p) ^ k := by
    rw [← mul_pow, ← mul_pow]
    have h1 : (4 : ZMod p) * 4 * -((2 : ZMod p)⁻¹ ^ 4) = -1 := by
      calc (4 : ZMod p) * 4 * -((2 : ZMod p)⁻¹ ^ 4) = -(((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 4) := by ring
        _ = -1 := by rw [h2inv, one_pow]
    rw [h1]
  calc (-1 : ZMod p) ^ k * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p) ^ 2) * H2oddP p k
      = ((4 : ZMod p) ^ k * (4 : ZMod p) ^ k * (-((2 : ZMod p)⁻¹ ^ 4)) ^ k) *
        (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p) ^ 2) * H2oddP p k := by rw [h4_16]
    _ = (4 : ZMod p) ^ k * (-((2 : ZMod p)⁻¹ ^ 4)) ^ k *
        ((4 : ZMod p) ^ k * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p) ^ 2)) * H2oddP p k := by
          ring
    _ = (4 : ZMod p) ^ k * (-((2 : ZMod p)⁻¹ ^ 4)) ^ k *
        ((k.factorial : ZMod p) ^ 2 * ((2 * k).choose k : ZMod p) ^ 2) * H2oddP p k := by
          rw [hodd_sq]
    _ = (4 : ZMod p) ^ k * (k.factorial : ZMod p) ^ 2 *
        ((-((2 : ZMod p)⁻¹ ^ 4)) ^ k * ((2 * k).choose k : ZMod p) ^ 2 * H2oddP p k) := by ring

/-- **Step 3 (Exact polynomial identity in $\mathbb{F}_p[t]$):**
For every prime $p \ge 5$ and every $t \in \mathbb{Z}/p\mathbb{Z}$,
$$2 \sum_{m=0}^{h-1} \frac{P_m(t)^2}{(2m+1)^2}
  = \sum_{k=0}^h \binom{2k}{k}^3 \left(\frac{1 - t^2}{64}\right)^k H_k^{(2,\mathrm{odd})}.$$ -/
theorem two_mul_sum_legendre_sq_eq_corr_mod_p (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (t : ZMod p) :
    let h := p / 2
    let inv2 : ZMod p := (2 : ZMod p)⁻¹
    2 * ∑ m ∈ Finset.range h,
        (legEval inv2 m t) ^ 2 * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
      ∑ k ∈ Finset.range (h + 1),
        ((2 * k).choose k : ZMod p) ^ 3 * (inv2 ^ 6 * (1 - t ^ 2)) ^ k * H2oddP p k := by
  intro h inv2
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  -- Expand each (legEval inv2 m t)^2 via Clausen, extend inner sum from range (m+1) to range (h+1)!
  have hexp : ∀ m ∈ Finset.range h,
      (legEval inv2 m t) ^ 2 * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
      ∑ k ∈ Finset.range (h + 1),
        (((m.choose k * (m + k).choose k : ℕ) : ZMod p) * (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹) *
          (((2 * k).choose k : ZMod p) * (inv2 ^ 2 * (t ^ 2 - 1)) ^ k) := by
    intro m hm
    have hmh : m < h := Finset.mem_range.mp hm
    rw [legEval_sq_eq_clausen h2inv m t, Finset.sum_mul]
    have hsub : Finset.range (m + 1) ⊆ Finset.range (h + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.cast_mul]; ring
    · intro k _ hknot
      have hmk : m < k := by simp only [Finset.mem_range] at hknot; omega
      simp [Nat.choose_eq_zero_of_lt hmk]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_mul, ← mul_assoc, scalar_cancel_mod_p p hp5 k hkh]
  have hpow : (-(inv2 ^ 4)) ^ k * (inv2 ^ 2 * (t ^ 2 - 1)) ^ k = (inv2 ^ 6 * (1 - t ^ 2)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  calc (-(inv2 ^ 4)) ^ k * ((2 * k).choose k : ZMod p) ^ 2 * H2oddP p k *
        (((2 * k).choose k : ZMod p) * (inv2 ^ 2 * (t ^ 2 - 1)) ^ k)
      = ((2 * k).choose k : ZMod p) ^ 3 *
        ((-(inv2 ^ 4)) ^ k * (inv2 ^ 2 * (t ^ 2 - 1)) ^ k) * H2oddP p k := by ring
    _ = ((2 * k).choose k : ZMod p) ^ 3 * (inv2 ^ 6 * (1 - t ^ 2)) ^ k * H2oddP p k := by rw [hpow]

end Oeis190969Conj2
