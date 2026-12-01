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

public import Oeis179524Split.FormalGroupClimax

/-!
# Entry Points for OEIS A179524 Conjecture 1 and Conjecture 2

Connects the mod-20 prime congruence hypotheses to `conjecture1_zmod_sq` and `conjecture2_zmod_sq`
via quadratic reciprocity, and translates the `ZMod (p ^ 2)` identities back to `Int.ModEq`.
-/

@[expose] public section

namespace Oeis179524Split

open Finset

private lemma prime_mod20_cases_1_9 {p : ℕ}
    (h_mod : (p : ℤ) ≡ 1 [ZMOD 20] ∨ (p : ℤ) ≡ 9 [ZMOD 20]) :
    p ≠ 2 ∧ p ≠ 5 ∧ p % 4 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4) := by
  have hm : p % 20 = 1 ∨ p % 20 = 9 := by
    rcases h_mod with h1 | h9
    · left
      have h : ((p % 20 : ℕ) : ℤ) = (1 : ℤ) % 20 := by
        rw [Int.natCast_emod]; exact h1
      omega
    · right
      have h : ((p % 20 : ℕ) : ℤ) = (9 : ℤ) % 20 := by
        rw [Int.natCast_emod]; exact h9
      omega
  rcases hm with h1 | h9 <;> omega

private lemma prime_mod20_cases_3_7 {p : ℕ}
    (h_mod : (p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20]) :
    p ≠ 2 ∧ p ≠ 5 ∧ p % 4 = 3 ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  have hm : p % 20 = 3 ∨ p % 20 = 7 := by
    rcases h_mod with h3 | h7
    · left
      have h : ((p % 20 : ℕ) : ℤ) = (3 : ℤ) % 20 := by
        rw [Int.natCast_emod]; exact h3
      omega
    · right
      have h : ((p % 20 : ℕ) : ℤ) = (7 : ℤ) % 20 := by
        rw [Int.natCast_emod]; exact h7
      omega
  rcases hm with h3 | h7 <;> omega

private lemma zmod5_four_ne : (((4 : ℕ) : ℤ) : ZMod 5) ≠ 0 := by decide

private lemma zmod5_four_sq : IsSquare ((((4 : ℕ) : ℤ) : ZMod 5)) := ⟨2, by decide⟩

private lemma zmod5_two_nsq : ¬IsSquare ((((2 : ℕ) : ℤ) : ZMod 5)) := by
  rintro ⟨r, hr⟩
  have h : ∀ x : ZMod 5, (((2 : ℕ) : ℤ) : ZMod 5) ≠ x * x := by decide
  exact h r hr

private lemma zmod5_three_nsq : ¬IsSquare ((((3 : ℕ) : ℤ) : ZMod 5)) := by
  rintro ⟨r, hr⟩
  have h : ∀ x : ZMod 5, (((3 : ℕ) : ℤ) : ZMod 5) ≠ x * x := by decide
  exact h r hr

private lemma legendreSym_five_of_mod5_1_4 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) : legendreSym p 5 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2,
    legendreSym.mod 5 (p : ℤ), ← Int.natCast_emod]
  rcases h5 with h1 | h4
  · rw [h1]; simp
  · rw [h4]
    exact (legendreSym.eq_one_iff 5 zmod5_four_ne).mpr zmod5_four_sq

private lemma legendreSym_five_of_mod5_2_3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h5 : p % 5 = 2 ∨ p % 5 = 3) : legendreSym p 5 = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2,
    legendreSym.mod 5 (p : ℤ), ← Int.natCast_emod]
  rcases h5 with h2 | h3
  · rw [h2]
    exact (legendreSym.eq_neg_one_iff 5).mpr zmod5_two_nsq
  · rw [h3]
    exact (legendreSym.eq_neg_one_iff 5).mpr zmod5_three_nsq

private lemma pow_half_eq_one_of_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a r : ZMod p} (ha : a ≠ 0) (hr : r ^ 2 = a) : a ^ (p / 2) = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hr_ne : r ≠ 0 := fun h0 => ha (by rw [← hr, h0, zero_pow (by norm_num)])
  rw [← hr, ← pow_mul, show 2 * (p / 2) = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hr_ne

/-- Main theorem for **OEIS A179524 Conjecture 1** ($p \equiv 1, 9 \pmod{20}$, $p = x^2 + 5 y^2$). -/
theorem conjecture1_main (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 1 [ZMOD 20] ∨ (p : ℤ) ≡ 9 [ZMOD 20])
    (x y : ℤ) (h_sq : (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    ∑ k ∈ Finset.range p, a179524 k ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp2, hp5, hp4, h5⟩ := prime_mod20_cases_1_9 h_mod
  have hi : ∃ r : ZMod p, r ^ 2 = -1 := by
    obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    exact ⟨r, by rw [sq, ← hr]⟩
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0; exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp (by rw [Nat.cast_ofNat]; exact h0)))
  have hleg5 : legendreSym p 5 = 1 := legendreSym_five_of_mod5_1_4 hp2 h5
  have hs5 : ∃ r : ZMod p, r ^ 2 = 5 := by
    obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p (by rw [Int.cast_ofNat]; exact h5ne)).mp hleg5
    exact ⟨r, by rw [sq, ← hr, Int.cast_ofNat]⟩
  have hleg : (-5 : ZMod p) ^ (p / 2) = 1 := by
    obtain ⟨ri, hri⟩ := hi
    obtain ⟨r5, hr5⟩ := hs5
    exact pow_half_eq_one_of_sq hp2 (neg_ne_zero.mpr h5ne)
      (r := ri * r5) (by rw [mul_pow, hri, hr5]; ring)
  have hz := conjecture1_zmod_sq hp2 hp5 hp4 hs5 hi hleg x y h_sq
  rw [show ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_eq_intCast_iff]
  push_cast at hz ⊢
  exact hz

/-- Main theorem for **OEIS A179524 Conjecture 2** ($p \equiv 3, 7 \pmod{20}$, $2p = x^2 + 5 y^2$). -/
theorem conjecture2_main (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20])
    (x y : ℤ) (h_sq : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    ∑ k ∈ Finset.range p, a179524 k ≡ 2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp2, hp5, hp4, h5⟩ := prime_mod20_cases_3_7 h_mod
  have hnsq : ∀ r : ZMod p, r ^ 2 ≠ -1 := fun r hr =>
    ZMod.mod_four_ne_three_of_sq_eq_neg_one hr hp4
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0; exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp (by rw [Nat.cast_ofNat]; exact h0)))
  have hleg5 : legendreSym p 5 = -1 := legendreSym_five_of_mod5_2_3 hp2 h5
  have hleg_neg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.eq_neg_one_iff p]
    rintro ⟨r, hr⟩
    exact hnsq r (by rw [sq, ← hr, Int.cast_neg, Int.cast_one])
  have hleg_neg5 : legendreSym p (-5) = 1 := by
    rw [show (-5 : ℤ) = (-1) * 5 by norm_num, legendreSym.mul, hleg_neg1, hleg5]
    norm_num
  have his5 : ∃ r : ZMod p, r ^ 2 = -5 := by
    obtain ⟨r, hr⟩ :=
      (legendreSym.eq_one_iff p (by rw [Int.cast_neg, Int.cast_ofNat]; exact neg_ne_zero.mpr h5ne)).mp hleg_neg5
    exact ⟨r, by rw [sq, ← hr, Int.cast_neg, Int.cast_ofNat]⟩
  have hleg : (-5 : ZMod p) ^ (p / 2) = 1 := by
    obtain ⟨r, hr⟩ := his5
    exact pow_half_eq_one_of_sq hp2 (neg_ne_zero.mpr h5ne) hr
  have hz := conjecture2_zmod_sq hp2 hp5 hp4 his5 hnsq hleg x y h_sq
  rw [show ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_eq_intCast_iff]
  push_cast at hz ⊢
  exact hz

end Oeis179524Split
