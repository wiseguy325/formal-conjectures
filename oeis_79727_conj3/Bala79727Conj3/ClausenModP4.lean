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

public import Bala79727Conj3.BinomModP3
public import Bala79727Conj3.ClausenWronskian
public import Bala79727Conj3.InertSupercong

@[expose] public section

/-!
# Modulo $p^4$ Clausen-Legendre Bridge for OEIS A079727 `conjecture3`

For every prime $p \ge 5$ with $p \equiv 3, 5, 6 \pmod 7$ and $h_2 = (p^2 - 1)/2$, we prove
that the central-binomial cube sum equals the squared Legendre value modulo $p^4$:
$$\sum_{k=0}^{h_2} \binom{2k}{k}^3 \equiv P_{h_2}(3\sqrt{-7})^2 \pmod{p^4}.$$

The proof cancels exact powers $p^{2m}$ in $\mathbb{Z}$ from the Clausen product identity
before reducing modulo $p^4$, reducing the discrepancy between the two sums to a linear
combination of $p^2 S_0(p)$ and $p^3 T_1(p)$, both of which vanish modulo $p^4$ by
`p_sq_dvd_halfS0_of_inert` and `wronskian_identities_of_inert`.
-/

namespace Bala79727Conj3

open scoped BigOperators
open Polynomial Finset

/-- Odd inverse-square partial sum $H_m^{(2,\mathrm{odd})} = \sum_{i=0}^{m-1} (2i+1)^{-2}$
in `ZMod (p ^ 4)`. -/
noncomputable def H2odd4 (p m : ℕ) : ZMod (p ^ 4) :=
  ∑ i ∈ Finset.range m, (((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2)⁻¹

private lemma isUnit_zmod_pow4_iff (p : ℕ) [Fact p.Prime] (a : ZMod (p ^ 4)) :
    IsUnit a ↔ ZMod.castHom (dvd_pow_self p (show 4 ≠ 0 by decide)) (ZMod p) a ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have hcast : ZMod.castHom (dvd_pow_self p (show 4 ≠ 0 by decide)) (ZMod p) a = (a.val : ZMod p) := by
    have h1 : a = (a.val : ZMod (p ^ 4)) := (ZMod.natCast_zmod_val a).symm
    conv_lhs => rw [h1]
    exact map_natCast _ a.val
  rw [hcast, ne_eq, ZMod.natCast_eq_zero_iff]
  have ha_eq : a = (a.val : ZMod (p ^ 4)) := (ZMod.natCast_zmod_val a).symm
  conv_lhs => rw [ha_eq]
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro hcop hdvd
    have hcop1 : Nat.Coprime a.val p :=
      hcop.coprime_dvd_right (dvd_pow_self p (show 4 ≠ 0 by decide))
    exact hp.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))
  · intro hndvd
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 4

/-- Exact integer product identity:
$4^k (k!)^2 \binom{n}{k} \binom{n+k}{k} = \prod_{j=0}^{k-1} ((2n+1)^2 - (2j+1)^2)$. -/
private lemma choose_mul_choose_add_prod_int (n k : ℕ) :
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
private lemma odd_prod_mul_two_pow (k : ℕ) :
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
      have hpos : 0 < k.factorial * k.factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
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

/-- Exact factorization of `(m * p + r)!` into `p^m * u` with `Nat.Coprime u p` for `m < p, r < p`. -/
private lemma factorial_mul_prime_add_coprime {p m r : ℕ} (hp : p.Prime)
    (hm : m < p) (hr : r < p) :
    ∃ u : ℕ, (m * p + r).factorial = p ^ m * u ∧ Nat.Coprime u p := by
  have hfac_mp := factorial_mul_prime p m hp.pos
  have hadd := factorial_add_eq (m * p) r
  refine ⟨m.factorial * (∏ a ∈ Finset.range m, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) *
      (∏ t ∈ Finset.Icc 1 r, (m * p + t)), ?_, ?_⟩
  · rw [hadd, hfac_mp]; ring
  · have hm_cop : Nat.Coprime m.factorial p := by
      rw [Nat.Coprime]
      have hndvd : ¬ p ∣ m.factorial := by
        clear hfac_mp hadd
        induction m with
        | zero => exact hp.not_dvd_one
        | succ m' ih =>
          rw [Nat.factorial_succ]
          intro hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m') hm h1
          · exact ih (by omega) h2
      exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hprod1 : Nat.Coprime (∏ a ∈ Finset.range m, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) p := by
      refine Nat.Coprime.prod_left fun a _ => Nat.Coprime.prod_left fun t ht => ?_
      have ht1 := (Finset.mem_Icc.mp ht).1
      have ht2 := (Finset.mem_Icc.mp ht).2
      have ht_cop : Nat.Coprime t p := coprime_of_lt_prime hp ht1 (by omega)
      have hmod : (a * p + t) % p = t % p := Nat.mul_add_mod_self_right a p t
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at ht_cop
      exact ht_cop
    have hprod2 : Nat.Coprime (∏ t ∈ Finset.Icc 1 r, (m * p + t)) p := by
      refine Nat.Coprime.prod_left fun t ht => ?_
      have ht1 := (Finset.mem_Icc.mp ht).1
      have ht2 := (Finset.mem_Icc.mp ht).2
      have ht_cop : Nat.Coprime t p := coprime_of_lt_prime hp ht1 (by omega)
      have hmod : (m * p + t) % p = t % p := Nat.mul_add_mod_self_right m p t
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at ht_cop
      exact ht_cop
    exact (hm_cop.mul_left hprod1).mul_left hprod2

/-- Expansion of $\prod_{i=0}^{m-1} (p^2 - (2i+1)^2)$ in `ZMod (p ^ 4)` for $m \le (p - 1)/2$. -/
private lemma prod_p_sq_sub_odd_sq_mod_p4 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (m : ℕ) (hm : m ≤ p / 2) :
    ∏ i ∈ Finset.range m, ((p : ZMod (p ^ 4)) ^ 2 - ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) =
      (-1 : ZMod (p ^ 4)) ^ m * (∏ i ∈ Finset.range m, ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) *
        (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp4 : ((p : ZMod (p ^ 4)) ^ 2) ^ 2 = 0 := by
    rw [← pow_mul, show 2 * 2 = 4 by decide, ← Nat.cast_pow, ZMod.natCast_self]
  induction m with
  | zero => simp [H2odd4]
  | succ m ih =>
    have hm_le : m ≤ p / 2 := by omega
    have hlt : 2 * m + 1 < p := by omega
    have ha_ne : ((2 * m + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) hlt ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    have ha_u : IsUnit (((2 * m + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) := by
      rw [isUnit_zmod_pow4_iff, map_pow, map_natCast]
      exact pow_ne_zero 2 ha_ne
    have ha_inv : (((2 * m + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) *
        ((((2 * m + 1 : ℕ) : ZMod (p ^ 4)) ^ 2)⁻¹) = 1 := ZMod.mul_inv_of_unit _ ha_u
    have hH : H2odd4 p (m + 1) = H2odd4 p m + (((2 * m + 1 : ℕ) : ZMod (p ^ 4)) ^ 2)⁻¹ :=
      Finset.sum_range_succ _ m
    rw [Finset.prod_range_succ, ih hm_le, Finset.prod_range_succ,
      pow_succ (-1 : ZMod (p ^ 4)) m, hH]
    have hrearr : (-1 : ZMod (p ^ 4)) ^ m * (-1) *
        ((∏ i ∈ Finset.range m, ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) *
          ((2 * m + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) =
        -((-1 : ZMod (p ^ 4)) ^ m *
          ∏ i ∈ Finset.range m, ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) *
          ((2 * m + 1 : ℕ) : ZMod (p ^ 4)) ^ 2 := by ring
    rw [hrearr]
    generalize (-1 : ZMod (p ^ 4)) ^ m *
      (∏ i ∈ Finset.range m, ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) = P
    generalize H2odd4 p m = S
    generalize ((2 * m + 1 : ℕ) : ZMod (p ^ 4)) ^ 2 = A at ha_inv ⊢
    linear_combination -P * S * hp4 - P * (p : ZMod (p ^ 4)) ^ 2 * ha_inv

/-- **Termwise Clausen-vs-cube comparison in `ZMod (p ^ 4)` (no-carry case $0 \le r \le (p-1)/2$):**
for $k = m p + r$ with $0 \le m, r \le (p - 1)/2$ and $h_2 = (p^2 - 1)/2$:
$$\binom{h_2}{k}\binom{h_2 + k}{k} (-16)^k = \binom{2k}{k}^2 (1 - p^2 H_m^{(2,\mathrm{odd})})$$
in `ZMod (p ^ 4)`. -/
private lemma clausen_term_no_carry_mod_p4 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (m r : ℕ) (hm : m ≤ p / 2) (hr : r ≤ p / 2) :
    let h2 := (p ^ 2 - 1) / 2
    let k := m * p + r
    ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * (-16 : ZMod (p ^ 4)) ^ k =
      ((2 * k).choose k : ZMod (p ^ 4)) ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m) := by
  classical
  intro h2 k
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  have h2h2 : 2 * h2 + 1 = p ^ 2 := by
    have hpsq : p ^ 2 % 2 = 1 := by
      have : p ^ 2 = p * p := sq p
      rw [this, Nat.mul_mod, hodd]
    have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    omega
  obtain ⟨u, hfac_u, hu_cop⟩ := factorial_mul_prime_add_coprime hp (by omega : m < p) (by omega : r < p)
  -- Split Finset.range k into multiples of p (S_div) and non-multiples (S_ndiv)
  set S_div : Finset ℕ := (Finset.range m).image (fun i => i * p + p / 2)
  have hS_sub : S_div ⊆ Finset.range k := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have him : i < m := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by dsimp only [k]; nlinarith [hp.two_le])
  set S_ndiv : Finset ℕ := Finset.range k \ S_div
  have hcard_div : S_div.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have h1 : a * p = b * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1), Finset.card_range]
  have hcard_ndiv : S_ndiv.card + m = k := by
    rw [← hcard_div, Finset.card_sdiff_add_card_eq_card hS_sub, Finset.card_range]
  have hprod_split_Z : ∀ f : ℕ → ℤ,
      ∏ j ∈ Finset.range k, f j = (∏ j ∈ S_ndiv, f j) * (∏ i ∈ Finset.range m, f (i * p + p / 2)) := by
    intro f
    rw [← Finset.prod_sdiff hS_sub]
    congr 1
    rw [Finset.prod_image (fun a _ b _ hab => by
      have h1 : a * p = b * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1)]
  -- Exact Z identity for choose_mul_choose_add_prod_int after canceling p^(2*m)!
  have hcl_int :
      (4 : ℤ) ^ k * (u : ℤ) ^ 2 * ((h2.choose k * (h2 + k).choose k : ℕ) : ℤ) =
        (∏ j ∈ S_ndiv, ((p : ℤ) ^ 4 - (2 * (j : ℤ) + 1) ^ 2)) *
        (∏ i ∈ Finset.range m, ((p : ℤ) ^ 2 - (2 * (i : ℤ) + 1) ^ 2)) := by
    have hraw := choose_mul_choose_add_prod_int h2 k
    have h2h2z : (2 * (h2 : ℤ) + 1 : ℤ) = (p : ℤ) ^ 2 := by
      have := congrArg (Nat.cast : ℕ → ℤ) h2h2
      push_cast at this; exact this
    rw [h2h2z, show ((p : ℤ) ^ 2) ^ 2 = (p : ℤ) ^ 4 by ring] at hraw
    rw [hprod_split_Z] at hraw
    have hdiv_pull : ∏ i ∈ Finset.range m, ((p : ℤ) ^ 4 - (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2) =
        (p : ℤ) ^ (2 * m) * ∏ i ∈ Finset.range m, ((p : ℤ) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) := by
      have hterm : ∀ i ∈ Finset.range m,
          ((p : ℤ) ^ 4 - (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2) =
            (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) := by
        intro i _
        have hodd_eq : (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1 : ℤ) = (2 * (i : ℤ) + 1) * (p : ℤ) := by
          have h2hz : (2 * ((p / 2 : ℕ) : ℤ) + 1 : ℤ) = (p : ℤ) := by omega
          rw [Nat.cast_add, Nat.cast_mul]; linear_combination h2hz
        rw [hodd_eq]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul]
    rw [hdiv_pull, hfac_u] at hraw
    have hp2m_ne : ((p : ℤ) ^ (2 * m)) ≠ 0 :=
      pow_ne_zero (2 * m) (Int.natCast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hp2m_ne
    have hlhs : (p : ℤ) ^ (2 * m) * ((4 : ℤ) ^ k * (u : ℤ) ^ 2 * ((h2.choose k * (h2 + k).choose k : ℕ) : ℤ)) =
        (4 : ℤ) ^ k * (((p ^ m * u : ℕ) : ℤ) ^ 2) * ((h2.choose k * (h2 + k).choose k : ℕ) : ℤ) := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
    rw [hlhs, hraw]; ring
  -- Exact Z identity for odd_prod_mul_two_pow squared after canceling p^(2*m)!
  have hodd_int :
      (4 : ℤ) ^ k * (∏ j ∈ S_ndiv, (2 * (j : ℤ) + 1) ^ 2) *
        (∏ i ∈ Finset.range m, (2 * (i : ℤ) + 1) ^ 2) =
      (u : ℤ) ^ 2 * ((2 * k).choose k : ℤ) ^ 2 := by
    have hraw := congrArg (fun n : ℕ => ((n : ℤ) ^ 2)) (odd_prod_mul_two_pow k)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, mul_pow] at hraw
    rw [← Finset.prod_pow] at hraw
    have h24 : ((2 : ℤ) ^ k) ^ 2 = (4 : ℤ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h24] at hraw
    have hcast_prod : (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℤ) ^ 2) =
        ∏ j ∈ Finset.range k, (2 * (j : ℤ) + 1) ^ 2 := by
      refine Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [hcast_prod, hprod_split_Z] at hraw
    have hdiv_pull : ∏ i ∈ Finset.range m, (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2 =
        (p : ℤ) ^ (2 * m) * ∏ i ∈ Finset.range m, (2 * (i : ℤ) + 1) ^ 2 := by
      have hterm : ∀ i ∈ Finset.range m,
          (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2 = (p : ℤ) ^ 2 * (2 * (i : ℤ) + 1) ^ 2 := by
        intro i _
        have hodd_eq : (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1 : ℤ) = (2 * (i : ℤ) + 1) * (p : ℤ) := by
          have h2hz : (2 * ((p / 2 : ℕ) : ℤ) + 1 : ℤ) = (p : ℤ) := by omega
          rw [Nat.cast_add, Nat.cast_mul]; linear_combination h2hz
        rw [hodd_eq]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul]
    rw [hdiv_pull, hfac_u] at hraw
    have hp2m_ne : ((p : ℤ) ^ (2 * m)) ≠ 0 :=
      pow_ne_zero (2 * m) (Int.natCast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hp2m_ne
    have hrhs : (p : ℤ) ^ (2 * m) * ((u : ℤ) ^ 2 * ((2 * k).choose k : ℤ) ^ 2) =
        ((p ^ m * u : ℕ) : ℤ) ^ 2 * ((2 * k).choose k : ℤ) ^ 2 := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
    rw [hrhs, ← hraw]; ring
  -- Cast both identities to ZMod (p^4) and cancel the unit (u : ZMod (p^4))^2!
  have hcl_z := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hcl_int
  have hodd_z := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hodd_int
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_prod, Int.cast_sub, Int.cast_add, Int.cast_one] at hcl_z hodd_z
  have hp4_zero : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hndiv_eval :
      ∏ j ∈ S_ndiv, ((p : ZMod (p ^ 4)) ^ 4 - (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) =
      (-1 : ZMod (p ^ 4)) ^ S_ndiv.card *
        ∏ j ∈ S_ndiv, (2 * (j : ZMod (p ^ 4)) + 1) ^ 2 := by
    have hterm : ∀ j ∈ S_ndiv,
        ((p : ZMod (p ^ 4)) ^ 4 - (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) =
        (-1 : ZMod (p ^ 4)) * (2 * (j : ZMod (p ^ 4)) + 1) ^ 2 := by
      intro j _; rw [hp4_zero]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  have hdiv_eval :
      ∏ i ∈ Finset.range m, ((p : ZMod (p ^ 4)) ^ 2 - (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) =
      (-1 : ZMod (p ^ 4)) ^ m *
        (∏ i ∈ Finset.range m, (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) *
        (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m) := by
    have h1 := prod_p_sq_sub_odd_sq_mod_p4 (p := p) hp2 m hm
    have heqL : ∏ i ∈ Finset.range m, ((p : ZMod (p ^ 4)) ^ 2 - (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) =
        ∏ i ∈ Finset.range m, ((p : ZMod (p ^ 4)) ^ 2 - ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) := by
      refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    have heqR : ∏ i ∈ Finset.range m, ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2 =
        ∏ i ∈ Finset.range m, (2 * (i : ZMod (p ^ 4)) + 1) ^ 2 := by
      refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [heqL, h1, heqR]
  rw [hndiv_eval, hdiv_eval] at hcl_z
  have hneg16 : (-16 : ZMod (p ^ 4)) ^ k = (-1 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hsign : (-1 : ZMod (p ^ 4)) ^ S_ndiv.card * (-1 : ZMod (p ^ 4)) ^ m = (-1 : ZMod (p ^ 4)) ^ k := by
    rw [← pow_add, hcard_ndiv]
  have hsign2 : (-1 : ZMod (p ^ 4)) ^ k * (-1 : ZMod (p ^ 4)) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hu_unit : IsUnit ((u : ZMod (p ^ 4)) ^ 2) := by
    have hu1 : IsUnit (u : ZMod (p ^ 4)) := (ZMod.isUnit_iff_coprime u (p ^ 4)).mpr (hu_cop.pow_right 4)
    exact hu1.pow 2
  apply hu_unit.mul_left_cancel
  calc (u : ZMod (p ^ 4)) ^ 2 *
        (((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * (-16 : ZMod (p ^ 4)) ^ k)
      = (-1 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k *
        ((4 : ZMod (p ^ 4)) ^ k * (u : ZMod (p ^ 4)) ^ 2 *
          ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4))) := by rw [hneg16]; ring
    _ = (-1 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k *
        (((-1 : ZMod (p ^ 4)) ^ S_ndiv.card * ∏ j ∈ S_ndiv, (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) *
          ((-1 : ZMod (p ^ 4)) ^ m * (∏ i ∈ Finset.range m, (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) *
            (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m))) := by rw [hcl_z]
    _ = ((-1 : ZMod (p ^ 4)) ^ k * ((-1 : ZMod (p ^ 4)) ^ S_ndiv.card * (-1 : ZMod (p ^ 4)) ^ m)) *
        ((4 : ZMod (p ^ 4)) ^ k * (∏ j ∈ S_ndiv, (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) *
          (∏ i ∈ Finset.range m, (2 * (i : ZMod (p ^ 4)) + 1) ^ 2)) *
        (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m) := by ring
    _ = (u : ZMod (p ^ 4)) ^ 2 *
        (((2 * k).choose k : ZMod (p ^ 4)) ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m)) := by
        rw [hsign, hsign2, one_mul, hodd_z]; ring

/-- **Termwise Clausen-vs-cube comparison in `ZMod (p ^ 4)` (carry case $(p-1)/2 < r < p$):**
for $k = m p + r$ with $m < (p - 1)/2$ and $(p - 1)/2 < r < p$:
$$\binom{h_2}{k}\binom{h_2 + k}{k} (-16)^k = \binom{2k}{k}^2$$
in `ZMod (p ^ 4)` (zero error term!). -/
private lemma clausen_term_carry_mod_p4 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (m r : ℕ) (hm : m < p / 2) (hr1 : p / 2 < r) (hr2 : r < p) :
    let h2 := (p ^ 2 - 1) / 2
    let k := m * p + r
    ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * (-16 : ZMod (p ^ 4)) ^ k =
      ((2 * k).choose k : ZMod (p ^ 4)) ^ 2 := by
  classical
  intro h2 k
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  have h2h2 : 2 * h2 + 1 = p ^ 2 := by
    have hpsq : p ^ 2 % 2 = 1 := by
      have : p ^ 2 = p * p := sq p
      rw [this, Nat.mul_mod, hodd]
    have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    omega
  obtain ⟨u, hfac_u, hu_cop⟩ := factorial_mul_prime_add_coprime hp (by omega : m < p) hr2
  set S_div : Finset ℕ := (Finset.range (m + 1)).image (fun i => i * p + p / 2)
  have hS_sub : S_div ⊆ Finset.range k := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_range.mpr (by dsimp only [k]; nlinarith [hp.two_le])
  set S_ndiv : Finset ℕ := Finset.range k \ S_div
  have hcard_div : S_div.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have h1 : a * p = b * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1), Finset.card_range]
  have hcard_ndiv : S_ndiv.card + (m + 1) = k := by
    rw [← hcard_div, Finset.card_sdiff_add_card_eq_card hS_sub, Finset.card_range]
  have hprod_split_Z : ∀ f : ℕ → ℤ,
      ∏ j ∈ Finset.range k, f j =
        (∏ j ∈ S_ndiv, f j) * (∏ i ∈ Finset.range (m + 1), f (i * p + p / 2)) := by
    intro f
    rw [← Finset.prod_sdiff hS_sub]
    congr 1
    rw [Finset.prod_image (fun a _ b _ hab => by
      have h1 : a * p = b * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1)]
  have hcl_int :
      (4 : ℤ) ^ k * (u : ℤ) ^ 2 * ((h2.choose k * (h2 + k).choose k : ℕ) : ℤ) =
        (p : ℤ) ^ 2 * (∏ j ∈ S_ndiv, ((p : ℤ) ^ 4 - (2 * (j : ℤ) + 1) ^ 2)) *
        (∏ i ∈ Finset.range (m + 1), ((p : ℤ) ^ 2 - (2 * (i : ℤ) + 1) ^ 2)) := by
    have hraw := choose_mul_choose_add_prod_int h2 k
    have h2h2z : (2 * (h2 : ℤ) + 1 : ℤ) = (p : ℤ) ^ 2 := by
      have := congrArg (Nat.cast : ℕ → ℤ) h2h2
      push_cast at this; exact this
    rw [h2h2z, show ((p : ℤ) ^ 2) ^ 2 = (p : ℤ) ^ 4 by ring] at hraw
    rw [hprod_split_Z] at hraw
    have hdiv_pull : ∏ i ∈ Finset.range (m + 1), ((p : ℤ) ^ 4 - (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2) =
        (p : ℤ) ^ (2 * m) * (p : ℤ) ^ 2 *
          ∏ i ∈ Finset.range (m + 1), ((p : ℤ) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) := by
      have hterm : ∀ i ∈ Finset.range (m + 1),
          ((p : ℤ) ^ 4 - (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2) =
            (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - (2 * (i : ℤ) + 1) ^ 2) := by
        intro i _
        have hodd_eq : (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1 : ℤ) = (2 * (i : ℤ) + 1) * (p : ℤ) := by
          have h2hz : (2 * ((p / 2 : ℕ) : ℤ) + 1 : ℤ) = (p : ℤ) := by omega
          rw [Nat.cast_add, Nat.cast_mul]; linear_combination h2hz
        rw [hodd_eq]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    rw [hdiv_pull, hfac_u] at hraw
    have hp2m_ne : ((p : ℤ) ^ (2 * m)) ≠ 0 :=
      pow_ne_zero (2 * m) (Int.natCast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hp2m_ne
    have hlhs : (p : ℤ) ^ (2 * m) * ((4 : ℤ) ^ k * (u : ℤ) ^ 2 * ((h2.choose k * (h2 + k).choose k : ℕ) : ℤ)) =
        (4 : ℤ) ^ k * (((p ^ m * u : ℕ) : ℤ) ^ 2) * ((h2.choose k * (h2 + k).choose k : ℕ) : ℤ) := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
    rw [hlhs, hraw]; ring
  have hodd_int :
      (4 : ℤ) ^ k * (p : ℤ) ^ 2 * (∏ j ∈ S_ndiv, (2 * (j : ℤ) + 1) ^ 2) *
        (∏ i ∈ Finset.range (m + 1), (2 * (i : ℤ) + 1) ^ 2) =
      (u : ℤ) ^ 2 * ((2 * k).choose k : ℤ) ^ 2 := by
    have hraw := congrArg (fun n : ℕ => ((n : ℤ) ^ 2)) (odd_prod_mul_two_pow k)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, mul_pow] at hraw
    rw [← Finset.prod_pow] at hraw
    have h24 : ((2 : ℤ) ^ k) ^ 2 = (4 : ℤ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h24] at hraw
    have hcast_prod : (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℤ) ^ 2) =
        ∏ j ∈ Finset.range k, (2 * (j : ℤ) + 1) ^ 2 := by
      refine Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [hcast_prod, hprod_split_Z] at hraw
    have hdiv_pull : ∏ i ∈ Finset.range (m + 1), (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2 =
        (p : ℤ) ^ (2 * m) * (p : ℤ) ^ 2 *
          ∏ i ∈ Finset.range (m + 1), (2 * (i : ℤ) + 1) ^ 2 := by
      have hterm : ∀ i ∈ Finset.range (m + 1),
          (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1) ^ 2 = (p : ℤ) ^ 2 * (2 * (i : ℤ) + 1) ^ 2 := by
        intro i _
        have hodd_eq : (2 * ((i * p + p / 2 : ℕ) : ℤ) + 1 : ℤ) = (2 * (i : ℤ) + 1) * (p : ℤ) := by
          have h2hz : (2 * ((p / 2 : ℕ) : ℤ) + 1 : ℤ) = (p : ℤ) := by omega
          rw [Nat.cast_add, Nat.cast_mul]; linear_combination h2hz
        rw [hodd_eq]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    rw [hdiv_pull, hfac_u] at hraw
    have hp2m_ne : ((p : ℤ) ^ (2 * m)) ≠ 0 :=
      pow_ne_zero (2 * m) (Int.natCast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hp2m_ne
    have hrhs : (p : ℤ) ^ (2 * m) * ((u : ℤ) ^ 2 * ((2 * k).choose k : ℤ) ^ 2) =
        ((p ^ m * u : ℕ) : ℤ) ^ 2 * ((2 * k).choose k : ℤ) ^ 2 := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
    rw [hrhs, ← hraw]; ring
  have hcl_z := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hcl_int
  have hodd_z := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hodd_int
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_prod, Int.cast_sub, Int.cast_add, Int.cast_one] at hcl_z hodd_z
  have hp4_zero : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hndiv_eval :
      ∏ j ∈ S_ndiv, ((p : ZMod (p ^ 4)) ^ 4 - (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) =
      (-1 : ZMod (p ^ 4)) ^ S_ndiv.card *
        ∏ j ∈ S_ndiv, (2 * (j : ZMod (p ^ 4)) + 1) ^ 2 := by
    have hterm : ∀ j ∈ S_ndiv,
        ((p : ZMod (p ^ 4)) ^ 4 - (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) =
        (-1 : ZMod (p ^ 4)) * (2 * (j : ZMod (p ^ 4)) + 1) ^ 2 := by
      intro j _; rw [hp4_zero]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  have hdiv_eval :
      ∏ i ∈ Finset.range (m + 1), ((p : ZMod (p ^ 4)) ^ 2 - (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) =
      (-1 : ZMod (p ^ 4)) ^ (m + 1) *
        (∏ i ∈ Finset.range (m + 1), (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) *
        (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p (m + 1)) := by
    have h1 := prod_p_sq_sub_odd_sq_mod_p4 (p := p) hp2 (m + 1) (by omega)
    have heqL : ∏ i ∈ Finset.range (m + 1), ((p : ZMod (p ^ 4)) ^ 2 - (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) =
        ∏ i ∈ Finset.range (m + 1), ((p : ZMod (p ^ 4)) ^ 2 - ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2) := by
      refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    have heqR : ∏ i ∈ Finset.range (m + 1), ((2 * i + 1 : ℕ) : ZMod (p ^ 4)) ^ 2 =
        ∏ i ∈ Finset.range (m + 1), (2 * (i : ZMod (p ^ 4)) + 1) ^ 2 := by
      refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [heqL, h1, heqR]
  rw [hndiv_eval, hdiv_eval] at hcl_z
  have hneg16 : (-16 : ZMod (p ^ 4)) ^ k = (-1 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hsign : (-1 : ZMod (p ^ 4)) ^ S_ndiv.card * (-1 : ZMod (p ^ 4)) ^ (m + 1) = (-1 : ZMod (p ^ 4)) ^ k := by
    rw [← pow_add, hcard_ndiv]
  have hsign2 : (-1 : ZMod (p ^ 4)) ^ k * (-1 : ZMod (p ^ 4)) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hp2_kill : (p : ZMod (p ^ 4)) ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p (m + 1)) =
      (p : ZMod (p ^ 4)) ^ 2 := by
    linear_combination -H2odd4 p (m + 1) * hp4_zero
  have hu_unit : IsUnit ((u : ZMod (p ^ 4)) ^ 2) := by
    have hu1 : IsUnit (u : ZMod (p ^ 4)) := (ZMod.isUnit_iff_coprime u (p ^ 4)).mpr (hu_cop.pow_right 4)
    exact hu1.pow 2
  apply hu_unit.mul_left_cancel
  calc (u : ZMod (p ^ 4)) ^ 2 *
        (((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * (-16 : ZMod (p ^ 4)) ^ k)
      = (-1 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k *
        ((4 : ZMod (p ^ 4)) ^ k * (u : ZMod (p ^ 4)) ^ 2 *
          ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4))) := by rw [hneg16]; ring
    _ = (-1 : ZMod (p ^ 4)) ^ k * (4 : ZMod (p ^ 4)) ^ k *
        ((p : ZMod (p ^ 4)) ^ 2 *
          ((-1 : ZMod (p ^ 4)) ^ S_ndiv.card * ∏ j ∈ S_ndiv, (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) *
          ((-1 : ZMod (p ^ 4)) ^ (m + 1) * (∏ i ∈ Finset.range (m + 1), (2 * (i : ZMod (p ^ 4)) + 1) ^ 2) *
            (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p (m + 1)))) := by rw [hcl_z]
    _ = ((-1 : ZMod (p ^ 4)) ^ k * ((-1 : ZMod (p ^ 4)) ^ S_ndiv.card * (-1 : ZMod (p ^ 4)) ^ (m + 1))) *
        ((4 : ZMod (p ^ 4)) ^ k * ((p : ZMod (p ^ 4)) ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p (m + 1))) *
          (∏ j ∈ S_ndiv, (2 * (j : ZMod (p ^ 4)) + 1) ^ 2) *
          (∏ i ∈ Finset.range (m + 1), (2 * (i : ZMod (p ^ 4)) + 1) ^ 2)) := by ring
    _ = (u : ZMod (p ^ 4)) ^ 2 * ((2 * k).choose k : ZMod (p ^ 4)) ^ 2 := by
        rw [hsign, hsign2, one_mul, hp2_kill, hodd_z]

private lemma p2_mul_eq_of_cast_p2 {p : ℕ} [NeZero (p ^ 4)] {x y : ZMod (p ^ 4)}
    (h : ZMod.castHom (pow_dvd_pow p (show 2 ≤ 4 by decide)) (ZMod (p ^ 2)) x =
      ZMod.castHom (pow_dvd_pow p (show 2 ≤ 4 by decide)) (ZMod (p ^ 2)) y) :
    (p : ZMod (p ^ 4)) ^ 2 * x = (p : ZMod (p ^ 4)) ^ 2 * y := by
  have hsub : ZMod.castHom (pow_dvd_pow p (show 2 ≤ 4 by decide)) (ZMod (p ^ 2)) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  have hval : ((x - y).val : ZMod (p ^ 2)) = 0 := by
    have h1 : x - y = ((x - y).val : ZMod (p ^ 4)) := (ZMod.natCast_zmod_val _).symm
    rw [h1, map_natCast] at hsub
    exact hsub
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (x - y).val (p ^ 2)).mp hval
  have hxy : x - y = (p : ZMod (p ^ 4)) ^ 2 * (c : ZMod (p ^ 4)) := by
    have h1 : x - y = ((x - y).val : ZMod (p ^ 4)) := (ZMod.natCast_zmod_val _).symm
    rw [h1, hc, Nat.cast_mul, Nat.cast_pow]
  have h0 : (p : ZMod (p ^ 4)) ^ 2 * (x - y) = 0 := by
    rw [hxy, ← mul_assoc, ← pow_add, show 2 + 2 = 4 by decide, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact sub_eq_zero.mp (by linear_combination h0)

/-- **Step B (Modulo $p^4$ Clausen-Legendre Bridge):**
For every prime $p \ge 5$ with $p \equiv 3, 5, 6 \pmod 7$ and $h_2 = (p^2 - 1)/2$,
$$\sum_{k=0}^{h_2} \binom{2k}{k}^3 = P_{h_2}(3\sqrt{-7})^2$$
inside `QuadNeg7 (ZMod (p ^ 4))`. -/
theorem balaA_half_sq_eq_legendre_sq_mod_p4 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    let h2 := (p ^ 2 - 1) / 2
    let inv2 : ZMod (p ^ 4) := (2 : ZMod (p ^ 4))⁻¹
    let inv2Q : QuadNeg7 (ZMod (p ^ 4)) := QuadNeg7.toQuad (ZMod (p ^ 4)) inv2
    let tB : QuadNeg7 (ZMod (p ^ 4)) := ⟨0, 3⟩
    QuadNeg7.toQuad (ZMod (p ^ 4)) (balaA h2 : ZMod (p ^ 4)) =
      (inv2Q ^ h2 * (intLegendre h2).eval₂ (Int.castRingHom (QuadNeg7 (ZMod (p ^ 4)))) tB) ^ 2 := by
  intro h2 inv2 inv2Q tB
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hp7ne : p ≠ 7 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set h := (p - 1) / 2
  have h_eq : p / 2 = h := by omega
  have h2h : 2 * h + 1 = p := by omega
  have hh2_eq : h2 = h * p + h := by
    have hpsq : p ^ 2 = 2 * (h * p + h) + 1 := by
      calc p ^ 2 = p * p := sq p
        _ = (2 * h + 1) * (2 * h + 1) := by rw [← h2h]
        _ = 2 * (h * (2 * h + 1) + h) + 1 := by ring
        _ = 2 * (h * p + h) + 1 := by rw [h2h]
    dsimp only [h2]; omega
  -- 1. Evaluate RHS via clausen_legendre_int h2!
  have h2inv : (2 : ZMod (p ^ 4)) * inv2 = 1 := by
    simpa using mul_inv_natCast_zmod_pow (p := p) (k := 4) (t := 2) hp (by omega) (by omega)
  have h4inv : (4 : ZMod (p ^ 4)) * inv2 ^ 2 = 1 := by
    calc (4 : ZMod (p ^ 4)) * inv2 ^ 2 = ((2 : ZMod (p ^ 4)) * inv2) ^ 2 := by ring
      _ = 1 := by rw [h2inv, one_pow]
  have hRHS :
      (inv2Q ^ h2 * (intLegendre h2).eval₂ (Int.castRingHom (QuadNeg7 (ZMod (p ^ 4)))) tB) ^ 2 =
      QuadNeg7.toQuad (ZMod (p ^ 4))
        (∑ k ∈ Finset.range (h2 + 1),
          ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) *
            (-16 : ZMod (p ^ 4)) ^ k) := by
    rw [mul_pow, ← eval₂_pow, clausen_legendre_int h2, eval₂_finsetSum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkh : k ≤ h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htB_sq : tB ^ 2 - 1 = QuadNeg7.toQuad (ZMod (p ^ 4)) (-64) := by
      ext
      · simp [sq, tB]; ring
      · simp [sq, tB]
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, htB_sq]
    have htoQ_pow : (inv2Q ^ h2) ^ 2 = QuadNeg7.toQuad (ZMod (p ^ 4)) ((inv2 ^ 2) ^ h2) := by
      dsimp only [inv2Q]; rw [← map_pow, ← map_pow, ← pow_mul, mul_comm h2 2, pow_mul]
    have h4Q : (4 : QuadNeg7 (ZMod (p ^ 4))) ^ (h2 - k) =
        QuadNeg7.toQuad (ZMod (p ^ 4)) ((4 : ZMod (p ^ 4)) ^ (h2 - k)) := by
      rw [map_pow, map_ofNat]
    have hnatQ : ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : QuadNeg7 (ZMod (p ^ 4))) =
        QuadNeg7.toQuad (ZMod (p ^ 4)) ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) := by
      rw [map_natCast]
    rw [htoQ_pow, h4Q, hnatQ, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have hpow_id : (inv2 ^ 2) ^ h2 * (4 : ZMod (p ^ 4)) ^ (h2 - k) * (-64 : ZMod (p ^ 4)) ^ k =
        (-16 : ZMod (p ^ 4)) ^ k := by
      have hsplit : (inv2 ^ 2) ^ h2 = (inv2 ^ 2) ^ (h2 - k) * (inv2 ^ 2) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkh]
      rw [hsplit]
      have h16 : inv2 ^ 2 * (-64 : ZMod (p ^ 4)) = -16 := by
        linear_combination -16 * h4inv
      calc (inv2 ^ 2) ^ (h2 - k) * (inv2 ^ 2) ^ k * (4 : ZMod (p ^ 4)) ^ (h2 - k) * (-64 : ZMod (p ^ 4)) ^ k
          = ((4 : ZMod (p ^ 4)) * inv2 ^ 2) ^ (h2 - k) * (inv2 ^ 2 * (-64 : ZMod (p ^ 4))) ^ k := by
              rw [mul_pow, mul_pow]; ring
        _ = (-16 : ZMod (p ^ 4)) ^ k := by rw [h4inv, one_pow, one_mul, h16]
    calc (inv2 ^ 2) ^ h2 *
          (((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) *
            (4 : ZMod (p ^ 4)) ^ (h2 - k) * (-64 : ZMod (p ^ 4)) ^ k)
        = ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) *
          ((inv2 ^ 2) ^ h2 * (4 : ZMod (p ^ 4)) ^ (h2 - k) * (-64 : ZMod (p ^ 4)) ^ k) := by ring
      _ = ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) *
          (-16 : ZMod (p ^ 4)) ^ k := by rw [hpow_id]
  rw [hRHS]
  congr 1
  -- 2. Show balaA h2 = ∑ k ∈ range (h2+1), C(h2,k)*C(h2+k,k)*C(2k,k)*(-16)^k in ZMod (p^4)!
  unfold balaA
  rw [Nat.cast_sum]
  -- Check difference is 0 in ZMod (p^4)!
  symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  -- Split Finset.range (h2 + 1) into no-carry pairs (m ≤ h, r ≤ h) and carry pairs (m < h, h < r < p)!
  have hterm_diff : ∀ k ∈ Finset.range (h2 + 1),
      ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) * (-16 : ZMod (p ^ 4)) ^ k -
        ((2 * k).choose k : ZMod (p ^ 4)) ^ 3 =
      if k % p ≤ h then
        -((p : ZMod (p ^ 4)) ^ 2 * H2odd4 p (k / p) * ((2 * k).choose k : ZMod (p ^ 4)) ^ 3)
      else 0 := by
    intro k hk
    have hkle : k ≤ h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set m := k / p
    set r := k % p
    have hkr : r < p := Nat.mod_lt k hp.pos
    have hkmr : k = m * p + r := by
      have := Nat.div_add_mod k p
      dsimp only [m, r]
      rw [mul_comm]
      exact this.symm
    have hm_le : m ≤ h := by
      have : m * p ≤ h * p + h := by nlinarith
      nlinarith
    by_cases hrh : r ≤ h
    · rw [if_pos hrh]
      have hc := clausen_term_no_carry_mod_p4 (p := p) hp2 m r (by omega) (by omega)
      dsimp only at hc
      rw [← hkmr] at hc
      have hcast_mul : ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) =
          ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * ((2 * k).choose k : ZMod (p ^ 4)) := by
        rw [Nat.cast_mul]
      rw [hcast_mul]
      calc ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * ((2 * k).choose k : ZMod (p ^ 4)) *
            (-16 : ZMod (p ^ 4)) ^ k - ((2 * k).choose k : ZMod (p ^ 4)) ^ 3
          = (((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * (-16 : ZMod (p ^ 4)) ^ k) *
            ((2 * k).choose k : ZMod (p ^ 4)) - ((2 * k).choose k : ZMod (p ^ 4)) ^ 3 := by ring
        _ = (((2 * k).choose k : ZMod (p ^ 4)) ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m)) *
            ((2 * k).choose k : ZMod (p ^ 4)) - ((2 * k).choose k : ZMod (p ^ 4)) ^ 3 := by rw [hc]
        _ = -((p : ZMod (p ^ 4)) ^ 2 * H2odd4 p m * ((2 * k).choose k : ZMod (p ^ 4)) ^ 3) := by ring
    · rw [if_neg hrh]
      have hm_lt : m < h := by
        by_contra hge
        have hmeq : m = h := by omega
        have : h * p + r ≤ h * p + h := by rw [← hh2_eq, ← hmeq, ← hkmr]; exact hkle
        omega
      have hc := clausen_term_carry_mod_p4 (p := p) hp2 m r (by omega) (by omega) hkr
      dsimp only at hc
      rw [← hkmr] at hc
      have hcast_mul : ((h2.choose k * (h2 + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 4)) =
          ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * ((2 * k).choose k : ZMod (p ^ 4)) := by
        rw [Nat.cast_mul]
      rw [hcast_mul]
      calc ((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * ((2 * k).choose k : ZMod (p ^ 4)) *
            (-16 : ZMod (p ^ 4)) ^ k - ((2 * k).choose k : ZMod (p ^ 4)) ^ 3
          = (((h2.choose k * (h2 + k).choose k : ℕ) : ZMod (p ^ 4)) * (-16 : ZMod (p ^ 4)) ^ k) *
            ((2 * k).choose k : ZMod (p ^ 4)) - ((2 * k).choose k : ZMod (p ^ 4)) ^ 3 := by ring
        _ = ((2 * k).choose k : ZMod (p ^ 4)) ^ 2 * ((2 * k).choose k : ZMod (p ^ 4)) -
            ((2 * k).choose k : ZMod (p ^ 4)) ^ 3 := by rw [hc]
        _ = 0 := by ring
  simp only [Nat.cast_pow]
  rw [Finset.sum_congr rfl hterm_diff]
  -- Biject the non-zero indices {k ≤ h2 | k % p ≤ h} with (range (h + 1)) ×ˢ (range (h + 1))!
  have hbij :
      ∑ k ∈ Finset.range (h2 + 1),
        (if k % p ≤ h then -((p : ZMod (p ^ 4)) ^ 2 * H2odd4 p (k / p) * ((2 * k).choose k : ZMod (p ^ 4)) ^ 3) else 0) =
      -((p : ZMod (p ^ 4)) ^ 2 *
        ∑ m ∈ Finset.range (h + 1), H2odd4 p m *
          ∑ r ∈ Finset.range (h + 1), ((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 4)) ^ 3) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (h2 + 1)).filter (fun k => k % p ≤ h) =
        ((Finset.range (h + 1)) ×ˢ (Finset.range (h + 1))).image (fun mr => mr.1 * p + mr.2) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hk, hmod⟩
        refine ⟨k / p, k % p, ⟨?_, ?_⟩, ?_⟩
        · have hdm := Nat.div_add_mod k p
          by_contra hge
          have h1 : (h + 1) * p ≤ (k / p) * p := Nat.mul_le_mul_right p (by omega)
          have h2' : (k / p) * p ≤ k := by rw [mul_comm]; omega
          have h3 : h * p + h < (h + 1) * p := by rw [add_mul, one_mul]; omega
          omega
        · omega
        · rw [mul_comm]; exact Nat.div_add_mod k p
      · rintro ⟨m, r, ⟨hm, hr⟩, rfl⟩
        have hlt_r : r < p := by omega
        refine ⟨?_, ?_⟩
        · nlinarith
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_r]; omega
    rw [hfilt, Finset.sum_image]
    · rw [Finset.sum_product]
      simp only [Finset.sum_neg_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrh : r < p := by have := Finset.mem_range.mp hr; omega
      have hdiv : (m * p + r) / p = m := by
        rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hrh, add_zero]
      rw [hdiv]
    · intro x hx y hy hxy
      have hx2 : x.2 < p := by have := (Finset.mem_product.mp hx).2; have := Finset.mem_range.mp this; omega
      have hy2 : y.2 < p := by have := (Finset.mem_product.mp hy).2; have := Finset.mem_range.mp this; omega
      have hdiv : x.1 = y.1 := by
        have h1 := congrArg (· / p) hxy
        simp only [mul_comm _ p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hx2, Nat.div_eq_of_lt hy2, add_zero] at h1
        exact h1
      have hmod : x.2 = y.2 := by
        have h1 := congrArg (· % p) hxy
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] at h1
        exact h1
      exact Prod.ext hdiv hmod
  rw [hbij, neg_eq_zero]
  -- Now show p^2 * (inner sum) = 0 in ZMod (p^4) by showing inner sum = 0 in ZMod (p^2)!
  rw [← mul_zero ((p : ZMod (p ^ 4)) ^ 2)]
  apply p2_mul_eq_of_cast_p2
  rw [map_zero, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_mul, map_sum]
  -- Show ∑ r ∈ range (h+1), C(2*(m*p+r), m*p+r)^3 = 0 in ZMod (p^2)!
  suffices hinner : ∑ r ∈ Finset.range (h + 1),
      (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 4 by decide)) (ZMod (p ^ 2)))
        (((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 4)) ^ 3) = 0 by
    rw [hinner, mul_zero]
  have hS0_dvd : p ^ 2 ∣ halfS0 p := p_sq_dvd_halfS0_of_inert hp hp5 hp7
  have hS0_p : (halfS0 p : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hS0_dvd)
  have hleg : (-7 : ZMod p) ^ ((p - 1) / 2) = -1 := neg7_pow_half_eq_neg_one hp hp5 hp7
  have ⟨_, hT1_zero, _⟩ := wronskian_identities_of_inert hp5 hp7ne hleg hS0_p
  -- Use centralBinom_cube_mod_p3 projected from ZMod (p^3) to ZMod (p^2)!
  have hterm_p2 : ∀ r ∈ Finset.range (h + 1),
      (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 4 by decide)) (ZMod (p ^ 2)))
        (((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 4)) ^ 3) =
      ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 * ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 +
      6 * (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 *
        (((2 * r).choose r : ZMod (p ^ 2)) ^ 3 * (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)) := by
    intro r hr
    have hrh : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hc3 := centralBinom_cube_mod_p3 hp hp5 hmh hrh
    have hproj := congrArg (ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2))) hc3
    simp only [map_pow, map_natCast, map_mul, map_add, map_sub, map_one, map_ofNat] at hproj
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hharm_cast : ∀ n ≤ 2 * h,
        ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) (harm1 (p ^ 3) n) =
        harm1 (p ^ 2) n := by
      intro n hn
      unfold harm1
      rw [map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 := (Finset.mem_Icc.mp ht).1
      have ht2 := (Finset.mem_Icc.mp ht).2
      exact castHom_inv_nat hp (show 2 ≤ 3 by decide) ht1 (by omega)
    rw [hharm_cast (2 * r) (by omega), hharm_cast r (by omega), hp2z] at hproj
    rw [map_pow, map_natCast, hproj]
    ring
  rw [Finset.sum_congr rfl hterm_p2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS0_p2 : ∑ r ∈ Finset.range (h + 1), ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 = 0 := by
    have h1 : (halfS0 p : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hS0_dvd
    simpa [halfS0, h] using h1
  have hT1_p2 : (p : ZMod (p ^ 2)) *
      ∑ r ∈ Finset.range (h + 1), ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
        (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r) = 0 := by
    have hcast_T1 : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (∑ r ∈ Finset.range (h + 1), ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
          (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)) = halfT1 p := by
      unfold halfT1
      rw [map_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrh : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [map_mul, map_pow, map_natCast, map_sub]
      have hhc : ∀ n ≤ 2 * h,
          ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p) (harm1 (p ^ 2) n) =
          harm1 p n := by
        intro n hn
        unfold harm1
        rw [map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht1 := (Finset.mem_Icc.mp ht).1
        have ht2 := (Finset.mem_Icc.mp ht).2
        have hu : IsUnit (t : ZMod (p ^ 2)) := isUnit_natCast_zmod_pow hp ht1 (by omega)
        have h1 := congrArg (ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p))
          (ZMod.mul_inv_of_unit _ hu)
        rw [map_mul, map_natCast, map_one] at h1
        have htne : (t : ZMod p) ≠ 0 := by
          intro h0
          exact Nat.not_dvd_of_pos_of_lt ht1 (by omega) ((ZMod.natCast_eq_zero_iff t p).mp h0)
        exact mul_left_cancel₀ htne (by rw [h1, mul_inv_cancel₀ htne])
      rw [hhc (2 * r) (by omega), hhc r (by omega)]
    rw [hT1_zero] at hcast_T1
    set S := ∑ r ∈ Finset.range (h + 1), ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
        (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)
    have hval : (S.val : ZMod p) = 0 := by
      have h1 : S = (S.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val S).symm
      rw [h1, map_natCast] at hcast_T1
      exact hcast_T1
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff S.val p).mp hval
    have hS : S = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
      have h1 : S = (S.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val S).symm
      rw [h1, hc, Nat.cast_mul]
    rw [hS, ← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rw [hS0_p2, mul_zero, zero_add]
  calc 6 * (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 *
        ∑ r ∈ Finset.range (h + 1), ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
          (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)
      = 6 * (m : ZMod (p ^ 2)) * ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 *
        ((p : ZMod (p ^ 2)) * ∑ r ∈ Finset.range (h + 1), ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
          (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)) := by ring
    _ = 0 := by rw [hT1_p2, mul_zero]

end Bala79727Conj3
