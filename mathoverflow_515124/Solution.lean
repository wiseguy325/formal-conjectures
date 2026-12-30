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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathoverflow515124

/-- The argument of the logarithm in the exponent of $p$, for the three constructions
indexed by $0$, $1$ and $2$. -/
noncomputable def arg (i : Fin 3) (n p : ℕ) : ℝ :=
  if i = 0 then (n : ℝ) / ((p : ℝ) ^ (1 / (p : ℝ)) - 1)
  else if i = 1 then (n : ℝ) / ((p : ℝ) ^ (1 / ((p : ℝ) - 1)) - 1)
  else (n : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (1 / (p : ℝ)) - 1))

/-- The product over primes $p\le n$ of $p^{\lfloor\log_p(\operatorname{arg})\rfloor-1}$,
computed in $\mathbb{Q}$ so that the integer exponents are used without truncation. -/
noncomputable def Phi (i : Fin 3) (n : ℕ) : ℚ :=
  ∏ p ∈ Nat.primesLE n, (p : ℚ) ^ (⌊Real.logb (p : ℝ) (arg i n p)⌋ - 1 : ℤ)

/-- The rational number $q$ is a highly abundant positive integer. -/
def IsHighlyAbundant (q : ℚ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ (N : ℚ) = q ∧
    ∀ m : ℕ, 0 < m → m < N →
      ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 N

section Proof

private def prodPow (L : List (ℕ × ℕ)) : ℕ :=
  match L with
  | [] => 1
  | (p, e) :: t => p ^ e * prodPow t

private def prodSig (L : List (ℕ × ℕ)) : ℕ :=
  match L with
  | [] => 1
  | (p, e) :: t => ((p ^ (e + 1) - 1) / (p - 1)) * prodSig t

private lemma geom_sum_nat_mul (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    (∑ j ∈ Finset.range k, p ^ j) * (p - 1) = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have h2 : p ^ k * (p - 1) + p ^ k = p ^ k * p := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp)]
    omega

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have h := geom_sum_nat_mul p hp.one_le (e + 1)
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact (Nat.eq_div_of_mul_eq_left hpos.ne' h)

private lemma coprime_prime_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → q ∉ L.map Prod.fst →
      Nat.Coprime q (prodPow L)
  | [], _, _ => Nat.coprime_one_right q
  | (p, e) :: t, hP, hqni => by
    simp only [List.map_cons, List.mem_cons, not_or] at hqni
    have hp : p.Prime := hP (p, e) (List.mem_cons_self ..)
    have hqp : Nat.Coprime q p :=
      (hq.coprime_iff_not_dvd).2 fun h => hqni.1 ((hp.dvd_iff_eq hq.ne_one).1 h).symm
    exact (hqp.pow_right e).mul_right
      (coprime_prime_prodPow hq (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hqni.2)

private lemma sigma_one_prodPow :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → (L.map Prod.fst).Nodup →
      ArithmeticFunction.sigma 1 (prodPow L) = prodSig L
  | [], _, _ => by
    simp [prodPow, prodSig, ArithmeticFunction.isMultiplicative_sigma.map_one]
  | (p, e) :: t, hP, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp : p.Prime := hP (p, e) (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x.1.Prime := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (prodPow t) :=
      (coprime_prime_prodPow hp ht hnd.1).pow_left e
    rw [prodPow, prodSig,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime_pow hp e, sigma_one_prodPow ht hnd.2]

private lemma prodPow_pos :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → 0 < prodPow L
  | [], _ => Nat.one_pos
  | (p, e) :: _t, hP =>
    Nat.mul_pos (pow_pos (hP (p, e) (List.mem_cons_self ..)).pos e)
      (prodPow_pos fun x hx => hP x (List.mem_cons_of_mem _ hx))

private lemma finset_prod_zpow_eq_prodPow (f : ℕ → ℤ) :
    ∀ {L : List (ℕ × ℕ)}, (L.map Prod.fst).Nodup → (∀ x ∈ L, f x.1 = (x.2 : ℤ)) →
      ∏ p ∈ (L.map Prod.fst).toFinset, (p : ℚ) ^ f p = (prodPow L : ℚ)
  | [], _, _ => by simp [prodPow]
  | (p, e) :: t, hnd, hf => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.toFinset_cons]
    have hni : p ∉ (t.map Prod.fst).toFinset := by
      simpa [List.mem_toFinset] using hnd.1
    rw [Finset.prod_insert hni, hf (p, e) (List.mem_cons_self ..), zpow_natCast,
      finset_prod_zpow_eq_prodPow f hnd.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx)),
      prodPow, Nat.cast_mul, Nat.cast_pow]

private lemma not_isHighlyAbundant_of_swap (i : Fin 3) (n : ℕ)
    (L : List (ℕ × ℕ × ℕ))
    (hnd : (L.map Prod.fst).Nodup)
    (hmem : ∀ x ∈ L, x.1.Prime ∧ x.1 ≤ n ∧
      ⌊Real.logb (x.1 : ℝ) (arg i n x.1)⌋ - 1 = (x.2.1 : ℤ))
    (hlt : prodPow (L.map fun x => (x.1, x.2.2)) <
      prodPow (L.map fun x => (x.1, x.2.1)))
    (hsig : prodSig (L.map fun x => (x.1, x.2.1)) ≤
      prodSig (L.map fun x => (x.1, x.2.2))) :
    ¬ IsHighlyAbundant (Phi i n) := by
  rintro ⟨N, hNpos, hNeq, hHA⟩
  let f : ℕ → ℤ := fun p => ⌊Real.logb (p : ℝ) (arg i n p)⌋ - 1
  set Lold : List (ℕ × ℕ) := L.map fun x => (x.1, x.2.1)
  set Lnew : List (ℕ × ℕ) := L.map fun x => (x.1, x.2.2)
  have hmap_old : Lold.map Prod.fst = L.map Prod.fst := by simp [Lold, List.map_map]
  have hmap_new : Lnew.map Prod.fst = L.map Prod.fst := by simp [Lnew, List.map_map]
  have hPold : ∀ x ∈ Lold, x.1.Prime := by
    intro x hx; rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩; exact (hmem y hy).1
  have hPnew : ∀ x ∈ Lnew, x.1.Prime := by
    intro x hx; rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩; exact (hmem y hy).1
  have hfold : ∀ x ∈ Lold, f x.1 = (x.2 : ℤ) := by
    intro x hx; rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩; exact (hmem y hy).2.2
  set S : Finset ℕ := (L.map Prod.fst).toFinset
  have hSsub : S ⊆ Nat.primesLE n := by
    intro p hp
    rcases List.mem_map.1 (List.mem_toFinset.1 hp) with ⟨y, hy, rfl⟩
    exact Nat.mem_primesLE.2 ⟨(hmem y hy).2.1, (hmem y hy).1⟩
  set R : Finset ℕ := Nat.primesLE n \ S
  set Rpos := R.filter (fun p => 0 ≤ f p)
  set Rneg := R.filter (fun p => ¬ 0 ≤ f p)
  set A : ℕ := ∏ p ∈ Rpos, p ^ (f p).toNat
  set B : ℕ := ∏ p ∈ Rneg, p ^ (-f p).toNat
  have hBpos : 0 < B := Finset.prod_pos fun p hp =>
    pow_pos (Nat.mem_primesLE.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hp).1).1).2.pos _
  have hSprod : ∏ p ∈ S, (p : ℚ) ^ f p = (prodPow Lold : ℚ) := by
    have := finset_prod_zpow_eq_prodPow f (hmap_old.symm ▸ hnd) hfold
    rwa [hmap_old] at this
  have hRpos : ∏ p ∈ Rpos, (p : ℚ) ^ f p = (A : ℚ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h0 : 0 ≤ f p := (Finset.mem_filter.1 hp).2
    rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg h0]
  have hRneg : ∏ p ∈ Rneg, (p : ℚ) ^ f p = ((B : ℚ))⁻¹ := by
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h0 : 0 ≤ -f p := by have := (Finset.mem_filter.1 hp).2; omega
    rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg h0, zpow_neg, inv_inv]
  have hPhi : (N : ℚ) = (A : ℚ) * ((B : ℚ))⁻¹ * (prodPow Lold : ℚ) := by
    rw [hNeq, Phi, ← Finset.prod_sdiff hSsub,
      ← Finset.prod_filter_mul_prod_filter_not R (fun p => 0 ≤ f p),
      hRpos, hRneg, hSprod]
  have hNBq : (N : ℚ) * (B : ℚ) = (prodPow Lold : ℚ) * (A : ℚ) := by
    have hBne : (B : ℚ) ≠ 0 := by exact_mod_cast hBpos.ne'
    rw [hPhi]; field_simp
  have hNB : N * B = prodPow Lold * A := by exact_mod_cast hNBq
  have hcop_R_old : ∀ T ⊆ R, ∀ g : ℕ → ℕ,
      Nat.Coprime (∏ p ∈ T, p ^ g p) (prodPow Lold) := fun T hT g =>
    Nat.Coprime.prod_left fun p hp => by
      rcases Finset.mem_sdiff.1 (hT hp) with ⟨hpP, hpS⟩
      have hni : p ∉ Lold.map Prod.fst := by
        rw [hmap_old]; exact fun h => hpS (List.mem_toFinset.2 h)
      exact (coprime_prime_prodPow (Nat.mem_primesLE.1 hpP).2 hPold hni).pow_left _
  have hcop_R_new : ∀ T ⊆ R, ∀ g : ℕ → ℕ,
      Nat.Coprime (∏ p ∈ T, p ^ g p) (prodPow Lnew) := fun T hT g =>
    Nat.Coprime.prod_left fun p hp => by
      rcases Finset.mem_sdiff.1 (hT hp) with ⟨hpP, hpS⟩
      have hni : p ∉ Lnew.map Prod.fst := by
        rw [hmap_new]; exact fun h => hpS (List.mem_toFinset.2 h)
      exact (coprime_prime_prodPow (Nat.mem_primesLE.1 hpP).2 hPnew hni).pow_left _
  have hcop_BA : Nat.Coprime B A :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
      rcases Finset.mem_filter.1 hp with ⟨hpR, hpf⟩
      rcases Finset.mem_filter.1 hq with ⟨hqR, hqf⟩
      have hp' := (Nat.mem_primesLE.1 (Finset.mem_sdiff.1 hpR).1).2
      have hq' := (Nat.mem_primesLE.1 (Finset.mem_sdiff.1 hqR).1).2
      have hne : p ≠ q := fun h => hpf (h ▸ hqf)
      exact ((hp'.coprime_iff_not_dvd).2 fun h =>
        hne ((hq'.dvd_iff_eq hp'.ne_one).1 h).symm).pow _ _
  have hcop_B : Nat.Coprime B (prodPow Lold * A) :=
    (hcop_R_old Rneg (Finset.filter_subset _ _) _).mul_right hcop_BA
  have hB1 : B = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop_B dvd_rfl (hNB ▸ dvd_mul_left B N)
  have hN_eq : N = prodPow Lold * A := by simpa [hB1] using hNB
  have hApos : 0 < A := by
    by_contra h
    have : A = 0 := by omega
    simp [hN_eq, this] at hNpos
  have hm_pos : 0 < prodPow Lnew * A := Nat.mul_pos (prodPow_pos hPnew) hApos
  have hm_lt : prodPow Lnew * A < N := by
    rw [hN_eq]; exact Nat.mul_lt_mul_of_pos_right hlt hApos
  have hsig_lt := hHA (prodPow Lnew * A) hm_pos hm_lt
  have hcop_Aold : Nat.Coprime (prodPow Lold) A :=
    (hcop_R_old Rpos (Finset.filter_subset _ _) _).symm
  have hcop_Anew : Nat.Coprime (prodPow Lnew) A :=
    (hcop_R_new Rpos (Finset.filter_subset _ _) _).symm
  rw [hN_eq,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_Anew,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_Aold,
    sigma_one_prodPow hPnew (hmap_new.symm ▸ hnd),
    sigma_one_prodPow hPold (hmap_old.symm ▸ hnd)] at hsig_lt
  exact not_le_of_gt hsig_lt (Nat.mul_le_mul_right _ hsig)

private lemma exp_bound8 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
      x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040)| ≤ x ^ 8 / 35840 := by
  have h := Real.exp_bound hx (by norm_num : 0 < 8)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_zero, Nat.factorial_succ, Nat.succ_eq_add_one, zero_add,
    pow_zero, pow_one] at h
  have h8 : |x| ^ 8 = x ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [h8] at h
  norm_num at h
  linarith

private lemma exp_bound4 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ x ^ 4 / 19 := by
  have h := Real.exp_bound hx (by norm_num : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_zero, Nat.factorial_succ, Nat.succ_eq_add_one, zero_add,
    pow_zero, pow_one] at h
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [h4] at h
  norm_num at h
  have hx4 : 0 ≤ x ^ 4 := by positivity
  linarith

private lemma log_bounds (p k : ℕ) (rlo rhi llo lhi : ℚ)
    (hp : 0 < p) (hrlo : -1 ≤ rlo ∧ rlo ≤ 1) (hrhi : -1 ≤ rhi ∧ rhi ≤ 1)
    (hlo : (1 + rlo + rlo ^ 2 / 2 + rlo ^ 3 / 6 + rlo ^ 4 / 24 +
        rlo ^ 5 / 120 + rlo ^ 6 / 720 + rlo ^ 7 / 5040 + rlo ^ 8 / 35840) *
        (2 : ℚ) ^ k ≤ (p : ℚ))
    (hhi : (p : ℚ) ≤ (1 + rhi + rhi ^ 2 / 2 + rhi ^ 3 / 6 + rhi ^ 4 / 24 +
        rhi ^ 5 / 120 + rhi ^ 6 / 720 + rhi ^ 7 / 5040 - rhi ^ 8 / 35840) *
        (2 : ℚ) ^ k)
    (hllo : llo ≤ (k : ℚ) * (6931471803 / 10000000000) + rlo)
    (hlhi : (k : ℚ) * (6931471808 / 10000000000) + rhi ≤ lhi) :
    (llo : ℝ) ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (lhi : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog_div : Real.log ((p : ℝ) / (2 : ℝ) ^ k) =
      Real.log (p : ℝ) - (k : ℝ) * Real.log 2 := by
    rw [Real.log_div hpR.ne' h2k.ne', Real.log_pow]
  have hblo := (abs_le.1 (exp_bound8 (x := (rlo : ℝ))
    (abs_le.2 ⟨by exact_mod_cast hrlo.1, by exact_mod_cast hrlo.2⟩))).2
  have hbhi := (abs_le.1 (exp_bound8 (x := (rhi : ℝ))
    (abs_le.2 ⟨by exact_mod_cast hrhi.1, by exact_mod_cast hrhi.2⟩))).1
  have hloR : (1 + (rlo : ℝ) + (rlo : ℝ) ^ 2 / 2 + (rlo : ℝ) ^ 3 / 6 +
      (rlo : ℝ) ^ 4 / 24 + (rlo : ℝ) ^ 5 / 120 + (rlo : ℝ) ^ 6 / 720 +
      (rlo : ℝ) ^ 7 / 5040 + (rlo : ℝ) ^ 8 / 35840) * (2 : ℝ) ^ k ≤ (p : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (p : ℝ) ≤ (1 + (rhi : ℝ) + (rhi : ℝ) ^ 2 / 2 + (rhi : ℝ) ^ 3 / 6 +
      (rhi : ℝ) ^ 4 / 24 + (rhi : ℝ) ^ 5 / 120 + (rhi : ℝ) ^ 6 / 720 +
      (rhi : ℝ) ^ 7 / 5040 - (rhi : ℝ) ^ 8 / 35840) * (2 : ℝ) ^ k := by
    exact_mod_cast hhi
  have hexp_lo : Real.exp (rlo : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ h2k]; nlinarith
  have hexp_hi : (p : ℝ) / (2 : ℝ) ^ k ≤ Real.exp (rhi : ℝ) := by
    rw [div_le_iff₀ h2k]; nlinarith
  have hr1 : (rlo : ℝ) ≤ Real.log (p : ℝ) - (k : ℝ) * Real.log 2 := by
    have := Real.log_le_log (Real.exp_pos _) hexp_lo
    rwa [Real.log_exp, hlog_div] at this
  have hr2 : Real.log (p : ℝ) - (k : ℝ) * Real.log 2 ≤ (rhi : ℝ) := by
    have := Real.log_le_log (div_pos hpR h2k) hexp_hi
    rwa [Real.log_exp, hlog_div] at this
  have hlloR : (llo : ℝ) ≤ (k : ℝ) * (6931471803 / 10000000000) + (rlo : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hllo
    push_cast at h; exact h
  have hlhiR : (k : ℝ) * (6931471808 / 10000000000) + (rhi : ℝ) ≤ (lhi : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hlhi
    push_cast at h; exact h
  have hl2a : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hl2b : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by nlinarith, by nlinarith⟩

private lemma floor_logb_core {p d e num den : ℕ} {clo chi : ℚ}
    (hp : 2 ≤ p) (hden : 0 < den) (hclo_pos : 0 < clo)
    (hclo : (clo : ℝ) ≤ (p : ℝ) ^ (1 / (d : ℝ)) - 1)
    (hchi : (p : ℝ) ^ (1 / (d : ℝ)) - 1 ≤ (chi : ℝ))
    (hge : (p : ℚ) ^ (e + 1) * (den : ℚ) * chi ≤ (num : ℚ))
    (hlt : (num : ℚ) < (p : ℚ) ^ (e + 2) * (den : ℚ) * clo) :
    ⌊Real.logb (p : ℝ)
      ((num : ℝ) / ((den : ℝ) * ((p : ℝ) ^ (1 / (d : ℝ)) - 1)))⌋ - 1 = (e : ℤ) := by
  set c : ℝ := (p : ℝ) ^ (1 / (d : ℝ)) - 1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hc_pos : 0 < c := lt_of_lt_of_le (by exact_mod_cast hclo_pos) hclo
  have hdc_pos : 0 < (den : ℝ) * c := mul_pos hdenR hc_pos
  have hgeR : (p : ℝ) ^ (e + 1) * (den : ℝ) * (chi : ℝ) ≤ (num : ℝ) := by
    exact_mod_cast hge
  have hltR : (num : ℝ) < (p : ℝ) ^ (e + 2) * (den : ℝ) * (clo : ℝ) := by
    exact_mod_cast hlt
  have hpe1 : (0 : ℝ) < (p : ℝ) ^ (e + 1) := pow_pos hp0 _
  have hpe2 : (0 : ℝ) < (p : ℝ) ^ (e + 2) := pow_pos hp0 _
  set a : ℝ := (num : ℝ) / ((den : ℝ) * c)
  have ha_ge : (p : ℝ) ^ (e + 1) ≤ a := by
    rw [le_div_iff₀ hdc_pos]
    have : (p : ℝ) ^ (e + 1) * (den : ℝ) * c ≤
        (p : ℝ) ^ (e + 1) * (den : ℝ) * (chi : ℝ) :=
      mul_le_mul_of_nonneg_left hchi (mul_pos hpe1 hdenR).le
    linarith
  have ha_lt : a < (p : ℝ) ^ (e + 2) := by
    rw [div_lt_iff₀ hdc_pos]
    have : (p : ℝ) ^ (e + 2) * (den : ℝ) * (clo : ℝ) ≤
        (p : ℝ) ^ (e + 2) * (den : ℝ) * c :=
      mul_le_mul_of_nonneg_left hclo (mul_pos hpe2 hdenR).le
    linarith
  have ha_pos : 0 < a := lt_of_lt_of_le hpe1 ha_ge
  have hfl : ⌊Real.logb (p : ℝ) a⌋ = (e : ℤ) + 1 := by
    rw [Int.floor_eq_iff, Real.logb]
    constructor
    · rw [le_div_iff₀ hlp]
      have h := Real.log_le_log hpe1 ha_ge
      rw [Real.log_pow] at h
      push_cast at h ⊢; linarith
    · rw [div_lt_iff₀ hlp]
      have h := Real.log_lt_log ha_pos ha_lt
      rw [Real.log_pow] at h
      push_cast at h ⊢; linarith
  omega

private lemma floor_logb_eq8 {p d e num den : ℕ} {llo lhi : ℚ}
    (hp : 2 ≤ p) (hd : 0 < d) (hden : 0 < den)
    (hlog : (llo : ℝ) ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (lhi : ℝ))
    (hulo : 0 < llo) (huhi : lhi ≤ (d : ℚ))
    (hge : (p : ℚ) ^ (e + 1) * (den : ℚ) *
      ((lhi / d) + (lhi / d) ^ 2 / 2 + (lhi / d) ^ 3 / 6 + (lhi / d) ^ 4 / 24 +
        (lhi / d) ^ 5 / 120 + (lhi / d) ^ 6 / 720 + (lhi / d) ^ 7 / 5040 +
        (lhi / d) ^ 8 / 35840) ≤ (num : ℚ))
    (hlt : (num : ℚ) < (p : ℚ) ^ (e + 2) * (den : ℚ) *
      ((llo / d) + (llo / d) ^ 2 / 2 + (llo / d) ^ 3 / 6 + (llo / d) ^ 4 / 24 +
        (llo / d) ^ 5 / 120 + (llo / d) ^ 6 / 720 + (llo / d) ^ 7 / 5040)) :
    ⌊Real.logb (p : ℝ)
      ((num : ℝ) / ((den : ℝ) * ((p : ℝ) ^ (1 / (d : ℝ)) - 1)))⌋ - 1 = (e : ℤ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hrp : (p : ℝ) ^ (1 / (d : ℝ)) = Real.exp (Real.log (p : ℝ) / (d : ℝ)) := by
    rw [Real.rpow_def_of_pos hp0, mul_one_div]
  have hu1 : ((llo / d : ℚ) : ℝ) ≤ Real.log (p : ℝ) / (d : ℝ) := by
    push_cast; exact div_le_div_of_nonneg_right hlog.1 hdR.le
  have hu2 : Real.log (p : ℝ) / (d : ℝ) ≤ ((lhi / d : ℚ) : ℝ) := by
    push_cast; exact div_le_div_of_nonneg_right hlog.2 hdR.le
  have huloR : (0 : ℝ) ≤ ((llo / d : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ llo / d := (div_pos hulo hdQ).le; exact_mod_cast this
  have huhi0 : (0 : ℝ) ≤ ((lhi / d : ℚ) : ℝ) := huloR.trans (hu1.trans hu2)
  have huhi1 : ((lhi / d : ℚ) : ℝ) ≤ 1 := by
    have : lhi / (d : ℚ) ≤ 1 := (div_le_one hdQ).2 huhi; exact_mod_cast this
  refine floor_logb_core hp hden (by positivity) ?_ ?_ hge hlt
  · rw [hrp]
    have hs := Real.sum_le_exp_of_nonneg huloR 8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_succ, zero_add, pow_zero, pow_one] at hs
    norm_num at hs
    have hm := Real.exp_le_exp.2 hu1
    push_cast at hs hm ⊢; linarith
  · rw [hrp]
    have hb := (abs_le.1 (exp_bound8 (x := ((lhi / d : ℚ) : ℝ))
      (abs_le.2 ⟨by linarith, huhi1⟩))).2
    have hm := Real.exp_le_exp.2 hu2
    push_cast at hb hm ⊢; linarith

private lemma floor_logb_eq4 {p d e num den : ℕ} {llo lhi : ℚ}
    (hp : 2 ≤ p) (hd : 0 < d) (hden : 0 < den)
    (hlog : (llo : ℝ) ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (lhi : ℝ))
    (hulo : 0 < llo) (huhi : lhi ≤ (d : ℚ))
    (hge : (p : ℚ) ^ (e + 1) * (den : ℚ) *
      ((lhi / d) + (lhi / d) ^ 2 / 2 + (lhi / d) ^ 3 / 6 +
        (lhi / d) ^ 4 / 19) ≤ (num : ℚ))
    (hlt : (num : ℚ) < (p : ℚ) ^ (e + 2) * (den : ℚ) *
      ((llo / d) + (llo / d) ^ 2 / 2 + (llo / d) ^ 3 / 6)) :
    ⌊Real.logb (p : ℝ)
      ((num : ℝ) / ((den : ℝ) * ((p : ℝ) ^ (1 / (d : ℝ)) - 1)))⌋ - 1 = (e : ℤ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hrp : (p : ℝ) ^ (1 / (d : ℝ)) = Real.exp (Real.log (p : ℝ) / (d : ℝ)) := by
    rw [Real.rpow_def_of_pos hp0, mul_one_div]
  have hu1 : ((llo / d : ℚ) : ℝ) ≤ Real.log (p : ℝ) / (d : ℝ) := by
    push_cast; exact div_le_div_of_nonneg_right hlog.1 hdR.le
  have hu2 : Real.log (p : ℝ) / (d : ℝ) ≤ ((lhi / d : ℚ) : ℝ) := by
    push_cast; exact div_le_div_of_nonneg_right hlog.2 hdR.le
  have huloR : (0 : ℝ) ≤ ((llo / d : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ llo / d := (div_pos hulo hdQ).le; exact_mod_cast this
  have huhi0 : (0 : ℝ) ≤ ((lhi / d : ℚ) : ℝ) := huloR.trans (hu1.trans hu2)
  have huhi1 : ((lhi / d : ℚ) : ℝ) ≤ 1 := by
    have : lhi / (d : ℚ) ≤ 1 := (div_le_one hdQ).2 huhi; exact_mod_cast this
  refine floor_logb_core hp hden (by positivity) ?_ ?_ hge hlt
  · rw [hrp]
    have hs := Real.sum_le_exp_of_nonneg huloR 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_succ, zero_add, pow_zero, pow_one] at hs
    norm_num at hs
    have hm := Real.exp_le_exp.2 hu1
    push_cast at hs hm ⊢; linarith
  · rw [hrp]
    have hb := (abs_le.1 (exp_bound4 (x := ((lhi / d : ℚ) : ℝ))
      (abs_le.2 ⟨by linarith, huhi1⟩))).2
    have hm := Real.exp_le_exp.2 hu2
    push_cast at hb hm ⊢; linarith

private lemma arg_zero_eq (n p : ℕ) :
    arg 0 n p = (n : ℝ) / (((1 : ℕ) : ℝ) * ((p : ℝ) ^ (1 / (p : ℝ)) - 1)) := by
  simp [arg]

private lemma arg_one_eq (n p : ℕ) (hp : 1 ≤ p) :
    arg 1 n p = (n : ℝ) / (((1 : ℕ) : ℝ) * ((p : ℝ) ^ (1 / ((p - 1 : ℕ) : ℝ)) - 1)) := by
  simp [arg, Nat.cast_sub hp]

private lemma arg_two_eq (n p : ℕ) (hp : 1 ≤ p) :
    arg 2 n p = ((n * (p - 1) : ℕ) : ℝ) /
      ((p : ℝ) * ((p : ℝ) ^ (1 / (p : ℝ)) - 1)) := by
  simp [arg, Nat.cast_sub hp]

private lemma log_2 :
    ((69313 / 100000 : ℚ) : ℝ) ≤ Real.log (2 : ℝ) ∧
      Real.log (2 : ℝ) ≤ ((69316 / 100000 : ℚ) : ℝ) :=
  log_bounds 2 1 (-1 / 100000) (1 / 100000)
    (69313 / 100000) (69316 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_3 :
    ((109859 / 100000 : ℚ) : ℝ) ≤ Real.log (3 : ℝ) ∧
      Real.log (3 : ℝ) ≤ ((109863 / 100000 : ℚ) : ℝ) :=
  log_bounds 3 2 (-28770 / 100000) (-28767 / 100000)
    (109859 / 100000) (109863 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_5 :
    ((160942 / 100000 : ℚ) : ℝ) ≤ Real.log (5 : ℝ) ∧
      Real.log (5 : ℝ) ≤ ((160946 / 100000 : ℚ) : ℝ) :=
  log_bounds 5 2 (22313 / 100000) (22316 / 100000)
    (160942 / 100000) (160946 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_7 :
    ((194589 / 100000 : ℚ) : ℝ) ≤ Real.log (7 : ℝ) ∧
      Real.log (7 : ℝ) ≤ ((194593 / 100000 : ℚ) : ℝ) :=
  log_bounds 7 3 (-13355 / 100000) (-13352 / 100000)
    (194589 / 100000) (194593 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_11 :
    ((239788 / 100000 : ℚ) : ℝ) ≤ Real.log (11 : ℝ) ∧
      Real.log (11 : ℝ) ≤ ((239792 / 100000 : ℚ) : ℝ) :=
  log_bounds 11 3 (31844 / 100000) (31847 / 100000)
    (239788 / 100000) (239792 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_17 :
    ((283319 / 100000 : ℚ) : ℝ) ≤ Real.log (17 : ℝ) ∧
      Real.log (17 : ℝ) ≤ ((283323 / 100000 : ℚ) : ℝ) :=
  log_bounds 17 4 (6061 / 100000) (6064 / 100000)
    (283319 / 100000) (283323 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_23 :
    ((313547 / 100000 : ℚ) : ℝ) ≤ Real.log (23 : ℝ) ∧
      Real.log (23 : ℝ) ≤ ((313551 / 100000 : ℚ) : ℝ) :=
  log_bounds 23 5 (-33026 / 100000) (-33023 / 100000)
    (313547 / 100000) (313551 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_41 :
    ((371355 / 100000 : ℚ) : ℝ) ≤ Real.log (41 : ℝ) ∧
      Real.log (41 : ℝ) ≤ ((371359 / 100000 : ℚ) : ℝ) :=
  log_bounds 41 5 (24782 / 100000) (24785 / 100000)
    (371355 / 100000) (371359 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_59 :
    ((407752 / 100000 : ℚ) : ℝ) ≤ Real.log (59 : ℝ) ∧
      Real.log (59 : ℝ) ≤ ((407756 / 100000 : ℚ) : ℝ) :=
  log_bounds 59 6 (-8136 / 100000) (-8133 / 100000)
    (407752 / 100000) (407756 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_101 :
    ((461511 / 100000 : ℚ) : ℝ) ≤ Real.log (101 : ℝ) ∧
      Real.log (101 : ℝ) ≤ ((461515 / 100000 : ℚ) : ℝ) :=
  log_bounds 101 7 (-23692 / 100000) (-23689 / 100000)
    (461511 / 100000) (461515 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_383 :
    ((594802 / 100000 : ℚ) : ℝ) ≤ Real.log (383 : ℝ) ∧
      Real.log (383 : ℝ) ≤ ((594806 / 100000 : ℚ) : ℝ) :=
  log_bounds 383 9 (-29030 / 100000) (-29027 / 100000)
    (594802 / 100000) (594806 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_389 :
    ((596356 / 100000 : ℚ) : ℝ) ≤ Real.log (389 : ℝ) ∧
      Real.log (389 : ℝ) ≤ ((596360 / 100000 : ℚ) : ℝ) :=
  log_bounds 389 9 (-27476 / 100000) (-27473 / 100000)
    (596356 / 100000) (596360 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_827 :
    ((671779 / 100000 : ℚ) : ℝ) ≤ Real.log (827 : ℝ) ∧
      Real.log (827 : ℝ) ≤ ((671783 / 100000 : ℚ) : ℝ) :=
  log_bounds 827 10 (-21368 / 100000) (-21365 / 100000)
    (671779 / 100000) (671783 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_829 :
    ((672020 / 100000 : ℚ) : ℝ) ≤ Real.log (829 : ℝ) ∧
      Real.log (829 : ℝ) ≤ ((672024 / 100000 : ℚ) : ℝ) :=
  log_bounds 829 10 (-21127 / 100000) (-21124 / 100000)
    (672020 / 100000) (672024 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_25703 :
    ((1015434 / 100000 : ℚ) : ℝ) ≤ Real.log (25703 : ℝ) ∧
      Real.log (25703 : ℝ) ≤ ((1015438 / 100000 : ℚ) : ℝ) :=
  log_bounds 25703 15 (-24286 / 100000) (-24283 / 100000)
    (1015434 / 100000) (1015438 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_25771 :
    ((1015698 / 100000 : ℚ) : ℝ) ≤ Real.log (25771 : ℝ) ∧
      Real.log (25771 : ℝ) ≤ ((1015702 / 100000 : ℚ) : ℝ) :=
  log_bounds 25771 15 (-24022 / 100000) (-24019 / 100000)
    (1015698 / 100000) (1015702 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_25999 :
    ((1016579 / 100000 : ℚ) : ℝ) ≤ Real.log (25999 : ℝ) ∧
      Real.log (25999 : ℝ) ≤ ((1016583 / 100000 : ℚ) : ℝ) :=
  log_bounds 25999 15 (-23141 / 100000) (-23138 / 100000)
    (1016579 / 100000) (1016583 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_26099 :
    ((1016963 / 100000 : ℚ) : ℝ) ≤ Real.log (26099 : ℝ) ∧
      Real.log (26099 : ℝ) ≤ ((1016967 / 100000 : ℚ) : ℝ) :=
  log_bounds 26099 15 (-22757 / 100000) (-22754 / 100000)
    (1016963 / 100000) (1016967 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_78017 :
    ((1126466 / 100000 : ℚ) : ℝ) ≤ Real.log (78017 : ℝ) ∧
      Real.log (78017 : ℝ) ≤ ((1126470 / 100000 : ℚ) : ℝ) :=
  log_bounds 78017 16 (17431 / 100000) (17434 / 100000)
    (1126466 / 100000) (1126470 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_78101 :
    ((1126574 / 100000 : ℚ) : ℝ) ≤ Real.log (78101 : ℝ) ∧
      Real.log (78101 : ℝ) ≤ ((1126578 / 100000 : ℚ) : ℝ) :=
  log_bounds 78101 16 (17539 / 100000) (17542 / 100000)
    (1126574 / 100000) (1126578 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_78137 :
    ((1126620 / 100000 : ℚ) : ℝ) ≤ Real.log (78137 : ℝ) ∧
      Real.log (78137 : ℝ) ≤ ((1126624 / 100000 : ℚ) : ℝ) :=
  log_bounds 78137 16 (17585 / 100000) (17588 / 100000)
    (1126620 / 100000) (1126624 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_78497 :
    ((1127080 / 100000 : ℚ) : ℝ) ≤ Real.log (78497 : ℝ) ∧
      Real.log (78497 : ℝ) ≤ ((1127084 / 100000 : ℚ) : ℝ) :=
  log_bounds 78497 16 (18045 / 100000) (18048 / 100000)
    (1127080 / 100000) (1127084 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_360193 :
    ((1279437 / 100000 : ℚ) : ℝ) ≤ Real.log (360193 : ℝ) ∧
      Real.log (360193 : ℝ) ≤ ((1279441 / 100000 : ℚ) : ℝ) :=
  log_bounds 360193 18 (31773 / 100000) (31776 / 100000)
    (1279437 / 100000) (1279441 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_360287 :
    ((1279463 / 100000 : ℚ) : ℝ) ≤ Real.log (360287 : ℝ) ∧
      Real.log (360287 : ℝ) ≤ ((1279467 / 100000 : ℚ) : ℝ) :=
  log_bounds 360287 18 (31799 / 100000) (31802 / 100000)
    (1279463 / 100000) (1279467 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_360293 :
    ((1279465 / 100000 : ℚ) : ℝ) ≤ Real.log (360293 : ℝ) ∧
      Real.log (360293 : ℝ) ≤ ((1279469 / 100000 : ℚ) : ℝ) :=
  log_bounds 360293 18 (31801 / 100000) (31804 / 100000)
    (1279465 / 100000) (1279469 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma log_361091 :
    ((1279686 / 100000 : ℚ) : ℝ) ≤ Real.log (361091 : ℝ) ∧
      Real.log (361091 : ℝ) ≤ ((1279690 / 100000 : ℚ) : ℝ) :=
  log_bounds 361091 18 (32022 / 100000) (32025 / 100000)
    (1279686 / 100000) (1279690 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_2 :
    ⌊Real.logb (2 : ℝ) (arg 0 264047 2)⌋ - 1 = (18 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_3 :
    ⌊Real.logb (3 : ℝ) (arg 0 264047 3)⌋ - 1 = (11 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_7 :
    ⌊Real.logb (7 : ℝ) (arg 0 264047 7)⌋ - 1 = (6 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_41 :
    ⌊Real.logb (41 : ℝ) (arg 0 264047 41)⌋ - 1 = (2 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_25703 :
    ⌊Real.logb (25703 : ℝ) (arg 0 264047 25703)⌋ - 1 = (1 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_25703
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_25771 :
    ⌊Real.logb (25771 : ℝ) (arg 0 264047 25771)⌋ - 1 = (1 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_25771
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_25999 :
    ⌊Real.logb (25999 : ℝ) (arg 0 264047 25999)⌋ - 1 = (0 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_25999
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_0_26099 :
    ⌊Real.logb (26099 : ℝ) (arg 0 264047 26099)⌋ - 1 = (0 : ℤ) := by
  rw [arg_zero_eq]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_26099
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma not_ha_0 : ¬ IsHighlyAbundant (Phi 0 264047) := by
  refine not_isHighlyAbundant_of_swap 0 264047 [
    (2, 18, 17), (3, 11, 10), (7, 6, 5),
    (41, 2, 3), (25703, 1, 0), (25771, 1, 0),
    (25999, 0, 1), (26099, 0, 1)
  ] ?_ ?_ ?_ ?_
  · simp [List.nodup_cons]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, exp_0_2⟩
    · exact ⟨by norm_num, by norm_num, exp_0_3⟩
    · exact ⟨by norm_num, by norm_num, exp_0_7⟩
    · exact ⟨by norm_num, by norm_num, exp_0_41⟩
    · exact ⟨by norm_num, by norm_num, exp_0_25703⟩
    · exact ⟨by norm_num, by norm_num, exp_0_25771⟩
    · exact ⟨by norm_num, by norm_num, exp_0_25999⟩
    · exact ⟨by norm_num, by norm_num, exp_0_26099⟩
  · simp only [List.map_cons, List.map_nil, prodPow]; norm_num
  · simp only [List.map_cons, List.map_nil, prodSig]; norm_num

private lemma exp_1_2 :
    ⌊Real.logb (2 : ℝ) (arg 1 880918 2)⌋ - 1 = (18 : ℤ) := by
  rw [arg_one_eq 880918 2 (by norm_num)]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_3 :
    ⌊Real.logb (3 : ℝ) (arg 1 880918 3)⌋ - 1 = (11 : ℤ) := by
  rw [arg_one_eq 880918 3 (by norm_num)]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_5 :
    ⌊Real.logb (5 : ℝ) (arg 1 880918 5)⌋ - 1 = (7 : ℤ) := by
  rw [arg_one_eq 880918 5 (by norm_num)]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_23 :
    ⌊Real.logb (23 : ℝ) (arg 1 880918 23)⌋ - 1 = (3 : ℤ) := by
  rw [arg_one_eq 880918 23 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_23
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_59 :
    ⌊Real.logb (59 : ℝ) (arg 1 880918 59)⌋ - 1 = (2 : ℤ) := by
  rw [arg_one_eq 880918 59 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_59
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_383 :
    ⌊Real.logb (383 : ℝ) (arg 1 880918 383)⌋ - 1 = (1 : ℤ) := by
  rw [arg_one_eq 880918 383 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_383
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_389 :
    ⌊Real.logb (389 : ℝ) (arg 1 880918 389)⌋ - 1 = (1 : ℤ) := by
  rw [arg_one_eq 880918 389 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_389
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_78017 :
    ⌊Real.logb (78017 : ℝ) (arg 1 880918 78017)⌋ - 1 = (1 : ℤ) := by
  rw [arg_one_eq 880918 78017 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_78017
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_78101 :
    ⌊Real.logb (78101 : ℝ) (arg 1 880918 78101)⌋ - 1 = (1 : ℤ) := by
  rw [arg_one_eq 880918 78101 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_78101
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_78137 :
    ⌊Real.logb (78137 : ℝ) (arg 1 880918 78137)⌋ - 1 = (1 : ℤ) := by
  rw [arg_one_eq 880918 78137 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_78137
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_1_78497 :
    ⌊Real.logb (78497 : ℝ) (arg 1 880918 78497)⌋ - 1 = (0 : ℤ) := by
  rw [arg_one_eq 880918 78497 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_78497
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma not_ha_1 : ¬ IsHighlyAbundant (Phi 1 880918) := by
  refine not_isHighlyAbundant_of_swap 1 880918 [
    (2, 18, 19), (3, 11, 12), (5, 7, 8),
    (23, 3, 4), (59, 2, 3), (383, 1, 2),
    (389, 1, 2), (78017, 1, 0), (78101, 1, 0),
    (78137, 1, 0), (78497, 0, 1)
  ] ?_ ?_ ?_ ?_
  · simp [List.nodup_cons]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, exp_1_2⟩
    · exact ⟨by norm_num, by norm_num, exp_1_3⟩
    · exact ⟨by norm_num, by norm_num, exp_1_5⟩
    · exact ⟨by norm_num, by norm_num, exp_1_23⟩
    · exact ⟨by norm_num, by norm_num, exp_1_59⟩
    · exact ⟨by norm_num, by norm_num, exp_1_383⟩
    · exact ⟨by norm_num, by norm_num, exp_1_389⟩
    · exact ⟨by norm_num, by norm_num, exp_1_78017⟩
    · exact ⟨by norm_num, by norm_num, exp_1_78101⟩
    · exact ⟨by norm_num, by norm_num, exp_1_78137⟩
    · exact ⟨by norm_num, by norm_num, exp_1_78497⟩
  · simp only [List.map_cons, List.map_nil, prodPow]; norm_num
  · simp only [List.map_cons, List.map_nil, prodSig]; norm_num

private lemma exp_2_2 :
    ⌊Real.logb (2 : ℝ) (arg 2 4614928 2)⌋ - 1 = (21 : ℤ) := by
  rw [arg_two_eq 4614928 2 (by norm_num)]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_5 :
    ⌊Real.logb (5 : ℝ) (arg 2 4614928 5)⌋ - 1 = (8 : ℤ) := by
  rw [arg_two_eq 4614928 5 (by norm_num)]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_11 :
    ⌊Real.logb (11 : ℝ) (arg 2 4614928 11)⌋ - 1 = (5 : ℤ) := by
  rw [arg_two_eq 4614928 11 (by norm_num)]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_17 :
    ⌊Real.logb (17 : ℝ) (arg 2 4614928 17)⌋ - 1 = (4 : ℤ) := by
  rw [arg_two_eq 4614928 17 (by norm_num)]
  exact floor_logb_eq8 (by norm_num) (by norm_num) (by norm_num) log_17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_101 :
    ⌊Real.logb (101 : ℝ) (arg 2 4614928 101)⌋ - 1 = (2 : ℤ) := by
  rw [arg_two_eq 4614928 101 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_101
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_827 :
    ⌊Real.logb (827 : ℝ) (arg 2 4614928 827)⌋ - 1 = (1 : ℤ) := by
  rw [arg_two_eq 4614928 827 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_827
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_829 :
    ⌊Real.logb (829 : ℝ) (arg 2 4614928 829)⌋ - 1 = (1 : ℤ) := by
  rw [arg_two_eq 4614928 829 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_829
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_360193 :
    ⌊Real.logb (360193 : ℝ) (arg 2 4614928 360193)⌋ - 1 = (1 : ℤ) := by
  rw [arg_two_eq 4614928 360193 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_360193
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_360287 :
    ⌊Real.logb (360287 : ℝ) (arg 2 4614928 360287)⌋ - 1 = (1 : ℤ) := by
  rw [arg_two_eq 4614928 360287 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_360287
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_360293 :
    ⌊Real.logb (360293 : ℝ) (arg 2 4614928 360293)⌋ - 1 = (1 : ℤ) := by
  rw [arg_two_eq 4614928 360293 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_360293
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_2_361091 :
    ⌊Real.logb (361091 : ℝ) (arg 2 4614928 361091)⌋ - 1 = (0 : ℤ) := by
  rw [arg_two_eq 4614928 361091 (by norm_num)]
  exact floor_logb_eq4 (by norm_num) (by norm_num) (by norm_num) log_361091
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma not_ha_2 : ¬ IsHighlyAbundant (Phi 2 4614928) := by
  refine not_isHighlyAbundant_of_swap 2 4614928 [
    (2, 21, 22), (5, 8, 9), (11, 5, 6),
    (17, 4, 5), (101, 2, 3), (827, 1, 2),
    (829, 1, 2), (360193, 1, 0), (360287, 1, 0),
    (360293, 1, 0), (361091, 0, 1)
  ] ?_ ?_ ?_ ?_
  · simp [List.nodup_cons]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, exp_2_2⟩
    · exact ⟨by norm_num, by norm_num, exp_2_5⟩
    · exact ⟨by norm_num, by norm_num, exp_2_11⟩
    · exact ⟨by norm_num, by norm_num, exp_2_17⟩
    · exact ⟨by norm_num, by norm_num, exp_2_101⟩
    · exact ⟨by norm_num, by norm_num, exp_2_827⟩
    · exact ⟨by norm_num, by norm_num, exp_2_829⟩
    · exact ⟨by norm_num, by norm_num, exp_2_360193⟩
    · exact ⟨by norm_num, by norm_num, exp_2_360287⟩
    · exact ⟨by norm_num, by norm_num, exp_2_360293⟩
    · exact ⟨by norm_num, by norm_num, exp_2_361091⟩
  · simp only [List.map_cons, List.map_nil, prodPow]; norm_num
  · simp only [List.map_cons, List.map_nil, prodSig]; norm_num

end Proof

/-- For every positive integer $n$, do all three constructions produce highly abundant
numbers?

Answer: No. All three constructions fail (for example at $n = 264047$, $n = 880918$, and
$n = 4614928$, respectively). -/
theorem mathoverflow_515124 :
    ¬ ∀ i : Fin 3, ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi i n) :=
  fun h => not_ha_0 (h 0 264047 (by norm_num))

/-- Does the first construction produce a highly abundant number for every $n\ge 1$?

Answer: No. It fails at $n = 264047$. -/
theorem mathoverflow_515124.variants.first :
    ¬ ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 0 n) :=
  fun h => not_ha_0 (h 264047 (by norm_num))

/-- Does the second construction produce a highly abundant number for every $n\ge 1$?

Answer: No. It fails at $n = 880918$. -/
theorem mathoverflow_515124.variants.second :
    ¬ ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 1 n) :=
  fun h => not_ha_1 (h 880918 (by norm_num))

/-- Does the third construction produce a highly abundant number for every $n\ge 1$?

Answer: No. It fails at $n = 4614928$. -/
theorem mathoverflow_515124.variants.third :
    ¬ ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 2 n) :=
  fun h => not_ha_2 (h 4614928 (by norm_num))

end Mathoverflow515124
