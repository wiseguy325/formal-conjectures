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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open Filter

open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Mathoverflow519616

/-- Positive integers $n$ for which $n-1$ is a sum of distinct positive divisors of $n$. -/
def S : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ s ⊆ n.divisors, ∑ d ∈ s, d = n - 1}

section Proof

private def primesUpTo (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter Nat.Prime

private def bigOmega (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p

private lemma card_multiples (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have heq : (Finset.Icc 1 N).filter (fun n => d ∣ n) =
      (Finset.Icc 1 (N / d)).image (fun j => d * j) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, j, rfl⟩
      refine ⟨j, ⟨?_, (Nat.le_div_iff_mul_le hd).2 (by linarith)⟩, rfl⟩
      by_contra hj
      have : j = 0 := by omega
      subst this; simp at hn1
    · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
      have hmul : j * d ≤ N := (Nat.le_div_iff_mul_le hd).1 hjN
      exact ⟨⟨Nat.mul_pos hd hj1, by linarith⟩, ⟨j, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc]
  exact Nat.add_sub_cancel _ 1

private lemma prod_Icc_eq_factorial (M : ℕ) :
    ∏ k ∈ Finset.Icc 1 M, k = M.factorial := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc]
    rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma pow_div_dvd_factorial (p M : ℕ) (hp : 0 < p) :
    p ^ (M / p) ∣ M.factorial := by
  have hsub : (Finset.Icc 1 (M / p)).image (fun j => p * j) ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.1 hj with ⟨hj1, hj2⟩
    have hmul : j * p ≤ M := (Nat.le_div_iff_mul_le hp).1 hj2
    exact Finset.mem_Icc.2 ⟨Nat.mul_pos hp hj1, by linarith⟩
  have hdvd : ∏ x ∈ (Finset.Icc 1 (M / p)).image (fun j => p * j), x ∣
      ∏ x ∈ Finset.Icc 1 M, x :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_image (fun a _ b _ h => mul_left_cancel₀ hp.ne' h),
    Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, prod_Icc_eq_factorial, prod_Icc_eq_factorial] at hdvd
  exact dvd_trans (dvd_mul_right _ _) hdvd

private lemma prod_prime_pow_dvd {P : Finset ℕ} (e : ℕ → ℕ) {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, p ^ e p ∣ n) :
    (∏ p ∈ P, p ^ e p) ∣ n := by
  induction P using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    rw [Finset.prod_cons]
    have hp : p.Prime := hP p (Finset.mem_cons_self p s)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hP q (Finset.mem_cons_of_mem hq)
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact ((hp.coprime_iff_not_dvd).2 fun h =>
        hne ((hq'.dvd_iff_eq hp.ne_one).1 h).symm).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_cons_self p s))
      (ih (fun q hq => hP q (Finset.mem_cons_of_mem hq))
        (fun q hq => hd q (Finset.mem_cons_of_mem hq)))

private lemma sum_log_primes_le (M : ℕ) :
    ∑ p ∈ primesUpTo M, Real.log (p : ℝ) ≤ 2 * (M : ℝ) := by
  have hprod : ∏ p ∈ primesUpTo M, p = primorial M := by
    unfold primesUpTo primorial
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨by omega, hp⟩,
      fun ⟨h1, hp⟩ => ⟨⟨hp.pos, by omega⟩, hp⟩⟩
  have hle : ∏ p ∈ primesUpTo M, p ≤ 4 ^ M := hprod ▸ primorial_le_four_pow M
  have hpos : (0 : ℝ) < ((∏ p ∈ primesUpTo M, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => Nat.Prime.pos (Finset.mem_filter.1 hp).2
  have hlog : Real.log ((∏ p ∈ primesUpTo M, p : ℕ) : ℝ) ≤
      Real.log ((4 : ℝ) ^ M) := by
    apply Real.log_le_log hpos
    exact_mod_cast hle
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero), Real.log_pow] at hlog
  have h4 : Real.log (4 : ℝ) ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

private lemma mertens_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ p ∈ primesUpTo M, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (M : ℝ) + 2 := by
  have hdvd : (∏ p ∈ primesUpTo M, p ^ (M / p)) ∣ M.factorial :=
    prod_prime_pow_dvd (fun p => M / p)
      (fun p hp => (Finset.mem_filter.1 hp).2)
      (fun p hp => pow_div_dvd_factorial p M (Finset.mem_filter.1 hp).2.pos)
  have hle : ∏ p ∈ primesUpTo M, p ^ (M / p) ≤ M ^ M :=
    (Nat.le_of_dvd (Nat.factorial_pos M) hdvd).trans (Nat.factorial_le_pow M)
  have hpos : (0 : ℝ) < ((∏ p ∈ primesUpTo M, p ^ (M / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp =>
      pow_pos (Nat.Prime.pos (Finset.mem_filter.1 hp).2) _
  have hlog : Real.log ((∏ p ∈ primesUpTo M, p ^ (M / p) : ℕ) : ℝ) ≤
      Real.log ((M : ℝ) ^ M) := Real.log_le_log hpos (by exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero),
    Real.log_pow] at hlog
  have hsum_eq : ∑ p ∈ primesUpTo M, Real.log ((p ^ (M / p) : ℕ) : ℝ) =
      ∑ p ∈ primesUpTo M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  rw [hsum_eq] at hlog
  have hlow : ∑ p ∈ primesUpTo M,
      ((M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)) ≤
      ∑ p ∈ primesUpTo M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.1 hp).2
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hdiv : (M : ℝ) < (p : ℝ) * (((M / p : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ M hp'.pos
    have hq : (M : ℝ) / (p : ℝ) - 1 ≤ ((M / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hpR]; linarith
    have hlp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have hmul := mul_le_mul_of_nonneg_right hq hlp
    have : (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((M : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hlow
  have hth := sum_log_primes_le M
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  nlinarith

private lemma mertens_two_aux (M : ℕ) (hM : 2 ≤ M) :
    (∑ p ∈ primesUpTo M, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ primesUpTo M, Real.log (p : ℝ) / (p : ℝ)) / Real.log (M : ℝ) ≤
      Real.log (Real.log (M : ℝ)) - Real.log (Real.log 2) +
        2 * (1 / Real.log 2 - 1 / Real.log (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have h2 : primesUpTo 2 = {2} := by
      ext p
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hle⟩, hp⟩; have := hp.two_le; omega
      · rintro rfl; exact ⟨⟨by omega, le_rfl⟩, Nat.prime_two⟩
    have hl2 : Real.log (2 : ℝ) ≠ 0 := (by linarith [Real.log_two_gt_d9])
    rw [h2, Finset.sum_singleton, Finset.sum_singleton]
    push_cast
    field_simp
    ring_nf
    linarith
  | succ m hm ih =>
    have hlm : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hlm1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))
    have hlle : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by push_cast; linarith)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep :
        (∑ p ∈ primesUpTo (m + 1), (1 : ℝ) / (p : ℝ)) -
          (∑ p ∈ primesUpTo (m + 1), Real.log (p : ℝ) / (p : ℝ)) /
            Real.log ((m + 1 : ℕ) : ℝ) =
        (∑ p ∈ primesUpTo m, (1 : ℝ) / (p : ℝ)) -
          (∑ p ∈ primesUpTo m, Real.log (p : ℝ) / (p : ℝ)) /
            Real.log ((m + 1 : ℕ) : ℝ) := by
      unfold primesUpTo
      rw [hIcc, Finset.filter_insert]
      split_ifs with hpr
      · have hni : m + 1 ∉ (Finset.Icc 1 m).filter Nat.Prime := by simp
        rw [Finset.sum_insert hni, Finset.sum_insert hni]
        field_simp
        ring
      · rfl
    rw [hstep]
    set A := ∑ p ∈ primesUpTo m, Real.log (p : ℝ) / (p : ℝ)
    set a := Real.log (m : ℝ)
    set b := Real.log ((m + 1 : ℕ) : ℝ)
    have hdiff_nn : 0 ≤ 1 / a - 1 / b :=
      sub_nonneg.2 (one_div_le_one_div_of_le hlm hlle)
    have hA : A ≤ a + 2 := mertens_one m (by omega)
    have hmul : A * (1 / a - 1 / b) ≤ (a + 2) * (1 / a - 1 / b) :=
      mul_le_mul_of_nonneg_right hA hdiff_nn
    have hlog_step : 1 - a / b ≤ Real.log b - Real.log a := by
      have h := Real.log_le_sub_one_of_pos (div_pos hlm hlm1)
      rw [Real.log_div hlm.ne' hlm1.ne'] at h
      linarith
    have hid1 : a * (1 / a - 1 / b) = 1 - a / b := by field_simp
    have hid2 : A / a - A / b = A * (1 / a - 1 / b) := by ring
    linarith

private lemma mertens_two (M : ℕ) (hM : 2 ≤ M) :
    ∑ p ∈ primesUpTo M, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (M : ℝ)) + 8 := by
  have haux := mertens_two_aux M hM
  have hlM : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hA : (∑ p ∈ primesUpTo M, Real.log (p : ℝ) / (p : ℝ)) / Real.log (M : ℝ) ≤
      1 + 2 / Real.log (M : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (mertens_one M (by omega)) hlM.le
    have h2 : (Real.log (M : ℝ) + 2) / Real.log (M : ℝ) = 1 + 2 / Real.log (M : ℝ) := by
      field_simp
    linarith
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hinv2 : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hll2 : -1 ≤ Real.log (Real.log 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hl2.le
    rw [one_div, Real.log_inv] at h
    linarith [Real.log_two_lt_d9]
  have h2inv : 2 * (1 / Real.log (M : ℝ)) = 2 / Real.log (M : ℝ) := by ring
  linarith

private lemma sum_inv_mul_pred (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have haux : ∀ m, a ≤ m →
        ∑ k ∈ Finset.Icc (a + 1) m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
          1 / (a : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
      | succ m hm ih =>
        have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hm1R : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        push_cast
        have : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
        rw [this]
        field_simp
        ring
    rw [haux b (by omega)]
    have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith

private lemma sum_inv_mul_sqrt (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
  have haux : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 - 2 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos m)
      set s := Real.sqrt (m : ℝ)
      set t := Real.sqrt ((m + 1 : ℕ) : ℝ)
      have hs : 0 < s := Real.sqrt_pos.2 hmR
      have ht : 0 < t := Real.sqrt_pos.2 hm1R
      have hst : s ≤ t := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hs2 : s * s = (m : ℝ) := Real.mul_self_sqrt hmR.le
      have ht2 : t * t = ((m + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hm1R.le
      have hdiff : t * t - s * s = 1 := by rw [hs2, ht2]; push_cast; ring
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) * t) ≤ 2 / s - 2 / t := by
        rw [← ht2]
        have h1 : 2 / s - 2 / t = 2 * (t - s) / (s * t) := by field_simp
        rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
        have hts : 0 ≤ t - s := by linarith
        have h2 : (t - s) * (t + s) = 1 := by linarith
        have h3 : 1 ≤ 2 * t * (t - s) := by nlinarith
        have h4 : 1 * (t * t) ≤ 2 * t * (t - s) * (t * t) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg ht.le ht.le)
        nlinarith [mul_le_mul_of_nonneg_right hst ht.le]
      linarith
  have h := haux M hM
  have : (0 : ℝ) ≤ 2 / Real.sqrt (M : ℝ) := by positivity
  linarith

private lemma prod_le_prod_real {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_cons_self a t)
    have ht0 : ∀ x ∈ t, 0 ≤ f x := fun x hx => hf x (Finset.mem_cons_of_mem hx)
    exact mul_le_mul hag (ih ht0 (fun x hx => hfg x (Finset.mem_cons_of_mem hx)))
      (Finset.prod_nonneg ht0) (ha0.trans hag)

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    have : r - 1 ≠ 0 := by linarith
    have : 1 - r ≠ 0 := by linarith
    field_simp; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)

private lemma exp_ge_sq_and_fourth {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 2 ≤ Real.exp t ∧ t ^ 4 / 24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_zero, Nat.factorial_succ, zero_add] at h
  norm_num at h
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have h4 : 0 ≤ t ^ 4 := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma factorization_le_self (n p : ℕ) (hp : p.Prime) :
    n.factorization p ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : p ^ n.factorization p ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
    have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hp.two_le _
    exact (Nat.lt_two_pow_self.le.trans h2).trans h1

private lemma finite_euler_le (N : ℕ) (σ : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P),
        Real.exp (-σ * Real.log (n : ℝ)) ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1),
        (Real.exp (-σ * Real.log (p : ℝ))) ^ k := by
  induction P using Finset.cons_induction with
  | empty =>
    have hsub : (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      rcases Finset.mem_filter.1 hn with ⟨hnI, hpf⟩
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hnI).1; omega
      have hemp : n.primeFactors = ∅ := Finset.subset_empty.1 hpf
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, hn0⟩
      simp [hemp] at this
    calc _ ≤ ∑ n ∈ ({1} : Finset ℕ), Real.exp (-σ * Real.log (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      _ = 1 := by simp
      _ = _ := by simp
  | cons p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_cons_of_mem hq)
    set S0 := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ s)
    set S1 := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ Finset.cons p s hps)
    set R := Finset.range (N + 1)
    have hsub : S1 ⊆ (R ×ˢ S0).image (fun km => p ^ km.1 * km.2) := by
      intro n hn
      rcases Finset.mem_filter.1 hn with ⟨hnI, hpf⟩
      rcases Finset.mem_Icc.1 hnI with ⟨hn1, hnN⟩
      have hn0 : n ≠ 0 := by omega
      set k := n.factorization p
      set m := n / p ^ k
      have hdvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (pow_pos hp.pos k)
      have hm_le : m ≤ N := (Nat.div_le_self n _).trans hnN
      have hk_le : k < N + 1 :=
        Nat.lt_succ_of_le ((factorization_le_self n p hp).trans hnN)
      have hmpf : m.primeFactors ⊆ s := by
        intro q hq
        rcases Nat.mem_primeFactors.1 hq with ⟨hq', hqm, _⟩
        have hqn : q ∣ n := hmul ▸ dvd_mul_of_dvd_right hqm _
        have hqmem : q ∈ Finset.cons p s hps :=
          hpf (Nat.mem_primeFactors.2 ⟨hq', hqn, hn0⟩)
        rcases Finset.mem_cons.1 hqmem with hqp | hqs
        · exfalso; rw [hqp] at hqm
          have hpk1 : p ^ (k + 1) ∣ n := by
            rw [pow_succ, ← hmul]
            exact mul_dvd_mul_left (p ^ k) hqm
          have := (hp.pow_dvd_iff_le_factorization hn0).1 hpk1
          omega
        · exact hqs
      exact Finset.mem_image.2 ⟨(k, m),
        Finset.mem_product.2 ⟨Finset.mem_range.2 hk_le,
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm_pos, hm_le⟩, hmpf⟩⟩, hmul⟩
    have h1 : ∑ n ∈ S1, Real.exp (-σ * Real.log (n : ℝ)) ≤
        ∑ km ∈ R ×ˢ S0, Real.exp (-σ * Real.log ((p ^ km.1 * km.2 : ℕ) : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans
        (Finset.sum_image_le_of_nonneg (fun _ _ => (Real.exp_pos _).le))
    have h2 : ∑ km ∈ R ×ˢ S0, Real.exp (-σ * Real.log ((p ^ km.1 * km.2 : ℕ) : ℝ)) =
        (∑ k ∈ R, (Real.exp (-σ * Real.log (p : ℝ))) ^ k) *
          (∑ m ∈ S0, Real.exp (-σ * Real.log (m : ℝ))) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (m : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
        exact_mod_cast (show m ≠ 0 by omega)
      have hpk0 : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hpk0 hm0, Real.log_pow,
        ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [Finset.prod_cons]
    exact (h1.trans_eq h2).trans
      (mul_le_mul_of_nonneg_left (ih hs)
        (Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _))

private lemma smooth_bound (N : ℕ) (hN : 1 ≤ N)
    (hu : 2000 ≤ Real.log (Real.log (N : ℝ))) (hLpos : 0 < Real.log (N : ℝ)) :
    let L := Real.log (N : ℝ)
    let u := Real.log L
    let Y := ⌊Real.exp (L / u)⌋₊
    (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y)).card : ℝ) ≤
      2 * (N : ℝ) / u := by
  intro L u Y
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  have hu_pos : 0 < u := by linarith
  have hL_eq : Real.exp u = L := Real.exp_log hLpos
  have hL4 : u ^ 4 / 24 ≤ L := hL_eq ▸ (exp_ge_sq_and_fourth hu_pos.le).2
  have hlu_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlu_ge : 4 ≤ Real.log u := by
    have he4 : Real.exp 4 ≤ u := by
      have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 4
      linarith
    have := Real.log_le_log (Real.exp_pos 4) he4
    rwa [Real.log_exp] at this
  have hLu_ge : 2 ≤ L / u := by
    rw [le_div_iff₀ hu_pos]
    have : 2 * u ≤ u ^ 4 / 24 := by
      have hu2 : 2000 * u ≤ u ^ 2 := by nlinarith
      nlinarith
    linarith
  have hLu_pos : 0 < L / u := by linarith
  set y := Real.exp (L / u)
  have hy_ge : 3 ≤ y := by linarith [Real.add_one_le_exp (L / u)]
  have hY_ge : 2 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hY_le : (Y : ℝ) ≤ y := Nat.floor_le (by linarith)
  set δ := u * Real.log u / L
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    rw [div_le_iff₀ hLpos]
    have h1 : u * Real.log u ≤ u ^ 2 := by nlinarith
    have h2 : 4 * u ^ 2 ≤ u ^ 4 / 24 := by
      have : 96 ≤ u ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    linarith
  set σ := 1 - δ
  have hσ_ge : 3 / 4 ≤ σ := by linarith
  set P := primesUpTo Y
  set B1 := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y)
  have hB1_eq : B1 = (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P) := by
    ext n
    simp only [B1, P, primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.subset_iff]
    constructor
    · rintro ⟨hn, h⟩
      exact ⟨hn, fun p hp =>
        ⟨⟨(Nat.mem_primeFactors.1 hp).1.pos, h p hp⟩, (Nat.mem_primeFactors.1 hp).1⟩⟩
    · rintro ⟨hn, h⟩
      exact ⟨hn, fun p hp => (h hp).1.2⟩
  have hrank : (B1.card : ℝ) ≤
      Real.exp (σ * L) * ∑ n ∈ B1, Real.exp (-σ * Real.log (n : ℝ)) := by
    rw [Finset.mul_sum]
    calc (B1.card : ℝ) = ∑ _n ∈ B1, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ B1, Real.exp (σ * L) * Real.exp (-σ * Real.log (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rcases Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1 with ⟨hn1, hnN⟩
        have hln : Real.log (n : ℝ) ≤ L :=
          Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
  have heul := finite_euler_le N σ P (fun p hp => (Finset.mem_filter.1 hp).2)
  rw [← hB1_eq] at heul
  have hfac : ∀ p ∈ P,
      ∑ k ∈ Finset.range (N + 1), (Real.exp (-σ * Real.log (p : ℝ))) ^ k ≤
        Real.exp (Real.exp (-σ * Real.log (p : ℝ)) +
          3 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ)))) := by
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.1 hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hpR : (0 : ℝ) < p := by linarith
    have hlp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hlp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [Real.log_two_gt_d9]
    set r := Real.exp (-σ * Real.log (p : ℝ))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_le : r ≤ 2 / 3 := by
      have hr4 : r ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have h1 : (4 : ℕ) * (-σ * Real.log (p : ℝ)) ≤ -(3 * Real.log 2) := by
          push_cast; nlinarith [Real.log_two_gt_d9]
        have h2 : Real.exp (-(3 * Real.log 2)) = 1 / 8 := by
          rw [Real.exp_neg, show (3 : ℝ) * Real.log 2 = (3 : ℕ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
          norm_num
        exact (Real.exp_le_exp.2 h1).trans (by rw [h2]; norm_num)
      by_contra hgt
      push Not at hgt
      have : (2 / 3 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hgeom : ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 / (1 - r) :=
      geom_sum_le_inv hr_pos.le (by linarith) _
    have hinv : 1 / (1 - r) ≤ 1 + r + 3 * r ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg r]
    have hr2 : r ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hsq : (r ^ 2) ^ 2 ≤ (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by
        rw [← pow_mul, ← Real.exp_nat_mul]
        have h1 : ((2 * 2 : ℕ) : ℝ) * (-σ * Real.log (p : ℝ)) ≤
            -((3 : ℕ) * Real.log (p : ℝ)) := by push_cast; nlinarith
        have h2 : Real.exp (-((3 : ℕ) * Real.log (p : ℝ))) = 1 / (p : ℝ) ^ 3 := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpR, one_div]
        have h3 : (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 = 1 / (p : ℝ) ^ 3 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hpR.le]; ring
        exact (Real.exp_le_exp.2 h1).trans_eq (by rw [h2, h3])
      have hnn : 0 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by positivity
      nlinarith [sq_nonneg r]
    have hexp : 1 + r + 3 * r ^ 2 ≤ Real.exp (r + 3 * r ^ 2) := by
      linarith [Real.add_one_le_exp (r + 3 * r ^ 2)]
    exact (hgeom.trans (hinv.trans hexp)).trans (Real.exp_le_exp.2 (by linarith))
  have hprod : ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1),
        (Real.exp (-σ * Real.log (p : ℝ))) ^ k ≤
      Real.exp (∑ p ∈ P, (Real.exp (-σ * Real.log (p : ℝ)) +
        3 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))))) := by
    rw [Real.exp_sum]
    exact prod_le_prod_real
      (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _) hfac
  have hsum_r : ∑ p ∈ P, Real.exp (-σ * Real.log (p : ℝ)) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
        ((u - 1) / (L / u)) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.1 hp with ⟨hpI, hp'⟩
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hpy : (p : ℝ) ≤ y :=
      (by exact_mod_cast (Finset.mem_Icc.1 hpI).2 : (p : ℝ) ≤ Y).trans hY_le
    have hlp0 : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have hlp1 : Real.log (p : ℝ) ≤ L / u := by
      have := Real.log_le_log hpR hpy
      rwa [Real.log_exp] at this
    set t := Real.log (p : ℝ) / (L / u)
    have ht0 : 0 ≤ t := div_nonneg hlp0 hLu_pos.le
    have ht1 : t ≤ 1 := (div_le_one hLu_pos).2 hlp1
    have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log u))
      (sub_nonneg.2 ht1) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log hu_pos] at hcvx
    have ht_eq : t * Real.log u = δ * Real.log (p : ℝ) := by
      dsimp [t, δ]; field_simp
    rw [ht_eq] at hcvx
    have hsplit : Real.exp (-σ * Real.log (p : ℝ)) =
        (1 / (p : ℝ)) * Real.exp (δ * Real.log (p : ℝ)) := by
      rw [show -σ * Real.log (p : ℝ) = -Real.log (p : ℝ) + δ * Real.log (p : ℝ) by
        dsimp [σ]; ring, Real.exp_add, Real.exp_neg, Real.exp_log hpR, one_div]
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left hcvx (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have hid : (1 / (p : ℝ)) * (1 - t + t * u) =
        1 / (p : ℝ) + (u - 1) / (L / u) * (Real.log (p : ℝ) / (p : ℝ)) := by
      dsimp [t]; ring
    linarith
  have hsum_sq : ∑ p ∈ P, 3 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) ≤ 6 := by
    rw [← Finset.mul_sum]
    have hsub : P ⊆ Finset.Icc 2 Y := fun p hp =>
      Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hp).2.two_le,
        (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)))
      (fun _ _ _ => by positivity)
    linarith [sum_inv_mul_sqrt Y (by omega)]
  have hlY_pos : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlY_le : Real.log (Y : ℝ) ≤ L / u := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hY_le
    rwa [Real.log_exp] at this
  have hLu_le_L : L / u ≤ L := div_le_self hLpos.le (by linarith)
  have hm2 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ u + 8 := by
    have h1 := mertens_two Y hY_ge
    have h2 : Real.log (Real.log (Y : ℝ)) ≤ u :=
      Real.log_le_log hlY_pos (hlY_le.trans hLu_le_L)
    linarith
  have hm1 : ((u - 1) / (L / u)) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * u := by
    have h1 : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * (L / u) := by
      linarith [mertens_one Y (by omega)]
    have h2 := mul_le_mul_of_nonneg_left h1
      (div_nonneg (by linarith : 0 ≤ u - 1) hLu_pos.le)
    have h3 : (u - 1) / (L / u) * (2 * (L / u)) = 2 * (u - 1) := by
      have hLne : L ≠ 0 := hLpos.ne'; field_simp
    linarith
  have hexp_tot : ∑ p ∈ P, (Real.exp (-σ * Real.log (p : ℝ)) +
      3 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ)))) ≤ 3 * u + 14 := by
    rw [Finset.sum_add_distrib]; linarith
  have hB1_le : (B1.card : ℝ) ≤ (N : ℝ) * Real.exp (-u + 14) := by
    have h1 := hrank.trans (mul_le_mul_of_nonneg_left
      (heul.trans (hprod.trans (Real.exp_le_exp.2 hexp_tot))) (Real.exp_pos _).le)
    rw [← Real.exp_add] at h1
    have hδL : δ * L = u * Real.log u := by dsimp [δ]; exact div_mul_cancel₀ _ hLpos.ne'
    have h2 : σ * L + (3 * u + 14) ≤ L + (-u + 14) := by
      have : σ * L = L - δ * L := by dsimp [σ]; ring
      nlinarith
    have h3 := h1.trans (Real.exp_le_exp.2 h2)
    rwa [Real.exp_add, Real.exp_log hx] at h3
  have htail : Real.exp (-u + 14) ≤ 2 / u := by
    rw [le_div_iff₀ hu_pos]
    have h1 : u - 14 + 1 ≤ Real.exp (u - 14) := Real.add_one_le_exp (u - 14)
    have h2 : Real.exp (-u + 14) * Real.exp (u - 14) = 1 := by
      rw [← Real.exp_add, show -u + 14 + (u - 14) = 0 by ring, Real.exp_zero]
    have h3 : u ≤ 2 * Real.exp (u - 14) := by linarith
    nlinarith [Real.exp_pos (-u + 14)]
  calc (B1.card : ℝ) ≤ (N : ℝ) * (2 / u) :=
        hB1_le.trans (mul_le_mul_of_nonneg_left htail hx.le)
    _ = 2 * (N : ℝ) / u := by ring

private lemma sq_prime_bound (N Y : ℕ) (hY : 1 ≤ Y) :
    (((Finset.Icc 1 N).filter
      (fun n => ∃ p ∈ n.primeFactors, Y < p ∧ p ^ 2 ∣ n)).card : ℝ) ≤
      (N : ℝ) / (Y : ℝ) := by
  set B2 := (Finset.Icc 1 N).filter
    (fun n => ∃ p ∈ n.primeFactors, Y < p ∧ p ^ 2 ∣ n)
  have hsub : B2 ⊆ (Finset.Icc (Y + 1) N).biUnion
      (fun k => (Finset.Icc 1 N).filter (fun n => k ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.1 hn with ⟨hnI, p, hp, hpY, hp2⟩
    rcases Finset.mem_Icc.1 hnI with ⟨hn1, hnN⟩
    have hpN : p ≤ N := (Nat.le_of_dvd hn1 (Nat.mem_primeFactors.1 hp).2.1).trans hnN
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_Icc.2 ⟨by omega, hpN⟩,
      Finset.mem_filter.2 ⟨hnI, hp2⟩⟩
  have hcard : B2.card ≤ ∑ k ∈ Finset.Icc (Y + 1) N, N / k ^ 2 := by
    refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : 0 < k := by have := (Finset.mem_Icc.1 hk).1; omega
    exact card_multiples N (k ^ 2) (pow_pos hk0 2)
  have hR : (B2.card : ℝ) ≤
      (N : ℝ) * ∑ k ∈ Finset.Icc (Y + 1) N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    refine (by exact_mod_cast hcard : (B2.card : ℝ) ≤
      ∑ k ∈ Finset.Icc (Y + 1) N, ((N / k ^ 2 : ℕ) : ℝ)).trans ?_
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : (2 : ℝ) ≤ k := by
      have := (Finset.mem_Icc.1 hk).1; exact_mod_cast (show 2 ≤ k by omega)
    have h1 : ((N / k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : k ^ 2 * (N / k ^ 2) ≤ N := Nat.mul_div_le N (k ^ 2)
      have h' : (k : ℝ) ^ 2 * ((N / k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    calc ((N / k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) * (1 / (k : ℝ) ^ 2) := by
          linarith [mul_one_div (N : ℝ) ((k : ℝ) ^ 2)]
      _ ≤ (N : ℝ) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
  calc (B2.card : ℝ) ≤ (N : ℝ) * (1 / (Y : ℝ)) :=
        hR.trans (mul_le_mul_of_nonneg_left (sum_inv_mul_pred Y N hY) (Nat.cast_nonneg N))
    _ = (N : ℝ) / (Y : ℝ) := mul_one_div _ _

private lemma turan_bound (N : ℕ) :
    let H := ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ)
    ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - H) ^ 2 ≤
      3 * (N : ℝ) * H := by
  intro H
  set P := primesUpTo N
  have homega : ∀ n ∈ Finset.Icc 1 N,
      (n.primeFactors.card : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    rcases Finset.mem_Icc.1 hn with ⟨hn1, hnN⟩
    have heq : n.primeFactors = P.filter (fun p => p ∣ n) := by
      ext p
      simp only [P, primesUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      exact ⟨fun ⟨hp, hpd, _⟩ => ⟨⟨⟨hp.pos, (Nat.le_of_dvd hn1 hpd).trans hnN⟩, hp⟩, hpd⟩,
        fun ⟨⟨_, hp⟩, hpd⟩ => ⟨hp, hpd, by omega⟩⟩
    rw [heq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hsum1 : (N : ℝ) * H - (N : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) := by
    have hsw : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) =
        ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl homega, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
      rw [← card_multiples N p hp0, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    rw [hsw]
    have h1 : ∑ p ∈ P, ((N : ℝ) * (1 / (p : ℝ)) - 1) ≤
        ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
      have hdiv : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ N hp0
      rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hpR]; linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h1
    have hPcard : (P.card : ℝ) ≤ (N : ℝ) := by
      have : P.card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    linarith
  have hsum2 : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 ≤
      (N : ℝ) * H + (N : ℝ) * H ^ 2 := by
    have hsw : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 N,
          if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
      calc _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P, ∑ q ∈ P,
              if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [homega n hn, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by
              by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
        _ = ∑ p ∈ P, ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ P,
              if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    have hle : ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 N,
          (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
        ∑ p ∈ P, ∑ q ∈ P,
          ((if q = p then (N : ℝ) * (1 / (p : ℝ)) else 0) +
            (N : ℝ) * ((1 / (p : ℝ)) * (1 / (q : ℝ)))) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      have hp' : p.Prime := (Finset.mem_filter.1 hp).2
      have hq' : q.Prime := (Finset.mem_filter.1 hq).2
      have hcnt : ∀ d : ℕ, 0 < d →
          (∑ n ∈ Finset.Icc 1 N, if d ∣ n then (1 : ℝ) else 0) ≤ (N : ℝ) / (d : ℝ) := by
        intro d hd
        have he : (∑ n ∈ Finset.Icc 1 N, if d ∣ n then (1 : ℝ) else 0) =
            ((N / d : ℕ) : ℝ) := by
          rw [← card_multiples N d hd, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        rw [he, le_div_iff₀ (by exact_mod_cast hd)]
        have : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.mul_div_le N d
        linarith
      by_cases hqp : q = p
      · rw [hqp]
        simp only [and_self, ↓reduceIte]
        have h1 := hcnt p hp'.pos
        have h2 : (0 : ℝ) ≤ (N : ℝ) * (1 / (p : ℝ) * (1 / (p : ℝ))) := by positivity
        linarith [mul_one_div (N : ℝ) (p : ℝ)]
      · simp only [hqp, ↓reduceIte, zero_add]
        have hcop : Nat.Coprime p q :=
          hp'.coprime_iff_not_dvd.2 fun h =>
            hqp ((hq'.dvd_iff_eq hp'.ne_one).1 h)
        have he : (∑ n ∈ Finset.Icc 1 N, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
            ∑ n ∈ Finset.Icc 1 N, if p * q ∣ n then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hiff : (p ∣ n ∧ q ∣ n) ↔ p * q ∣ n :=
            ⟨fun ⟨a, b⟩ => hcop.mul_dvd_of_dvd_of_dvd a b,
             fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
          simp [hiff]
        rw [he]
        have h1 := hcnt (p * q) (Nat.mul_pos hp'.pos hq'.pos)
        rw [Nat.cast_mul] at h1
        have hid : (N : ℝ) / ((p : ℝ) * (q : ℝ)) =
            (N : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) := by ring
        linarith
    have hrhs : ∑ p ∈ P, ∑ q ∈ P,
          ((if q = p then (N : ℝ) * (1 / (p : ℝ)) else 0) +
            (N : ℝ) * ((1 / (p : ℝ)) * (1 / (q : ℝ)))) =
        (N : ℝ) * H + (N : ℝ) * H ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [show (N : ℝ) * H = ∑ p ∈ P, (N : ℝ) * (1 / (p : ℝ)) from Finset.mul_sum ..]
        refine Finset.sum_congr rfl fun p hp => by simp [hp]
      · simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← sq]
    linarith
  have hexp : ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - H) ^ 2 =
      (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) -
        2 * H * (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) +
        (N : ℝ) * H ^ 2 := by
    have : ∀ n : ℕ, ((n.primeFactors.card : ℝ) - H) ^ 2 =
        (n.primeFactors.card : ℝ) ^ 2 - 2 * H * (n.primeFactors.card : ℝ) + H ^ 2 :=
      fun _ => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

private lemma excess_bound (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((bigOmega n - n.primeFactors.card : ℕ) : ℝ)) ≤ (N : ℝ) := by
  set P := primesUpTo N
  have hnat : ∑ n ∈ Finset.Icc 1 N, (bigOmega n - n.primeFactors.card) =
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 2 N, N / p ^ k := by
    have h1 : ∀ n ∈ Finset.Icc 1 N,
        bigOmega n - n.primeFactors.card =
          ∑ p ∈ P, ∑ k ∈ Finset.Icc 2 N, if p ^ k ∣ n then 1 else 0 := by
      intro n hn
      rcases Finset.mem_Icc.1 hn with ⟨hn1, hnN⟩
      have hn0 : n ≠ 0 := by omega
      have hsub : n.primeFactors ⊆ P := fun p hp =>
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2
          ⟨(Nat.mem_primeFactors.1 hp).1.pos,
           (Nat.le_of_dvd hn1 (Nat.mem_primeFactors.1 hp).2.1).trans hnN⟩,
          (Nat.mem_primeFactors.1 hp).1⟩
      have hdiff : bigOmega n - n.primeFactors.card =
          ∑ p ∈ n.primeFactors, (n.factorization p - 1) := by
        have hadd : (∑ p ∈ n.primeFactors, (n.factorization p - 1)) +
            n.primeFactors.card = bigOmega n := by
          rw [show n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpos : 0 < n.factorization p :=
            Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.1 hp).1 hn0
              (Nat.mem_primeFactors.1 hp).2.1
          omega
        omega
      rw [hdiff, Finset.sum_subset hsub (fun p _ hnp => by
        have : n.factorization p = 0 := by
          rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnp
        simp [this])]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p.Prime := (Finset.mem_filter.1 hp).2
      have hfk : n.factorization p ≤ N := (factorization_le_self n p hp').trans hnN
      rw [← Finset.card_filter]
      have hfeq : (Finset.Icc 2 N).filter (fun k => p ^ k ∣ n) =
          Finset.Icc 2 (n.factorization p) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc,
          hp'.pow_dvd_iff_le_factorization hn0]
        omega
      rw [hfeq, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.card_filter,
      card_multiples N (p ^ k) (pow_pos (Finset.mem_filter.1 hp).2.pos k)]
  rw [← Nat.cast_sum, hnat, Nat.cast_sum]
  have hle : ∑ p ∈ P, ((∑ k ∈ Finset.Icc 2 N, N / p ^ k : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    have hpR : (0 : ℝ) < p := by linarith
    set r : ℝ := 1 / (p : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by rw [div_lt_one hpR]; linarith
    rw [Nat.cast_sum]
    have h1 : ∑ k ∈ Finset.Icc 2 N, ((N / p ^ k : ℕ) : ℝ) ≤
        (N : ℝ) * ∑ k ∈ Finset.Icc 2 N, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hd : (p : ℝ) ^ k * ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.mul_div_le N (p ^ k)
      dsimp [r]; rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have h2 : ∑ k ∈ Finset.Icc 2 N, r ^ k ≤ r ^ 2 / (1 - r) := by
      have hsub : Finset.Icc 2 N ⊆ (Finset.range N).image (fun j => j + 2) := by
        intro k hk
        rcases Finset.mem_Icc.1 hk with ⟨hk2, hkN⟩
        exact Finset.mem_image.2 ⟨k - 2, Finset.mem_range.2 (by omega), by omega⟩
      calc ∑ k ∈ Finset.Icc 2 N, r ^ k
          ≤ ∑ j ∈ Finset.range N, r ^ (j + 2) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => pow_nonneg hr0 _)).trans
              (Finset.sum_image_le_of_nonneg (fun _ _ => pow_nonneg hr0 _))
        _ = r ^ 2 * ∑ j ∈ Finset.range N, r ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
        _ ≤ r ^ 2 * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 N) (sq_nonneg r)
        _ = r ^ 2 / (1 - r) := mul_one_div _ _
    have h3 : r ^ 2 / (1 - r) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      dsimp [r]
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq h3) (Nat.cast_nonneg N))
  have hsub : P ⊆ Finset.Icc 2 N := fun p hp =>
    Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hp).2.two_le,
      (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2⟩
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))
    (fun k hk _ => by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      positivity)).trans (sum_inv_mul_pred 1 N le_rfl)
  rw [Nat.cast_one, div_one] at hsum
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

private lemma card_divisors_le_two_pow (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ bigOmega n := by
  rw [Nat.card_divisors hn]
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1)
      ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
        Finset.prod_le_prod fun p _ => Nat.lt_two_pow_self
    _ = 2 ^ bigOmega n := by rw [Finset.prod_pow_eq_pow_sum]; rfl

private lemma mem_S_prime_dvd_subset_sum {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hS : m * p ∈ S) :
    ∃ s ∈ m.divisors.powerset, p ∣ 1 + ∑ d ∈ s, d := by
  rcases hS with ⟨_, s, hs, hsum⟩
  set s1 := s.filter (fun d => p ∣ d)
  set s2 := s.filter (fun d => ¬ p ∣ d)
  have hs2 : s2 ⊆ m.divisors := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hds, hnpd⟩
    have hdmp : d ∣ m * p := (Nat.mem_divisors.1 (hs hds)).1
    have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.2 hnpd).symm
    exact Nat.mem_divisors.2 ⟨hcop.dvd_of_dvd_mul_right hdmp, hm.ne'⟩
  have hps1 : p ∣ ∑ d ∈ s1, d :=
    Finset.dvd_sum fun d hd => (Finset.mem_filter.1 hd).2
  have hsplit : (∑ d ∈ s1, d) + (∑ d ∈ s2, d) = m * p - 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum]
  have hmp1 : 1 ≤ m * p := Nat.mul_pos hm hp.pos
  have htot : (∑ d ∈ s1, d) + (1 + ∑ d ∈ s2, d) = m * p := by omega
  have hpd : p ∣ (∑ d ∈ s1, d) + (1 + ∑ d ∈ s2, d) := htot ▸ dvd_mul_left p m
  exact ⟨s2, Finset.mem_powerset.2 hs2, (Nat.dvd_add_right hps1).1 hpd⟩

private lemma card_large_primeFactors_le {A N Y : ℕ} {L u : ℝ}
    (hA0 : 0 < A) (hAN : A ≤ N ^ 2)
    (hL : L = Real.log (N : ℝ)) (hu : 0 < u) (hLpos : 0 < L)
    (hY : Y = ⌊Real.exp (L / u)⌋₊) :
    (A.primeFactors.filter (fun p => Y < p)).card ≤ ⌊2 * u⌋₊ := by
  set Q := A.primeFactors.filter (fun p => Y < p)
  set y := Real.exp (L / u)
  refine Nat.le_floor ?_
  have hpow : y ^ Q.card ≤ ((N : ℝ) ^ 2) := by
    have h1 : y ^ Q.card ≤ ∏ p ∈ Q, (p : ℝ) := by
      rw [← Finset.prod_const]
      refine prod_le_prod_real (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
      have hpY : Y + 1 ≤ p := (Finset.mem_filter.1 hp).2
      have hlt : y < (Y : ℝ) + 1 := hY ▸ Nat.lt_floor_add_one y
      have : (Y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpY
      linarith
    have h2 : ∏ p ∈ Q, p ≤ A := by
      have hd1 : ∏ p ∈ Q, p ∣ ∏ p ∈ A.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      exact Nat.le_of_dvd hA0 (hd1.trans (Nat.prod_primeFactors_dvd A))
    have h3 : ∏ p ∈ Q, (p : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [← Nat.cast_prod]; exact_mod_cast h2.trans hAN
    exact h1.trans h3
  have hlog := Real.log_le_log (pow_pos (Real.exp_pos _) _) hpow
  rw [Real.log_pow, Real.log_exp, Real.log_pow, ← hL] at hlog
  push_cast at hlog
  have hmul : (Q.card : ℝ) * L / u ≤ 2 * L := by
    rwa [mul_div_assoc]
  rw [div_le_iff₀ hu] at hmul
  nlinarith

private lemma partialDensity_le (N : ℕ) (hN : 2 ≤ N)
    (hu : 2000 ≤ Real.log (Real.log (N : ℝ))) :
    S.partialDensity Set.univ N ≤ 125 / Real.log (Real.log (N : ℝ)) := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set u := Real.log L
  have hu_pos : 0 < u := by linarith
  have hL_eq : Real.exp u = L := Real.exp_log hLpos
  have hL4 : u ^ 4 / 24 ≤ L := hL_eq ▸ (exp_ge_sq_and_fourth hu_pos.le).2
  set y := Real.exp (L / u)
  set Y := ⌊y⌋₊
  set K := ⌊L / (2 * u)⌋₊
  set W := ⌊(13 / 10 : ℝ) * u⌋₊
  set E := ⌊(1 / 20 : ℝ) * u⌋₊
  have hL2u_ge : 2 * u ^ 2 ≤ L / (2 * u) := by
    rw [le_div_iff₀ (by linarith)]
    have : 96 ≤ u := by linarith
    nlinarith [pow_nonneg hu_pos.le 3]
  have hy_ge_u : 2 * u ≤ y := by
    have h1 : L / u + 1 ≤ y := Real.add_one_le_exp (L / u)
    have h2 : L / (2 * u) ≤ L / u := by
      have : L / u = 2 * (L / (2 * u)) := by field_simp
      linarith [sq_nonneg u]
    nlinarith
  have hY_ge : 1 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hY_half : y / 2 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one y; linarith
  have hY1_gt : y < (Y : ℝ) + 1 := Nat.lt_floor_add_one y
  set B1 := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y)
  set B2 := (Finset.Icc 1 N).filter
    (fun n => ∃ p ∈ n.primeFactors, Y < p ∧ p ^ 2 ∣ n)
  set B3a := (Finset.Icc 1 N).filter (fun n => W < n.primeFactors.card)
  set B3b := (Finset.Icc 1 N).filter
    (fun n => E < bigOmega n - n.primeFactors.card)
  set Mset := (Finset.Icc 1 (N / (Y + 1))).filter (fun m => m.divisors.card ≤ K)
  set B4 := Mset.biUnion fun m => m.divisors.powerset.biUnion fun s =>
    ((1 + ∑ d ∈ s, d).primeFactors.filter (fun p => Y < p)).image (fun p => m * p)
  have hcov : S ∩ Set.Iio N ⊆ ((B1 ∪ B2 ∪ B3a ∪ B3b ∪ B4 : Finset ℕ) : Set ℕ) := by
    intro n ⟨hnS, hnlt⟩
    have hn1 : 1 ≤ n := hnS.1
    have hnN : n ≤ N := le_of_lt hnlt
    have hnI : n ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    simp only [Finset.mem_coe, Finset.mem_union]
    by_cases h1 : ∀ p ∈ n.primeFactors, p ≤ Y
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.2 ⟨hnI, h1⟩))))
    push Not at h1
    rcases h1 with ⟨p, hpf, hpY⟩
    by_cases h2 : p ^ 2 ∣ n
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (Finset.mem_filter.2 ⟨hnI, p, hpf, hpY, h2⟩))))
    by_cases h3a : W < n.primeFactors.card
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.2 ⟨hnI, h3a⟩)))
    by_cases h3b : E < bigOmega n - n.primeFactors.card
    · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hnI, h3b⟩))
    refine Or.inr ?_
    rcases Nat.mem_primeFactors.1 hpf with ⟨hp, hpd, _⟩
    set m := n / p
    have hmp : m * p = n := Nat.div_mul_cancel hpd
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hpd) hp.pos
    have hm_le : m ≤ N / (Y + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : Y + 1 ≤ p := hpY
      nlinarith
    have hOm_le : (bigOmega n : ℝ) ≤ (27 / 20 : ℝ) * u := by
      have hw : (n.primeFactors.card : ℝ) ≤ (13 / 10 : ℝ) * u :=
        (by exact_mod_cast (show n.primeFactors.card ≤ W by omega) :
          (n.primeFactors.card : ℝ) ≤ W).trans (Nat.floor_le (by linarith))
      have he : ((bigOmega n - n.primeFactors.card : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * u :=
        (by exact_mod_cast (show bigOmega n - n.primeFactors.card ≤ E by omega) :
          ((bigOmega n - n.primeFactors.card : ℕ) : ℝ) ≤ E).trans
          (Nat.floor_le (by linarith))
      have hle_nat : bigOmega n ≤ n.primeFactors.card + (bigOmega n - n.primeFactors.card) :=
        by omega
      have hle_R : (bigOmega n : ℝ) ≤
          (n.primeFactors.card : ℝ) + ((bigOmega n - n.primeFactors.card : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hdiv_le : m.divisors.card ≤ K := by
      refine Nat.le_floor ?_
      have hmd : m.divisors.card ≤ n.divisors.card :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 ⟨p, hmp.symm⟩)
      have hnt : (n.divisors.card : ℝ) ≤ (2 : ℝ) ^ bigOmega n := by
        exact_mod_cast card_divisors_le_two_pow n hn0
      have h2eq : (2 : ℝ) ^ bigOmega n = Real.exp ((bigOmega n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hexp1 : (bigOmega n : ℝ) * Real.log 2 ≤ (19 / 20 : ℝ) * u := by
        have hl2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) (bigOmega n), Real.log_two_gt_d9]
      have hexp2 : 2 * u ≤ Real.exp ((1 / 20 : ℝ) * u) := by
        have := (exp_ge_sq_and_fourth (show (0 : ℝ) ≤ (1 / 20 : ℝ) * u by linarith)).1
        nlinarith
      have hprod : Real.exp ((19 / 20 : ℝ) * u) ≤ L / (2 * u) := by
        rw [le_div_iff₀ (by linarith)]
        calc Real.exp ((19 / 20 : ℝ) * u) * (2 * u)
            ≤ Real.exp ((19 / 20 : ℝ) * u) * Real.exp ((1 / 20 : ℝ) * u) :=
              mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
          _ = L := by
              rw [← Real.exp_add,
                show (19 / 20 : ℝ) * u + (1 / 20 : ℝ) * u = u by ring, hL_eq]
      have hmdR : (m.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hmd
      exact hmdR.trans ((hnt.trans_eq h2eq).trans ((Real.exp_le_exp.2 hexp1).trans hprod))
    obtain ⟨s, hs, hpdA⟩ := mem_S_prime_dvd_subset_sum hm1 hp (hmp.symm ▸ hnS)
    exact Finset.mem_biUnion.2 ⟨m,
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm1, hm_le⟩, hdiv_le⟩,
      Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2 ⟨p,
        Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpdA, by omega⟩, hpY⟩,
        hmp⟩⟩⟩
  have hB1 : (B1.card : ℝ) ≤ 2 * (N : ℝ) / u :=
    smooth_bound N (by omega) hu hLpos
  have hB2 : (B2.card : ℝ) ≤ 2 * (N : ℝ) / u := by
    have h1 := sq_prime_bound N Y hY_ge
    have h2 : (N : ℝ) / (Y : ℝ) ≤ (N : ℝ) / u :=
      div_le_div_of_nonneg_left hx.le hu_pos (by linarith)
    have h3 : (N : ℝ) / u ≤ 2 * (N : ℝ) / u := by
      rw [div_le_div_iff_of_pos_right hu_pos]; linarith
    exact h1.trans (h2.trans h3)
  have hB3a : (B3a.card : ℝ) ≤ 100 * (N : ℝ) / u := by
    set H := ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ)
    have hH : H ≤ (11 / 10 : ℝ) * u := by linarith [mertens_two N hN]
    have hmk : (B3a.card : ℝ) * ((1 / 5 : ℝ) * u) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - H) ^ 2 := by
      calc (B3a.card : ℝ) * ((1 / 5 : ℝ) * u) ^ 2
          = ∑ _n ∈ B3a, ((1 / 5 : ℝ) * u) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B3a, ((n.primeFactors.card : ℝ) - H) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hW : W + 1 ≤ n.primeFactors.card := (Finset.mem_filter.1 hn).2
            have hW' : (13 / 10 : ℝ) * u < (n.primeFactors.card : ℝ) :=
              (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hW)
            nlinarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
    have ht := turan_bound N
    rw [le_div_iff₀ hu_pos]
    have h1 : (B3a.card : ℝ) * u ^ 2 ≤ 100 * (N : ℝ) * u := by nlinarith
    nlinarith
  have hB3b : (B3b.card : ℝ) ≤ 20 * (N : ℝ) / u := by
    have hmk : (B3b.card : ℝ) * ((1 / 20 : ℝ) * u) ≤
        ∑ n ∈ Finset.Icc 1 N, ((bigOmega n - n.primeFactors.card : ℕ) : ℝ) := by
      calc (B3b.card : ℝ) * ((1 / 20 : ℝ) * u)
          = ∑ _n ∈ B3b, ((1 / 20 : ℝ) * u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B3b, ((bigOmega n - n.primeFactors.card : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hE : E + 1 ≤ bigOmega n - n.primeFactors.card :=
              (Finset.mem_filter.1 hn).2
            exact ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hE)).le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
    have hex := excess_bound N
    rw [le_div_iff₀ hu_pos]; linarith
  have hB4 : (B4.card : ℝ) ≤ (N : ℝ) / u := by
    have hnat : B4.card ≤ (N / (Y + 1)) * (2 ^ K * ⌊2 * u⌋₊) := by
      calc B4.card
          ≤ ∑ m ∈ Mset, (m.divisors.powerset.biUnion fun s =>
              ((1 + ∑ d ∈ s, d).primeFactors.filter (fun p => Y < p)).image
                (fun p => m * p)).card := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Mset, 2 ^ K * ⌊2 * u⌋₊ := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_filter.1 hm with ⟨hmI, hmK⟩
            rcases Finset.mem_Icc.1 hmI with ⟨hm1, hmN⟩
            have hm_lt : m < N := by
              have h1 : m * (Y + 1) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hmN
              nlinarith
            calc _ ≤ ∑ s ∈ m.divisors.powerset,
                    (((1 + ∑ d ∈ s, d).primeFactors.filter (fun p => Y < p)).image
                      (fun p => m * p)).card := Finset.card_biUnion_le
              _ ≤ ∑ _s ∈ m.divisors.powerset, ⌊2 * u⌋₊ := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  refine Finset.card_image_le.trans ?_
                  have hs' : s ⊆ m.divisors := Finset.mem_powerset.1 hs
                  have hsum_le : ∑ d ∈ s, d ≤ m ^ 2 := by
                    calc ∑ d ∈ s, d ≤ ∑ _d ∈ s, m :=
                          Finset.sum_le_sum fun d hd =>
                            Nat.le_of_dvd hm1 (Nat.mem_divisors.1 (hs' hd)).1
                      _ = s.card * m := by simp
                      _ ≤ m * m := Nat.mul_le_mul_right m
                          ((Finset.card_le_card hs').trans (Nat.card_divisors_le_self m))
                      _ = m ^ 2 := (sq m).symm
                  have hAN : 1 + ∑ d ∈ s, d ≤ N ^ 2 := by
                    have : m + 1 ≤ N := hm_lt; nlinarith
                  exact card_large_primeFactors_le (by omega) hAN
                    rfl hu_pos hLpos rfl
              _ = 2 ^ m.divisors.card * ⌊2 * u⌋₊ := by
                  rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
              _ ≤ 2 ^ K * ⌊2 * u⌋₊ :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hmK)
        _ = Mset.card * (2 ^ K * ⌊2 * u⌋₊) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (N / (Y + 1)) * (2 ^ K * ⌊2 * u⌋₊) := by
            refine Nat.mul_le_mul_right _ ?_
            exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    have hM : ((N / (Y + 1) : ℕ) : ℝ) ≤ (N : ℝ) / y := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      have h1 : ((Y : ℝ) + 1) * ((N / (Y + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.mul_div_le N (Y + 1)
      nlinarith [Nat.cast_nonneg (α := ℝ) (N / (Y + 1))]
    have h2K : (2 : ℝ) ^ K ≤ Real.exp (L / (2 * u)) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ K ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h1 K
        _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (L / (2 * u)) :=
            Real.exp_le_exp.2 (Nat.floor_le (by positivity))
    have h2u : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by linarith)
    have hR : (B4.card : ℝ) ≤
        ((N : ℝ) / y) * (Real.exp (L / (2 * u)) * (2 * u)) := by
      have h0 : (B4.card : ℝ) ≤
          ((N / (Y + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ K * (⌊2 * u⌋₊ : ℝ)) := by
        exact_mod_cast hnat
      exact h0.trans (mul_le_mul hM
        (mul_le_mul h2K h2u (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (by positivity) (by positivity))
    have hy_split : y = Real.exp (L / (2 * u)) * Real.exp (L / (2 * u)) := by
      dsimp [y]; rw [← Real.exp_add]; congr 1; field_simp; ring
    have hexp_ge : 2 * u ^ 2 ≤ Real.exp (L / (2 * u)) := by
      linarith [Real.add_one_le_exp (L / (2 * u))]
    have hsimp : ((N : ℝ) / y) * (Real.exp (L / (2 * u)) * (2 * u)) =
        (N : ℝ) * (2 * u) / Real.exp (L / (2 * u)) := by
      rw [hy_split]; have := (Real.exp_pos (L / (2 * u))).ne'; field_simp
    rw [hsimp] at hR
    refine hR.trans ?_
    rw [div_le_div_iff₀ (Real.exp_pos _) hu_pos]
    nlinarith
  have hnc : (S ∩ Set.Iio N).ncard ≤
      B1.card + B2.card + B3a.card + B3b.card + B4.card := by
    have h1 := Set.ncard_le_ncard hcov (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have u1 := Finset.card_union_le (B1 ∪ B2 ∪ B3a ∪ B3b) B4
    have u2 := Finset.card_union_le (B1 ∪ B2 ∪ B3a) B3b
    have u3 := Finset.card_union_le (B1 ∪ B2) B3a
    have u4 := Finset.card_union_le B1 B2
    omega
  have hIio : (Set.Iio N).ncard = N := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hIio]
  have hncR : ((S ∩ Set.Iio N).ncard : ℝ) ≤ 125 * (N : ℝ) / u := by
    have : ((S ∩ Set.Iio N).ncard : ℝ) ≤
        (B1.card : ℝ) + B2.card + B3a.card + B3b.card + B4.card := by
      exact_mod_cast hnc
    have hsum : 2 * (N : ℝ) / u + 2 * (N : ℝ) / u + 100 * (N : ℝ) / u +
        20 * (N : ℝ) / u + (N : ℝ) / u = 125 * (N : ℝ) / u := by ring
    linarith
  rw [div_le_iff₀ hx]
  calc ((S ∩ Set.Iio N).ncard : ℝ) ≤ 125 * (N : ℝ) / u := hncR
    _ = 125 / u * (N : ℝ) := by ring

private lemma hasDensity_zero : S.HasDensity 0 := by
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hup : Tendsto (fun N : ℕ => (125 : ℝ) / Real.log (Real.log (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hll
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun N => by
      simp only [Set.partialDensity]; positivity
  · filter_upwards [eventually_ge_atTop 2, hll.eventually (eventually_ge_atTop 2000)]
      with N hN hu
    exact partialDensity_le N hN hu

end Proof

/-- Does $\mathcal S$ have positive lower asymptotic density?

Answer: No. The set $\mathcal S$ has asymptotic density zero, so its lower density is zero. -/
theorem mathoverflow_519616 : ¬ 0 < S.lowerDensity := by
  have h0 : S.lowerDensity = 0 := hasDensity_zero.liminf_eq
  linarith

/-- Does $\mathcal S$ have asymptotic density zero?

Answer: Yes. The set $\mathcal S$ has asymptotic density zero. -/
theorem mathoverflow_519616.variants.zero_density : S.HasDensity 0 :=
  hasDensity_zero

end Mathoverflow519616
