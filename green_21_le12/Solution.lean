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

public import Mathlib

/-!
# Ben Green's Open Problem 21

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.21)
- [Ra33] Rado, Richard, *Studien zur Kombinatorik*. Math. Zeit. 36 (1933), 424-480.
- [FoKl06] Fox, Jacob and Kleitman, Daniel, *On Rado's boundedness conjecture*. J. Combin. Theory
  Ser. A 113 (2006), no. 1, 84-100.
- [ElJo23] Ellis, David and Johnson, Robert (editors), *A collection of open problems in
  celebration of Imre Leader's 60th birthday*. arXiv preprint arXiv:2310.18163 (2023).
-/

@[expose] public section

open Finset

namespace Green21

/--
The coefficients $a_1, \dots, a_k$ satisfy **Rado's condition** if $\sum_{i \in I} a_i = 0$ for
some non-empty $I \subseteq [k]$.

For a single homogeneous equation with $k > 0$ nonzero coefficients this is exactly the
criterion of Rado's theorem [Ra33]: $a_1x_1 + \cdots + a_kx_k = 0$ is partition regular if and
only if the coefficients satisfy it. (With a zero coefficient the condition holds trivially, but
e.g. $0 \cdot x_1 + x_2 = 0$ has no solution in positive integers.)
-/
def RadoCondition {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0

/--
$c(a_1, \dots, a_k)$, the least number of colours required in order to colour $\mathbb{N}$ so
that there is no monochromatic solution to $a_1x_1 + \cdots + a_kx_k = 0$.

The solutions $x_i$ are required to be *positive*, as in [FoKl06]: were $0$ admitted then
$x_1 = \cdots = x_k = 0$ would be a monochromatic solution for every colouring, and no number of
colours would ever suffice. The $x_i$ are not required to be distinct.

When the coefficients do not satisfy `RadoCondition`, Rado's theorem [Ra33] guarantees that some
finite colouring has no monochromatic solution, so the set below is non-empty and this `sInf` is
a genuine minimum.
-/
noncomputable def minColours {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0}


/-! ### Section 1: Explicit Colouring Witness Predicates, Invariance & Normalization -/

private def HasColouring {k : ℕ} (a : Fin k → ℤ) (r : ℕ) : Prop :=
  ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0

private lemma HasColouring.mono {k r₁ r₂ : ℕ} {a : Fin k → ℤ}
    (h : HasColouring a r₁) (hle : r₁ ≤ r₂) : HasColouring a r₂ := by
  obtain ⟨col, hcol⟩ := h
  exact ⟨fun n => Fin.castLE hle (col n), fun x hx hc =>
    hcol x hx fun i j => Fin.ext (congrArg (Fin.val : Fin r₂ → ℕ) (hc i j))⟩

private lemma HasColouring.comp_equiv {k r : ℕ} (a : Fin k → ℤ) (e : Equiv.Perm (Fin k)) :
    HasColouring (a ∘ e) r ↔ HasColouring a r := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun x hx hc hsum => hcol (x ∘ e) (fun i => hx (e i)) (fun i j => hc (e i) (e j)) ?_⟩
    have := Equiv.sum_comp e (fun i => a i * (x i : ℤ))
    simpa [Function.comp] using this.trans hsum
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun x hx hc hsum =>
      hcol (x ∘ e.symm) (fun i => hx (e.symm i)) (fun i j => hc (e.symm i) (e.symm j)) ?_⟩
    have := Equiv.sum_comp e.symm (fun i => a (e i) * (x i : ℤ))
    simpa [Function.comp] using this.trans hsum

private lemma HasColouring.smul_ne_zero {k r : ℕ} (a : Fin k → ℤ) {g : ℤ} (hg : g ≠ 0) :
    HasColouring (fun i => g * a i) r ↔ HasColouring a r := by
  constructor <;> rintro ⟨col, hcol⟩ <;> refine ⟨col, fun x hx hc hsum => hcol x hx hc ?_⟩
  · have hm : ∑ i, g * a i * (x i : ℤ) = g * ∑ i, a i * (x i : ℤ) := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [hm, hsum, mul_zero]
  · have hm : ∑ i, g * a i * (x i : ℤ) = g * ∑ i, a i * (x i : ℤ) := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [hm] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hg

private lemma hasColouring_one_of_same_sign {a : Fin 3 → ℤ}
    (h : (∀ i, 0 < a i) ∨ (∀ i, a i < 0)) : HasColouring a 1 := by
  refine ⟨fun _ => 0, fun x hx _ hsum => ?_⟩
  rw [Fin.sum_univ_three] at hsum
  have hx0 : (0 : ℤ) < x 0 := Int.natCast_pos.mpr (hx 0)
  have hx1 : (0 : ℤ) < x 1 := Int.natCast_pos.mpr (hx 1)
  have hx2 : (0 : ℤ) < x 2 := Int.natCast_pos.mpr (hx 2)
  rcases h with hpos | hneg
  · have := mul_pos (hpos 0) hx0
    have := mul_pos (hpos 1) hx1
    have := mul_pos (hpos 2) hx2
    linarith
  · have := mul_neg_of_neg_of_pos (hneg 0) hx0
    have := mul_neg_of_neg_of_pos (hneg 1) hx1
    have := mul_neg_of_neg_of_pos (hneg 2) hx2
    linarith

private lemma normalize_non_rado_witness (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    HasColouring a 1 ∨
    ∃ a₀ b₀ c₀ : ℕ, 0 < a₀ ∧ 0 < b₀ ∧ 0 < c₀ ∧
      Nat.gcd (Nat.gcd a₀ b₀) c₀ = 1 ∧
      a₀ ≠ c₀ ∧ b₀ ≠ c₀ ∧ a₀ + b₀ ≠ c₀ ∧
      ∀ r : ℕ, HasColouring a r ↔ HasColouring ![(a₀ : ℤ), (b₀ : ℤ), -(c₀ : ℤ)] r := by
  have hne : ∀ i : Fin 3, a i ≠ 0 := fun i h =>
    ha ⟨{i}, Finset.singleton_nonempty i, by simpa using h⟩
  have hpair : ∀ i j : Fin 3, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij h
    apply ha ⟨{i, j}, by simp, ?_⟩
    rw [Finset.sum_pair hij]; exact h
  have hall : a 0 + a 1 + a 2 ≠ 0 := by
    intro h
    apply ha ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    rw [Fin.sum_univ_three]; exact h
  by_cases hsame : (∀ i, 0 < a i) ∨ (∀ i, a i < 0)
  · exact Or.inl (hasColouring_one_of_same_sign hsame)
  · right
    have hex : ∃ (e : Equiv.Perm (Fin 3)) (s : ℤ), (s = 1 ∨ s = -1) ∧
        0 < s * a (e 0) ∧ 0 < s * a (e 1) ∧ s * a (e 2) < 0 := by
      rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;>
      rcases lt_or_gt_of_ne (hne 1) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne 2) with h2 | h2
      · exfalso; apply hsame; right; intro i; fin_cases i <;> assumption
      · exact ⟨Equiv.refl _, -1, Or.inr rfl, by simpa using neg_pos.mpr h0,
          by simpa using neg_pos.mpr h1, by simpa using neg_neg_of_pos h2⟩
      · refine ⟨Equiv.swap (1 : Fin 3) 2, -1, Or.inr rfl, ?_, ?_, ?_⟩
        · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]; omega
        · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]; omega
        · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]; omega
      · refine ⟨Equiv.swap (0 : Fin 3) 2, 1, Or.inl rfl, ?_, ?_, ?_⟩
        · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide]; omega
        · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]; omega
        · rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]; omega
      · refine ⟨Equiv.swap (0 : Fin 3) 2, -1, Or.inr rfl, ?_, ?_, ?_⟩
        · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide]; omega
        · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]; omega
        · rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]; omega
      · refine ⟨Equiv.swap (1 : Fin 3) 2, 1, Or.inl rfl, ?_, ?_, ?_⟩
        · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]; omega
        · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]; omega
        · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]; omega
      · exact ⟨Equiv.refl _, 1, Or.inl rfl, by simpa using h0,
          by simpa using h1, by simpa using h2⟩
      · exfalso; apply hsame; left; intro i; fin_cases i <;> assumption
    obtain ⟨e, s, hs, h0pos, h1pos, h2neg⟩ := hex
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
    let A := (s * a (e 0)).natAbs
    let B := (s * a (e 1)).natAbs
    let C := (s * a (e 2)).natAbs
    have hA : 0 < A := Int.natAbs_pos.mpr (ne_of_gt h0pos)
    have hB : 0 < B := Int.natAbs_pos.mpr (ne_of_gt h1pos)
    have hC : 0 < C := Int.natAbs_pos.mpr (ne_of_lt h2neg)
    have hAz : (A : ℤ) = s * a (e 0) := by rcases Int.natAbs_eq (s * a (e 0)) with h | h <;> omega
    have hBz : (B : ℤ) = s * a (e 1) := by rcases Int.natAbs_eq (s * a (e 1)) with h | h <;> omega
    have hCz : -(C : ℤ) = s * a (e 2) := by rcases Int.natAbs_eq (s * a (e 2)) with h | h <;> omega
    let g := Nat.gcd (Nat.gcd A B) C
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hC
    let a₀ := A / g
    let b₀ := B / g
    let c₀ := C / g
    have hdgA : g ∣ A := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hdgB : g ∣ B := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hdgC : g ∣ C := Nat.gcd_dvd_right _ _
    have hga : g * a₀ = A := Nat.mul_div_cancel' hdgA
    have hgb : g * b₀ = B := Nat.mul_div_cancel' hdgB
    have hgc : g * c₀ = C := Nat.mul_div_cancel' hdgC
    have ha₀ : 0 < a₀ := by
      rcases Nat.eq_zero_or_pos a₀ with h0 | hp
      · rw [h0, mul_zero] at hga; omega
      · exact hp
    have hb₀ : 0 < b₀ := by
      rcases Nat.eq_zero_or_pos b₀ with h0 | hp
      · rw [h0, mul_zero] at hgb; omega
      · exact hp
    have hc₀ : 0 < c₀ := by
      rcases Nat.eq_zero_or_pos c₀ with h0 | hp
      · rw [h0, mul_zero] at hgc; omega
      · exact hp
    have hgcd1 : Nat.gcd (Nat.gcd a₀ b₀) c₀ = 1 := by
      have hmul : g * Nat.gcd (Nat.gcd a₀ b₀) c₀ = g := by
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, hga, hgb, hgc]
      exact Nat.eq_of_mul_eq_mul_left hg (by simpa using hmul)
    have hac : a₀ ≠ c₀ := by
      intro heq
      have hAC : A = C := by rw [← hga, ← hgc, heq]
      have hsum0 : s * (a (e 0) + a (e 2)) = 0 := by linarith
      exact hpair (e 0) (e 2) (fun h => by have := e.injective h; contradiction)
        ((mul_eq_zero.mp hsum0).resolve_left hs_ne)
    have hbc : b₀ ≠ c₀ := by
      intro heq
      have hBC : B = C := by rw [← hgb, ← hgc, heq]
      have hsum0 : s * (a (e 1) + a (e 2)) = 0 := by linarith
      exact hpair (e 1) (e 2) (fun h => by have := e.injective h; contradiction)
        ((mul_eq_zero.mp hsum0).resolve_left hs_ne)
    have habc : a₀ + b₀ ≠ c₀ := by
      intro heq
      have hABC : A + B = C := by rw [← hga, ← hgb, ← hgc, ← mul_add, heq]
      have hsum0 : s * (a (e 0) + a (e 1) + a (e 2)) = 0 := by linarith
      have hperm : a (e 0) + a (e 1) + a (e 2) = a 0 + a 1 + a 2 := by
        have := Equiv.sum_comp e a
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
        exact this
      rw [hperm] at hsum0
      exact hall ((mul_eq_zero.mp hsum0).resolve_left hs_ne)
    have hvec : (fun i => (g : ℤ) * (![(a₀ : ℤ), (b₀ : ℤ), -(c₀ : ℤ)]) i) =
        fun i => s * (a ∘ e) i := by
      ext i
      have hga_z : (g : ℤ) * (a₀ : ℤ) = (A : ℤ) := by exact_mod_cast hga
      have hgb_z : (g : ℤ) * (b₀ : ℤ) = (B : ℤ) := by exact_mod_cast hgb
      have hgc_z : (g : ℤ) * (c₀ : ℤ) = (C : ℤ) := by exact_mod_cast hgc
      fin_cases i
      · simp [hga_z, hAz]
      · simp [hgb_z, hBz]
      · simp [mul_neg, hgc_z, hCz]
    have hmc : ∀ r : ℕ, HasColouring a r ↔ HasColouring ![(a₀ : ℤ), (b₀ : ℤ), -(c₀ : ℤ)] r := by
      intro r
      calc HasColouring a r ↔ HasColouring (a ∘ e) r := (HasColouring.comp_equiv a e).symm
        _ ↔ HasColouring (fun i => s * (a ∘ e) i) r := (HasColouring.smul_ne_zero (a ∘ e) hs_ne).symm
        _ ↔ HasColouring (fun i => (g : ℤ) * (![(a₀ : ℤ), (b₀ : ℤ), -(c₀ : ℤ)]) i) r := by rw [hvec]
        _ ↔ HasColouring ![(a₀ : ℤ), (b₀ : ℤ), -(c₀ : ℤ)] r :=
            HasColouring.smul_ne_zero _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg))
    exact ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hgcd1, hac, hbc, habc, hmc⟩

/-! ### Section 2: `p`-adic `4 × 3 = 12`-Colouring Engine -/

private lemma not_sum_eq_zero_of_distinct_padicVal {p : ℕ} (hp : p.Prime)
    {t : Fin 3 → ℤ} (ht : ∀ i, t i ≠ 0)
    (hinj : Function.Injective fun i => padicValNat p (t i).natAbs)
    (hsum : ∑ i, t i = 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let v : Fin 3 → ℕ := fun i => padicValNat p (t i).natAbs
  have hkill : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → v i < v j → v i < v k → False := by
    intro i j k hij hik hjk hltj hltk
    have hdj : ((p ^ (v i + 1) : ℕ) : ℤ) ∣ t j :=
      Int.natCast_dvd.mpr ((pow_dvd_pow p (Nat.succ_le_of_lt hltj)).trans pow_padicValNat_dvd)
    have hdk : ((p ^ (v i + 1) : ℕ) : ℤ) ∣ t k :=
      Int.natCast_dvd.mpr ((pow_dvd_pow p (Nat.succ_le_of_lt hltk)).trans pow_padicValNat_dvd)
    have hti : t i = -(t j + t k) := by
      rw [Fin.sum_univ_three] at hsum
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    have hdi : ((p ^ (v i + 1) : ℕ) : ℤ) ∣ t i := by
      rw [hti]; exact (dvd_add hdj hdk).neg_right
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr (ht i)) (Int.natCast_dvd.mp hdi)
  have h01 : v 0 ≠ v 1 := fun h => by have := hinj h; contradiction
  have h02 : v 0 ≠ v 2 := fun h => by have := hinj h; contradiction
  have h12 : v 1 ≠ v 2 := fun h => by have := hinj h; contradiction
  rcases lt_or_gt_of_ne h01 with hlt01 | hlt10
  · rcases lt_or_gt_of_ne h02 with hlt02 | hlt20
    · exact hkill 0 1 2 (by decide) (by decide) (by decide) hlt01 hlt02
    · exact hkill 2 0 1 (by decide) (by decide) (by decide) hlt20 (lt_trans hlt20 hlt01)
  · rcases lt_or_gt_of_ne h12 with hlt12 | hlt21
    · exact hkill 1 0 2 (by decide) (by decide) (by decide) hlt10 hlt12
    · exact hkill 2 0 1 (by decide) (by decide) (by decide) (lt_trans hlt21 hlt10) hlt21

private lemma hasColouring_eight_of_distinct_padicVal {a : Fin 3 → ℤ}
    (ha : ∀ i, a i ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdist : Function.Injective fun i => padicValNat p (a i).natAbs) :
    HasColouring a 8 := by
  have : Fact p.Prime := ⟨hp⟩
  let v : Fin 3 → ℕ := fun i => padicValNat p (a i).natAbs
  have hne : ∀ i j : Fin 3, i ≠ j → v i ≠ v j := fun i j hij h => hij (hdist h)
  have hsort : ∃ e : Equiv.Perm (Fin 3), v (e 0) < v (e 1) ∧ v (e 1) < v (e 2) := by
    rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h01 | h10
    · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with h12 | h21
      · exact ⟨Equiv.refl _, h01, h12⟩
      · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h20
        · refine ⟨Equiv.swap (1 : Fin 3) 2, ?_, ?_⟩
          · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
                show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]; exact h02
          · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
                show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]; exact h21
        · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
          refine ⟨e, ?_, ?_⟩
          · rw [show e 0 = 2 by decide, show e 1 = 0 by decide]; exact h20
          · rw [show e 1 = 0 by decide, show e 2 = 1 by decide]; exact h01
    · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h20
      · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_, ?_⟩
        · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
              show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide]; exact h10
        · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
              show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]; exact h02
      · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with h12 | h21
        · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
          refine ⟨e, ?_, ?_⟩
          · rw [show e 0 = 1 by decide, show e 1 = 2 by decide]; exact h12
          · rw [show e 1 = 2 by decide, show e 2 = 0 by decide]; exact h20
        · refine ⟨Equiv.swap (0 : Fin 3) 2, ?_, ?_⟩
          · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide,
                show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]; exact h21
          · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
                show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]; exact h10
  obtain ⟨e, he01, he12⟩ := hsort
  let d₁ := v (e 1) - v (e 0)
  let d₂ := v (e 2) - v (e 1)
  let d₃ := d₁ + d₂
  have hd₁ : 0 < d₁ := Nat.sub_pos_of_lt he01
  have hd₂ : 0 < d₂ := Nat.sub_pos_of_lt he12
  have hd₃ : 0 < d₃ := by omega
  let col : ℕ → Fin 8 := fun n =>
    ⟨4 * ((padicValNat p n / d₁) % 2) + 2 * ((padicValNat p n / d₂) % 2) +
      ((padicValNat p n / d₃) % 2), by omega⟩
  refine ⟨col, fun x hx hc hsum => ?_⟩
  let t : Fin 3 → ℤ := fun i => a (e i) * (x (e i) : ℤ)
  have ht_ne : ∀ i, t i ≠ 0 := fun i =>
    mul_ne_zero (ha (e i)) (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hx (e i))))
  have hsum_t : ∑ i, t i = 0 := by
    have := Equiv.sum_comp e (fun i => a i * (x i : ℤ))
    simpa [t] using this.trans hsum
  have hw_eq : ∀ i, padicValNat p (t i).natAbs = v (e i) + padicValNat p (x (e i)) := by
    intro i; dsimp only [t, v]
    rw [Int.natAbs_mul, Int.natAbs_natCast,
      padicValNat.mul (Int.natAbs_ne_zero.mpr (ha (e i))) (Nat.ne_of_gt (hx (e i)))]
  have hbits : ∀ i j : Fin 3,
      (padicValNat p (x (e i)) / d₁) % 2 = (padicValNat p (x (e j)) / d₁) % 2 ∧
      (padicValNat p (x (e i)) / d₂) % 2 = (padicValNat p (x (e j)) / d₂) % 2 ∧
      (padicValNat p (x (e i)) / d₃) % 2 = (padicValNat p (x (e j)) / d₃) % 2 := by
    intro i j
    have hval := congrArg Fin.val (hc (e i) (e j))
    dsimp only [col] at hval
    omega
  have hw_inj : Function.Injective fun i => padicValNat p (t i).natAbs := by
    intro i j hij
    dsimp only at hij
    by_contra hne_ij
    have hbij : v (e i) + padicValNat p (x (e i)) = v (e j) + padicValNat p (x (e j)) := by
      rwa [hw_eq i, hw_eq j] at hij
    obtain ⟨hb1, hb2, hb3⟩ := hbits i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact hne_ij rfl
    · have hadd : padicValNat p (x (e 0)) = padicValNat p (x (e 1)) + d₁ := by omega
      rw [hadd, Nat.add_div_right _ hd₁] at hb1; omega
    · have hadd : padicValNat p (x (e 0)) = padicValNat p (x (e 2)) + d₃ := by omega
      rw [hadd, Nat.add_div_right _ hd₃] at hb3; omega
    · have hadd : padicValNat p (x (e 0)) = padicValNat p (x (e 1)) + d₁ := by omega
      rw [hadd, Nat.add_div_right _ hd₁] at hb1; omega
    · exact hne_ij rfl
    · have hadd : padicValNat p (x (e 1)) = padicValNat p (x (e 2)) + d₂ := by omega
      rw [hadd, Nat.add_div_right _ hd₂] at hb2; omega
    · have hadd : padicValNat p (x (e 0)) = padicValNat p (x (e 2)) + d₃ := by omega
      rw [hadd, Nat.add_div_right _ hd₃] at hb3; omega
    · have hadd : padicValNat p (x (e 1)) = padicValNat p (x (e 2)) + d₂ := by omega
      rw [hadd, Nat.add_div_right _ hd₂] at hb2; omega
    · exact hne_ij rfl
  exact not_sum_eq_zero_of_distinct_padicVal hp ht_ne hw_inj hsum_t

private lemma exists_three_colouring_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (r : G) (hr : r ≠ 1) :
    ∃ φ : G → Fin 3, ∀ u : G, φ (r * u) ≠ φ u := by
  classical
  let H : Subgroup G := Subgroup.zpowers r
  let n : ℕ := orderOf r
  have hn_pos : 0 < n := orderOf_pos r
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    exact hr (orderOf_eq_one_iff.mp hn1)
  let rep : G → G := fun u => Quotient.out (QuotientGroup.mk u : G ⧸ H)
  have hrep_mem : ∀ u : G, ∃ k : ℕ, k < n ∧ r ^ k = u * (rep u)⁻¹ := by
    intro u
    have hq : (QuotientGroup.mk (rep u) : G ⧸ H) = QuotientGroup.mk u := Quotient.out_eq _
    have hmem : (rep u)⁻¹ * u ∈ H := (QuotientGroup.eq).mp hq
    rw [mul_comm] at hmem
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hmod_nonneg : 0 ≤ m % (n : ℤ) :=
      Int.emod_nonneg m (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn_pos))
    have hmod_lt : (m % (n : ℤ)).toNat < n := by
      have hlt := Int.emod_lt_of_pos m (by exact_mod_cast hn_pos : (0 : ℤ) < n)
      omega
    refine ⟨(m % (n : ℤ)).toNat, hmod_lt, ?_⟩
    calc r ^ ((m % (n : ℤ)).toNat)
        = r ^ (m % (n : ℤ)) := by rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
      _ = r ^ m := zpow_mod_orderOf r m
      _ = u * (rep u)⁻¹ := hm
  let exp : G → ℕ := fun u => Classical.choose (hrep_mem u)
  have hexp_lt : ∀ u : G, exp u < n := fun u => (Classical.choose_spec (hrep_mem u)).1
  have hexp_eq : ∀ u : G, r ^ exp u = u * (rep u)⁻¹ :=
    fun u => (Classical.choose_spec (hrep_mem u)).2
  let c : ℕ → Fin 3 := fun k =>
    if k = n - 1 then ⟨2, by decide⟩ else ⟨k % 2, by omega⟩
  refine ⟨fun u => c (exp u), fun u hfeq => ?_⟩
  have hrep_ru : rep (r * u) = rep u := by
    dsimp only [rep]; congr 1
    apply (QuotientGroup.eq).mpr
    have : (r * u)⁻¹ * u = r⁻¹ := by
      rw [mul_inv_rev, mul_assoc, mul_comm r⁻¹ u, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [this]; exact Subgroup.inv_mem H (Subgroup.mem_zpowers r)
  have hpow_eq : r ^ exp (r * u) = r ^ (exp u + 1) := by
    rw [hexp_eq (r * u), hrep_ru, pow_succ', hexp_eq u, mul_assoc]
  have hmod_eq : exp (r * u) % n = (exp u + 1) % n := pow_inj_mod.mp hpow_eq
  have hexp_ru : exp (r * u) = (exp u + 1) % n := by
    rw [← Nat.mod_eq_of_lt (hexp_lt (r * u)), hmod_eq]
  have hval : (c (exp (r * u))).val = (c (exp u)).val := congrArg Fin.val hfeq
  rw [hexp_ru] at hval
  have hlt_u := hexp_lt u
  dsimp only [c] at hval
  by_cases h1 : exp u = n - 1
  · have hsucc : (exp u + 1) % n = 0 := by
      rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    rw [hsucc, h1] at hval
    have h0ne : (0 : ℕ) ≠ n - 1 := by omega
    simp only [h0ne, ↓reduceIte] at hval
    omega
  · have hsucc : (exp u + 1) % n = exp u + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hsucc] at hval
    by_cases h2 : exp u + 1 = n - 1
    · simp only [h1, h2, ↓reduceIte] at hval; omega
    · simp only [h1, h2, ↓reduceIte] at hval; omega

private lemma strip_coprime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    Nat.Coprime (n / p ^ padicValNat p n) (p ^ m) := by
  have : Fact p.Prime := ⟨hp⟩
  refine Nat.Coprime.pow_right m ?_
  rw [Nat.coprime_comm]
  refine hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ => ?_
  have hmul : p ^ padicValNat p n * (n / p ^ padicValNat p n) = n :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdvd_succ : p ^ (padicValNat p n + 1) ∣ n := ⟨k, by
    calc n = p ^ padicValNat p n * (n / p ^ padicValNat p n) := hmul.symm
      _ = p ^ padicValNat p n * (p * k) := by rw [hk]
      _ = p ^ (padicValNat p n + 1) * k := by rw [pow_succ]; ring⟩
  exact pow_succ_padicValNat_not_dvd (Nat.ne_of_gt hn) hdvd_succ

private lemma int_strip_isUnit_zmod_pow {p : ℕ} (hp : p.Prime) (m : ℕ) {a : ℤ} (ha : a ≠ 0) :
    IsUnit ((a / ((p ^ padicValNat p a.natAbs : ℕ) : ℤ) : ℤ) : ZMod (p ^ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ (p ∣ (a / ((p ^ padicValNat p a.natAbs : ℕ) : ℤ)).natAbs) := by
    intro hdvd
    obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr hdvd
    have ha_eq : a = ((p ^ padicValNat p a.natAbs : ℕ) : ℤ) *
        (a / ((p ^ padicValNat p a.natAbs : ℕ) : ℤ)) :=
      (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr pow_padicValNat_dvd)).symm
    have hdvd_succ : ((p ^ (padicValNat p a.natAbs + 1) : ℕ) : ℤ) ∣ a := ⟨k, by
      calc a = ((p ^ padicValNat p a.natAbs : ℕ) : ℤ) *
              (a / ((p ^ padicValNat p a.natAbs : ℕ) : ℤ)) := ha_eq
        _ = ((p ^ padicValNat p a.natAbs : ℕ) : ℤ) * ((p : ℤ) * k) := by rw [hk]
        _ = ((p ^ (padicValNat p a.natAbs + 1) : ℕ) : ℤ) * k := by push_cast [pow_succ]; ring⟩
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr ha) (Int.natCast_dvd.mp hdvd_succ)
  have hcop : Nat.Coprime (a / ((p ^ padicValNat p a.natAbs : ℕ) : ℤ)).natAbs (p ^ m) :=
    Nat.Coprime.pow_right m (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hndvd))
  have hu_nat : IsUnit (((a / ((p ^ padicValNat p a.natAbs : ℕ) : ℤ)).natAbs : ℕ) : ZMod (p ^ m)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq (a / ((p ^ padicValNat p a.natAbs : ℕ) : ℤ)) with hpos | hneg
  · rw [hpos]; simpa using hu_nat
  · rw [hneg]; simpa using hu_nat.neg

/-- Core `4 × 3 = 12` higher-power `p`-adic product engine: pairs `slot : ℕ → Fin 4`
    with a 3-colouring `φ : (ZMod (p ^ m))ˣ → Fin 3` avoiding `r = -s₀/s₁`. -/
private lemma hasColouring_twelve_of_prod_higher_padic {p m : ℕ}
    (hp : p.Prime)
    {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hv01 : padicValNat p a₀.natAbs = padicValNat p a₁.natAbs)
    (slot : ℕ → Fin 4)
    (hsep : ∀ e₀ e₂ : ℕ, slot e₀ = slot e₂ →
      padicValNat p a₀.natAbs + e₀ ≠ padicValNat p a₂.natAbs + e₂)
    (hgap : ∀ e₀ e₂ : ℕ, slot e₀ = slot e₂ →
      padicValNat p a₀.natAbs + e₀ < padicValNat p a₂.natAbs + e₂ →
      padicValNat p a₀.natAbs + e₀ + m ≤ padicValNat p a₂.natAbs + e₂)
    (hndvd : ¬ ((p ^ (padicValNat p a₀.natAbs + m) : ℕ) : ℤ) ∣ (a₀ + a₁)) :
    HasColouring ![a₀, a₁, a₂] 12 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let v₀ := padicValNat p a₀.natAbs
  let v₂ := padicValNat p a₂.natAbs
  let s₀ : ℤ := a₀ / ((p ^ v₀ : ℕ) : ℤ)
  let s₁ : ℤ := a₁ / ((p ^ v₀ : ℕ) : ℤ)
  have ha0_eq : a₀ = ((p ^ v₀ : ℕ) : ℤ) * s₀ :=
    (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr pow_padicValNat_dvd)).symm
  have ha1_eq : a₁ = ((p ^ v₀ : ℕ) : ℤ) * s₁ :=
    (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr
      (by rw [show v₀ = padicValNat p a₁.natAbs from hv01]; exact pow_padicValNat_dvd))).symm
  have hs0_u : IsUnit (s₀ : ZMod (p ^ m)) := int_strip_isUnit_zmod_pow hp m ha₀
  have hs1_u : IsUnit (s₁ : ZMod (p ^ m)) := by
    simpa [s₁, v₀, hv01] using int_strip_isUnit_zmod_pow hp m ha₁
  obtain ⟨u₀, hu₀⟩ := hs0_u
  obtain ⟨u₁, hu₁⟩ := hs1_u
  let r : (ZMod (p ^ m))ˣ := -(u₀ * u₁⁻¹)
  have hr_eq : (s₀ : ZMod (p ^ m)) + (s₁ : ZMod (p ^ m)) * (r : ZMod (p ^ m)) = 0 := by
    rw [← hu₀, ← hu₁]
    simp only [r, Units.val_neg, Units.val_mul, mul_neg]
    have hmul : (u₁ : ZMod (p ^ m)) * ((u₀ : ZMod (p ^ m)) * ((u₁⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) =
        (u₀ : ZMod (p ^ m)) := by
      rw [mul_comm (u₀ : ZMod (p ^ m)), ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
    rw [hmul, add_neg_cancel]
  have hr_ne : r ≠ 1 := by
    intro hr1
    rw [hr1, Units.val_one, mul_one] at hr_eq
    have hcast : ((s₀ + s₁ : ℤ) : ZMod (p ^ m)) = 0 := by simpa using hr_eq
    have hdvd_s : ((p ^ m : ℕ) : ℤ) ∣ (s₀ + s₁) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (s₀ + s₁) (p ^ m)).mp hcast
    obtain ⟨k, hk⟩ := hdvd_s
    apply hndvd
    refine ⟨k, ?_⟩
    calc a₀ + a₁ = ((p ^ v₀ : ℕ) : ℤ) * (s₀ + s₁) := by rw [ha0_eq, ha1_eq]; ring
      _ = ((p ^ v₀ : ℕ) : ℤ) * (((p ^ m : ℕ) : ℤ) * k) := by rw [hk]
      _ = ((p ^ (v₀ + m) : ℕ) : ℤ) * k := by push_cast [pow_add]; ring
  obtain ⟨φ, hφ⟩ := exists_three_colouring_of_ne_one r hr_ne
  let strip : ℕ → ℕ := fun n => n / p ^ padicValNat p n
  let unitOfPos : ∀ n : ℕ, 0 < n → (ZMod (p ^ m))ˣ := fun n hn =>
    ((ZMod.isUnit_iff_coprime (strip n) (p ^ m)).mpr (strip_coprime_pow hp m hn)).unit
  have hunit_val : ∀ (n : ℕ) (hn : 0 < n), ((unitOfPos n hn : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
      (strip n : ZMod (p ^ m)) := fun _ _ => rfl
  let col : ℕ → Fin 12 := fun n =>
    if hn : 0 < n then
      ⟨3 * (slot (padicValNat p n)).val + (φ (unitOfPos n hn)).val, by
        have := (slot (padicValNat p n)).isLt
        have := (φ (unitOfPos n hn)).isLt
        omega⟩
    else ⟨0, by decide⟩
  refine ⟨col, fun x hx hc hsum => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hsum
  have hpair_eq : ∀ i j : Fin 3,
      slot (padicValNat p (x i)) = slot (padicValNat p (x j)) ∧
      φ (unitOfPos (x i) (hx i)) = φ (unitOfPos (x j) (hx j)) := by
    intro i j
    have hval := congrArg Fin.val (hc i j)
    simp only [col, dif_pos (hx i), dif_pos (hx j)] at hval
    have hsi := (slot (padicValNat p (x i))).isLt
    have hsj := (slot (padicValNat p (x j))).isLt
    have hfi := (φ (unitOfPos (x i) (hx i))).isLt
    have hfj := (φ (unitOfPos (x j) (hx j))).isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  let t : Fin 3 → ℤ := ![a₀ * x 0, a₁ * x 1, a₂ * x 2]
  have ht_ne : ∀ i, t i ≠ 0 := by
    intro i; fin_cases i
    · exact mul_ne_zero ha₀ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hx 0)))
    · exact mul_ne_zero ha₁ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hx 1)))
    · exact mul_ne_zero ha₂ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hx 2)))
  have hw0 : padicValNat p (t 0).natAbs = v₀ + padicValNat p (x 0) := by
    simp only [t, Matrix.cons_val_zero, Int.natAbs_mul, Int.natAbs_natCast]
    exact padicValNat.mul (Int.natAbs_ne_zero.mpr ha₀) (Nat.ne_of_gt (hx 0))
  have hw1 : padicValNat p (t 1).natAbs = v₀ + padicValNat p (x 1) := by
    simp only [t, Matrix.cons_val_one, Matrix.cons_val_zero, Int.natAbs_mul, Int.natAbs_natCast]
    rw [padicValNat.mul (Int.natAbs_ne_zero.mpr ha₁) (Nat.ne_of_gt (hx 1)), ← hv01]
  have hw2 : padicValNat p (t 2).natAbs = v₂ + padicValNat p (x 2) := by
    simp only [t, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Int.natAbs_mul,
      Int.natAbs_natCast]
    exact padicValNat.mul (Int.natAbs_ne_zero.mpr ha₂) (Nat.ne_of_gt (hx 2))
  have hne02 : padicValNat p (t 0).natAbs ≠ padicValNat p (t 2).natAbs := by
    rw [hw0, hw2]; exact hsep _ _ (hpair_eq 0 2).1
  have hne12 : padicValNat p (t 1).natAbs ≠ padicValNat p (t 2).natAbs := by
    rw [hw1, hw2]; exact hsep _ _ (hpair_eq 1 2).1
  have hw01 : padicValNat p (t 0).natAbs = padicValNat p (t 1).natAbs := by
    by_contra hne01
    have hinj : Function.Injective fun i => padicValNat p (t i).natAbs := by
      intro i j hij; dsimp only at hij
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · rfl
      · exact absurd hij hne01
      · exact absurd hij hne02
      · exact absurd hij.symm hne01
      · rfl
      · exact absurd hij hne12
      · exact absurd hij.symm hne02
      · exact absurd hij.symm hne12
      · rfl
    exact not_sum_eq_zero_of_distinct_padicVal hp ht_ne hinj
      (by simpa [t, Fin.sum_univ_three] using hsum)
  have hvx01 : padicValNat p (x 0) = padicValNat p (x 1) := by omega
  have hphi01 : φ (unitOfPos (x 0) (hx 0)) = φ (unitOfPos (x 1) (hx 1)) := (hpair_eq 0 1).2
  have hw2_gt : v₀ + padicValNat p (x 0) < v₂ + padicValNat p (x 2) := by
    rcases lt_or_gt_of_ne (hw0 ▸ hw2 ▸ hne02) with hlt | hgt
    · exact hlt
    · have hd0 : ((p ^ (v₂ + padicValNat p (x 2) + 1) : ℕ) : ℤ) ∣ t 0 :=
        Int.natCast_dvd.mpr ((pow_dvd_pow p (by omega)).trans (hw0 ▸ pow_padicValNat_dvd))
      have hd1 : ((p ^ (v₂ + padicValNat p (x 2) + 1) : ℕ) : ℤ) ∣ t 1 :=
        Int.natCast_dvd.mpr ((pow_dvd_pow p (by omega)).trans (hw1 ▸ pow_padicValNat_dvd))
      have hd2 : ((p ^ (v₂ + padicValNat p (x 2) + 1) : ℕ) : ℤ) ∣ t 2 := by
        have : t 2 = -(t 0 + t 1) := by
          simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; linarith
        rw [this]; exact (dvd_add hd0 hd1).neg_right
      exact absurd (Int.natCast_dvd.mp hd2)
        (hw2 ▸ pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr (ht_ne 2)))
  have hgap' : v₀ + padicValNat p (x 0) + m ≤ v₂ + padicValNat p (x 2) :=
    hgap _ _ (hpair_eq 0 2).1 hw2_gt
  let E := v₀ + padicValNat p (x 0)
  have hx0_eq : (x 0 : ℤ) = ((p ^ padicValNat p (x 0) : ℕ) : ℤ) * (strip (x 0) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hx1_eq : (x 1 : ℤ) = ((p ^ padicValNat p (x 0) : ℕ) : ℤ) * (strip (x 1) : ℤ) := by
    have : x 1 = p ^ padicValNat p (x 0) * strip (x 1) := by
      rw [hvx01]; exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    exact_mod_cast this
  obtain ⟨q₂, hq₂⟩ : ((p ^ (E + m) : ℕ) : ℤ) ∣ t 2 :=
    Int.natCast_dvd.mpr ((pow_dvd_pow p hgap').trans (hw2 ▸ pow_padicValNat_dvd))
  have hq₂' : a₂ * x 2 = ((p ^ (E + m) : ℕ) : ℤ) * q₂ := by simpa [t] using hq₂
  have hred : s₀ * (strip (x 0) : ℤ) + s₁ * (strip (x 1) : ℤ) + ((p ^ m : ℕ) : ℤ) * q₂ = 0 := by
    have hE_ne : ((p ^ E : ℕ) : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (pow_ne_zero E hp.ne_zero)
    apply mul_left_cancel₀ hE_ne
    have hpowE : ((p ^ E : ℕ) : ℤ) = ((p ^ v₀ : ℕ) : ℤ) * ((p ^ padicValNat p (x 0) : ℕ) : ℤ) := by
      dsimp only [E]; push_cast [pow_add]; ring
    have hpowEm : ((p ^ (E + m) : ℕ) : ℤ) = ((p ^ E : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) := by
      push_cast [pow_add]; ring
    calc ((p ^ E : ℕ) : ℤ) *
          (s₀ * (strip (x 0) : ℤ) + s₁ * (strip (x 1) : ℤ) + ((p ^ m : ℕ) : ℤ) * q₂)
        = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 := by
            rw [ha0_eq, ha1_eq, hx0_eq, hx1_eq, hq₂', hpowEm, hpowE]; ring
      _ = 0 := hsum
      _ = ((p ^ E : ℕ) : ℤ) * 0 := by ring
  have hmodpm : (s₀ : ZMod (p ^ m)) * (strip (x 0) : ZMod (p ^ m)) +
      (s₁ : ZMod (p ^ m)) * (strip (x 1) : ZMod (p ^ m)) = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ m)) hred
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
      ZMod.natCast_self, zero_mul, add_zero] at h
    exact h
  have hu_eq : unitOfPos (x 1) (hx 1) = r * unitOfPos (x 0) (hx 0) := by
    apply Units.ext
    rw [Units.val_mul, hunit_val (x 1) (hx 1), hunit_val (x 0) (hx 0)]
    have hr' : (s₀ : ZMod (p ^ m)) = -((s₁ : ZMod (p ^ m)) * (r : ZMod (p ^ m))) :=
      eq_neg_of_add_eq_zero_left hr_eq
    rw [hr'] at hmodpm
    have hfac : (u₁ : ZMod (p ^ m)) *
        ((strip (x 1) : ZMod (p ^ m)) - (r : ZMod (p ^ m)) * (strip (x 0) : ZMod (p ^ m))) = 0 := by
      rw [hu₁]; linear_combination hmodpm
    have hdiff : (strip (x 1) : ZMod (p ^ m)) - (r : ZMod (p ^ m)) * (strip (x 0) : ZMod (p ^ m)) = 0 := by
      have h1 := congrArg (fun z => ((u₁⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * z) hfac
      simp only [mul_zero, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mul] at h1
      exact h1
    exact sub_eq_zero.mp hdiff
  exact hφ (unitOfPos (x 0) (hx 0)) (hu_eq ▸ hphi01.symm)

/-- **High-Pair `4 × 3 = 12` `p`-adic Colouring:**
    If `v_p(a₀) = v_p(a₁) = d > 0 = v_p(a₂)`, `a₀ + a₁ ≠ 0`, and `v_p(|a₀ + a₁|) ≤ 3 * d`,
    then `HasColouring ![a₀, a₁, a₂] 12`. -/
private lemma hasColouring_twelve_of_high_pair {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hv0 : padicValNat p a₀.natAbs = d) (hv1 : padicValNat p a₁.natAbs = d)
    (hv2 : padicValNat p a₂.natAbs = 0) (hsum_ne : a₀ + a₁ ≠ 0)
    (ht_le : padicValNat p (a₀ + a₁).natAbs ≤ 3 * d) :
    HasColouring ![a₀, a₁, a₂] 12 := by
  have : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p (a₀ + a₁).natAbs
  have hd_le_t : d ≤ t := by
    have hd0 : ((p ^ d : ℕ) : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (by rw [← hv0]; exact pow_padicValNat_dvd)
    have hd1 : ((p ^ d : ℕ) : ℤ) ∣ a₁ := Int.natCast_dvd.mpr (by rw [← hv1]; exact pow_padicValNat_dvd)
    exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hsum_ne)).mp
      (Int.natCast_dvd.mp (dvd_add hd0 hd1))
  let m := t - d + 1
  let slot : ℕ → Fin 4 := fun e => ⟨(e / d) % 4, Nat.mod_lt _ (by decide)⟩
  have hslot_clash : ∀ e₀ e₂ : ℕ, e₀ + d ≤ e₂ → e₂ ≤ e₀ + t → slot e₀ ≠ slot e₂ := by
    intro e₀ e₂ hlo hhi heq
    have hval : (e₀ / d) % 4 = (e₂ / d) % 4 := congrArg Fin.val heq
    have hq1 : e₀ / d + 1 ≤ e₂ / d := by
      have hdiv := Nat.div_le_div_right hlo (c := d)
      rwa [Nat.add_div_right e₀ hd] at hdiv
    have hq2 : e₂ / d ≤ e₀ / d + 3 := by
      have h2 : e₂ ≤ e₀ + 3 * d := by omega
      have hdiv := Nat.div_le_div_right h2 (c := d)
      rwa [Nat.add_mul_div_right e₀ 3 hd] at hdiv
    omega
  refine hasColouring_twelve_of_prod_higher_padic (m := m) hp ha₀ ha₁ ha₂ (by rw [hv0, hv1]) slot ?_ ?_ ?_
  · intro e₀ e₂ hseq heq
    rw [hv0, hv2] at heq
    exact hslot_clash e₀ e₂ (by omega) (by omega) hseq
  · intro e₀ e₂ hseq hlt
    rw [hv0, hv2] at hlt ⊢
    by_contra hnot
    exact hslot_clash e₀ e₂ (by omega) (by dsimp only [m] at hnot; omega) hseq
  · rw [hv0, show d + m = t + 1 by dsimp only [m]; omega]
    intro hdvd
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hsum_ne) (Int.natCast_dvd.mp hdvd)

/-- **Low-Pair `4 × 3 = 12` `p`-adic Colouring:**
    If `v_p(a₀) = v_p(a₁) = 0 < d = v_p(a₂)`, `a₀ + a₁ ≠ 0`, and `3 * v_p(|a₀ + a₁|) ≤ 2 * d`,
    then `HasColouring ![a₀, a₁, a₂] 12`. -/
private lemma hasColouring_twelve_of_low_pair {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hv0 : padicValNat p a₀.natAbs = 0) (hv1 : padicValNat p a₁.natAbs = 0)
    (hv2 : padicValNat p a₂.natAbs = d) (hsum_ne : a₀ + a₁ ≠ 0)
    (ht_le : 3 * padicValNat p (a₀ + a₁).natAbs ≤ 2 * d) :
    HasColouring ![a₀, a₁, a₂] 12 := by
  have : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p (a₀ + a₁).natAbs
  let w := d - t
  let M := 2 * d - t
  have hw : 0 < w := by dsimp only [w]; omega
  have hM : 0 < M := by dsimp only [M]; omega
  let slot : ℕ → Fin 4 := fun e =>
    ⟨(e % M) / w, by
      have hr : e % M < M := Nat.mod_lt e hM
      have hle : M ≤ 4 * w := by dsimp only [M, w]; omega
      exact (Nat.div_lt_iff_lt_mul hw).mpr (by omega)⟩
  have hslot_clash : ∀ e₀ e₂ s : ℕ, w ≤ s → s ≤ d → e₀ = e₂ + s → slot e₀ ≠ slot e₂ := by
    intro e₀ e₂ s hs_lo hs_hi heq hseq
    have hval : (e₀ % M) / w = (e₂ % M) / w := congrArg Fin.val hseq
    have hre2 : e₂ % M < M := Nat.mod_lt e₂ hM
    have hmod_add : e₀ % M = (e₂ % M + s) % M := by
      rw [heq, Nat.add_mod, Nat.mod_eq_of_lt (by dsimp only [M]; omega : s < M)]
    by_cases hwrap : e₂ % M + s < M
    · have hr0 : e₀ % M = e₂ % M + s := by rwa [Nat.mod_eq_of_lt hwrap] at hmod_add
      have hq1 : (e₂ % M) / w + 1 ≤ (e₀ % M) / w := by
        have h1 : e₂ % M + w ≤ e₀ % M := by omega
        have hdiv := Nat.div_le_div_right h1 (c := w)
        rwa [Nat.add_div_right (e₂ % M) hw] at hdiv
      omega
    · have hmod_sub : (e₂ % M + s) % M = e₂ % M + s - M := by
        rw [Nat.mod_eq_sub_mod (by omega : M ≤ e₂ % M + s), Nat.mod_eq_of_lt (by omega)]
      have hr0 : e₀ % M = e₂ % M + s - M := by rwa [hmod_sub] at hmod_add
      have hq1 : (e₀ % M) / w + 1 ≤ (e₂ % M) / w := by
        have h1 : e₀ % M + w ≤ e₂ % M := by
          have hM_eq : M = 2 * d - t := rfl
          have hw_eq : w = d - t := rfl
          rw [hr0]; omega
        have hdiv := Nat.div_le_div_right h1 (c := w)
        rwa [Nat.add_div_right (e₀ % M) hw] at hdiv
      omega
  refine hasColouring_twelve_of_prod_higher_padic (m := t + 1) hp ha₀ ha₁ ha₂ (by rw [hv0, hv1]) slot ?_ ?_ ?_
  · intro e₀ e₂ hseq heq
    rw [hv0, hv2] at heq
    exact hslot_clash e₀ e₂ d (Nat.sub_le d t) le_rfl (by omega) hseq
  · intro e₀ e₂ hseq hlt
    rw [hv0, hv2] at hlt ⊢
    by_contra hnot
    let s := e₀ + d - (d + e₂)
    exact hslot_clash e₀ e₂ s (by dsimp only [s, w]; omega)
      (by dsimp only [s]; omega) (by dsimp only [s]; omega) hseq
  · rw [hv0, zero_add]
    intro hdvd
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hsum_ne) (Int.natCast_dvd.mp hdvd)

/-! ### Section 3: General Log-Band, Two-Scale `4 × 3 = 12`, and Constant-Scale Archimedean Engines -/

/-- The standard `c`-colouring `n ↦ ⌊c * s * log n⌋ % c : Fin c` (`c ≥ 2`, `s > 0`). -/
private noncomputable def logModCol (c : ℕ) (hc : 0 < c) (s : ℝ) : ℕ → Fin c := fun n =>
  if 0 < n then
    ⟨(Int.floor ((c : ℝ) * s * Real.log (n : ℝ)) % (c : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
      have hlt := Int.emod_lt_of_pos (Int.floor ((c : ℝ) * s * Real.log (n : ℝ))) hpos
      have hnn := Int.emod_nonneg (Int.floor ((c : ℝ) * s * Real.log (n : ℝ))) (ne_of_gt hpos)
      omega⟩
  else ⟨0, hc⟩

/-- If `logModCol c hc s u = logModCol c hc s v` (`u, v > 0`), then `s * log(v / u)` cannot lie in
    any closed safe band `[m + 1/c, m + 1 - 1/c]`. -/
private lemma not_logModCol_eq_of_band {c : ℕ} (hc : 0 < c) {s : ℝ} {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (m : ℤ)
    (hlo : (m : ℝ) + 1 / (c : ℝ) ≤ s * Real.log ((v : ℝ) / (u : ℝ)))
    (hhi : s * Real.log ((v : ℝ) / (u : ℝ)) ≤ (m : ℝ) + 1 - 1 / (c : ℝ))
    (heq : logModCol c hc s u = logModCol c hc s v) : False := by
  let ku : ℤ := Int.floor ((c : ℝ) * s * Real.log (u : ℝ))
  let kv : ℤ := Int.floor ((c : ℝ) * s * Real.log (v : ℝ))
  have hc_pos_z : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := by positivity
  have hmod : kv % (c : ℤ) = ku % (c : ℤ) := by
    have hval := congrArg Fin.val heq
    simp only [logModCol, if_pos hu, if_pos hv] at hval
    have hnu := Int.emod_nonneg ku (ne_of_gt hc_pos_z)
    have hnv := Int.emod_nonneg kv (ne_of_gt hc_pos_z)
    dsimp only [ku, kv] at hnu hnv ⊢
    omega
  have hdvd : (c : ℤ) ∣ (kv - ku) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  obtain ⟨q, hdiff⟩ := hdvd
  have hdiff_r : (kv : ℝ) - (ku : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hdiff
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hlog : Real.log ((v : ℝ) / (u : ℝ)) = Real.log (v : ℝ) - Real.log (u : ℝ) :=
    Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos)
  have hv_lo : (kv : ℝ) ≤ (c : ℝ) * s * Real.log (v : ℝ) := Int.floor_le _
  have hv_hi : (c : ℝ) * s * Real.log (v : ℝ) < (kv : ℝ) + 1 := Int.lt_floor_add_one _
  have hu_lo : (ku : ℝ) ≤ (c : ℝ) * s * Real.log (u : ℝ) := Int.floor_le _
  have hu_hi : (c : ℝ) * s * Real.log (u : ℝ) < (ku : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul1 : (c : ℝ) * ((m : ℝ) + 1 / (c : ℝ)) ≤ (c : ℝ) * (s * Real.log ((v : ℝ) / (u : ℝ))) :=
    mul_le_mul_of_nonneg_left hlo (le_of_lt hc_pos_r)
  have hmul2 : (c : ℝ) * (s * Real.log ((v : ℝ) / (u : ℝ))) ≤ (c : ℝ) * ((m : ℝ) + 1 - 1 / (c : ℝ)) :=
    mul_le_mul_of_nonneg_left hhi (le_of_lt hc_pos_r)
  have hcm1 : (c : ℝ) * ((m : ℝ) + 1 / (c : ℝ)) = (c : ℝ) * (m : ℝ) + 1 := by
    field_simp [ne_of_gt hc_pos_r]
  have hcm2 : (c : ℝ) * ((m : ℝ) + 1 - 1 / (c : ℝ)) = (c : ℝ) * ((m : ℝ) + 1) - 1 := by
    field_simp [ne_of_gt hc_pos_r]
  have hcs : (c : ℝ) * (s * Real.log ((v : ℝ) / (u : ℝ))) =
      (c : ℝ) * s * Real.log (v : ℝ) - (c : ℝ) * s * Real.log (u : ℝ) := by
    rw [hlog]; ring
  rw [hcm1, hcs] at hmul1
  rw [hcm2, hcs] at hmul2
  have hq_gt : (c : ℝ) * (m : ℝ) < (c : ℝ) * (q : ℝ) := by linarith only [hmul1, hv_hi, hu_lo, hdiff_r]
  have hq_lt : (c : ℝ) * (q : ℝ) < (c : ℝ) * ((m : ℝ) + 1) := by linarith only [hmul2, hv_lo, hu_hi, hdiff_r]
  have hm1 : (m : ℝ) < (q : ℝ) := lt_of_mul_lt_mul_left hq_gt (le_of_lt hc_pos_r)
  have hm2 : (q : ℝ) < (m : ℝ) + 1 := lt_of_mul_lt_mul_left hq_lt (le_of_lt hc_pos_r)
  have hmq1 : m < q := Int.cast_lt.mp hm1
  have hmq2 : q < m + 1 := Int.cast_lt.mp (by exact_mod_cast hm2)
  omega

/-- **General Two-Scale Product Archimedean Colouring (`c₁ * c₂` colours):**
    Splits `a x₀ + b x₁ = c x₂` at `(b x₁) / (a x₀) ≤ T` vs `> T`, killing the first branch with
    `logModCol c₁ s₁` on `x₂ / x₀` and the second with `logModCol c₂ s₂` on `x₂ / x₁`. -/
private lemma hasColouring_mul_of_two_scale {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {s₁ s₂ T : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hT : 0 < T) (m₁ m₂ : ℤ)
    (hx_lo : (m₁ : ℝ) + 1 / (c₁ : ℝ) ≤ s₁ * Real.log ((a : ℝ) / c))
    (hx_hi : s₁ * Real.log (((a : ℝ) / c) * (1 + T)) ≤ (m₁ : ℝ) + 1 - 1 / (c₁ : ℝ))
    (hy_lo : (m₂ : ℝ) + 1 / (c₂ : ℝ) ≤ s₂ * Real.log ((b : ℝ) / c))
    (hy_hi : s₂ * Real.log (((b : ℝ) / c) * (1 + 1 / T)) ≤ (m₂ : ℝ) + 1 - 1 / (c₂ : ℝ)) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] (c₁ * c₂) := by
  let col : ℕ → Fin (c₁ * c₂) := fun n =>
    ⟨c₂ * (logModCol c₁ hc₁ s₁ n).val + (logModCol c₂ hc₂ s₂ n).val, by
      have h1 := (logModCol c₁ hc₁ s₁ n).isLt
      have h2 := (logModCol c₂ hc₂ s₂ n).isLt
      calc c₂ * (logModCol c₁ hc₁ s₁ n).val + (logModCol c₂ hc₂ s₂ n).val
          < c₂ * (logModCol c₁ hc₁ s₁ n).val + c₂ := Nat.add_lt_add_left h2 _
        _ = c₂ * ((logModCol c₁ hc₁ s₁ n).val + 1) := by ring
        _ ≤ c₂ * c₁ := Nat.mul_le_mul_left c₂ h1
        _ = c₁ * c₂ := mul_comm c₂ c₁⟩
  refine ⟨col, fun x hx hc_eq hsum => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, neg_mul] at hsum
  have heq : (a : ℝ) * (x 0 : ℝ) + (b : ℝ) * (x 1 : ℝ) = (c : ℝ) * (x 2 : ℝ) := by
    have : (a : ℤ) * (x 0 : ℤ) + (b : ℤ) * (x 1 : ℤ) = (c : ℤ) * (x 2 : ℤ) := by omega
    exact_mod_cast this
  have hcol_split : ∀ i j : Fin 3,
      logModCol c₁ hc₁ s₁ (x i) = logModCol c₁ hc₁ s₁ (x j) ∧
      logModCol c₂ hc₂ s₂ (x i) = logModCol c₂ hc₂ s₂ (x j) := by
    intro i j
    have hval := congrArg Fin.val (hc_eq i j)
    dsimp only [col] at hval
    have h2i := (logModCol c₂ hc₂ s₂ (x i)).isLt
    have h2j := (logModCol c₂ hc₂ s₂ (x j)).isLt
    have hdiv : (c₂ * (logModCol c₁ hc₁ s₁ (x i)).val + (logModCol c₂ hc₂ s₂ (x i)).val) / c₂ =
        (logModCol c₁ hc₁ s₁ (x i)).val := by
      rw [Nat.mul_add_div hc₂, Nat.div_eq_of_lt h2i, add_zero]
    have hdivj : (c₂ * (logModCol c₁ hc₁ s₁ (x j)).val + (logModCol c₂ hc₂ s₂ (x j)).val) / c₂ =
        (logModCol c₁ hc₁ s₁ (x j)).val := by
      rw [Nat.mul_add_div hc₂, Nat.div_eq_of_lt h2j, add_zero]
    have heq1 : (logModCol c₁ hc₁ s₁ (x i)).val = (logModCol c₁ hc₁ s₁ (x j)).val := by
      rw [← hdiv, hval, hdivj]
    exact ⟨Fin.ext heq1, Fin.ext (by rw [heq1] at hval; omega)⟩
  have ha_pos : (0 : ℝ) < a := by positivity
  have hb_pos : (0 : ℝ) < b := by positivity
  have hc_pos : (0 : ℝ) < c := by positivity
  have hx0_pos : (0 : ℝ) < x 0 := Nat.cast_pos.mpr (hx 0)
  have hx1_pos : (0 : ℝ) < x 1 := Nat.cast_pos.mpr (hx 1)
  have hx2_pos : (0 : ℝ) < x 2 := Nat.cast_pos.mpr (hx 2)
  rcases le_or_gt ((b : ℝ) * (x 1 : ℝ)) (T * ((a : ℝ) * (x 0 : ℝ))) with hle | hgt
  · have hlo : (a : ℝ) / c ≤ (x 2 : ℝ) / (x 0 : ℝ) := by
      rw [div_le_div_iff₀ hc_pos hx0_pos]; nlinarith only [heq, hb_pos, hx1_pos]
    have hhi : (x 2 : ℝ) / (x 0 : ℝ) ≤ ((a : ℝ) / c) * (1 + T) := by
      rw [div_le_iff₀ hx0_pos]
      have h1 : (c : ℝ) * (x 2 : ℝ) ≤ (a : ℝ) * (x 0 : ℝ) * (1 + T) := by linarith only [heq, hle]
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hc_pos)
      have hl : (c : ℝ) * (x 2 : ℝ) / (c : ℝ) = (x 2 : ℝ) := by field_simp [ne_of_gt hc_pos]
      have hr : (a : ℝ) * (x 0 : ℝ) * (1 + T) / (c : ℝ) = ((a : ℝ) / c) * (1 + T) * (x 0 : ℝ) := by ring
      linarith only [hdiv, hl, hr]
    have hb1 : (m₁ : ℝ) + 1 / (c₁ : ℝ) ≤ s₁ * Real.log ((x 2 : ℝ) / (x 0 : ℝ)) :=
      le_trans hx_lo (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlo) (le_of_lt hs₁))
    have hb2 : s₁ * Real.log ((x 2 : ℝ) / (x 0 : ℝ)) ≤ (m₁ : ℝ) + 1 - 1 / (c₁ : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs₁)) hx_hi
    exact not_logModCol_eq_of_band hc₁ (hx 0) (hx 2) m₁ hb1 hb2 (hcol_split 0 2).1
  · have hlo : (b : ℝ) / c ≤ (x 2 : ℝ) / (x 1 : ℝ) := by
      rw [div_le_div_iff₀ hc_pos hx1_pos]; nlinarith only [heq, ha_pos, hx0_pos]
    have hhi : (x 2 : ℝ) / (x 1 : ℝ) ≤ ((b : ℝ) / c) * (1 + 1 / T) := by
      rw [div_le_iff₀ hx1_pos]
      have hax : (a : ℝ) * (x 0 : ℝ) ≤ (1 / T) * ((b : ℝ) * (x 1 : ℝ)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hT]; linarith only [hgt]
      have h1 : (c : ℝ) * (x 2 : ℝ) ≤ (b : ℝ) * (x 1 : ℝ) * (1 + 1 / T) := by linarith only [heq, hax]
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hc_pos)
      have hl : (c : ℝ) * (x 2 : ℝ) / (c : ℝ) = (x 2 : ℝ) := by field_simp [ne_of_gt hc_pos]
      have hr : (b : ℝ) * (x 1 : ℝ) * (1 + 1 / T) / (c : ℝ) =
          ((b : ℝ) / c) * (1 + 1 / T) * (x 1 : ℝ) := by ring
      linarith only [hdiv, hl, hr]
    have hb1 : (m₂ : ℝ) + 1 / (c₂ : ℝ) ≤ s₂ * Real.log ((x 2 : ℝ) / (x 1 : ℝ)) :=
      le_trans hy_lo (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlo) (le_of_lt hs₂))
    have hb2 : s₂ * Real.log ((x 2 : ℝ) / (x 1 : ℝ)) ≤ (m₂ : ℝ) + 1 - 1 / (c₂ : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs₂)) hy_hi
    exact not_logModCol_eq_of_band hc₂ (hx 1) (hx 2) m₂ hb1 hb2 (hcol_split 1 2).2

/-- Single-branch helpers for `c = 4` and `c = 3` (avoiding `Real.rpow` completely!). -/
private lemma log_branch_c4_gt_one {z T : ℝ} (hz : 1 < z) (hT : 0 < T) (h : 1 + T ≤ z ^ 2) :
    let s := (1 / 4 : ℝ) / Real.log z
    0 < s ∧ ((0 : ℤ) : ℝ) + 1 / (4 : ℝ) ≤ s * Real.log z ∧
      s * Real.log (z * (1 + T)) ≤ ((0 : ℤ) : ℝ) + 1 - 1 / (4 : ℝ) := by
  have hlog_pos : 0 < Real.log z := Real.log_pos hz
  have hs : 0 < (1 / 4 : ℝ) / Real.log z := by positivity
  refine ⟨hs, ?_, ?_⟩
  · rw [Int.cast_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hlog_pos)]
  · rw [Int.cast_zero, zero_add]
    have hpow : z * (1 + T) ≤ z ^ 3 := by
      calc z * (1 + T) ≤ z * z ^ 2 := mul_le_mul_of_nonneg_left h (by linarith)
        _ = z ^ 3 := by ring
    have hlg : Real.log (z * (1 + T)) ≤ 3 * Real.log z := by
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hmul := mul_le_mul_of_nonneg_left hlg (le_of_lt hs)
    have hcancel : (1 / 4 : ℝ) / Real.log z * (3 * Real.log z) = 3 / 4 := by
      field_simp [ne_of_gt hlog_pos]
    linarith only [hmul, hcancel]

private lemma log_branch_c3_gt_one {z T : ℝ} (hz : 1 < z) (hT : 0 < T) (h : 1 + T ≤ z) :
    let s := (1 / 3 : ℝ) / Real.log z
    0 < s ∧ ((0 : ℤ) : ℝ) + 1 / (3 : ℝ) ≤ s * Real.log z ∧
      s * Real.log (z * (1 + T)) ≤ ((0 : ℤ) : ℝ) + 1 - 1 / (3 : ℝ) := by
  have hlog_pos : 0 < Real.log z := Real.log_pos hz
  have hs : 0 < (1 / 3 : ℝ) / Real.log z := by positivity
  refine ⟨hs, ?_, ?_⟩
  · rw [Int.cast_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hlog_pos)]
  · rw [Int.cast_zero, zero_add]
    have hpow : z * (1 + T) ≤ z ^ 2 := by
      calc z * (1 + T) ≤ z * z := mul_le_mul_of_nonneg_left h (by linarith)
        _ = z ^ 2 := by ring
    have hlg : Real.log (z * (1 + T)) ≤ 2 * Real.log z := by
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hmul := mul_le_mul_of_nonneg_left hlg (le_of_lt hs)
    have hcancel : (1 / 3 : ℝ) / Real.log z * (2 * Real.log z) = 2 / 3 := by
      field_simp [ne_of_gt hlog_pos]
    linarith only [hmul, hcancel]

private lemma log_branch_c4_lt_one {z T : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hT : 0 < T)
    (h : (1 + T) ^ 3 * z ^ 2 ≤ 1) :
    let s := (3 / 4 : ℝ) / (-Real.log z)
    0 < s ∧ ((-1 : ℤ) : ℝ) + 1 / (4 : ℝ) ≤ s * Real.log z ∧
      s * Real.log (z * (1 + T)) ≤ ((-1 : ℤ) : ℝ) + 1 - 1 / (4 : ℝ) := by
  have hlog_neg : Real.log z < 0 := Real.log_neg hz0 hz1
  have hpos : 0 < -Real.log z := neg_pos.mpr hlog_neg
  have hs : 0 < (3 / 4 : ℝ) / (-Real.log z) := by positivity
  refine ⟨hs, ?_, ?_⟩
  · have hcancel : (3 / 4 : ℝ) / (-Real.log z) * Real.log z = -(3 / 4 : ℝ) := by
      field_simp [ne_of_lt hlog_neg]
    rw [hcancel]; norm_num
  · have hpow : (z * (1 + T)) ^ 3 ≤ z := by
      calc (z * (1 + T)) ^ 3 = ((1 + T) ^ 3 * z ^ 2) * z := by ring
        _ ≤ 1 * z := mul_le_mul_of_nonneg_right h (le_of_lt hz0)
        _ = z := one_mul z
    have hlg : 3 * Real.log (z * (1 + T)) ≤ Real.log z := by
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hlg] : Real.log (z * (1 + T)) ≤ Real.log z / 3) (le_of_lt hs)
    have hcancel : (3 / 4 : ℝ) / (-Real.log z) * (Real.log z / 3) = -(1 / 4 : ℝ) := by
      field_simp [ne_of_lt hlog_neg]
    rw [Int.cast_neg, Int.cast_one]; linarith only [hmul, hcancel]

private lemma log_branch_c3_lt_one {z T : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hT : 0 < T)
    (h : (1 + T) ^ 2 * z ≤ 1) :
    let s := (2 / 3 : ℝ) / (-Real.log z)
    0 < s ∧ ((-1 : ℤ) : ℝ) + 1 / (3 : ℝ) ≤ s * Real.log z ∧
      s * Real.log (z * (1 + T)) ≤ ((-1 : ℤ) : ℝ) + 1 - 1 / (3 : ℝ) := by
  have hlog_neg : Real.log z < 0 := Real.log_neg hz0 hz1
  have hpos : 0 < -Real.log z := neg_pos.mpr hlog_neg
  have hs : 0 < (2 / 3 : ℝ) / (-Real.log z) := by positivity
  refine ⟨hs, ?_, ?_⟩
  · have hcancel : (2 / 3 : ℝ) / (-Real.log z) * Real.log z = -(2 / 3 : ℝ) := by
      field_simp [ne_of_lt hlog_neg]
    rw [hcancel]; norm_num
  · have hpow : (z * (1 + T)) ^ 2 ≤ z := by
      calc (z * (1 + T)) ^ 2 = ((1 + T) ^ 2 * z) * z := by ring
        _ ≤ 1 * z := mul_le_mul_of_nonneg_right h (le_of_lt hz0)
        _ = z := one_mul z
    have hlg : 2 * Real.log (z * (1 + T)) ≤ Real.log z := by
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hlg] : Real.log (z * (1 + T)) ≤ Real.log z / 2) (le_of_lt hs)
    have hcancel : (2 / 3 : ℝ) / (-Real.log z) * (Real.log z / 2) = -(1 / 3 : ℝ) := by
      field_simp [ne_of_lt hlog_neg]
    rw [Int.cast_neg, Int.cast_one]; linarith only [hmul, hcancel]

/-- **Q1 Two-Scale `4 × 3 = 12` Colouring:** For `x = a/c > 1` and `y = b/c > 1`, if
    `(x^2 - 1)(y - 1) ≥ 1` or `(x - 1)(y^2 - 1) ≥ 1`, then `HasColouring ![a, b, -c] 12`. -/
private lemma hasColouring_twelve_of_Q1_two_scale {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : (1 : ℝ) < (a : ℝ) / c) (hy : (1 : ℝ) < (b : ℝ) / c)
    (h : 1 ≤ (((a : ℝ) / c) ^ 2 - 1) * ((b : ℝ) / c - 1) ∨
         1 ≤ ((a : ℝ) / c - 1) * (((b : ℝ) / c) ^ 2 - 1)) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  set x : ℝ := (a : ℝ) / c
  set y : ℝ := (b : ℝ) / c
  rcases h with h1 | h2
  · let T := x ^ 2 - 1
    have hT : 0 < T := by dsimp only [T]; nlinarith
    have hbx := log_branch_c4_gt_one hx hT (by dsimp only [T]; linarith)
    have hby := log_branch_c3_gt_one hy (by positivity : 0 < 1 / T) (by
      have : 1 / T ≤ y - 1 := by rw [div_le_iff₀ hT]; dsimp only [T]; linarith
      linarith)
    exact hasColouring_mul_of_two_scale ha hb hc (by decide : 0 < 4) (by decide : 0 < 3)
      hbx.1 hby.1 hT 0 0 hbx.2.1 hbx.2.2 hby.2.1 hby.2.2
  · let T := x - 1
    have hT : 0 < T := by dsimp only [T]; linarith
    have hbx := log_branch_c3_gt_one hx hT (by dsimp only [T]; linarith)
    have hby := log_branch_c4_gt_one hy (by positivity : 0 < 1 / T) (by
      have : 1 / T ≤ y ^ 2 - 1 := by rw [div_le_iff₀ hT]; dsimp only [T]; linarith
      linarith)
    exact hasColouring_mul_of_two_scale ha hb hc (by decide : 0 < 3) (by decide : 0 < 4)
      hbx.1 hby.1 hT 0 0 hbx.2.1 hbx.2.2 hby.2.1 hby.2.2

/-- **Q3 Two-Scale `4 × 3 = 12` Colouring:** For `0 < x < 1 < y`, if
    `x^2 * y^3 ≤ (y - 1)^3` or `x * y^4 ≤ (y^2 - 1)^2`, then `HasColouring ![a, b, -c] 12`. -/
private lemma hasColouring_twelve_of_Q3_two_scale {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx1 : (a : ℝ) / c < 1) (hy : (1 : ℝ) < (b : ℝ) / c)
    (h : ((a : ℝ) / c) ^ 2 * ((b : ℝ) / c) ^ 3 ≤ ((b : ℝ) / c - 1) ^ 3 ∨
         ((a : ℝ) / c) * ((b : ℝ) / c) ^ 4 ≤ (((b : ℝ) / c) ^ 2 - 1) ^ 2) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  set x : ℝ := (a : ℝ) / c
  set y : ℝ := (b : ℝ) / c
  have hx0 : 0 < x := by positivity
  rcases h with h1 | h2
  · let T := 1 / (y - 1)
    have hy1_pos : 0 < y - 1 := by linarith
    have hT : 0 < T := by positivity
    have h1T : 1 + T = y / (y - 1) := by dsimp only [T]; field_simp [ne_of_gt hy1_pos]; ring
    have hbx := log_branch_c4_lt_one hx0 hx1 hT (by
      rw [h1T, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith)
    have hby := log_branch_c3_gt_one hy (by positivity : 0 < 1 / T) (by
      have : 1 / T = y - 1 := by dsimp only [T]; field_simp [ne_of_gt hy1_pos]
      linarith)
    exact hasColouring_mul_of_two_scale ha hb hc (by decide : 0 < 4) (by decide : 0 < 3)
      hbx.1 hby.1 hT (-1) 0 hbx.2.1 hbx.2.2 hby.2.1 hby.2.2
  · let T := 1 / (y ^ 2 - 1)
    have hy2_pos : 0 < y ^ 2 - 1 := by nlinarith
    have hT : 0 < T := by positivity
    have h1T : 1 + T = y ^ 2 / (y ^ 2 - 1) := by dsimp only [T]; field_simp [ne_of_gt hy2_pos]; ring
    have hbx := log_branch_c3_lt_one hx0 hx1 hT (by
      rw [h1T, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      have : (y ^ 2) ^ 2 = y ^ 4 := by ring
      rw [this]; linarith)
    have hby := log_branch_c4_gt_one hy (by positivity : 0 < 1 / T) (by
      have : 1 / T = y ^ 2 - 1 := by dsimp only [T]; field_simp [ne_of_gt hy2_pos]
      linarith)
    exact hasColouring_mul_of_two_scale ha hb hc (by decide : 0 < 3) (by decide : 0 < 4)
      hbx.1 hby.1 hT (-1) 0 hbx.2.1 hbx.2.2 hby.2.1 hby.2.2

/-- **Q2 Two-Scale `4 × 3 = 12` Colouring:** For `0 < x < 1` and `0 < y < 1`, if
    `x^2 ≤ (1 - √y)^3` or `y^2 ≤ (1 - √x)^3`, then `HasColouring ![a, b, -c] 12`. -/
private lemma hasColouring_twelve_of_Q2_two_scale {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx1 : (a : ℝ) / c < 1) (hy1 : (b : ℝ) / c < 1)
    (h : ((a : ℝ) / c) ^ 2 ≤ (1 - Real.sqrt ((b : ℝ) / c)) ^ 3 ∨
         ((b : ℝ) / c) ^ 2 ≤ (1 - Real.sqrt ((a : ℝ) / c)) ^ 3) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  set x : ℝ := (a : ℝ) / c
  set y : ℝ := (b : ℝ) / c
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  rcases h with h1 | h2
  · let r := Real.sqrt y
    have hr0 : 0 < r := Real.sqrt_pos.mpr hy0
    have hr1 : r < 1 := by
      have : r ^ 2 = y := Real.sq_sqrt (le_of_lt hy0)
      nlinarith
    have h1mr : 0 < 1 - r := by linarith
    let T := r / (1 - r)
    have hT : 0 < T := by positivity
    have h1T : 1 + T = 1 / (1 - r) := by dsimp only [T]; field_simp [ne_of_gt h1mr]; ring
    have h1invT : 1 + 1 / T = 1 / r := by dsimp only [T]; field_simp [ne_of_gt hr0, ne_of_gt h1mr]; ring
    have hbx := log_branch_c4_lt_one hx0 hx1 hT (by
      rw [h1T, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact h1)
    have hby := log_branch_c3_lt_one hy0 hy1 (by positivity : 0 < 1 / T) (by
      rw [h1invT, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      have : r ^ 2 = y := Real.sq_sqrt (le_of_lt hy0)
      linarith)
    exact hasColouring_mul_of_two_scale ha hb hc (by decide : 0 < 4) (by decide : 0 < 3)
      hbx.1 hby.1 hT (-1) (-1) hbx.2.1 hbx.2.2 hby.2.1 hby.2.2
  · let r := Real.sqrt x
    have hr0 : 0 < r := Real.sqrt_pos.mpr hx0
    have hr1 : r < 1 := by
      have : r ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
      nlinarith
    have h1mr : 0 < 1 - r := by linarith
    let T := (1 - r) / r
    have hT : 0 < T := by positivity
    have h1T : 1 + T = 1 / r := by dsimp only [T]; field_simp [ne_of_gt hr0]; ring
    have h1invT : 1 + 1 / T = 1 / (1 - r) := by dsimp only [T]; field_simp [ne_of_gt hr0, ne_of_gt h1mr]; ring
    have hbx := log_branch_c3_lt_one hx0 hx1 hT (by
      rw [h1T, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      have : r ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
      linarith)
    have hby := log_branch_c4_lt_one hy0 hy1 (by positivity : 0 < 1 / T) (by
      rw [h1invT, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact h2)
    exact hasColouring_mul_of_two_scale ha hb hc (by decide : 0 < 3) (by decide : 0 < 4)
      hbx.1 hby.1 hT (-1) (-1) hbx.2.1 hbx.2.2 hby.2.1 hby.2.2

/-- **Single-Scale `X ≤ Y vs Y < X` 12-Colouring:**
    If `0 < x ≤ y`, `x + y < 1`, and `(x + y)^11 ≤ x`, then `HasColouring ![a, b, -c] 12`. -/
private lemma hasColouring_twelve_of_sum_pow_eleven {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hxy : (a : ℝ) / c ≤ (b : ℝ) / c)
    (hsum_lt : (a : ℝ) / c + (b : ℝ) / c < 1)
    (hpow : ((a : ℝ) / c + (b : ℝ) / c) ^ 11 ≤ (a : ℝ) / c) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  set x : ℝ := (a : ℝ) / c
  set y : ℝ := (b : ℝ) / c
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  have hS0 : 0 < x + y := by linarith
  have hlogS_neg : Real.log (x + y) < 0 := Real.log_neg hS0 hsum_lt
  have hnegS : 0 < -Real.log (x + y) := neg_pos.mpr hlogS_neg
  let s : ℝ := (1 / 12 : ℝ) / (-Real.log (x + y))
  have hs : 0 < s := by positivity
  have hs_hi : s * Real.log (x + y) = -(1 / 12 : ℝ) := by
    dsimp only [s]; field_simp [ne_of_lt hlogS_neg]
  have hs_lo : -(11 / 12 : ℝ) ≤ s * Real.log x := by
    have hlg : 11 * Real.log (x + y) ≤ Real.log x := by
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hmul := mul_le_mul_of_nonneg_left hlg (le_of_lt hs)
    have h11 : s * (11 * Real.log (x + y)) = 11 * (s * Real.log (x + y)) := by ring
    rw [h11, hs_hi] at hmul
    linarith only [hmul]
  refine ⟨logModCol 12 (by decide) s, fun xv hxv hceq hsum => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, neg_mul] at hsum
  have heq : (a : ℝ) * (xv 0 : ℝ) + (b : ℝ) * (xv 1 : ℝ) = (c : ℝ) * (xv 2 : ℝ) := by
    have : (a : ℤ) * (xv 0 : ℤ) + (b : ℤ) * (xv 1 : ℤ) = (c : ℤ) * (xv 2 : ℤ) := by omega
    exact_mod_cast this
  have hc_pos : (0 : ℝ) < c := by positivity
  have hx0p : (0 : ℝ) < xv 0 := Nat.cast_pos.mpr (hxv 0)
  have hx1p : (0 : ℝ) < xv 1 := Nat.cast_pos.mpr (hxv 1)
  have hx2p : (0 : ℝ) < xv 2 := Nat.cast_pos.mpr (hxv 2)
  have heq_xy : x * (xv 0 : ℝ) + y * (xv 1 : ℝ) = (xv 2 : ℝ) := by
    dsimp only [x, y]
    have hdiv := congrArg (fun z : ℝ => z / (c : ℝ)) heq
    have hl : ((a : ℝ) * (xv 0 : ℝ) + (b : ℝ) * (xv 1 : ℝ)) / (c : ℝ) =
        (a : ℝ) / c * (xv 0 : ℝ) + (b : ℝ) / c * (xv 1 : ℝ) := by ring
    have hr : (c : ℝ) * (xv 2 : ℝ) / (c : ℝ) = (xv 2 : ℝ) := by field_simp [ne_of_gt hc_pos]
    linarith
  rcases le_total (xv 1 : ℝ) (xv 0 : ℝ) with hle | hle
  · have hlo : x ≤ (xv 2 : ℝ) / (xv 0 : ℝ) := by rw [le_div_iff₀ hx0p]; nlinarith only [heq_xy, hy0, hx1p]
    have hhi : (xv 2 : ℝ) / (xv 0 : ℝ) ≤ x + y := by rw [div_le_iff₀ hx0p]; nlinarith only [heq_xy, hy0, hle]
    have hb1 : ((-1 : ℤ) : ℝ) + 1 / (12 : ℝ) ≤ s * Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hlo) (le_of_lt hs)
      rw [Int.cast_neg, Int.cast_one]; linarith only [hs_lo, this]
    have hb2 : s * Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) ≤ ((-1 : ℤ) : ℝ) + 1 - 1 / (12 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs)
      rw [Int.cast_neg, Int.cast_one]; linarith only [hs_hi, this]
    exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 0) (hxv 2) (-1) hb1 hb2 (hceq 0 2)
  · have hlo : x ≤ (xv 2 : ℝ) / (xv 1 : ℝ) := by rw [le_div_iff₀ hx1p]; nlinarith only [heq_xy, hx0, hx0p, hxy, hx1p]
    have hhi : (xv 2 : ℝ) / (xv 1 : ℝ) ≤ x + y := by rw [div_le_iff₀ hx1p]; nlinarith only [heq_xy, hx0, hle]
    have hb1 : ((-1 : ℤ) : ℝ) + 1 / (12 : ℝ) ≤ s * Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hlo) (le_of_lt hs)
      rw [Int.cast_neg, Int.cast_one]; linarith only [hs_lo, this]
    have hb2 : s * Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) ≤ ((-1 : ℤ) : ℝ) + 1 - 1 / (12 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs)
      rw [Int.cast_neg, Int.cast_one]; linarith only [hs_hi, this]
    exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 1) (hxv 2) (-1) hb1 hb2 (hceq 1 2)

/-- **Four-Piece Single-Scale 12-Colouring (`m = -2, 0, -1, -1`):**
    Splits `t = (b x₁) / (a x₀)` at `0 < T₁ ≤ T₂ ≤ T₃`, closing each branch with `logModCol 12 s`. -/
private lemma hasColouring_twelve_of_four_piece_scale {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {s T₁ T₂ T₃ : ℝ}
    (hs : 0 < s) (hT₁ : 0 < T₁) (hT₂ : T₁ ≤ T₂) (hT₃ : T₂ ≤ T₃)
    (hx1_lo : (-23 / 12 : ℝ) ≤ s * Real.log ((a : ℝ) / c))
    (hx1_hi : s * Real.log (((a : ℝ) / c) * (1 + T₁)) ≤ -13 / 12)
    (hy2_lo : (1 / 12 : ℝ) ≤ s * Real.log (((b : ℝ) / c) * (1 + 1 / T₂)))
    (hy2_hi : s * Real.log (((b : ℝ) / c) * (1 + 1 / T₁)) ≤ 11 / 12)
    (hx3_lo : (-11 / 12 : ℝ) ≤ s * Real.log (((a : ℝ) / c) * (1 + T₂)))
    (hx3_hi : s * Real.log (((a : ℝ) / c) * (1 + T₃)) ≤ -1 / 12)
    (hy4_lo : (-11 / 12 : ℝ) ≤ s * Real.log ((b : ℝ) / c))
    (hy4_hi : s * Real.log (((b : ℝ) / c) * (1 + 1 / T₃)) ≤ -1 / 12) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  set x : ℝ := (a : ℝ) / c
  set y : ℝ := (b : ℝ) / c
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le hT₁ hT₂
  have hT₃_pos : 0 < T₃ := lt_of_lt_of_le hT₂_pos hT₃
  refine ⟨logModCol 12 (by decide) s, fun xv hxv hceq hsum => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, neg_mul] at hsum
  have heq : (a : ℝ) * (xv 0 : ℝ) + (b : ℝ) * (xv 1 : ℝ) = (c : ℝ) * (xv 2 : ℝ) := by
    have : (a : ℤ) * (xv 0 : ℤ) + (b : ℤ) * (xv 1 : ℤ) = (c : ℤ) * (xv 2 : ℤ) := by omega
    exact_mod_cast this
  have hc_pos : (0 : ℝ) < c := by positivity
  have hx0p : (0 : ℝ) < xv 0 := Nat.cast_pos.mpr (hxv 0)
  have hx1p : (0 : ℝ) < xv 1 := Nat.cast_pos.mpr (hxv 1)
  have hx2p : (0 : ℝ) < xv 2 := Nat.cast_pos.mpr (hxv 2)
  have heq_xy : x * (xv 0 : ℝ) + y * (xv 1 : ℝ) = (xv 2 : ℝ) := by
    dsimp only [x, y]
    have hdiv := congrArg (fun z : ℝ => z / (c : ℝ)) heq
    have hl : ((a : ℝ) * (xv 0 : ℝ) + (b : ℝ) * (xv 1 : ℝ)) / (c : ℝ) =
        (a : ℝ) / c * (xv 0 : ℝ) + (b : ℝ) / c * (xv 1 : ℝ) := by ring
    have hr : (c : ℝ) * (xv 2 : ℝ) / (c : ℝ) = (xv 2 : ℝ) := by field_simp [ne_of_gt hc_pos]
    linarith only [hdiv, hl, hr]
  let t : ℝ := (y * (xv 1 : ℝ)) / (x * (xv 0 : ℝ))
  have ht_pos : 0 < t := by positivity
  have hzx : (xv 2 : ℝ) / (xv 0 : ℝ) = x * (1 + t) := by
    dsimp only [t]; field_simp [ne_of_gt hx0, ne_of_gt hx0p]; linarith only [heq_xy]
  have hzy : (xv 2 : ℝ) / (xv 1 : ℝ) = y * (1 + 1 / t) := by
    dsimp only [t]; field_simp [ne_of_gt hx0, ne_of_gt hy0, ne_of_gt hx0p, ne_of_gt hx1p]; linarith only [heq_xy]
  by_cases h1 : t ≤ T₁
  · have hlo : x ≤ (xv 2 : ℝ) / (xv 0 : ℝ) := by rw [hzx]; nlinarith only [hx0, ht_pos]
    have hhi : (xv 2 : ℝ) / (xv 0 : ℝ) ≤ x * (1 + T₁) := by rw [hzx]; nlinarith only [hx0, h1]
    have hb1 : ((-2 : ℤ) : ℝ) + 1 / (12 : ℝ) ≤ s * Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hlo) (le_of_lt hs)
      norm_num; linarith only [hx1_lo, this]
    have hb2 : s * Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) ≤ ((-2 : ℤ) : ℝ) + 1 - 1 / (12 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs)
      norm_num; linarith only [hx1_hi, this]
    exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 0) (hxv 2) (-2) hb1 hb2 (hceq 0 2)
  · push Not at h1
    by_cases h2 : t ≤ T₂
    · have hinv1 : 1 / T₂ ≤ 1 / t := one_div_le_one_div_of_le ht_pos h2
      have hinv2 : 1 / t ≤ 1 / T₁ := one_div_le_one_div_of_le hT₁ (le_of_lt h1)
      have hlo : y * (1 + 1 / T₂) ≤ (xv 2 : ℝ) / (xv 1 : ℝ) := by rw [hzy]; nlinarith only [hy0, hinv1]
      have hhi : (xv 2 : ℝ) / (xv 1 : ℝ) ≤ y * (1 + 1 / T₁) := by rw [hzy]; nlinarith only [hy0, hinv2]
      have hb1 : ((0 : ℤ) : ℝ) + 1 / (12 : ℝ) ≤ s * Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlo) (le_of_lt hs)
        norm_num; linarith only [hy2_lo, this]
      have hb2 : s * Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) ≤ ((0 : ℤ) : ℝ) + 1 - 1 / (12 : ℝ) := by
        have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs)
        norm_num; linarith only [hy2_hi, this]
      exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 1) (hxv 2) 0 hb1 hb2 (hceq 1 2)
    · push Not at h2
      by_cases h3 : t ≤ T₃
      · have hlo : x * (1 + T₂) ≤ (xv 2 : ℝ) / (xv 0 : ℝ) := by rw [hzx]; nlinarith only [hx0, h2]
        have hhi : (xv 2 : ℝ) / (xv 0 : ℝ) ≤ x * (1 + T₃) := by rw [hzx]; nlinarith only [hx0, h3]
        have hb1 : ((-1 : ℤ) : ℝ) + 1 / (12 : ℝ) ≤ s * Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlo) (le_of_lt hs)
          norm_num; linarith only [hx3_lo, this]
        have hb2 : s * Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) ≤ ((-1 : ℤ) : ℝ) + 1 - 1 / (12 : ℝ) := by
          have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs)
          norm_num; linarith only [hx3_hi, this]
        exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 0) (hxv 2) (-1) hb1 hb2 (hceq 0 2)
      · push Not at h3
        have hinv3 : 1 / t ≤ 1 / T₃ := one_div_le_one_div_of_le hT₃_pos (le_of_lt h3)
        have hlo : y ≤ (xv 2 : ℝ) / (xv 1 : ℝ) := by rw [hzy]; nlinarith only [hy0, ht_pos, one_div_pos.mpr ht_pos]
        have hhi : (xv 2 : ℝ) / (xv 1 : ℝ) ≤ y * (1 + 1 / T₃) := by rw [hzy]; nlinarith only [hy0, hinv3]
        have hb1 : ((-1 : ℤ) : ℝ) + 1 / (12 : ℝ) ≤ s * Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (Real.log_le_log hy0 hlo) (le_of_lt hs)
          norm_num; linarith only [hy4_lo, this]
        have hb2 : s * Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) ≤ ((-1 : ℤ) : ℝ) + 1 - 1 / (12 : ℝ) := by
          have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) (le_of_lt hs)
          norm_num; linarith only [hy4_hi, this]
        exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 1) (hxv 2) (-1) hb1 hb2 (hceq 1 2)

/-- Repeated-squaring helper for elementary `Real.exp` lower bounds (zero `simpa`, zero metavars). -/
private lemma exp_sq_step {c c2 a b : ℝ} (hc : 2 * c = c2) (ha : 0 ≤ a) (hba : b ≤ a ^ 2)
    (h : a ≤ Real.exp c) : b ≤ Real.exp c2 := by
  rw [← hc]
  have heq : Real.exp c ^ 2 = Real.exp (2 * c) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [← heq]; exact le_trans hba (pow_le_pow_left₀ ha h 2)

/-- Helper converting `1 / b ≤ exp (-r)` into `exp r ≤ b`. -/
private lemma exp_le_of_inv_le_exp_neg {r b : ℝ} (hb : 0 < b) (h : 1 / b ≤ Real.exp (-r)) :
    Real.exp r ≤ b := by
  rw [Real.exp_neg, inv_eq_one_div] at h
  have hpos := Real.exp_pos r
  rw [div_le_div_iff₀ hb hpos] at h
  linarith only [h]

/-- Helper converting `exp r ≤ b` and `b ≤ z` into `r ≤ log z`. -/
private lemma le_log_of_exp_le {r b z : ℝ} (hz : 0 < z) (h1 : Real.exp r ≤ b) (h2 : b ≤ z) :
    r ≤ Real.log z :=
  (Real.le_log_iff_exp_le hz).mpr (le_trans h1 h2)

/-- Helper converting `z ≤ b` and `b ≤ exp r` into `log z ≤ r`. -/
private lemma log_le_of_le_exp {r b z : ℝ} (hz : 0 < z) (h1 : z ≤ b) (h2 : b ≤ Real.exp r) :
    Real.log z ≤ r :=
  (Real.log_le_iff_le_exp hz).mpr (le_trans h1 h2)

/-- **Q3 Constant-Scale 12-Colouring Rectangle:**
    `x ∈ [1/20, 5/8]` and `y ∈ [7/5, 17/5]` admits a 12-colouring via `s = 3/10, T = 1/5`. -/
private lemma hasColouring_twelve_of_Q3_box {a b c : ℕ} (_ha : 0 < a) (_hb : 0 < b) (hc : 0 < c)
    (hx_lo : (1 / 20 : ℝ) ≤ (a : ℝ) / c) (hx_hi : (a : ℝ) / c ≤ 5 / 8)
    (hy_lo : (7 / 5 : ℝ) ≤ (b : ℝ) / c) (hy_hi : (b : ℝ) / c ≤ 17 / 5) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  have h_exp_55_18 : (102 / 5 : ℝ) ≤ Real.exp (55 / 18) := by
    have h0 : (2359 / 2304 : ℝ) ≤ Real.exp (55 / 2304) := by
      have := Real.add_one_le_exp (55 / 2304 : ℝ); linarith only [this]
    have h1 : (104831 / 100000 : ℝ) ≤ Real.exp (55 / 1152) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (21979 / 20000 : ℝ) ≤ Real.exp (55 / 576) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    have h3 : (120769 / 100000 : ℝ) ≤ Real.exp (55 / 288) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
    have h4 : (145851 / 100000 : ℝ) ≤ Real.exp (55 / 144) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h3
    have h5 : (8509 / 4000 : ℝ) ≤ Real.exp (55 / 72) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h4
    have h6 : (452519 / 100000 : ℝ) ≤ Real.exp (55 / 36) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h5
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h6
  have h_exp_m5_18 : (3 / 4 : ℝ) ≤ Real.exp (-(5 / 18 : ℝ)) := by
    have h0 : (139 / 144 : ℝ) ≤ Real.exp (-(5 / 144 : ℝ)) := by
      have := Real.add_one_le_exp (-(5 / 144 : ℝ)); linarith only [this]
    have h1 : (11647 / 12500 : ℝ) ≤ Real.exp (-(5 / 72 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (86817 / 100000 : ℝ) ≤ Real.exp (-(5 / 36 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
  have hexp_lo_x : Real.exp (-(55 / 18 : ℝ)) ≤ 1 / 20 :=
    exp_le_of_inv_le_exp_neg (by norm_num) (by
      rw [show -(-(55 / 18 : ℝ)) = 55 / 18 by ring]; linarith only [h_exp_55_18])
  have hexp_lo_y : Real.exp (5 / 18 : ℝ) ≤ 7 / 5 :=
    exp_le_of_inv_le_exp_neg (by norm_num) (by linarith only [h_exp_m5_18])
  set x : ℝ := (a : ℝ) / c
  set y : ℝ := (b : ℝ) / c
  let s : ℝ := 3 / 10
  refine ⟨logModCol 12 (by decide) s, fun xv hxv hceq hsum => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, neg_mul] at hsum
  have heq : (a : ℝ) * (xv 0 : ℝ) + (b : ℝ) * (xv 1 : ℝ) = (c : ℝ) * (xv 2 : ℝ) := by
    have : (a : ℤ) * (xv 0 : ℤ) + (b : ℤ) * (xv 1 : ℤ) = (c : ℤ) * (xv 2 : ℤ) := by omega
    exact_mod_cast this
  have hc_pos : (0 : ℝ) < c := by positivity
  have hx0p : (0 : ℝ) < xv 0 := Nat.cast_pos.mpr (hxv 0)
  have hx1p : (0 : ℝ) < xv 1 := Nat.cast_pos.mpr (hxv 1)
  have hx2p : (0 : ℝ) < xv 2 := Nat.cast_pos.mpr (hxv 2)
  have heq_xy : x * (xv 0 : ℝ) + y * (xv 1 : ℝ) = (xv 2 : ℝ) := by
    dsimp only [x, y]
    have hdiv := congrArg (fun z : ℝ => z / (c : ℝ)) heq
    have hl : ((a : ℝ) * (xv 0 : ℝ) + (b : ℝ) * (xv 1 : ℝ)) / (c : ℝ) =
        (a : ℝ) / c * (xv 0 : ℝ) + (b : ℝ) / c * (xv 1 : ℝ) := by ring
    have hr : (c : ℝ) * (xv 2 : ℝ) / (c : ℝ) = (xv 2 : ℝ) := by field_simp [ne_of_gt hc_pos]
    linarith only [hdiv, hl, hr]
  rcases le_or_gt (y * (xv 1 : ℝ)) ((1 / 5 : ℝ) * (x * (xv 0 : ℝ))) with hle | hgt
  · have hlo : (1 / 20 : ℝ) ≤ (xv 2 : ℝ) / (xv 0 : ℝ) := by
      rw [le_div_iff₀ hx0p]; nlinarith only [heq_xy, hx_lo, hy_lo, hx0p, hx1p]
    have hhi : (xv 2 : ℝ) / (xv 0 : ℝ) ≤ 3 / 4 := by
      rw [div_le_iff₀ hx0p]; nlinarith only [heq_xy, hle, hx_hi, hx0p]
    have hlg1 : -(55 / 18 : ℝ) ≤ Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) :=
      le_log_of_exp_le (by positivity) hexp_lo_x hlo
    have hlg2 : Real.log ((xv 2 : ℝ) / (xv 0 : ℝ)) ≤ -(5 / 18 : ℝ) :=
      log_le_of_le_exp (by positivity) hhi h_exp_m5_18
    exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 0) (hxv 2) (-1)
      (by dsimp only [s]; norm_num; linarith only [hlg1])
      (by dsimp only [s]; norm_num; linarith only [hlg2]) (hceq 0 2)
  · have hlo : (7 / 5 : ℝ) ≤ (xv 2 : ℝ) / (xv 1 : ℝ) := by
      rw [le_div_iff₀ hx1p]; nlinarith only [heq_xy, hx_lo, hy_lo, hx0p, hx1p]
    have hhi : (xv 2 : ℝ) / (xv 1 : ℝ) ≤ 102 / 5 := by
      rw [div_le_iff₀ hx1p]; nlinarith only [heq_xy, hgt, hy_hi, hx1p]
    have hlg1 : (5 / 18 : ℝ) ≤ Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) :=
      le_log_of_exp_le (by positivity) hexp_lo_y hlo
    have hlg2 : Real.log ((xv 2 : ℝ) / (xv 1 : ℝ)) ≤ 55 / 18 :=
      log_le_of_le_exp (by positivity) hhi h_exp_55_18
    exact not_logModCol_eq_of_band (by decide : 0 < 12) (hxv 1) (hxv 2) 0
      (by dsimp only [s]; norm_num; linarith only [hlg1])
      (by dsimp only [s]; norm_num; linarith only [hlg2]) (hceq 1 2)

/-- **Q2 Low Corner 12-Colouring Rectangle:**
    `x ∈ [48/1000, 56/1000]` and `y ∈ [71/100, 752/1000]` admits a 12-colouring via `s = 83/200`. -/
private lemma hasColouring_twelve_of_Q2_box_lo {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx_lo : (48 / 1000 : ℝ) ≤ (a : ℝ) / c) (hx_hi : (a : ℝ) / c ≤ 56 / 1000)
    (hy_lo : (71 / 100 : ℝ) ≤ (b : ℝ) / c) (hy_hi : (b : ℝ) / c ≤ 752 / 1000) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  have h_1150 : (125 / 6 : ℝ) ≤ Real.exp (1150 / 249) := by
    have h0 : (1571 / 996 : ℝ) ≤ Real.exp (1150 / 1992) := by
      have := Real.add_one_le_exp (1150 / 1992 : ℝ); linarith only [this]
    have h1 : (24879 / 10000 : ℝ) ≤ Real.exp (575 / 498) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (154741 / 25000 : ℝ) ≤ Real.exp (575 / 249) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
  have h_m650 : (13 / 200 : ℝ) ≤ Real.exp (-(650 / 249 : ℝ)) := by
    have h0 : (7643 / 7968 : ℝ) ≤ Real.exp (-(325 / 7968 : ℝ)) := by
      have := Real.add_one_le_exp (-(325 / 7968 : ℝ)); linarith only [this]
    have h1 : (11501 / 12500 : ℝ) ≤ Real.exp (-(325 / 3984 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (42327 / 50000 : ℝ) ≤ Real.exp (-(325 / 1992 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    have h3 : (35831 / 50000 : ℝ) ≤ Real.exp (-(325 / 996 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
    have h4 : (25677 / 50000 : ℝ) ≤ Real.exp (-(325 / 498 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h3
    have h5 : (6593 / 25000 : ℝ) ≤ Real.exp (-(325 / 249 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h4
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h5
  have h_m50 : (163 / 200 : ℝ) ≤ Real.exp (-(50 / 249 : ℝ)) := by
    have h0 : (1967 / 1992 : ℝ) ≤ Real.exp (-(25 / 1992 : ℝ)) := by
      have := Real.add_one_le_exp (-(25 / 1992 : ℝ)); linarith only [this]
    have h1 : (19501 / 20000 : ℝ) ≤ Real.exp (-(25 / 996 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (2971 / 3125 : ℝ) ≤ Real.exp (-(25 / 498 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    have h3 : (45193 / 50000 : ℝ) ≤ Real.exp (-(25 / 249 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h3
  have h_550 : (44 / 5 : ℝ) ≤ Real.exp (550 / 249) := by
    have h0 : (16211 / 15936 : ℝ) ≤ Real.exp (275 / 15936) := by
      have := Real.add_one_le_exp (275 / 15936 : ℝ); linarith only [this]
    have h1 : (103481 / 100000 : ℝ) ≤ Real.exp (275 / 7968) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (107083 / 100000 : ℝ) ≤ Real.exp (275 / 3984) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    have h3 : (114667 / 100000 : ℝ) ≤ Real.exp (275 / 1992) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
    have h4 : (26297 / 20000 : ℝ) ≤ Real.exp (275 / 996) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h3
    have h5 : (172883 / 100000 : ℝ) ≤ Real.exp (275 / 498) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h4
    have h6 : (59777 / 20000 : ℝ) ≤ Real.exp (275 / 249) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h5
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h6
  refine hasColouring_twelve_of_four_piece_scale ha hb hc (s := 83 / 200)
    (T₁ := 16 / 100) (T₂ := 137 / 100) (T₃ := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h : -(1150 / 249 : ℝ) ≤ Real.log ((a : ℝ) / c) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < 48 / 1000)
          (by rw [show -(-(1150 / 249 : ℝ)) = 1150 / 249 by ring]; linarith only [h_1150]))
        hx_lo
    linarith only [h]
  · have h : Real.log (((a : ℝ) / c) * (1 + 16 / 100)) ≤ -(650 / 249 : ℝ) :=
      log_le_of_le_exp (by positivity) (by linarith only [hx_hi] : ((a : ℝ) / c) * (1 + 16 / 100) ≤ 13 / 200) h_m650
    linarith only [h]
  · have h : (50 / 249 : ℝ) ≤ Real.log (((b : ℝ) / c) * (1 + 1 / (137 / 100))) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < (71 / 100) * (1 + 1 / (137 / 100)))
          (by linarith only [h_m50]))
        (by linarith only [hy_lo])
    linarith only [h]
  · have h : Real.log (((b : ℝ) / c) * (1 + 1 / (16 / 100))) ≤ 550 / 249 :=
      log_le_of_le_exp (by positivity) (by linarith only [hy_hi] : ((b : ℝ) / c) * (1 + 1 / (16 / 100)) ≤ 44 / 5) h_550
    linarith only [h]
  · have h : -(550 / 249 : ℝ) ≤ Real.log (((a : ℝ) / c) * (1 + 137 / 100)) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < (48 / 1000) * (1 + 137 / 100))
          (by rw [show -(-(550 / 249 : ℝ)) = 550 / 249 by ring]; linarith only [h_550]))
        (by linarith only [hx_lo])
    linarith only [h]
  · have h : Real.log (((a : ℝ) / c) * (1 + 13)) ≤ -(50 / 249 : ℝ) :=
      log_le_of_le_exp (by positivity) (by linarith only [hx_hi] : ((a : ℝ) / c) * (1 + 13) ≤ 163 / 200) h_m50
    linarith only [h]
  · have h : -(550 / 249 : ℝ) ≤ Real.log ((b : ℝ) / c) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < 71 / 100)
          (by rw [show -(-(550 / 249 : ℝ)) = 550 / 249 by ring]; linarith only [h_550]))
        hy_lo
    linarith only [h]
  · have h : Real.log (((b : ℝ) / c) * (1 + 1 / 13)) ≤ -(50 / 249 : ℝ) :=
      log_le_of_le_exp (by positivity) (by linarith only [hy_hi] : ((b : ℝ) / c) * (1 + 1 / 13) ≤ 163 / 200) h_m50
    linarith only [h]

/-- **Q2 High Corner 12-Colouring Rectangle:**
    `x ∈ [55/1000, 66/1000]` and `y ∈ [71/100, 752/1000]` admits a 12-colouring via `s = 11/25`. -/
private lemma hasColouring_twelve_of_Q2_box_hi {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx_lo : (55 / 1000 : ℝ) ≤ (a : ℝ) / c) (hx_hi : (a : ℝ) / c ≤ 66 / 1000)
    (hy_lo : (71 / 100 : ℝ) ≤ (b : ℝ) / c) (hy_hi : (b : ℝ) / c ≤ 752 / 1000) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12 := by
  have h_575 : (200 / 11 : ℝ) ≤ Real.exp (575 / 132) := by
    have h0 : (1631 / 1056 : ℝ) ≤ Real.exp (575 / 1056) := by
      have := Real.add_one_le_exp (575 / 1056 : ℝ); linarith only [this]
    have h1 : (4771 / 2000 : ℝ) ≤ Real.exp (575 / 528) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (569061 / 100000 : ℝ) ≤ Real.exp (575 / 264) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
  have h_m325 : (2 / 25 : ℝ) ≤ Real.exp (-(325 / 132 : ℝ)) := by
    have h0 : (8123 / 8448 : ℝ) ≤ Real.exp (-(325 / 8448 : ℝ)) := by
      have := Real.add_one_le_exp (-(325 / 8448 : ℝ)); linarith only [this]
    have h1 : (92453 / 100000 : ℝ) ≤ Real.exp (-(325 / 4224 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (3419 / 4000 : ℝ) ≤ Real.exp (-(325 / 2112 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    have h3 : (73059 / 100000 : ℝ) ≤ Real.exp (-(325 / 1056 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
    have h4 : (1668 / 3125 : ℝ) ≤ Real.exp (-(325 / 528 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h3
    have h5 : (28489 / 100000 : ℝ) ≤ Real.exp (-(325 / 264 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h4
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h5
  have h_m25 : (821 / 1000 : ℝ) ≤ Real.exp (-(25 / 132 : ℝ)) := by
    have h0 : (1031 / 1056 : ℝ) ≤ Real.exp (-(25 / 1056 : ℝ)) := by
      have := Real.add_one_le_exp (-(25 / 1056 : ℝ)); linarith only [this]
    have h1 : (95321 / 100000 : ℝ) ≤ Real.exp (-(25 / 528 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (4543 / 5000 : ℝ) ≤ Real.exp (-(25 / 264 : ℝ)) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
  have h_275 : (387 / 50 : ℝ) ≤ Real.exp (275 / 132) := by
    have h0 : (793 / 768 : ℝ) ≤ Real.exp (25 / 768) := by
      have := Real.add_one_le_exp (25 / 768 : ℝ); linarith only [this]
    have h1 : (13327 / 12500 : ℝ) ≤ Real.exp (25 / 384) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h0
    have h2 : (113669 / 100000 : ℝ) ≤ Real.exp (25 / 192) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h1
    have h3 : (64603 / 50000 : ℝ) ≤ Real.exp (25 / 96) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h2
    have h4 : (166941 / 100000 : ℝ) ≤ Real.exp (25 / 48) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h3
    have h5 : (69673 / 25000 : ℝ) ≤ Real.exp (25 / 24) := exp_sq_step (by norm_num) (by norm_num) (by norm_num) h4
    exact exp_sq_step (by norm_num) (by norm_num) (by norm_num) h5
  refine hasColouring_twelve_of_four_piece_scale ha hb hc (s := 11 / 25)
    (T₁ := 2 / 10) (T₂ := 135 / 100) (T₃ := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h : -(575 / 132 : ℝ) ≤ Real.log ((a : ℝ) / c) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < 55 / 1000)
          (by rw [show -(-(575 / 132 : ℝ)) = 575 / 132 by ring]; linarith only [h_575]))
        hx_lo
    linarith only [h]
  · have h : Real.log (((a : ℝ) / c) * (1 + 2 / 10)) ≤ -(325 / 132 : ℝ) :=
      log_le_of_le_exp (by positivity) (by linarith only [hx_hi] : ((a : ℝ) / c) * (1 + 2 / 10) ≤ 2 / 25) h_m325
    linarith only [h]
  · have h : (25 / 132 : ℝ) ≤ Real.log (((b : ℝ) / c) * (1 + 1 / (135 / 100))) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < (71 / 100) * (1 + 1 / (135 / 100)))
          (by linarith only [h_m25]))
        (by linarith only [hy_lo])
    linarith only [h]
  · have h : Real.log (((b : ℝ) / c) * (1 + 1 / (2 / 10))) ≤ 275 / 132 :=
      log_le_of_le_exp (by positivity) (by linarith only [hy_hi] : ((b : ℝ) / c) * (1 + 1 / (2 / 10)) ≤ 387 / 50) h_275
    linarith only [h]
  · have h : -(275 / 132 : ℝ) ≤ Real.log (((a : ℝ) / c) * (1 + 135 / 100)) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < (55 / 1000) * (1 + 135 / 100))
          (by rw [show -(-(275 / 132 : ℝ)) = 275 / 132 by ring]; linarith only [h_275]))
        (by linarith only [hx_lo])
    linarith only [h]
  · have h : Real.log (((a : ℝ) / c) * (1 + 11)) ≤ -(25 / 132 : ℝ) :=
      log_le_of_le_exp (by positivity) (by linarith only [hx_hi] : ((a : ℝ) / c) * (1 + 11) ≤ 821 / 1000) h_m25
    linarith only [h]
  · have h : -(275 / 132 : ℝ) ≤ Real.log ((b : ℝ) / c) :=
      le_log_of_exp_le (by positivity)
        (exp_le_of_inv_le_exp_neg (by norm_num : (0 : ℝ) < 71 / 100)
          (by rw [show -(-(275 / 132 : ℝ)) = 275 / 132 by ring]; linarith only [h_275]))
        hy_lo
    linarith only [h]
  · have h : Real.log (((b : ℝ) / c) * (1 + 1 / 11)) ≤ -(25 / 132 : ℝ) :=
      log_le_of_le_exp (by positivity) (by linarith only [hy_hi] : ((b : ℝ) / c) * (1 + 1 / 11) ≤ 821 / 1000) h_m25
    linarith only [h]

/-! ### Section 4: Universal `K = 12` Prime-by-Prime Farkas Lemma & `K = 11` Impossibility Barrier -/

private lemma le_padicValNat_add_of_min {p : ℕ} (hp : p.Prime) {x y : ℤ} (hxy : x + y ≠ 0) :
    min (padicValNat p x.natAbs) (padicValNat p y.natAbs) ≤ padicValNat p (x + y).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  let k := min (padicValNat p x.natAbs) (padicValNat p y.natAbs)
  have hdx : ((p ^ k : ℕ) : ℤ) ∣ x :=
    Int.natCast_dvd.mpr ((pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd)
  have hdy : ((p ^ k : ℕ) : ℤ) ∣ y :=
    Int.natCast_dvd.mpr ((pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd)
  exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hxy)).mp (Int.natCast_dvd.mp (dvd_add hdx hdy))

/-- **Universal `K = 12` Prime-by-Prime Farkas Inequality:**
    If `¬ HasColouring ![a, b, -c] 12`, then for every non-negative integer tuple
    `(w₁, w₂, w₃, w₄, pa, pb, pc)` satisfying `3 * p_i ≤ 2 * (w₁ + w_j)` and `p_j + p_k ≤ 3 * w_i`,
    we have `a^pa * b^pb * c^pc ≤ |a+b-c|^w₁ * |b-c|^w₂ * |a-c|^w₃ * (a+b)^w₄`. -/
private lemma farkas_ineq_of_not_hasColouring_twelve {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1)
    (hac : a ≠ c) (hbc : b ≠ c) (habc : a + b ≠ c)
    (hgt : ¬ HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12)
    (w₁ w₂ w₃ w₄ pa pb pc : ℕ)
    (hpa : 3 * pa ≤ 2 * (w₁ + w₂))
    (hpb : 3 * pb ≤ 2 * (w₁ + w₃))
    (hpc : 3 * pc ≤ 2 * (w₁ + w₄))
    (hga : pb + pc ≤ 3 * w₂)
    (hgb : pa + pc ≤ 3 * w₃)
    (hgc : pa + pb ≤ 3 * w₄) :
    a ^ pa * b ^ pb * c ^ pc ≤
      ((a : ℤ) + b - c).natAbs ^ w₁ * ((b : ℤ) - c).natAbs ^ w₂ *
      ((a : ℤ) - c).natAbs ^ w₃ * (a + b) ^ w₄ := by
  let S₁ := ((a : ℤ) + b - c).natAbs
  let S₂ := ((b : ℤ) - c).natAbs
  let S₃ := ((a : ℤ) - c).natAbs
  let S₄ := a + b
  have hS₁ : 0 < S₁ := Int.natAbs_pos.mpr (by omega)
  have hS₂ : 0 < S₂ := Int.natAbs_pos.mpr (by omega)
  have hS₃ : 0 < S₃ := Int.natAbs_pos.mpr (by omega)
  have hS₄ : 0 < S₄ := by omega
  let LHS := a ^ pa * b ^ pb * c ^ pc
  let RHS := S₁ ^ w₁ * S₂ ^ w₂ * S₃ ^ w₃ * S₄ ^ w₄
  have hLHS_pos : 0 < LHS := by positivity
  have hRHS_pos : 0 < RHS := by positivity
  refine Nat.le_of_dvd hRHS_pos ((Nat.factorization_le_iff_dvd (Nat.ne_of_gt hLHS_pos)
    (Nat.ne_of_gt hRHS_pos)).mp ?_)
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hL : LHS.factorization p =
        pa * padicValNat p a + pb * padicValNat p b + pc * padicValNat p c := by
      dsimp only [LHS]
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      simp [Nat.factorization_def _ hp]
    have hR : RHS.factorization p =
        w₁ * padicValNat p S₁ + w₂ * padicValNat p S₂ +
        w₃ * padicValNat p S₃ + w₄ * padicValNat p S₄ := by
      dsimp only [RHS]
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow,
        Nat.factorization_pow, Nat.factorization_pow]
      simp [Nat.factorization_def _ hp]
    rw [hL, hR]
    set va := padicValNat p a
    set vb := padicValNat p b
    set vc := padicValNat p c
    have hmin0 : va = 0 ∨ vb = 0 ∨ vc = 0 := by
      by_contra hall
      push Not at hall
      have hpa' : p ∣ a := by simpa [pow_one] using (padicValNat_dvd_iff_le (Nat.ne_of_gt ha)).mpr (by omega : 1 ≤ va)
      have hpb' : p ∣ b := by simpa [pow_one] using (padicValNat_dvd_iff_le (Nat.ne_of_gt hb)).mpr (by omega : 1 ≤ vb)
      have hpc' : p ∣ c := by simpa [pow_one] using (padicValNat_dvd_iff_le (Nat.ne_of_gt hc)).mpr (by omega : 1 ≤ vc)
      exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd hpa' hpb') hpc')
    have hnotdist : va = vb ∨ va = vc ∨ vb = vc := by
      by_contra hne
      push Not at hne
      have hinj : Function.Injective fun i : Fin 3 =>
          padicValNat p ((![(a : ℤ), (b : ℤ), -(c : ℤ)]) i).natAbs := by
        intro i j hij
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Int.natAbs_natCast, Int.natAbs_neg] at hij
        all_goals first | rfl | exact absurd hij hne.1 | exact absurd hij.symm hne.1 |
          exact absurd hij hne.2.1 | exact absurd hij.symm hne.2.1 |
          exact absurd hij hne.2.2 | exact absurd hij.symm hne.2.2
      have h8 := hasColouring_eight_of_distinct_padicVal
        (by intro i; fin_cases i <;> simp <;> omega) hp hinj
      exact hgt (h8.mono (by decide))
    have hgt_perm : ∀ (e : Equiv.Perm (Fin 3)) (x₀ x₁ x₂ : ℤ),
        (![(a : ℤ), (b : ℤ), -(c : ℤ)]) ∘ e = ![x₀, x₁, x₂] → ¬ HasColouring ![x₀, x₁, x₂] 12 := by
      intro e x₀ x₁ x₂ hcomp
      rw [← hcomp, HasColouring.comp_equiv]; exact hgt
    have ha_ne : (a : ℤ) ≠ 0 := by omega
    have hb_ne : (b : ℤ) ≠ 0 := by omega
    have hnc_ne : -(c : ℤ) ≠ 0 := by omega
    have hnatAbs_a : (a : ℤ).natAbs = a := Int.natAbs_natCast a
    have hnatAbs_b : (b : ℤ).natAbs = b := Int.natAbs_natCast b
    have hnatAbs_nc : (-(c : ℤ)).natAbs = c := by simp
    have hlow_step : ∀ (q d u₁ u₂ v₁ v₂ : ℕ),
        3 * q ≤ 2 * (u₁ + u₂) → 2 * d ≤ 3 * v₁ → 2 * d ≤ 3 * v₂ →
        q * d ≤ u₁ * v₁ + u₂ * v₂ := by
      intro q d u₁ u₂ v₁ v₂ hq hv1 hv2
      have h1 := Nat.mul_le_mul_right d hq
      have h2 := Nat.mul_le_mul_left u₁ hv1
      have h3 := Nat.mul_le_mul_left u₂ hv2
      have h3m : 3 * (q * d) ≤ 3 * (u₁ * v₁ + u₂ * v₂) := by
        calc 3 * (q * d) = 3 * q * d := by ring
          _ ≤ 2 * (u₁ + u₂) * d := h1
          _ = u₁ * (2 * d) + u₂ * (2 * d) := by ring
          _ ≤ u₁ * (3 * v₁) + u₂ * (3 * v₂) := Nat.add_le_add h2 h3
          _ = 3 * (u₁ * v₁ + u₂ * v₂) := by ring
      omega
    have hhi_step : ∀ (q₁ q₂ d u v : ℕ),
        q₁ + q₂ ≤ 3 * u → 3 * d ≤ v → q₁ * d + q₂ * d ≤ u * v := by
      intro q₁ q₂ d u v hq hv
      have h1 := Nat.mul_le_mul_right d hq
      have h2 := Nat.mul_le_mul_left u hv
      calc q₁ * d + q₂ * d = (q₁ + q₂) * d := by ring
        _ ≤ 3 * u * d := h1
        _ = u * (3 * d) := by ring
        _ ≤ u * v := h2
    have hpat_00d : va = 0 → vb = 0 → vc ≠ 0 →
        pa * va + pb * vb + pc * vc ≤
        w₁ * padicValNat p S₁ + w₂ * padicValNat p S₂ + w₃ * padicValNat p S₃ + w₄ * padicValNat p S₄ := by
      intro hva0 hvb0 hvc_ne
      have hlow : ¬ 3 * padicValNat p S₄ ≤ 2 * vc := by
        intro hle
        have hab_abs : ((a : ℤ) + (b : ℤ)).natAbs = S₄ := by dsimp only [S₄]; omega
        have hle' : 3 * padicValNat p ((a : ℤ) + (b : ℤ)).natAbs ≤ 2 * vc := by rwa [hab_abs]
        exact hgt (hasColouring_twelve_of_low_pair hp (by omega) ha_ne hb_ne hnc_ne
          (by rw [hnatAbs_a]; exact hva0) (by rw [hnatAbs_b]; exact hvb0)
          (by rw [hnatAbs_nc]) (by omega) hle')
      have hv4 : 2 * vc ≤ 3 * padicValNat p S₄ := by omega
      have hv1 : 2 * vc ≤ 3 * padicValNat p S₁ := by
        have hm := le_padicValNat_add_of_min hp (x := (a : ℤ) + b) (y := -(c : ℤ)) (by omega)
        have h1 : ((a : ℤ) + b).natAbs = S₄ := by dsimp only [S₄]; omega
        have h2 : ((a : ℤ) + b + -(c : ℤ)).natAbs = S₁ := by dsimp only [S₁]; congr 1
        rw [h1, h2, hnatAbs_nc] at hm
        omega
      rw [hva0, hvb0, mul_zero, mul_zero, zero_add, zero_add]
      have h := hlow_step pc vc w₁ w₄ (padicValNat p S₁) (padicValNat p S₄) hpc hv1 hv4
      omega
    have hpat_0d0 : va = 0 → vc = 0 → vb ≠ 0 →
        pa * va + pb * vb + pc * vc ≤
        w₁ * padicValNat p S₁ + w₂ * padicValNat p S₂ + w₃ * padicValNat p S₃ + w₄ * padicValNat p S₄ := by
      intro hva0 hvc0 hvb_ne
      have hgt' : ¬ HasColouring ![(a : ℤ), -(c : ℤ), (b : ℤ)] 12 :=
        hgt_perm (Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
      have hlow : ¬ 3 * padicValNat p S₃ ≤ 2 * vb := by
        intro hle
        have hsub : ((a : ℤ) + -(c : ℤ)).natAbs = S₃ := by dsimp only [S₃]; congr 1
        have hle' : 3 * padicValNat p ((a : ℤ) + -(c : ℤ)).natAbs ≤ 2 * vb := by rwa [hsub]
        exact hgt' (hasColouring_twelve_of_low_pair hp (by omega) ha_ne hnc_ne hb_ne
          (by rw [hnatAbs_a]; exact hva0) (by rw [hnatAbs_nc]; exact hvc0)
          (by rw [hnatAbs_b]) (by omega) hle')
      have hv3 : 2 * vb ≤ 3 * padicValNat p S₃ := by omega
      have hv1 : 2 * vb ≤ 3 * padicValNat p S₁ := by
        have hm := le_padicValNat_add_of_min hp (x := (a : ℤ) - c) (y := (b : ℤ)) (by omega)
        have h1 : ((a : ℤ) - c).natAbs = S₃ := rfl
        have h2 : ((a : ℤ) - c + b).natAbs = S₁ := by dsimp only [S₁]; congr 1; ring
        rw [h1, h2, hnatAbs_b] at hm
        omega
      rw [hva0, hvc0, mul_zero, mul_zero, zero_add, add_zero]
      have h := hlow_step pb vb w₁ w₃ (padicValNat p S₁) (padicValNat p S₃) hpb hv1 hv3
      omega
    have hpat_d00 : vb = 0 → vc = 0 → va ≠ 0 →
        pa * va + pb * vb + pc * vc ≤
        w₁ * padicValNat p S₁ + w₂ * padicValNat p S₂ + w₃ * padicValNat p S₃ + w₄ * padicValNat p S₄ := by
      intro hvb0 hvc0 hva_ne
      have hgt' : ¬ HasColouring ![(b : ℤ), -(c : ℤ), (a : ℤ)] 12 :=
        hgt_perm (Equiv.swap 0 1 * Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
      have hlow : ¬ 3 * padicValNat p S₂ ≤ 2 * va := by
        intro hle
        have hsub : ((b : ℤ) + -(c : ℤ)).natAbs = S₂ := by dsimp only [S₂]; congr 1
        have hle' : 3 * padicValNat p ((b : ℤ) + -(c : ℤ)).natAbs ≤ 2 * va := by rwa [hsub]
        exact hgt' (hasColouring_twelve_of_low_pair hp (by omega) hb_ne hnc_ne ha_ne
          (by rw [hnatAbs_b]; exact hvb0) (by rw [hnatAbs_nc]; exact hvc0)
          (by rw [hnatAbs_a]) (by omega) hle')
      have hv2 : 2 * va ≤ 3 * padicValNat p S₂ := by omega
      have hv1 : 2 * va ≤ 3 * padicValNat p S₁ := by
        have hm := le_padicValNat_add_of_min hp (x := (b : ℤ) - c) (y := (a : ℤ)) (by omega)
        have h1 : ((b : ℤ) - c).natAbs = S₂ := rfl
        have h2 : ((b : ℤ) - c + a).natAbs = S₁ := by dsimp only [S₁]; congr 1; ring
        rw [h1, h2, hnatAbs_a] at hm
        omega
      rw [hvb0, hvc0, mul_zero, mul_zero, add_zero, add_zero]
      have h := hlow_step pa va w₁ w₂ (padicValNat p S₁) (padicValNat p S₂) hpa hv1 hv2
      omega
    rcases hmin0 with hva0 | hvb0 | hvc0
    · rcases hnotdist with hab | hac' | hbc'
      · have hvb0 : vb = 0 := hab.symm.trans hva0
        by_cases hvc0 : vc = 0
        · rw [hva0, hvb0, hvc0]; simp
        · exact hpat_00d hva0 hvb0 hvc0
      · have hvc0 : vc = 0 := hac'.symm.trans hva0
        by_cases hvb0 : vb = 0
        · rw [hva0, hvb0, hvc0]; simp
        · exact hpat_0d0 hva0 hvc0 hvb0
      · by_cases hvb0 : vb = 0
        · have hvc0 : vc = 0 := hbc'.symm.trans hvb0
          rw [hva0, hvb0, hvc0]; simp
        · have hgt' : ¬ HasColouring ![(b : ℤ), -(c : ℤ), (a : ℤ)] 12 :=
            hgt_perm (Equiv.swap 0 1 * Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
          have hhi : ¬ padicValNat p S₂ ≤ 3 * vb := by
            intro hle
            have hsub : ((b : ℤ) + -(c : ℤ)).natAbs = S₂ := by dsimp only [S₂]; congr 1
            have hle' : padicValNat p ((b : ℤ) + -(c : ℤ)).natAbs ≤ 3 * vb := by rwa [hsub]
            exact hgt' (hasColouring_twelve_of_high_pair hp (by omega) hb_ne hnc_ne ha_ne
              (by rw [hnatAbs_b]) (by rw [hnatAbs_nc]; exact hbc'.symm)
              (by rw [hnatAbs_a]; exact hva0) (by omega) hle')
          have hv2 : 3 * vb ≤ padicValNat p S₂ := by omega
          rw [hva0, ← hbc', mul_zero, zero_add]
          have h := hhi_step pb pc vb w₂ (padicValNat p S₂) hga hv2
          omega
    · rcases hnotdist with hab | hac' | hbc'
      · have hva0 : va = 0 := hab.trans hvb0
        by_cases hvc0 : vc = 0
        · rw [hva0, hvb0, hvc0]; simp
        · exact hpat_00d hva0 hvb0 hvc0
      · by_cases hva0 : va = 0
        · have hvc0 : vc = 0 := hac'.symm.trans hva0
          rw [hva0, hvb0, hvc0]; simp
        · have hgt' : ¬ HasColouring ![(a : ℤ), -(c : ℤ), (b : ℤ)] 12 :=
            hgt_perm (Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
          have hhi : ¬ padicValNat p S₃ ≤ 3 * va := by
            intro hle
            have hsub : ((a : ℤ) + -(c : ℤ)).natAbs = S₃ := by dsimp only [S₃]; congr 1
            have hle' : padicValNat p ((a : ℤ) + -(c : ℤ)).natAbs ≤ 3 * va := by rwa [hsub]
            exact hgt' (hasColouring_twelve_of_high_pair hp (by omega) ha_ne hnc_ne hb_ne
              (by rw [hnatAbs_a]) (by rw [hnatAbs_nc]; exact hac'.symm)
              (by rw [hnatAbs_b]; exact hvb0) (by omega) hle')
          have hv3 : 3 * va ≤ padicValNat p S₃ := by omega
          rw [hvb0, ← hac', mul_zero, add_zero]
          have h := hhi_step pa pc va w₃ (padicValNat p S₃) hgb hv3
          omega
      · have hvc0 : vc = 0 := hbc'.symm.trans hvb0
        by_cases hva0 : va = 0
        · rw [hva0, hvb0, hvc0]; simp
        · exact hpat_d00 hvb0 hvc0 hva0
    · rcases hnotdist with hab | hac' | hbc'
      · by_cases hva0 : va = 0
        · have hvb0 : vb = 0 := hab.symm.trans hva0
          rw [hva0, hvb0, hvc0]; simp
        · have hhi : ¬ padicValNat p S₄ ≤ 3 * va := by
            intro hle
            have hab_abs : ((a : ℤ) + (b : ℤ)).natAbs = S₄ := by dsimp only [S₄]; omega
            have hle' : padicValNat p ((a : ℤ) + (b : ℤ)).natAbs ≤ 3 * va := by rwa [hab_abs]
            exact hgt (hasColouring_twelve_of_high_pair hp (by omega) ha_ne hb_ne hnc_ne
              (by rw [hnatAbs_a]) (by rw [hnatAbs_b]; exact hab.symm)
              (by rw [hnatAbs_nc]; exact hvc0) (by omega) hle')
          have hv4 : 3 * va ≤ padicValNat p S₄ := by omega
          rw [hvc0, ← hab, mul_zero, add_zero]
          have h := hhi_step pa pb va w₄ (padicValNat p S₄) hgc hv4
          omega
      · have hva0 : va = 0 := hac'.trans hvc0
        by_cases hvb0 : vb = 0
        · rw [hva0, hvb0, hvc0]; simp
        · exact hpat_0d0 hva0 hvc0 hvb0
      · have hvb0 : vb = 0 := hbc'.trans hvc0
        by_cases hva0 : va = 0
        · rw [hva0, hvb0, hvc0]; simp
        · exact hpat_d00 hvb0 hvc0 hva0
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Two tiny symmetric `K = 12` real-ratio Farkas inequalities from `¬ HasColouring ![a, b, -c] 12`:
    - `A₁₂` (`deg 33`): `x^12 * y^9 ≤ |x+y-1|^11 * |y-1|^7 * |x-1|^8 * (x+y)^7`
    - `B₁₂` (`deg 44`): `x^14 * y^16 ≤ |x+y-1|^11 * |y-1|^10 * |x-1|^13 * (x+y)^10` -/
private lemma real_farkas_of_not_hasColouring_twelve {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1)
    (hac : a ≠ c) (hbc : b ≠ c) (habc : a + b ≠ c)
    (hgt : ¬ HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 12) :
    let x : ℝ := (a : ℝ) / (c : ℝ)
    let y : ℝ := (b : ℝ) / (c : ℝ)
    (x ^ 12 * y ^ 9 ≤ |x + y - 1| ^ 11 * |y - 1| ^ 7 * |x - 1| ^ 8 * (x + y) ^ 7) ∧
    (x ^ 14 * y ^ 16 ≤ |x + y - 1| ^ 11 * |y - 1| ^ 10 * |x - 1| ^ 13 * (x + y) ^ 10) := by
  intro x y
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hcast : ∀ (w₁ w₂ w₃ w₄ pa pb pc : ℕ),
      pa + pb + pc = w₁ + w₂ + w₃ + w₄ →
      3 * pa ≤ 2 * (w₁ + w₂) → 3 * pb ≤ 2 * (w₁ + w₃) → 3 * pc ≤ 2 * (w₁ + w₄) →
      pb + pc ≤ 3 * w₂ → pa + pc ≤ 3 * w₃ → pa + pb ≤ 3 * w₄ →
      x ^ pa * y ^ pb ≤ |x + y - 1| ^ w₁ * |y - 1| ^ w₂ * |x - 1| ^ w₃ * (x + y) ^ w₄ := by
    intro w₁ w₂ w₃ w₄ pa pb pc hdeg hpa hpb hpc hga hgb hgc
    have hnat := farkas_ineq_of_not_hasColouring_twelve ha hb hc hgcd hac hbc habc hgt
      w₁ w₂ w₃ w₄ pa pb pc hpa hpb hpc hga hgb hgc
    have hreal : ((a : ℝ) ^ pa * (b : ℝ) ^ pb * (c : ℝ) ^ pc) ≤
        |(a : ℝ) + b - c| ^ w₁ * |(b : ℝ) - c| ^ w₂ *
        |(a : ℝ) - c| ^ w₃ * ((a : ℝ) + b) ^ w₄ := by
      have h' : ((a ^ pa * b ^ pb * c ^ pc : ℕ) : ℝ) ≤
          ((((a : ℤ) + b - c).natAbs ^ w₁ * ((b : ℤ) - c).natAbs ^ w₂ *
          ((a : ℤ) - c).natAbs ^ w₃ * (a + b) ^ w₄ : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have habs1 : ((((a : ℤ) + b - c).natAbs : ℕ) : ℝ) = |(a : ℝ) + b - c| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      have habs2 : ((((b : ℤ) - c).natAbs : ℕ) : ℝ) = |(b : ℝ) - c| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      have habs3 : ((((a : ℤ) - c).natAbs : ℕ) : ℝ) = |(a : ℝ) - c| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      push_cast at h'
      rw [habs1, habs2, habs3] at h'
      exact h'
    have hpow_c : (0 : ℝ) < (c : ℝ) ^ (w₁ + w₂ + w₃ + w₄) := by positivity
    rw [← mul_le_mul_iff_left₀ hpow_c]
    have hL : x ^ pa * y ^ pb * (c : ℝ) ^ (w₁ + w₂ + w₃ + w₄) =
        (a : ℝ) ^ pa * (b : ℝ) ^ pb * (c : ℝ) ^ pc := by
      rw [← hdeg]
      dsimp only [x, y]
      have hne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
      rw [div_pow, div_pow, pow_add, pow_add]
      field_simp [hne]
    have hR : |x + y - 1| ^ w₁ * |y - 1| ^ w₂ * |x - 1| ^ w₃ *
        (x + y) ^ w₄ * (c : ℝ) ^ (w₁ + w₂ + w₃ + w₄) =
        |(a : ℝ) + b - c| ^ w₁ * |(b : ℝ) - c| ^ w₂ *
        |(a : ℝ) - c| ^ w₃ * ((a : ℝ) + b) ^ w₄ := by
      have h1 : |x + y - 1| * (c : ℝ) = |(a : ℝ) + b - c| := by
        calc |x + y - 1| * (c : ℝ) = |x + y - 1| * |(c : ℝ)| := by rw [abs_of_pos hc_pos]
          _ = |(x + y - 1) * (c : ℝ)| := (abs_mul _ _).symm
          _ = |(a : ℝ) + b - c| := by dsimp only [x, y]; congr 1; field_simp [ne_of_gt hc_pos]
      have h2 : |y - 1| * (c : ℝ) = |(b : ℝ) - c| := by
        calc |y - 1| * (c : ℝ) = |y - 1| * |(c : ℝ)| := by rw [abs_of_pos hc_pos]
          _ = |(y - 1) * (c : ℝ)| := (abs_mul _ _).symm
          _ = |(b : ℝ) - c| := by dsimp only [y]; congr 1; field_simp [ne_of_gt hc_pos]
      have h3 : |x - 1| * (c : ℝ) = |(a : ℝ) - c| := by
        calc |x - 1| * (c : ℝ) = |x - 1| * |(c : ℝ)| := by rw [abs_of_pos hc_pos]
          _ = |(x - 1) * (c : ℝ)| := (abs_mul _ _).symm
          _ = |(a : ℝ) - c| := by dsimp only [x]; congr 1; field_simp [ne_of_gt hc_pos]
      have h4 : (x + y) * (c : ℝ) = (a : ℝ) + b := by
        dsimp only [x, y]; field_simp [ne_of_gt hc_pos]
      calc |x + y - 1| ^ w₁ * |y - 1| ^ w₂ * |x - 1| ^ w₃ *
            (x + y) ^ w₄ * (c : ℝ) ^ (w₁ + w₂ + w₃ + w₄)
          = (|x + y - 1| * (c : ℝ)) ^ w₁ * (|y - 1| * (c : ℝ)) ^ w₂ *
            (|x - 1| * (c : ℝ)) ^ w₃ * ((x + y) * (c : ℝ)) ^ w₄ := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
        _ = _ := by rw [h1, h2, h3, h4]
    rw [hL, hR]; exact hreal
  exact ⟨
    hcast 11 7 8 7 12 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hcast 11 10 13 10 14 16 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  ⟩

/-- **Sharp `K = 11` Empty-Polytope Barrier:**
    At `K = 11` (`M = 8/3`, `R = 5/8`), the homogeneous 3-fold `p`-adic Farkas polytope collapses
    to `{0}` (`w₁ = w₂ = w₃ = w₄ = 0`), certifying that `12` is the exact information-theoretic
    floor of the 3-fold `p`-adic Farkas framework (regardless of the Archimedean colouring). -/
theorem farkas_k11_empty {w₁ w₂ w₃ w₄ pa pb pc : ℚ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (hdeg : pa + pb + pc = w₁ + w₂ + w₃ + w₄)
    (hpa : 8 * pa ≤ 5 * (w₁ + w₂))
    (hpb : 8 * pb ≤ 5 * (w₁ + w₃))
    (hpc : 8 * pc ≤ 5 * (w₁ + w₄))
    (hga : 3 * (pb + pc) ≤ 8 * w₂)
    (hgb : 3 * (pa + pc) ≤ 8 * w₃)
    (hgc : 3 * (pa + pb) ≤ 8 * w₄) :
    w₁ = 0 ∧ w₂ = 0 ∧ w₃ = 0 ∧ w₄ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma amgm_2 (x y : ℝ) : x * y ≤ ((x + y) / 2) ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma amgm_4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  have h1 : a * b ≤ ((a + b) / 2) ^ 2 := amgm_2 a b
  have h2 : c * d ≤ ((c + d) / 2) ^ 2 := amgm_2 c d
  have h3 : ((a + b) / 2) * ((c + d) / 2) ≤ (((a + b) / 2 + (c + d) / 2) / 2) ^ 2 :=
    amgm_2 ((a + b) / 2) ((c + d) / 2)
  have havg : ((a + b) / 2 + (c + d) / 2) / 2 = (a + b + c + d) / 4 := by ring
  rw [havg] at h3
  have h4 : (((a + b) / 2) * ((c + d) / 2)) ^ 2 ≤ (((a + b + c + d) / 4) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  calc a * b * c * d = (a * b) * (c * d) := by ring
    _ ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 :=
        mul_le_mul h1 h2 (mul_nonneg hc hd) (by positivity)
    _ = (((a + b) / 2) * ((c + d) / 2)) ^ 2 := by ring
    _ ≤ (((a + b + c + d) / 4) ^ 2) ^ 2 := h4
    _ = ((a + b + c + d) / 4) ^ 4 := by ring

/-- 16-term AM-GM `u^3 * v^13 ≤ (3^3 * 13^13 / 16^16) * (u + v)^16` (two calls to `amgm_4`). -/
private lemma amgm_16_3_13 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 3 * v ^ 13 ≤ (3 ^ 3 * 13 ^ 13 / 16 ^ 16 : ℝ) * (u + v) ^ 16 := by
  let a := (13 / 3 : ℝ) * u
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have h1 : a * a * a * v ≤ ((3 * a + v) / 4) ^ 4 := by
    have h := amgm_4 ha ha ha hv
    have heq : (a + a + a + v) / 4 = (3 * a + v) / 4 := by ring
    rwa [heq] at h
  have h2 : ((3 * a + v) / 4) * v * v * v ≤ ((13 / 16 : ℝ) * (u + v)) ^ 4 := by
    have h := amgm_4 (by positivity : 0 ≤ (3 * a + v) / 4) hv hv hv
    have heq : ((3 * a + v) / 4 + v + v + v) / 4 = (13 / 16 : ℝ) * (u + v) := by dsimp only [a]; ring
    rwa [heq] at h
  have h3 : (((3 * a + v) / 4) * v * v * v) ^ 4 ≤ (((13 / 16 : ℝ) * (u + v)) ^ 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h2 4
  have hprod : a ^ 3 * v ^ 13 ≤ ((13 / 16 : ℝ) * (u + v)) ^ 16 := by
    calc a ^ 3 * v ^ 13 = (a * a * a * v) * v ^ 12 := by ring
      _ ≤ ((3 * a + v) / 4) ^ 4 * v ^ 12 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (((3 * a + v) / 4) * v * v * v) ^ 4 := by ring
      _ ≤ (((13 / 16 : ℝ) * (u + v)) ^ 4) ^ 4 := h3
      _ = ((13 / 16 : ℝ) * (u + v)) ^ 16 := by rw [← pow_mul]
  have hL : a ^ 3 * v ^ 13 = (13 / 3 : ℝ) ^ 3 * (u ^ 3 * v ^ 13) := by dsimp only [a]; ring
  have hR : ((13 / 16 : ℝ) * (u + v)) ^ 16 =
      (13 / 3 : ℝ) ^ 3 * ((3 ^ 3 * 13 ^ 13 / 16 ^ 16 : ℝ) * (u + v) ^ 16) := by
    rw [mul_pow]; generalize (u + v) ^ 16 = P; norm_num; ring
  rw [hL, hR] at hprod
  exact le_of_mul_le_mul_left hprod (by norm_num)

/-! ### Section 5: Elementary Modular Algebraic Kills of `Q1`, `Q3`, and `Q2` at `K = 12` -/

/-! #### Pure-`ℕ` Exact Kernel-Decidable Cell Certificates (zero heavy `ℝ` `norm_num`) -/

private abbrev ok3A (D an bn : ℕ) : Prop :=
  0 < D ∧ an ≤ bn ∧ 2 * bn ≤ D ∧
  an ^ 3 * (2 * D ^ 2 - an ^ 2) ≤ D ^ 5 ∧
  an ^ 3 * D * (2 * D ^ 2 - an ^ 2) + an ^ 2 * (D ^ 2 - bn ^ 2) ^ 2 ≤ D ^ 6 ∧
  (D ^ 6 - an ^ 3 * D * (2 * D ^ 2 - an ^ 2) - an ^ 2 * (D ^ 2 - bn ^ 2) ^ 2) ^ 10 *
  (D ^ 5 - an ^ 3 * (2 * D ^ 2 - an ^ 2)) ^ 11 * bn ^ 11 * (2 * D ^ 2 - an ^ 2) ^ 13 <
  ((D ^ 2 - bn ^ 2) ^ 2) ^ 14 * D ^ 96

private abbrev ok3C (D an bn : ℕ) : Prop :=
  0 < D ∧ an ≤ D ∧
  bn * (60 * bn + 49 * D) ^ 11 * (D ^ 2 - an ^ 2) ^ 7 * (7 * D ^ 2 + 5 * bn ^ 2) ^ 7 * 7 ^ 4 <
  2 * 60 ^ 11 * 12 ^ 7 * 5 ^ 4 * D ^ 40

private abbrev ok2B1 (D an bn : ℕ) : Prop :=
  0 < D ∧ an ≤ bn ∧ 5 * bn ≤ 2 * D ∧ an * D + an ^ 2 ≤ 2 * D ^ 2 ∧
  bn ^ 11 * (2 * D ^ 2 - an * D - an ^ 2) ^ 11 * (2 * D ^ 2 - an ^ 2) ^ 8 *
  (D ^ 3 - an ^ 3) ^ 7 * ((D ^ 2 - an ^ 2) ^ 2 + an ^ 3 * D) ^ 7 <
  (D ^ 2 - bn ^ 2) ^ 24 * D ^ 50

private abbrev okBox (D yn xn sn : ℕ) : Prop :=
  0 < D ∧ 0 < yn ∧ 0 < xn ∧ D ≤ 2 * sn ∧ sn ≤ D ∧ xn ≤ D ∧ yn ≤ D ∧
  (D - sn) ^ 11 * sn ^ 7 * (D - xn) ^ 7 * (D - yn) ^ 8 < yn ^ 12 * xn ^ 9 * D ^ 12

private lemma pow11_lt_of_nat {cn xn D : ℕ} (hD : 0 < D) (h : cn ^ 11 < xn * D ^ 10) :
    ((cn : ℝ) / D) ^ 11 < (xn : ℝ) / D := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [div_pow, div_lt_div_iff₀ (by positivity) hD0]
  have h' : (cn : ℝ) ^ 11 < (xn : ℝ) * (D : ℝ) ^ 10 := by exact_mod_cast h
  have hL : (cn : ℝ) ^ 11 * (D : ℝ) < (xn : ℝ) * (D : ℝ) ^ 10 * (D : ℝ) :=
    mul_lt_mul_of_pos_right h' hD0
  rwa [mul_assoc, ← pow_succ] at hL

/-! #### Quadrant 1 (`1 < x ≤ y`) Kill -/

private lemma kill_Q1_twelve {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (h1 : (x ^ 2 - 1) * (y - 1) < 1) (h2 : (x - 1) * (y ^ 2 - 1) < 1)
    (hB : x ^ 14 * y ^ 16 ≤ |x + y - 1| ^ 11 * |y - 1| ^ 10 * |x - 1| ^ 13 * (x + y) ^ 10) :
    False := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hx_lt2 : x < 2 := by
    by_contra h; push Not at h
    have hx2 : (3 : ℝ) ≤ x ^ 2 - 1 := by nlinarith only [h]
    have hy1 : (1 : ℝ) ≤ y - 1 := by linarith only [h, hxy]
    nlinarith only [h1, hx2, hy1]
  rw [abs_of_nonneg (by linarith only [hx, hy] : 0 ≤ x + y - 1),
      abs_of_nonneg (by linarith only [hy] : 0 ≤ y - 1),
      abs_of_nonneg (by linarith only [hx] : 0 ≤ x - 1)] at hB
  have hstep : (x + y - 1) ^ 11 * (y - 1) ^ 10 * (x - 1) ^ 13 * (x + y) ^ 10 <
      (2 : ℝ) ^ 11 * (x - 1) ^ 3 * y ^ 11 := by
    have p1 : (x + y - 1) ^ 11 ≤ (y + 1) ^ 11 :=
      pow_le_pow_left₀ (by linarith only [hx, hy]) (by linarith only [hx_lt2]) 11
    have p2 : (x + y) ^ 10 ≤ (2 * y) ^ 10 :=
      pow_le_pow_left₀ (by linarith only [hx, hy]) (by linarith only [hxy]) 10
    have hprod_nn : 0 ≤ (x - 1) * (y ^ 2 - 1) :=
      mul_nonneg (by linarith only [hx]) (by nlinarith only [hy])
    have hprod_lt : ((x - 1) * (y ^ 2 - 1)) ^ 10 ≤ (1 : ℝ) := by
      simpa using pow_le_pow_left₀ hprod_nn (le_of_lt h2) 10
    have hy1_lt : y + 1 < 2 * y := by linarith only [hy]
    have h12 : (x + y - 1) ^ 11 * (y - 1) ^ 10 * (x - 1) ^ 13 * (x + y) ^ 10 ≤
        (y + 1) ^ 11 * (y - 1) ^ 10 * (x - 1) ^ 13 * (2 * y) ^ 10 := by
      gcongr
    have hre : (y + 1) ^ 11 * (y - 1) ^ 10 * (x - 1) ^ 13 * (2 * y) ^ 10 =
        ((2 : ℝ) ^ 10 * (y + 1)) * ((x - 1) * (y ^ 2 - 1)) ^ 10 * ((x - 1) ^ 3 * y ^ 10) := by
      rw [mul_pow, mul_pow]
      have hy2 : (y ^ 2 - 1) ^ 10 = (y + 1) ^ 10 * (y - 1) ^ 10 := by rw [← mul_pow]; congr 1; ring
      have hy11 : (y + 1) ^ 11 = (y + 1) * (y + 1) ^ 10 := by rw [pow_succ']
      have hx13 : (x - 1) ^ 13 = (x - 1) ^ 10 * (x - 1) ^ 3 := by rw [← pow_add]
      rw [hy2, hy11, hx13]
      generalize (y + 1) ^ 10 = A; generalize (y - 1) ^ 10 = B
      generalize (x - 1) ^ 10 = C; generalize (x - 1) ^ 3 = D
      generalize (2 : ℝ) ^ 10 = E; generalize y ^ 10 = F; ring
    have hle1 : ((2 : ℝ) ^ 10 * (y + 1)) * ((x - 1) * (y ^ 2 - 1)) ^ 10 * ((x - 1) ^ 3 * y ^ 10) ≤
        ((2 : ℝ) ^ 10 * (y + 1)) * 1 * ((x - 1) ^ 3 * y ^ 10) := by
      have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ 10 * (y + 1) := by positivity
      have hpos2 : (0 : ℝ) ≤ (x - 1) ^ 3 * y ^ 10 :=
        mul_nonneg (pow_nonneg (by linarith only [hx]) 3) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_lt hpos1) hpos2
    have hlt2 : ((2 : ℝ) ^ 10 * (y + 1)) * 1 * ((x - 1) ^ 3 * y ^ 10) <
        (2 : ℝ) ^ 11 * (x - 1) ^ 3 * y ^ 11 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 10 * (x - 1) ^ 3 * y ^ 10 :=
        mul_pos (mul_pos (by positivity) (pow_pos (by linarith only [hx]) 3)) (by positivity)
      have hmul := mul_lt_mul_of_pos_right hy1_lt hpos
      have h2_11 : (2 : ℝ) * (2 : ℝ) ^ 10 = (2 : ℝ) ^ 11 := by rw [← pow_succ']
      have hy_11 : y * y ^ 10 = y ^ 11 := by rw [← pow_succ']
      have hL : (y + 1) * ((2 : ℝ) ^ 10 * (x - 1) ^ 3 * y ^ 10) =
          ((2 : ℝ) ^ 10 * (y + 1)) * 1 * ((x - 1) ^ 3 * y ^ 10) := by
        generalize (2 : ℝ) ^ 10 = E; generalize (x - 1) ^ 3 = D; generalize y ^ 10 = F; ring
      have hR : (2 * y) * ((2 : ℝ) ^ 10 * (x - 1) ^ 3 * y ^ 10) =
          (2 : ℝ) ^ 11 * (x - 1) ^ 3 * y ^ 11 := by
        rw [← h2_11, ← hy_11]
        generalize (2 : ℝ) ^ 10 = E; generalize (x - 1) ^ 3 = D; generalize y ^ 10 = F; ring
      rw [hL, hR] at hmul; exact hmul
    exact lt_of_le_of_lt (le_trans h12 (hre ▸ hle1)) hlt2
  have hlt_y : x ^ 14 * y ^ 5 < (2 : ℝ) ^ 11 * (x - 1) ^ 3 := by
    have h1' := lt_of_le_of_lt hB hstep
    have hL : x ^ 14 * y ^ 16 = (x ^ 14 * y ^ 5) * y ^ 11 := by
      rw [show y ^ 16 = y ^ 5 * y ^ 11 by rw [← pow_add], mul_assoc]
    rw [hL] at h1'
    exact lt_of_mul_lt_mul_right h1' (by positivity : (0 : ℝ) ≤ y ^ 11)
  have hx16 : x ^ 16 < (2 : ℝ) ^ 11 * (x - 1) ^ 3 := by
    have h1' : x ^ 16 ≤ x ^ 19 := by
      have h3 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (le_of_lt hx)
      calc x ^ 16 = x ^ 16 * 1 := (mul_one _).symm
        _ ≤ x ^ 16 * x ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = x ^ 19 := by rw [← pow_add]
    have h2' : x ^ 19 ≤ x ^ 14 * y ^ 5 := by
      rw [show x ^ 19 = x ^ 14 * x ^ 5 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hx]) hxy 5) (by positivity)
    exact lt_of_le_of_lt (le_trans h1' h2') hlt_y
  have ham := amgm_16_3_13 (u := x - 1) (v := 1) (by linarith only [hx]) (by positivity)
  have hsum : (x - 1) + 1 = x := by ring
  rw [hsum, one_pow, mul_one] at ham
  have hmul : (2 : ℝ) ^ 11 * (x - 1) ^ 3 ≤ ((2 : ℝ) ^ 11 * (3 ^ 3 * 13 ^ 13 / 16 ^ 16 : ℝ)) * x ^ 16 := by
    have := mul_le_mul_of_nonneg_left ham (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 11)
    linarith only [this]
  have hnum : (2 : ℝ) ^ 11 * (3 ^ 3 * 13 ^ 13 / 16 ^ 16 : ℝ) < 1 := by
    have hnat : (2 : ℕ) ^ 11 * 3 ^ 3 * 13 ^ 13 < 16 ^ 16 := by decide
    have hr : (2 : ℝ) ^ 11 * 3 ^ 3 * 13 ^ 13 < (16 : ℝ) ^ 16 := by exact_mod_cast hnat
    have hdiv := (div_lt_one (by positivity : (0 : ℝ) < (16 : ℝ) ^ 16)).mpr hr
    have heq : (2 : ℝ) ^ 11 * (3 ^ 3 * 13 ^ 13 / 16 ^ 16 : ℝ) =
        (2 : ℝ) ^ 11 * 3 ^ 3 * 13 ^ 13 / (16 : ℝ) ^ 16 := by
      rw [← mul_div_assoc, ← mul_assoc]
    rwa [heq]
  have hlt : ((2 : ℝ) ^ 11 * (3 ^ 3 * 13 ^ 13 / 16 ^ 16 : ℝ)) * x ^ 16 < x ^ 16 := by
    simpa [one_mul] using mul_lt_mul_of_pos_right hnum (by positivity : (0 : ℝ) < x ^ 16)
  exact lt_irrefl _ (lt_trans (lt_of_lt_of_le hx16 hmul) hlt)

/-! #### Quadrant 3 (`0 < x < 1 < y`) Modular Kills (`3A_hi`, `3A_mid`, `3D`, `3C`, `3B`) -/

private lemma kill_Q3_3A_hi {x t u : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hx34 : (3 / 4 : ℝ) ≤ x)
    (ht0 : 0 < t) (ht_sq : t ^ 2 = x) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hu_sq : 1 - t < u ^ 2)
    (hBu : x ^ 14 * u ^ 15 ≤ (1 - (1 - x) * u) ^ 11 * ((1 - u) * (1 + x * u)) ^ 10 * (1 - x) ^ 13) :
    False := by
  have ht_lo : (433 / 500 : ℝ) ≤ t := by nlinarith only [ht_sq, ht0, hx34]
  have hfac1 : (1 - (1 - x) * u) ^ 11 ≤ 1 := by
    have h0 : (1 - (1 - x) * u) ^ 11 ≤ (1 : ℝ) ^ 11 :=
      pow_le_pow_left₀ (by nlinarith only [hx0, hx1, hu0, hu1]) (by nlinarith only [hx1, hu0]) 11
    simpa using h0
  have hfac2 : ((1 - u) * (1 + x * u)) ^ 10 ≤ x ^ 5 := by
    have hxu : 1 + x * u ≤ 1 + u := by nlinarith only [hx1, hu0]
    have h1 : (1 - u) * (1 + x * u) ≤ 1 - u ^ 2 := by nlinarith only [hxu, hu1]
    have h2' : 1 - u ^ 2 < t := by linarith only [hu_sq]
    have hnn : 0 ≤ (1 - u) * (1 + x * u) := mul_nonneg (by linarith only [hu1]) (by nlinarith only [hx0, hu0])
    have h3 : ((1 - u) * (1 + x * u)) ^ 10 ≤ t ^ 10 :=
      pow_le_pow_left₀ hnn (le_of_lt (lt_of_le_of_lt h1 h2')) 10
    have ht10 : t ^ 10 = x ^ 5 := by rw [← ht_sq, ← pow_mul]
    rwa [ht10] at h3
  have hx9 : x ^ 9 * u ^ 15 ≤ (1 - x) ^ 13 := by
    have hR : (1 - (1 - x) * u) ^ 11 * ((1 - u) * (1 + x * u)) ^ 10 * (1 - x) ^ 13 ≤
        1 * x ^ 5 * (1 - x) ^ 13 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
        (pow_nonneg (by linarith only [hx1]) 13)
    have hcomb := le_trans hBu hR
    rw [one_mul, show x ^ 14 * u ^ 15 = x ^ 5 * (x ^ 9 * u ^ 15) by
      rw [show x ^ 14 = x ^ 5 * x ^ 9 by rw [← pow_add], mul_assoc]] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < x ^ 5)
  have hsq : x ^ 18 * (1 - t) ^ 15 ≤ (1 - x) ^ 26 := by
    have hsq1 : (x ^ 9 * u ^ 15) ^ 2 ≤ ((1 - x) ^ 13) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx9 2
    have hL1 : (x ^ 9 * u ^ 15) ^ 2 = x ^ 18 * (u ^ 2) ^ 15 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have hR1 : ((1 - x) ^ 13) ^ 2 = (1 - x) ^ 26 := by rw [← pow_mul]
    rw [hL1, hR1] at hsq1
    have hp : (1 - t) ^ 15 ≤ (u ^ 2) ^ 15 :=
      pow_le_pow_left₀ (by linarith only [ht1]) (le_of_lt hu_sq) 15
    exact le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hsq1
  have ht36 : t ^ 36 ≤ (1 - t) ^ 11 * (1 + t) ^ 26 := by
    have h1x : 1 - x = (1 - t) * (1 + t) := by rw [← ht_sq]; ring
    have hfac : (1 - x) ^ 26 = (1 - t) ^ 15 * ((1 - t) ^ 11 * (1 + t) ^ 26) := by
      rw [h1x, mul_pow, show (1 - t) ^ 26 = (1 - t) ^ 15 * (1 - t) ^ 11 by rw [← pow_add], mul_assoc]
    have hx18 : x ^ 18 = t ^ 36 := by rw [← ht_sq, ← pow_mul]
    rw [hx18, hfac] at hsq
    rw [mul_comm (t ^ 36)] at hsq
    exact le_of_mul_le_mul_left hsq (pow_pos (by linarith only [ht1]) 15)
  have hdiv : (1 : ℝ) ≤ (1 - t) ^ 11 * ((1 + t) / t) ^ 26 * (1 / t) ^ 10 := by
    rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < t ^ 36)]
    have hR : (1 - t) ^ 11 * ((1 + t) / t) ^ 26 * (1 / t) ^ 10 * t ^ 36 =
        (1 - t) ^ 11 * (1 + t) ^ 26 := by
      rw [div_pow, div_pow, one_pow, show t ^ 36 = t ^ 26 * t ^ 10 by rw [← pow_add]]
      generalize (1 - t) ^ 11 = A; generalize (1 + t) ^ 26 = B
      generalize hT1 : t ^ 26 = T1; generalize hT2 : t ^ 10 = T2
      have hT1ne : T1 ≠ 0 := by rw [← hT1]; positivity
      have hT2ne : T2 ≠ 0 := by rw [← hT2]; positivity
      field_simp [hT1ne, hT2ne]
    rw [one_mul, hR]; exact ht36
  have hb1 : (1 - t) ^ 11 ≤ (67 / 500 : ℝ) ^ 11 :=
    pow_le_pow_left₀ (by linarith only [ht1]) (by linarith only [ht_lo]) 11
  have hb2 : ((1 + t) / t) ^ 26 ≤ (216 / 100 : ℝ) ^ 26 :=
    pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ ht0]; linarith only [ht_lo]) 26
  have hb3 : (1 / t) ^ 10 ≤ (116 / 100 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ ht0]; linarith only [ht_lo]) 10
  have hfin : (1 : ℝ) ≤ (67 / 500 : ℝ) ^ 11 * (216 / 100 : ℝ) ^ 26 * (116 / 100 : ℝ) ^ 10 :=
    le_trans hdiv (mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (by positivity)) hb3 (by positivity) (by positivity))
  have hnat : (67 : ℕ) ^ 11 * 216 ^ 26 * 116 ^ 10 < 500 ^ 11 * 100 ^ 36 := by decide
  have hr : (67 : ℝ) ^ 11 * 216 ^ 26 * 116 ^ 10 < (500 : ℝ) ^ 11 * 100 ^ 36 := by exact_mod_cast hnat
  have hlt : (67 / 500 : ℝ) ^ 11 * (216 / 100 : ℝ) ^ 26 * (116 / 100 : ℝ) ^ 10 < 1 := by
    rw [div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
      mul_assoc ((500 : ℝ) ^ 11), ← pow_add]
    exact (div_lt_one (by positivity : (0 : ℝ) < (500 : ℝ) ^ 11 * 100 ^ 36)).mpr hr
  exact not_lt_of_ge hfin hlt

private lemma kill_Q3_3A_mid_cell_nat {x w : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hw0 : 0 < w) (hw1 : w < 1)
    (hx_eq : x = (1 - w ^ 2) ^ 2) (homx_eq : 1 - x = w ^ 2 * (2 - w ^ 2))
    (hBw : x ^ 14 ≤ (1 - w * (1 - x) - w ^ 2 * x) ^ 10 * (1 - w * (1 - x)) ^ 11 *
      w ^ 11 * (2 - w ^ 2) ^ 13)
    (D an bn : ℕ)
    (haw : (an : ℝ) / D ≤ w) (hwb : w ≤ (bn : ℝ) / D)
    (hok : ok3A D an bn) : False := by
  rcases hok with ⟨hD, hab, hb5, hsub2, hsub1, hlt_nat⟩
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  set a : ℝ := (an : ℝ) / D
  set b : ℝ := (bn : ℝ) / D
  change a ≤ w at haw; change w ≤ b at hwb
  change a ≤ w at haw; change w ≤ b at hwb
  have ha0 : 0 ≤ a := by positivity
  have hb5_r : b ≤ 1 / 2 := by
    dsimp only [b]; rw [div_le_div_iff₀ hD_pos (by positivity)]
    exact_mod_cast (show bn * 2 ≤ 1 * D by omega)
  have han_le_D : an ≤ D := by omega
  have hbn_le_D : bn ≤ D := by omega
  have ha2_le : an ^ 2 ≤ 2 * D ^ 2 := le_trans (Nat.pow_le_pow_left han_le_D 2) (by omega)
  have hb2_le : bn ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hbn_le_D 2
  have homx : a ^ 2 * (2 - a ^ 2) ≤ 1 - x := by
    rw [homx_eq]
    have h1 : 0 ≤ w ^ 2 - a ^ 2 := by nlinarith only [ha0, haw]
    have h2 : 0 ≤ 2 - w ^ 2 - a ^ 2 := by nlinarith only [ha0, haw, hwb, hb5_r]
    nlinarith only [h1, h2]
  have hxlo : (1 - b ^ 2) ^ 2 ≤ x := by
    rw [hx_eq]
    have h1 : 1 - b ^ 2 ≤ 1 - w ^ 2 := by nlinarith only [ha0, haw, hwb]
    have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith only [ha0, haw, hwb, hb5_r]
    nlinarith only [h1, h2]
  have ha2_nn : 0 ≤ a ^ 2 * (2 - a ^ 2) :=
    mul_nonneg (sq_nonneg a) (by nlinarith only [ha0, haw, hwb, hb5_r])
  have hf1 : 1 - w * (1 - x) - w ^ 2 * x ≤
      1 - a * (a ^ 2 * (2 - a ^ 2)) - a ^ 2 * (1 - b ^ 2) ^ 2 := by
    have h1 : a * (a ^ 2 * (2 - a ^ 2)) ≤ w * (1 - x) :=
      mul_le_mul haw homx ha2_nn (le_of_lt hw0)
    have h2 : a ^ 2 * (1 - b ^ 2) ^ 2 ≤ w ^ 2 * x :=
      mul_le_mul (by nlinarith only [ha0, haw]) hxlo (sq_nonneg _) (sq_nonneg w)
    linarith only [h1, h2]
  have hf2 : 1 - w * (1 - x) ≤ 1 - a * (a ^ 2 * (2 - a ^ 2)) := by
    have h1 : a * (a ^ 2 * (2 - a ^ 2)) ≤ w * (1 - x) :=
      mul_le_mul haw homx ha2_nn (le_of_lt hw0)
    linarith only [h1]
  have hf3 : 2 - w ^ 2 ≤ 2 - a ^ 2 := by nlinarith only [ha0, haw]
  have hnn1 : 0 ≤ 1 - w * (1 - x) - w ^ 2 * x := by
    rw [show 1 - w * (1 - x) - w ^ 2 * x = (1 - w) * (1 + x * w) by ring]
    exact mul_nonneg (by linarith only [hw1]) (by nlinarith only [hx0, hw0])
  have hq1 := pow_le_pow_left₀ hnn1 hf1 10
  have hq2 := pow_le_pow_left₀ (by nlinarith only [hx0, hx1, hw0, hw1]) hf2 11
  have hq3 := pow_le_pow_left₀ (le_of_lt hw0) hwb 11
  have hq4 := pow_le_pow_left₀ (by nlinarith only [hw0, hw1]) hf3 13
  have hq5 := pow_le_pow_left₀ (sq_nonneg _) hxlo 14
  have hprod : (1 - w * (1 - x) - w ^ 2 * x) ^ 10 * (1 - w * (1 - x)) ^ 11 *
      w ^ 11 * (2 - w ^ 2) ^ 13 ≤
      (1 - a * (a ^ 2 * (2 - a ^ 2)) - a ^ 2 * (1 - b ^ 2) ^ 2) ^ 10 *
      (1 - a * (a ^ 2 * (2 - a ^ 2))) ^ 11 * b ^ 11 * (2 - a ^ 2) ^ 13 := by
    have h12 := mul_le_mul hq1 hq2 (pow_nonneg (by nlinarith only [hx0, hx1, hw0, hw1]) 11)
      (le_trans (pow_nonneg hnn1 10) hq1)
    have h123 := mul_le_mul h12 hq3 (by positivity)
      (le_trans (mul_nonneg (pow_nonneg hnn1 10) (pow_nonneg (by nlinarith only [hx0, hx1, hw0, hw1]) 11)) h12)
    exact mul_le_mul h123 hq4 (pow_nonneg (by nlinarith only [hw0, hw1]) 13)
      (le_trans (mul_nonneg (mul_nonneg (pow_nonneg hnn1 10) (pow_nonneg (by nlinarith only [hx0, hx1, hw0, hw1]) 11)) (by positivity)) h123)
  -- Cast the exact Nat certificate to ℝ and divide by D^152
  set N1 := D ^ 6 - an ^ 3 * D * (2 * D ^ 2 - an ^ 2) - an ^ 2 * (D ^ 2 - bn ^ 2) ^ 2
  set N2 := D ^ 5 - an ^ 3 * (2 * D ^ 2 - an ^ 2)
  set N4 := 2 * D ^ 2 - an ^ 2
  set N5 := (D ^ 2 - bn ^ 2) ^ 2
  have hN4 : (N4 : ℝ) = (2 - a ^ 2) * (D : ℝ) ^ 2 := by
    dsimp only [N4, a]; rw [Nat.cast_sub ha2_le]; push_cast; field_simp [hD_ne]
  have hN5 : (N5 : ℝ) = (1 - b ^ 2) ^ 2 * (D : ℝ) ^ 4 := by
    dsimp only [N5, b]; push_cast; rw [Nat.cast_sub hb2_le]; push_cast; field_simp [hD_ne]
  have hN2 : (N2 : ℝ) = (1 - a * (a ^ 2 * (2 - a ^ 2))) * (D : ℝ) ^ 5 := by
    dsimp only [N2, a]; rw [Nat.cast_sub hsub2]; push_cast; rw [Nat.cast_sub ha2_le]; push_cast
    field_simp [hD_ne]
  have hN1 : (N1 : ℝ) = (1 - a * (a ^ 2 * (2 - a ^ 2)) - a ^ 2 * (1 - b ^ 2) ^ 2) * (D : ℝ) ^ 6 := by
    have hsub1' : an ^ 3 * D * (2 * D ^ 2 - an ^ 2) + an ^ 2 * (D ^ 2 - bn ^ 2) ^ 2 ≤ D ^ 6 := hsub1
    have hsub1a : an ^ 3 * D * (2 * D ^ 2 - an ^ 2) ≤ D ^ 6 := by omega
    have hsub1b : an ^ 2 * (D ^ 2 - bn ^ 2) ^ 2 ≤ D ^ 6 - an ^ 3 * D * (2 * D ^ 2 - an ^ 2) := by omega
    dsimp only [N1, a, b]
    rw [Nat.cast_sub hsub1b, Nat.cast_sub hsub1a]; push_cast
    rw [Nat.cast_sub ha2_le, Nat.cast_sub hb2_le]; push_cast
    field_simp [hD_ne]
  have hlt_r : (N1 : ℝ) ^ 10 * (N2 : ℝ) ^ 11 * (bn : ℝ) ^ 11 * (N4 : ℝ) ^ 13 <
      (N5 : ℝ) ^ 14 * (D : ℝ) ^ 96 := by exact_mod_cast hlt_nat
  have hbn_eq : (bn : ℝ) = b * (D : ℝ) := by dsimp only [b]; field_simp [hD_ne]
  rw [hN1, hN2, hbn_eq, hN4, hN5] at hlt_r
  have hL_eq : ((1 - a * (a ^ 2 * (2 - a ^ 2)) - a ^ 2 * (1 - b ^ 2) ^ 2) * (D : ℝ) ^ 6) ^ 10 *
      ((1 - a * (a ^ 2 * (2 - a ^ 2))) * (D : ℝ) ^ 5) ^ 11 * (b * (D : ℝ)) ^ 11 *
      ((2 - a ^ 2) * (D : ℝ) ^ 2) ^ 13 =
      ((1 - a * (a ^ 2 * (2 - a ^ 2)) - a ^ 2 * (1 - b ^ 2) ^ 2) ^ 10 *
      (1 - a * (a ^ 2 * (2 - a ^ 2))) ^ 11 * b ^ 11 * (2 - a ^ 2) ^ 13) * (D : ℝ) ^ 152 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show (D : ℝ) ^ 152 = (D : ℝ) ^ 60 * (D : ℝ) ^ 55 * (D : ℝ) ^ 11 * (D : ℝ) ^ 26 by
      rw [← pow_add, ← pow_add, ← pow_add]]
    generalize (1 - a * (a ^ 2 * (2 - a ^ 2)) - a ^ 2 * (1 - b ^ 2) ^ 2) ^ 10 = P1
    generalize (1 - a * (a ^ 2 * (2 - a ^ 2))) ^ 11 = P2; generalize b ^ 11 = P3
    generalize (2 - a ^ 2) ^ 13 = P4
    generalize (D : ℝ) ^ 60 = D1; generalize (D : ℝ) ^ 55 = D2
    generalize (D : ℝ) ^ 11 = D3; generalize (D : ℝ) ^ 26 = D4; ring
  have hR_eq : ((1 - b ^ 2) ^ 2 * (D : ℝ) ^ 4) ^ 14 * (D : ℝ) ^ 96 =
      ((1 - b ^ 2) ^ 2) ^ 14 * (D : ℝ) ^ 152 := by
    rw [mul_pow, mul_assoc, ← pow_mul (D : ℝ), ← pow_add]
  rw [hL_eq, hR_eq] at hlt_r
  have hlt := lt_of_mul_lt_mul_right hlt_r (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 152)
  exact not_lt_of_ge (le_trans hq5 (le_trans hBw hprod)) hlt

private lemma kill_Q3_3A_mid {x t u : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx_gt : (5 / 8 : ℝ) < x) (hx34 : x < 3 / 4)
    (ht0 : 0 < t) (ht_sq : t ^ 2 = x) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hu_sq : 1 - t < u ^ 2)
    (hBu : x ^ 14 * u ^ 15 ≤ (1 - (1 - x) * u) ^ 11 * ((1 - u) * (1 + x * u)) ^ 10 * (1 - x) ^ 13) :
    False := by
  let w := Real.sqrt (1 - t)
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by linarith only [ht1])
  have hw_sq : w ^ 2 = 1 - t := Real.sq_sqrt (by linarith only [ht1])
  have ht_eq : t = 1 - w ^ 2 := by linarith only [hw_sq]
  have hx_eq : x = (1 - w ^ 2) ^ 2 := by rw [← ht_sq, ht_eq]
  have homx_eq : 1 - x = w ^ 2 * (2 - w ^ 2) := by rw [hx_eq]; ring
  have hw1 : w < 1 := by nlinarith only [hw0, hw_sq, ht0]
  have hw_lt_u : w < u := by nlinarith only [hw0, hu0, hw_sq, hu_sq]
  have hw_lo : ((3650 : ℕ) : ℝ) / (10000 : ℕ) ≤ w := by
    push_cast
    by_contra hlt; push Not at hlt
    have hw2 : w ^ 2 < (3650 / 10000 : ℝ) ^ 2 := by nlinarith only [hw0, hlt]
    have h1mw : 1 - (3650 / 10000 : ℝ) ^ 2 < 1 - w ^ 2 := by linarith only [hw2]
    have hsq' : (1 - (3650 / 10000 : ℝ) ^ 2) ^ 2 < (1 - w ^ 2) ^ 2 := by nlinarith only [h1mw]
    rw [← hx_eq] at hsq'
    have hnum : (3 / 4 : ℝ) < (1 - (3650 / 10000 : ℝ) ^ 2) ^ 2 := by norm_num
    linarith only [hx34, hsq', hnum]
  have hw_hi : w ≤ ((4577 : ℕ) : ℝ) / (10000 : ℕ) := by
    push_cast
    by_contra hgt'; push Not at hgt'
    have hw2 : (4577 / 10000 : ℝ) ^ 2 < w ^ 2 := by nlinarith only [hw0, hgt']
    have h1mw : 1 - w ^ 2 < 1 - (4577 / 10000 : ℝ) ^ 2 := by linarith only [hw2]
    have hnn : 0 ≤ 1 - w ^ 2 := by rw [← ht_eq]; exact le_of_lt ht0
    have hsq' : (1 - w ^ 2) ^ 2 < (1 - (4577 / 10000 : ℝ) ^ 2) ^ 2 := by nlinarith only [h1mw, hnn]
    rw [← hx_eq] at hsq'
    have hnum : (1 - (4577 / 10000 : ℝ) ^ 2) ^ 2 < 5 / 8 := by norm_num
    linarith only [hx_gt, hsq', hnum]
  have hBw : x ^ 14 ≤ (1 - w * (1 - x) - w ^ 2 * x) ^ 10 * (1 - w * (1 - x)) ^ 11 *
      w ^ 11 * (2 - w ^ 2) ^ 13 := by
    have hdivu : x ^ 14 ≤ ((1 - u) * (1 + x * u) / u) ^ 10 *
        ((1 - (1 - x) * u) / u) ^ 5 * (1 - (1 - x) * u) ^ 6 * (1 - x) ^ 13 := by
      rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < u ^ 15)]
      have hR : ((1 - u) * (1 + x * u) / u) ^ 10 * ((1 - (1 - x) * u) / u) ^ 5 *
          (1 - (1 - x) * u) ^ 6 * (1 - x) ^ 13 * u ^ 15 =
          (1 - (1 - x) * u) ^ 11 * ((1 - u) * (1 + x * u)) ^ 10 * (1 - x) ^ 13 := by
        rw [div_pow, div_pow, show u ^ 15 = u ^ 10 * u ^ 5 by rw [← pow_add],
          show (1 - (1 - x) * u) ^ 11 = (1 - (1 - x) * u) ^ 5 * (1 - (1 - x) * u) ^ 6 by rw [← pow_add]]
        generalize (1 - u) * (1 + x * u) = P1; generalize (1 - (1 - x) * u) ^ 5 = B1
        generalize (1 - (1 - x) * u) ^ 6 = B2; generalize (1 - x) ^ 13 = P3
        generalize hU10 : u ^ 10 = U10; generalize hU5 : u ^ 5 = U5
        have hU10ne : U10 ≠ 0 := by rw [← hU10]; positivity
        have hU5ne : U5 ≠ 0 := by rw [← hU5]; positivity
        field_simp [hU10ne, hU5ne]
      rw [hR]; exact hBu
    have hinv_le : 1 / u ≤ 1 / w := one_div_le_one_div_of_le hw0 (le_of_lt hw_lt_u)
    have hm1 : (1 - u) * (1 + x * u) / u ≤ (1 - w) * (1 + x * w) / w := by
      have e1 : (1 - u) * (1 + x * u) / u = 1 / u - (1 - x) - x * u := by field_simp [ne_of_gt hu0]; ring
      have e2 : (1 - w) * (1 + x * w) / w = 1 / w - (1 - x) - x * w := by field_simp [ne_of_gt hw0]; ring
      rw [e1, e2]; nlinarith only [hinv_le, hw_lt_u, hx0]
    have hm2 : (1 - (1 - x) * u) / u ≤ (1 - (1 - x) * w) / w := by
      have e1 : (1 - (1 - x) * u) / u = 1 / u - (1 - x) := by field_simp [ne_of_gt hu0]
      have e2 : (1 - (1 - x) * w) / w = 1 / w - (1 - x) := by field_simp [ne_of_gt hw0]
      rw [e1, e2]; linarith only [hinv_le]
    have hm3 : 1 - (1 - x) * u ≤ 1 - (1 - x) * w := by nlinarith only [hx1, hw_lt_u]
    have hnn_u1 : 0 ≤ (1 - u) * (1 + x * u) := mul_nonneg (by linarith only [hu1]) (by nlinarith only [hx0, hu0])
    have hnn_u2 : 0 ≤ 1 - (1 - x) * u := by nlinarith only [hx0, hx1, hu0, hu1]
    have hmono : ((1 - u) * (1 + x * u) / u) ^ 10 * ((1 - (1 - x) * u) / u) ^ 5 *
        (1 - (1 - x) * u) ^ 6 * (1 - x) ^ 13 ≤
        ((1 - w) * (1 + x * w) / w) ^ 10 * ((1 - (1 - x) * w) / w) ^ 5 *
        (1 - (1 - x) * w) ^ 6 * (1 - x) ^ 13 := by
      have p1 := pow_le_pow_left₀ (div_nonneg hnn_u1 (le_of_lt hu0)) hm1 10
      have p2 := pow_le_pow_left₀ (div_nonneg hnn_u2 (le_of_lt hu0)) hm2 5
      have p3 := pow_le_pow_left₀ hnn_u2 hm3 6
      have h12 := mul_le_mul p1 p2 (pow_nonneg (div_nonneg hnn_u2 (le_of_lt hu0)) 5) (by positivity)
      have h123 := mul_le_mul h12 p3 (by positivity) (mul_nonneg (by positivity) (le_trans (pow_nonneg (div_nonneg hnn_u2 (le_of_lt hu0)) 5) p2))
      exact mul_le_mul_of_nonneg_right h123 (pow_nonneg (by linarith only [hx1]) 13)
    have hsimp : ((1 - w) * (1 + x * w) / w) ^ 10 * ((1 - (1 - x) * w) / w) ^ 5 *
        (1 - (1 - x) * w) ^ 6 * (1 - x) ^ 13 =
        (1 - w * (1 - x) - w ^ 2 * x) ^ 10 * (1 - w * (1 - x)) ^ 11 *
        w ^ 11 * (2 - w ^ 2) ^ 13 := by
      have hf1 : (1 - w) * (1 + x * w) = 1 - w * (1 - x) - w ^ 2 * x := by ring
      have hf2 : 1 - (1 - x) * w = 1 - w * (1 - x) := by ring
      rw [hf1, hf2, div_pow, div_pow, homx_eq, mul_pow,
        show (w ^ 2) ^ 13 = w ^ 10 * w ^ 5 * w ^ 11 by rw [← pow_mul, ← pow_add, ← pow_add],
        show (1 - w * (w ^ 2 * (2 - w ^ 2))) ^ 11 =
          (1 - w * (w ^ 2 * (2 - w ^ 2))) ^ 5 * (1 - w * (w ^ 2 * (2 - w ^ 2))) ^ 6 by rw [← pow_add]]
      generalize (1 - w * (w ^ 2 * (2 - w ^ 2)) - w ^ 2 * x) ^ 10 = A
      generalize (1 - w * (w ^ 2 * (2 - w ^ 2))) ^ 5 = B1
      generalize (1 - w * (w ^ 2 * (2 - w ^ 2))) ^ 6 = B2
      generalize (2 - w ^ 2) ^ 13 = C; generalize w ^ 11 = W11
      generalize hW10 : w ^ 10 = W10; generalize hW5 : w ^ 5 = W5
      have hW10ne : W10 ≠ 0 := by rw [← hW10]; positivity
      have hW5ne : W5 ≠ 0 := by rw [← hW5]; positivity
      field_simp [hW10ne, hW5ne]
    exact le_trans hdivu (hsimp ▸ hmono)
  by_cases h0 : w ≤ ((3900 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 3650 3900 hw_lo h0 (by decide)
  by_cases h1 : w ≤ ((4100 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 3900 4100 (by linarith only [h0]) h1 (by decide)
  by_cases h2 : w ≤ ((4250 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4100 4250 (by linarith only [h1]) h2 (by decide)
  by_cases h3 : w ≤ ((4350 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4250 4350 (by linarith only [h2]) h3 (by decide)
  by_cases h4 : w ≤ ((4420 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4350 4420 (by linarith only [h3]) h4 (by decide)
  by_cases h5 : w ≤ ((4480 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4420 4480 (by linarith only [h4]) h5 (by decide)
  by_cases h6 : w ≤ ((4520 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4480 4520 (by linarith only [h5]) h6 (by decide)
  by_cases h7 : w ≤ ((4550 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4520 4550 (by linarith only [h6]) h7 (by decide)
  by_cases h8 : w ≤ ((4565 : ℕ) : ℝ) / (10000 : ℕ)
  · exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4550 4565 (by linarith only [h7]) h8 (by decide)
  exact kill_Q3_3A_mid_cell_nat hx0 hx1 hw0 hw1 hx_eq homx_eq hBw 10000 4565 4577 (by linarith only [h8]) hw_hi (by decide)

private lemma kill_Q3_3D {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy : 1 < y) (hy_gt : (17 / 5 : ℝ) < y)
    (h2 : (y ^ 2 - 1) ^ 2 < x * y ^ 4)
    (hB : x ^ 14 * y ^ 16 ≤ (x + y - 1) ^ 11 * (y - 1) ^ 10 * (1 - x) ^ 13 * (x + y) ^ 10) :
    False := by
  have hy_pos : 0 < y := by linarith only [hy]
  have h1mx : 1 - x < 2 / y ^ 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < y ^ 2)]
    have h1 : (1 - x) * y ^ 4 < 2 * y ^ 2 - 1 := by
      have ha : (y ^ 2 - 1) ^ 2 = y ^ 4 - 2 * y ^ 2 + 1 := by ring
      have hb : (1 - x) * y ^ 4 = y ^ 4 - x * y ^ 4 := by ring
      linarith only [h2, ha, hb]
    have h2' : (1 - x) * y ^ 2 * y ^ 2 < 2 * y ^ 2 := by
      have : (1 - x) * y ^ 2 * y ^ 2 = (1 - x) * y ^ 4 := by ring
      linarith only [h1, this]
    exact lt_of_mul_lt_mul_right h2' (by positivity : (0 : ℝ) ≤ y ^ 2)
  have hstep : (x + y - 1) ^ 11 * (y - 1) ^ 10 * (1 - x) ^ 13 * (x + y) ^ 10 <
      (2 : ℝ) ^ 13 * y ^ 5 := by
    have p1 : (x + y - 1) ^ 11 ≤ y ^ 11 :=
      pow_le_pow_left₀ (by linarith only [hx0, hy]) (by linarith only [hx1]) 11
    have p2 : ((y - 1) * (x + y)) ^ 10 ≤ (y ^ 2) ^ 10 :=
      pow_le_pow_left₀ (by nlinarith only [hx0, hy]) (by nlinarith only [hx1, hy]) 10
    have p3 : (1 - x) ^ 13 < (2 / y ^ 2) ^ 13 :=
      pow_lt_pow_left₀ h1mx (by linarith only [hx1]) (by decide : 13 ≠ 0)
    have hre : (x + y - 1) ^ 11 * (y - 1) ^ 10 * (1 - x) ^ 13 * (x + y) ^ 10 =
        ((x + y - 1) ^ 11 * ((y - 1) * (x + y)) ^ 10) * (1 - x) ^ 13 := by
      rw [mul_pow]; generalize (x + y - 1) ^ 11 = A; generalize (y - 1) ^ 10 = B
      generalize (1 - x) ^ 13 = C; generalize (x + y) ^ 10 = D; ring
    have h12 : (x + y - 1) ^ 11 * ((y - 1) * (x + y)) ^ 10 ≤ y ^ 11 * (y ^ 2) ^ 10 :=
      mul_le_mul p1 p2 (by positivity) (by positivity)
    have h123 : ((x + y - 1) ^ 11 * ((y - 1) * (x + y)) ^ 10) * (1 - x) ^ 13 <
        (y ^ 11 * (y ^ 2) ^ 10) * (2 / y ^ 2) ^ 13 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h12 (pow_nonneg (by linarith only [hx1]) 13))
        (mul_lt_mul_of_pos_left p3 (by positivity))
    have hfin : (y ^ 11 * (y ^ 2) ^ 10) * (2 / y ^ 2) ^ 13 = (2 : ℝ) ^ 13 * y ^ 5 := by
      rw [div_pow, ← pow_mul, ← pow_mul, ← pow_add, show y ^ 31 = y ^ 26 * y ^ 5 by rw [← pow_add]]
      generalize (2 : ℝ) ^ 13 = A; generalize y ^ 5 = B; generalize hY26 : y ^ 26 = Y
      have hYne : Y ≠ 0 := by rw [← hY26]; positivity
      field_simp [hYne]
    rw [hre, ← hfin]; exact h123
  have hxy11 : x ^ 14 * y ^ 11 < (2 : ℝ) ^ 13 := by
    have h1 := lt_of_le_of_lt hB hstep
    rw [show x ^ 14 * y ^ 16 = (x ^ 14 * y ^ 11) * y ^ 5 by
      rw [show y ^ 16 = y ^ 11 * y ^ 5 by rw [← pow_add], mul_assoc]] at h1
    exact lt_of_mul_lt_mul_right h1 (by positivity : (0 : ℝ) ≤ y ^ 5)
  have hx45 : (4 / 5 : ℝ) ≤ x := by
    have hy2 : (17 / 5 : ℝ) ^ 2 < y ^ 2 := by nlinarith only [hy_gt]
    have : 2 / y ^ 2 < 2 / (17 / 5 : ℝ) ^ 2 := div_lt_div_of_pos_left (by positivity) (by positivity) hy2
    have hnum : (2 : ℝ) / (17 / 5 : ℝ) ^ 2 < 1 / 5 := by norm_num
    linarith only [h1mx, this, hnum]
  have hlo : (4 / 5 : ℝ) ^ 14 * (17 / 5 : ℝ) ^ 11 ≤ x ^ 14 * y ^ 11 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hx45 14)
      (pow_le_pow_left₀ (by positivity) (le_of_lt hy_gt) 11) (by positivity) (by positivity)
  have hlt := lt_of_le_of_lt hlo hxy11
  have hnat : (2 : ℕ) ^ 13 * 5 ^ 25 < 4 ^ 14 * 17 ^ 11 := by decide
  have hr : (2 : ℝ) ^ 13 * 5 ^ 25 < (4 : ℝ) ^ 14 * 17 ^ 11 := by exact_mod_cast hnat
  have hge : (2 : ℝ) ^ 13 < (4 / 5 : ℝ) ^ 14 * (17 / 5 : ℝ) ^ 11 := by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ 25)).mpr hr
  exact not_lt_of_ge (le_of_lt hge) hlt

private lemma kill_Q3_3C_cell_nat {x t : ℝ} (hx1 : x < 1) (ht0 : 0 < t) (ht_sq : t ^ 2 = x)
    (hmain : (2 : ℝ) ≤ t * (t + 49 / 60) ^ 11 * (1 - t ^ 2) ^ 7 *
      ((7 + 5 * t ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4)
    (D an bn : ℕ)
    (hat : (an : ℝ) / D ≤ t) (htb : t ≤ (bn : ℝ) / D)
    (hok : ok3C D an bn) : False := by
  rcases hok with ⟨hD, han_le, hlt_nat⟩
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  set a : ℝ := (an : ℝ) / D
  set b : ℝ := (bn : ℝ) / D
  change a ≤ t at hat; change t ≤ b at htb
  change a ≤ t at hat; change t ≤ b at htb
  have ha0 : 0 ≤ a := by positivity
  have hq1 : (t + 49 / 60) ^ 11 ≤ (b + 49 / 60) ^ 11 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [htb]) 11
  have hq2 : (1 - t ^ 2) ^ 7 ≤ (1 - a ^ 2) ^ 7 :=
    pow_le_pow_left₀ (by linarith only [ht_sq, hx1]) (by nlinarith only [ha0, hat]) 7
  have hq3 : ((7 + 5 * t ^ 2) / 12) ^ 7 ≤ ((7 + 5 * b ^ 2) / 12) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith only [ha0, hat, htb]) 7
  have hprod : t * (t + 49 / 60) ^ 11 * (1 - t ^ 2) ^ 7 * ((7 + 5 * t ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4 ≤
      b * (b + 49 / 60) ^ 11 * (1 - a ^ 2) ^ 7 * ((7 + 5 * b ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4 := by
    have h12 := mul_le_mul htb hq1 (by positivity) (by linarith only [ht0, htb])
    have h123 := mul_le_mul h12 hq2 (pow_nonneg (by linarith only [ht_sq, hx1]) 7) (le_trans (by positivity) h12)
    have h1234 := mul_le_mul h123 hq3 (by positivity)
      (le_trans (mul_nonneg (by positivity) (pow_nonneg (by linarith only [ht_sq, hx1]) 7)) h123)
    exact mul_le_mul_of_nonneg_right h1234 (by positivity)
  have hlt_r : (bn : ℝ) * (60 * (bn : ℝ) + 49 * (D : ℝ)) ^ 11 *
      ((D ^ 2 - an ^ 2 : ℕ) : ℝ) ^ 7 * (7 * (D : ℝ) ^ 2 + 5 * (bn : ℝ) ^ 2) ^ 7 * (7 : ℝ) ^ 4 <
      2 * (60 : ℝ) ^ 11 * (12 : ℝ) ^ 7 * (5 : ℝ) ^ 4 * (D : ℝ) ^ 40 := by exact_mod_cast hlt_nat
  have ha2_le : an ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left han_le 2
  have h1 : (bn : ℝ) = b * (D : ℝ) := by dsimp only [b]; field_simp [hD_ne]
  have h2 : 60 * (bn : ℝ) + 49 * (D : ℝ) = (b + 49 / 60) * (60 * (D : ℝ)) := by
    dsimp only [b]; field_simp [hD_ne]
  have h3 : ((D ^ 2 - an ^ 2 : ℕ) : ℝ) = (1 - a ^ 2) * (D : ℝ) ^ 2 := by
    dsimp only [a]; rw [Nat.cast_sub ha2_le]; push_cast; field_simp [hD_ne]
  have h4 : 7 * (D : ℝ) ^ 2 + 5 * (bn : ℝ) ^ 2 = ((7 + 5 * b ^ 2) / 12) * (12 * (D : ℝ) ^ 2) := by
    dsimp only [b]; field_simp [hD_ne]
  have h5 : (7 : ℝ) ^ 4 = (7 / 5 : ℝ) ^ 4 * (5 : ℝ) ^ 4 := by rw [div_pow]; field_simp
  rw [h2, h3, h4, h1, h5] at hlt_r
  have hL_eq : (b * (D : ℝ)) * ((b + 49 / 60) * (60 * (D : ℝ))) ^ 11 *
      ((1 - a ^ 2) * (D : ℝ) ^ 2) ^ 7 * (((7 + 5 * b ^ 2) / 12) * (12 * (D : ℝ) ^ 2)) ^ 7 *
      ((7 / 5 : ℝ) ^ 4 * (5 : ℝ) ^ 4) =
      (b * (b + 49 / 60) ^ 11 * (1 - a ^ 2) ^ 7 * ((7 + 5 * b ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4) *
      ((60 : ℝ) ^ 11 * (12 : ℝ) ^ 7 * (5 : ℝ) ^ 4 * (D : ℝ) ^ 40) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
    rw [show (D : ℝ) ^ 40 = (D : ℝ) * (D : ℝ) ^ 11 * (D : ℝ) ^ 14 * (D : ℝ) ^ 14 by
      rw [← pow_succ', ← pow_add, ← pow_add]]
    generalize (b + 49 / 60) ^ 11 = P1; generalize (1 - a ^ 2) ^ 7 = P2
    generalize ((7 + 5 * b ^ 2) / 12) ^ 7 = P3; generalize (7 / 5 : ℝ) ^ 4 = P4
    generalize (60 : ℝ) ^ 11 = C1; generalize (12 : ℝ) ^ 7 = C2; generalize (5 : ℝ) ^ 4 = C3
    generalize (D : ℝ) ^ 11 = D1; generalize (D : ℝ) ^ 14 = D2; ring
  have hR_eq : 2 * (60 : ℝ) ^ 11 * (12 : ℝ) ^ 7 * (5 : ℝ) ^ 4 * (D : ℝ) ^ 40 =
      2 * ((60 : ℝ) ^ 11 * (12 : ℝ) ^ 7 * (5 : ℝ) ^ 4 * (D : ℝ) ^ 40) := by
    simp only [mul_assoc]
  rw [hL_eq, hR_eq] at hlt_r
  have hlt := lt_of_mul_lt_mul_right hlt_r
    (by positivity : (0 : ℝ) ≤ (60 : ℝ) ^ 11 * (12 : ℝ) ^ 7 * (5 : ℝ) ^ 4 * (D : ℝ) ^ 40)
  exact not_lt_of_ge (le_trans hmain hprod) hlt

private lemma kill_Q3_3C {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hx_le : x ≤ 5 / 8)
    (hy : 1 < y) (hy_lt : y < 7 / 5) (h2 : (y ^ 2 - 1) ^ 2 < x * y ^ 4)
    (hAyx : y ^ 12 * x ^ 9 ≤ (x + y - 1) ^ 11 * (1 - x) ^ 7 * (y - 1) ^ 8 * (x + y) ^ 7) :
    False := by
  have hy_pos : 0 < y := by linarith only [hy]
  let t := Real.sqrt x
  have ht0 : 0 < t := Real.sqrt_pos.mpr hx0
  have ht_sq : t ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
  have ht_hi : t ≤ ((87 : ℕ) : ℝ) / (100 : ℕ) := by
    push_cast; nlinarith only [ht0, ht_sq, hx_le]
  have hy2_lt : y ^ 2 - 1 < t * y ^ 2 := by
    have h1 : (y ^ 2 - 1) ^ 2 < (t * y ^ 2) ^ 2 := by
      have heq : (t * y ^ 2) ^ 2 = x * y ^ 4 := by rw [mul_pow, ht_sq, ← pow_mul]
      rwa [heq]
    have hy2p : 0 < y ^ 2 - 1 := by nlinarith only [hy]
    have hty2p : 0 < t * y ^ 2 := by positivity
    nlinarith only [h1, hy2p, hty2p]
  have hym1_le : y - 1 ≤ (49 / 60 : ℝ) * t := by
    have h1 : (y - 1) * (y + 1) < t * y ^ 2 := by nlinarith only [hy2_lt]
    have h2' : 60 * y ^ 2 ≤ 49 * (y + 1) := by nlinarith only [hy, hy_lt]
    have h3 : 60 * ((y - 1) * (y + 1)) < 49 * t * (y + 1) := by
      have h4 : 60 * (t * y ^ 2) ≤ 49 * t * (y + 1) := by
        have := mul_le_mul_of_nonneg_left h2' (le_of_lt ht0); linarith only [this]
      linarith only [h1, h4]
    have : 60 * (y - 1) < 49 * t :=
      lt_of_mul_lt_mul_right (by linarith only [h3] : 60 * (y - 1) * (y + 1) < 49 * t * (y + 1))
        (by linarith only [hy] : (0 : ℝ) ≤ y + 1)
    linarith only [this]
  have hym1_8 : (y - 1) ^ 8 ≤ x ^ 4 * y ^ 16 / (y + 1) ^ 8 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (y + 1) ^ 8)]
    have h1 : ((y - 1) * (y + 1)) ^ 2 < x * y ^ 4 := by
      rw [show (y - 1) * (y + 1) = y ^ 2 - 1 by ring]; exact h2
    have h4 := pow_le_pow_left₀ (by positivity) (le_of_lt h1) 4
    have hL : (((y - 1) * (y + 1)) ^ 2) ^ 4 = (y - 1) ^ 8 * (y + 1) ^ 8 := by rw [← pow_mul, mul_pow]
    have hR : (x * y ^ 4) ^ 4 = x ^ 4 * y ^ 16 := by rw [mul_pow, ← pow_mul]
    rwa [hL, hR] at h4
  have hxy_div : (x + y) / (y + 1) ≤ (7 + 5 * x) / 12 := by
    rw [div_le_div_iff₀ (by linarith only [hy]) (by positivity)]
    nlinarith only [hx1, hy_lt]
  have hmain : (2 : ℝ) ≤ t * (t + 49 / 60) ^ 11 * (1 - t ^ 2) ^ 7 *
      ((7 + 5 * t ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4 := by
    have h1 : (x + y - 1) ^ 11 ≤ (t * (t + 49 / 60)) ^ 11 := by
      have hle : x + y - 1 ≤ t * (t + 49 / 60) := by
        have : t * (t + 49 / 60) = x + (49 / 60) * t := by rw [← ht_sq]; ring
        linarith only [hym1_le, this]
      exact pow_le_pow_left₀ (by linarith only [hx0, hy]) hle 11
    have h2' : ((x + y) / (y + 1)) ^ 7 ≤ ((7 + 5 * t ^ 2) / 12) ^ 7 := by
      rw [ht_sq]; exact pow_le_pow_left₀ (by positivity) hxy_div 7
    have h3' : y ^ 4 ≤ (7 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hy_pos) (le_of_lt hy_lt) 4
    have hstep : y ^ 12 * x ^ 9 ≤
        (t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7 * (x ^ 4 * y ^ 16 / (y + 1) ^ 8) * (x + y) ^ 7 := by
      have h12 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul h1 hym1_8 (by positivity) (by positivity))
        (pow_nonneg (by linarith only [hx1] : (0 : ℝ) ≤ 1 - x) 7)) (by positivity : (0 : ℝ) ≤ (x + y) ^ 7)
      have hL : (x + y - 1) ^ 11 * (y - 1) ^ 8 * (1 - x) ^ 7 * (x + y) ^ 7 =
          (x + y - 1) ^ 11 * (1 - x) ^ 7 * (y - 1) ^ 8 * (x + y) ^ 7 := by
        generalize (x + y - 1) ^ 11 = A; generalize (y - 1) ^ 8 = B
        generalize (1 - x) ^ 7 = C; generalize (x + y) ^ 7 = D; ring
      have hR : (t * (t + 49 / 60)) ^ 11 * (x ^ 4 * y ^ 16 / (y + 1) ^ 8) * (1 - x) ^ 7 * (x + y) ^ 7 =
          (t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7 * (x ^ 4 * y ^ 16 / (y + 1) ^ 8) * (x + y) ^ 7 := by
        generalize (t * (t + 49 / 60)) ^ 11 = A; generalize (x ^ 4 * y ^ 16 / (y + 1) ^ 8) = B
        generalize (1 - x) ^ 7 = C; generalize (x + y) ^ 7 = D; ring
      rw [← hL] at hAyx; rw [← hR]; exact le_trans hAyx h12
    have hstep2 : (y + 1) * x ^ 5 ≤
        (t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7 * ((x + y) / (y + 1)) ^ 7 * y ^ 4 := by
      rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < x ^ 4 * y ^ 12 / (y + 1))]
      have hL : (y + 1) * x ^ 5 * (x ^ 4 * y ^ 12 / (y + 1)) = y ^ 12 * x ^ 9 := by
        have hy1ne : y + 1 ≠ 0 := by linarith only [hy]
        rw [show x ^ 9 = x ^ 5 * x ^ 4 by rw [← pow_add]]
        generalize x ^ 5 = X5; generalize x ^ 4 = X4; generalize y ^ 12 = Y12
        field_simp [hy1ne]
      have hR : (t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7 * ((x + y) / (y + 1)) ^ 7 * y ^ 4 *
          (x ^ 4 * y ^ 12 / (y + 1)) =
          (t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7 * (x ^ 4 * y ^ 16 / (y + 1) ^ 8) * (x + y) ^ 7 := by
        rw [div_pow, show y ^ 16 = y ^ 4 * y ^ 12 by rw [← pow_add],
          show (y + 1) ^ 8 = (y + 1) ^ 7 * (y + 1) by rw [pow_succ]]
        generalize (t * (t + 49 / 60)) ^ 11 = A; generalize (1 - x) ^ 7 = B
        generalize (x + y) ^ 7 = C; generalize x ^ 4 = D
        generalize y ^ 4 = Y4; generalize y ^ 12 = Y12
        generalize hP7 : (y + 1) ^ 7 = P7; generalize hP1 : (y + 1) = P1
        have hne1 : P7 ≠ 0 := by rw [← hP7]; positivity
        have hne2 : P1 ≠ 0 := by rw [← hP1]; linarith only [hy]
        field_simp [hne1, hne2]
      rw [hL, hR]; exact hstep
    have hstep3 : 2 * t ^ 10 ≤
        (t * (t + 49 / 60)) ^ 11 * (1 - t ^ 2) ^ 7 * ((7 + 5 * t ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4 := by
      have hlo : 2 * t ^ 10 ≤ (y + 1) * x ^ 5 := by
        rw [show t ^ 10 = x ^ 5 by rw [← ht_sq, ← pow_mul]]
        exact mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
      have hup : (t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7 * ((x + y) / (y + 1)) ^ 7 * y ^ 4 ≤
          (t * (t + 49 / 60)) ^ 11 * (1 - t ^ 2) ^ 7 * ((7 + 5 * t ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4 := by
        rw [ht_sq] at h2' ⊢
        have h12 := mul_le_mul h2' h3' (by positivity) (by positivity)
        have hpos : (0 : ℝ) ≤ (t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7 :=
          mul_nonneg (by positivity) (pow_nonneg (by linarith only [hx1]) 7)
        rw [mul_assoc ((t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7),
            mul_assoc ((t * (t + 49 / 60)) ^ 11 * (1 - x) ^ 7)]
        exact mul_le_mul_of_nonneg_left h12 hpos
      exact le_trans hlo (le_trans hstep2 hup)
    have hfac : (t * (t + 49 / 60)) ^ 11 = t ^ 10 * (t * (t + 49 / 60) ^ 11) := by
      rw [mul_pow, pow_succ']; generalize t ^ 10 = T10; generalize (t + 49 / 60) ^ 11 = A; ring
    rw [hfac] at hstep3
    have hstep4 : t ^ 10 * 2 ≤ t ^ 10 * (t * (t + 49 / 60) ^ 11 * (1 - t ^ 2) ^ 7 *
        ((7 + 5 * t ^ 2) / 12) ^ 7 * (7 / 5 : ℝ) ^ 4) := by
      rw [mul_comm (t ^ 10) 2]; simpa only [mul_assoc] using hstep3
    exact le_of_mul_le_mul_left hstep4 (by positivity : (0 : ℝ) < t ^ 10)
  by_cases h0 : t ≤ ((45 : ℕ) : ℝ) / (100 : ℕ)
  · exact kill_Q3_3C_cell_nat hx1 ht0 ht_sq hmain 100 0 45 (by simp; exact le_of_lt ht0) h0 (by decide)
  by_cases h1 : t ≤ ((54 : ℕ) : ℝ) / (100 : ℕ)
  · exact kill_Q3_3C_cell_nat hx1 ht0 ht_sq hmain 100 45 54 (by linarith only [h0]) h1 (by decide)
  by_cases h2 : t ≤ ((62 : ℕ) : ℝ) / (100 : ℕ)
  · exact kill_Q3_3C_cell_nat hx1 ht0 ht_sq hmain 100 54 62 (by linarith only [h1]) h2 (by decide)
  by_cases h3 : t ≤ ((70 : ℕ) : ℝ) / (100 : ℕ)
  · exact kill_Q3_3C_cell_nat hx1 ht0 ht_sq hmain 100 62 70 (by linarith only [h2]) h3 (by decide)
  by_cases h4 : t ≤ ((77 : ℕ) : ℝ) / (100 : ℕ)
  · exact kill_Q3_3C_cell_nat hx1 ht0 ht_sq hmain 100 70 77 (by linarith only [h3]) h4 (by decide)
  exact kill_Q3_3C_cell_nat hx1 ht0 ht_sq hmain 100 77 87 (by linarith only [h4]) ht_hi (by decide)

private lemma kill_Q3_twelve {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy : 1 < y)
    (h2 : (y ^ 2 - 1) ^ 2 < x * y ^ 4)
    (hout : ¬ ((1 / 20 : ℝ) ≤ x ∧ x ≤ 5 / 8 ∧ (7 / 5 : ℝ) ≤ y ∧ y ≤ 17 / 5))
    (hB : x ^ 14 * y ^ 16 ≤ |x + y - 1| ^ 11 * |y - 1| ^ 10 * |x - 1| ^ 13 * (x + y) ^ 10)
    (hAyx : y ^ 12 * x ^ 9 ≤ |y + x - 1| ^ 11 * |x - 1| ^ 7 * |y - 1| ^ 8 * (y + x) ^ 7) :
    False := by
  have hy_pos : 0 < y := by linarith only [hy]
  rw [abs_of_nonneg (by linarith only [hx0, hy] : 0 ≤ x + y - 1),
      abs_of_nonneg (by linarith only [hy] : 0 ≤ y - 1),
      show |x - 1| = 1 - x by rw [abs_of_neg (by linarith only [hx1])]; ring] at hB
  rw [show |y + x - 1| = x + y - 1 by rw [abs_of_nonneg (by linarith only [hx0, hy])]; ring,
      show |x - 1| = 1 - x by rw [abs_of_neg (by linarith only [hx1])]; ring,
      abs_of_nonneg (by linarith only [hy] : 0 ≤ y - 1),
      show y + x = x + y by ring] at hAyx
  by_cases hx_hi : (5 / 8 : ℝ) < x
  · let t := Real.sqrt x
    have ht0 : 0 < t := Real.sqrt_pos.mpr hx0
    have ht_sq : t ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
    have ht1 : t < 1 := by nlinarith only [ht0, ht_sq, hx1]
    let u := 1 / y
    have hu0 : 0 < u := by positivity
    have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one hy_pos]; exact hy
    have hu_sq : 1 - t < u ^ 2 := by
      have h1 : (1 - u ^ 2) ^ 2 < x := by
        have hmul : (1 - u ^ 2) ^ 2 * y ^ 4 = (y ^ 2 - 1) ^ 2 := by
          dsimp only [u]; field_simp [ne_of_gt hy_pos]
        have := mul_lt_mul_of_pos_right (lt_of_eq_of_lt hmul h2) (by positivity : (0 : ℝ) < 1 / y ^ 4)
        have hL : (1 - u ^ 2) ^ 2 * y ^ 4 * (1 / y ^ 4) = (1 - u ^ 2) ^ 2 := by field_simp [ne_of_gt hy_pos]
        have hR : x * y ^ 4 * (1 / y ^ 4) = x := by field_simp [ne_of_gt hy_pos]
        rw [hL, hR] at this; exact this
      have h1mu : 0 < 1 - u ^ 2 := by nlinarith only [hu0, hu1]
      have : 1 - u ^ 2 < t := by nlinarith only [h1, ht_sq, ht0, h1mu]
      linarith only [this]
    have hBu : x ^ 14 * u ^ 15 ≤ (1 - (1 - x) * u) ^ 11 * ((1 - u) * (1 + x * u)) ^ 10 * (1 - x) ^ 13 := by
      have hmul := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ u ^ 31)
      have hL : x ^ 14 * y ^ 16 * u ^ 31 = x ^ 14 * u ^ 15 := by
        have hyu : y * u = 1 := by dsimp only [u]; field_simp [ne_of_gt hy_pos]
        rw [show u ^ 31 = u ^ 16 * u ^ 15 by rw [← pow_add]]
        calc x ^ 14 * y ^ 16 * (u ^ 16 * u ^ 15) = x ^ 14 * (y * u) ^ 16 * u ^ 15 := by
              rw [mul_pow]; generalize x ^ 14 = A; generalize y ^ 16 = B
              generalize u ^ 16 = C; generalize u ^ 15 = D; ring
          _ = x ^ 14 * u ^ 15 := by rw [hyu, one_pow, mul_one]
      have hR : (x + y - 1) ^ 11 * (y - 1) ^ 10 * (1 - x) ^ 13 * (x + y) ^ 10 * u ^ 31 =
          (1 - (1 - x) * u) ^ 11 * ((1 - u) * (1 + x * u)) ^ 10 * (1 - x) ^ 13 := by
        have ha : (x + y - 1) * u = 1 - (1 - x) * u := by dsimp only [u]; field_simp [ne_of_gt hy_pos]; ring
        have hb : (y - 1) * u = 1 - u := by dsimp only [u]; field_simp [ne_of_gt hy_pos]
        have hc : (x + y) * u = 1 + x * u := by dsimp only [u]; field_simp [ne_of_gt hy_pos]; ring
        rw [show u ^ 31 = u ^ 11 * u ^ 10 * u ^ 10 by rw [← pow_add, ← pow_add], mul_pow]
        calc (x + y - 1) ^ 11 * (y - 1) ^ 10 * (1 - x) ^ 13 * (x + y) ^ 10 * (u ^ 11 * u ^ 10 * u ^ 10)
            = ((x + y - 1) * u) ^ 11 * ((y - 1) * u) ^ 10 * ((x + y) * u) ^ 10 * (1 - x) ^ 13 := by
              rw [mul_pow, mul_pow, mul_pow]
              generalize (x + y - 1) ^ 11 = A; generalize (y - 1) ^ 10 = B
              generalize (1 - x) ^ 13 = C; generalize (x + y) ^ 10 = D
              generalize u ^ 11 = U1; generalize u ^ 10 = U2; ring
          _ = (1 - (1 - x) * u) ^ 11 * (1 - u) ^ 10 * (1 + x * u) ^ 10 * (1 - x) ^ 13 := by rw [ha, hb, hc]
          _ = (1 - (1 - x) * u) ^ 11 * ((1 - u) ^ 10 * (1 + x * u) ^ 10) * (1 - x) ^ 13 := by
              generalize (1 - (1 - x) * u) ^ 11 = A; generalize (1 - u) ^ 10 = B
              generalize (1 + x * u) ^ 10 = C; generalize (1 - x) ^ 13 = D; ring
      rw [hL, hR] at hmul; exact hmul
    by_cases hx34 : (3 / 4 : ℝ) ≤ x
    · exact kill_Q3_3A_hi hx0 hx1 hx34 ht0 ht_sq ht1 hu0 hu1 hu_sq hBu
    · exact kill_Q3_3A_mid hx0 hx1 hx_hi (by linarith only [hx34]) ht0 ht_sq ht1 hu0 hu1 hu_sq hBu
  · push Not at hx_hi
    by_cases hy_hi : (17 / 5 : ℝ) < y
    · exact kill_Q3_3D hx0 hx1 hy hy_hi h2 hB
    · push Not at hy_hi
      by_cases hy_lo : y < 7 / 5
      · exact kill_Q3_3C hx0 hx1 hx_hi hy hy_lo h2 hAyx
      · push Not at hy_lo
        have hx_lt : x < 1 / 20 := by
          by_contra hge; push Not at hge; exact hout ⟨hge, hx_hi, hy_lo, hy_hi⟩
        have h1 : (y ^ 2 - 1) ^ 2 < ((1 / 4 : ℝ) * y ^ 2) ^ 2 := by
          have : ((1 / 4 : ℝ) * y ^ 2) ^ 2 = (1 / 16 : ℝ) * y ^ 4 := by ring
          rw [this]
          exact lt_trans h2 (mul_lt_mul_of_pos_right (by linarith only [hx_lt]) (by positivity))
        have hy2p : 0 < y ^ 2 - 1 := by nlinarith only [hy]
        have hq4p : 0 < (1 / 4 : ℝ) * y ^ 2 := by positivity
        have h2' : y ^ 2 - 1 < (1 / 4 : ℝ) * y ^ 2 := by nlinarith only [h1, hy2p, hq4p]
        have h3' : y ^ 2 < (7 / 5 : ℝ) ^ 2 := by linarith only [h2']
        nlinarith only [h3', hy_lo]

/-! #### Quadrant 2 (`0 < x ≤ y < 1`) Modular Kills (`2A`, `2B1`, `2B2`, `2B4`) -/

private lemma pow_11_7_anti {s₀ s : ℝ} (h1 : (1 / 2 : ℝ) ≤ s₀) (h2 : s₀ ≤ s) (h3 : s ≤ 1) :
    (1 - s) ^ 11 * s ^ 7 ≤ (1 - s₀) ^ 11 * s₀ ^ 7 := by
  have hprod : s * (1 - s) ≤ s₀ * (1 - s₀) := by nlinarith only [h1, h2, h3]
  have hp4 : (1 - s) ^ 4 ≤ (1 - s₀) ^ 4 :=
    pow_le_pow_left₀ (by linarith only [h3]) (by linarith only [h2]) 4
  have hp7 : (s * (1 - s)) ^ 7 ≤ (s₀ * (1 - s₀)) ^ 7 :=
    pow_le_pow_left₀ (by nlinarith only [h1, h2, h3]) hprod 7
  calc (1 - s) ^ 11 * s ^ 7 = (1 - s) ^ 4 * (s * (1 - s)) ^ 7 := by
        rw [mul_pow, show (1 - s) ^ 11 = (1 - s) ^ 4 * (1 - s) ^ 7 by rw [← pow_add]]
        generalize (1 - s) ^ 4 = A; generalize (1 - s) ^ 7 = B; generalize s ^ 7 = C; ring
    _ ≤ (1 - s₀) ^ 4 * (s₀ * (1 - s₀)) ^ 7 :=
        mul_le_mul hp4 hp7 (pow_nonneg (by nlinarith only [h1, h2, h3]) 7) (by positivity)
    _ = (1 - s₀) ^ 11 * s₀ ^ 7 := by
        rw [mul_pow, show (1 - s₀) ^ 11 = (1 - s₀) ^ 4 * (1 - s₀) ^ 7 by rw [← pow_add]]
        generalize (1 - s₀) ^ 4 = A; generalize (1 - s₀) ^ 7 = B; generalize s₀ ^ 7 = C; ring

private lemma kill_Q2_2A {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hx1 : x < 1) (hy1 : y < 1)
    (hsum_gt : 1 < x + y)
    (hAyx : y ^ 12 * x ^ 9 ≤ (x + y - 1) ^ 11 * (1 - x) ^ 7 * (1 - y) ^ 8 * (x + y) ^ 7) :
    False := by
  have h1 : ((x + y - 1) * (1 - y)) ^ 5 ≤ (x / 2) ^ 10 := by
    have ha := amgm_2 (x + y - 1) (1 - y)
    rw [show ((x + y - 1) + (1 - y)) / 2 = x / 2 by ring] at ha
    have h5 := pow_le_pow_left₀ (by nlinarith only [hsum_gt, hy1]) ha 5
    rwa [← pow_mul] at h5
  have h2 : ((x + y - 1) * (1 - x)) ^ 6 ≤ (y / 2) ^ 12 := by
    have ha := amgm_2 (x + y - 1) (1 - x)
    rw [show ((x + y - 1) + (1 - x)) / 2 = y / 2 by ring] at ha
    have h6 := pow_le_pow_left₀ (by nlinarith only [hsum_gt, hx1]) ha 6
    rwa [← pow_mul] at h6
  have h3 : (1 - x) * (1 - y) ^ 3 * (x + y) ^ 7 ≤ 1 * 1 * 2 ^ 7 := by
    have p1 : 1 - x ≤ 1 := by linarith only [hx0]
    have p2 : (1 - y) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by linarith only [hy1] : (0 : ℝ) ≤ 1 - y) (by linarith only [hy0] : 1 - y ≤ 1) 3
    have p3 : (x + y) ^ 7 ≤ (2 : ℝ) ^ 7 :=
      pow_le_pow_left₀ (by linarith only [hx0, hy0]) (by linarith only [hx1, hy1]) 7
    exact mul_le_mul (mul_le_mul p1 p2 (pow_nonneg (by linarith only [hy1]) 3) (by positivity)) p3 (by positivity) (by positivity)
  have hR : (x + y - 1) ^ 11 * (1 - x) ^ 7 * (1 - y) ^ 8 * (x + y) ^ 7 ≤
      (1 / 2 ^ 15 : ℝ) * (y ^ 12 * x ^ 10) := by
    have hre : (x + y - 1) ^ 11 * (1 - x) ^ 7 * (1 - y) ^ 8 * (x + y) ^ 7 =
        ((x + y - 1) * (1 - y)) ^ 5 * ((x + y - 1) * (1 - x)) ^ 6 *
        ((1 - x) * (1 - y) ^ 3 * (x + y) ^ 7) := by
      rw [mul_pow, mul_pow,
        show (x + y - 1) ^ 11 = (x + y - 1) ^ 5 * (x + y - 1) ^ 6 by rw [← pow_add],
        show (1 - x) ^ 7 = (1 - x) ^ 6 * (1 - x) by rw [pow_succ],
        show (1 - y) ^ 8 = (1 - y) ^ 5 * (1 - y) ^ 3 by rw [← pow_add]]
      generalize (x + y - 1) ^ 5 = A1; generalize (x + y - 1) ^ 6 = A2
      generalize (1 - x) ^ 6 = B1; generalize (1 - x) = B2
      generalize (1 - y) ^ 5 = C1; generalize (1 - y) ^ 3 = C2
      generalize (x + y) ^ 7 = D; ring
    have h123 := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
    have hsimp : (x / 2) ^ 10 * (y / 2) ^ 12 * (1 * 1 * 2 ^ 7) =
        (1 / 2 ^ 15 : ℝ) * (y ^ 12 * x ^ 10) := by
      rw [div_pow, div_pow]; generalize x ^ 10 = X10; generalize y ^ 12 = Y12; norm_num; ring
    rw [hre, ← hsimp]; exact h123
  have hx10 : x ^ 10 ≤ x ^ 9 := by
    calc x ^ 10 = x ^ 9 * x := by rw [pow_succ]
      _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hx1) (by positivity)
      _ = x ^ 9 := mul_one _
  have hfin : y ^ 12 * x ^ 9 ≤ (1 / 2 ^ 15 : ℝ) * (y ^ 12 * x ^ 9) :=
    le_trans (le_trans hAyx hR) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx10 (by positivity)) (by positivity))
  have hlt : (1 / 2 ^ 15 : ℝ) * (y ^ 12 * x ^ 9) < y ^ 12 * x ^ 9 := by
    simpa [one_mul] using mul_lt_mul_of_pos_right (by norm_num : (1 / 2 ^ 15 : ℝ) < 1)
      (by positivity : (0 : ℝ) < y ^ 12 * x ^ 9)
  exact lt_irrefl _ (lt_of_le_of_lt hfin hlt)

private lemma kill_Q2_2B_box_nat {x y s : ℝ} (hx1 : x < 1) (hy1 : y < 1) (hs_lt : s < 1)
    (hAyx' : y ^ 12 * x ^ 9 ≤ (1 - s) ^ 11 * s ^ 7 * (1 - x) ^ 7 * (1 - y) ^ 8)
    (D yn xn sn : ℕ)
    (hs_lo : (sn : ℝ) / D ≤ s) (hy_lo : (yn : ℝ) / D ≤ y) (hx_lo : (xn : ℝ) / D ≤ x)
    (hok : okBox D yn xn sn) : False := by
  rcases hok with ⟨hD, hyn0, hxn0, hsn5, hsnD, hxnD, hynD, hlt_nat⟩
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  set ylo : ℝ := (yn : ℝ) / D
  set xlo : ℝ := (xn : ℝ) / D
  set slo : ℝ := (sn : ℝ) / D
  change slo ≤ s at hs_lo; change ylo ≤ y at hy_lo; change xlo ≤ x at hx_lo
  have hs5 : (1 / 2 : ℝ) ≤ slo := by
    dsimp only [slo]; rw [div_le_div_iff₀ (by positivity) hD_pos]
    exact_mod_cast (show 1 * D ≤ sn * 2 by omega)
  have hyl0 : 0 < ylo := div_pos (Nat.cast_pos.mpr hyn0) hD_pos
  have hxl0 : 0 < xlo := div_pos (Nat.cast_pos.mpr hxn0) hD_pos
  have hs_b := pow_11_7_anti hs5 hs_lo (le_of_lt hs_lt)
  have h3 : (1 - x) ^ 7 ≤ (1 - xlo) ^ 7 :=
    pow_le_pow_left₀ (by linarith only [hx1]) (by linarith only [hx_lo]) 7
  have h4 : (1 - y) ^ 8 ≤ (1 - ylo) ^ 8 :=
    pow_le_pow_left₀ (by linarith only [hy1]) (by linarith only [hy_lo]) 8
  have hnn12 : 0 ≤ (1 - s) ^ 11 * s ^ 7 :=
    mul_nonneg (pow_nonneg (by linarith only [hs_lt]) 11) (pow_nonneg (by linarith only [hs5, hs_lo]) 7)
  have hR : (1 - s) ^ 11 * s ^ 7 * (1 - x) ^ 7 * (1 - y) ^ 8 ≤
      (1 - slo) ^ 11 * slo ^ 7 * (1 - xlo) ^ 7 * (1 - ylo) ^ 8 := by
    have h123 := mul_le_mul hs_b h3 (pow_nonneg (by linarith only [hx1]) 7) (le_trans hnn12 hs_b)
    exact mul_le_mul h123 h4 (pow_nonneg (by linarith only [hy1]) 8)
      (le_trans (mul_nonneg hnn12 (pow_nonneg (by linarith only [hx1]) 7)) h123)
  have hL : ylo ^ 12 * xlo ^ 9 ≤ y ^ 12 * x ^ 9 :=
    mul_le_mul (pow_le_pow_left₀ (le_of_lt hyl0) hy_lo 12)
      (pow_le_pow_left₀ (le_of_lt hxl0) hx_lo 9) (by positivity) (by positivity)
  have hlt_r : ((D - sn : ℕ) : ℝ) ^ 11 * (sn : ℝ) ^ 7 * ((D - xn : ℕ) : ℝ) ^ 7 *
      ((D - yn : ℕ) : ℝ) ^ 8 < (yn : ℝ) ^ 12 * (xn : ℝ) ^ 9 * (D : ℝ) ^ 12 := by
    exact_mod_cast hlt_nat
  have e1 : ((D - sn : ℕ) : ℝ) = (1 - slo) * (D : ℝ) := by
    dsimp only [slo]; rw [Nat.cast_sub hsnD]; field_simp [hD_ne]
  have e2 : (sn : ℝ) = slo * (D : ℝ) := by dsimp only [slo]; field_simp [hD_ne]
  have e3 : ((D - xn : ℕ) : ℝ) = (1 - xlo) * (D : ℝ) := by
    dsimp only [xlo]; rw [Nat.cast_sub hxnD]; field_simp [hD_ne]
  have e4 : ((D - yn : ℕ) : ℝ) = (1 - ylo) * (D : ℝ) := by
    dsimp only [ylo]; rw [Nat.cast_sub hynD]; field_simp [hD_ne]
  have e5 : (yn : ℝ) = ylo * (D : ℝ) := by dsimp only [ylo]; field_simp [hD_ne]
  have e6 : (xn : ℝ) = xlo * (D : ℝ) := by dsimp only [xlo]; field_simp [hD_ne]
  rw [e1, e2, e3, e4, e5, e6] at hlt_r
  have hL_eq : ((1 - slo) * (D : ℝ)) ^ 11 * (slo * (D : ℝ)) ^ 7 *
      ((1 - xlo) * (D : ℝ)) ^ 7 * ((1 - ylo) * (D : ℝ)) ^ 8 =
      ((1 - slo) ^ 11 * slo ^ 7 * (1 - xlo) ^ 7 * (1 - ylo) ^ 8) * (D : ℝ) ^ 33 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    rw [show (D : ℝ) ^ 33 = (D : ℝ) ^ 11 * (D : ℝ) ^ 7 * (D : ℝ) ^ 7 * (D : ℝ) ^ 8 by
      rw [← pow_add, ← pow_add, ← pow_add]]
    generalize (1 - slo) ^ 11 = P1; generalize slo ^ 7 = P2
    generalize (1 - xlo) ^ 7 = P3; generalize (1 - ylo) ^ 8 = P4
    generalize (D : ℝ) ^ 11 = D1; generalize (D : ℝ) ^ 7 = D2; generalize (D : ℝ) ^ 8 = D3; ring
  have hR_eq : (ylo * (D : ℝ)) ^ 12 * (xlo * (D : ℝ)) ^ 9 * (D : ℝ) ^ 12 =
      (ylo ^ 12 * xlo ^ 9) * (D : ℝ) ^ 33 := by
    rw [mul_pow, mul_pow]
    rw [show (D : ℝ) ^ 33 = (D : ℝ) ^ 12 * (D : ℝ) ^ 9 * (D : ℝ) ^ 12 by
      rw [← pow_add, ← pow_add]]
    generalize ylo ^ 12 = Y1; generalize xlo ^ 9 = X1
    generalize (D : ℝ) ^ 12 = D1; generalize (D : ℝ) ^ 9 = D2; ring
  rw [hL_eq, hR_eq] at hlt_r
  have hlt := lt_of_mul_lt_mul_right hlt_r (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 33)
  exact not_lt_of_ge (le_trans hL (le_trans hAyx' hR)) hlt

private lemma kill_Q2_2B1_cell_nat {v : ℝ} (hv0 : 0 < v)
    (hmain : (1 - v ^ 2) ^ 24 ≤ v ^ 11 * (2 - v - v ^ 2) ^ 11 * (2 - v ^ 2) ^ 8 *
      (1 - v ^ 3) ^ 7 * ((1 - v ^ 2) ^ 2 + v ^ 3) ^ 7)
    (D an bn : ℕ)
    (hav : (an : ℝ) / D ≤ v) (hvb : v ≤ (bn : ℝ) / D)
    (hok : ok2B1 D an bn) : False := by
  rcases hok with ⟨hD, hab, hb4, hsub1, hlt_nat⟩
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  set a : ℝ := (an : ℝ) / D
  set b : ℝ := (bn : ℝ) / D
  change a ≤ v at hav; change v ≤ b at hvb
  have ha0 : 0 ≤ a := by positivity
  have hb4_r : b ≤ 4 / 10 := by
    dsimp only [b]; rw [div_le_div_iff₀ hD_pos (by positivity)]
    exact_mod_cast (show bn * 10 ≤ 4 * D by omega)
  have han_le_D : an ≤ D := by omega
  have hbn_le_D : bn ≤ D := by omega
  have ha2_le_D2 : an ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left han_le_D 2
  have ha2_le_2D2 : an ^ 2 ≤ 2 * D ^ 2 := by omega
  have ha3_le_D3 : an ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left han_le_D 3
  have hb2_le_D2 : bn ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hbn_le_D 2
  have hg1 : 2 - v - v ^ 2 ≤ 2 - a - a ^ 2 := by nlinarith only [ha0, hav]
  have hg2 : 2 - v ^ 2 ≤ 2 - a ^ 2 := by nlinarith only [ha0, hav]
  have hg3 : 1 - v ^ 3 ≤ 1 - a ^ 3 := by
    have : a ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ ha0 hav 3
    linarith only [this]
  have hg4 : (1 - v ^ 2) ^ 2 + v ^ 3 ≤ (1 - a ^ 2) ^ 2 + a ^ 3 := by
    have hfac : ((1 - a ^ 2) ^ 2 + a ^ 3) - ((1 - v ^ 2) ^ 2 + v ^ 3) =
        (v - a) * ((v + a) * (2 - v ^ 2 - a ^ 2) - (v ^ 2 + v * a + a ^ 2)) := by ring
    have hA : (168 / 100 : ℝ) ≤ 2 - v ^ 2 - a ^ 2 := by nlinarith only [ha0, hav, hvb, hb4_r]
    have hB : v ^ 2 + v * a + a ^ 2 ≤ (8 / 10 : ℝ) * (v + a) := by nlinarith only [ha0, hav, hvb, hb4_r]
    have h2 : v ^ 2 + v * a + a ^ 2 ≤ (v + a) * (2 - v ^ 2 - a ^ 2) := by
      have hva : 0 ≤ v + a := by linarith only [ha0, hav]
      nlinarith only [hva, hA, hB]
    have hnn : 0 ≤ (v - a) * ((v + a) * (2 - v ^ 2 - a ^ 2) - (v ^ 2 + v * a + a ^ 2)) :=
      mul_nonneg (by linarith only [hav]) (by linarith only [h2])
    linarith only [hfac, hnn]
  have hg5 : 1 - b ^ 2 ≤ 1 - v ^ 2 := by nlinarith only [ha0, hav, hvb]
  have hv_nn1 : 0 ≤ 2 - v - v ^ 2 := by nlinarith only [hv0, hvb, hb4_r]
  have hv_nn2 : 0 ≤ 2 - v ^ 2 := by nlinarith only [hv0, hvb, hb4_r]
  have hv_nn3 : 0 ≤ 1 - v ^ 3 := by
    have hv2 : v ^ 2 ≤ 1 := by nlinarith only [hv0, hvb, hb4_r]
    nlinarith only [hv0, hvb, hb4_r, hv2]
  have hq1 := pow_le_pow_left₀ (le_of_lt hv0) hvb 11
  have hq2 := pow_le_pow_left₀ hv_nn1 hg1 11
  have hq3 := pow_le_pow_left₀ hv_nn2 hg2 8
  have hq4 := pow_le_pow_left₀ hv_nn3 hg3 7
  have hq5 := pow_le_pow_left₀ (by positivity) hg4 7
  have hq6 := pow_le_pow_left₀ (by nlinarith only [ha0, hav, hvb, hb4_r]) hg5 24
  have hprod : v ^ 11 * (2 - v - v ^ 2) ^ 11 * (2 - v ^ 2) ^ 8 *
      (1 - v ^ 3) ^ 7 * ((1 - v ^ 2) ^ 2 + v ^ 3) ^ 7 ≤
      b ^ 11 * (2 - a - a ^ 2) ^ 11 * (2 - a ^ 2) ^ 8 *
      (1 - a ^ 3) ^ 7 * ((1 - a ^ 2) ^ 2 + a ^ 3) ^ 7 := by
    have h12 := mul_le_mul hq1 hq2 (pow_nonneg hv_nn1 11) (le_trans (by positivity) hq1)
    have hn12 : 0 ≤ v ^ 11 * (2 - v - v ^ 2) ^ 11 := mul_nonneg (by positivity) (pow_nonneg hv_nn1 11)
    have h123 := mul_le_mul h12 hq3 (pow_nonneg hv_nn2 8) (le_trans hn12 h12)
    have hn123 : 0 ≤ v ^ 11 * (2 - v - v ^ 2) ^ 11 * (2 - v ^ 2) ^ 8 := mul_nonneg hn12 (pow_nonneg hv_nn2 8)
    have h1234 := mul_le_mul h123 hq4 (pow_nonneg hv_nn3 7) (le_trans hn123 h123)
    have hn1234 : 0 ≤ v ^ 11 * (2 - v - v ^ 2) ^ 11 * (2 - v ^ 2) ^ 8 * (1 - v ^ 3) ^ 7 :=
      mul_nonneg hn123 (pow_nonneg hv_nn3 7)
    exact mul_le_mul h1234 hq5 (by positivity) (le_trans hn1234 h1234)
  set N2 := 2 * D ^ 2 - an * D - an ^ 2
  set N3 := 2 * D ^ 2 - an ^ 2
  set N4 := D ^ 3 - an ^ 3
  set N5 := (D ^ 2 - an ^ 2) ^ 2 + an ^ 3 * D
  set N6 := D ^ 2 - bn ^ 2
  have hbn_eq : (bn : ℝ) = b * (D : ℝ) := by dsimp only [b]; field_simp [hD_ne]
  have hN2 : (N2 : ℝ) = (2 - a - a ^ 2) * (D : ℝ) ^ 2 := by
    have hs1a : an * D ≤ 2 * D ^ 2 := by omega
    have hs1b : an ^ 2 ≤ 2 * D ^ 2 - an * D := by omega
    dsimp only [N2, a]; rw [Nat.cast_sub hs1b, Nat.cast_sub hs1a]; push_cast; field_simp [hD_ne]
  have hN3 : (N3 : ℝ) = (2 - a ^ 2) * (D : ℝ) ^ 2 := by
    dsimp only [N3, a]; rw [Nat.cast_sub ha2_le_2D2]; push_cast; field_simp [hD_ne]
  have hN4 : (N4 : ℝ) = (1 - a ^ 3) * (D : ℝ) ^ 3 := by
    dsimp only [N4, a]; rw [Nat.cast_sub ha3_le_D3]; push_cast; field_simp [hD_ne]
  have hN5 : (N5 : ℝ) = ((1 - a ^ 2) ^ 2 + a ^ 3) * (D : ℝ) ^ 4 := by
    dsimp only [N5, a]; push_cast; rw [Nat.cast_sub ha2_le_D2]; push_cast; field_simp [hD_ne]
  have hN6 : (N6 : ℝ) = (1 - b ^ 2) * (D : ℝ) ^ 2 := by
    dsimp only [N6, b]; rw [Nat.cast_sub hb2_le_D2]; push_cast; field_simp [hD_ne]
  have hlt_r : (bn : ℝ) ^ 11 * (N2 : ℝ) ^ 11 * (N3 : ℝ) ^ 8 * (N4 : ℝ) ^ 7 * (N5 : ℝ) ^ 7 <
      (N6 : ℝ) ^ 24 * (D : ℝ) ^ 50 := by exact_mod_cast hlt_nat
  rw [hbn_eq, hN2, hN3, hN4, hN5, hN6] at hlt_r
  have hL_eq : (b * (D : ℝ)) ^ 11 * ((2 - a - a ^ 2) * (D : ℝ) ^ 2) ^ 11 *
      ((2 - a ^ 2) * (D : ℝ) ^ 2) ^ 8 * ((1 - a ^ 3) * (D : ℝ) ^ 3) ^ 7 *
      (((1 - a ^ 2) ^ 2 + a ^ 3) * (D : ℝ) ^ 4) ^ 7 =
      (b ^ 11 * (2 - a - a ^ 2) ^ 11 * (2 - a ^ 2) ^ 8 * (1 - a ^ 3) ^ 7 *
      ((1 - a ^ 2) ^ 2 + a ^ 3) ^ 7) * (D : ℝ) ^ 98 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show (D : ℝ) ^ 98 = (D : ℝ) ^ 11 * (D : ℝ) ^ 22 * (D : ℝ) ^ 16 * (D : ℝ) ^ 21 * (D : ℝ) ^ 28 by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]]
    generalize b ^ 11 = P1; generalize (2 - a - a ^ 2) ^ 11 = P2; generalize (2 - a ^ 2) ^ 8 = P3
    generalize (1 - a ^ 3) ^ 7 = P4; generalize ((1 - a ^ 2) ^ 2 + a ^ 3) ^ 7 = P5
    generalize (D : ℝ) ^ 11 = D1; generalize (D : ℝ) ^ 22 = D2; generalize (D : ℝ) ^ 16 = D3
    generalize (D : ℝ) ^ 21 = D4; generalize (D : ℝ) ^ 28 = D5; ring
  have hR_eq : ((1 - b ^ 2) * (D : ℝ) ^ 2) ^ 24 * (D : ℝ) ^ 50 = (1 - b ^ 2) ^ 24 * (D : ℝ) ^ 98 := by
    rw [mul_pow, mul_assoc, ← pow_mul (D : ℝ), ← pow_add]
  rw [hL_eq, hR_eq] at hlt_r
  have hlt := lt_of_mul_lt_mul_right hlt_r (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 98)
  exact not_lt_of_ge (le_trans hq6 (le_trans hmain hprod)) hlt

private lemma kill_Q2_2B1 {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hx1 : x < 1) (hy1 : y < 1)
    (hs_lt : x + y < 1) (hy_hi : (752 / 1000 : ℝ) < y)
    (h43 : (1 - Real.sqrt y) ^ 3 < x ^ 2)
    (hAyx' : y ^ 12 * x ^ 9 ≤ (1 - (x + y)) ^ 11 * (x + y) ^ 7 * (1 - x) ^ 7 * (1 - y) ^ 8) :
    False := by
  let ry := Real.sqrt y
  have hry0 : 0 < ry := Real.sqrt_pos.mpr hy0
  have hry_sq : ry ^ 2 = y := Real.sq_sqrt (le_of_lt hy0)
  have hry1 : ry < 1 := by nlinarith only [hry0, hry_sq, hy1]
  let v := Real.sqrt (1 - ry)
  have hv0 : 0 < v := Real.sqrt_pos.mpr (by linarith only [hry1])
  have hv_sq : v ^ 2 = 1 - ry := Real.sq_sqrt (by linarith only [hry1])
  have hry_eq : ry = 1 - v ^ 2 := by linarith only [hv_sq]
  have hy_eq : y = (1 - v ^ 2) ^ 2 := by rw [← hry_sq, hry_eq]
  have homy_eq : 1 - y = v ^ 2 * (2 - v ^ 2) := by rw [hy_eq]; ring
  have hv_hi : v ≤ ((729 : ℕ) : ℝ) / (2000 : ℕ) := by
    push_cast
    by_contra hgt'; push Not at hgt'
    have hv2 : (729 / 2000 : ℝ) ^ 2 < v ^ 2 := by nlinarith only [hv0, hgt']
    have h1mv : 1 - v ^ 2 < 1 - (729 / 2000 : ℝ) ^ 2 := by linarith only [hv2]
    have hnn : 0 ≤ 1 - v ^ 2 := by rw [← hry_eq]; exact le_of_lt hry0
    have hsq' : (1 - v ^ 2) ^ 2 < (1 - (729 / 2000 : ℝ) ^ 2) ^ 2 := by nlinarith only [h1mv, hnn]
    rw [← hy_eq] at hsq'
    have hnum : (1 - (729 / 2000 : ℝ) ^ 2) ^ 2 < 752 / 1000 := by norm_num
    linarith only [hy_hi, hsq', hnum]
  have hv3_lt_x : v ^ 3 < x := by
    have h6 : (v ^ 3) ^ 2 < x ^ 2 := by
      have : (v ^ 3) ^ 2 = (1 - ry) ^ 3 := by rw [← pow_mul, ← hv_sq, ← pow_mul]
      rw [this]; exact h43
    have hv3p : 0 < v ^ 3 := pow_pos hv0 3
    nlinarith only [h6, hv3p, hx0]
  let s₀ := (1 - v ^ 2) ^ 2 + v ^ 3
  have hs₀_ge : (1 / 2 : ℝ) ≤ s₀ := by
    dsimp only [s₀]
    have hv2 : v ^ 2 ≤ 1 / 5 := by nlinarith only [hv0, hv_hi]
    have hv3 : 0 ≤ v ^ 3 := pow_nonneg (le_of_lt hv0) 3
    nlinarith only [hv2, hv3]
  have hs₀_le_s : s₀ ≤ x + y := by dsimp only [s₀]; rw [hy_eq]; linarith only [hv3_lt_x]
  have h1ms₀ : 1 - s₀ = v ^ 2 * (2 - v - v ^ 2) := by dsimp only [s₀]; ring
  have hmain : (1 - v ^ 2) ^ 24 ≤ v ^ 11 * (2 - v - v ^ 2) ^ 11 * (2 - v ^ 2) ^ 8 *
      (1 - v ^ 3) ^ 7 * ((1 - v ^ 2) ^ 2 + v ^ 3) ^ 7 := by
    have hs_b := pow_11_7_anti hs₀_ge hs₀_le_s (le_of_lt hs_lt)
    have h1mx : (1 - x) ^ 7 ≤ (1 - v ^ 3) ^ 7 :=
      pow_le_pow_left₀ (by linarith only [hx1]) (by linarith only [hv3_lt_x]) 7
    have hx9 : v ^ 27 ≤ x ^ 9 := by
      rw [show v ^ 27 = (v ^ 3) ^ 9 by rw [← pow_mul]]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt hv3_lt_x) 9
    have hy12 : y ^ 12 = (1 - v ^ 2) ^ 24 := by rw [hy_eq, ← pow_mul]
    have hL : (1 - v ^ 2) ^ 24 * v ^ 27 ≤ y ^ 12 * x ^ 9 := by
      rw [hy12]; exact mul_le_mul_of_nonneg_left hx9 (by positivity)
    have hR : (1 - (x + y)) ^ 11 * (x + y) ^ 7 * (1 - x) ^ 7 * (1 - y) ^ 8 ≤
        (1 - s₀) ^ 11 * s₀ ^ 7 * (1 - v ^ 3) ^ 7 * (1 - y) ^ 8 := by
      have h12 := mul_le_mul hs_b h1mx (pow_nonneg (by linarith only [hx1]) 7)
        (mul_nonneg (pow_nonneg (by linarith only [hs₀_le_s, hs_lt]) 11) (pow_nonneg (by linarith only [hs₀_ge]) 7))
      exact mul_le_mul_of_nonneg_right h12 (pow_nonneg (by linarith only [hy1]) 8)
    have hcomb := le_trans hL (le_trans hAyx' hR)
    have hR_eq : (1 - s₀) ^ 11 * s₀ ^ 7 * (1 - v ^ 3) ^ 7 * (1 - y) ^ 8 =
        v ^ 27 * (v ^ 11 * (2 - v - v ^ 2) ^ 11 * (2 - v ^ 2) ^ 8 *
        (1 - v ^ 3) ^ 7 * ((1 - v ^ 2) ^ 2 + v ^ 3) ^ 7) := by
      rw [h1ms₀, homy_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      dsimp only [s₀]
      have hv38 : v ^ 22 * v ^ 16 = v ^ 27 * v ^ 11 := by rw [← pow_add, ← pow_add]
      generalize (2 - v - v ^ 2) ^ 11 = A; generalize (2 - v ^ 2) ^ 8 = B
      generalize (1 - v ^ 3) ^ 7 = C; generalize ((1 - v ^ 2) ^ 2 + v ^ 3) ^ 7 = D
      revert hv38
      generalize v ^ 22 = V22; generalize v ^ 16 = V16
      generalize v ^ 27 = V27; generalize v ^ 11 = V11
      intro hv38
      calc V22 * A * D * C * (V16 * B) = (V22 * V16) * (A * B * C * D) := by ring
        _ = (V27 * V11) * (A * B * C * D) := by rw [hv38]
        _ = V27 * (V11 * A * B * C * D) := by ring
    rw [hR_eq, mul_comm ((1 - v ^ 2) ^ 24)] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < v ^ 27)
  by_cases h0 : v ≤ ((500 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 0 500 (by simp; exact le_of_lt hv0) h0 (by decide)
  by_cases h1 : v ≤ ((600 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 500 600 (by linarith only [h0]) h1 (by decide)
  by_cases h2 : v ≤ ((660 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 600 660 (by linarith only [h1]) h2 (by decide)
  by_cases h3 : v ≤ ((684 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 660 684 (by linarith only [h2]) h3 (by decide)
  by_cases h4 : v ≤ ((700 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 684 700 (by linarith only [h3]) h4 (by decide)
  by_cases h5 : v ≤ ((712 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 700 712 (by linarith only [h4]) h5 (by decide)
  by_cases h6 : v ≤ ((720 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 712 720 (by linarith only [h5]) h6 (by decide)
  by_cases h7 : v ≤ ((725 : ℕ) : ℝ) / (2000 : ℕ)
  · exact kill_Q2_2B1_cell_nat hv0 hmain 2000 720 725 (by linarith only [h6]) h7 (by decide)
  exact kill_Q2_2B1_cell_nat hv0 hmain 2000 725 729 (by linarith only [h7]) hv_hi (by decide)

private lemma kill_Q2_2B2_and_2B4 {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hxy : x ≤ y)
    (hx1 : x < 1) (hy1 : y < 1) (hs_lt : x + y < 1) (hy_hi : y ≤ 752 / 1000)
    (h43 : (1 - Real.sqrt y) ^ 3 < x ^ 2) (hpow : x ≤ (x + y) ^ 11)
    (hout_lo : ¬ ((48 / 1000 : ℝ) ≤ x ∧ x ≤ 56 / 1000 ∧ (71 / 100 : ℝ) ≤ y ∧ y ≤ 752 / 1000))
    (hout_hi : ¬ ((55 / 1000 : ℝ) ≤ x ∧ x ≤ 66 / 1000 ∧ (71 / 100 : ℝ) ≤ y ∧ y ≤ 752 / 1000))
    (hAyx' : y ^ 12 * x ^ 9 ≤ (1 - (x + y)) ^ 11 * (x + y) ^ 7 * (1 - x) ^ 7 * (1 - y) ^ 8) :
    False := by
  have hboot : ∀ (c : ℝ), 0 ≤ c → c ^ 11 < x → c ≤ x + y := by
    intro c hc0 hlt
    by_contra hnot; push Not at hnot
    have : (x + y) ^ 11 ≤ c ^ 11 := pow_le_pow_left₀ (by linarith only [hx0, hy0]) (le_of_lt hnot) 11
    linarith only [hpow, hlt, this]
  by_cases hy_lo : y < 71 / 100
  · have hsy : Real.sqrt y < 843 / 1000 := by
      have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy0)
      nlinarith only [hsq, Real.sqrt_nonneg y, hy_lo]
    have hx00 : (62 / 1000 : ℝ) < x := by
      have h1 : (157 / 1000 : ℝ) ^ 3 < x ^ 2 :=
        lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (by linarith only [hsy]) 3) h43
      have h2 : (62 / 1000 : ℝ) ^ 2 < (157 / 1000 : ℝ) ^ 3 := by norm_num
      nlinarith only [h1, h2, hx0]
    have hs0 : (776 / 1000 : ℝ) ≤ x + y := hboot (776 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 776) (xn := 62) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (hx00))
    have hs1 : (781 / 1000 : ℝ) ≤ x + y := hboot (781 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 781) (xn := 66) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs0, hy_lo]))
    have hs2 : (786 / 1000 : ℝ) ≤ x + y := hboot (786 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 786) (xn := 71) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs1, hy_lo]))
    have hs3 : (791 / 1000 : ℝ) ≤ x + y := hboot (791 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 791) (xn := 76) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs2, hy_lo]))
    have hs4 : (795 / 1000 : ℝ) ≤ x + y := hboot (795 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 795) (xn := 81) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs3, hy_lo]))
    have hs5 : (799 / 1000 : ℝ) ≤ x + y := hboot (799 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 799) (xn := 85) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs4, hy_lo]))
    have hs6 : (802 / 1000 : ℝ) ≤ x + y := hboot (802 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 802) (xn := 89) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs5, hy_lo]))
    have hs7 : (804 / 1000 : ℝ) ≤ x + y := hboot (804 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 804) (xn := 92) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs6, hy_lo]))
    by_cases hy66 : (33 / 50 : ℝ) ≤ y
    · exact kill_Q2_2B_box_nat hx1 hy1 hs_lt hAyx' 1000 660 93 803
        (by push_cast; linarith only [hs7]) (by push_cast; linarith only [hy66]) (by push_cast; linarith only [hs7, hy_lo]) (by decide)
    · push Not at hy66
      have hs8 : (837 / 1000 : ℝ) ≤ x + y := hboot (837 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 837) (xn := 144) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs7, hy66]))
      have hs9 : (854 / 1000 : ℝ) ≤ x + y := hboot (854 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 854) (xn := 177) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs8, hy66]))
      by_cases hy60 : (3 / 5 : ℝ) ≤ y
      · exact kill_Q2_2B_box_nat hx1 hy1 hs_lt hAyx' 1000 600 194 854
          (by push_cast; linarith only [hs9]) (by push_cast; linarith only [hy60]) (by push_cast; linarith only [hs9, hy66]) (by decide)
      · push Not at hy60
        have hs10 : (882 / 1000 : ℝ) ≤ x + y := hboot (882 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 882) (xn := 254) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (by linarith only [hs9, hy60]))
        exact kill_Q2_2B_box_nat hx1 hy1 hs_lt hAyx' 1000 420 282 882
          (by push_cast; linarith only [hs10]) (by push_cast; linarith only [hs10, hxy]) (by push_cast; linarith only [hs10, hy60]) (by decide)
  · push Not at hy_lo
    have hsy : Real.sqrt y ≤ 8672 / 10000 := by
      have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy0)
      nlinarith only [hsq, Real.sqrt_nonneg y, hy_hi]
    have hx48 : (48 / 1000 : ℝ) ≤ x := by
      have h1 : (1328 / 10000 : ℝ) ^ 3 < x ^ 2 :=
        lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (by linarith only [hsy]) 3) h43
      have h2 : (48 / 1000 : ℝ) ^ 2 < (1328 / 10000 : ℝ) ^ 3 := by norm_num
      nlinarith only [h1, h2, hx0]
    have hx66 : (66 / 1000 : ℝ) < x := by
      by_contra hle; push Not at hle
      by_cases h56 : x ≤ 56 / 1000
      · exact hout_lo ⟨hx48, h56, hy_lo, hy_hi⟩
      · exact hout_hi ⟨by linarith only [h56], by linarith only [hle], hy_lo, hy_hi⟩
    have hs781 : (781 / 1000 : ℝ) ≤ x + y := hboot (781 / 1000) (by positivity) (lt_trans (by have h := pow11_lt_of_nat (cn := 781) (xn := 66) (D := 1000) (by decide) (by decide); push_cast at h; exact h) (hx66))
    exact kill_Q2_2B_box_nat hx1 hy1 hs_lt hAyx' 1000 710 66 781
      (by push_cast; linarith only [hs781]) (by push_cast; linarith only [hy_lo]) (by push_cast; linarith only [hx66]) (by decide)

private lemma kill_Q2_twelve {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) (hxy_ne : x + y ≠ 1)
    (h43 : (1 - Real.sqrt y) ^ 3 < x ^ 2)
    (hpow11 : x + y < 1 → x ≤ (x + y) ^ 11)
    (hout_lo : ¬ ((48 / 1000 : ℝ) ≤ x ∧ x ≤ 56 / 1000 ∧ (71 / 100 : ℝ) ≤ y ∧ y ≤ 752 / 1000))
    (hout_hi : ¬ ((55 / 1000 : ℝ) ≤ x ∧ x ≤ 66 / 1000 ∧ (71 / 100 : ℝ) ≤ y ∧ y ≤ 752 / 1000))
    (hAyx : y ^ 12 * x ^ 9 ≤ |y + x - 1| ^ 11 * |x - 1| ^ 7 * |y - 1| ^ 8 * (y + x) ^ 7) :
    False := by
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
  rw [show |x - 1| = 1 - x by rw [abs_of_neg (by linarith only [hx1])]; ring,
      show |y - 1| = 1 - y by rw [abs_of_neg (by linarith only [hy1])]; ring,
      show y + x = x + y by ring] at hAyx
  rcases lt_or_gt_of_ne hxy_ne with hsum_lt | hsum_gt
  · rw [show |x + y - 1| = 1 - (x + y) by rw [abs_of_neg (by linarith only [hsum_lt])]; ring] at hAyx
    have hAyx' : y ^ 12 * x ^ 9 ≤ (1 - (x + y)) ^ 11 * (x + y) ^ 7 * (1 - x) ^ 7 * (1 - y) ^ 8 := by
      have hre : (1 - (x + y)) ^ 11 * (1 - x) ^ 7 * (1 - y) ^ 8 * (x + y) ^ 7 =
          (1 - (x + y)) ^ 11 * (x + y) ^ 7 * (1 - x) ^ 7 * (1 - y) ^ 8 := by
        generalize (1 - (x + y)) ^ 11 = A; generalize (1 - x) ^ 7 = B
        generalize (1 - y) ^ 8 = C; generalize (x + y) ^ 7 = D; ring
      rwa [hre] at hAyx
    by_cases hy_hi : (752 / 1000 : ℝ) < y
    · exact kill_Q2_2B1 hx0 hy0 hx1 hy1 hsum_lt hy_hi h43 hAyx'
    · exact kill_Q2_2B2_and_2B4 hx0 hy0 hxy hx1 hy1 hsum_lt (by linarith only [hy_hi])
        h43 (hpow11 hsum_lt) hout_lo hout_hi hAyx'
  · rw [abs_of_nonneg (by linarith only [hsum_gt] : 0 ≤ x + y - 1)] at hAyx
    exact kill_Q2_2A hx0 hy0 hx1 hy1 hsum_gt hAyx

/-! ### Section 6: Universal `12`-Colouring Witness (`exists_twelve_colouring`), `minColours a ≤ 12`, and Fox–Kleitman -/

/--
**Explicit 12-Colouring Witness Theorem:**
For every 3-variable homogeneous linear equation $a_1 x_1 + a_2 x_2 + a_3 x_3 = 0$ whose
coefficients fail Rado's condition, there explicitly exists a 12-colouring
$\mathrm{col} : \mathbb{N} \to \mathrm{Fin}\, 12$ with no monochromatic positive integer solution.
-/
theorem exists_twelve_colouring (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    ∃ col : ℕ → Fin 12, ∀ x : Fin 3 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0 := by
  change HasColouring a 12
  rcases normalize_non_rado_witness a ha with
    h1 | ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hgcd, hac, hbc, habc, hmc⟩
  · exact h1.mono (by decide)
  · rw [hmc 12]
    -- WLOG a₀ ≤ b₀ (swap 0 and 1 via HasColouring.comp_equiv)
    have hmain : ∀ {u v w : ℕ}, 0 < u → 0 < v → 0 < w →
        Nat.gcd (Nat.gcd u v) w = 1 → u ≠ w → v ≠ w → u + v ≠ w → u ≤ v →
        HasColouring ![(u : ℤ), (v : ℤ), -(w : ℤ)] 12 := by
      intro u v w hu hv hw hgcd' huw hvw huvw huv
      by_contra hgt
      have hgt_swap : ¬ HasColouring ![(v : ℤ), (u : ℤ), -(w : ℤ)] 12 := by
        have hcomp : (![(u : ℤ), (v : ℤ), -(w : ℤ)]) ∘ (Equiv.swap 0 1) =
            ![(v : ℤ), (u : ℤ), -(w : ℤ)] := by ext i; fin_cases i <;> rfl
        rw [← hcomp, HasColouring.comp_equiv]; exact hgt
      have hgcd_swap : Nat.gcd (Nat.gcd v u) w = 1 := by rw [Nat.gcd_comm v u]; exact hgcd'
      obtain ⟨hA, hB⟩ := real_farkas_of_not_hasColouring_twelve hu hv hw hgcd' huw hvw huvw hgt
      obtain ⟨hA', _⟩ := real_farkas_of_not_hasColouring_twelve hv hu hw hgcd_swap hvw huw (by omega) hgt_swap
      set x : ℝ := (u : ℝ) / w
      set y : ℝ := (v : ℝ) / w
      have hx0 : 0 < x := by positivity
      have hy0 : 0 < y := by positivity
      have hxy : x ≤ y := div_le_div_of_nonneg_right (by exact_mod_cast huv) (by positivity)
      have hx_ne1 : x ≠ 1 := by
        dsimp only [x]; rw [ne_eq, div_eq_one_iff_eq (by positivity)]; exact_mod_cast huw
      have hy_ne1 : y ≠ 1 := by
        dsimp only [y]; rw [ne_eq, div_eq_one_iff_eq (by positivity)]; exact_mod_cast hvw
      have hxy_ne1 : x + y ≠ 1 := by
        dsimp only [x, y]; rw [← add_div, ne_eq, div_eq_one_iff_eq (by positivity)]
        exact_mod_cast huvw
      rcases lt_or_gt_of_ne hx_ne1 with hx1 | hx1
      · rcases lt_or_gt_of_ne hy_ne1 with hy1 | hy1
        · -- Q2: 0 < x ≤ y < 1
          have h43 : (1 - Real.sqrt y) ^ 3 < x ^ 2 := by
            by_contra hle; push Not at hle
            exact hgt (hasColouring_twelve_of_Q2_two_scale hu hv hw hx1 hy1 (Or.inl hle))
          have hpow11 : x + y < 1 → x ≤ (x + y) ^ 11 := by
            intro hlt
            by_contra hgt'; push Not at hgt'
            exact hgt (hasColouring_twelve_of_sum_pow_eleven hu hv hw hxy hlt (le_of_lt hgt'))
          have hout_lo : ¬ ((48 / 1000 : ℝ) ≤ x ∧ x ≤ 56 / 1000 ∧ (71 / 100 : ℝ) ≤ y ∧ y ≤ 752 / 1000) := by
            rintro ⟨h1, h2, h3, h4⟩
            exact hgt (hasColouring_twelve_of_Q2_box_lo hu hv hw h1 h2 h3 h4)
          have hout_hi : ¬ ((55 / 1000 : ℝ) ≤ x ∧ x ≤ 66 / 1000 ∧ (71 / 100 : ℝ) ≤ y ∧ y ≤ 752 / 1000) := by
            rintro ⟨h1, h2, h3, h4⟩
            exact hgt (hasColouring_twelve_of_Q2_box_hi hu hv hw h1 h2 h3 h4)
          exact kill_Q2_twelve hx0 hxy hy1 hxy_ne1 h43 hpow11 hout_lo hout_hi hA'
        · -- Q3: 0 < x < 1 < y
          have h2 : (y ^ 2 - 1) ^ 2 < x * y ^ 4 := by
            by_contra hle; push Not at hle
            exact hgt (hasColouring_twelve_of_Q3_two_scale hu hv hw hx1 hy1 (Or.inr hle))
          have hout : ¬ ((1 / 20 : ℝ) ≤ x ∧ x ≤ 5 / 8 ∧ (7 / 5 : ℝ) ≤ y ∧ y ≤ 17 / 5) := by
            rintro ⟨h1, h2', h3, h4⟩
            exact hgt (hasColouring_twelve_of_Q3_box hu hv hw h1 h2' h3 h4)
          exact kill_Q3_twelve hx0 hx1 hy1 h2 hout hB hA'
      · -- Q1: 1 < x ≤ y
        have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
        have h1 : (x ^ 2 - 1) * (y - 1) < 1 := by
          by_contra hle; push Not at hle
          exact hgt (hasColouring_twelve_of_Q1_two_scale hu hv hw hx1 hy1 (Or.inl hle))
        have h2 : (x - 1) * (y ^ 2 - 1) < 1 := by
          by_contra hle; push Not at hle
          exact hgt (hasColouring_twelve_of_Q1_two_scale hu hv hw hx1 hy1 (Or.inr hle))
        exact kill_Q1_twelve hx1 hxy h1 h2 hB
    rcases le_total a₀ b₀ with hle | hle
    · exact hmain ha₀ hb₀ hc₀ hgcd hac hbc habc hle
    · have hcomp : (![(a₀ : ℤ), (b₀ : ℤ), -(c₀ : ℤ)]) ∘ (Equiv.swap 0 1) =
          ![(b₀ : ℤ), (a₀ : ℤ), -(c₀ : ℤ)] := by ext i; fin_cases i <;> rfl
      rw [← HasColouring.comp_equiv _ (Equiv.swap 0 1), hcomp]
      exact hmain hb₀ ha₀ hc₀ (by rw [Nat.gcd_comm b₀ a₀]; exact hgcd) hbc hac (by omega) hle

/--
**Universal 12-Colouring Bound (`minColours a ≤ 12`):**
Every 3-variable homogeneous linear equation $a_1 x_1 + a_2 x_2 + a_3 x_3 = 0$ failing Rado's
condition satisfies $c(a_1, a_2, a_3) \leq 12$, cutting Fox and Kleitman's 2006 bound of 24 in half.
-/
theorem minColours_le_twelve (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 12 :=
  Nat.sInf_le (exists_twelve_colouring a ha)

/--
The answer was shown to be affirmative for $k = 3$ by Fox and Kleitman [FoKl06], who showed that
$c(a_1, a_2, a_3) \leq 24$.
-/
theorem green_21.variants.fox_kleitman (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 24 :=
  (minColours_le_twelve a ha).trans (by decide)




/--
The largest $d \leq r$ such that $\sum_{i \in I} a_i \equiv 0 \pmod{2^d}$ for some non-empty
subset $I \subseteq [k]$, where $a_1, \dots, a_k \in \mathbb{Z}/2^r\mathbb{Z}$.

Congruence mod $2^d$ of an element of $\mathbb{Z}/2^r\mathbb{Z}$ is expressed through its
canonical representative `ZMod.val`; this is unambiguous because $d$ is capped at $r$.
-/
noncomputable def maxDepth {k r : ℕ} (a : Fin k → ZMod (2 ^ r)) : ℕ :=
  sSup {d | d ≤ r ∧ ∃ I : Finset (Fin k), I.Nonempty ∧ 2 ^ d ∣ (∑ i ∈ I, a i).val}


/--
Not satisfying `RadoCondition` is Green's phrasing "if $\sum_{i \in I} a_i = 0$ then
$I = \emptyset$".
-/
theorem not_radoCondition_iff {k : ℕ} (a : Fin k → ℤ) :
    ¬ RadoCondition a ↔ ∀ I : Finset (Fin k), ∑ i ∈ I, a i = 0 → I = ∅ := by
  simp only [RadoCondition, not_exists, not_and, Finset.nonempty_iff_ne_empty]
  exact ⟨fun h I hI => by_contra fun hne => h I hne hI, fun h I hne hI => hne (h I hI)⟩

/--
A tuple failing `RadoCondition` has no zero coefficient, since a singleton is a non-empty subset.
-/
theorem ne_zero_of_not_radoCondition {k : ℕ} {a : Fin k → ℤ} (ha : ¬ RadoCondition a) (i : Fin k) :
    a i ≠ 0 := fun h => ha ⟨{i}, Finset.singleton_nonempty i, by simpa using h⟩

/--
In the degenerate case $k = 0$ the equation reads $0 = 0$, so the empty tuple is a monochromatic
solution for every colouring and `minColours` takes its junk value `0`. The bound asserted by
`green_21` is therefore vacuously satisfied at $k = 0$, and the content of the problem is
unaffected.
-/
theorem minColours_eq_zero (a : Fin 0 → ℤ) : minColours a = 0 := by
  have : {r | ∃ col : ℕ → Fin r, ∀ x : Fin 0 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun col h => h (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (by simp)
  rw [minColours, this, Nat.sInf_empty]

/--
A case where the infimum defining `minColours` is a genuine minimum rather than the junk value of
`sInf ∅`. The coefficients $(1, 1, 1)$ fail `RadoCondition`, and since the $x_i$ are positive the
equation $x_1 + x_2 + x_3 = 0$ has no solutions at all, so a single colour suffices; no colouring
of $\mathbb{N}$ into `Fin 0` exists, so $0$ is not attainable.
-/
theorem minColours_ones : minColours ![(1 : ℤ), 1, 1] = 1 := by
  have h1 : 1 ∈ {r | ∃ col : ℕ → Fin r, ∀ x : Fin 3 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, (![(1 : ℤ), 1, 1]) i * x i ≠ 0} := by
    refine ⟨fun _ => 0, fun x hx _ => ?_⟩
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, one_mul]
    omega
  have h0 : 0 ∉ {r | ∃ col : ℕ → Fin r, ∀ x : Fin 3 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, (![(1 : ℤ), 1, 1]) i * x i ≠ 0} := by
    rintro ⟨col, -⟩
    exact (col 0).elim0
  rw [minColours]
  exact le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun h =>
    h0 ((Nat.sInf_eq_zero.mp h).resolve_right (Set.nonempty_iff_ne_empty.mp ⟨1, h1⟩)))

end Green21
