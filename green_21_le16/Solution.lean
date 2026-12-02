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

/-! ### Section 2: `p`-adic `≤ 16`-Colouring Theorems -/

/-- Three nonzero integers with pairwise distinct `p`-adic valuations cannot sum to `0`. -/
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

/-- **Theorem 2A (Distinct `p`-adic Valuations → `≤ 8`):**
    If some prime `p` gives pairwise distinct valuations `v_p(|a_0|), v_p(|a_1|), v_p(|a_2|)`,
    then the product parity colouring `((v_p(n)/d₁)%2, (v_p(n)/d₂)%2, (v_p(n)/(d₁+d₂))%2)` avoids
    all monochromatic solutions in `8` colours. -/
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

/-- Any non-identity element `r ≠ 1` in a finite commutative group admits a 3-colouring
    avoiding `u ↦ r * u`. -/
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

/-- Core 3-fold `p`-adic 16-colouring engine: combines a valuation slot map `slot : ℕ → ℕ`
    (with 3-fold separation `mod 16`) and a 3-colouring of `(ZMod (p ^ m))ˣ` avoiding `r = -s₀/s₁`. -/
private lemma hasColouring_sixteen_of_three_fold_higher_padic {p m : ℕ}
    (hp : p.Prime)
    {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hv01 : padicValNat p a₀.natAbs = padicValNat p a₁.natAbs)
    (slot : ℕ → ℕ)
    (hsep : ∀ e₀ e₂ c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      (slot e₀ + c₀) % 16 = (slot e₂ + c₂) % 16 →
      padicValNat p a₀.natAbs + e₀ ≠ padicValNat p a₂.natAbs + e₂)
    (hgap : ∀ e₀ e₂ c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      (slot e₀ + c₀) % 16 = (slot e₂ + c₂) % 16 →
      padicValNat p a₀.natAbs + e₀ < padicValNat p a₂.natAbs + e₂ →
      padicValNat p a₀.natAbs + e₀ + m ≤ padicValNat p a₂.natAbs + e₂)
    (hndvd : ¬ ((p ^ (padicValNat p a₀.natAbs + m) : ℕ) : ℤ) ∣ (a₀ + a₁)) :
    HasColouring ![a₀, a₁, a₂] 16 := by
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
  let col : ℕ → Fin 16 := fun n =>
    if hn : 0 < n then
      ⟨(slot (padicValNat p n) + (φ (unitOfPos n hn)).val) % 16, Nat.mod_lt _ (by decide)⟩
    else ⟨0, by decide⟩
  refine ⟨col, fun x hx hc hsum => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hsum
  have hcol_eq : ∀ i j : Fin 3,
      (slot (padicValNat p (x i)) + (φ (unitOfPos (x i) (hx i))).val) % 16 =
      (slot (padicValNat p (x j)) + (φ (unitOfPos (x j) (hx j))).val) % 16 := by
    intro i j
    have hval := congrArg Fin.val (hc i j)
    simp only [col, dif_pos (hx i), dif_pos (hx j)] at hval
    exact hval
  have hc02 := hcol_eq 0 2
  have hc12 := hcol_eq 1 2
  have hc01 := hcol_eq 0 1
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
    rw [hw0, hw2]
    exact hsep _ _ _ _ (φ (unitOfPos (x 0) (hx 0))).isLt (φ (unitOfPos (x 2) (hx 2))).isLt hc02
  have hne12 : padicValNat p (t 1).natAbs ≠ padicValNat p (t 2).natAbs := by
    rw [hw1, hw2]
    exact hsep _ _ _ _ (φ (unitOfPos (x 1) (hx 1))).isLt (φ (unitOfPos (x 2) (hx 2))).isLt hc12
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
  have hphi01 : φ (unitOfPos (x 0) (hx 0)) = φ (unitOfPos (x 1) (hx 1)) := by
    apply Fin.ext
    rw [hvx01] at hc01
    have h0 := (φ (unitOfPos (x 0) (hx 0))).isLt
    have h1 := (φ (unitOfPos (x 1) (hx 1))).isLt
    omega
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
    hgap _ _ _ _ (φ (unitOfPos (x 0) (hx 0))).isLt (φ (unitOfPos (x 2) (hx 2))).isLt hc02 hw2_gt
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

/-- **Theorem 2B' (High-Pair 3-Fold `p`-adic 16-Colouring):**
    If `v_p(a₀) = v_p(a₁) = d > 0 = v_p(a₂)`, `a₀ + a₁ ≠ 0`, and
    `3 * v_p(|a₀ + a₁|) ≤ 13 * d`, then `HasColouring ![a₀, a₁, a₂] 16`. -/
private lemma hasColouring_sixteen_of_high_pair {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hv0 : padicValNat p a₀.natAbs = d) (hv1 : padicValNat p a₁.natAbs = d)
    (hv2 : padicValNat p a₂.natAbs = 0) (hsum_ne : a₀ + a₁ ≠ 0)
    (ht_le : 3 * padicValNat p (a₀ + a₁).natAbs ≤ 13 * d) :
    HasColouring ![a₀, a₁, a₂] 16 := by
  have : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p (a₀ + a₁).natAbs
  have hd_le_t : d ≤ t := by
    have hd0 : ((p ^ d : ℕ) : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (by rw [← hv0]; exact pow_padicValNat_dvd)
    have hd1 : ((p ^ d : ℕ) : ℤ) ∣ a₁ := Int.natCast_dvd.mpr (by rw [← hv1]; exact pow_padicValNat_dvd)
    exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hsum_ne)).mp
      (Int.natCast_dvd.mp (dvd_add hd0 hd1))
  let m := t - d + 1
  let slot : ℕ → ℕ := fun e => 3 * e / d
  have hslot_clash : ∀ e₀ e₂ c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      e₀ + d ≤ e₂ → e₂ ≤ e₀ + t →
      (slot e₀ + c₀) % 16 ≠ (slot e₂ + c₂) % 16 := by
    intro e₀ e₂ c₀ c₂ hc₀ hc₂ hlo hhi heq
    have h1 : 3 * e₀ + 3 * d ≤ 3 * e₂ := by omega
    have h2 : 3 * e₂ ≤ 3 * e₀ + 13 * d := by omega
    have hq1 : slot e₀ + 3 ≤ slot e₂ := by
      dsimp only [slot]
      have hdiv := Nat.div_le_div_right h1 (c := d)
      rwa [Nat.add_mul_div_right (3 * e₀) 3 hd] at hdiv
    have hq2 : slot e₂ ≤ slot e₀ + 13 := by
      dsimp only [slot]
      have hdiv := Nat.div_le_div_right h2 (c := d)
      rwa [Nat.add_mul_div_right (3 * e₀) 13 hd] at hdiv
    omega
  have hsep : ∀ e₀ e₂ c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      (slot e₀ + c₀) % 16 = (slot e₂ + c₂) % 16 →
      padicValNat p a₀.natAbs + e₀ ≠ padicValNat p a₂.natAbs + e₂ := by
    intro e₀ e₂ c₀ c₂ hc₀ hc₂ hceq heq
    rw [hv0, hv2] at heq
    exact hslot_clash e₀ e₂ c₀ c₂ hc₀ hc₂ (by omega) (by omega) hceq
  have hgap : ∀ e₀ e₂ c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      (slot e₀ + c₀) % 16 = (slot e₂ + c₂) % 16 →
      padicValNat p a₀.natAbs + e₀ < padicValNat p a₂.natAbs + e₂ →
      padicValNat p a₀.natAbs + e₀ + m ≤ padicValNat p a₂.natAbs + e₂ := by
    intro e₀ e₂ c₀ c₂ hc₀ hc₂ hceq hlt
    rw [hv0, hv2] at hlt ⊢
    by_contra hnot
    exact hslot_clash e₀ e₂ c₀ c₂ hc₀ hc₂ (by omega) (by dsimp only [m] at hnot; omega) hceq
  have hndvd : ¬ ((p ^ (padicValNat p a₀.natAbs + m) : ℕ) : ℤ) ∣ (a₀ + a₁) := by
    rw [hv0, show d + m = t + 1 by dsimp only [m]; omega]
    intro hdvd
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hsum_ne) (Int.natCast_dvd.mp hdvd)
  exact hasColouring_sixteen_of_three_fold_higher_padic hp ha₀ ha₁ ha₂
    (by rw [hv0, hv1]) slot hsep hgap hndvd

/-- **Theorem 2C' (Low-Pair 3-Fold `p`-adic 16-Colouring):**
    If `v_p(a₀) = v_p(a₁) = 0 < d = v_p(a₂)`, `a₀ + a₁ ≠ 0`, and
    `13 * v_p(|a₀ + a₁|) ≤ 10 * d`, then `HasColouring ![a₀, a₁, a₂] 16`. -/
private lemma hasColouring_sixteen_of_low_pair {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hv0 : padicValNat p a₀.natAbs = 0) (hv1 : padicValNat p a₁.natAbs = 0)
    (hv2 : padicValNat p a₂.natAbs = d) (hsum_ne : a₀ + a₁ ≠ 0)
    (ht_le : 13 * padicValNat p (a₀ + a₁).natAbs ≤ 10 * d) :
    HasColouring ![a₀, a₁, a₂] 16 := by
  have : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p (a₀ + a₁).natAbs
  let w := d - t
  let M := 2 * d - t
  have hw : 0 < w := by dsimp only [w]; omega
  have hM : 0 < M := by dsimp only [M]; omega
  let slot : ℕ → ℕ := fun e => 3 * (e % M) / w
  have hslot_lt : ∀ e : ℕ, slot e < 16 := by
    intro e
    dsimp only [slot]
    have hr : e % M < M := Nat.mod_lt e hM
    have hle : 3 * M ≤ 16 * w := by dsimp only [M, w]; omega
    exact (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  have hslot_clash : ∀ e₀ e₂ s c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      w ≤ s → s ≤ d → e₀ = e₂ + s →
      (slot e₀ + c₀) % 16 ≠ (slot e₂ + c₂) % 16 := by
    intro e₀ e₂ s c₀ c₂ hc₀ hc₂ hs_lo hs_hi heq hceq
    have hre2 : e₂ % M < M := Nat.mod_lt e₂ hM
    have hmod_add : e₀ % M = (e₂ % M + s) % M := by
      rw [heq, Nat.add_mod, Nat.mod_eq_of_lt (by dsimp only [M]; omega : s < M)]
    have h3d : 3 * d ≤ 13 * w := by dsimp only [w]; omega
    by_cases hwrap : e₂ % M + s < M
    · have hr0 : e₀ % M = e₂ % M + s := by rwa [Nat.mod_eq_of_lt hwrap] at hmod_add
      have h1 : 3 * (e₂ % M) + 3 * w ≤ 3 * (e₀ % M) := by omega
      have h2 : 3 * (e₀ % M) ≤ 3 * (e₂ % M) + 13 * w := by omega
      have hq1 : slot e₂ + 3 ≤ slot e₀ := by
        dsimp only [slot]
        have hdiv := Nat.div_le_div_right h1 (c := w)
        rwa [Nat.add_mul_div_right (3 * (e₂ % M)) 3 hw] at hdiv
      have hq2 : slot e₀ ≤ slot e₂ + 13 := by
        dsimp only [slot]
        have hdiv := Nat.div_le_div_right h2 (c := w)
        rwa [Nat.add_mul_div_right (3 * (e₂ % M)) 13 hw] at hdiv
      omega
    · have hmod_sub : (e₂ % M + s) % M = e₂ % M + s - M := by
        rw [Nat.mod_eq_sub_mod (by omega : M ≤ e₂ % M + s), Nat.mod_eq_of_lt (by omega)]
      have hr0 : e₀ % M = e₂ % M + s - M := by rwa [hmod_sub] at hmod_add
      have hdiff_lo : w ≤ M - s := by dsimp only [M, w]; omega
      have hdiff_hi : M - s ≤ d := by dsimp only [M]; omega
      have h1 : 3 * (e₀ % M) + 3 * w ≤ 3 * (e₂ % M) := by omega
      have h2 : 3 * (e₂ % M) ≤ 3 * (e₀ % M) + 13 * w := by omega
      have hq1 : slot e₀ + 3 ≤ slot e₂ := by
        dsimp only [slot]
        have hdiv := Nat.div_le_div_right h1 (c := w)
        rwa [Nat.add_mul_div_right (3 * (e₀ % M)) 3 hw] at hdiv
      have hq2 : slot e₂ ≤ slot e₀ + 13 := by
        dsimp only [slot]
        have hdiv := Nat.div_le_div_right h2 (c := w)
        rwa [Nat.add_mul_div_right (3 * (e₀ % M)) 13 hw] at hdiv
      omega
  have hsep : ∀ e₀ e₂ c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      (slot e₀ + c₀) % 16 = (slot e₂ + c₂) % 16 →
      padicValNat p a₀.natAbs + e₀ ≠ padicValNat p a₂.natAbs + e₂ := by
    intro e₀ e₂ c₀ c₂ hc₀ hc₂ hceq heq
    rw [hv0, hv2] at heq
    exact hslot_clash e₀ e₂ d c₀ c₂ hc₀ hc₂ (Nat.sub_le d t) le_rfl (by omega) hceq
  have hgap : ∀ e₀ e₂ c₀ c₂ : ℕ, c₀ < 3 → c₂ < 3 →
      (slot e₀ + c₀) % 16 = (slot e₂ + c₂) % 16 →
      padicValNat p a₀.natAbs + e₀ < padicValNat p a₂.natAbs + e₂ →
      padicValNat p a₀.natAbs + e₀ + (t + 1) ≤ padicValNat p a₂.natAbs + e₂ := by
    intro e₀ e₂ c₀ c₂ hc₀ hc₂ hceq hlt
    rw [hv0, hv2] at hlt ⊢
    by_contra hnot
    let s := e₀ + d - (d + e₂)
    exact hslot_clash e₀ e₂ s c₀ c₂ hc₀ hc₂ (by dsimp only [s, w]; omega)
      (by dsimp only [s]; omega) (by dsimp only [s]; omega) hceq
  have hndvd : ¬ ((p ^ (padicValNat p a₀.natAbs + (t + 1)) : ℕ) : ℤ) ∣ (a₀ + a₁) := by
    rw [hv0, zero_add]
    intro hdvd
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hsum_ne) (Int.natCast_dvd.mp hdvd)
  exact hasColouring_sixteen_of_three_fold_higher_padic hp ha₀ ha₁ ha₂
    (by rw [hv0, hv1]) slot hsep hgap hndvd

/-! ### Section 3: Prime-by-Prime Universal `K = 16` Farkas Divisibility Lemma -/

private lemma le_padicValNat_add_of_min {p : ℕ} (hp : p.Prime) {x y : ℤ} (hxy : x + y ≠ 0) :
    min (padicValNat p x.natAbs) (padicValNat p y.natAbs) ≤ padicValNat p (x + y).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  let k := min (padicValNat p x.natAbs) (padicValNat p y.natAbs)
  have hdx : ((p ^ k : ℕ) : ℤ) ∣ x :=
    Int.natCast_dvd.mpr ((pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd)
  have hdy : ((p ^ k : ℕ) : ℤ) ∣ y :=
    Int.natCast_dvd.mpr ((pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd)
  exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hxy)).mp (Int.natCast_dvd.mp (dvd_add hdx hdy))

/-- **Universal `K = 16` Prime-by-Prime Farkas Inequality:**
    If `minColours ![a, b, -c] > 16`, then for EVERY non-negative integer tuple
    `(w₁, w₂, w₃, w₄, pa, pb, pc)` satisfying the 6 homogeneous 3-fold `K = 16` Farkas
    constraints (`3*(q_i+q_j) ≤ 13*w_k` and `13*q_i ≤ 10*(w₁+w_k)`), we have
    `a^pa * b^pb * c^pc ≤ |a+b-c|^w₁ * |b-c|^w₂ * |a-c|^w₃ * (a+b)^w₄`. -/
private lemma farkas_ineq_of_gt_sixteen {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1)
    (hac : a ≠ c) (hbc : b ≠ c) (habc : a + b ≠ c)
    (hgt : ¬ HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 16)
    (w₁ w₂ w₃ w₄ pa pb pc : ℕ)
    (hpa : 13 * pa ≤ 10 * (w₁ + w₂))
    (hpb : 13 * pb ≤ 10 * (w₁ + w₃))
    (hpc : 13 * pc ≤ 10 * (w₁ + w₄))
    (hga : 3 * (pb + pc) ≤ 13 * w₂)
    (hgb : 3 * (pa + pc) ≤ 13 * w₃)
    (hgc : 3 * (pa + pb) ≤ 13 * w₄) :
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
        (![(a : ℤ), (b : ℤ), -(c : ℤ)]) ∘ e = ![x₀, x₁, x₂] → ¬ HasColouring ![x₀, x₁, x₂] 16 := by
      intro e x₀ x₁ x₂ hcomp
      rw [← hcomp, HasColouring.comp_equiv]; exact hgt
    have ha_ne : (a : ℤ) ≠ 0 := by omega
    have hb_ne : (b : ℤ) ≠ 0 := by omega
    have hnc_ne : -(c : ℤ) ≠ 0 := by omega
    have hnatAbs_a : (a : ℤ).natAbs = a := Int.natAbs_natCast a
    have hnatAbs_b : (b : ℤ).natAbs = b := Int.natAbs_natCast b
    have hnatAbs_nc : (-(c : ℤ)).natAbs = c := by simp
    have hlow_step : ∀ (q d u₁ u₂ v₁ v₂ : ℕ),
        13 * q ≤ 10 * (u₁ + u₂) → 10 * d ≤ 13 * v₁ → 10 * d ≤ 13 * v₂ →
        q * d ≤ u₁ * v₁ + u₂ * v₂ := by
      intro q d u₁ u₂ v₁ v₂ hq hv1 hv2
      have h1 := Nat.mul_le_mul_right d hq
      have h2 := Nat.mul_le_mul_left u₁ hv1
      have h3 := Nat.mul_le_mul_left u₂ hv2
      have h13 : 13 * (q * d) ≤ 13 * (u₁ * v₁ + u₂ * v₂) := by
        calc 13 * (q * d) = 13 * q * d := by ring
          _ ≤ 10 * (u₁ + u₂) * d := h1
          _ = u₁ * (10 * d) + u₂ * (10 * d) := by ring
          _ ≤ u₁ * (13 * v₁) + u₂ * (13 * v₂) := Nat.add_le_add h2 h3
          _ = 13 * (u₁ * v₁ + u₂ * v₂) := by ring
      omega
    have hhi_step : ∀ (q₁ q₂ d u v : ℕ),
        3 * (q₁ + q₂) ≤ 13 * u → 13 * d ≤ 3 * v → q₁ * d + q₂ * d ≤ u * v := by
      intro q₁ q₂ d u v hq hv
      have h1 := Nat.mul_le_mul_right d hq
      have h2 := Nat.mul_le_mul_left u hv
      have h3 : 3 * (q₁ * d + q₂ * d) ≤ 3 * (u * v) := by
        calc 3 * (q₁ * d + q₂ * d) = 3 * (q₁ + q₂) * d := by ring
          _ ≤ 13 * u * d := h1
          _ = u * (13 * d) := by ring
          _ ≤ u * (3 * v) := h2
          _ = 3 * (u * v) := by ring
      omega
    -- Reusable pattern handlers:
    have hpat_00d : va = 0 → vb = 0 → vc ≠ 0 →
        pa * va + pb * vb + pc * vc ≤
        w₁ * padicValNat p S₁ + w₂ * padicValNat p S₂ + w₃ * padicValNat p S₃ + w₄ * padicValNat p S₄ := by
      intro hva0 hvb0 hvc_ne
      have hlow : ¬ 13 * padicValNat p S₄ ≤ 10 * vc := by
        intro hle
        have hab_abs : ((a : ℤ) + (b : ℤ)).natAbs = S₄ := by dsimp only [S₄]; omega
        have hle' : 13 * padicValNat p ((a : ℤ) + (b : ℤ)).natAbs ≤ 10 * vc := by rwa [hab_abs]
        exact hgt (hasColouring_sixteen_of_low_pair hp (by omega) ha_ne hb_ne hnc_ne
          (by rw [hnatAbs_a]; exact hva0) (by rw [hnatAbs_b]; exact hvb0)
          (by rw [hnatAbs_nc]) (by omega) hle')
      have hv4 : 10 * vc ≤ 13 * padicValNat p S₄ := by omega
      have hv1 : 10 * vc ≤ 13 * padicValNat p S₁ := by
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
      have hgt' : ¬ HasColouring ![(a : ℤ), -(c : ℤ), (b : ℤ)] 16 :=
        hgt_perm (Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
      have hlow : ¬ 13 * padicValNat p S₃ ≤ 10 * vb := by
        intro hle
        have hsub : ((a : ℤ) + -(c : ℤ)).natAbs = S₃ := by dsimp only [S₃]; congr 1
        have hle' : 13 * padicValNat p ((a : ℤ) + -(c : ℤ)).natAbs ≤ 10 * vb := by rwa [hsub]
        exact hgt' (hasColouring_sixteen_of_low_pair hp (by omega) ha_ne hnc_ne hb_ne
          (by rw [hnatAbs_a]; exact hva0) (by rw [hnatAbs_nc]; exact hvc0)
          (by rw [hnatAbs_b]) (by omega) hle')
      have hv3 : 10 * vb ≤ 13 * padicValNat p S₃ := by omega
      have hv1 : 10 * vb ≤ 13 * padicValNat p S₁ := by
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
      have hgt' : ¬ HasColouring ![(b : ℤ), -(c : ℤ), (a : ℤ)] 16 :=
        hgt_perm (Equiv.swap 0 1 * Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
      have hlow : ¬ 13 * padicValNat p S₂ ≤ 10 * va := by
        intro hle
        have hsub : ((b : ℤ) + -(c : ℤ)).natAbs = S₂ := by dsimp only [S₂]; congr 1
        have hle' : 13 * padicValNat p ((b : ℤ) + -(c : ℤ)).natAbs ≤ 10 * va := by rwa [hsub]
        exact hgt' (hasColouring_sixteen_of_low_pair hp (by omega) hb_ne hnc_ne ha_ne
          (by rw [hnatAbs_b]; exact hvb0) (by rw [hnatAbs_nc]; exact hvc0)
          (by rw [hnatAbs_a]) (by omega) hle')
      have hv2 : 10 * va ≤ 13 * padicValNat p S₂ := by omega
      have hv1 : 10 * va ≤ 13 * padicValNat p S₁ := by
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
        · -- Pattern (0, d, d): high pair on (b, -c; a)
          have hgt' : ¬ HasColouring ![(b : ℤ), -(c : ℤ), (a : ℤ)] 16 :=
            hgt_perm (Equiv.swap 0 1 * Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
          have hhi : ¬ 3 * padicValNat p S₂ ≤ 13 * vb := by
            intro hle
            have hsub : ((b : ℤ) + -(c : ℤ)).natAbs = S₂ := by dsimp only [S₂]; congr 1
            have hle' : 3 * padicValNat p ((b : ℤ) + -(c : ℤ)).natAbs ≤ 13 * vb := by rwa [hsub]
            exact hgt' (hasColouring_sixteen_of_high_pair hp (by omega) hb_ne hnc_ne ha_ne
              (by rw [hnatAbs_b]) (by rw [hnatAbs_nc]; exact hbc'.symm)
              (by rw [hnatAbs_a]; exact hva0) (by omega) hle')
          have hv2 : 13 * vb ≤ 3 * padicValNat p S₂ := by omega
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
        · -- Pattern (d, 0, d): high pair on (a, -c; b)
          have hgt' : ¬ HasColouring ![(a : ℤ), -(c : ℤ), (b : ℤ)] 16 :=
            hgt_perm (Equiv.swap 1 2) _ _ _ (by ext i; fin_cases i <;> rfl)
          have hhi : ¬ 3 * padicValNat p S₃ ≤ 13 * va := by
            intro hle
            have hsub : ((a : ℤ) + -(c : ℤ)).natAbs = S₃ := by dsimp only [S₃]; congr 1
            have hle' : 3 * padicValNat p ((a : ℤ) + -(c : ℤ)).natAbs ≤ 13 * va := by rwa [hsub]
            exact hgt' (hasColouring_sixteen_of_high_pair hp (by omega) ha_ne hnc_ne hb_ne
              (by rw [hnatAbs_a]) (by rw [hnatAbs_nc]; exact hac'.symm)
              (by rw [hnatAbs_b]; exact hvb0) (by omega) hle')
          have hv3 : 13 * va ≤ 3 * padicValNat p S₃ := by omega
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
        · -- Pattern (d, d, 0): high pair on (a, b; -c)
          have hhi : ¬ 3 * padicValNat p S₄ ≤ 13 * va := by
            intro hle
            have hab_abs : ((a : ℤ) + (b : ℤ)).natAbs = S₄ := by dsimp only [S₄]; omega
            have hle' : 3 * padicValNat p ((a : ℤ) + (b : ℤ)).natAbs ≤ 13 * va := by rwa [hab_abs]
            exact hgt (hasColouring_sixteen_of_high_pair hp (by omega) ha_ne hb_ne hnc_ne
              (by rw [hnatAbs_a]) (by rw [hnatAbs_b]; exact hab.symm)
              (by rw [hnatAbs_nc]; exact hvc0) (by omega) hle')
          have hv4 : 13 * va ≤ 3 * padicValNat p S₄ := by omega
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

/-! ### Section 4A: Elementary AM-GM Helpers & Two Symmetric `K = 16` Real Farkas Inequalities -/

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

private lemma amgm_3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
  let S := (a + b + c) / 3
  have hS : 0 ≤ S := by dsimp only [S]; linarith
  have h4 : a * b * c * S ≤ S ^ 4 := by
    have h := amgm_4 ha hb hc hS
    have havg : (a + b + c + S) / 4 = S := by dsimp only [S]; ring
    rwa [havg] at h
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · have ha0 : a = 0 := by dsimp only [S] at hS0; linarith
    rw [ha0, zero_mul, zero_mul]; positivity
  · have h4' : (a * b * c) * S ≤ S ^ 3 * S := by simpa [pow_succ] using h4
    exact le_of_mul_le_mul_right h4' hSpos

private lemma amgm_5 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 4 * v ≤ (256 / 3125 : ℝ) * (u + v) ^ 5 := by
  have hid : (256 : ℝ) * (u + v) ^ 5 - 3125 * (u ^ 4 * v) =
      (u - 4 * v) ^ 2 * (256 * u ^ 3 + 203 * u ^ 2 * v + 88 * u * v ^ 2 + 16 * v ^ 3) := by ring
  have hnn : 0 ≤ (u - 4 * v) ^ 2 *
      (256 * u ^ 3 + 203 * u ^ 2 * v + 88 * u * v ^ 2 + 16 * v ^ 3) := by positivity
  linarith

/-- Two symmetric real-ratio Farkas inequalities from `minColours ![a, b, -c] > 16`:
    - `A₀` (`deg 26`): `x^13 ≤ |x+y-1|^14 * |y-1|^3 * |x-1|^6 * (x+y)^3`
    - `B₀` (`deg 40`): `x^10 * y^20 ≤ |x+y-1|^6 * |y-1|^7 * |x-1|^20 * (x+y)^7` -/
private lemma real_farkas_of_gt_sixteen {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1)
    (hac : a ≠ c) (hbc : b ≠ c) (habc : a + b ≠ c)
    (hgt : ¬ HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 16) :
    let x : ℝ := (a : ℝ) / (c : ℝ)
    let y : ℝ := (b : ℝ) / (c : ℝ)
    (x ^ 13 ≤ |x + y - 1| ^ 14 * |y - 1| ^ 3 * |x - 1| ^ 6 * (x + y) ^ 3) ∧
    (x ^ 10 * y ^ 20 ≤ |x + y - 1| ^ 6 * |y - 1| ^ 7 * |x - 1| ^ 20 * (x + y) ^ 7) := by
  intro x y
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hcast : ∀ (w₁ w₂ w₃ w₄ pa pb pc : ℕ),
      pa + pb + pc = w₁ + w₂ + w₃ + w₄ →
      13 * pa ≤ 10 * (w₁ + w₂) → 13 * pb ≤ 10 * (w₁ + w₃) → 13 * pc ≤ 10 * (w₁ + w₄) →
      3 * (pb + pc) ≤ 13 * w₂ → 3 * (pa + pc) ≤ 13 * w₃ → 3 * (pa + pb) ≤ 13 * w₄ →
      x ^ pa * y ^ pb ≤ |x + y - 1| ^ w₁ * |y - 1| ^ w₂ * |x - 1| ^ w₃ * (x + y) ^ w₄ := by
    intro w₁ w₂ w₃ w₄ pa pb pc hdeg hpa hpb hpc hga hgb hgc
    have hnat := farkas_ineq_of_gt_sixteen ha hb hc hgcd hac hbc habc hgt w₁ w₂ w₃ w₄ pa pb pc
      hpa hpb hpc hga hgb hgc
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
  refine ⟨?_, ?_⟩
  · have hA := hcast 14 3 6 3 13 0 13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp only [pow_zero, mul_one] at hA
    exact hA
  · exact hcast 6 7 20 7 10 20 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-! ### Section 4B: Five Elementary Kills (`2/5 ≤ a/c ≤ 21/10` Impossible at `K = 16`) -/

/-- First half of Section 4B: `2/5 ≤ x < 1` is impossible for ANY `y > 0`. -/
private lemma not_mem_Ico_two_fifths_one {x y : ℝ} (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hx_lo : (2 / 5 : ℝ) ≤ x) (hx_lt : x < 1) (hxy_ne : x + y ≠ 1)
    (hA0 : x ^ 13 ≤ |x + y - 1| ^ 14 * |y - 1| ^ 3 * |x - 1| ^ 6 * (x + y) ^ 3)
    (hB0 : x ^ 10 * y ^ 20 ≤ |x + y - 1| ^ 6 * |y - 1| ^ 7 * |x - 1| ^ 20 * (x + y) ^ 7) :
    False := by
  have habs_x : |x - 1| = 1 - x := by rw [abs_of_neg (by linarith only [hx_lt])]; ring
  rw [habs_x] at hA0 hB0
  by_cases hy1 : 1 ≤ y
  · -- Subcase 1a: y ≥ 1 (3-line kill via B₀ -> x ≤ (1 - x)²)
    have h1 : |x + y - 1| = x + y - 1 := abs_of_nonneg (by linarith only [hx_pos, hy1])
    have h2 : |y - 1| = y - 1 := abs_of_nonneg (by linarith only [hy1])
    rw [h1, h2] at hB0
    have hxy_le : x + y - 1 ≤ y := by linarith only [hx_lt]
    have hprod : (y - 1) * (x + y) ≤ y ^ 2 := by nlinarith only [hx_lt, hy1]
    have hR : (x + y - 1) ^ 6 * (y - 1) ^ 7 * (1 - x) ^ 20 * (x + y) ^ 7 ≤
        y ^ 20 * (1 - x) ^ 20 := by
      have hp1 : (x + y - 1) ^ 6 ≤ y ^ 6 := pow_le_pow_left₀ (by linarith only [hx_pos, hy1]) hxy_le 6
      have hp2 : ((y - 1) * (x + y)) ^ 7 ≤ (y ^ 2) ^ 7 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith only [hy1]) (by linarith only [hx_pos, hy1])) hprod 7
      calc (x + y - 1) ^ 6 * (y - 1) ^ 7 * (1 - x) ^ 20 * (x + y) ^ 7
          = (x + y - 1) ^ 6 * ((y - 1) * (x + y)) ^ 7 * (1 - x) ^ 20 := by
            rw [mul_pow]; generalize (x + y - 1) ^ 6 = A; generalize (y - 1) ^ 7 = B
            generalize (1 - x) ^ 20 = C; generalize (x + y) ^ 7 = D; ring
        _ ≤ y ^ 6 * (y ^ 2) ^ 7 * (1 - x) ^ 20 := by
            have := mul_le_mul hp1 hp2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = y ^ 20 * (1 - x) ^ 20 := by rw [← pow_mul, ← pow_add]
    have hx10 : x ^ 10 ≤ (1 - x) ^ 20 := by
      have hcomb : y ^ 20 * x ^ 10 ≤ y ^ 20 * (1 - x) ^ 20 := by
        rw [mul_comm (y ^ 20) (x ^ 10)]; exact le_trans hB0 hR
      exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < y ^ 20)
    have hx10' : x ^ 10 ≤ ((1 - x) ^ 2) ^ 10 := by
      have heq : ((1 - x) ^ 2) ^ 10 = (1 - x) ^ 20 := by rw [← pow_mul]
      rwa [heq]
    have hx_le : x ≤ (1 - x) ^ 2 :=
      le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity) hx10'
    nlinarith only [hx_lo, hx_lt, hx_le]
  · -- y < 1
    push Not at hy1
    have h2 : |y - 1| = 1 - y := by rw [abs_of_neg (by linarith only [hy1])]; ring
    rw [h2] at hA0
    rcases lt_or_gt_of_ne hxy_ne with hxy_lt | hxy_gt
    · -- Subcase 1b: x + y < 1 ((3/5)² = 9/25 < 2/5!)
      have h1 : |x + y - 1| = 1 - (x + y) := by rw [abs_of_neg (by linarith only [hxy_lt])]; ring
      rw [h1] at hA0
      let s := x + y
      have hs_lo : (2 / 5 : ℝ) ≤ s := by dsimp only [s]; linarith only [hx_lo, hy_pos]
      have h1ms_nn : 0 ≤ 1 - s := by dsimp only [s]; linarith only [hxy_lt]
      have h1mx_nn : 0 ≤ 1 - x := by linarith only [hx_lt]
      have h1my_nn : 0 ≤ 1 - y := by linarith only [hy1]
      have hs_cub : (1 - s) ^ 2 * s ≤ (3 / 5 : ℝ) ^ 2 * (2 / 5) := by
        have hfac : (3 / 5 : ℝ) ^ 2 * (2 / 5) - (1 - s) ^ 2 * s =
            (s - 2 / 5) * ((1 - s) * (25 * s - 9) + 6 * s) / 25 := by ring
        have hnn : 0 ≤ (s - 2 / 5) * ((1 - s) * (25 * s - 9) + 6 * s) / 25 := by
          have ha : 0 ≤ s - 2 / 5 := by linarith only [hs_lo]
          have hb : 0 ≤ 25 * s - 9 := by linarith only [hs_lo]
          have hc : 0 ≤ 6 * s := by linarith only [hs_lo]
          exact div_nonneg (mul_nonneg ha (add_nonneg (mul_nonneg h1ms_nn hb) hc)) (by norm_num)
        linarith only [hfac, hnn]
      have h1ms8 : (1 - s) ^ 8 ≤ (3 / 5 : ℝ) ^ 8 :=
        pow_le_pow_left₀ h1ms_nn (by linarith only [hs_lo]) 8
      have hcub3 : ((1 - s) ^ 2 * s) ^ 3 ≤ ((3 / 5 : ℝ) ^ 2 * (2 / 5)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hs_cub 3
      have h1my3 : (1 - y) ^ 3 ≤ 1 := by
        have : (1 - y) ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ h1my_nn (by linarith only [hy_pos]) 3
        simpa using this
      have h1mx6 : (1 - x) ^ 6 ≤ (3 / 5 : ℝ) ^ 6 :=
        pow_le_pow_left₀ h1mx_nn (by linarith only [hx_lo]) 6
      have hR : (1 - s) ^ 14 * (1 - y) ^ 3 * (1 - x) ^ 6 * s ^ 3 ≤
          (3 / 5 : ℝ) ^ 20 * (2 / 5 : ℝ) ^ 3 := by
        have h12 : (1 - s) ^ 8 * ((1 - s) ^ 2 * s) ^ 3 ≤
            (3 / 5 : ℝ) ^ 8 * ((3 / 5 : ℝ) ^ 2 * (2 / 5)) ^ 3 :=
          mul_le_mul h1ms8 hcub3 (by positivity) (by positivity)
        have h34 : (1 - y) ^ 3 * (1 - x) ^ 6 ≤ 1 * (3 / 5 : ℝ) ^ 6 :=
          mul_le_mul h1my3 h1mx6 (by positivity) (by norm_num)
        calc (1 - s) ^ 14 * (1 - y) ^ 3 * (1 - x) ^ 6 * s ^ 3
            = ((1 - s) ^ 8 * ((1 - s) ^ 2 * s) ^ 3) * ((1 - y) ^ 3 * (1 - x) ^ 6) := by
              rw [mul_pow, ← pow_mul]
              generalize (1 - s) = A; generalize (1 - y) ^ 3 = B; generalize (1 - x) ^ 6 = C
              generalize s ^ 3 = D
              have : A ^ 14 = A ^ 8 * A ^ (2 * 3) := by rw [← pow_add]
              rw [this]; ring
          _ ≤ ((3 / 5 : ℝ) ^ 8 * ((3 / 5 : ℝ) ^ 2 * (2 / 5)) ^ 3) * (1 * (3 / 5 : ℝ) ^ 6) :=
              mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = (3 / 5 : ℝ) ^ 20 * (2 / 5 : ℝ) ^ 3 := by
              rw [mul_pow, ← pow_mul, one_mul]
              generalize (3 / 5 : ℝ) = P; generalize (2 / 5 : ℝ) = Q
              have : P ^ 8 * (P ^ (2 * 3) * Q ^ 3) * P ^ 6 = (P ^ 8 * P ^ 6 * P ^ 6) * Q ^ 3 := by ring
              rw [this, ← pow_add, ← pow_add]
      have hlo : (2 / 5 : ℝ) ^ 13 ≤ x ^ 13 := pow_le_pow_left₀ (by norm_num) hx_lo 13
      have hlt : (3 / 5 : ℝ) ^ 20 * (2 / 5 : ℝ) ^ 3 < (2 / 5 : ℝ) ^ 13 := by
        have h1 : (3 / 5 : ℝ) ^ 20 = ((3 / 5 : ℝ) ^ 2) ^ 10 := by rw [← pow_mul]
        have h2 : ((3 / 5 : ℝ) ^ 2) ^ 10 < (2 / 5 : ℝ) ^ 10 :=
          pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide : 10 ≠ 0)
        have h3 : (3 / 5 : ℝ) ^ 20 * (2 / 5 : ℝ) ^ 3 < (2 / 5 : ℝ) ^ 10 * (2 / 5 : ℝ) ^ 3 := by
          rw [h1]; exact mul_lt_mul_of_pos_right h2 (by positivity)
        have h4 : (2 / 5 : ℝ) ^ 10 * (2 / 5 : ℝ) ^ 3 = (2 / 5 : ℝ) ^ 13 := by rw [← pow_add]
        rwa [h4] at h3
      exact not_lt_of_ge (le_trans hlo (le_trans hA0 hR)) hlt
    · -- Subcase 1c: x + y > 1 (`amgm_5` cubed -> `(1/10)^3 * 8 < 1`!)
      have h1 : |x + y - 1| = x + y - 1 := abs_of_nonneg (by linarith only [hxy_gt])
      rw [h1] at hA0
      have hu_nn : 0 ≤ x + y - 1 := by linarith only [hxy_gt]
      have hv_nn : 0 ≤ 1 - y := by linarith only [hy1]
      have ham : (x + y - 1) ^ 4 * (1 - y) ≤ (1 / 10 : ℝ) * x ^ 5 := by
        have h5 := amgm_5 hu_nn hv_nn
        have hsum : (x + y - 1) + (1 - y) = x := by ring
        rw [hsum] at h5
        exact le_trans h5 (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      have hu2 : (x + y - 1) ^ 2 ≤ x ^ 2 :=
        pow_le_pow_left₀ hu_nn (by linarith only [hy1]) 2
      have h1mx6 : (1 - x) ^ 6 ≤ 1 := by
        have : (1 - x) ^ 6 ≤ (1 : ℝ) ^ 6 :=
          pow_le_pow_left₀ (by linarith only [hx_lt]) (by linarith only [hx_pos]) 6
        simpa using this
      have hxy3 : (x + y) ^ 3 ≤ 8 := by
        have : (x + y) ^ 3 ≤ (2 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by linarith only [hx_pos, hy_pos]) (by linarith only [hx_lt, hy1]) 3
        exact le_trans this (by norm_num)
      have hR : (x + y - 1) ^ 14 * (1 - y) ^ 3 * (1 - x) ^ 6 * (x + y) ^ 3 ≤
          (1 / 1000 : ℝ) * x ^ 17 * 8 := by
        have hcub : ((x + y - 1) ^ 4 * (1 - y)) ^ 3 ≤ ((1 / 10 : ℝ) * x ^ 5) ^ 3 :=
          pow_le_pow_left₀ (by positivity) ham 3
        have h12 : (x + y - 1) ^ 2 * ((x + y - 1) ^ 4 * (1 - y)) ^ 3 ≤
            x ^ 2 * ((1 / 10 : ℝ) * x ^ 5) ^ 3 :=
          mul_le_mul hu2 hcub (by positivity) (by positivity)
        have h34 : (1 - x) ^ 6 * (x + y) ^ 3 ≤ 1 * 8 :=
          mul_le_mul h1mx6 hxy3 (by positivity) (by norm_num)
        calc (x + y - 1) ^ 14 * (1 - y) ^ 3 * (1 - x) ^ 6 * (x + y) ^ 3
            = ((x + y - 1) ^ 2 * ((x + y - 1) ^ 4 * (1 - y)) ^ 3) * ((1 - x) ^ 6 * (x + y) ^ 3) := by
              rw [mul_pow, ← pow_mul]
              generalize (x + y - 1) = U; generalize (1 - y) ^ 3 = V
              generalize (1 - x) ^ 6 = W; generalize (x + y) ^ 3 = Z
              have : U ^ 14 = U ^ 2 * U ^ (4 * 3) := by rw [← pow_add]
              rw [this]; ring
          _ ≤ (x ^ 2 * ((1 / 10 : ℝ) * x ^ 5) ^ 3) * (1 * 8) :=
              mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = (1 / 1000 : ℝ) * x ^ 17 * 8 := by
              rw [mul_pow, ← pow_mul, one_mul]
              have h10 : (1 / 10 : ℝ) ^ 3 = 1 / 1000 := by norm_num
              have hx17 : x ^ 2 * x ^ (5 * 3) = x ^ 17 := by rw [← pow_add]
              rw [h10, ← hx17]; ring
      have hx17 : x ^ 17 ≤ x ^ 13 := by
        have h4 : x ^ 4 ≤ 1 := by
          have : x ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hx_pos) (le_of_lt hx_lt) 4
          simpa using this
        calc x ^ 17 = x ^ 13 * x ^ 4 := by rw [← pow_add]
          _ ≤ x ^ 13 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = x ^ 13 := mul_one _
      have hbound : x ^ 13 ≤ (8 / 1000 : ℝ) * x ^ 13 := by
        calc x ^ 13 ≤ (1 / 1000 : ℝ) * x ^ 17 * 8 := le_trans hA0 hR
          _ = (8 / 1000 : ℝ) * x ^ 17 := by ring
          _ ≤ (8 / 1000 : ℝ) * x ^ 13 := mul_le_mul_of_nonneg_left hx17 (by norm_num)
      have hlt : (8 / 1000 : ℝ) * x ^ 13 < x ^ 13 := by
        simpa [one_mul] using mul_lt_mul_of_pos_right (by norm_num : (8 / 1000 : ℝ) < 1)
          (by positivity : (0 : ℝ) < x ^ 13)
      exact lt_irrefl _ (lt_of_le_of_lt hbound hlt)

/-- Second half of Section 4B: `1 < x ≤ 21/10` is impossible whenever `y < 2/5` or `1 < y`. -/
private lemma not_mem_Ioc_one_twentyone_tenths {x y : ℝ} (hy_pos : 0 < y)
    (hx_gt : 1 < x) (hx_hi : x ≤ 21 / 10)
    (hy_out : y < 2 / 5 ∨ 1 < y)
    (hA0 : x ^ 13 ≤ |x + y - 1| ^ 14 * |y - 1| ^ 3 * |x - 1| ^ 6 * (x + y) ^ 3)
    (hB0 : x ^ 10 * y ^ 20 ≤ |x + y - 1| ^ 6 * |y - 1| ^ 7 * |x - 1| ^ 20 * (x + y) ^ 7) :
    False := by
  have hx_pos : 0 < x := by linarith only [hx_gt]
  have habs_x : |x - 1| = x - 1 := abs_of_nonneg (by linarith only [hx_gt])
  have habs_xy : |x + y - 1| = x + y - 1 := abs_of_nonneg (by linarith only [hx_gt, hy_pos])
  rw [habs_x, habs_xy] at hA0 hB0
  rcases hy_out with hy_lt | hy_gt
  · -- Subcase 2a: 0 < y < 2/5 (pure monotonicity via A₀, ZERO AM-GM!)
    have habs_y : |y - 1| = 1 - y := by rw [abs_of_neg (by linarith only [hy_lt])]; ring
    rw [habs_y] at hA0
    have hdiv1 : (x - 1) / x ≤ (11 / 10 : ℝ) / (21 / 10) := by
      rw [div_le_div_iff₀ hx_pos (by norm_num)]; linarith only [hx_hi]
    have hdiv2 : (x + y - 1) / x ≤ (3 / 2 : ℝ) / (21 / 10) := by
      rw [div_le_div_iff₀ hx_pos (by norm_num)]; nlinarith only [hx_hi, hy_lt]
    have h3 : x + y - 1 ≤ 3 / 2 := by linarith only [hx_hi, hy_lt]
    have h4 : 1 - y ≤ 1 := by linarith only [hy_pos]
    have h5 : x + y ≤ 5 / 2 := by linarith only [hx_hi, hy_lt]
    have hx1_nn : 0 ≤ x - 1 := by linarith only [hx_gt]
    have hxy1_nn : 0 ≤ x + y - 1 := by linarith only [hx_gt, hy_pos]
    have h1my_nn : 0 ≤ 1 - y := by linarith only [hy_lt]
    have h1 : (1 : ℝ) ≤ ((x - 1) / x) ^ 6 * ((x + y - 1) / x) ^ 7 *
        (x + y - 1) ^ 7 * (1 - y) ^ 3 * (x + y) ^ 3 := by
      rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < x ^ 13)]
      have heq : ((x - 1) / x) ^ 6 * ((x + y - 1) / x) ^ 7 *
          (x + y - 1) ^ 7 * (1 - y) ^ 3 * (x + y) ^ 3 * x ^ 13 =
          (x + y - 1) ^ 14 * (1 - y) ^ 3 * (x - 1) ^ 6 * (x + y) ^ 3 := by
        have hne : x ≠ 0 := ne_of_gt hx_pos
        rw [div_pow, div_pow]
        generalize (x - 1) = A; generalize (x + y - 1) = B
        generalize (1 - y) = C; generalize (x + y) = D
        field_simp [hne]
      rw [one_mul, heq]; exact hA0
    have hmono : ((x - 1) / x) ^ 6 * ((x + y - 1) / x) ^ 7 *
        (x + y - 1) ^ 7 * (1 - y) ^ 3 * (x + y) ^ 3 ≤
        ((11 / 10 : ℝ) / (21 / 10)) ^ 6 * ((3 / 2 : ℝ) / (21 / 10)) ^ 7 *
        (3 / 2 : ℝ) ^ 7 * 1 ^ 3 * (5 / 2 : ℝ) ^ 3 := by
      have p1 := pow_le_pow_left₀ (div_nonneg hx1_nn (le_of_lt hx_pos)) hdiv1 6
      have p2 := pow_le_pow_left₀ (div_nonneg hxy1_nn (le_of_lt hx_pos)) hdiv2 7
      have p3 := pow_le_pow_left₀ hxy1_nn h3 7
      have p4 := pow_le_pow_left₀ h1my_nn h4 3
      have p5 := pow_le_pow_left₀ (by linarith only [hx_pos, hy_pos]) h5 3
      gcongr
    have h21 : (21 / 10 : ℝ) ^ 13 ≤ (11 / 10 : ℝ) ^ 6 * (3 / 2 : ℝ) ^ 14 * (5 / 2 : ℝ) ^ 3 := by
      have hcomb := le_trans h1 hmono
      have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ (21 / 10 : ℝ) ^ 13)
      have heq : ((11 / 10 : ℝ) / (21 / 10)) ^ 6 * ((3 / 2 : ℝ) / (21 / 10)) ^ 7 *
          (3 / 2 : ℝ) ^ 7 * 1 ^ 3 * (5 / 2 : ℝ) ^ 3 * (21 / 10 : ℝ) ^ 13 =
          (11 / 10 : ℝ) ^ 6 * (3 / 2 : ℝ) ^ 14 * (5 / 2 : ℝ) ^ 3 := by
        rw [div_pow, div_pow, one_pow, mul_one]
        generalize (11 / 10 : ℝ) = A; generalize (3 / 2 : ℝ) = B; generalize (5 / 2 : ℝ) = C
        generalize hK : (21 / 10 : ℝ) = K
        have hKne : K ≠ 0 := by rw [← hK]; norm_num
        field_simp [hKne]
      rwa [one_mul, heq] at hmul
    -- Tiny rounded arithmetic chain (`8487 < 15437`):
    have h11 : (11 / 10 : ℝ) ^ 6 ≤ 178 / 100 := by
      have s3 : (11 / 10 : ℝ) ^ 3 ≤ 1331 / 1000 := by norm_num
      have heq : (11 / 10 : ℝ) ^ 6 = ((11 / 10 : ℝ) ^ 3) ^ 2 := by rw [← pow_mul]
      rw [heq]; exact le_trans (pow_le_pow_left₀ (by norm_num) s3 2) (by norm_num)
    have h32 : (3 / 2 : ℝ) ^ 14 ≤ 298 := by
      have s2 : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
      have s4 : (9 / 4 : ℝ) ^ 2 ≤ 51 / 10 := by norm_num
      have s8 : (9 / 4 : ℝ) ^ 4 ≤ 261 / 10 := by
        have : (9 / 4 : ℝ) ^ 4 = ((9 / 4 : ℝ) ^ 2) ^ 2 := by rw [← pow_mul]
        rw [this]; exact le_trans (pow_le_pow_left₀ (by norm_num) s4 2) (by norm_num)
      have s6 : (9 / 4 : ℝ) ^ 3 ≤ 114 / 10 := by norm_num
      have heq : (3 / 2 : ℝ) ^ 14 = (9 / 4 : ℝ) ^ 4 * (9 / 4 : ℝ) ^ 3 := by
        rw [← pow_add, ← s2, ← pow_mul]
      rw [heq]; exact le_trans (mul_le_mul s8 s6 (by positivity) (by norm_num)) (by norm_num)
    have h52 : (5 / 2 : ℝ) ^ 3 ≤ 16 := by norm_num
    have h21_lo : (21 / 10 : ℝ) * 7351 ≤ (21 / 10 : ℝ) ^ 13 := by
      have p3 : (926 / 100 : ℝ) ≤ (21 / 10 : ℝ) ^ 3 := by norm_num
      have p6 : (8574 / 100 : ℝ) ≤ (21 / 10 : ℝ) ^ 6 := by
        have : (21 / 10 : ℝ) ^ 6 = ((21 / 10 : ℝ) ^ 3) ^ 2 := by rw [← pow_mul]
        rw [this]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p3 2)
      have p12 : (7351 : ℝ) ≤ (21 / 10 : ℝ) ^ 12 := by
        have : (21 / 10 : ℝ) ^ 12 = ((21 / 10 : ℝ) ^ 6) ^ 2 := by rw [← pow_mul]
        rw [this]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p6 2)
      have heq : (21 / 10 : ℝ) ^ 13 = (21 / 10 : ℝ) * (21 / 10 : ℝ) ^ 12 := by rw [← pow_succ']
      rw [heq]; exact mul_le_mul_of_nonneg_left p12 (by norm_num)
    have hup : (11 / 10 : ℝ) ^ 6 * (3 / 2 : ℝ) ^ 14 * (5 / 2 : ℝ) ^ 3 ≤ (178 / 100 : ℝ) * 298 * 16 := by
      have h12 := mul_le_mul h11 h32 (by positivity) (by norm_num)
      exact mul_le_mul h12 h52 (by positivity) (by norm_num)
    exact absurd (le_trans h21_lo (le_trans h21 hup)) (by norm_num)
  · -- Subcase 2b: y > 1 (6 copies of `amgm_3` + 1 quadratic via B₀!)
    have habs_y : |y - 1| = y - 1 := abs_of_nonneg (by linarith only [hy_gt])
    rw [habs_y] at hB0
    let u := 1 / y
    have hu_pos : 0 < u := by positivity
    have hu_lt : u < 1 := by dsimp only [u]; rw [div_lt_one hy_pos]; exact hy_gt
    have h1mu_nn : 0 ≤ 1 - u := by linarith only [hu_lt]
    have h1 : (1 : ℝ) ≤ (((x - 1) / x) ^ 10 * (x - 1) ^ 10) *
        ((1 - u) ^ 7 * (1 + (x - 1) * u) ^ 6 * (1 + x * u) ^ 7) := by
      rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < x ^ 10 * y ^ 20)]
      have heq : (((x - 1) / x) ^ 10 * (x - 1) ^ 10) *
          ((1 - u) ^ 7 * (1 + (x - 1) * u) ^ 6 * (1 + x * u) ^ 7) * (x ^ 10 * y ^ 20) =
          (x + y - 1) ^ 6 * (y - 1) ^ 7 * (x - 1) ^ 20 * (x + y) ^ 7 := by
        have hxe : x ≠ 0 := ne_of_gt hx_pos
        have hye : y ≠ 0 := ne_of_gt hy_pos
        have h_a : (1 - u) * y = y - 1 := by dsimp only [u]; field_simp [hye]
        have h_b : (1 + (x - 1) * u) * y = x + y - 1 := by dsimp only [u]; field_simp [hye]; ring
        have h_c : (1 + x * u) * y = x + y := by dsimp only [u]; field_simp [hye]; ring
        have h_x : ((x - 1) / x) ^ 10 * x ^ 10 = (x - 1) ^ 10 := by rw [div_pow]; field_simp [hxe]
        calc (((x - 1) / x) ^ 10 * (x - 1) ^ 10) *
              ((1 - u) ^ 7 * (1 + (x - 1) * u) ^ 6 * (1 + x * u) ^ 7) * (x ^ 10 * y ^ 20)
            = (((x - 1) / x) ^ 10 * x ^ 10) * (x - 1) ^ 10 *
              (((1 - u) * y) ^ 7 * ((1 + (x - 1) * u) * y) ^ 6 * ((1 + x * u) * y) ^ 7) := by
                rw [mul_pow, mul_pow, mul_pow]
                have hy20 : y ^ 20 = y ^ 7 * y ^ 6 * y ^ 7 := by rw [← pow_add, ← pow_add]
                rw [hy20]
                generalize ((x - 1) / x) ^ 10 = P1; generalize (x - 1) ^ 10 = P2
                generalize (1 - u) ^ 7 = P3; generalize (1 + (x - 1) * u) ^ 6 = P4
                generalize (1 + x * u) ^ 7 = P5; generalize x ^ 10 = P6
                generalize y ^ 7 = Y7; generalize y ^ 6 = Y6; ring
          _ = (x - 1) ^ 10 * (x - 1) ^ 10 * ((y - 1) ^ 7 * (x + y - 1) ^ 6 * (x + y) ^ 7) := by
                rw [h_x, h_a, h_b, h_c]
          _ = (x + y - 1) ^ 6 * (y - 1) ^ 7 * (x - 1) ^ 20 * (x + y) ^ 7 := by
                rw [← pow_add]
                generalize (x - 1) ^ 20 = P1; generalize (y - 1) ^ 7 = P2
                generalize (x + y - 1) ^ 6 = P3; generalize (x + y) ^ 7 = P4; ring
      rw [one_mul, heq]; exact hB0
    have hdiv1 : (x - 1) / x ≤ (11 / 10 : ℝ) / (21 / 10) := by
      rw [div_le_div_iff₀ hx_pos (by norm_num)]; linarith only [hx_hi]
    have hx_part : ((x - 1) / x) ^ 10 * (x - 1) ^ 10 ≤ (121 / 210 : ℝ) ^ 10 := by
      have hprod : ((x - 1) / x) * (x - 1) ≤ (11 / 10 : ℝ) / (21 / 10) * (11 / 10 : ℝ) :=
        mul_le_mul hdiv1 (by linarith only [hx_hi]) (by linarith only [hx_gt]) (by norm_num)
      have h121 : (11 / 10 : ℝ) / (21 / 10) * (11 / 10 : ℝ) = 121 / 210 := by norm_num
      rw [← mul_pow]; rw [h121] at hprod
      exact pow_le_pow_left₀ (mul_nonneg (div_nonneg (by linarith only [hx_gt]) (le_of_lt hx_pos))
        (by linarith only [hx_gt])) hprod 10
    have hu_part : (1 - u) ^ 7 * (1 + (x - 1) * u) ^ 6 * (1 + x * u) ^ 7 ≤
        ((1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u)) ^ 6 *
        ((1 - u) * (1 + (21 / 10 : ℝ) * u)) := by
      have p1 : (1 + (x - 1) * u) ^ 6 ≤ (1 + (11 / 10 : ℝ) * u) ^ 6 :=
        pow_le_pow_left₀ (by nlinarith only [hx_gt, hu_pos]) (by nlinarith only [hx_hi, hu_pos]) 6
      have p2 : (1 + x * u) ^ 7 ≤ (1 + (21 / 10 : ℝ) * u) ^ 7 :=
        pow_le_pow_left₀ (by nlinarith only [hx_pos, hu_pos]) (by nlinarith only [hx_hi, hu_pos]) 7
      have hstep : (1 - u) ^ 7 * (1 + (x - 1) * u) ^ 6 * (1 + x * u) ^ 7 ≤
          (1 - u) ^ 7 * (1 + (11 / 10 : ℝ) * u) ^ 6 * (1 + (21 / 10 : ℝ) * u) ^ 7 := by
        have h12 := mul_le_mul_of_nonneg_left p1 (pow_nonneg h1mu_nn 7)
        exact mul_le_mul h12 p2 (by positivity) (by positivity)
      have hfac : (1 - u) ^ 7 * (1 + (11 / 10 : ℝ) * u) ^ 6 * (1 + (21 / 10 : ℝ) * u) ^ 7 =
          ((1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u)) ^ 6 *
          ((1 - u) * (1 + (21 / 10 : ℝ) * u)) := by
        rw [mul_pow, mul_pow]
        generalize (1 - u) = A; generalize (1 + (11 / 10 : ℝ) * u) = B
        generalize (1 + (21 / 10 : ℝ) * u) = C
        have hA : A ^ 7 = A ^ 6 * A := by rw [pow_succ]
        have hC : C ^ 7 = C ^ 6 * C := by rw [pow_succ]
        rw [hA, hC]; ring
      rwa [← hfac]
    have hcub : (1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u) ≤ 163 / 100 := by
      have ham := amgm_3 (a := (16 / 5 : ℝ) * (1 - u))
        (b := 1 + (11 / 10 : ℝ) * u) (c := 1 + (21 / 10 : ℝ) * u)
        (by linarith only [hu_lt]) (by linarith only [hu_pos]) (by linarith only [hu_pos])
      have havg : ((16 / 5 : ℝ) * (1 - u) + (1 + (11 / 10 : ℝ) * u) + (1 + (21 / 10 : ℝ) * u)) / 3 =
          26 / 15 := by ring
      rw [havg] at ham
      have hscale : ((16 / 5 : ℝ) * (1 - u)) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u) =
          (16 / 5 : ℝ) * ((1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u)) := by ring
      rw [hscale] at ham
      have hnum : (26 / 15 : ℝ) ^ 3 ≤ (16 / 5 : ℝ) * (163 / 100 : ℝ) := by norm_num
      linarith only [ham, hnum]
    have hquad : (1 - u) * (1 + (21 / 10 : ℝ) * u) ≤ 115 / 100 := by
      have hsq : 0 ≤ (42 * u - 11) ^ 2 := sq_nonneg _
      nlinarith only [hsq]
    have hcub6 : ((1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u)) ^ 6 ≤ 1884 / 100 := by
      have p3 : ((1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u)) ^ 3 ≤ 434 / 100 :=
        le_trans (pow_le_pow_left₀ (by positivity) hcub 3) (by norm_num)
      have heq : ((1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u)) ^ 6 =
          (((1 - u) * (1 + (11 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u)) ^ 3) ^ 2 := by rw [← pow_mul]
      rw [heq]; exact le_trans (pow_le_pow_left₀ (by positivity) p3 2) (by norm_num)
    have hx_num : (121 / 210 : ℝ) ^ 10 ≤ 46 / 10000 := by
      have s1 : (121 / 210 : ℝ) ≤ 58 / 100 := by norm_num
      have s2 : (121 / 210 : ℝ) ^ 2 ≤ 34 / 100 :=
        le_trans (pow_le_pow_left₀ (by norm_num) s1 2) (by norm_num)
      have heq : (121 / 210 : ℝ) ^ 10 = ((121 / 210 : ℝ) ^ 2) ^ 5 := by rw [← pow_mul]
      rw [heq]; exact le_trans (pow_le_pow_left₀ (by positivity) s2 5) (by norm_num)
    have hprod_u : (1 - u) ^ 7 * (1 + (x - 1) * u) ^ 6 * (1 + x * u) ^ 7 ≤
        (1884 / 100 : ℝ) * (115 / 100 : ℝ) :=
      le_trans hu_part (mul_le_mul hcub6 hquad (by positivity) (by norm_num))
    have hfinal : (1 : ℝ) ≤ (46 / 10000 : ℝ) * ((1884 / 100 : ℝ) * (115 / 100 : ℝ)) :=
      le_trans h1 (mul_le_mul (le_trans hx_part hx_num) hprod_u (by positivity) (by norm_num))
    exact absurd hfinal (by norm_num)

/-- Combined Section 4B bound: `minColours ![a, b, -c] > 16` forces `a/c ∉ [2/5, 21/10]` and
    `b/c ∉ [2/5, 21/10]`. -/
private lemma ratio_outside_band_of_gt_sixteen {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1)
    (hac : a ≠ c) (hbc : b ≠ c) (habc : a + b ≠ c)
    (hgt : ¬ HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 16) :
    ((a : ℝ) / (c : ℝ) < 2 / 5 ∨ (21 / 10 : ℝ) < (a : ℝ) / (c : ℝ)) ∧
    ((b : ℝ) / (c : ℝ) < 2 / 5 ∨ (21 / 10 : ℝ) < (b : ℝ) / (c : ℝ)) := by
  have hgt_swap : ¬ HasColouring ![(b : ℤ), (a : ℤ), -(c : ℤ)] 16 := by
    have hcomp : (![(a : ℤ), (b : ℤ), -(c : ℤ)]) ∘ (Equiv.swap 0 1) =
        ![(b : ℤ), (a : ℤ), -(c : ℤ)] := by ext i; fin_cases i <;> rfl
    rw [← hcomp, HasColouring.comp_equiv]; exact hgt
  have hgcd_swap : Nat.gcd (Nat.gcd b a) c = 1 := by rw [Nat.gcd_comm b a]; exact hgcd
  obtain ⟨hA0, hB0⟩ := real_farkas_of_gt_sixteen ha hb hc hgcd hac hbc habc hgt
  obtain ⟨hA0', hB0'⟩ := real_farkas_of_gt_sixteen hb ha hc hgcd_swap hbc hac (by omega) hgt_swap
  let x : ℝ := (a : ℝ) / (c : ℝ)
  let y : ℝ := (b : ℝ) / (c : ℝ)
  have hx_pos : 0 < x := by positivity
  have hy_pos : 0 < y := by positivity
  have hx_ne1 : x ≠ 1 := by
    dsimp only [x]; rw [ne_eq, div_eq_one_iff_eq (by positivity)]; exact_mod_cast hac
  have hy_ne1 : y ≠ 1 := by
    dsimp only [y]; rw [ne_eq, div_eq_one_iff_eq (by positivity)]; exact_mod_cast hbc
  have hxy_ne1 : x + y ≠ 1 := by
    dsimp only [x, y]; rw [← add_div, ne_eq, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast habc
  have hx_not_lo : ¬ ((2 / 5 : ℝ) ≤ x ∧ x < 1) := fun ⟨hlo, hlt⟩ =>
    not_mem_Ico_two_fifths_one hx_pos hy_pos hlo hlt hxy_ne1 hA0 hB0
  have hy_not_lo : ¬ ((2 / 5 : ℝ) ≤ y ∧ y < 1) := fun ⟨hlo, hlt⟩ =>
    not_mem_Ico_two_fifths_one hy_pos hx_pos hlo hlt (by rw [add_comm]; exact hxy_ne1) hA0' hB0'
  have hx_out_lo : x < 2 / 5 ∨ 1 < x := by
    rcases lt_or_ge x (2 / 5) with h | h
    · exact Or.inl h
    · rcases lt_or_gt_of_ne hx_ne1 with hlt | hgt'
      · exact absurd ⟨h, hlt⟩ hx_not_lo
      · exact Or.inr hgt'
  have hy_out_lo : y < 2 / 5 ∨ 1 < y := by
    rcases lt_or_ge y (2 / 5) with h | h
    · exact Or.inl h
    · rcases lt_or_gt_of_ne hy_ne1 with hlt | hgt'
      · exact absurd ⟨h, hlt⟩ hy_not_lo
      · exact Or.inr hgt'
  have hx_final : x < 2 / 5 ∨ 21 / 10 < x := by
    rcases hx_out_lo with h | hgt'
    · exact Or.inl h
    · by_contra hle
      push Not at hle
      exact not_mem_Ioc_one_twentyone_tenths hy_pos hgt' hle.2 hy_out_lo hA0 hB0
  have hy_final : y < 2 / 5 ∨ 21 / 10 < y := by
    rcases hy_out_lo with h | hgt'
    · exact Or.inl h
    · by_contra hle
      push Not at hle
      exact not_mem_Ioc_one_twentyone_tenths hx_pos hgt' hle.2 hx_out_lo hA0' hB0'
  exact ⟨hx_final, hy_final⟩

/-! ### Section 5: Constructive 2-Case Archimedean 16-Colouring -/

/-- Real log-interval 16-colouring: if `s > 0` and integers `u₀, v₀` separate `(a/c) * exp(u/s)`
    and `(b/c) * exp(v/s)` across `1` with margin `R = exp(1 / (16 * s))`, then
    `⌊16 * s * log n⌋ mod 16` avoids all monochromatic solutions to `a x + b y = c z`. -/
private lemma hasColouring_sixteen_of_real_log_interval {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {s : ℝ} (hs : 0 < s) (u₀ v₀ : ℤ)
    (hu_lo : (u₀ : ℝ) + 1 / 16 ≤ s * Real.log ((a : ℝ) / c))
    (hu_hi : s * Real.log ((a : ℝ) / c) + s * Real.log 2 ≤ (u₀ : ℝ) + 1 - 1 / 16)
    (hv_lo : (v₀ : ℝ) + 1 / 16 ≤ s * Real.log ((b : ℝ) / c))
    (hv_hi : s * Real.log ((b : ℝ) / c) + s * Real.log 2 ≤ (v₀ : ℝ) + 1 - 1 / 16) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 16 := by
  let col : ℕ → Fin 16 := fun n =>
    if 0 < n then
      ⟨(Int.floor (16 * s * Real.log (n : ℝ)) % 16).toNat, by
        have hlt := Int.emod_lt_of_pos (Int.floor (16 * s * Real.log (n : ℝ))) (by decide : (0 : ℤ) < 16)
        have hnn := Int.emod_nonneg (Int.floor (16 * s * Real.log (n : ℝ))) (by decide : (16 : ℤ) ≠ 0)
        omega⟩
    else ⟨0, by decide⟩
  refine ⟨col, fun x hx hc_eq hsum => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, neg_mul] at hsum
  have heq : (a : ℝ) * (x 0 : ℝ) + (b : ℝ) * (x 1 : ℝ) = (c : ℝ) * (x 2 : ℝ) := by
    have : (a : ℤ) * (x 0 : ℤ) + (b : ℤ) * (x 1 : ℤ) = (c : ℤ) * (x 2 : ℤ) := by omega
    exact_mod_cast this
  let k : Fin 3 → ℤ := fun i => Int.floor (16 * s * Real.log (x i : ℝ))
  have hmod : ∀ i j : Fin 3, k i % 16 = k j % 16 := by
    intro i j
    have hv := congrArg Fin.val (hc_eq i j)
    simp only [col, if_pos (hx i), if_pos (hx j)] at hv
    have hnn_i := Int.emod_nonneg (k i) (by decide : (16 : ℤ) ≠ 0)
    have hnn_j := Int.emod_nonneg (k j) (by decide : (16 : ℤ) ≠ 0)
    dsimp only [k]
    omega
  have hdiff_mod : ∀ i j : Fin 3, ∃ m : ℤ, k i - k j = 16 * m := by
    intro i j
    have h := hmod i j
    refine ⟨(k i - k j) / 16, ?_⟩
    omega
  have hlog_band : ∀ i : Fin 3,
      ∃ m : ℤ, (m : ℝ) - 1 / 16 < s * Real.log ((x 2 : ℝ) / (x i : ℝ)) ∧
        s * Real.log ((x 2 : ℝ) / (x i : ℝ)) < (m : ℝ) + 1 / 16 := by
    intro i
    obtain ⟨m, hm⟩ := hdiff_mod 2 i
    refine ⟨m, ?_, ?_⟩
    · have h2lo : (k 2 : ℝ) ≤ 16 * s * Real.log (x 2 : ℝ) := Int.floor_le _
      have hihi : 16 * s * Real.log (x i : ℝ) < (k i : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiff : (k 2 : ℝ) - (k i : ℝ) = 16 * (m : ℝ) := by exact_mod_cast hm
      have hlog : Real.log ((x 2 : ℝ) / (x i : ℝ)) = Real.log (x 2 : ℝ) - Real.log (x i : ℝ) :=
        Real.log_div (ne_of_gt (Nat.cast_pos.mpr (hx 2))) (ne_of_gt (Nat.cast_pos.mpr (hx i)))
      rw [hlog]; linarith
    · have h2hi : 16 * s * Real.log (x 2 : ℝ) < (k 2 : ℝ) + 1 := Int.lt_floor_add_one _
      have hilo : (k i : ℝ) ≤ 16 * s * Real.log (x i : ℝ) := Int.floor_le _
      have hdiff : (k 2 : ℝ) - (k i : ℝ) = 16 * (m : ℝ) := by exact_mod_cast hm
      have hlog : Real.log ((x 2 : ℝ) / (x i : ℝ)) = Real.log (x 2 : ℝ) - Real.log (x i : ℝ) :=
        Real.log_div (ne_of_gt (Nat.cast_pos.mpr (hx 2))) (ne_of_gt (Nat.cast_pos.mpr (hx i)))
      rw [hlog]; linarith
  have h16_sep : ∀ (w : ℤ) (r : ℝ),
      (w : ℝ) + 1 / 16 ≤ r → r + s * Real.log 2 ≤ (w : ℝ) + 1 - 1 / 16 →
      ∀ (m : ℤ) (t : ℝ), r ≤ t → t ≤ r + s * Real.log 2 →
      (m : ℝ) - 1 / 16 < t → t < (m : ℝ) + 1 / 16 → False := by
    intro w r hlo hhi m t ht1 ht2 hm1 hm2
    have hlt1 : (w : ℝ) < (m : ℝ) := by linarith
    have hlt2 : (m : ℝ) < (w : ℝ) + 1 := by linarith
    have hw1 : w < m := Int.cast_lt.mp hlt1
    have hw2 : m < w + 1 := Int.cast_lt.mp (by exact_mod_cast hlt2)
    omega
  have ha_pos : (0 : ℝ) < a := by positivity
  have hb_pos : (0 : ℝ) < b := by positivity
  have hc_pos : (0 : ℝ) < c := by positivity
  have hx0_pos : (0 : ℝ) < x 0 := Nat.cast_pos.mpr (hx 0)
  have hx1_pos : (0 : ℝ) < x 1 := Nat.cast_pos.mpr (hx 1)
  have hx2_pos : (0 : ℝ) < x 2 := Nat.cast_pos.mpr (hx 2)
  rcases le_total ((a : ℝ) * x 0) ((b : ℝ) * x 1) with hle | hle
  · obtain ⟨m, hm1, hm2⟩ := hlog_band 1
    have hlow : (b : ℝ) / c ≤ (x 2 : ℝ) / (x 1 : ℝ) := by
      rw [div_le_div_iff₀ hc_pos hx1_pos]; nlinarith
    have hhigh : (x 2 : ℝ) / (x 1 : ℝ) ≤ 2 * ((b : ℝ) / c) := by
      rw [div_le_iff₀ hx1_pos]
      have : (c : ℝ) * (x 2 : ℝ) ≤ 2 * ((b : ℝ) * (x 1 : ℝ)) := by linarith
      have hdiv := div_le_div_of_nonneg_right this (le_of_lt hc_pos)
      have hl : (c : ℝ) * (x 2 : ℝ) / (c : ℝ) = (x 2 : ℝ) := by field_simp [ne_of_gt hc_pos]
      have hr : 2 * ((b : ℝ) * (x 1 : ℝ)) / (c : ℝ) = 2 * ((b : ℝ) / (c : ℝ)) * (x 1 : ℝ) := by ring
      linarith
    have ht1 : s * Real.log ((b : ℝ) / c) ≤ s * Real.log ((x 2 : ℝ) / (x 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlow) (le_of_lt hs)
    have ht2 : s * Real.log ((x 2 : ℝ) / (x 1 : ℝ)) ≤
        s * Real.log ((b : ℝ) / c) + s * Real.log 2 := by
      have hlog := Real.log_le_log (by positivity) hhigh
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      have := mul_le_mul_of_nonneg_left hlog (le_of_lt hs)
      linarith
    exact h16_sep v₀ (s * Real.log ((b : ℝ) / c)) hv_lo hv_hi m _ ht1 ht2 hm1 hm2
  · obtain ⟨m, hm1, hm2⟩ := hlog_band 0
    have hlow : (a : ℝ) / c ≤ (x 2 : ℝ) / (x 0 : ℝ) := by
      rw [div_le_div_iff₀ hc_pos hx0_pos]; nlinarith
    have hhigh : (x 2 : ℝ) / (x 0 : ℝ) ≤ 2 * ((a : ℝ) / c) := by
      rw [div_le_iff₀ hx0_pos]
      have : (c : ℝ) * (x 2 : ℝ) ≤ 2 * ((a : ℝ) * (x 0 : ℝ)) := by linarith
      have hdiv := div_le_div_of_nonneg_right this (le_of_lt hc_pos)
      have hl : (c : ℝ) * (x 2 : ℝ) / (c : ℝ) = (x 2 : ℝ) := by field_simp [ne_of_gt hc_pos]
      have hr : 2 * ((a : ℝ) * (x 0 : ℝ)) / (c : ℝ) = 2 * ((a : ℝ) / (c : ℝ)) * (x 0 : ℝ) := by ring
      linarith
    have ht1 : s * Real.log ((a : ℝ) / c) ≤ s * Real.log ((x 2 : ℝ) / (x 0 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlow) (le_of_lt hs)
    have ht2 : s * Real.log ((x 2 : ℝ) / (x 0 : ℝ)) ≤
        s * Real.log ((a : ℝ) / c) + s * Real.log 2 := by
      have hlog := Real.log_le_log (by positivity) hhigh
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      have := mul_le_mul_of_nonneg_left hlog (le_of_lt hs)
      linarith
    exact h16_sep u₀ (s * Real.log ((a : ℝ) / c)) hu_lo hu_hi m _ ht1 ht2 hm1 hm2

/-- Elementary bound `Real.log 2 < 7 / 10` using only `Real.add_one_le_exp` + 6 tiny squarings. -/
private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (647 / 640 : ℝ) ≤ Real.exp (7 / 640) := by
    have := Real.add_one_le_exp (7 / 640 : ℝ); linarith
  have h2 : (102199 / 100000 : ℝ) ≤ Real.exp (7 / 320) := by
    have heq : Real.exp (7 / 640) ^ 2 = Real.exp (7 / 320) := by rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
  have h4 : (52223 / 50000 : ℝ) ≤ Real.exp (7 / 160) := by
    have heq : Real.exp (7 / 320) ^ 2 = Real.exp (7 / 160) := by rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 2)
  have h8 : (109089 / 100000 : ℝ) ≤ Real.exp (7 / 80) := by
    have heq : Real.exp (7 / 160) ^ 2 = Real.exp (7 / 80) := by rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 2)
  have h16 : (29751 / 25000 : ℝ) ≤ Real.exp (7 / 40) := by
    have heq : Real.exp (7 / 80) ^ 2 = Real.exp (7 / 40) := by rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h8 2)
  have h32 : (141619 / 100000 : ℝ) ≤ Real.exp (7 / 20) := by
    have heq : Real.exp (7 / 40) ^ 2 = Real.exp (7 / 20) := by rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h16 2)
  have h64 : (2 : ℝ) < Real.exp (7 / 10) := by
    have heq : Real.exp (7 / 20) ^ 2 = Real.exp (7 / 10) := by rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h32 2)
  exact h64

/-- Elementary bound `7 / 10 < Real.log (21 / 10)` using only `Real.add_one_le_exp` + 5 squarings. -/
private lemma seven_tenths_lt_log_twentyone_tenths : (7 / 10 : ℝ) < Real.log (21 / 10) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (313 / 320 : ℝ) ≤ Real.exp (-(7 / 320 : ℝ)) := by
    have := Real.add_one_le_exp (-(7 / 320 : ℝ)); linarith
  have h2 : (9567 / 10000 : ℝ) ≤ Real.exp (-(7 / 160 : ℝ)) := by
    have heq : Real.exp (-(7 / 320 : ℝ)) ^ 2 = Real.exp (-(7 / 160 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
  have h4 : (572 / 625 : ℝ) ≤ Real.exp (-(7 / 80 : ℝ)) := by
    have heq : Real.exp (-(7 / 160 : ℝ)) ^ 2 = Real.exp (-(7 / 80 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 2)
  have h8 : (67 / 80 : ℝ) ≤ Real.exp (-(7 / 40 : ℝ)) := by
    have heq : Real.exp (-(7 / 80 : ℝ)) ^ 2 = Real.exp (-(7 / 40 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 2)
  have h16 : (3507 / 5000 : ℝ) ≤ Real.exp (-(7 / 20 : ℝ)) := by
    have heq : Real.exp (-(7 / 40 : ℝ)) ^ 2 = Real.exp (-(7 / 20 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h8 2)
  have hgt : (10 / 21 : ℝ) < Real.exp (-(7 / 10 : ℝ)) := by
    have heq : Real.exp (-(7 / 20 : ℝ)) ^ 2 = Real.exp (-(7 / 10 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h16 2)
  rw [Real.exp_neg] at hgt
  have hpos : 0 < Real.exp (7 / 10) := Real.exp_pos _
  rw [inv_eq_one_div, lt_div_iff₀ hpos] at hgt
  linarith

/-- Elementary bound `91 / 100 < Real.log (5 / 2)` using only `Real.add_one_le_exp` + 7 squarings. -/
private lemma ninetyone_100_lt_log_five_halves : (91 / 100 : ℝ) < Real.log (5 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (12709 / 12800 : ℝ) ≤ Real.exp (-(91 / 12800 : ℝ)) := by
    have := Real.add_one_le_exp (-(91 / 12800 : ℝ)); linarith
  have h2 : (98583 / 100000 : ℝ) ≤ Real.exp (-(91 / 6400 : ℝ)) := by
    have heq : Real.exp (-(91 / 12800 : ℝ)) ^ 2 = Real.exp (-(91 / 6400 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
  have h4 : (48593 / 50000 : ℝ) ≤ Real.exp (-(91 / 3200 : ℝ)) := by
    have heq : Real.exp (-(91 / 6400 : ℝ)) ^ 2 = Real.exp (-(91 / 3200 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 2)
  have h8 : (94451 / 100000 : ℝ) ≤ Real.exp (-(91 / 1600 : ℝ)) := by
    have heq : Real.exp (-(91 / 3200 : ℝ)) ^ 2 = Real.exp (-(91 / 1600 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 2)
  have h16 : (89209 / 100000 : ℝ) ≤ Real.exp (-(91 / 800 : ℝ)) := by
    have heq : Real.exp (-(91 / 1600 : ℝ)) ^ 2 = Real.exp (-(91 / 800 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h8 2)
  have h32 : (39791 / 50000 : ℝ) ≤ Real.exp (-(91 / 400 : ℝ)) := by
    have heq : Real.exp (-(91 / 800 : ℝ)) ^ 2 = Real.exp (-(91 / 400 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h16 2)
  have h64 : (15833 / 25000 : ℝ) ≤ Real.exp (-(91 / 200 : ℝ)) := by
    have heq : Real.exp (-(91 / 400 : ℝ)) ^ 2 = Real.exp (-(91 / 200 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h32 2)
  have hgt : (2 / 5 : ℝ) < Real.exp (-(91 / 100 : ℝ)) := by
    have heq : Real.exp (-(91 / 200 : ℝ)) ^ 2 = Real.exp (-(91 / 100 : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [← heq]; exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h64 2)
  rw [Real.exp_neg] at hgt
  have hpos : 0 < Real.exp (91 / 100) := Real.exp_pos _
  rw [inv_eq_one_div, lt_div_iff₀ hpos] at hgt
  linarith

/-- Constructive interval fractional-part selector (zero measure theory). -/
private lemma exists_mem_Icc_fract_mem_Icc {A B p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) (hlen : 1 - (q - p) ≤ B - A) :
    ∃ t : ℝ, A ≤ t ∧ t ≤ B ∧ p ≤ Int.fract t ∧ Int.fract t ≤ q := by
  let n : ℤ := Int.floor A
  have hn_le : (n : ℝ) ≤ A := Int.floor_le A
  have hn_lt : A < (n : ℝ) + 1 := Int.lt_floor_add_one A
  by_cases hA : A ≤ (n : ℝ) + q
  · let t := max A ((n : ℝ) + p)
    have ht_geA : A ≤ t := le_max_left _ _
    have ht_gep : (n : ℝ) + p ≤ t := le_max_right _ _
    have ht_leq : t ≤ (n : ℝ) + q := max_le hA (by linarith)
    have ht_leB : t ≤ B := max_le (by linarith) (by linarith)
    have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    refine ⟨t, ht_geA, ht_leB, ?_, ?_⟩ <;> (rw [Int.fract, hfl]; linarith)
  · push Not at hA
    let t := ((n + 1 : ℤ) : ℝ) + p
    have ht_geA : A ≤ t := by push_cast [t]; linarith
    have ht_leB : t ≤ B := by push_cast [t]; linarith
    have hfl : Int.floor t = n + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast [t]; linarith, by push_cast [t]; linarith⟩
    refine ⟨t, ht_geA, ht_leB, ?_, ?_⟩ <;> (rw [Int.fract, hfl]; dsimp only [t]; push_cast; linarith)

/-- Helper: if `s > 0` puts both `Int.fract (s * log x)` and `Int.fract (s * log y)` in
    `[1/16, 1 - 1/16 - s * log 2]`, then `minColours ![a, b, -c] ≤ 16`. -/
private lemma hasColouring_sixteen_of_safe_scale {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {s : ℝ} (hs : 0 < s)
    (hx1 : (1 / 16 : ℝ) ≤ Int.fract (s * Real.log ((a : ℝ) / c)))
    (hx2 : Int.fract (s * Real.log ((a : ℝ) / c)) ≤ 1 - 1 / 16 - s * Real.log 2)
    (hy1 : (1 / 16 : ℝ) ≤ Int.fract (s * Real.log ((b : ℝ) / c)))
    (hy2 : Int.fract (s * Real.log ((b : ℝ) / c)) ≤ 1 - 1 / 16 - s * Real.log 2) :
    HasColouring ![(a : ℤ), (b : ℤ), -(c : ℤ)] 16 := by
  refine hasColouring_sixteen_of_real_log_interval ha hb hc hs
    (Int.floor (s * Real.log ((a : ℝ) / c))) (Int.floor (s * Real.log ((b : ℝ) / c))) ?_ ?_ ?_ ?_
  · have h := Int.fract_add_floor (s * Real.log ((a : ℝ) / c)); linarith
  · have h := Int.fract_add_floor (s * Real.log ((a : ℝ) / c)); linarith
  · have h := Int.fract_add_floor (s * Real.log ((b : ℝ) / c)); linarith
  · have h := Int.fract_add_floor (s * Real.log ((b : ℝ) / c)); linarith

/-- Helper: `Int.fract (-t) = 1 - Int.fract t` when `0 < Int.fract t`. -/
private lemma fract_neg_of_pos {t : ℝ} (hpos : 0 < Int.fract t) : Int.fract (-t) = 1 - Int.fract t := by
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  let n : ℤ := Int.floor t
  have hfl : Int.floor (-t) = -n - 1 := by
    apply Int.floor_eq_iff.mpr
    have hfr : Int.fract t = t - (n : ℝ) := rfl
    push_cast; constructor <;> linarith
  have hfr_neg : Int.fract (-t) = -t - ((Int.floor (-t) : ℤ) : ℝ) := rfl
  have hfr_t : Int.fract t = t - (n : ℝ) := rfl
  rw [hfr_neg, hfl, hfr_t]; push_cast; ring

/-- **Constructive 2-Case Archimedean Lemma for `K = 16`:**
    Given `lx, ly : ℝ` with `|lx| ≤ |ly|`, each satisfying `L ≥ 7/10` if `L ≥ 0` and
    `L ≤ -91/100` if `L < 0`, there exists `s > 0` putting both `Int.fract (s * lx)` and
    `Int.fract (s * ly)` inside `[1/16, 1 - 1/16 - s * log 2]`. -/
private lemma exists_safe_scale_ordered_sixteen {lx ly : ℝ}
    (hx : (lx < 0 ∧ (91 / 100 : ℝ) ≤ -lx) ∨ (0 ≤ lx ∧ (7 / 10 : ℝ) ≤ lx))
    (hy : (ly < 0 ∧ (91 / 100 : ℝ) ≤ -ly) ∨ (0 ≤ ly ∧ (7 / 10 : ℝ) ≤ ly))
    (hxy : |lx| ≤ |ly|) :
    ∃ s : ℝ, 0 < s ∧
      (1 / 16 : ℝ) ≤ Int.fract (s * lx) ∧ Int.fract (s * lx) ≤ 1 - 1 / 16 - s * Real.log 2 ∧
      (1 / 16 : ℝ) ≤ Int.fract (s * ly) ∧ Int.fract (s * ly) ≤ 1 - 1 / 16 - s * Real.log 2 := by
  let v₁ := |lx|
  let v₂ := |ly|
  have hv₁ : (7 / 10 : ℝ) ≤ v₁ := by
    dsimp only [v₁]
    rcases hx with ⟨hlt, hge⟩ | ⟨hnn, hge⟩
    · rw [abs_of_neg hlt]; linarith only [hge]
    · rw [abs_of_nonneg hnn]; exact hge
  have hv₂ : v₁ ≤ v₂ := hxy
  have hv₁_pos : 0 < v₁ := by linarith only [hv₁]
  have hv₂_pos : 0 < v₂ := by linarith only [hv₁_pos, hv₂]
  have hlog2_lt : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Sign-aware single-variable checker for `s > 0`:
  have hcheck : ∀ (s L : ℝ), 0 < s →
      ((L < 0 ∧ (91 / 100 : ℝ) ≤ -L) ∨ (0 ≤ L ∧ (7 / 10 : ℝ) ≤ L)) →
      (L ≥ 0 → (1 / 16 : ℝ) ≤ s * L ∧ s * (L + 7 / 10) ≤ 15 / 16) →
      (L < 0 → (1 / 16 : ℝ) ≤ s * (-L - 7 / 10) ∧ s * (-L) ≤ 15 / 16) →
      (1 / 16 : ℝ) ≤ Int.fract (s * L) ∧ Int.fract (s * L) ≤ 1 - 1 / 16 - s * Real.log 2 := by
    intro s L hs hL hpos_b hneg_b
    have hsl : s * Real.log 2 < s * (7 / 10) := mul_lt_mul_of_pos_left hlog2_lt hs
    rcases hL with ⟨hlt, _⟩ | ⟨hnn, _⟩
    · obtain ⟨h1, h2⟩ := hneg_b hlt
      have hfl0 : Int.floor (s * (-L)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by rw [Int.cast_zero]; linarith only [h1, hs],
          by rw [Int.cast_zero]; linarith only [h2]⟩
      have hfr : Int.fract (s * (-L)) = s * (-L) := by rw [Int.fract, hfl0, Int.cast_zero, sub_zero]
      have hfr_pos : 0 < Int.fract (s * (-L)) := by rw [hfr]; linarith only [h1, hs]
      have hneg : s * L = -(s * (-L)) := by ring
      rw [hneg, fract_neg_of_pos hfr_pos, hfr]
      exact ⟨by linarith only [h2], by linarith only [h1, hsl]⟩
    · obtain ⟨h1, h2⟩ := hpos_b hnn
      have hfl0 : Int.floor (s * L) = 0 :=
        Int.floor_eq_iff.mpr ⟨by rw [Int.cast_zero]; linarith only [h1],
          by rw [Int.cast_zero]; linarith only [h2, hs]⟩
      have hfr : Int.fract (s * L) = s * L := by rw [Int.fract, hfl0, Int.cast_zero, sub_zero]
      rw [hfr]
      exact ⟨h1, by linarith only [h2, hsl]⟩
  by_cases hratio : v₂ ≤ 2 * v₁
  · -- Case 1: 1 ≤ v₂ / v₁ ≤ 2. Single unified formula `s = (15/16) / (v₂ + 7/10)` works for ALL 4 sign combos!
    let s := (15 / 16 : ℝ) / (v₂ + 7 / 10)
    have hden_pos : 0 < v₂ + 7 / 10 := by linarith only [hv₂_pos]
    have hs : 0 < s := by positivity
    have hs_den : s * (v₂ + 7 / 10) = 15 / 16 := div_mul_cancel₀ (15 / 16 : ℝ) (ne_of_gt hden_pos)
    have hx_ok : (1 / 16 : ℝ) ≤ Int.fract (s * lx) ∧ Int.fract (s * lx) ≤ 1 - 1 / 16 - s * Real.log 2 := by
      refine hcheck s lx hs hx ?_ ?_
      · intro hnn
        have hv1_eq : v₁ = lx := abs_of_nonneg hnn
        constructor
        · dsimp only [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
          rw [← hv1_eq]; linarith only [hratio, hv₁]
        · have : lx + 7 / 10 ≤ v₂ + 7 / 10 := by linarith only [hv1_eq, hv₂]
          have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hs)
          linarith only [hmul, hs_den]
      · intro hlt
        have hv1_eq : v₁ = -lx := abs_of_neg hlt
        have hv1_91 : (91 / 100 : ℝ) ≤ v₁ := by
          rcases hx with ⟨_, hge⟩ | ⟨hnn, _⟩
          · rwa [hv1_eq]
          · linarith only [hlt, hnn]
        constructor
        · dsimp only [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
          rw [← hv1_eq]; linarith only [hratio, hv1_91]
        · have : -lx ≤ v₂ + 7 / 10 := by linarith only [hv1_eq, hv₂]
          have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hs)
          linarith only [hmul, hs_den]
    have hy_ok : (1 / 16 : ℝ) ≤ Int.fract (s * ly) ∧ Int.fract (s * ly) ≤ 1 - 1 / 16 - s * Real.log 2 := by
      refine hcheck s ly hs hy ?_ ?_
      · intro hnn
        have hv2_eq : v₂ = ly := abs_of_nonneg hnn
        constructor
        · dsimp only [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
          rw [← hv2_eq]; linarith only [hv₁, hv₂]
        · rw [← hv2_eq]; exact le_of_eq hs_den
      · intro hlt
        have hv2_eq : v₂ = -ly := abs_of_neg hlt
        have hv2_91 : (91 / 100 : ℝ) ≤ v₂ := by
          rcases hy with ⟨_, hge⟩ | ⟨hnn, _⟩
          · rwa [hv2_eq]
          · linarith only [hlt, hnn]
        constructor
        · dsimp only [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
          rw [← hv2_eq]; linarith only [hv2_91]
        · have : -ly ≤ v₂ + 7 / 10 := by linarith only [hv2_eq]
          have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hs)
          linarith only [hmul, hs_den]
    exact ⟨s, hs, hx_ok.1, hx_ok.2, hy_ok.1, hy_ok.2⟩
  · -- Case 2: v₂ > 2 * v₁. Pick `s ∈ [s_lo, s_hi]` making `ly` safe via `exists_mem_Icc_fract_mem_Icc`.
    push Not at hratio
    have hpick_y : ∀ (s_lo s_hi : ℝ), 0 < s_lo → s_lo ≤ s_hi →
        (1 / 16 : ℝ) + s_hi * (7 / 10) < 1 - 1 / 16 →
        (2 / 16 : ℝ) + s_hi * (7 / 10) ≤ (s_hi - s_lo) * v₂ →
        ∃ s : ℝ, s_lo ≤ s ∧ s ≤ s_hi ∧
          (1 / 16 : ℝ) ≤ Int.fract (s * ly) ∧ Int.fract (s * ly) ≤ 1 - 1 / 16 - s * Real.log 2 := by
      intro s_lo s_hi hs_lo hle hgap hspan
      let A := s_lo * v₂
      let B := s_hi * v₂
      rcases le_or_gt 0 ly with hly | hly
      · let p : ℝ := 1 / 16
        let q : ℝ := 1 - 1 / 16 - s_hi * (7 / 10)
        obtain ⟨t, htA, htB, htp, htq⟩ := exists_mem_Icc_fract_mem_Icc
          (A := A) (B := B) (p := p) (q := q)
          (by norm_num) (by dsimp only [p, q]; linarith only [hgap])
          (by dsimp only [q]; linarith only [hs_lo, hle])
          (by dsimp only [A, B, p, q]; linarith only [hspan])
        let s := t / v₂
        have hs_lo' : s_lo ≤ s := by dsimp only [s, A] at *; rw [le_div_iff₀ hv₂_pos]; exact htA
        have hs_hi' : s ≤ s_hi := by dsimp only [s, B] at *; rw [div_le_iff₀ hv₂_pos]; exact htB
        have hst : s * ly = t := by
          have hly_pos : 0 < ly := by dsimp only [v₂] at hv₂_pos; rwa [abs_of_nonneg hly] at hv₂_pos
          dsimp only [s, v₂]; rw [abs_of_nonneg hly]
          exact div_mul_cancel₀ t (ne_of_gt hly_pos)
        have hsl_le : s * Real.log 2 ≤ s_hi * (7 / 10) :=
          mul_le_mul hs_hi' (le_of_lt hlog2_lt) (le_of_lt hlog2_pos) (by linarith only [hs_lo, hle])
        refine ⟨s, hs_lo', hs_hi', ?_, ?_⟩
        · rw [hst]; exact htp
        · rw [hst]; dsimp only [q] at htq; linarith only [htq, hsl_le]
      · let p : ℝ := 1 / 16 + s_hi * (7 / 10)
        let q : ℝ := 1 - 1 / 16
        obtain ⟨t, htA, htB, htp, htq⟩ := exists_mem_Icc_fract_mem_Icc
          (A := A) (B := B) (p := p) (q := q)
          (by dsimp only [p]; linarith only [hs_lo, hle])
          (by dsimp only [p, q]; linarith only [hgap]) (by norm_num)
          (by dsimp only [A, B, p, q]; linarith only [hspan])
        let s := t / v₂
        have hs_lo' : s_lo ≤ s := by dsimp only [s, A] at *; rw [le_div_iff₀ hv₂_pos]; exact htA
        have hs_hi' : s ≤ s_hi := by dsimp only [s, B] at *; rw [div_le_iff₀ hv₂_pos]; exact htB
        have hst : s * ly = -t := by
          have hv2_eq : v₂ = -ly := abs_of_neg hly
          dsimp only [s]; rw [hv2_eq]; field_simp [ne_of_lt hly]
        have hfr_pos : 0 < Int.fract t := lt_of_lt_of_le (by dsimp only [p]; linarith only [hs_lo, hle]) htp
        have hsl_le : s * Real.log 2 ≤ s_hi * (7 / 10) :=
          mul_le_mul hs_hi' (le_of_lt hlog2_lt) (le_of_lt hlog2_pos) (by linarith only [hs_lo, hle])
        refine ⟨s, hs_lo', hs_hi', ?_, ?_⟩
        · rw [hst, fract_neg_of_pos hfr_pos]; dsimp only [q] at htq; linarith only [htq]
        · rw [hst, fract_neg_of_pos hfr_pos]; dsimp only [p] at htp; linarith only [htp, hsl_le]
    rcases hx with ⟨hlx, hv1_91'⟩ | ⟨hlx, hv1_70'⟩
    · -- Subcase 2b: lx < 0 (v₁ = -lx ≥ 91/100)
      have hv1_eq : v₁ = -lx := abs_of_neg hlx
      have hv1_91 : (91 / 100 : ℝ) ≤ v₁ := by rwa [hv1_eq]
      let s_lo := (1 / 16 : ℝ) / (v₁ - 7 / 10)
      let s_hi := (15 / 16 : ℝ) / v₁
      have hv_sub_pos : 0 < v₁ - 7 / 10 := by linarith only [hv1_91]
      have hs_lo : 0 < s_lo := by positivity
      have hs_hi_le : s_hi ≤ (15 / 16 : ℝ) / (91 / 100) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv1_91
      have hs_le : s_lo ≤ s_hi := by
        dsimp only [s_lo, s_hi]
        rw [div_le_div_iff₀ hv_sub_pos hv₁_pos]; linarith only [hv1_91]
      have hspan_v1 : (15 / 16 : ℝ) - (1 / 16 : ℝ) * (91 / 100) / (91 / 100 - 7 / 10) ≤
          (s_hi - s_lo) * v₁ := by
        have h2 : s_hi * v₁ = 15 / 16 := div_mul_cancel₀ (15 / 16 : ℝ) (ne_of_gt hv₁_pos)
        have h1 : s_lo * v₁ ≤ (1 / 16 : ℝ) * (91 / 100) / (91 / 100 - 7 / 10) := by
          dsimp only [s_lo]
          rw [div_mul_eq_mul_div (1 / 16 : ℝ) (v₁ - 7 / 10) v₁,
            div_le_div_iff₀ hv_sub_pos (by norm_num)]
          linarith only [hv1_91]
        linarith only [h1, h2]
      have hspan : (2 / 16 : ℝ) + s_hi * (7 / 10) ≤ (s_hi - s_lo) * v₂ := by
        have h1 : 2 * ((s_hi - s_lo) * v₁) ≤ (s_hi - s_lo) * v₂ := by
          have hd : (0 : ℝ) ≤ s_hi - s_lo := by linarith only [hs_le]
          have := mul_le_mul_of_nonneg_left (le_of_lt hratio) hd
          linarith only [this]
        have hnum : (2 / 16 : ℝ) + (15 / 16 : ℝ) / (91 / 100) * (7 / 10) ≤
            2 * ((15 / 16 : ℝ) - (1 / 16 : ℝ) * (91 / 100) / (91 / 100 - 7 / 10)) := by norm_num
        linarith only [hs_hi_le, hspan_v1, h1, hnum]
      obtain ⟨s, hs1, hs2, hy1, hy2⟩ := hpick_y s_lo s_hi hs_lo hs_le
        (by linarith only [hs_hi_le]) hspan
      have hs : 0 < s := lt_of_lt_of_le hs_lo hs1
      have h1 : (1 / 16 : ℝ) ≤ s * (v₁ - 7 / 10) := by
        have := mul_le_mul_of_nonneg_right hs1 (le_of_lt hv_sub_pos)
        have hlo_eq : s_lo * (v₁ - 7 / 10) = 1 / 16 := div_mul_cancel₀ (1 / 16 : ℝ) (ne_of_gt hv_sub_pos)
        linarith only [this, hlo_eq]
      have h2 : s * v₁ ≤ 15 / 16 := by
        have := mul_le_mul_of_nonneg_right hs2 (le_of_lt hv₁_pos)
        have hhi_eq : s_hi * v₁ = 15 / 16 := div_mul_cancel₀ (15 / 16 : ℝ) (ne_of_gt hv₁_pos)
        linarith only [this, hhi_eq]
      have hsl_lt : s * Real.log 2 < s * (7 / 10) := mul_lt_mul_of_pos_left hlog2_lt hs
      have hfl0 : Int.floor (s * v₁) = 0 :=
        Int.floor_eq_iff.mpr ⟨by rw [Int.cast_zero]; linarith only [h1, hs],
          by rw [Int.cast_zero]; linarith only [h2]⟩
      have hfr_v1 : Int.fract (s * v₁) = s * v₁ := by rw [Int.fract, hfl0, Int.cast_zero, sub_zero]
      have hfr_pos : 0 < Int.fract (s * v₁) := by rw [hfr_v1]; linarith only [h1, hs]
      have hs_lx : s * lx = -(s * v₁) := by rw [hv1_eq]; ring
      refine ⟨s, hs, ?_, ?_, hy1, hy2⟩
      · rw [hs_lx, fract_neg_of_pos hfr_pos, hfr_v1]; linarith only [h2]
      · rw [hs_lx, fract_neg_of_pos hfr_pos, hfr_v1]; linarith only [h1, hsl_lt]
    · -- Subcase 2a: lx ≥ 0 (v₁ = lx ≥ 7/10)
      have hv1_eq : v₁ = lx := abs_of_nonneg hlx
      let s_lo := (1 / 16 : ℝ) / v₁
      let s_hi := (15 / 16 : ℝ) / (v₁ + 7 / 10)
      have hs_lo : 0 < s_lo := by positivity
      have hs_hi_le : s_hi ≤ (15 / 16 : ℝ) / (7 / 10 + 7 / 10) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hv₁])
      have hs_le : s_lo ≤ s_hi := by
        dsimp only [s_lo, s_hi]
        rw [div_le_div_iff₀ hv₁_pos (by linarith only [hv₁])]; linarith only [hv₁]
      have hspan_v1 : (15 / 16 : ℝ) * (7 / 10) / (7 / 10 + 7 / 10) - 1 / 16 ≤
          (s_hi - s_lo) * v₁ := by
        have h1 : s_lo * v₁ = 1 / 16 := div_mul_cancel₀ (1 / 16 : ℝ) (ne_of_gt hv₁_pos)
        have h2 : (15 / 16 : ℝ) * (7 / 10) / (7 / 10 + 7 / 10) ≤ s_hi * v₁ := by
          dsimp only [s_hi]
          rw [div_mul_eq_mul_div (15 / 16 : ℝ) (v₁ + 7 / 10) v₁,
            div_le_div_iff₀ (by norm_num) (by linarith only [hv₁])]
          linarith only [hv₁]
        linarith only [h1, h2]
      have hspan : (2 / 16 : ℝ) + s_hi * (7 / 10) ≤ (s_hi - s_lo) * v₂ := by
        have h1 : 2 * ((s_hi - s_lo) * v₁) ≤ (s_hi - s_lo) * v₂ := by
          have hd : (0 : ℝ) ≤ s_hi - s_lo := by linarith only [hs_le]
          have := mul_le_mul_of_nonneg_left (le_of_lt hratio) hd
          linarith only [this]
        have hnum : (2 / 16 : ℝ) + (15 / 16 : ℝ) / (7 / 10 + 7 / 10) * (7 / 10) ≤
            2 * ((15 / 16 : ℝ) * (7 / 10) / (7 / 10 + 7 / 10) - 1 / 16) := by norm_num
        linarith only [hs_hi_le, hspan_v1, h1, hnum]
      obtain ⟨s, hs1, hs2, hy1, hy2⟩ := hpick_y s_lo s_hi hs_lo hs_le
        (by linarith only [hs_hi_le]) hspan
      have hs : 0 < s := lt_of_lt_of_le hs_lo hs1
      have hx_lo_s : (1 / 16 : ℝ) ≤ s * lx := by
        have := mul_le_mul_of_nonneg_right hs1 (le_of_lt hv₁_pos)
        have hlo_eq : s_lo * v₁ = 1 / 16 := div_mul_cancel₀ (1 / 16 : ℝ) (ne_of_gt hv₁_pos)
        rw [hv1_eq] at this hlo_eq; linarith only [this, hlo_eq]
      have hx_hi_s : s * (lx + 7 / 10) ≤ 15 / 16 := by
        have := mul_le_mul_of_nonneg_right hs2 (by linarith only [hv₁] : (0 : ℝ) ≤ v₁ + 7 / 10)
        have hhi_eq : s_hi * (v₁ + 7 / 10) = 15 / 16 :=
          div_mul_cancel₀ (15 / 16 : ℝ) (by linarith only [hv₁])
        rw [hv1_eq] at this hhi_eq; linarith only [this, hhi_eq]
      have hsl_lt : s * Real.log 2 < s * (7 / 10) := mul_lt_mul_of_pos_left hlog2_lt hs
      have hfl0 : Int.floor (s * lx) = 0 :=
        Int.floor_eq_iff.mpr ⟨by rw [Int.cast_zero]; linarith only [hx_lo_s],
          by rw [Int.cast_zero]; linarith only [hx_hi_s, hs]⟩
      have hfr : Int.fract (s * lx) = s * lx := by rw [Int.fract, hfl0, Int.cast_zero, sub_zero]
      exact ⟨s, hs, by rw [hfr]; exact hx_lo_s, by rw [hfr]; linarith only [hx_hi_s, hsl_lt], hy1, hy2⟩

/-! ### Section 6: Main Theorems (Explicit `Fin 16` Witness, `minColours a ≤ 16`, `K = 15` Barrier, and Fox–Kleitman) -/

/--
**Explicit 16-Colouring Witness Theorem:**
For every 3-variable homogeneous linear equation $a_1 x_1 + a_2 x_2 + a_3 x_3 = 0$ whose
coefficients fail Rado's condition, there explicitly exists a 16-colouring
$\mathrm{col} : \mathbb{N} \to \mathrm{Fin}\, 16$ with no monochromatic positive integer solution.
Stating the existence witness directly (without `sInf`) guarantees non-vacuity of `minColours a`.
-/
theorem exists_sixteen_colouring (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    ∃ col : ℕ → Fin 16, ∀ x : Fin 3 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0 := by
  change HasColouring a 16
  rcases normalize_non_rado_witness a ha with
    h1 | ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hgcd, hac, hbc, habc, hmc⟩
  · exact h1.mono (by decide)
  · rw [hmc 16]
    by_contra hgt
    obtain ⟨hx_out, hy_out⟩ := ratio_outside_band_of_gt_sixteen ha₀ hb₀ hc₀ hgcd hac hbc habc hgt
    have hLneg := ninetyone_100_lt_log_five_halves
    have hLpos := seven_tenths_lt_log_twentyone_tenths
    have hlog_bnd : ∀ z : ℝ, 0 < z → (z < 2 / 5 ∨ (21 / 10 : ℝ) < z) →
        (Real.log z < 0 ∧ (91 / 100 : ℝ) ≤ -Real.log z) ∨
        (0 ≤ Real.log z ∧ (7 / 10 : ℝ) ≤ Real.log z) := by
      intro z hz hzo
      rcases hzo with hlt | hgt'
      · left
        have hinv : (5 / 2 : ℝ) < z⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hz]; linarith
        have hlg : (91 / 100 : ℝ) < Real.log (z⁻¹) := lt_trans hLneg (Real.log_lt_log (by norm_num) hinv)
        rw [Real.log_inv] at hlg
        exact ⟨by linarith, by linarith⟩
      · right
        have hlg : (7 / 10 : ℝ) < Real.log z := lt_trans hLpos (Real.log_lt_log (by norm_num) hgt')
        exact ⟨by linarith, by linarith⟩
    let lx := Real.log ((a₀ : ℝ) / c₀)
    let ly := Real.log ((b₀ : ℝ) / c₀)
    have hlx := hlog_bnd ((a₀ : ℝ) / c₀) (by positivity) hx_out
    have hly := hlog_bnd ((b₀ : ℝ) / c₀) (by positivity) hy_out
    rcases le_total |lx| |ly| with hle | hle
    · obtain ⟨s, hs, hx1, hx2, hy1, hy2⟩ := exists_safe_scale_ordered_sixteen hlx hly hle
      exact hgt (hasColouring_sixteen_of_safe_scale ha₀ hb₀ hc₀ hs hx1 hx2 hy1 hy2)
    · obtain ⟨s, hs, hy1, hy2, hx1, hx2⟩ := exists_safe_scale_ordered_sixteen hly hlx hle
      exact hgt (hasColouring_sixteen_of_safe_scale ha₀ hb₀ hc₀ hs hx1 hx2 hy1 hy2)

/--
**Universal 16-Colouring Bound (`minColours a ≤ 16`):**
Every 3-variable homogeneous linear equation $a_1 x_1 + a_2 x_2 + a_3 x_3 = 0$ whose coefficients
do not satisfy Rado's condition satisfies $c(a_1, a_2, a_3) \leq 16$, strictly improving the
2006 bound of 24 by Fox and Kleitman [FoKl06] by one-third (8 colours).
-/
theorem minColours_le_sixteen (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 16 :=
  Nat.sInf_le (exists_sixteen_colouring a ha)

/--
**Sharp $K = 15$ Single-Scale Farkas Barrier:**
For the homogeneous 3-fold $p$-adic Farkas system at $K = 15$ ($M = 4$, $R = 3/4$), every rational
exponent tuple $(w_1, w_2, w_3, w_4; p_a, p_b, p_c)$ satisfies both $p_a \leq 9 p_b$ and
$7 p_a \leq 30 (w_1 + w_2 + w_4 - p_b)$. Hence whenever $p_a > 0$, both $p_b > 0$ (no uniform
exclusion of $x \approx 1$ as $y \to 0^+$) and $p_b < w_1 + w_2 + w_4$ (no uniform exclusion of
$x \approx 1$ as $y \to \infty$), showing that $16$ is the exact sharp limit of single-prime
3-fold $p$-adic Farkas plus single-scale Archimedean separation.
-/
theorem farkas_k15_single_scale_barrier {w₁ w₂ w₃ w₄ pa pb pc : ℚ}
    (hdeg : pa + pb + pc = w₁ + w₂ + w₃ + w₄)
    (hpa : 4 * pa ≤ 3 * (w₁ + w₂))
    (hpb : 4 * pb ≤ 3 * (w₁ + w₃))
    (hpc : 4 * pc ≤ 3 * (w₁ + w₄))
    (hga : pb + pc ≤ 4 * w₂)
    (hgb : pa + pc ≤ 4 * w₃)
    (hgc : pa + pb ≤ 4 * w₄) :
    pa ≤ 9 * pb ∧ 7 * pa ≤ 30 * (w₁ + w₂ + w₄ - pb) := by
  constructor <;> linarith

/--
The answer was shown to be affirmative for $k = 3$ by Fox and Kleitman [FoKl06], who showed that
$c(a_1, a_2, a_3) \leq 24$.
-/
theorem green_21.variants.fox_kleitman (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 24 :=
  (minColours_le_sixteen a ha).trans (by decide)


end Green21

