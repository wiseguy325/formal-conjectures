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

/--
The largest $d \leq r$ such that $\sum_{i \in I} a_i \equiv 0 \pmod{2^d}$ for some non-empty
subset $I \subseteq [k]$, where $a_1, \dots, a_k \in \mathbb{Z}/2^r\mathbb{Z}$.

Congruence mod $2^d$ of an element of $\mathbb{Z}/2^r\mathbb{Z}$ is expressed through its
canonical representative `ZMod.val`; this is unambiguous because $d$ is capped at $r$.
-/
noncomputable def maxDepth {k r : ℕ} (a : Fin k → ZMod (2 ^ r)) : ℕ :=
  sSup {d | d ≤ r ∧ ∃ I : Finset (Fin k), I.Nonempty ∧ 2 ^ d ∣ (∑ i ∈ I, a i).val}

/-! ### Part 1: Elementary Van der Waerden's Theorem -/

/-- A focused `(L, r)`-fan for a colouring `χ : ℕ → Fin c` inside `{1, ..., W}`:
`r` arithmetic progressions of length `L + 1` (indices `0..L`), coloured in `r` pairwise distinct
colours `γ 0, ..., γ (r - 1)`, all sharing the common `(L + 1)`-st point (apex)
`a + (L + 1) * ∑ i, d i ≤ W`. -/
private def HasFan {c : ℕ} (χ : ℕ → Fin c) (L r W : ℕ) : Prop :=
  ∃ (a : ℕ) (d : Fin r → ℕ) (γ : Fin r → Fin c),
    0 < a ∧
    (∀ i, 0 < d i) ∧
    Function.Injective γ ∧
    a + (L + 1) * (∑ i : Fin r, d i) ≤ W ∧
    ∀ (k : Fin r) (j : ℕ), j ≤ L →
      χ (a + (L + 1) * (∑ i ∈ Finset.univ.filter (· < k), d i) +
        j * (∑ i ∈ Finset.univ.filter (k ≤ ·), d i)) = γ k

/-- Existence of a monochromatic `(L + 1)`-term arithmetic progression (indices `0..L`)
in `{1, ..., W}` with positive start and positive step bounded by `W`. -/
def HasMonoAP {c : ℕ} (χ : ℕ → Fin c) (L W : ℕ) : Prop :=
  ∃ (a d : ℕ), 0 < a ∧ 0 < d ∧ d ≤ W ∧ a + L * d ≤ W ∧ ∀ j ≤ L, χ (a + j * d) = χ a

private lemma sum_lt_add_ge {r : ℕ} (d : Fin r → ℕ) (k : Fin r) :
    (∑ i ∈ Finset.univ.filter (· < k), d i) + (∑ i ∈ Finset.univ.filter (k ≤ ·), d i) =
      ∑ i : Fin r, d i := by
  have hdisj : Disjoint (Finset.univ.filter (· < k)) (Finset.univ.filter (k ≤ ·)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact not_lt_of_ge h2 h1
  have hunion :
      (Finset.univ.filter (· < k)) ∪ (Finset.univ.filter (k ≤ ·)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge i k
  rw [← Finset.sum_union hdisj, hunion]

private lemma sum_ge_pos {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (k : Fin r) :
    0 < ∑ i ∈ Finset.univ.filter (k ≤ ·), d i := by
  have hk : k ∈ Finset.univ.filter (k ≤ ·) := by simp
  exact lt_of_lt_of_le (hd k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)

/-- Van der Waerden's theorem for `Fin c`-colourings (finite form). -/
theorem van_der_waerden (L : ℕ) :
    ∀ (c : ℕ), 0 < c → ∃ W : ℕ, 0 < W ∧ ∀ χ : ℕ → Fin c, HasMonoAP χ L W := by
  induction L with
  | zero =>
    intro c _
    exact ⟨1, Nat.one_pos, fun χ =>
      ⟨1, 1, Nat.one_pos, Nat.one_pos, le_rfl, by simp, fun j hj => by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        simp⟩⟩
  | succ L ihL =>
    intro c hc
    have hfan : ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧
        ∀ χ : ℕ → Fin c, HasMonoAP χ (L + 1) M ∨ HasFan χ L r M := by
      intro r
      induction r with
      | zero =>
        refine ⟨1, Nat.one_pos, fun χ => Or.inr ?_⟩
        exact ⟨1, Fin.elim0, Fin.elim0, Nat.one_pos, fun i => i.elim0,
          fun i => i.elim0, by simp, fun k => k.elim0⟩
      | succ r ihr =>
        obtain ⟨M, hMpos, hM⟩ := ihr
        let e : (Fin M → Fin c) ≃ Fin (Fintype.card (Fin M → Fin c)) := Fintype.equivFin _
        have hCpos : 0 < Fintype.card (Fin M → Fin c) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          exact Nat.pow_pos hc
        obtain ⟨B, hBpos, hB⟩ := ihL (Fintype.card (Fin M → Fin c)) hCpos
        refine ⟨(2 * B + 1) * M, by positivity, fun χ => ?_⟩
        let Ψ : ℕ → Fin (Fintype.card (Fin M → Fin c)) :=
          fun u => e (fun s : Fin M => χ (u * M + s.val + 1))
        obtain ⟨b, D, hbpos, hDpos, hDB, hbLD, hΨ⟩ := hB Ψ
        have hblock : ∀ j ≤ L, ∀ t : ℕ, 1 ≤ t → t ≤ M →
            χ ((b + j * D) * M + t) = χ (b * M + t) := by
          intro j hj t ht1 htM
          have hEq := e.injective (hΨ j hj)
          have hval := congr_fun hEq ⟨t - 1, by omega⟩
          dsimp only at hval
          have ht' : t - 1 + 1 = t := by omega
          simpa [Nat.add_assoc, ht'] using hval
        rcases hM (fun t => χ (b * M + t)) with hAP | hF
        · obtain ⟨a', d', ha'pos, hd'pos, hd'M, ha'd', hχ'⟩ := hAP
          refine Or.inl ⟨b * M + a', d', by positivity, hd'pos, ?_, ?_, fun j hj => ?_⟩
          · nlinarith
          · have hbB : b ≤ B := by omega
            nlinarith
          · rw [Nat.add_assoc]
            exact hχ' j hj
        · obtain ⟨a', d', γ', ha'pos, hd'pos, hγ'inj, hx'M, hspoke⟩ := hF
          let x' : ℕ := a' + (L + 1) * (∑ i : Fin r, d' i)
          have hx'pos : 1 ≤ x' := by dsimp [x']; omega
          let γnew : Fin c := χ (b * M + x')
          by_cases hmem : ∃ k : Fin r, γ' k = γnew
          · obtain ⟨k, hk⟩ := hmem
            let P' := ∑ i ∈ Finset.univ.filter (· < k), d' i
            let S' := ∑ i ∈ Finset.univ.filter (k ≤ ·), d' i
            have hPS : P' + S' = ∑ i : Fin r, d' i := sum_lt_add_ge d' k
            have hS'pos : 0 < S' := sum_ge_pos d' hd'pos k
            have hbound : a' + (L + 1) * P' + (L + 1) * S' = x' := by
              dsimp [x']; rw [← hPS]; ring
            refine Or.inl ⟨b * M + (a' + (L + 1) * P'), S', by positivity, hS'pos, ?_, ?_, ?_⟩
            · have : S' ≤ x' := by nlinarith
              nlinarith
            · have hbB : b ≤ B := by omega
              nlinarith
            · intro j hj
              have h0 : χ (b * M + (a' + (L + 1) * P')) = γ' k := by
                have := hspoke k 0 (Nat.zero_le L)
                simpa [P', S'] using this
              rw [h0]
              by_cases hjL : j ≤ L
              · have := hspoke k j hjL
                simpa [P', S', Nat.add_assoc] using this
              · obtain rfl : j = L + 1 := by omega
                have heq : b * M + (a' + (L + 1) * P') + (L + 1) * S' = b * M + x' := by
                  dsimp [x']; rw [← hPS]; ring
                rw [heq]
                exact hk.symm
          · push Not at hmem
            let dnew : Fin (r + 1) → ℕ := Fin.snoc d' (D * M)
            let γnewFn : Fin (r + 1) → Fin c := Fin.snoc γ' γnew
            refine Or.inr ⟨b * M + a', dnew, γnewFn, by positivity, ?_, ?_, ?_, ?_⟩
            · intro i
              refine Fin.lastCases ?_ (fun i₀ => ?_) i
              · simp only [dnew, Fin.snoc_last]; positivity
              · simp only [dnew, Fin.snoc_castSucc]; exact hd'pos i₀
            · intro i₁ i₂
              refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
              · refine Fin.lastCases (fun _ => rfl) (fun j₂ hEq => ?_) i₂
                simp only [γnewFn, Fin.snoc_last, Fin.snoc_castSucc] at hEq
                exact False.elim (hmem j₂ hEq.symm)
              · refine Fin.lastCases (fun hEq => ?_) (fun j₂ hEq => ?_) i₂
                · simp only [γnewFn, Fin.snoc_last, Fin.snoc_castSucc] at hEq
                  exact False.elim (hmem j₁ hEq)
                · simp only [γnewFn, Fin.snoc_castSucc] at hEq
                  exact congrArg Fin.castSucc (hγ'inj hEq)
            · have hsum : ∑ i : Fin (r + 1), dnew i = (∑ i : Fin r, d' i) + D * M := by
                rw [Fin.sum_univ_castSucc]
                simp [dnew]
              rw [hsum]
              have hre : b * M + a' + (L + 1) * ((∑ i : Fin r, d' i) + D * M) =
                  (b + L * D) * M + D * M + x' := by
                dsimp [x']; ring
              rw [hre]
              nlinarith
            · intro k j hj
              refine Fin.lastCases ?_ (fun k₀ => ?_) k
              · have hP : ∑ i ∈ Finset.univ.filter (· < Fin.last r), dnew i =
                    ∑ i : Fin r, d' i := by
                  have hfilt : (Finset.univ.filter (· < Fin.last r)) =
                      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                      Function.Embedding.coeFn_mk]
                    refine Fin.lastCases ?_ (fun i₀ => ?_) i
                    · simp
                    · simp [Fin.castSucc_lt_last]
                  rw [hfilt, Finset.sum_map]
                  simp [dnew]
                have hS : ∑ i ∈ Finset.univ.filter (Fin.last r ≤ ·), dnew i = D * M := by
                  have hfilt : (Finset.univ.filter (Fin.last r ≤ ·)) = {Fin.last r} := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    exact ⟨fun h => le_antisymm (Fin.le_last i) h, fun h => h ▸ le_rfl⟩
                  rw [hfilt, Finset.sum_singleton]
                  simp [dnew]
                rw [hP, hS]
                simp only [γnewFn, Fin.snoc_last]
                have hidx : b * M + a' + (L + 1) * (∑ i : Fin r, d' i) + j * (D * M) =
                    (b + j * D) * M + x' := by
                  dsimp [x']; ring
                rw [hidx]
                exact hblock j hj x' hx'pos hx'M
              · have hP : ∑ i ∈ Finset.univ.filter (· < k₀.castSucc), dnew i =
                    ∑ i ∈ Finset.univ.filter (· < k₀), d' i := by
                  have hfilt : (Finset.univ.filter (· < k₀.castSucc)) =
                      (Finset.univ.filter (· < k₀)).map ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                      Function.Embedding.coeFn_mk]
                    refine Fin.lastCases ?_ (fun i₀ => ?_) i
                    · simp [not_lt_of_ge (Fin.le_last _)]
                    · simp [Fin.castSucc_lt_castSucc_iff]
                  rw [hfilt, Finset.sum_map]
                  simp [dnew]
                have hS : ∑ i ∈ Finset.univ.filter (k₀.castSucc ≤ ·), dnew i =
                    (∑ i ∈ Finset.univ.filter (k₀ ≤ ·), d' i) + D * M := by
                  have hfilt : (Finset.univ.filter (k₀.castSucc ≤ ·)) =
                      insert (Fin.last r)
                        ((Finset.univ.filter (k₀ ≤ ·)).map ⟨Fin.castSucc, Fin.castSucc_injective r⟩) := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Finset.mem_map, Function.Embedding.coeFn_mk]
                    refine Fin.lastCases ?_ (fun i₀ => ?_) i
                    · simp [Fin.le_last]
                    · simp [Fin.castSucc_le_castSucc_iff, Fin.castSucc_ne_last]
                  have hnotmem : Fin.last r ∉
                      (Finset.univ.filter (k₀ ≤ ·)).map ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
                    simp [Fin.castSucc_ne_last]
                  rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_map]
                  simp [dnew, add_comm]
                rw [hP, hS]
                simp only [γnewFn, Fin.snoc_castSucc]
                let t := a' + (L + 1) * (∑ i ∈ Finset.univ.filter (· < k₀), d' i) +
                  j * (∑ i ∈ Finset.univ.filter (k₀ ≤ ·), d' i)
                have hidx : b * M + a' + (L + 1) * (∑ i ∈ Finset.univ.filter (· < k₀), d' i) +
                    j * ((∑ i ∈ Finset.univ.filter (k₀ ≤ ·), d' i) + D * M) =
                    (b + j * D) * M + t := by
                  dsimp [t]; ring
                have ht1 : 1 ≤ t := by dsimp [t]; omega
                have htM : t ≤ M := by
                  have hPS := sum_lt_add_ge d' k₀
                  have hj1 : j ≤ L + 1 := by omega
                  have hmul : j * (∑ i ∈ Finset.univ.filter (k₀ ≤ ·), d' i) ≤
                      (L + 1) * (∑ i ∈ Finset.univ.filter (k₀ ≤ ·), d' i) :=
                    Nat.mul_le_mul_right _ hj1
                  have hle : t ≤ x' := by
                    dsimp [t, x']
                    calc a' + (L + 1) * (∑ i ∈ Finset.univ.filter (· < k₀), d' i) +
                          j * (∑ i ∈ Finset.univ.filter (k₀ ≤ ·), d' i)
                        ≤ a' + (L + 1) * (∑ i ∈ Finset.univ.filter (· < k₀), d' i) +
                          (L + 1) * (∑ i ∈ Finset.univ.filter (k₀ ≤ ·), d' i) := by omega
                      _ = a' + (L + 1) * (∑ i : Fin r, d' i) := by rw [← hPS]; ring
                  exact le_trans hle hx'M
                rw [hidx, hblock j hj t ht1 htM]
                exact hspoke k₀ j hj
    obtain ⟨M, hMpos, hM⟩ := hfan c
    refine ⟨M, hMpos, fun χ => ?_⟩
    rcases hM χ with hAP | hF
    · exact hAP
    · obtain ⟨a, d, γ, hapos, hdpos, hγinj, hbound, hspoke⟩ := hF
      have hsurj : Function.Surjective γ := Finite.surjective_of_injective hγinj
      let x := a + (L + 1) * (∑ i : Fin c, d i)
      obtain ⟨k, hk⟩ := hsurj (χ x)
      let P := ∑ i ∈ Finset.univ.filter (· < k), d i
      let S := ∑ i ∈ Finset.univ.filter (k ≤ ·), d i
      have hPS : P + S = ∑ i : Fin c, d i := sum_lt_add_ge d k
      have hSpos : 0 < S := sum_ge_pos d hdpos k
      have heq : a + (L + 1) * P + (L + 1) * S = x := by dsimp [x]; rw [← hPS]; ring
      refine ⟨a + (L + 1) * P, S, by positivity, hSpos, ?_, ?_, ?_⟩
      · have : S ≤ x := by nlinarith
        exact le_trans this hbound
      · rw [heq]; exact hbound
      · intro j hj
        have h0 : χ (a + (L + 1) * P) = γ k := by
          have := hspoke k 0 (Nat.zero_le L)
          simpa [P, S] using this
        rw [h0]
        by_cases hjL : j ≤ L
        · exact hspoke k j hjL
        · obtain rfl : j = L + 1 := by omega
          rw [heq, hk]

/-! ### Part 2: Multi-Colour Deuber `(d, p)`-Set Ramsey Theorem -/

/-- Membership in the `(d, p)`-set generated by `x : Fin (d + 1) → ℕ`:
elements of the form `x j + ∑_{r < j} lam r * x r` with `0 ≤ lam r ≤ p`. -/
def InDeuberSet {d : ℕ} (x : Fin (d + 1) → ℕ) (p : ℕ) (n : ℕ) : Prop :=
  ∃ (j : Fin (d + 1)) (lam : Fin (d + 1) → ℕ),
    (∀ r, lam r ≤ p) ∧ n = x j + ∑ r ∈ Finset.univ.filter (· < j), lam r * x r

private lemma mem_inDeuberSet_self {d : ℕ} (x : Fin (d + 1) → ℕ) (p : ℕ) (i : Fin (d + 1)) :
    InDeuberSet x p (x i) :=
  ⟨i, fun _ => 0, fun _ => Nat.zero_le p, by simp⟩

private lemma inDeuberSet_pos {d : ℕ} {x : Fin (d + 1) → ℕ} (hx : ∀ i, 0 < x i)
    {p n : ℕ} (hn : InDeuberSet x p n) : 0 < n := by
  obtain ⟨j, lam, _, rfl⟩ := hn
  exact lt_of_lt_of_le (hx j) (Nat.le_add_right _ _)

private lemma inDeuberSet_mul_iff {d : ℕ} (x : Fin (d + 1) → ℕ) (p Δ n : ℕ)
    (hn : InDeuberSet (fun i => x i * Δ) p n) :
    ∃ m, InDeuberSet x p m ∧ n = m * Δ := by
  obtain ⟨j, lam, hlam, rfl⟩ := hn
  refine ⟨x j + ∑ r ∈ Finset.univ.filter (· < j), lam r * x r, ⟨j, lam, hlam, rfl⟩, ?_⟩
  rw [Nat.add_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  ring

private lemma deuber_ramsey_aux (p : ℕ) :
    ∀ (c : ℕ), 0 < c → ∀ (S : ℕ) (d : Fin c → ℕ), (∑ γ, d γ) = S →
      ∃ M : ℕ, 0 < M ∧ ∀ χ : ℕ → Fin c,
        ∃ (γ : Fin c) (x : Fin (d γ + 1) → ℕ),
          (∀ i, 0 < x i) ∧ ∀ n, InDeuberSet x p n → n ≤ M ∧ χ n = γ := by
  intro c
  induction c with
  | zero => intro hc; omega
  | succ c' ihc =>
    intro _ S
    induction S with
    | zero =>
      intro d hd
      have hd0 : ∀ γ, d γ = 0 := fun γ =>
        Nat.eq_zero_of_le_zero (hd ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ))
      refine ⟨1, Nat.one_pos, fun χ => ?_⟩
      let γ := χ 1
      refine ⟨γ, fun _ => 1, fun _ => Nat.one_pos, fun n hn => ?_⟩
      obtain ⟨j, lam, _, rfl⟩ := hn
      have hj0 : j.val = 0 := by have := j.isLt; have := hd0 γ; omega
      have hfilt : Finset.univ.filter (· < j) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hr
        have : r.val < j.val := hr
        omega
      rw [hfilt, Finset.sum_empty, Nat.add_zero]
      exact ⟨le_rfl, rfl⟩
    | succ S' ihS =>
      intro d hd
      by_cases hzero : ∃ γ₀ : Fin (c' + 1), d γ₀ = 0
      · obtain ⟨γ₀, hγ₀⟩ := hzero
        cases c' with
        | zero =>
          refine ⟨1, Nat.one_pos, fun χ => ?_⟩
          have hγeq : χ 1 = γ₀ := Fin.eq_of_val_eq (by have := (χ 1).isLt; have := γ₀.isLt; omega)
          refine ⟨γ₀, fun _ => 1, fun _ => Nat.one_pos, fun n hn => ?_⟩
          obtain ⟨j, lam, _, rfl⟩ := hn
          have hj0 : j.val = 0 := by have := j.isLt; omega
          have hfilt : Finset.univ.filter (· < j) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            intro hr; have : r.val < j.val := hr; omega
          simp only [hfilt, Finset.sum_empty, Nat.add_zero]
          exact ⟨le_rfl, hγeq⟩
        | succ c'' =>
          let d' : Fin (c'' + 1) → ℕ := fun i => d (γ₀.succAbove i)
          obtain ⟨M', hM'pos, hM'⟩ := ihc (Nat.succ_pos c'') (∑ i, d' i) d' rfl
          refine ⟨M', hM'pos, fun χ => ?_⟩
          by_cases hhit : ∃ n : ℕ, 1 ≤ n ∧ n ≤ M' ∧ χ n = γ₀
          · obtain ⟨n, hn1, hnM', hχn⟩ := hhit
            refine ⟨γ₀, fun _ => n, fun _ => lt_of_lt_of_le Nat.zero_lt_one hn1, fun m hm => ?_⟩
            obtain ⟨j, lam, _, rfl⟩ := hm
            have hj0 : j.val = 0 := by have := j.isLt; omega
            have hfilt : Finset.univ.filter (· < j) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              intro hr; have : r.val < j.val := hr; omega
            simp only [hfilt, Finset.sum_empty, Nat.add_zero]
            exact ⟨hnM', hχn⟩
          · push Not at hhit
            -- All `n ∈ {1..M'}` avoid colour `γ₀`, so factor `χ` through `γ₀.succAbove`.
            let χ' : ℕ → Fin (c'' + 1) := fun n =>
              if h : χ n = γ₀ then 0
              else (Fin.exists_succAbove_eq h).choose
            obtain ⟨γ', x, hxpos, hx⟩ := hM' χ'
            refine ⟨γ₀.succAbove γ', x, hxpos, fun n hn => ?_⟩
            obtain ⟨hnM', hχ'n⟩ := hx n hn
            have hn1 : 1 ≤ n := inDeuberSet_pos hxpos hn
            have hne : χ n ≠ γ₀ := hhit n hn1 hnM'
            have hspec : γ₀.succAbove (Fin.exists_succAbove_eq hne).choose = χ n :=
              (Fin.exists_succAbove_eq hne).choose_spec
            have hχ'eq : χ' n = (Fin.exists_succAbove_eq hne).choose := dif_neg hne
            refine ⟨hnM', ?_⟩
            rw [← hspec, ← hχ'eq, hχ'n]
      · push Not at hzero
        have hdpos : ∀ γ, 0 < d γ := fun γ => Nat.pos_of_ne_zero (hzero γ)
        -- For each colour `γ`, decrement `d γ` by 1 and invoke `ihS`.
        have hexM : ∀ γ : Fin (c' + 1), ∃ M : ℕ, 0 < M ∧
            ∀ χ : ℕ → Fin (c' + 1),
              ∃ (δ : Fin (c' + 1)) (x : Fin (Function.update d γ (d γ - 1) δ + 1) → ℕ),
                (∀ i, 0 < x i) ∧ ∀ n, InDeuberSet x p n → n ≤ M ∧ χ n = δ := by
          intro γ
          apply ihS (Function.update d γ (d γ - 1))
          have hsum : (∑ i, Function.update d γ (d γ - 1) i) + d γ =
              (∑ i, d i) + (d γ - 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ),
                ← Finset.add_sum_erase _ d (Finset.mem_univ γ)]
            have hcongr : ∑ i ∈ Finset.univ.erase γ, Function.update d γ (d γ - 1) i =
                ∑ i ∈ Finset.univ.erase γ, d i := by
              apply Finset.sum_congr rfl
              intro i hi
              exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [hcongr, Function.update_self]
            omega
          have := hdpos γ
          omega
        choose Mf hMfpos hMf using hexM
        let M₀ : ℕ := Finset.univ.sup Mf + 1
        let Dmax : ℕ := Finset.univ.sup d
        let L : ℕ := Dmax * p * M₀ + 1
        obtain ⟨W, hWpos, hW⟩ := van_der_waerden L (c' + 1) (Nat.succ_pos c')
        refine ⟨W * M₀, by positivity, fun χ => ?_⟩
        obtain ⟨a, Δ, hapos, hΔpos, hΔW, haLΔ, hAP⟩ := hW χ
        let γ₀ := χ a
        obtain ⟨δ, x', hx'pos, hx'⟩ := hMf γ₀ (fun s => χ (s * Δ))
        have hMγle : Mf γ₀ ≤ M₀ := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ γ₀))
        by_cases hδ : δ = γ₀
        · subst hδ
          have hupd : Function.update d γ₀ (d γ₀ - 1) γ₀ = d γ₀ - 1 := Function.update_self ..
          have hEq : Function.update d γ₀ (d γ₀ - 1) γ₀ + 1 = d γ₀ := by
            have := hdpos γ₀; omega
          let x₀ : Fin (d γ₀) → ℕ := fun i => x' (i.cast hEq.symm) * Δ
          let x : Fin (d γ₀ + 1) → ℕ := Fin.snoc x₀ a
          refine ⟨γ₀, x, ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ (fun i₀ => ?_) i
            · simp only [x, Fin.snoc_last]; exact hapos
            · simp only [x, Fin.snoc_castSucc, x₀]; exact Nat.mul_pos (hx'pos _) hΔpos
          · intro n hn
            obtain ⟨j, lam, hlam, rfl⟩ := hn
            refine Fin.lastCases ?_ (fun j₀ => ?_) j
            · -- Leading element is `a = x (Fin.last _)`.
              let k := ∑ r : Fin (d γ₀), lam r.castSucc * x' (r.cast hEq.symm)
              have hsum_eq :
                  (∑ r ∈ Finset.univ.filter (· < Fin.last (d γ₀)), lam r * x r) = k * Δ := by
                have hfilt : (Finset.univ.filter (· < Fin.last (d γ₀))) =
                    Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective (d γ₀)⟩ := by
                  ext r
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                    Function.Embedding.coeFn_mk]
                  refine Fin.lastCases ?_ (fun r₀ => ?_) r
                  · simp
                  · simp [Fin.castSucc_lt_last]
                rw [hfilt, Finset.sum_map, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro r _
                simp only [Function.Embedding.coeFn_mk, x, Fin.snoc_castSucc, x₀]
                ring
              simp only [x, Fin.snoc_last]
              rw [hsum_eq]
              have hkL : k ≤ L := by
                have hterm : ∀ r : Fin (d γ₀), lam r.castSucc * x' (r.cast hEq.symm) ≤ p * M₀ := by
                  intro r
                  have hxr : x' (r.cast hEq.symm) ≤ Mf γ₀ :=
                    (hx' _ (mem_inDeuberSet_self x' p _)).1
                  exact Nat.mul_le_mul (hlam _) (le_trans hxr hMγle)
                have hsumle : k ≤ d γ₀ * (p * M₀) := by
                  calc k ≤ ∑ _r : Fin (d γ₀), p * M₀ := Finset.sum_le_sum (fun r _ => hterm r)
                    _ = d γ₀ * (p * M₀) := by simp
                have hdle : d γ₀ ≤ Dmax := Finset.le_sup (Finset.mem_univ γ₀)
                have : d γ₀ * (p * M₀) ≤ Dmax * p * M₀ := by
                  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hdle
                dsimp [L]; omega
              have hbound : a + k * Δ ≤ W * M₀ := by
                have h1 : a + k * Δ ≤ a + L * Δ := Nat.add_le_add_left (Nat.mul_le_mul_right Δ hkL) a
                have h2 : W ≤ W * M₀ := Nat.le_mul_of_pos_right W (Nat.succ_pos _)
                exact le_trans h1 (le_trans haLΔ h2)
              exact ⟨hbound, hAP k hkL⟩
            · -- Leading element is `x₀ j₀ = x' (j₀.cast hEq.symm) * Δ`.
              let m := x' (j₀.cast hEq.symm) +
                ∑ r ∈ Finset.univ.filter (· < j₀.cast hEq.symm),
                  lam ((r.cast hEq).castSucc) * x' r
              have hmIn : InDeuberSet x' p m := by
                refine ⟨j₀.cast hEq.symm, fun r => lam ((r.cast hEq).castSucc),
                  fun r => hlam _, rfl⟩
              have heq : x j₀.castSucc + ∑ r ∈ Finset.univ.filter (· < j₀.castSucc), lam r * x r =
                  m * Δ := by
                simp only [x, Fin.snoc_castSucc, x₀]
                have hfilt : (Finset.univ.filter (· < j₀.castSucc)) =
                    (Finset.univ.filter (· < j₀)).map ⟨Fin.castSucc, Fin.castSucc_injective (d γ₀)⟩ := by
                  ext r
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                    Function.Embedding.coeFn_mk]
                  refine Fin.lastCases ?_ (fun r₀ => ?_) r
                  · simp [not_lt_of_ge (Fin.le_last _)]
                  · simp [Fin.castSucc_lt_castSucc_iff]
                rw [hfilt, Finset.sum_map]
                dsimp [m]
                rw [Nat.add_mul, Finset.sum_mul]
                congr 1
                refine Finset.sum_bij (fun r _ => r.cast hEq.symm) ?_ ?_ ?_ ?_
                · intro r hr
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                  exact hr
                · intro r₁ _ r₂ _ h
                  exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro r hr
                  refine ⟨r.cast hEq, ?_, by ext; simp⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                  exact hr
                · intro r _
                  simp only [Fin.snoc_castSucc]
                  have hrc : (r.cast hEq.symm).cast hEq = r := by ext; simp
                  rw [hrc]; ring
              rw [heq]
              obtain ⟨hmM, hχm⟩ := hx' m hmIn
              have hbound : m * Δ ≤ W * M₀ := by
                calc m * Δ ≤ Mf γ₀ * W := Nat.mul_le_mul hmM hΔW
                  _ ≤ M₀ * W := Nat.mul_le_mul_right W hMγle
                  _ = W * M₀ := Nat.mul_comm _ _
              exact ⟨hbound, hχm⟩
        · -- `δ ≠ γ₀`: `Function.update d γ₀ (d γ₀ - 1) δ = d δ`.
          have hEq : Function.update d γ₀ (d γ₀ - 1) δ = d δ :=
            Function.update_of_ne hδ _ _
          let x : Fin (d δ + 1) → ℕ := fun i => x' (i.cast (congrArg (· + 1) hEq.symm)) * Δ
          refine ⟨δ, x, fun i => Nat.mul_pos (hx'pos _) hΔpos, fun n hn => ?_⟩
          obtain ⟨j, lam, hlam, rfl⟩ := hn
          let j' : Fin (Function.update d γ₀ (d γ₀ - 1) δ + 1) :=
            j.cast (congrArg (· + 1) hEq.symm)
          let m := x' j' + ∑ r ∈ Finset.univ.filter (· < j'),
            lam (r.cast (congrArg (· + 1) hEq)) * x' r
          have hmIn : InDeuberSet x' p m :=
            ⟨j', fun r => lam (r.cast (congrArg (· + 1) hEq)), fun r => hlam _, rfl⟩
          have heq : x j + ∑ r ∈ Finset.univ.filter (· < j), lam r * x r = m * Δ := by
            dsimp [x, m, j']
            rw [Nat.add_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_bij (fun r _ => r.cast (congrArg (· + 1) hEq.symm)) ?_ ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
              exact hr
            · intro r₁ _ r₂ _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro r hr
              refine ⟨r.cast (congrArg (· + 1) hEq), ?_, by ext; simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
              exact hr
            · intro r _
              have hrc : (r.cast (congrArg (· + 1) hEq.symm)).cast (congrArg (· + 1) hEq) = r := by
                ext; simp
              rw [hrc]; ring
          rw [heq]
          obtain ⟨hmM, hχm⟩ := hx' m hmIn
          have hbound : m * Δ ≤ W * M₀ := by
            calc m * Δ ≤ Mf γ₀ * W := Nat.mul_le_mul hmM hΔW
              _ ≤ M₀ * W := Nat.mul_le_mul_right W hMγle
              _ = W * M₀ := Nat.mul_comm _ _
          exact ⟨hbound, hχm⟩

/-- Multi-colour Deuber `(d, p)`-set Ramsey theorem: every `K`-colouring of `ℕ` contains a
monochromatic `(d, p)`-set inside `{1, ..., R}`. -/
theorem deuber_ramsey (K d p : ℕ) (hK : 0 < K) :
    ∃ R : ℕ, 0 < R ∧ ∀ χ : ℕ → Fin K,
      ∃ (γ : Fin K) (x : Fin (d + 1) → ℕ),
        (∀ i, 0 < x i) ∧ ∀ n, InDeuberSet x p n → n ≤ R ∧ χ n = γ :=
  deuber_ramsey_aux p K hK (∑ _ : Fin K, d) (fun _ => d) rfl

/-! ### Part 3: Counterexample Family & Disproof of Milićević's Conjecture (`k = 3`) -/

private lemma two_pow_dvd_odd_iff {d n : ℕ} (hn : n % 2 = 1) : 2 ^ d ∣ n ↔ d = 0 := by
  constructor
  · intro hdvd
    by_contra hne
    have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 hne
    have h2n : 2 ∣ n := dvd_trans h2 hdvd
    omega
  · rintro rfl; simp

/-- For `m ≥ 2` and `r = 2 * m + 1`, the triple `a = ![1, 2^m - 1, 2^m]` over `ZMod (2^r)`
has `maxDepth a = m + 1`. -/
lemma maxDepth_counterexample (m : ℕ) (hm : 2 ≤ m) :
    maxDepth (r := 2 * m + 1)
      ![(1 : ZMod (2 ^ (2 * m + 1))),
        ((2 ^ m - 1 : ℕ) : ZMod (2 ^ (2 * m + 1))),
        ((2 ^ m : ℕ) : ZMod (2 ^ (2 * m + 1)))] = m + 1 := by
  set r := 2 * m + 1
  set N := 2 ^ m
  set a : Fin 3 → ZMod (2 ^ r) :=
    ![(1 : ZMod (2 ^ r)), ((N - 1 : ℕ) : ZMod (2 ^ r)), (N : ZMod (2 ^ r))]
  have hNge4 : 4 ≤ N := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa [N] using this
  have h2Nlt : 2 * N < 2 ^ r := by
    have hpow : 2 ^ (m + 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by dsimp [r]; omega)
    have h2 : 2 ^ (m + 1) = 2 * N := by dsimp [N]; rw [pow_succ]; ring
    omega
  have hNeven : N % 2 = 0 := by
    have : 2 ∣ N := dvd_pow_self 2 (by omega)
    omega
  have hmem : m + 1 ∈ {d | d ≤ r ∧ ∃ I : Finset (Fin 3), I.Nonempty ∧
      2 ^ d ∣ (∑ i ∈ I, a i).val} := by
    refine ⟨by omega, Finset.univ, Finset.univ_nonempty, ?_⟩
    have hsum : ∑ i : Fin 3, a i = ((2 ^ (m + 1) : ℕ) : ZMod (2 ^ r)) := by
      rw [Fin.sum_univ_three]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have h1 : (1 : ZMod (2 ^ r)) = ((1 : ℕ) : ZMod (2 ^ r)) := by simp
      rw [h1, ← Nat.cast_add, ← Nat.cast_add]
      congr 1
      have : 2 ^ (m + 1) = 2 * N := by dsimp [N]; rw [pow_succ]; ring
      omega
    rw [hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (by
      have : 2 ^ (m + 1) = 2 * N := by dsimp [N]; rw [pow_succ]; ring
      omega)]
  have hub : ∀ d ∈ {d | d ≤ r ∧ ∃ I : Finset (Fin 3), I.Nonempty ∧
      2 ^ d ∣ (∑ i ∈ I, a i).val}, d ≤ m + 1 := by
    rintro d ⟨_, I, hIne, hdvd⟩
    let c0 : ℕ := if (0 : Fin 3) ∈ I then 1 else 0
    let c1 : ℕ := if (1 : Fin 3) ∈ I then N - 1 else 0
    let c2 : ℕ := if (2 : Fin 3) ∈ I then N else 0
    have hsum_val : (∑ i ∈ I, a i).val = c0 + c1 + c2 := by
      have hsum_eq : ∑ i ∈ I, a i = ((c0 + c1 + c2 : ℕ) : ZMod (2 ^ r)) := by
        have hstep : ∑ i ∈ I, a i = ∑ i : Fin 3, if i ∈ I then a i else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hstep, Fin.sum_univ_three]
        simp only [a, c0, c1, c2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        split_ifs <;> push_cast <;> ring
      rw [hsum_eq, ZMod.val_natCast, Nat.mod_eq_of_lt]
      dsimp [c0, c1, c2]
      split_ifs <;> omega
    rw [hsum_val] at hdvd
    have hpos : 0 < c0 + c1 + c2 := by
      obtain ⟨⟨v, hv⟩, hi⟩ := hIne
      interval_cases v
      · have hi0 : (0 : Fin 3) ∈ I := hi
        dsimp [c0]; rw [if_pos hi0]; omega
      · have hi1 : (1 : Fin 3) ∈ I := hi
        dsimp [c1]; rw [if_pos hi1]; omega
      · have hi2 : (2 : Fin 3) ∈ I := hi
        dsimp [c2]; rw [if_pos hi2]; omega
    -- Either `c0 + c1 + c2` is odd (`d = 0`), or equals `N = 2^m`, or equals `2 * N = 2^(m+1)`.
    by_cases hodd : (c0 + c1 + c2) % 2 = 1
    · have := (two_pow_dvd_odd_iff hodd).mp hdvd; omega
    · have hle : c0 + c1 + c2 ≤ 2 ^ (m + 1) := by
        have : 2 ^ (m + 1) = 2 * N := by dsimp [N]; rw [pow_succ]; ring
        dsimp [c0, c1, c2]; split_ifs <;> omega
      have hpow_le : 2 ^ d ≤ 2 ^ (m + 1) := le_trans (Nat.le_of_dvd hpos hdvd) hle
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
  exact le_antisymm (csSup_le ⟨m + 1, hmem⟩ hub)
    (le_csSup ⟨m + 1, hub⟩ hmem)

/-- Pigeonhole syndeticity in `ZMod N`: if `S ⊆ ZMod N` satisfies `N ≤ K * S.card` (with `0 < N`)
and `t : Fin (K + 1) → ZMod N`, then there exist `i < j` and `u, v ∈ S` such that
`u = v + (t j - t i)`. -/
private lemma pigeonhole_diff_zmod {N K : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (hS : N ≤ K * S.card) (t : Fin (K + 1) → ZMod N) :
    ∃ (i j : Fin (K + 1)), i < j ∧ ∃ u ∈ S, ∃ v ∈ S, u = v + (t j - t i) := by
  have hSpos : 0 < S.card := by
    by_contra h0
    have hSc : S.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hSc, Nat.mul_zero] at hS
    exact NeZero.ne N (Nat.eq_zero_of_le_zero hS)
  let T : Fin (K + 1) → Finset (ZMod N) := fun i => S.image (· + t i)
  have hTcard : ∀ i, (T i).card = S.card := fun i =>
    Finset.card_image_of_injective S (add_left_injective (t i))
  have hnotdisj : ¬ Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (K + 1)))) T := by
    intro hdisj
    have hcard_biUnion : (Finset.univ.biUnion T).card = ∑ i : Fin (K + 1), (T i).card :=
      Finset.card_biUnion (fun i _ j _ hij => hdisj (by simp) (by simp) hij)
    have hle : (Finset.univ.biUnion T).card ≤ N := by
      have := Finset.card_le_univ (Finset.univ.biUnion T)
      rwa [ZMod.card N] at this
    have hsum : ∑ i : Fin (K + 1), (T i).card = (K + 1) * S.card := by
      simp [hTcard]
    have hgt : N < (K + 1) * S.card := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, Finset.mem_univ, forall_const,
    not_forall, exists_prop] at hnotdisj
  obtain ⟨i₁, i₂, hne, hndisj⟩ := hnotdisj
  rw [Finset.not_disjoint_iff] at hndisj
  obtain ⟨z, hz1, hz2⟩ := hndisj
  rcases Finset.mem_image.mp hz1 with ⟨u₁, hu₁, hzu₁⟩
  rcases Finset.mem_image.mp hz2 with ⟨u₂, hu₂, hzu₂⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨i₁, i₂, hlt, u₁, hu₁, u₂, hu₂, ?_⟩
    have : u₁ + t i₁ = u₂ + t i₂ := hzu₁.trans hzu₂.symm
    calc u₁ = (u₁ + t i₁) - t i₁ := by ring
      _ = (u₂ + t i₂) - t i₁ := by rw [this]
      _ = u₂ + (t i₂ - t i₁) := by ring
  · refine ⟨i₂, i₁, hgt, u₂, hu₂, u₁, hu₁, ?_⟩
    have : u₂ + t i₂ = u₁ + t i₁ := hzu₂.trans hzu₁.symm
    calc u₂ = (u₂ + t i₂) - t i₂ := by ring
      _ = (u₁ + t i₁) - t i₂ := by rw [this]
      _ = u₁ + (t i₁ - t i₂) := by ring

/-- Exact algebra of the embedding `φ(s, u) = 2*s + 2*N*u.val` into `ZMod (2^(2*m+1))`:
given `1 ≤ s < b ≤ R` with `4 * (R + 1) ≤ N = 2^m` and `u = v + (s + b)` in `ZMod N`,
the triple `(φ s v, φ s u, φ b w)` solves `x₀ + (N - 1) x₁ + N x₂ = 0` in `ZMod (2^(2*m+1))`,
has pairwise distinct entries none of which is divisible by `N`, and satisfies `N ∤ (x₂ - x₀).val`. -/
private lemma milicevic_embedding_props {m R s b : ℕ}
    (h4R : 4 * (R + 1) ≤ 2 ^ m) (hs1 : 1 ≤ s) (hsR : s ≤ R) (hbR : b ≤ R) (hbs : s < b)
    (u v w : ZMod (2 ^ m)) (huv : u = v + ((s + b : ℕ) : ZMod (2 ^ m))) :
    let N := 2 ^ m
    let r := 2 * m + 1
    let a : Fin 3 → ZMod (2 ^ r) :=
      ![(1 : ZMod (2 ^ r)), ((N - 1 : ℕ) : ZMod (2 ^ r)), (N : ZMod (2 ^ r))]
    let φ : ℕ → ZMod N → ZMod (2 ^ r) :=
      fun t z => ((2 * t + 2 * N * z.val : ℕ) : ZMod (2 ^ r))
    let sol : Fin 3 → ZMod (2 ^ r) := ![φ s v, φ s u, φ b w]
    ∑ i, a i * sol i = 0 ∧
    (∀ i, ¬ (N ∣ (sol i).val)) ∧
    (sol 0 ≠ sol 1 ∧ sol 0 ≠ sol 2 ∧ sol 1 ≠ sol 2) ∧
    ¬ (N ∣ (sol 2 - sol 0).val) := by
  intro N r a φ sol
  have : NeZero N := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < 2))⟩
  have h2r : 2 ^ r = 2 * N * N := by
    dsimp [r, N]
    rw [pow_succ, show 2 * m = m + m by omega, pow_add]
    ring
  have hφ_lt : ∀ (t : ℕ) (z : ZMod N), t ≤ R → 2 * t + 2 * N * z.val < 2 ^ r := by
    intro t z ht
    have hz : z.val < N := ZMod.val_lt z
    have h4RN : 4 * (R + 1) ≤ N := h4R
    rw [h2r]
    nlinarith
  have hφ_val : ∀ (t : ℕ) (z : ZMod N), t ≤ R → (φ t z).val = 2 * t + 2 * N * z.val := by
    intro t z ht
    dsimp [φ]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt t z ht)]
  have hφ_not_dvd : ∀ (t : ℕ) (z : ZMod N), 1 ≤ t → t ≤ R → ¬ (N ∣ (φ t z).val) := by
    intro t z ht1 htR hdvd
    rw [hφ_val t z htR] at hdvd
    have h2N : N ∣ 2 * N * z.val := ⟨2 * z.val, by ring⟩
    have h2t : N ∣ 2 * t := (Nat.dvd_add_left h2N).mp hdvd
    have h2t_pos : 0 < 2 * t := by omega
    have h2t_lt : 2 * t < N := by omega
    exact not_lt_of_ge (Nat.le_of_dvd h2t_pos h2t) h2t_lt
  have hb1 : 1 ≤ b := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Linear equation in `ZMod (2^r)`.
    rw [Fin.sum_univ_three]
    simp only [a, sol, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hcastN : ((((v.val : ℤ) + (s : ℤ) + (b : ℤ) - (u.val : ℤ)) : ℤ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huv]
      push_cast
      ring
    obtain ⟨q, hq⟩ : (N : ℤ) ∣ ((v.val : ℤ) + (s : ℤ) + (b : ℤ) - (u.val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hcastN
    have hZ : ((2 ^ r : ℕ) : ℤ) ∣
        (1 * ((2 * s + 2 * N * v.val : ℕ) : ℤ) +
         ((N - 1 : ℕ) : ℤ) * ((2 * s + 2 * N * u.val : ℕ) : ℤ) +
         (N : ℤ) * ((2 * b + 2 * N * w.val : ℕ) : ℤ)) := by
      have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
        have : 1 ≤ N := by omega
        omega
      refine ⟨q + (u.val : ℤ) + (w.val : ℤ), ?_⟩
      rw [hN1, h2r]
      push_cast
      nlinarith [hq]
    have hcast0 :
        (((1 * ((2 * s + 2 * N * v.val : ℕ) : ℤ) +
           ((N - 1 : ℕ) : ℤ) * ((2 * s + 2 * N * u.val : ℕ) : ℤ) +
           (N : ℤ) * ((2 * b + 2 * N * w.val : ℕ) : ℤ)) : ℤ) : ZMod (2 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).mpr hZ
    push_cast at hcast0
    simpa using hcast0
  · -- Non-divisibility by `N`.
    intro idx
    fin_cases idx
    · exact hφ_not_dvd s v hs1 hsR
    · exact hφ_not_dvd s u hs1 hsR
    · exact hφ_not_dvd b w hb1 hbR
  · -- Pairwise distinctness.
    have hu_ne_v : u ≠ v := by
      intro hEq
      have hsb0 : ((s + b : ℕ) : ZMod N) = 0 := by
        calc ((s + b : ℕ) : ZMod N) = (v + ((s + b : ℕ) : ZMod N)) - v := by ring
          _ = u - v := by rw [← huv]
          _ = 0 := by rw [hEq, sub_self]
      have hdvd : N ∣ s + b := (ZMod.natCast_eq_zero_iff (s + b) N).mp hsb0
      have hpos : 0 < s + b := by omega
      have hlt : s + b < N := by omega
      exact not_lt_of_ge (Nat.le_of_dvd hpos hdvd) hlt
    have h01 : φ s v ≠ φ s u := by
      intro hEq
      have hval := congrArg ZMod.val hEq
      rw [hφ_val s v hsR, hφ_val s u hsR] at hval
      have hNpos : 0 < N := by omega
      have huv_val : v.val = u.val := by nlinarith
      exact hu_ne_v (ZMod.val_injective N huv_val.symm)
    have h02 : φ s v ≠ φ b w := by
      intro hEq
      have hval := congrArg ZMod.val hEq
      rw [hφ_val s v hsR, hφ_val b w hbR] at hval
      have hmod : (2 * s + 2 * N * v.val) % N = (2 * b + 2 * N * w.val) % N := by rw [hval]
      have h1 : (2 * s + 2 * N * v.val) % N = 2 * s := by
        rw [show 2 * s + 2 * N * v.val = 2 * s + N * (2 * v.val) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2 * b + 2 * N * w.val) % N = 2 * b := by
        rw [show 2 * b + 2 * N * w.val = 2 * b + N * (2 * w.val) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have h12 : φ s u ≠ φ b w := by
      intro hEq
      have hval := congrArg ZMod.val hEq
      rw [hφ_val s u hsR, hφ_val b w hbR] at hval
      have hmod : (2 * s + 2 * N * u.val) % N = (2 * b + 2 * N * w.val) % N := by rw [hval]
      have h1 : (2 * s + 2 * N * u.val) % N = 2 * s := by
        rw [show 2 * s + 2 * N * u.val = 2 * s + N * (2 * u.val) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2 * b + 2 * N * w.val) % N = 2 * b := by
        rw [show 2 * b + 2 * N * w.val = 2 * b + N * (2 * w.val) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨h01, h02, h12⟩
  · -- Non-divisibility of `sol 2 - sol 0` by `N`.
    simp only [sol, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    intro hdvd
    have hN_dvd_2r : N ∣ 2 ^ r := ⟨2 * N, by rw [h2r]; ring⟩
    have hZ : (N : ℤ) ∣ (((φ b w).val : ℤ) - ((φ s v).val : ℤ)) := by
      have hmod : ((φ b w - φ s v).val : ℤ) ≡ ((φ b w).val : ℤ) - ((φ s v).val : ℤ)
          [ZMOD (2 ^ r : ℕ)] := by
        rw [Int.modEq_iff_dvd]
        have hcast : (((((φ b w).val : ℤ) - ((φ s v).val : ℤ) - ((φ b w - φ s v).val : ℤ)) : ℤ) :
            ZMod (2 ^ r)) = 0 := by
          push_cast
          simp
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).mp hcast
      have h1 : (N : ℤ) ∣ ((φ b w - φ s v).val : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      have h2 : (N : ℤ) ∣ ((((φ b w).val : ℤ) - ((φ s v).val : ℤ)) - ((φ b w - φ s v).val : ℤ)) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hN_dvd_2r) (Int.modEq_iff_dvd.mp hmod)
      have h3 := dvd_add h2 h1
      simpa using h3
    rw [hφ_val b w hbR, hφ_val s v hsR] at hZ
    have h2N : (N : ℤ) ∣ (2 * (N : ℤ) * ((w.val : ℤ) - (v.val : ℤ))) :=
      ⟨2 * ((w.val : ℤ) - (v.val : ℤ)), by ring⟩
    have hdiff_nat : (N : ℤ) ∣ ((2 * (b - s) : ℕ) : ℤ) := by
      have hsub : ((2 * (b - s) : ℕ) : ℤ) =
          (((2 * b + 2 * N * w.val : ℕ) : ℤ) - ((2 * s + 2 * N * v.val : ℕ) : ℤ)) -
            2 * (N : ℤ) * ((w.val : ℤ) - (v.val : ℤ)) := by
        zify [hbs.le]; ring
      rw [hsub]
      exact dvd_sub hZ h2N
    have hdvd_nat : N ∣ 2 * (b - s) := Int.natCast_dvd_natCast.mp hdiff_nat
    have hpos : 0 < 2 * (b - s) := by omega
    have hlt : 2 * (b - s) < N := by omega
    exact not_lt_of_ge (Nat.le_of_dvd hpos hdvd_nat) hlt

/-- **Main Refutation (`k = 3`, strong form):**
For every `K : ℕ`, there exist `m ≥ 2` and `a = ![1, 2^m - 1, 2^m]` over `ZMod (2^(2*m+1))`
(with `maxDepth a = m + 1`, so `2^(r - maxDepth a) = 2^m`) such that EVERY `K`-colouring of
`ZMod (2^(2*m+1))` admits a monochromatic solution `x : Fin 3 → ZMod (2^(2*m+1))` to
`∑ i, a i * x i = 0` whose entries are pairwise distinct, NONE of which is divisible by `2^m`,
and with `2^m ∤ (x 2 - x 0).val`. -/
theorem milicevic_k3_strong_counterexample (K : ℕ) :
    ∃ (r : ℕ) (_ : 0 < r) (a : Fin 3 → ZMod (2 ^ r)),
      ∀ col : ZMod (2 ^ r) → Fin K,
        ∃ x : Fin 3 → ZMod (2 ^ r),
          (∀ i j, col (x i) = col (x j)) ∧
          ∑ i, a i * x i = 0 ∧
          (∀ i, ¬ (2 ^ (r - maxDepth a) ∣ (x i).val)) ∧
          (x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2) ∧
          ¬ (2 ^ (r - maxDepth a) ∣ (x 2 - x 0).val) := by
  cases K with
  | zero =>
    refine ⟨1, Nat.one_pos, fun _ => 0, fun col => (col 0).elim0⟩
  | succ K' =>
    set K := K' + 1
    have hKpos : 0 < K := Nat.succ_pos K'
    obtain ⟨R, hRpos, hR⟩ := deuber_ramsey K (2 * K) (2 * K) hKpos
    obtain ⟨m, hm2, h4R⟩ : ∃ m : ℕ, 2 ≤ m ∧ 4 * (R + 1) ≤ 2 ^ m :=
      ⟨4 * (R + 1) + 4, by omega, by
        have hlt : 4 * (R + 1) + 4 < 2 ^ (4 * (R + 1) + 4) := Nat.lt_two_pow_self
        omega⟩
    set N := 2 ^ m
    set r := 2 * m + 1
    have : NeZero N := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < 2))⟩
    set a : Fin 3 → ZMod (2 ^ r) :=
      ![(1 : ZMod (2 ^ r)), ((N - 1 : ℕ) : ZMod (2 ^ r)), (N : ZMod (2 ^ r))]
    have hmd : maxDepth a = m + 1 := maxDepth_counterexample m hm2
    have hrmd : r - maxDepth a = m := by rw [hmd]; omega
    refine ⟨r, by omega, a, fun col => ?_⟩
    let φ : ℕ → ZMod N → ZMod (2 ^ r) :=
      fun s u => ((2 * s + 2 * N * u.val : ℕ) : ZMod (2 ^ r))
    let S : Fin K → ℕ → Finset (ZMod N) :=
      fun c s => Finset.univ.filter (fun u : ZMod N => col (φ s u) = c)
    have hheavy : ∀ s : ℕ, ∃ c : Fin K, N ≤ K * (S c s).card := by
      intro s
      have hpart : ∑ c : Fin K, (S c s).card = N := by
        have h1 : ∑ c : Fin K, (S c s).card = (Finset.univ : Finset (ZMod N)).card := by
          simpa [S] using (Finset.card_eq_sum_card_fiberwise
            (f := fun u : ZMod N => col (φ s u))
            (s := (Finset.univ : Finset (ZMod N)))
            (t := (Finset.univ : Finset (Fin K)))
            (fun _ _ => Finset.mem_univ _)).symm
        rwa [Finset.card_univ, ZMod.card N] at h1
      by_contra hall
      push Not at hall
      have hlt : ∑ c : Fin K, K * (S c s).card < ∑ _c : Fin K, N :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hall c)
      rw [← Finset.mul_sum, hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    let χ : ℕ → Fin K := fun s => (hheavy s).choose
    have hχ_spec : ∀ s, N ≤ K * (S (χ s) s).card := fun s => (hheavy s).choose_spec
    obtain ⟨γ, x, hxpos, hx⟩ := hR χ
    let s : ℕ := x 0
    have hs_in : InDeuberSet x (2 * K) s := mem_inDeuberSet_self x (2 * K) 0
    obtain ⟨hsR, hχs⟩ := hx s hs_in
    have hs1 : 1 ≤ s := hxpos 0
    have hSs : N ≤ K * (S γ s).card := hχs ▸ hχ_spec s
    let t : Fin (K + 1) → ZMod N := fun j =>
      ((2 * j.val * s +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * j.val),
          x r : ℕ) : ZMod N)
    obtain ⟨i, j, hij, u, hu, v, hv, huv⟩ := pigeonhole_diff_zmod (S γ s) hSs t
    let b : ℕ := (2 * (j.val - i.val) - 1) * s +
      ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val ≤ 2 * j.val),
        x r
    have hti_add :
        (2 * i.val * s +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * i.val),
            x r) + (s + b) =
        2 * j.val * s +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * j.val),
            x r := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * i.val))
          (Finset.univ.filter (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val ≤ 2 * j.val)) := by
        rw [Finset.disjoint_filter]
        intro r _ h1 h2; omega
      have hunion :
          (Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * i.val)) ∪
          (Finset.univ.filter (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val ≤ 2 * j.val)) =
          Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * j.val) := by
        ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hijv : i.val < j.val := hij
        omega
      have hsum_split :
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * i.val), x r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val ≤ 2 * j.val), x r) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K + 1) => 0 < r.val ∧ r.val ≤ 2 * j.val), x r := by
        rw [← Finset.sum_union hdisj, hunion]
      have hijv : i.val < j.val := hij
      have hcoeff : 2 * i.val * s + (s + (2 * (j.val - i.val) - 1) * s) = 2 * j.val * s := by
        have h1 : 1 ≤ 2 * (j.val - i.val) := by omega
        zify [hijv.le, h1]
        ring
      dsimp [b]
      omega
    have hdiff_eq : t j - t i = ((s + b : ℕ) : ZMod N) := by
      have hcast : t i + ((s + b : ℕ) : ZMod N) = t j := by
        dsimp [t]
        rw [← Nat.cast_add, hti_add]
      rw [← hcast]
      ring
    have hb_in : InDeuberSet x (2 * K) b := by
      have hj2 : 2 * j.val < 2 * K + 1 := by have := j.isLt; omega
      let j₀ : Fin (2 * K + 1) := ⟨2 * j.val, hj2⟩
      let lam : Fin (2 * K + 1) → ℕ := fun r =>
        if r = 0 then 2 * (j.val - i.val) - 1
        else if 2 * i.val < r.val then 1
        else 0
      refine ⟨j₀, lam, ?_, ?_⟩
      · intro r
        dsimp [lam]
        have := j.isLt
        split_ifs <;> omega
      · have hj₀pos : 0 < j₀.val := by
          have : i.val < j.val := hij
          dsimp [j₀]; omega
        have h0lt : (0 : Fin (2 * K + 1)) < j₀ := hj₀pos
        have h0mem : (0 : Fin (2 * K + 1)) ∈ Finset.univ.filter (· < j₀) := by
          simp [h0lt]
        have hsplit0 : ∑ r ∈ Finset.univ.filter (· < j₀), lam r * x r =
            lam 0 * x 0 + ∑ r ∈ (Finset.univ.filter (· < j₀)).erase 0, lam r * x r :=
          (Finset.add_sum_erase _ _ h0mem).symm
        have hlam0 : lam 0 * x 0 = (2 * (j.val - i.val) - 1) * s := by
          simp [lam, s]
        have hmid :
            ∑ r ∈ (Finset.univ.filter (· < j₀)).erase 0, lam r * x r =
            ∑ r ∈ Finset.univ.filter
              (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val < 2 * j.val), x r := by
          have hsub :
              (Finset.univ.filter
                (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val < 2 * j.val)) ⊆
              (Finset.univ.filter (· < j₀)).erase 0 := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
            exact ⟨Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega), Fin.lt_def.mpr hr.2⟩
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hr0 : r ≠ 0 := Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega)
            simp [lam, hr0, hr.1]
          · intro r hr hnot
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hr hnot
            have hr0 : r ≠ 0 := hr.1
            have hrle : ¬ (2 * i.val < r.val) := by
              intro hgt
              exact hnot ⟨hgt, Fin.lt_def.mp hr.2⟩
            simp [lam, hr0, hrle]
        have htop_ins :
            Finset.univ.filter (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val ≤ 2 * j.val) =
            insert j₀ (Finset.univ.filter
              (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val < 2 * j.val)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          have hijv : i.val < j.val := hij
          constructor
          · rintro ⟨h1, h2⟩
            by_cases heq : r.val = 2 * j.val
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · dsimp [j₀]; omega
            · omega
        have hj₀not : j₀ ∉ Finset.univ.filter
            (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val < 2 * j.val) := by
          simp [j₀]
        dsimp [b]
        rw [hsplit0, hlam0, hmid, htop_ins, Finset.sum_insert hj₀not]
        omega
    obtain ⟨hbR, hχb⟩ := hx b hb_in
    have hb_gt_s : s < b := by
      have hijv : i.val < j.val := hij
      have hj2 : 2 * j.val < 2 * K + 1 := by have := j.isLt; omega
      let j₀ : Fin (2 * K + 1) := ⟨2 * j.val, hj2⟩
      have hj₀mem : j₀ ∈ Finset.univ.filter
          (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val ≤ 2 * j.val) := by
        simp [j₀]; omega
      have hsum_pos : 0 < ∑ r ∈ Finset.univ.filter
          (fun r : Fin (2 * K + 1) => 2 * i.val < r.val ∧ r.val ≤ 2 * j.val), x r :=
        lt_of_lt_of_le (hxpos j₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀mem)
      have h1 : 1 ≤ 2 * (j.val - i.val) - 1 := by omega
      have h2 : s ≤ (2 * (j.val - i.val) - 1) * s := Nat.le_mul_of_pos_left s h1
      dsimp [b]
      omega
    have hSb : N ≤ K * (S γ b).card := hχb ▸ hχ_spec b
    have hSb_ne : (S γ b).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.mul_zero] at hSb
      exact NeZero.ne N (Nat.eq_zero_of_le_zero hSb)
    obtain ⟨w, hw⟩ := hSb_ne
    have hcol_u : col (φ s u) = γ := (Finset.mem_filter.mp hu).2
    have hcol_v : col (φ s v) = γ := (Finset.mem_filter.mp hv).2
    have hcol_w : col (φ b w) = γ := (Finset.mem_filter.mp hw).2
    have huv_sb : u = v + ((s + b : ℕ) : ZMod N) := by rw [huv, hdiff_eq]
    obtain ⟨hsum, hndvd, hdist, hdiff_ndvd⟩ :=
      milicevic_embedding_props h4R hs1 hsR hbR hb_gt_s u v w huv_sb
    let sol : Fin 3 → ZMod (2 ^ r) := ![φ s v, φ s u, φ b w]
    refine ⟨sol, ?_, hsum, ?_, hdist, ?_⟩
    · intro p₁ p₂
      fin_cases p₁ <;> fin_cases p₂ <;> simp [sol, hcol_u, hcol_v, hcol_w]
    · rw [hrmd]; exact hndvd
    · rw [hrmd]; exact hdiff_ndvd

/--
Milićević [ElJo23, Conjecture 11.1] conjectures the following 2-adic variant. For any
$k \in \mathbb{N}$, there exists $K = K(k)$ such that the following is true. Let $r$ be a
positive integer, and let $a_1, \dots, a_k \in \mathbb{Z}/2^r\mathbb{Z}$. Let $d$ be the largest
integer such that $\sum_{i \in I} a_i \equiv 0 \pmod{2^d}$ for some non-empty subset
$I \subset [k]$. Then there is a $K$-colouring of $\mathbb{Z}/2^r\mathbb{Z}$ such that all
monochromatic solutions $x = (x_1, \dots, x_k)$ to the equation
$a_1x_1 + \cdots + a_kx_k = 0$ satisfy $x_i \equiv 0 \pmod{2^{r-d}}$ for all $i = 1, \dots, k$.

Milićević remarks that, if true, this would imply the Rado boundedness conjecture by a
compactness argument.
-/
theorem green_21.variants.milicevic : ¬ (∀ k : ℕ, ∃ K : ℕ, ∀ r : ℕ, 0 < r →
    ∀ a : Fin k → ZMod (2 ^ r), ∃ col : ZMod (2 ^ r) → Fin K,
      ∀ x : Fin k → ZMod (2 ^ r), (∀ i j, col (x i) = col (x j)) →
        ∑ i, a i * x i = 0 → ∀ i, 2 ^ (r - maxDepth a) ∣ (x i).val) := by
  intro hmil
  obtain ⟨K, hK⟩ := hmil 3
  obtain ⟨r, hr, a, hcounter⟩ := milicevic_k3_strong_counterexample K
  obtain ⟨col, hcol⟩ := hK r hr a
  obtain ⟨x, hmono, hsum, hndvd, _, _⟩ := hcounter col
  exact hndvd 0 (hcol x hmono hsum 0)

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
