/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 128

*Reference:* [erdosproblems.com/128](https://www.erdosproblems.com/128)
-/

@[expose] public section

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

namespace Erdos128

/-!
## Elementary All-`n` Structural Theorems and Bounds

We prove:
1. `exists_finset_card_two_mul_edges_le_weighted`: exact concave rounding of any fractional
   `[0, 1]`-weighting `x : V → ℚ` summing to `k` to an actual `k`-subset `S : Finset V`.
2. `exists_half_two_mul_edges_le_alpha_mul_deficit`: every triangle-free graph on `n` vertices
   with independence number `a < ⌊n/2⌋` has a `⌊n/2⌋`-subset with `2 * e(S) ≤ a * (⌊n/2⌋ - a)`.
3. `erdos_128_exact_50_alpha_ge_two_fifths`: exact `1/50` sparse-halves theorem for every
   finite graph with `α(G) ≥ 2n/5` (zero asymptotics; matching Razborov 2022's `α ≥ 2n/5` regime).
4. `erdos_128_exact_50_edge_dense` and `erdos_128_exact_50_edge_sparse`: exact `1/50` theorem
   for all finite graphs with `e(G) ≥ n^2 / 5` or `e(G) ≤ 2n^2 / 25`.
5. `erdos_128_exact_50_alpha_le_sixth`: exact `1/50` theorem for all finite graphs with
   `α(G) ≤ n / 6`.
6. `erdos_128_constant_36`: unconditional all-`n` sparse-halves theorem with constant `1/36`
   (`36 * e(V') > n^2 → ¬ G.CliqueFree 3` for every finite graph, with zero asymptotic error terms).
7. `erdos_128_exact_50_girth_ge_five_of_ge_38`: exact `1/50` sparse-halves theorem for every
   finite girth-`≥ 5` graph on `n ≥ 38` vertices (explicit finite threshold for Razborov 2022).
8. `erdos_128_edge_tr4_bound`: exact finite-`n` edge-neighborhood / `Tr(A⁴)` sparse-halves theorem
   (`4 * n^2 * (n^2 - 2E) * e(S) + 8 * E^3 ≤ E * n^2 * (n^2 - 2E)`).
-/

omit [Fintype V] in
/-- Twice the number of edges in `G.induce (A : Set V)` equals the sum of internal degrees. -/
lemma twice_induce_edgeSet_ncard [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    2 * (G.induce (A : Set V)).edgeSet.ncard = ∑ u ∈ A, (A.filter (G.Adj u)).card := by
  classical
  let H := G.induce (A : Set V)
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hedge : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [← hedge, ← hhand]
  have hdeg : ∀ x : (A : Set V), H.degree x = (A.filter (G.Adj x.1)).card := by
    intro x
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hy
      exact Finset.mem_filter.mpr ⟨y.2, hy⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      have hw' := Finset.mem_filter.mp hw
      refine ⟨⟨w, hw'.1⟩, ?_, rfl⟩
      rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
      exact hw'.2
  calc ∑ x : (A : Set V), H.degree x
      = ∑ x : (A : Set V), (A.filter (G.Adj x.1)).card :=
        Finset.sum_congr rfl fun x _ => hdeg x
    _ = ∑ u ∈ A, (A.filter (G.Adj u)).card := by
        refine Finset.sum_bij (fun x _ => x.1) (fun x _ => x.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)

/-- Twice the total number of edges in `G` equals the sum of vertex degrees. -/
lemma twice_edgeSet_ncard [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ u : V, (Finset.univ.filter (G.Adj u)).card := by
  classical
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [← hedge, ← hhand]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborSet]

/-- In a triangle-free graph, the neighborhood of every vertex is an independent set. -/
lemma isIndep_filter_adj_of_cliqueFree_three [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (v : V) :
    ∀ x ∈ Finset.univ.filter (G.Adj v), ∀ y ∈ Finset.univ.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
  have hvy : G.Adj v y := (Finset.mem_filter.mp hy).2
  have h1 : v ≠ x := G.ne_of_adj hvx
  have h2 : v ≠ y := G.ne_of_adj hvy
  have h3 : x ≠ y := G.ne_of_adj hxy
  refine hcf ({v, x, y} : Finset V) ⟨?_, ?_⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact hvx
    · exact hvy
    · exact hvx.symm
    · exact absurd rfl hpq
    · exact hxy
    · exact hvy.symm
    · exact hxy.symm
    · exact absurd rfl hpq
  · rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

omit [Fintype V] in
/-- Directed edge count between two disjoint finsets is symmetric. -/
lemma sum_filter_adj_comm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hv => h hv.symm
    simp [h, h']

/-- **Exact Concave Rounding Lemma:** for any rational weighting `x : V → ℚ` with `0 ≤ x v ≤ 1`
and `∑ v, x v = k`, there exists a `k`-element finset `S : Finset V` whose edge count satisfies
`2 * e(G[S]) ≤ ∑ u, ∑ v, if G.Adj u v then x u * x v else 0`. -/
theorem exists_finset_card_two_mul_edges_le_weighted [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (x : V → ℚ)
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∀ v, x v ≤ 1) (hsum : ∑ v : V, x v = (k : ℚ)) :
    ∃ S : Finset V, S.card = k ∧
      ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℚ) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  classical
  let Q : (V → ℚ) → ℚ := fun y => ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0
  let F : (V → ℚ) → Finset V := fun y => Finset.univ.filter fun w => 0 < y w ∧ y w < 1
  suffices hmain : ∀ m : ℕ, ∀ y : V → ℚ, (F y).card ≤ m →
      (∀ v, 0 ≤ y v) → (∀ v, y v ≤ 1) → (∑ v : V, y v = (k : ℚ)) →
      ∃ S : Finset V, S.card = k ∧
        ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℚ) ≤ Q y from
    hmain (F x).card x le_rfl hx0 hx1 hsum
  intro m
  induction m with
  | zero =>
    intro y hF hy0 hy1 hysum
    have hFempty : F y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    have hy01 : ∀ w : V, y w = 0 ∨ y w = 1 := by
      intro w
      have hnot : ¬ (0 < y w ∧ y w < 1) := by
        intro h
        have hmem : w ∈ F y := Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩
        rw [hFempty] at hmem
        exact Finset.notMem_empty w hmem
      have h0 := hy0 w
      have h1 := hy1 w
      by_cases hw0 : y w = 0
      · exact Or.inl hw0
      · by_cases hw1 : y w = 1
        · exact Or.inr hw1
        · exfalso
          exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hw0), lt_of_le_of_ne h1 hw1⟩
    let S : Finset V := Finset.univ.filter fun w => y w = 1
    have hSsum : ∑ w : V, y w = (S.card : ℚ) := by
      have h1 : ∀ w : V, y w = if y w = 1 then (1 : ℚ) else 0 := by
        intro w
        rcases hy01 w with h0 | h1
        · simp [h0]
        · simp [h1]
      calc ∑ w : V, y w = ∑ w : V, (if y w = 1 then (1 : ℚ) else 0) :=
            Finset.sum_congr rfl fun w _ => h1 w
        _ = (S.card : ℚ) := by simp [S, Finset.sum_boole]
    have hScard : S.card = k := by
      have : (S.card : ℚ) = (k : ℚ) := hSsum.symm.trans hysum
      exact_mod_cast this
    refine ⟨S, hScard, ?_⟩
    rw [twice_induce_edgeSet_ncard G S]
    have hQeq : Q y = ((∑ u ∈ S, (S.filter (G.Adj u)).card : ℕ) : ℚ) := by
      simp only [Q, Nat.cast_sum, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      have houter : ∀ u : V, (∑ v : V, if G.Adj u v then y u * y v else 0) =
          if u ∈ S then ∑ v ∈ S, if G.Adj u v then (1 : ℚ) else 0 else 0 := by
        intro u
        by_cases huS : u ∈ S
        · have hyu : y u = 1 := (Finset.mem_filter.mp huS).2
          rw [if_pos huS]
          have hinner : ∀ v : V, (if G.Adj u v then y u * y v else 0) =
              if v ∈ S then (if G.Adj u v then (1 : ℚ) else 0) else 0 := by
            intro v
            by_cases hvS : v ∈ S
            · have hyv : y v = 1 := (Finset.mem_filter.mp hvS).2
              simp [hvS, hyu, hyv]
            · have hyv0 : y v = 0 := by
                rcases hy01 v with h0 | h1
                · exact h0
                · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩) hvS
              simp [hvS, hyv0]
          rw [Finset.sum_congr rfl fun v _ => hinner v, ← Finset.sum_filter]
          congr 1
          ext v
          simp
        · have hyu0 : y u = 0 := by
            rcases hy01 u with h0 | h1
            · exact h0
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩) huS
          simp [huS, hyu0]
      rw [Finset.sum_congr rfl fun u _ => houter u, ← Finset.sum_filter]
      congr 1
      ext u
      simp
    rw [hQeq]
  | succ m ih =>
    intro y hF hy0 hy1 hysum
    by_cases hle : (F y).card ≤ m
    · exact ih y hle hy0 hy1 hysum
    have hcard_eq : (F y).card = m + 1 := by omega
    by_cases hm0 : m = 0
    · exfalso
      have hcard1 : (F y).card = 1 := by omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
      have huF : u ∈ F y := hu_eq ▸ Finset.mem_singleton_self u
      have hu_bounds : 0 < y u ∧ y u < 1 := (Finset.mem_filter.mp huF).2
      have hrest01 : ∀ w ∈ Finset.univ.erase u, y w = 0 ∨ y w = 1 := by
        intro w hw
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hwnot : w ∉ F y := by rw [hu_eq]; simp [hwu]
        have hnot : ¬ (0 < y w ∧ y w < 1) := fun h =>
          hwnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
        by_cases hw0 : y w = 0
        · exact Or.inl hw0
        · by_cases hw1 : y w = 1
          · exact Or.inr hw1
          · exact absurd ⟨lt_of_le_of_ne (hy0 w) (Ne.symm hw0), lt_of_le_of_ne (hy1 w) hw1⟩ hnot
      let S₁ : Finset V := (Finset.univ.erase u).filter fun w => y w = 1
      have hrest_sum : ∑ w ∈ Finset.univ.erase u, y w = (S₁.card : ℚ) := by
        have h1 : ∀ w ∈ Finset.univ.erase u, y w = if y w = 1 then (1 : ℚ) else 0 := by
          intro w hw
          rcases hrest01 w hw with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        simp [S₁]
      have hsplit : y u + ∑ w ∈ Finset.univ.erase u, y w = (k : ℚ) := by
        rw [Finset.add_sum_erase Finset.univ y (Finset.mem_univ u)]
        exact hysum
      rw [hrest_sum] at hsplit
      have hlt1 : (S₁.card : ℚ) < (k : ℚ) := by linarith
      have hlt2 : (k : ℚ) < (S₁.card : ℚ) + 1 := by linarith
      have h1_nat : S₁.card < k := by exact_mod_cast hlt1
      have h2_nat : k < S₁.card + 1 := by exact_mod_cast hlt2
      omega
    have hgt1 : 1 < (F y).card := by omega
    obtain ⟨u₀, hu₀F, v₀, hv₀F, huv₀⟩ := Finset.one_lt_card.mp hgt1
    let s : V → ℚ := fun a => ∑ w : V, if G.Adj a w then y w else 0
    -- Orient `(u, v)` so `s u ≤ s v`.
    let u : V := if s u₀ ≤ s v₀ then u₀ else v₀
    let v : V := if s u₀ ≤ s v₀ then v₀ else u₀
    have huF : u ∈ F y := by
      dsimp only [u]; split_ifs <;> assumption
    have hvF : v ∈ F y := by
      dsimp only [v]; split_ifs <;> assumption
    have huv : u ≠ v := by
      dsimp only [u, v]; split_ifs
      · exact huv₀
      · exact huv₀.symm
    have hsu_le_sv : s u ≤ s v := by
      dsimp only [u, v]; split_ifs with h
      · exact h
      · exact le_of_not_ge h
    have hu_b : 0 < y u ∧ y u < 1 := (Finset.mem_filter.mp huF).2
    have hv_b : 0 < y v ∧ y v < 1 := (Finset.mem_filter.mp hvF).2
    let t : ℚ := min (1 - y u) (y v)
    have ht_pos : 0 < t := lt_min (by linarith) hv_b.1
    have ht_le1 : t ≤ 1 - y u := min_le_left _ _
    have ht_le2 : t ≤ y v := min_le_right _ _
    let δ : V → ℚ := fun a => (if a = u then t else 0) + (if a = v then -t else 0)
    let y' : V → ℚ := fun a => y a + δ a
    have hy'u : y' u = y u + t := by simp [y', δ, huv]
    have hy'v : y' v = y v - t := by simp [y', δ, huv.symm, sub_eq_add_neg]
    have hy'oth : ∀ w : V, w ≠ u → w ≠ v → y' w = y w := by
      intro w hwu hwv; simp [y', δ, hwu, hwv]
    have hy'0 : ∀ w : V, 0 ≤ y' w := by
      intro w
      by_cases hwu : w = u
      · subst hwu; rw [hy'u]; linarith
      · by_cases hwv : w = v
        · subst hwv; rw [hy'v]; linarith
        · rw [hy'oth w hwu hwv]; exact hy0 w
    have hy'1 : ∀ w : V, y' w ≤ 1 := by
      intro w
      by_cases hwu : w = u
      · subst hwu; rw [hy'u]; linarith
      · by_cases hwv : w = v
        · subst hwv; rw [hy'v]; linarith
        · rw [hy'oth w hwu hwv]; exact hy1 w
    have hδ_sum : ∑ w : V, δ w = 0 := by
      simp only [δ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hy'sum : ∑ w : V, y' w = (k : ℚ) := by
      simp only [y', Finset.sum_add_distrib, hysum, hδ_sum, add_zero]
    have hF_sub : F y' ⊆ F y := by
      intro w hw
      by_cases hwu : w = u
      · subst hwu; exact huF
      · by_cases hwv : w = v
        · subst hwv; exact hvF
        · have hw' := (Finset.mem_filter.mp hw).2
          rw [hy'oth w hwu hwv] at hw'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw'⟩
    have hF_ssub : F y' ⊂ F y := by
      rw [Finset.ssubset_iff_of_subset hF_sub]
      by_cases hmin : 1 - y u ≤ y v
      · refine ⟨u, huF, ?_⟩
        intro hm
        have h1 : y' u < 1 := (Finset.mem_filter.mp hm).2.2
        have hteq : t = 1 - y u := min_eq_left hmin
        rw [hy'u, hteq] at h1
        linarith
      · refine ⟨v, hvF, ?_⟩
        intro hm
        have h0 : 0 < y' v := (Finset.mem_filter.mp hm).2.1
        have hteq : t = y v := min_eq_right (le_of_not_ge hmin)
        rw [hy'v, hteq] at h0
        linarith
    have hF'le : (F y').card ≤ m := by
      have hlt := Finset.card_lt_card hF_ssub
      omega
    -- Compute `Q y' - Q y = 2 * t * (s u - s v) - (if G.Adj u v then 2 * t^2 else 0) ≤ 0`.
    have hQ_le : Q y' ≤ Q y := by
      have hexpand : ∀ a b : V, (if G.Adj a b then y' a * y' b else 0) =
          (if G.Adj a b then y a * y b else 0) +
          (if G.Adj a b then δ a * y b else 0) +
          (if G.Adj a b then y a * δ b else 0) +
          (if G.Adj a b then δ a * δ b else 0) := by
        intro a b
        by_cases h : G.Adj a b
        · simp only [h, ↓reduceIte, y']; ring
        · simp [h]
      have hQsplit : Q y' = Q y +
          (∑ a : V, ∑ b : V, if G.Adj a b then δ a * y b else 0) +
          (∑ a : V, ∑ b : V, if G.Adj a b then y a * δ b else 0) +
          (∑ a : V, ∑ b : V, if G.Adj a b then δ a * δ b else 0) := by
        simp only [Q, hexpand, Finset.sum_add_distrib]
      have hterm1 : (∑ a : V, ∑ b : V, if G.Adj a b then δ a * y b else 0) = t * (s u - s v) := by
        have hfact : ∀ a : V, (∑ b : V, if G.Adj a b then δ a * y b else 0) = δ a * s a := by
          intro a
          simp only [s, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun a _ => hfact a]
        have hsplit_δ : ∀ a : V, δ a * s a =
            (if a = u then t * s u else 0) + (if a = v then -t * s v else 0) := by
          intro a
          dsimp only [δ]
          by_cases hau : a = u
          · subst hau; simp [huv]
          · by_cases hav : a = v
            · subst hav; simp [huv.symm]
            · simp [hau, hav]
        rw [Finset.sum_congr rfl fun a _ => hsplit_δ a, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hterm2 : (∑ a : V, ∑ b : V, if G.Adj a b then y a * δ b else 0) = t * (s u - s v) := by
        rw [Finset.sum_comm]
        have hswap : (∑ b : V, ∑ a : V, if G.Adj a b then y a * δ b else 0) =
            ∑ b : V, ∑ a : V, if G.Adj b a then δ b * y a else 0 := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          by_cases h : G.Adj a b
          · simp [h, h.symm, mul_comm]
          · have h' : ¬ G.Adj b a := fun hb => h hb.symm
            simp [h, h']
        rw [hswap, hterm1]
      have hterm3 : (∑ a : V, ∑ b : V, if G.Adj a b then δ a * δ b else 0) ≤ 0 := by
        have hrow : ∀ a : V, (∑ b : V, if G.Adj a b then δ a * δ b else 0) =
            δ a * ((if G.Adj a u then t else 0) + (if G.Adj a v then -t else 0)) := by
          intro a
          have h1 : ∀ b : V, (if G.Adj a b then δ a * δ b else 0) =
              δ a * ((if b = u then (if G.Adj a u then t else 0) else 0) +
                     (if b = v then (if G.Adj a v then -t else 0) else 0)) := by
            intro b
            dsimp only [δ]
            by_cases hbu : b = u
            · subst hbu
              simp [huv]
            · by_cases hbv : b = v
              · subst hbv
                simp [huv.symm]
              · simp [hbu, hbv]
          rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_congr rfl fun a _ => hrow a]
        have hcol : ∀ a : V,
            δ a * ((if G.Adj a u then t else 0) + (if G.Adj a v then -t else 0)) =
            (if a = u then t * (if G.Adj u v then -t else 0) else 0) +
            (if a = v then (-t) * (if G.Adj v u then t else 0) else 0) := by
          intro a
          dsimp only [δ]
          by_cases hau : a = u
          · subst hau
            simp [huv]
          · by_cases hav : a = v
            · subst hav
              simp [huv.symm]
            · simp [hau, hav]
        rw [Finset.sum_congr rfl fun a _ => hcol a, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hadj : G.Adj u v
        · simp only [hadj, hadj.symm, ↓reduceIte]
          nlinarith
        · have hadj' : ¬ G.Adj v u := fun h => hadj h.symm
          simp [hadj, hadj']
      rw [hQsplit, hterm1, hterm2]
      nlinarith
    obtain ⟨S, hScard, hSle⟩ := ih y' hF'le hy'0 hy'1 hy'sum
    exact ⟨S, hScard, le_trans hSle hQ_le⟩

/-- Quadratic edge-weight sum on a partition `V = A ⊔ B ⊔ C` where `A` is independent and
`x` takes constant values `cA`, `0`, `cC` on `A`, `B`, `C` respectively. -/
lemma weighted_sum_indep_zero_const [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A C : Finset V} (hAC : Disjoint A C) (hAind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (cA cC : ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then
        (if u ∈ A then cA else if u ∈ C then cC else 0) *
        (if v ∈ A then cA else if v ∈ C then cC else 0) else 0) =
      2 * cA * cC * ((∑ u ∈ C, (A.filter (G.Adj u)).card : ℕ) : ℚ) +
      cC * cC * ((∑ u ∈ C, (C.filter (G.Adj u)).card : ℕ) : ℚ) := by
  let x : V → ℚ := fun w => if w ∈ A then cA else if w ∈ C then cC else 0
  have hnotA : ∀ w ∈ C, w ∉ A := fun w hw => Finset.disjoint_right.mp hAC hw
  have hxA : ∀ w ∈ A, x w = cA := fun w hw => if_pos hw
  have hxC : ∀ w ∈ C, x w = cC := fun w hw => by simp [x, hnotA w hw, hw]
  have hxO : ∀ w : V, w ∉ A → w ∉ C → x w = 0 := fun w h1 h2 => by simp [x, h1, h2]
  have hsum_AC : ∀ f : V → ℚ, (∀ w, w ∉ A → w ∉ C → f w = 0) →
      ∑ w : V, f w = (∑ w ∈ A, f w) + ∑ w ∈ C, f w := by
    intro f hf
    rw [← Finset.sum_union hAC]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    rw [Finset.mem_union, not_or] at hw
    exact hf w hw.1 hw.2
  have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then x u * x v else 0) =
      (∑ v ∈ A, if G.Adj u v then x u * cA else 0) +
      (∑ v ∈ C, if G.Adj u v then x u * cC else 0) := by
    intro u
    rw [hsum_AC (fun v => if G.Adj u v then x u * x v else 0) (fun v h1 h2 => by
      simp [hxO v h1 h2])]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => by simp [hxA v hv]
    · refine Finset.sum_congr rfl fun v hv => by simp [hxC v hv]
  change (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) = _
  rw [Finset.sum_congr rfl fun u _ => hinner u]
  rw [hsum_AC _ (fun u h1 h2 => by simp [hxO u h1 h2])]
  have hpartA : ∑ u ∈ A, ((∑ v ∈ A, if G.Adj u v then x u * cA else 0) +
      ∑ v ∈ C, if G.Adj u v then x u * cC else 0) =
      cA * cC * ((∑ u ∈ A, (C.filter (G.Adj u)).card : ℕ) : ℚ) := by
    have h1 : ∀ u ∈ A, (∑ v ∈ A, if G.Adj u v then x u * cA else 0) = 0 := by
      intro u hu
      exact Finset.sum_eq_zero fun v hv => if_neg (hAind u hu v hv)
    have h2 : ∀ u ∈ A, (∑ v ∈ C, if G.Adj u v then x u * cC else 0) =
        cA * cC * ((C.filter (G.Adj u)).card : ℚ) := by
      intro u hu
      rw [hxA u hu, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun u hu => by rw [h1 u hu, zero_add, h2 u hu]]
    rw [← Finset.mul_sum, Nat.cast_sum]
  have hpartC : ∑ u ∈ C, ((∑ v ∈ A, if G.Adj u v then x u * cA else 0) +
      ∑ v ∈ C, if G.Adj u v then x u * cC else 0) =
      cC * cA * ((∑ u ∈ C, (A.filter (G.Adj u)).card : ℕ) : ℚ) +
      cC * cC * ((∑ u ∈ C, (C.filter (G.Adj u)).card : ℕ) : ℚ) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ u ∈ C, (∑ v ∈ A, if G.Adj u v then x u * cA else 0) =
          cC * cA * ((A.filter (G.Adj u)).card : ℚ) := by
        intro u hu
        rw [hxC u hu, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Nat.cast_sum]
    · have h2 : ∀ u ∈ C, (∑ v ∈ C, if G.Adj u v then x u * cC else 0) =
          cC * cC * ((C.filter (G.Adj u)).card : ℚ) := by
        intro u hu
        rw [hxC u hu, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Nat.cast_sum]
  rw [hpartA, hpartC, sum_filter_adj_comm G A C]
  ring

/-- Pure rational cancellation lemma for the `b < m` branch of the `(I, H, L)` sparse-halves theorem. -/
lemma arith_ihl_contra {a m b l mH eIL eHL E2L : ℚ}
    (ha0 : 0 ≤ a) (hm_pos : 0 < m) (hmH_pos : 0 < mH) (hl_pos : 0 < l)
    (hb_le : b ≤ m) (hml : m + mH ≤ l) (hE2_nn : 0 ≤ E2L)
    (h_ab : eIL ≤ a * b) (h_deg : eIL + eHL + E2L ≤ l * a)
    (hI_q : a * m < 2 * (m / l) * eIL + (m / l) * (m / l) * E2L)
    (hH_q : a * m < 2 * (mH / l) * eHL + (mH / l) * (mH / l) * E2L) : False := by
  set tI := m / l
  set tH := mH / l
  have htI_pos : 0 < tI := div_pos hm_pos hl_pos
  have htH_pos : 0 < tH := div_pos hmH_pos hl_pos
  have hsum_t : tI + tH ≤ 1 := by
    dsimp only [tI, tH]; rw [← add_div, div_le_one hl_pos]; exact hml
  have hcomb1 : tH * (a * m) < tH * (2 * tI * (a * b) + tI * tI * E2L) := by
    have hle : 2 * tI * eIL + tI * tI * E2L ≤ 2 * tI * (a * b) + tI * tI * E2L := by
      have := mul_le_mul_of_nonneg_left h_ab (by linarith : 0 ≤ 2 * tI)
      linarith
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hI_q hle) htH_pos
  have hcomb2 : tI * (tH * (a * m) + tI * (a * m)) < tI * (tI * tH * (2 * l * a - E2L)) := by
    have h1 := mul_lt_mul_of_pos_left hI_q htH_pos
    have h2 := mul_lt_mul_of_pos_left hH_q htI_pos
    have hsum_lt : tH * (a * m) + tI * (a * m) <
        tI * tH * (2 * eIL + 2 * eHL + (tI + tH) * E2L) := by
      have hid : tH * (2 * tI * eIL + tI * tI * E2L) + tI * (2 * tH * eHL + tH * tH * E2L) =
          tI * tH * (2 * eIL + 2 * eHL + (tI + tH) * E2L) := by ring
      linarith
    have hstep2 : 2 * eIL + 2 * eHL + (tI + tH) * E2L ≤ 2 * l * a - E2L := by
      have := mul_le_mul_of_nonneg_right hsum_t hE2_nn
      linarith
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 (le_of_lt (mul_pos htI_pos htH_pos))
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hsum_lt hstep3) htI_pos
  have hW_ge : 4 * tI * tH ≤ tH + tI * (tI + tH) := by
    have h1 : (m + mH) ^ 2 ≤ mH * l + m * (m + mH) := by
      have := mul_le_mul_of_nonneg_left hml (le_of_lt hmH_pos)
      nlinarith
    have h2 : 4 * m * mH ≤ (m + mH) ^ 2 := by nlinarith [sq_nonneg (mH - m)]
    have hdiv := div_le_div_of_nonneg_right (le_trans h2 h1) (sq_nonneg l)
    have hlhs : 4 * m * mH / l ^ 2 = 4 * tI * tH := by
      dsimp only [tI, tH]; field_simp [ne_of_gt hl_pos]
    have hrhs : (mH * l + m * (m + mH)) / l ^ 2 = tH + tI * (tI + tH) := by
      dsimp only [tI, tH]; field_simp [ne_of_gt hl_pos]
    rwa [hlhs, hrhs] at hdiv
  have htl_eq : tI * l = m := div_mul_cancel₀ m (ne_of_gt hl_pos)
  have htot : (tH + tI * (tI + tH)) * (a * m) < 2 * tI * tH * a * (b + m) := by
    have hadd := add_lt_add hcomb1 hcomb2
    have hlhs : tH * (a * m) + tI * (tH * (a * m) + tI * (a * m)) =
        (tH + tI * (tI + tH)) * (a * m) := by ring
    have hrhs : tH * (2 * tI * (a * b) + tI * tI * E2L) +
        tI * (tI * tH * (2 * l * a - E2L)) = 2 * tI * tH * a * (b + tI * l) := by ring
    rw [hlhs, hrhs, htl_eq] at hadd
    exact hadd
  have hlb : 4 * tI * tH * (a * m) ≤ (tH + tI * (tI + tH)) * (a * m) :=
    mul_le_mul_of_nonneg_right hW_ge (mul_nonneg ha0 (le_of_lt hm_pos))
  have hub : 2 * tI * tH * a * (b + m) ≤ 4 * tI * tH * (a * m) := by
    have hcoeff : 0 ≤ 2 * tI * tH * a := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : b + m ≤ 2 * m) hcoeff
    linarith
  linarith

/-- **Universal `(I, H, L)` Sparse-Halves Theorem:**
Every finite triangle-free graph `G` on `n` vertices whose maximum independent set size `a = α(G)`
satisfies `a < ⌊n/2⌋` contains an induced subgraph `S` of size `k = ⌊n/2⌋` with
`2 * e(G[S]) ≤ a * (k - a)`. -/
theorem exists_half_two_mul_edges_le_alpha_mul_deficit [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {I : Finset V} (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hImax : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → A.card ≤ I.card)
    (halt : I.card < Fintype.card V / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      2 * (G.induce (S : Set V)).edgeSet.ncard ≤ I.card * (Fintype.card V / 2 - I.card) := by
  classical
  set n := Fintype.card V
  set k := n / 2
  set a := I.card
  set m := k - a
  have hk2 : 2 * k ≤ n := Nat.mul_div_le n 2
  have hm_pos : 1 ≤ m := by omega
  have hdeg_le_a : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ a := fun v =>
    hImax _ (isIndep_filter_adj_of_cliqueFree_three hcf v)
  let R : Finset V := Finset.univ \ I
  let H : Finset V := R.filter fun u => a < 2 * (I.filter (G.Adj u)).card
  let L : Finset V := R \ H
  have hH_ind : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hx_gt : a < 2 * (I.filter (G.Adj x)).card := (Finset.mem_filter.mp hx).2
    have hy_gt : a < 2 * (I.filter (G.Adj y)).card := (Finset.mem_filter.mp hy).2
    have hdisj : Disjoint (I.filter (G.Adj x)) (I.filter (G.Adj y)) := by
      rw [Finset.disjoint_left]
      intro w hwx hwy
      have hwx' := (Finset.mem_filter.mp hwx).2
      have hwy' := (Finset.mem_filter.mp hwy).2
      exact isIndep_filter_adj_of_cliqueFree_three hcf w x
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx'.symm⟩) y
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwy'.symm⟩) hxy
    have hunion : I.filter (G.Adj x) ∪ I.filter (G.Adj y) ⊆ I :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    omega
  set h := H.card
  have hh_le_a : h ≤ a := hImax H hH_ind
  have hHR : H ⊆ R := Finset.filter_subset _ _
  have hIR_disj : Disjoint I R := Finset.sdiff_disjoint.symm
  have hIH_disj : Disjoint I H := Disjoint.mono_right hHR hIR_disj
  have hIL_disj : Disjoint I L := Disjoint.mono_right Finset.sdiff_subset hIR_disj
  have hHL_disj : Disjoint H L := Finset.sdiff_disjoint.symm
  set l := L.card
  have hl_eq : l = n - a - h := by
    have hRcard : R.card = n - a := by
      dsimp only [R, n, a]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    dsimp only [l, L, h]
    rw [Finset.card_sdiff_of_subset hHR, hRcard]
  have hl_ge_2m : 2 * m ≤ l := by omega
  have hl_pos : 0 < l := by omega
  -- Take a maximum independent set `J ⊆ L` of size `b = α(G[L])`.
  let indepL : Finset (Finset V) :=
    L.powerset.filter fun A => ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  have hneL : indepL.Nonempty := ⟨∅, by simp [indepL]⟩
  obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image indepL Finset.card hneL
  have hJL : J ⊆ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hJmem).1
  have hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJmem).2
  set b := J.card
  by_cases hbm : m ≤ b
  · -- Case 1 (`b ≥ m`): pick any `m`-subset `T ⊆ J`, take `S = I ∪ T`!
    obtain ⟨T, hTJ, hTcard⟩ := Finset.exists_subset_card_eq hbm
    have hTL : T ⊆ L := hTJ.trans hJL
    have hIT_disj : Disjoint I T := Disjoint.mono_right hTL hIL_disj
    refine ⟨I ∪ T, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hIT_disj, hTcard]; omega
    · rw [twice_induce_edgeSet_ncard G (I ∪ T), Finset.sum_union hIT_disj]
      have hTind : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy => hJind x (hTJ hx) y (hTJ hy)
      have hpartI : ∑ w ∈ I, ((I ∪ T).filter (G.Adj w)).card = ∑ u ∈ T, (I.filter (G.Adj u)).card := by
        have h1 : ∀ w ∈ I, ((I ∪ T).filter (G.Adj w)).card = (T.filter (G.Adj w)).card := by
          intro w hw
          congr 1; ext z
          simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun ⟨hz, hadj⟩ => ⟨hz.resolve_left fun hzI => hIind w hw z hzI hadj, hadj⟩,
            fun ⟨hzT, hadj⟩ => ⟨Or.inr hzT, hadj⟩⟩
        rw [Finset.sum_congr rfl h1, sum_filter_adj_comm G I T]
      have hpartT : ∑ u ∈ T, ((I ∪ T).filter (G.Adj u)).card = ∑ u ∈ T, (I.filter (G.Adj u)).card := by
        refine Finset.sum_congr rfl fun u hu => ?_
        congr 1; ext z
        simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hz, hadj⟩ => ⟨hz.resolve_right fun hzT => hTind u hu z hzT hadj, hadj⟩,
          fun ⟨hzI, hadj⟩ => ⟨Or.inl hzI, hadj⟩⟩
      rw [hpartI, hpartT, ← two_mul]
      have hle_sum : 2 * ∑ u ∈ T, (I.filter (G.Adj u)).card ≤ ∑ _u ∈ T, a := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        have huL := hTL hu
        have huR : u ∈ R := (Finset.mem_sdiff.mp huL).1
        have huH : u ∉ H := (Finset.mem_sdiff.mp huL).2
        have hnot : ¬ (a < 2 * (I.filter (G.Adj u)).card) := fun hgt =>
          huH (Finset.mem_filter.mpr ⟨huR, hgt⟩)
        omega
      simpa [hTcard, mul_comm] using hle_sum
  · -- Case 2 (`b < m`): compare concave rounding of `(I, H, L)` biased to `I` vs biased to `H`!
    have hb_lt_m : b < m := by omega
    set mH := k - h
    have hmH_ge_m : m ≤ mH := by omega
    have hmH_le_l : mH ≤ l := by omega
    -- Bounds on `eIL`, `eHL`, `E2L`.
    let eIL : ℕ := ∑ u ∈ L, (I.filter (G.Adj u)).card
    let eHL : ℕ := ∑ u ∈ L, (H.filter (G.Adj u)).card
    let E2L : ℕ := ∑ u ∈ L, (L.filter (G.Adj u)).card
    have heIL_le_ab : eIL ≤ a * b := by
      rw [show eIL = ∑ w ∈ I, (L.filter (G.Adj w)).card from sum_filter_adj_comm G L I]
      calc ∑ w ∈ I, (L.filter (G.Adj w)).card
          ≤ ∑ _w ∈ I, b := by
            refine Finset.sum_le_sum fun w _ => hJmax (L.filter (G.Adj w)) ?_
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
            intro x hx y hy
            exact isIndep_filter_adj_of_cliqueFree_three hcf w x
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩) y
              (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩)
        _ = a * b := by simp [a]
    have hdegL_sum : eIL + eHL + E2L ≤ l * a := by
      simp only [eIL, eHL, E2L, ← Finset.sum_add_distrib]
      calc ∑ u ∈ L, ((I.filter (G.Adj u)).card + (H.filter (G.Adj u)).card + (L.filter (G.Adj u)).card)
          ≤ ∑ _u ∈ L, a := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hd1 : Disjoint (I.filter (G.Adj u)) (H.filter (G.Adj u)) :=
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIH_disj
            have hd2 : Disjoint (I.filter (G.Adj u) ∪ H.filter (G.Adj u)) (L.filter (G.Adj u)) := by
              rw [Finset.disjoint_union_left]
              exact ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIL_disj,
                Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hHL_disj⟩
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            refine le_trans (Finset.card_le_card fun z hz => ?_) (hdeg_le_a u)
            simp only [Finset.mem_union, Finset.mem_filter] at hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
            rcases hz with (⟨_, h1⟩ | ⟨_, h2⟩) | ⟨_, h3⟩ <;> assumption
        _ = l * a := by simp [l]
    -- Apply concave rounding to `xI` (`1` on `I`, `0` on `H`, `m/l` on `L`).
    let tI : ℚ := (m : ℚ) / (l : ℚ)
    let tH : ℚ := (mH : ℚ) / (l : ℚ)
    have hl_qpos : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl_pos
    have htI_ge0 : 0 ≤ tI := div_nonneg (Nat.cast_nonneg m) (le_of_lt hl_qpos)
    have htI_le1 : tI ≤ 1 := (div_le_one hl_qpos).mpr (by exact_mod_cast (by omega : m ≤ l))
    have htH_ge0 : 0 ≤ tH := div_nonneg (Nat.cast_nonneg mH) (le_of_lt hl_qpos)
    have htH_le1 : tH ≤ 1 := (div_le_one hl_qpos).mpr (by exact_mod_cast hmH_le_l)
    let xI : V → ℚ := fun w => if w ∈ I then 1 else if w ∈ L then tI else 0
    have hxI_sum : ∑ w : V, xI w = (k : ℚ) := by
      have hnotI : ∀ w ∈ L, w ∉ I := fun w hw => Finset.disjoint_right.mp hIL_disj hw
      have hsub : ∑ w : V, xI w = (∑ w ∈ I, xI w) + ∑ w ∈ L, xI w := by
        rw [← Finset.sum_union hIL_disj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        rw [Finset.mem_union, not_or] at hw
        simp [xI, hw.1, hw.2]
      rw [hsub]
      have h1 : ∑ w ∈ I, xI w = (a : ℚ) := by
        rw [Finset.sum_congr rfl fun w hw => if_pos hw]; simp [a]
      have h2 : ∑ w ∈ L, xI w = (m : ℚ) := by
        rw [Finset.sum_congr rfl (fun w hw => show xI w = tI by simp [xI, hnotI w hw, hw])]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm]; exact div_mul_cancel₀ (m : ℚ) (ne_of_gt hl_qpos)
      rw [h1, h2]
      exact_mod_cast (by omega : a + m = k)
    obtain ⟨SI, hSIcard, hSIle⟩ := exists_finset_card_two_mul_edges_le_weighted G xI
      (fun w => by dsimp only [xI]; split_ifs <;> linarith)
      (fun w => by dsimp only [xI]; split_ifs <;> linarith) hxI_sum
    rw [weighted_sum_indep_zero_const G hIL_disj hIind 1 tI] at hSIle
    -- Apply concave rounding to `xH` (`1` on `H`, `0` on `I`, `mH/l` on `L`).
    let xH : V → ℚ := fun w => if w ∈ H then 1 else if w ∈ L then tH else 0
    have hxH_sum : ∑ w : V, xH w = (k : ℚ) := by
      have hnotH : ∀ w ∈ L, w ∉ H := fun w hw => Finset.disjoint_right.mp hHL_disj hw
      have hsub : ∑ w : V, xH w = (∑ w ∈ H, xH w) + ∑ w ∈ L, xH w := by
        rw [← Finset.sum_union hHL_disj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        rw [Finset.mem_union, not_or] at hw
        simp [xH, hw.1, hw.2]
      rw [hsub]
      have h1 : ∑ w ∈ H, xH w = (h : ℚ) := by
        rw [Finset.sum_congr rfl fun w hw => if_pos hw]; simp [h]
      have h2 : ∑ w ∈ L, xH w = (mH : ℚ) := by
        rw [Finset.sum_congr rfl (fun w hw => show xH w = tH by simp [xH, hnotH w hw, hw])]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm]; exact div_mul_cancel₀ (mH : ℚ) (ne_of_gt hl_qpos)
      rw [h1, h2]
      exact_mod_cast (by omega : h + mH = k)
    obtain ⟨SH, hSHcard, hSHle⟩ := exists_finset_card_two_mul_edges_le_weighted G xH
      (fun w => by dsimp only [xH]; split_ifs <;> linarith)
      (fun w => by dsimp only [xH]; split_ifs <;> linarith) hxH_sum
    rw [weighted_sum_indep_zero_const G hHL_disj hH_ind 1 tH] at hSHle
    -- Eliminate `E2L` between `hSIle` and `hSHle` via `arith_ihl_contra`!
    have hnot_both : ¬ (a * m < 2 * (G.induce (SI : Set V)).edgeSet.ncard ∧
        a * m < 2 * (G.induce (SH : Set V)).edgeSet.ncard) := by
      rintro ⟨h1_nat, h2_nat⟩
      have h1_gt : (a : ℚ) * (m : ℚ) < ((2 * (G.induce (SI : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
        have : ((a * m : ℕ) : ℚ) < ((2 * (G.induce (SI : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
          exact_mod_cast h1_nat
        simpa [Nat.cast_mul] using this
      have h2_gt : (a : ℚ) * (m : ℚ) < ((2 * (G.induce (SH : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
        have : ((a * m : ℕ) : ℚ) < ((2 * (G.induce (SH : Set V)).edgeSet.ncard : ℕ) : ℚ) := by
          exact_mod_cast h2_nat
        simpa [Nat.cast_mul] using this
      have hI_q : (a : ℚ) * (m : ℚ) < 2 * ((m : ℚ) / (l : ℚ)) * (eIL : ℚ) +
          ((m : ℚ) / (l : ℚ)) * ((m : ℚ) / (l : ℚ)) * (E2L : ℚ) := by
        have : ((2 * (G.induce (SI : Set V)).edgeSet.ncard : ℕ) : ℚ) ≤
            2 * tI * (eIL : ℚ) + tI * tI * (E2L : ℚ) := by
          simpa [eIL, E2L] using hSIle
        dsimp only [tI] at this; linarith
      have hH_q : (a : ℚ) * (m : ℚ) < 2 * ((mH : ℚ) / (l : ℚ)) * (eHL : ℚ) +
          ((mH : ℚ) / (l : ℚ)) * ((mH : ℚ) / (l : ℚ)) * (E2L : ℚ) := by
        have : ((2 * (G.induce (SH : Set V)).edgeSet.ncard : ℕ) : ℚ) ≤
            2 * tH * (eHL : ℚ) + tH * tH * (E2L : ℚ) := by
          simpa [eHL, E2L] using hSHle
        dsimp only [tH] at this; linarith
      exact arith_ihl_contra (b := (b : ℚ)) (Nat.cast_nonneg a) (by exact_mod_cast hm_pos)
        (by exact_mod_cast (by omega : 0 < mH)) hl_qpos
        (by exact_mod_cast (le_of_lt hb_lt_m)) (by exact_mod_cast (by omega : m + mH ≤ l))
        (Nat.cast_nonneg E2L) (by exact_mod_cast heIL_le_ab) (by exact_mod_cast hdegL_sum)
        hI_q hH_q
    by_cases h1 : 2 * (G.induce (SI : Set V)).edgeSet.ncard ≤ a * m
    · exact ⟨SI, hSIcard, h1⟩
    · exact ⟨SH, hSHcard, by omega⟩

/-- Helper: if a graph has an independent set of size at least `⌊n/2⌋`, it cannot satisfy
any positive sparse-halves density hypothesis `C * e(V') > n^2`. -/
lemma not_dense_of_indep_ge_half [DecidableEq V] (G : SimpleGraph V) (C : ℕ)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      C * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {I : Finset V} (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hge : Fintype.card V / 2 ≤ I.card) : False := by
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hge
  have he0 : (G.induce (J : Set V)).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact hIind x.1 (hJI x.2) y.1 (hJI y.2) he
  have hd := hdense (J : Set V) (by rw [Set.ncard_coe_finset, hJcard]; omega)
  rw [he0, Set.ncard_empty] at hd
  omega

/-- **Exact `1/50` Erdős Problem #128 for all `α(G) ≥ 2n/5` (all finite `n`, zero asymptotics):**
if `G` has an independent set `I` with `5 * |I| ≥ 2 * n`, then every `50 * e(V') > n^2` graph
contains a triangle. Matches Razborov (2022)'s `α ≥ 2n/5` theorem with an elementary finite proof. -/
theorem erdos_128_exact_50_alpha_ge_two_fifths (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (halpha : ∃ I : Finset V, 2 * Fintype.card V ≤ 5 * I.card ∧
      ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  set n := Fintype.card V
  set k := n / 2
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image indepSets Finset.card ⟨∅, by simp [indepSets]⟩
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hImem).2
  have hImax' : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → A.card ≤ I.card := fun A hA =>
    hImax A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)
  obtain ⟨I₀, hI₀card, hI₀ind⟩ := halpha
  have h5a : 2 * n ≤ 5 * I.card := by
    have := hImax' I₀ hI₀ind; omega
  by_cases hka : k ≤ I.card
  · exact not_dense_of_indep_ge_half G 50 hdense hIind hka
  obtain ⟨S, hScard, hSle⟩ :=
    exists_half_two_mul_edges_le_alpha_mul_deficit G hcf hIind hImax' (by omega)
  have hd := hdense (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
  have hSle' : 2 * (G.induce (S : Set V)).edgeSet.ncard ≤ I.card * (k - I.card) := hSle
  have h50 : 50 * (G.induce (S : Set V)).edgeSet.ncard ≤ 25 * (I.card * (k - I.card)) := by omega
  have h25 : 25 * (I.card * (k - I.card)) ≤ n ^ 2 := by
    have h2m : 2 * (k - I.card) ≤ n - 2 * I.card := by omega
    have hle : 2 * I.card ≤ n := by omega
    have h2 : 50 * (I.card * (k - I.card)) ≤ 25 * I.card * (n - 2 * I.card) := by
      calc 50 * (I.card * (k - I.card))
          = 25 * I.card * (2 * (k - I.card)) := by ring
        _ ≤ 25 * I.card * (n - 2 * I.card) := Nat.mul_le_mul_left _ h2m
    have hfact : 25 * I.card * (n - 2 * I.card) ≤ 2 * n ^ 2 := by
      zify [hle]
      have h5a' : (2 * n : ℤ) ≤ 5 * (I.card : ℤ) := by exact_mod_cast h5a
      have h10a' : (n : ℤ) ≤ 10 * (I.card : ℤ) := by omega
      nlinarith
    omega
  omega

/-- **Exact `1/50` Erdős Problem #128 for all dense graphs (`e(G) ≥ n^2 / 5`):**
every finite graph with `5 * e(G) ≥ n^2` (the exact balanced `C₅` blowup edge density,
subsuming `δ(G) ≥ 2n/5`) satisfies Erdős Problem #128 with zero asymptotic error terms. -/
theorem erdos_128_exact_50_edge_dense (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hedge : Fintype.card V ^ 2 ≤ 5 * G.edgeSet.ncard) :
    ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · have h := hdense ∅ (by simp [hn0])
    have hempty : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e; rcases e with ⟨⟨_, hx⟩, _⟩; exact False.elim hx
    simp [hn0, hempty] at h
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ
    (fun u : V => (Finset.univ.filter (G.Adj u)).card) hne
  have hsum : ∑ u : V, (Finset.univ.filter (G.Adj u)).card ≤
      n * (Finset.univ.filter (G.Adj v)).card := by
    calc ∑ u : V, (Finset.univ.filter (G.Adj u)).card
        ≤ ∑ _u : V, (Finset.univ.filter (G.Adj v)).card :=
          Finset.sum_le_sum fun u _ => hvmax u (Finset.mem_univ u)
      _ = n * (Finset.univ.filter (G.Adj v)).card := by simp [n]
  rw [← twice_edgeSet_ncard G] at hsum
  have h5d : 2 * n ≤ 5 * (Finset.univ.filter (G.Adj v)).card := by
    have hmul : 2 * n * n ≤ 5 * (n * (Finset.univ.filter (G.Adj v)).card) := by
      calc 2 * n * n = 2 * n ^ 2 := by ring
        _ ≤ 2 * (5 * G.edgeSet.ncard) := Nat.mul_le_mul_left 2 hedge
        _ = 5 * (2 * G.edgeSet.ncard) := by ring
        _ ≤ 5 * (n * (Finset.univ.filter (G.Adj v)).card) := Nat.mul_le_mul_left 5 hsum
    have hmul' : n * (2 * n) ≤ n * (5 * (Finset.univ.filter (G.Adj v)).card) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul' (by omega)
  exact erdos_128_exact_50_alpha_ge_two_fifths V G hdense
    ⟨Finset.univ.filter (G.Adj v), h5d, isIndep_filter_adj_of_cliqueFree_three hcf v⟩ hcf

/-- **Exact `1/50` Erdős Problem #128 for all sparse graphs (`e(G) ≤ 2n^2 / 25`):**
by uniform concave rounding, any finite graph with `25 * e(G) ≤ 2 * n^2` has a `⌊n/2⌋`-subset
with at most `n^2 / 50` edges (even without the triangle-free assumption). -/
theorem erdos_128_exact_50_edge_sparse (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hsparse : 25 * G.edgeSet.ncard ≤ 2 * Fintype.card V ^ 2) : False := by
  classical
  set n := Fintype.card V
  set k := n / 2
  by_cases hn0 : n = 0
  · have h := hdense ∅ (by simp [hn0])
    have hempty : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e; rcases e with ⟨⟨_, hx⟩, _⟩; exact False.elim hx
    simp [hn0, hempty] at h
  have hn_qpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  let c : ℚ := (k : ℚ) / (n : ℚ)
  have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg k) (le_of_lt hn_qpos)
  have hc1 : c ≤ 1 := (div_le_one hn_qpos).mpr (by exact_mod_cast (by omega : k ≤ n))
  have hc_half : c ≤ 1 / 2 := by
    dsimp only [c]
    rw [div_le_div_iff₀ hn_qpos (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (by omega : k * 2 ≤ 1 * n)
  have hsum : ∑ _v : V, c = (k : ℚ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]; exact div_mul_cancel₀ (k : ℚ) (ne_of_gt hn_qpos)
  obtain ⟨S, hScard, hSle⟩ := exists_finset_card_two_mul_edges_le_weighted G (fun _ => c)
    (fun _ => hc0) (fun _ => hc1) hsum
  have hQ : (∑ u : V, ∑ v : V, if G.Adj u v then c * c else 0) =
      c * c * ((2 * G.edgeSet.ncard : ℕ) : ℚ) := by
    rw [twice_edgeSet_ncard G, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [hQ] at hSle
  have hd := hdense (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
  have hd_q : ((n ^ 2 : ℕ) : ℚ) < 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    exact_mod_cast hd
  have hsp_q : 25 * (G.edgeSet.ncard : ℚ) ≤ 2 * ((n ^ 2 : ℕ) : ℚ) := by
    exact_mod_cast hsparse
  have hcc : c * c ≤ 1 / 4 := by nlinarith
  have hS_q : 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
      c * c * (2 * (G.edgeSet.ncard : ℚ)) := by
    simpa [Nat.cast_mul] using hSle
  have hE_nn : (0 : ℚ) ≤ (G.edgeSet.ncard : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Pure polynomial certificate for `erdos_128_exact_50_alpha_le_sixth`. -/
lemma arith_50_alpha_le_sixth {n a r m : ℚ}
    (ha0 : 0 ≤ a) (hm0 : 0 ≤ m) (h6a : 6 * a ≤ n) (hr : r + a = n) (h2m : 2 * m ≤ r - a) :
    25 * m * a * (2 * r * a + m * (r - a)) ≤ r ^ 2 * n ^ 2 := by
  have h25_poly : 25 * a * (r - a) ≤ 4 * r ^ 2 := by
    have : 4 * r ^ 2 - 25 * a * (r - a) = (n - 6 * a) * (4 * n - 9 * a) := by
      rw [show r = n - a by linarith]; ring
    nlinarith
  have h1 : 4 * (25 * m * a * (2 * r * a + m * (r - a))) =
      (25 * a * (2 * m)) * (4 * r * a + (2 * m) * (r - a)) := by ring
  have h2 : 4 * r * a + (r - a) * (r - a) = n ^ 2 := by rw [← hr]; ring
  have hA : 25 * a * (2 * m) ≤ 25 * a * (r - a) :=
    mul_le_mul_of_nonneg_left h2m (by linarith)
  have hra0 : 0 ≤ r - a := by linarith
  have hB : 4 * r * a + (2 * m) * (r - a) ≤ n ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2m hra0
    linarith
  have hAB : (25 * a * (2 * m)) * (4 * r * a + (2 * m) * (r - a)) ≤
      (25 * a * (r - a)) * n ^ 2 :=
    mul_le_mul hA hB
      (add_nonneg (mul_nonneg (by linarith : 0 ≤ 4 * r) ha0)
        (mul_nonneg (by linarith : 0 ≤ 2 * m) hra0))
      (mul_nonneg (by linarith : 0 ≤ 25 * a) hra0)
  have hCD : (25 * a * (r - a)) * n ^ 2 ≤ (4 * r ^ 2) * n ^ 2 :=
    mul_le_mul_of_nonneg_right h25_poly (sq_nonneg n)
  linarith

/-- **Exact `1/50` Erdős Problem #128 for all `α(G) ≤ n/6` (all finite `n`):**
derived directly via exact concave rounding on `I` and `V \ I`. -/
theorem erdos_128_exact_50_alpha_le_sixth (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (halpha : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 6 * I.card ≤ Fintype.card V) :
    ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  set n := Fintype.card V
  set k := n / 2
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image indepSets Finset.card ⟨∅, by simp [indepSets]⟩
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hImem).2
  have hImax' : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → A.card ≤ I.card := fun A hA =>
    hImax A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)
  set a := I.card
  have h6a : 6 * a ≤ n := halpha I hIind
  by_cases hka : k ≤ a
  · exact not_dense_of_indep_ge_half G 50 hdense hIind hka
  have hm_pos : 1 ≤ k - a := by omega
  let R : Finset V := Finset.univ \ I
  set r := R.card
  have hr_eq : r = n - a := by
    dsimp only [r, R, n, a]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  set m := k - a
  have hr_pos : 0 < r := by omega
  have hr_qpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
  let t : ℚ := (m : ℚ) / (r : ℚ)
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg m) (le_of_lt hr_qpos)
  have ht1 : t ≤ 1 := (div_le_one hr_qpos).mpr (by exact_mod_cast (by omega : m ≤ r))
  have hIR : Disjoint I R := Finset.sdiff_disjoint.symm
  let x : V → ℚ := fun w => if w ∈ I then 1 else if w ∈ R then t else 0
  have hxsum : ∑ w : V, x w = (k : ℚ) := by
    have hnotI : ∀ w ∈ R, w ∉ I := fun w hw => Finset.disjoint_right.mp hIR hw
    have hun : I ∪ R = Finset.univ := by ext w; simp [R]
    rw [← hun, Finset.sum_union hIR]
    have h1 : ∑ w ∈ I, x w = (a : ℚ) := by
      rw [Finset.sum_congr rfl fun w hw => if_pos hw]; simp [a]
    have h2 : ∑ w ∈ R, x w = (m : ℚ) := by
      rw [Finset.sum_congr rfl (fun w hw => show x w = t by simp [x, hnotI w hw, hw])]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]; exact div_mul_cancel₀ (m : ℚ) (ne_of_gt hr_qpos)
    rw [h1, h2]
    exact_mod_cast (by omega : a + m = k)
  obtain ⟨S, hScard, hSle⟩ := exists_finset_card_two_mul_edges_le_weighted G x
    (fun w => by dsimp only [x]; split_ifs <;> linarith)
    (fun w => by dsimp only [x]; split_ifs <;> linarith) hxsum
  rw [weighted_sum_indep_zero_const G hIR hIind 1 t] at hSle
  have hdeg_le_a : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ a := fun v =>
    hImax' _ (isIndep_filter_adj_of_cliqueFree_three hcf v)
  let E1 : ℕ := ∑ u ∈ R, (I.filter (G.Adj u)).card
  let E2 : ℕ := ∑ u ∈ R, (R.filter (G.Adj u)).card
  have hE1_le : E1 ≤ a * a := by
    rw [show E1 = ∑ w ∈ I, (R.filter (G.Adj w)).card from sum_filter_adj_comm G R I]
    calc ∑ w ∈ I, (R.filter (G.Adj w)).card
        ≤ ∑ _w ∈ I, a := Finset.sum_le_sum fun w _ =>
          le_trans (Finset.card_le_card fun z hz =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩) (hdeg_le_a w)
      _ = a * a := by simp [a]
  have hE12_le : E1 + E2 ≤ r * a := by
    simp only [E1, E2, ← Finset.sum_add_distrib]
    calc ∑ u ∈ R, ((I.filter (G.Adj u)).card + (R.filter (G.Adj u)).card)
        ≤ ∑ _u ∈ R, a := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hd : Disjoint (I.filter (G.Adj u)) (R.filter (G.Adj u)) :=
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIR
          rw [← Finset.card_union_of_disjoint hd]
          refine le_trans (Finset.card_le_card fun z hz => ?_) (hdeg_le_a u)
          simp only [Finset.mem_union, Finset.mem_filter] at hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.elim And.right And.right⟩
      _ = r * a := by simp [r]
  have hd := hdense (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
  have hd_q : ((n ^ 2 : ℕ) : ℚ) < 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    exact_mod_cast hd
  have hS_q : 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
      2 * t * (E1 : ℚ) + t * t * (E2 : ℚ) := by
    simpa [E1, E2, Nat.cast_mul] using hSle
  have hE1_q : (E1 : ℚ) ≤ (a : ℚ) * (a : ℚ) := by exact_mod_cast hE1_le
  have hE12_q : (E1 : ℚ) + (E2 : ℚ) ≤ (r : ℚ) * (a : ℚ) := by exact_mod_cast hE12_le
  have h2m_q : 2 * (m : ℚ) ≤ (r : ℚ) - (a : ℚ) := by
    have : 2 * m + a ≤ r := by omega
    exact_mod_cast (by linarith [show (2 * m + a : ℚ) ≤ (r : ℚ) from by exact_mod_cast this] :
      2 * (m : ℚ) ≤ (r : ℚ) - (a : ℚ))
  have hr_sum_q : (r : ℚ) + (a : ℚ) = (n : ℚ) := by exact_mod_cast (by omega : r + a = n)
  have h6a_q : 6 * (a : ℚ) ≤ (n : ℚ) := by exact_mod_cast h6a
  -- Bound `2*t*E1 + t^2*E2 = (2*t - t^2)*E1 + t^2*(E1 + E2) ≤ (2*t - t^2)*a^2 + t^2*r*a`.
  have hbound : 2 * t * (E1 : ℚ) + t * t * (E2 : ℚ) ≤
      (2 * t - t * t) * ((a : ℚ) * (a : ℚ)) + t * t * ((r : ℚ) * (a : ℚ)) := by
    have h2t : 0 ≤ 2 * t - t * t := by
      have : 0 ≤ t * (2 - t) := mul_nonneg ht0 (by linarith)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hE1_q h2t
    have h2 := mul_le_mul_of_nonneg_left hE12_q (mul_nonneg ht0 ht0)
    linarith
  have hclear : (r : ℚ) ^ 2 * ((2 * t - t * t) * ((a : ℚ) * (a : ℚ)) +
      t * t * ((r : ℚ) * (a : ℚ))) =
      (m : ℚ) * (a : ℚ) * (2 * (r : ℚ) * (a : ℚ) + (m : ℚ) * ((r : ℚ) - (a : ℚ))) := by
    dsimp only [t]; field_simp; ring
  have hmul : 25 * (m : ℚ) * (a : ℚ) * (2 * (r : ℚ) * (a : ℚ) + (m : ℚ) * ((r : ℚ) - (a : ℚ))) ≤
      (r : ℚ) ^ 2 * ((n ^ 2 : ℕ) : ℚ) := by
    rw [Nat.cast_pow]
    exact arith_50_alpha_le_sixth (Nat.cast_nonneg a) (Nat.cast_nonneg m) h6a_q hr_sum_q h2m_q
  have hfinal : 25 * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) ≤ ((n ^ 2 : ℕ) : ℚ) := by
    have hr2_pos : (0 : ℚ) < (r : ℚ) ^ 2 := sq_pos_of_pos hr_qpos
    have hle1 : (r : ℚ) ^ 2 * (25 * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ))) ≤
        (r : ℚ) ^ 2 * ((n ^ 2 : ℕ) : ℚ) := by
      have : (r : ℚ) ^ 2 * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) ≤
          (m : ℚ) * (a : ℚ) * (2 * (r : ℚ) * (a : ℚ) + (m : ℚ) * ((r : ℚ) - (a : ℚ))) := by
        rw [← hclear]
        exact mul_le_mul_of_nonneg_left (le_trans hS_q hbound) (le_of_lt hr2_pos)
      linarith
    exact le_of_mul_le_mul_left hle1 hr2_pos
  linarith

/-- Pure polynomial certificate for the `a ≤ n/4` subcase of the `1/36` theorem. -/
lemma arith_36_case_a_le_quarter {n a d r m : ℚ}
    (ha0 : 0 ≤ a) (h4a : 4 * a ≤ n) (hr : r = n - a)
    (hm0 : 0 ≤ m) (h2m : 2 * m ≤ n - 2 * a) (hda : d ≤ a) :
    18 * m * a * (2 * r * d - m * d + m * r) ≤ r ^ 2 * n ^ 2 := by
  have h2r_m : 0 ≤ 2 * r - m := by linarith
  have hstep1 : 2 * r * d - m * d + m * r ≤ 2 * r * a + m * (r - a) := by
    have := mul_le_mul_of_nonneg_left hda h2r_m; linarith
  have hstep2 : 4 * r * a + 2 * m * (r - a) ≤ n ^ 2 := by
    have hid : 4 * r * a + (r - a) ^ 2 = n ^ 2 := by rw [hr]; ring
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * m ≤ r - a) (by linarith : 0 ≤ r - a)
    linarith
  have hfact : 9 * a * (n - 2 * a) ≤ 2 * r ^ 2 := by
    rw [hr]
    have hid : 2 * (n - a) ^ 2 - 9 * a * (n - 2 * a) = (n - 4 * a) * (2 * n - 5 * a) := by ring
    have hprod : 0 ≤ (n - 4 * a) * (2 * n - 5 * a) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hma : 0 ≤ 18 * a * (2 * m) := by positivity
  have hinner : 2 * (2 * r * d - m * d + m * r) ≤ n ^ 2 := by linarith
  have hmul1 : 4 * (18 * m * a * (2 * r * d - m * d + m * r)) ≤ (18 * a * (2 * m)) * n ^ 2 := by
    calc 4 * (18 * m * a * (2 * r * d - m * d + m * r))
        = (18 * a * (2 * m)) * (2 * (2 * r * d - m * d + m * r)) := by ring
      _ ≤ (18 * a * (2 * m)) * n ^ 2 := mul_le_mul_of_nonneg_left hinner hma
  have hmul2 : (18 * a * (2 * m)) * n ^ 2 ≤ (4 * r ^ 2) * n ^ 2 := by
    have hle : 18 * a * (2 * m) ≤ 4 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2m (by linarith : 0 ≤ 18 * a)
      linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg n)
  linarith

/-- Pure polynomial certificate for the `d ≤ m` subcase of the `1/36` theorem (`n/4 ≤ a ≤ n/3`). -/
lemma arith_36_case_d_le_m {n a d r m : ℚ}
    (ha0 : 0 ≤ a) (h4a : n ≤ 4 * a) (h3a : 3 * a ≤ n)
    (hr : r = n - a) (hm0 : 0 ≤ m) (h2m : 2 * m ≤ n - 2 * a) (hd0 : 0 ≤ d) (hdm : d ≤ m) :
    18 * m * a * (2 * r * d - m * d + m * r) ≤ r ^ 2 * n ^ 2 := by
  have h2r_m : 0 ≤ 2 * r - m := by linarith
  have hstep1 : 2 * r * d - m * d + m * r ≤ m * (3 * r - m) := by nlinarith
  have hstep2 : 18 * m * a * (2 * r * d - m * d + m * r) ≤ 18 * m ^ 2 * a * (3 * r - m) := by
    have h18ma : 0 ≤ 18 * m * a := by positivity
    calc 18 * m * a * (2 * r * d - m * d + m * r)
        ≤ 18 * m * a * (m * (3 * r - m)) := mul_le_mul_of_nonneg_left hstep1 h18ma
      _ = 18 * m ^ 2 * a * (3 * r - m) := by ring
  have hm_ub : m ≤ (n - 2 * a) / 2 := by linarith
  have hmono : m ^ 2 * (3 * r - m) ≤ ((n - 2 * a) / 2) ^ 2 * (3 * r - (n - 2 * a) / 2) := by
    set x := (n - 2 * a) / 2
    have hxm : 0 ≤ x - m := by linarith
    have hdiff : x ^ 2 * (3 * r - x) - m ^ 2 * (3 * r - m) =
        (x - m) * (3 * r * (x + m) - (x ^ 2 + x * m + m ^ 2)) := by ring
    have hpos : 0 ≤ 3 * r * (x + m) - (x ^ 2 + x * m + m ^ 2) := by
      have : x ≤ r := by dsimp only [x]; linarith
      have : m ≤ r := by linarith
      nlinarith
    linarith [mul_nonneg hxm hpos]
  have hstep3 : 18 * m ^ 2 * a * (3 * r - m) ≤
      18 * ((n - 2 * a) / 2) ^ 2 * a * (3 * r - (n - 2 * a) / 2) := by
    calc 18 * m ^ 2 * a * (3 * r - m)
        = (18 * a) * (m ^ 2 * (3 * r - m)) := by ring
      _ ≤ (18 * a) * (((n - 2 * a) / 2) ^ 2 * (3 * r - (n - 2 * a) / 2)) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = 18 * ((n - 2 * a) / 2) ^ 2 * a * (3 * r - (n - 2 * a) / 2) := by ring
  have hpoly : 4 * r ^ 2 * n ^ 2 - 9 * a * (n - 2 * a) ^ 2 * (5 * n - 4 * a) ≥ 0 := by
    set u := 4 * a - n
    have hu0 : 0 ≤ u := by linarith
    have hn0 : 0 ≤ n := by linarith
    have h31 : 0 ≤ 31 * n - 45 * u := by linarith
    have hid : 64 * (4 * r ^ 2 * n ^ 2 - 9 * a * (n - 2 * a) ^ 2 * (5 * n - 4 * a)) =
        u * (84 * n ^ 3 + 4 * u * n * (31 * n - 45 * u) + 36 * u ^ 3) := by
      rw [hr]; dsimp only [u]; ring
    have hpos : 0 ≤ u * (84 * n ^ 3 + 4 * u * n * (31 * n - 45 * u) + 36 * u ^ 3) := by
      refine mul_nonneg hu0 ?_
      have h1 : 0 ≤ 84 * n ^ 3 := by positivity
      have h2 : 0 ≤ 4 * u * n * (31 * n - 45 * u) := by
        exact mul_nonneg (mul_nonneg (by linarith) hn0) h31
      have h3 : 0 ≤ 36 * u ^ 3 := by positivity
      linarith
    linarith
  have heq : 4 * (18 * ((n - 2 * a) / 2) ^ 2 * a * (3 * r - (n - 2 * a) / 2)) =
      9 * a * (n - 2 * a) ^ 2 * (5 * n - 4 * a) := by
    rw [hr]; ring
  linarith

/-- Pure polynomial certificate for the `d ≥ m` subcase of the `1/36` theorem (`a ≤ n/3`). -/
lemma arith_36_case_d_ge_m {n a d : ℚ}
    (ha0 : 0 ≤ a) (h3a : 3 * a ≤ n) (hda : d ≤ a) :
    9 * a * (n - a + d) * (n - 2 * a) * (n - 2 * d) ≤
      ((n - a) * (n - 2 * d) + (n - a - d) * (n - 2 * a)) * n ^ 2 := by
  set u := n - 3 * a
  set v := a - d
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hn0 : 0 ≤ n := by linarith
  have h2a : 0 ≤ n - 2 * a := by linarith
  have h3nu : 0 ≤ 3 * n - u := by linarith
  have hid : 27 * (((n - a) * (n - 2 * d) + (n - a - d) * (n - 2 * a)) * n ^ 2 -
      9 * a * (n - a + d) * (n - 2 * a) * (n - 2 * d)) =
      18 * u ^ 2 * n * (n + 2 * u) +
      (9 * u * n ^ 2 + 36 * u ^ 2 * (3 * n - u)) * v +
      486 * a * (n - 2 * a) * v ^ 2 := by
    dsimp only [u, v]; ring
  have ht1 : 0 ≤ 18 * u ^ 2 * n * (n + 2 * u) := by
    exact mul_nonneg (mul_nonneg (by positivity) hn0) (by linarith)
  have ht2 : 0 ≤ (9 * u * n ^ 2 + 36 * u ^ 2 * (3 * n - u)) * v := by
    refine mul_nonneg ?_ hv0
    have h1 : 0 ≤ 9 * u * n ^ 2 := by positivity
    have h2 : 0 ≤ 36 * u ^ 2 * (3 * n - u) := mul_nonneg (by positivity) h3nu
    linarith
  have ht3 : 0 ≤ 486 * a * (n - 2 * a) * v ^ 2 := by
    exact mul_nonneg (mul_nonneg (by linarith) h2a) (sq_nonneg v)
  linarith

/-- Helper: concave rounding on `1` over independent `P` and uniform `(k - |P|)/|Q|` over disjoint `Q`. -/
lemma exists_half_two_mul_edges_le_indep_part [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {P Q : Finset V} (hPQ : Disjoint P Q)
    (hPind : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    {k : ℕ} (hPk : P.card ≤ k) (hQpos : 0 < Q.card) (hmQ : k - P.card ≤ Q.card) :
    ∃ S : Finset V, S.card = k ∧
      ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℚ) ≤
        2 * (((k - P.card : ℕ) : ℚ) / (Q.card : ℚ)) *
          ((∑ u ∈ Q, (P.filter (G.Adj u)).card : ℕ) : ℚ) +
        (((k - P.card : ℕ) : ℚ) / (Q.card : ℚ)) * (((k - P.card : ℕ) : ℚ) / (Q.card : ℚ)) *
          ((∑ u ∈ Q, (Q.filter (G.Adj u)).card : ℕ) : ℚ) := by
  have hQ_qpos : (0 : ℚ) < (Q.card : ℚ) := by exact_mod_cast hQpos
  let t : ℚ := ((k - P.card : ℕ) : ℚ) / (Q.card : ℚ)
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (le_of_lt hQ_qpos)
  have ht1 : t ≤ 1 := (div_le_one hQ_qpos).mpr (by exact_mod_cast hmQ)
  let x : V → ℚ := fun u => if u ∈ P then 1 else if u ∈ Q then t else 0
  have hxsum : ∑ u : V, x u = (k : ℚ) := by
    have hnotP : ∀ u ∈ Q, u ∉ P := fun u hu => Finset.disjoint_right.mp hPQ hu
    have hsub : ∑ u : V, x u = (∑ u ∈ P, x u) + ∑ u ∈ Q, x u := by
      rw [← Finset.sum_union hPQ]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      rw [Finset.mem_union, not_or] at hu; simp [x, hu.1, hu.2]
    rw [hsub]
    have h1 : ∑ u ∈ P, x u = (P.card : ℚ) := by
      rw [Finset.sum_congr rfl fun u hu => if_pos hu]; simp
    have h2 : ∑ u ∈ Q, x u = ((k - P.card : ℕ) : ℚ) := by
      rw [Finset.sum_congr rfl (fun u hu => show x u = t by simp [x, hnotP u hu, hu])]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]; exact div_mul_cancel₀ _ (ne_of_gt hQ_qpos)
    rw [h1, h2]
    exact_mod_cast (by omega : P.card + (k - P.card) = k)
  obtain ⟨S, hScard, hSle⟩ := exists_finset_card_two_mul_edges_le_weighted G x
    (fun u => by dsimp only [x]; split_ifs <;> linarith)
    (fun u => by dsimp only [x]; split_ifs <;> linarith) hxsum
  rw [weighted_sum_indep_zero_const G hPQ hPind 1 t] at hSle
  refine ⟨S, hScard, ?_⟩
  simpa [t] using hSle

/-- Pure rational contradiction lemma for the `d > m` branch of the `1/36` theorem. -/
lemma arith_36_b2_contra {n a d b m mA eIA eIB eAB E2B : ℚ}
    (ha0 : 0 ≤ a) (h3a : 3 * a ≤ n) (hda : d ≤ a)
    (hd_pos : 0 < d) (hb_pos : 0 < b) (hm_pos : 0 < m) (hmA_pos : 0 < mA)
    (hb_eq : b + a + d = n) (h2m : 2 * m ≤ n - 2 * a) (h2mA : 2 * mA ≤ n - 2 * d)
    (hm_sum : m + mA ≤ b) (hE2_nn : 0 ≤ E2B)
    (hIA_IB : eIA + eIB ≤ a * d) (hIA_AB : eIA + eAB ≤ d * a)
    (hIB_AB_B : eIB + eAB + E2B ≤ b * a)
    (hq1 : n ^ 2 / 18 < 2 * (m / d) * eIA)
    (hq2 : n ^ 2 / 18 < 2 * (m / b) * eIB + (m / b) * (m / b) * E2B)
    (hq3 : n ^ 2 / 18 < 2 * (mA / b) * eAB + (mA / b) * (mA / b) * E2B) : False := by
  have h1_scaled : (d / m) * (n ^ 2 / 18) < 2 * eIA := by
    have h := mul_lt_mul_of_pos_left hq1 (div_pos hd_pos hm_pos)
    have hs : (d / m) * (2 * (m / d) * eIA) = 2 * eIA := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos]
    rwa [hs] at h
  have h2_scaled : (b / m) * (n ^ 2 / 18) < 2 * eIB + (m / b) * E2B := by
    have h := mul_lt_mul_of_pos_left hq2 (div_pos hb_pos hm_pos)
    have hs : (b / m) * (2 * (m / b) * eIB + (m / b) * (m / b) * E2B) =
        2 * eIB + (m / b) * E2B := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hm_pos]
    rwa [hs] at h
  have h3_scaled : (b / mA) * (n ^ 2 / 18) < 2 * eAB + (mA / b) * E2B := by
    have h := mul_lt_mul_of_pos_left hq3 (div_pos hb_pos hmA_pos)
    have hs : (b / mA) * (2 * (mA / b) * eAB + (mA / b) * (mA / b) * E2B) =
        2 * eAB + (mA / b) * E2B := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hmA_pos]
    rwa [hs] at h
  have hcoeff_B : m / b + mA / b ≤ 1 := by
    rw [← add_div, div_le_one hb_pos]; exact hm_sum
  have hE2_mul := mul_le_mul_of_nonneg_right hcoeff_B hE2_nn
  have hba : b * a = (n - a - d) * a := by rw [show b = n - a - d by linarith]
  have hRHS_ub : 2 * eIA + 2 * eIB + 2 * eAB + (m / b + mA / b) * E2B ≤ a * (n - a + d) := by
    linarith
  have hsum_lt : (d / m + b / m + b / mA) * (n ^ 2 / 18) < a * (n - a + d) := by linarith
  have h_n2a : 0 < n - 2 * a := by linarith
  have h_n2d : 0 < n - 2 * d := by linarith
  have hW_lb : 2 * (n - a) / (n - 2 * a) + 2 * (n - a - d) / (n - 2 * d) ≤
      d / m + b / m + b / mA := by
    have h1 : 2 * (n - a) / (n - 2 * a) ≤ (d + b) / m := by
      rw [show d + b = n - a by linarith, div_le_div_iff₀ h_n2a hm_pos]
      calc 2 * (n - a) * m = (n - a) * (2 * m) := by ring
        _ ≤ (n - a) * (n - 2 * a) := mul_le_mul_of_nonneg_left h2m (by linarith)
    have h2 : 2 * (n - a - d) / (n - 2 * d) ≤ b / mA := by
      rw [show n - a - d = b by linarith, div_le_div_iff₀ h_n2d hmA_pos]
      calc 2 * b * mA = b * (2 * mA) := by ring
        _ ≤ b * (n - 2 * d) := mul_le_mul_of_nonneg_left h2mA (le_of_lt hb_pos)
    have h3 : (d + b) / m = d / m + b / m := add_div d b m
    linarith
  have hpoly := arith_36_case_d_ge_m ha0 h3a hda
  have hW_ge_rhs : a * (n - a + d) ≤
      (2 * (n - a) / (n - 2 * a) + 2 * (n - a - d) / (n - 2 * d)) * (n ^ 2 / 18) := by
    have hprod_pos : 0 < (n - 2 * a) * (n - 2 * d) := mul_pos h_n2a h_n2d
    have hclear : (2 * (n - a) / (n - 2 * a) + 2 * (n - a - d) / (n - 2 * d)) *
        (n ^ 2 / 18) * ((n - 2 * a) * (n - 2 * d)) =
        ((n - a) * (n - 2 * d) + (n - a - d) * (n - 2 * a)) * n ^ 2 / 9 := by
      have h1 : (2 * (n - a) / (n - 2 * a)) * ((n - 2 * a) * (n - 2 * d)) =
          2 * (n - a) * (n - 2 * d) := by
        calc (2 * (n - a) / (n - 2 * a)) * ((n - 2 * a) * (n - 2 * d))
            = (2 * (n - a) / (n - 2 * a) * (n - 2 * a)) * (n - 2 * d) := by ring
          _ = 2 * (n - a) * (n - 2 * d) := by rw [div_mul_cancel₀ _ (ne_of_gt h_n2a)]
      have h2 : (2 * (n - a - d) / (n - 2 * d)) * ((n - 2 * a) * (n - 2 * d)) =
          2 * (n - a - d) * (n - 2 * a) := by
        calc (2 * (n - a - d) / (n - 2 * d)) * ((n - 2 * a) * (n - 2 * d))
            = (2 * (n - a - d) / (n - 2 * d) * (n - 2 * d)) * (n - 2 * a) := by ring
          _ = 2 * (n - a - d) * (n - 2 * a) := by rw [div_mul_cancel₀ _ (ne_of_gt h_n2d)]
      linear_combination (n ^ 2 / 18) * (h1 + h2)
    have hle_mul : a * (n - a + d) * ((n - 2 * a) * (n - 2 * d)) ≤
        (2 * (n - a) / (n - 2 * a) + 2 * (n - a - d) / (n - 2 * d)) *
        (n ^ 2 / 18) * ((n - 2 * a) * (n - 2 * d)) := by
      rw [hclear]; linarith
    exact le_of_mul_le_mul_right hle_mul hprod_pos
  have hcontra := mul_le_mul_of_nonneg_right hW_lb (by positivity : 0 ≤ n ^ 2 / 18)
  linarith

/-- **Unconditional All-`n` Sparse-Halves Theorem (constant `1/36`):**
for every finite type `V` and every graph `G : SimpleGraph V`, if every induced subgraph `V'`
on at least `⌊n/2⌋` vertices has strictly more than `n^2 / 36` edges, then `G` contains a triangle.
This matches Krivelevich (1995)'s `1/36` constant for every finite `n` with zero asymptotic error. -/
theorem erdos_128_constant_36 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      36 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  set n := Fintype.card V
  set k := n / 2
  have hk2 : 2 * k ≤ n := Nat.mul_div_le n 2
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image indepSets Finset.card ⟨∅, by simp [indepSets]⟩
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hImem).2
  have hImax' : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → A.card ≤ I.card := fun A hA =>
    hImax A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)
  set a := I.card
  by_cases hka : k ≤ a
  · exact not_dense_of_indep_ge_half G 36 hdense hIind hka
  have ha_lt_k : a < k := by omega
  have hm_pos : 1 ≤ k - a := by omega
  -- Case 1: `a ≤ n / 6` or `a ≥ n / 3` -> 1-line corollary of `exists_half_two_mul_edges_le_alpha_mul_deficit`!
  by_cases houter : 6 * a ≤ n ∨ n ≤ 3 * a
  · obtain ⟨S, hScard, hSle⟩ :=
      exists_half_two_mul_edges_le_alpha_mul_deficit G hcf hIind hImax' ha_lt_k
    have hd := hdense (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
    have hSle' : 2 * (G.induce (S : Set V)).edgeSet.ncard ≤ a * (k - a) := hSle
    have h36 : 36 * (G.induce (S : Set V)).edgeSet.ncard ≤ 18 * (a * (k - a)) := by omega
    have h18 : 18 * (a * (k - a)) ≤ n ^ 2 := by
      have h2m : 2 * (k - a) ≤ n - 2 * a := by omega
      have hle : 2 * a ≤ n := by omega
      have h2 : 18 * (a * (k - a)) ≤ 9 * a * (n - 2 * a) := by
        calc 18 * (a * (k - a)) = 9 * a * (2 * (k - a)) := by ring
          _ ≤ 9 * a * (n - 2 * a) := Nat.mul_le_mul_left _ h2m
      have hfact : 9 * a * (n - 2 * a) ≤ n ^ 2 := by
        zify [hle]
        rcases houter with h6 | h3
        · have h6' : 6 * (a : ℤ) ≤ (n : ℤ) := by exact_mod_cast h6
          nlinarith
        · have h3' : (n : ℤ) ≤ 3 * (a : ℤ) := by exact_mod_cast h3
          nlinarith
      omega
    omega
  -- Now `n / 6 < a < n / 3`! Pick `w ∈ I` maximizing `d = |N(w)|`, and decompose `V = I ⊔ A ⊔ B`!
  push Not at houter
  have h6a_gt : n < 6 * a := houter.1
  have h3a_lt : 3 * a < n := houter.2
  have ha_pos : 0 < a := by omega
  have hIne : I.Nonempty := Finset.card_pos.mp ha_pos
  have hdeg_le_a : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ a := fun v =>
    hImax' _ (isIndep_filter_adj_of_cliqueFree_three hcf v)
  let R : Finset V := Finset.univ \ I
  have hIR : Disjoint I R := Finset.sdiff_disjoint.symm
  set r := R.card
  have hr_eq : r = n - a := by
    dsimp only [r, R, n, a]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  set m := k - a
  obtain ⟨w, hwI, hwmax⟩ := Finset.exists_max_image I (fun u => (R.filter (G.Adj u)).card) hIne
  let A : Finset V := R.filter (G.Adj w)
  let B : Finset V := R \ A
  set d := A.card
  set b := B.card
  have hAR : A ⊆ R := Finset.filter_subset _ _
  have hBR : B ⊆ R := Finset.sdiff_subset
  have hIA : Disjoint I A := Disjoint.mono_right hAR hIR
  have hIB : Disjoint I B := Disjoint.mono_right hBR hIR
  have hAB : Disjoint A B := Finset.sdiff_disjoint.symm
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    isIndep_filter_adj_of_cliqueFree_three hcf w x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩) y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩)
  have hd_le_a : d ≤ a := hImax' A hAind
  have hb_eq : b = n - a - d := by
    dsimp only [b, B, d]
    rw [Finset.card_sdiff_of_subset hAR]
    exact congrArg (· - A.card) hr_eq
  have hE1_le_ad : ∑ u ∈ R, (I.filter (G.Adj u)).card ≤ a * d := by
    rw [sum_filter_adj_comm G R I]
    calc ∑ u ∈ I, (R.filter (G.Adj u)).card
        ≤ ∑ _u ∈ I, d := Finset.sum_le_sum fun u hu => hwmax u hu
      _ = a * d := by simp [a]
  by_cases hdm : d ≤ m
  · -- Subcase `d ≤ m`: uniform concave rounding on `R` (`B1`)!
    have hr_pos : 0 < r := by omega
    have hr_qpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
    obtain ⟨S, hScard, hSle⟩ := exists_half_two_mul_edges_le_indep_part G hIR hIind
      (by omega : I.card ≤ k) hr_pos (by omega : k - I.card ≤ R.card)
    let t : ℚ := (m : ℚ) / (r : ℚ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg m) (le_of_lt hr_qpos)
    have ht1 : t ≤ 1 := (div_le_one hr_qpos).mpr (by exact_mod_cast (by omega : m ≤ r))
    let E1 : ℕ := ∑ u ∈ R, (I.filter (G.Adj u)).card
    let E2 : ℕ := ∑ u ∈ R, (R.filter (G.Adj u)).card
    have hE12_le : E1 + E2 ≤ r * a := by
      simp only [E1, E2, ← Finset.sum_add_distrib]
      calc ∑ u ∈ R, ((I.filter (G.Adj u)).card + (R.filter (G.Adj u)).card)
          ≤ ∑ _u ∈ R, a := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hd : Disjoint (I.filter (G.Adj u)) (R.filter (G.Adj u)) :=
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIR
            rw [← Finset.card_union_of_disjoint hd]
            refine le_trans (Finset.card_le_card fun z hz => ?_) (hdeg_le_a u)
            simp only [Finset.mem_union, Finset.mem_filter] at hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.elim And.right And.right⟩
        _ = r * a := by simp [r]
    have hd := hdense (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
    have hd_q : ((n ^ 2 : ℕ) : ℚ) < 36 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
      exact_mod_cast hd
    have hS_q : 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
        2 * t * (E1 : ℚ) + t * t * (E2 : ℚ) := by
      simpa [E1, E2, t, m, r, a, Nat.cast_mul] using hSle
    have hE1_q : (E1 : ℚ) ≤ (a : ℚ) * (d : ℚ) := by exact_mod_cast hE1_le_ad
    have hE12_q : (E1 : ℚ) + (E2 : ℚ) ≤ (r : ℚ) * (a : ℚ) := by exact_mod_cast hE12_le
    have hbound : 2 * t * (E1 : ℚ) + t * t * (E2 : ℚ) ≤
        (2 * t - t * t) * ((a : ℚ) * (d : ℚ)) + t * t * ((r : ℚ) * (a : ℚ)) := by
      have h2t : 0 ≤ 2 * t - t * t := by
        have : 0 ≤ t * (2 - t) := mul_nonneg ht0 (by linarith)
        linarith
      have h1 := mul_le_mul_of_nonneg_left hE1_q h2t
      have h2 := mul_le_mul_of_nonneg_left hE12_q (mul_nonneg ht0 ht0)
      linarith
    have hclear : (r : ℚ) ^ 2 * ((2 * t - t * t) * ((a : ℚ) * (d : ℚ)) +
        t * t * ((r : ℚ) * (a : ℚ))) =
        (m : ℚ) * (a : ℚ) * (2 * (r : ℚ) * (d : ℚ) - (m : ℚ) * (d : ℚ) + (m : ℚ) * (r : ℚ)) := by
      dsimp only [t]; field_simp
    have h18_le : 18 * (m : ℚ) * (a : ℚ) *
        (2 * (r : ℚ) * (d : ℚ) - (m : ℚ) * (d : ℚ) + (m : ℚ) * (r : ℚ)) ≤
        (r : ℚ) ^ 2 * ((n ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_pow]
      have hr_q : (r : ℚ) = (n : ℚ) - (a : ℚ) := by
        have : r + a = n := by omega
        linarith [show (r : ℚ) + (a : ℚ) = (n : ℚ) from by exact_mod_cast this]
      have h2m_q : 2 * (m : ℚ) ≤ (n : ℚ) - 2 * (a : ℚ) := by
        have : 2 * m + 2 * a ≤ n := by omega
        linarith [show (2 * m + 2 * a : ℚ) ≤ (n : ℚ) from by exact_mod_cast this]
      by_cases h4a : 4 * a ≤ n
      · exact arith_36_case_a_le_quarter (Nat.cast_nonneg a) (by exact_mod_cast h4a) hr_q
          (Nat.cast_nonneg m) h2m_q (by exact_mod_cast hd_le_a)
      · exact arith_36_case_d_le_m (Nat.cast_nonneg a)
          (by exact_mod_cast (by omega : n ≤ 4 * a))
          (by exact_mod_cast (by omega : 3 * a ≤ n))
          hr_q (Nat.cast_nonneg m) h2m_q (Nat.cast_nonneg d) (by exact_mod_cast hdm)
    have hfinal : 18 * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) ≤ ((n ^ 2 : ℕ) : ℚ) := by
      have hr2_pos : (0 : ℚ) < (r : ℚ) ^ 2 := sq_pos_of_pos hr_qpos
      have hle1 : (r : ℚ) ^ 2 * (18 * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ))) ≤
          (r : ℚ) ^ 2 * ((n ^ 2 : ℕ) : ℚ) := by
        have : (r : ℚ) ^ 2 * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) ≤
            (m : ℚ) * (a : ℚ) * (2 * (r : ℚ) * (d : ℚ) - (m : ℚ) * (d : ℚ) + (m : ℚ) * (r : ℚ)) := by
          rw [← hclear]
          exact mul_le_mul_of_nonneg_left (le_trans hS_q hbound) (le_of_lt hr2_pos)
        linarith
      exact le_of_mul_le_mul_left hle1 hr2_pos
    linarith
  · -- Subcase `m < d`: 3-part `(I, A = N(w), B)` concave rounding (`f_IA`, `f_IB`, `f_AB`)!
    have hd_pos : 0 < d := by omega
    have hb_pos : 0 < b := by omega
    set mA := k - d
    have hmA_pos : 0 < mA := by omega
    obtain ⟨SIA, hSIAcard, hSIAle⟩ := exists_half_two_mul_edges_le_indep_part G hIA hIind
      (by omega : I.card ≤ k) hd_pos (by omega : k - I.card ≤ A.card)
    have hAzero : ∑ u ∈ A, (A.filter (G.Adj u)).card = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr ?_
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz; exact hAind u hu z hz
    rw [hAzero] at hSIAle
    obtain ⟨SIB, hSIBcard, hSIBle⟩ := exists_half_two_mul_edges_le_indep_part G hIB hIind
      (by omega : I.card ≤ k) hb_pos (by omega : k - I.card ≤ B.card)
    obtain ⟨SAB, hSABcard, hSABle⟩ := exists_half_two_mul_edges_le_indep_part G hAB hAind
      (by omega : A.card ≤ k) hb_pos (by omega : k - A.card ≤ B.card)
    let eIA : ℕ := ∑ u ∈ A, (I.filter (G.Adj u)).card
    let eIB : ℕ := ∑ u ∈ B, (I.filter (G.Adj u)).card
    let eAB : ℕ := ∑ u ∈ B, (A.filter (G.Adj u)).card
    let E2B : ℕ := ∑ u ∈ B, (B.filter (G.Adj u)).card
    have hIA_IB : eIA + eIB ≤ a * d := by
      have hunAB : A ∪ B = R := Finset.union_sdiff_of_subset hAR
      have : eIA + eIB = ∑ u ∈ R, (I.filter (G.Adj u)).card := by
        rw [← hunAB, Finset.sum_union hAB]
      rw [this]; exact hE1_le_ad
    have hIA_AB : eIA + eAB ≤ d * a := by
      rw [show eAB = ∑ u ∈ A, (B.filter (G.Adj u)).card from sum_filter_adj_comm G B A]
      simp only [eIA, ← Finset.sum_add_distrib]
      calc ∑ u ∈ A, ((I.filter (G.Adj u)).card + (B.filter (G.Adj u)).card)
          ≤ ∑ _u ∈ A, a := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hd : Disjoint (I.filter (G.Adj u)) (B.filter (G.Adj u)) :=
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIB
            rw [← Finset.card_union_of_disjoint hd]
            refine le_trans (Finset.card_le_card fun z hz => ?_) (hdeg_le_a u)
            simp only [Finset.mem_union, Finset.mem_filter] at hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.elim And.right And.right⟩
        _ = d * a := by simp [d]
    have hIB_AB_B : eIB + eAB + E2B ≤ b * a := by
      simp only [eIB, eAB, E2B, ← Finset.sum_add_distrib]
      calc ∑ u ∈ B, ((I.filter (G.Adj u)).card + (A.filter (G.Adj u)).card + (B.filter (G.Adj u)).card)
          ≤ ∑ _u ∈ B, a := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hd1 : Disjoint (I.filter (G.Adj u)) (A.filter (G.Adj u)) :=
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIA
            have hd2 : Disjoint (I.filter (G.Adj u) ∪ A.filter (G.Adj u)) (B.filter (G.Adj u)) := by
              rw [Finset.disjoint_union_left]
              exact ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIB,
                Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB⟩
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            refine le_trans (Finset.card_le_card fun z hz => ?_) (hdeg_le_a u)
            simp only [Finset.mem_union, Finset.mem_filter] at hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
            rcases hz with (⟨_, h1⟩ | ⟨_, h2⟩) | ⟨_, h3⟩ <;> assumption
        _ = b * a := by simp [b]
    have hd1 : (n : ℚ) ^ 2 < 36 * ((G.induce (SIA : Set V)).edgeSet.ncard : ℚ) := by
      rw [← Nat.cast_pow]
      exact_mod_cast hdense (SIA : Set V) (by rw [Set.ncard_coe_finset, hSIAcard]; omega)
    have hd2 : (n : ℚ) ^ 2 < 36 * ((G.induce (SIB : Set V)).edgeSet.ncard : ℚ) := by
      rw [← Nat.cast_pow]
      exact_mod_cast hdense (SIB : Set V) (by rw [Set.ncard_coe_finset, hSIBcard]; omega)
    have hd3 : (n : ℚ) ^ 2 < 36 * ((G.induce (SAB : Set V)).edgeSet.ncard : ℚ) := by
      rw [← Nat.cast_pow]
      exact_mod_cast hdense (SAB : Set V) (by rw [Set.ncard_coe_finset, hSABcard]; omega)
    have hq1 : (n : ℚ) ^ 2 / 18 < 2 * ((m : ℚ) / (d : ℚ)) * (eIA : ℚ) := by
      have h : 2 * ((G.induce (SIA : Set V)).edgeSet.ncard : ℚ) ≤
          2 * ((m : ℚ) / (d : ℚ)) * (eIA : ℚ) := by
        simpa [eIA, m, d, a, Nat.cast_mul] using hSIAle
      linarith
    have hq2 : (n : ℚ) ^ 2 / 18 < 2 * ((m : ℚ) / (b : ℚ)) * (eIB : ℚ) +
        ((m : ℚ) / (b : ℚ)) * ((m : ℚ) / (b : ℚ)) * (E2B : ℚ) := by
      have h : 2 * ((G.induce (SIB : Set V)).edgeSet.ncard : ℚ) ≤
          2 * ((m : ℚ) / (b : ℚ)) * (eIB : ℚ) +
          ((m : ℚ) / (b : ℚ)) * ((m : ℚ) / (b : ℚ)) * (E2B : ℚ) := by
        simpa [eIB, E2B, m, b, a, Nat.cast_mul] using hSIBle
      linarith
    have hq3 : (n : ℚ) ^ 2 / 18 < 2 * ((mA : ℚ) / (b : ℚ)) * (eAB : ℚ) +
        ((mA : ℚ) / (b : ℚ)) * ((mA : ℚ) / (b : ℚ)) * (E2B : ℚ) := by
      have h : 2 * ((G.induce (SAB : Set V)).edgeSet.ncard : ℚ) ≤
          2 * ((mA : ℚ) / (b : ℚ)) * (eAB : ℚ) +
          ((mA : ℚ) / (b : ℚ)) * ((mA : ℚ) / (b : ℚ)) * (E2B : ℚ) := by
        simpa [eAB, E2B, mA, b, d, Nat.cast_mul] using hSABle
      linarith
    exact arith_36_b2_contra (Nat.cast_nonneg a) (by exact_mod_cast le_of_lt h3a_lt)
      (by exact_mod_cast hd_le_a) (by exact_mod_cast hd_pos) (by exact_mod_cast hb_pos)
      (by exact_mod_cast hm_pos) (by exact_mod_cast hmA_pos)
      (by exact_mod_cast (by omega : b + a + d = n))
      (by have : 2 * m + 2 * a ≤ n := by omega
          linarith [show (2 * m + 2 * a : ℚ) ≤ (n : ℚ) from by exact_mod_cast this])
      (by have : 2 * mA + 2 * d ≤ n := by omega
          linarith [show (2 * mA + 2 * d : ℚ) ≤ (n : ℚ) from by exact_mod_cast this])
      (by exact_mod_cast (by omega : m + mA ≤ b)) (Nat.cast_nonneg E2B)
      (by exact_mod_cast hIA_IB) (by exact_mod_cast hIA_AB) (by exact_mod_cast hIB_AB_B)
      hq1 hq2 hq3

-- Stage-2 additions for FormalConjectures/ErdosProblems/128.lean:
--   8. Erdos128.erdos_128_exact_50_girth_ge_five_of_ge_38
--   9. Erdos128.erdos_128_edge_tr4_bound

/-- Elementary Cauchy–Schwarz inequality for finite sums of natural numbers. -/
lemma sq_sum_le_card_mul_sum_sq_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  zify
  have hnn : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have h1 : ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2) - 2 * (f x : ℤ) * (f y : ℤ) := fun _ _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ x ∈ s, ∑ _y ∈ s, (f x : ℤ) ^ 2 = (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hs2 : ∑ _x ∈ s, ∑ y ∈ s, (f y : ℤ) ^ 2 = (s.card : ℤ) * ∑ y ∈ s, (f y : ℤ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have hs3 : ∑ x ∈ s, ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ) =
        2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      calc ∑ x ∈ s, ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)
          = ∑ x ∈ s, (2 * (f x : ℤ)) * ∑ y ∈ s, (f y : ℤ) :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ x ∈ s, 2 * (f x : ℤ)) * ∑ y ∈ s, (f y : ℤ) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ x ∈ s, (f x : ℤ)) * ∑ y ∈ s, (f y : ℤ) := by rw [← Finset.mul_sum]
        _ = 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by ring
    rw [hs1, hs2, hs3]
    ring
  linarith

omit [Fintype V] in
/-- A triangle-free graph has no triple of pairwise adjacent vertices. -/
lemma false_of_triangle_of_cliqueFree_three {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : False := by
  classical
  exact hcf {u, v, w} ⟨by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact huv
    · exact huw
    · exact huv.symm
    · exact (hab rfl).elim
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact (hab rfl).elim, by
    have h1 : u ≠ v := G.ne_of_adj huv
    have h2 : u ≠ w := G.ne_of_adj huw
    have h3 : v ≠ w := G.ne_of_adj hvw
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]⟩

/-- Mantel's theorem (`4 * e(G) ≤ n^2`) for every finite triangle-free graph. -/
lemma mantel_four_mul_edges_le_sq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) :
    4 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set E := G.edgeSet.ncard
  let d : V → ℕ := fun v => (Finset.univ.filter (G.Adj v)).card
  have hsum_d : ∑ v : V, d v = 2 * E := (twice_edgeSet_ncard G).symm
  have hdeg_pair : ∀ u v : V, G.Adj u v → d u + d v ≤ n := by
    intro u v huv
    have hdisj : Disjoint (Finset.univ.filter (G.Adj u)) (Finset.univ.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      exact false_of_triangle_of_cliqueFree_three hcf huv
        (Finset.mem_filter.mp hwu).2 (Finset.mem_filter.mp hwv).2
    have hun : (Finset.univ.filter (G.Adj u) ∪ Finset.univ.filter (G.Adj v)).card ≤ n := by
      simpa [n] using Finset.card_le_univ (Finset.univ.filter (G.Adj u) ∪ Finset.univ.filter (G.Adj v))
    rwa [Finset.card_union_of_disjoint hdisj] at hun
  have hsq_ub : 2 * ∑ u : V, d u ^ 2 ≤ 2 * E * n := by
    have h1 : ∑ u : V, d u ^ 2 = ∑ u : V, ∑ _v ∈ Finset.univ.filter (G.Adj u), d u := by
      refine Finset.sum_congr rfl fun u _ => by simp [sq, d]
    have h2 : ∑ u : V, d u ^ 2 = ∑ u : V, ∑ v ∈ Finset.univ.filter (G.Adj u), d v := by
      rw [h1]
      have hs : ∀ u : V, (∑ _v ∈ Finset.univ.filter (G.Adj u), d u) =
          ∑ v : V, if G.Adj u v then d u else 0 := fun u => Finset.sum_filter _ _
      simp_rw [hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u v
      · simp [h, h.symm]
      · have h' : ¬ G.Adj v u := fun hv => h hv.symm
        simp [h, h']
    have hsum2 : 2 * ∑ u : V, d u ^ 2 =
        ∑ u : V, ∑ v ∈ Finset.univ.filter (G.Adj u), (d u + d v) := by
      calc 2 * ∑ u : V, d u ^ 2
          = (∑ u : V, d u ^ 2) + (∑ u : V, d u ^ 2) := two_mul _
        _ = (∑ u : V, ∑ _v ∈ Finset.univ.filter (G.Adj u), d u) +
              (∑ u : V, ∑ v ∈ Finset.univ.filter (G.Adj u), d v) := congrArg₂ (· + ·) h1 h2
        _ = ∑ u : V, ∑ v ∈ Finset.univ.filter (G.Adj u), (d u + d v) := by
              simp_rw [← Finset.sum_add_distrib]
    rw [hsum2]
    calc ∑ u : V, ∑ v ∈ Finset.univ.filter (G.Adj u), (d u + d v)
        ≤ ∑ u : V, ∑ _v ∈ Finset.univ.filter (G.Adj u), n :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
            hdeg_pair u v (Finset.mem_filter.mp hv).2
      _ = (∑ u : V, d u) * n := by simp [d, Finset.sum_mul]
      _ = 2 * E * n := by rw [hsum_d]
  have hcs := sq_sum_le_card_mul_sum_sq_nat Finset.univ d
  rw [hsum_d, Finset.card_univ] at hcs
  have h1 : ∑ u : V, d u ^ 2 ≤ E * n :=
    Nat.le_of_mul_le_mul_left (by calc 2 * ∑ u : V, d u ^ 2 ≤ 2 * E * n := hsq_ub
      _ = 2 * (E * n) := by ring) (by decide : 0 < 2)
  have h4E2 : 4 * E ^ 2 ≤ E * n ^ 2 := by
    calc 4 * E ^ 2 = (2 * E) ^ 2 := by ring
      _ ≤ n * ∑ u : V, d u ^ 2 := hcs
      _ ≤ n * (E * n) := Nat.mul_le_mul_left n h1
      _ = E * n ^ 2 := by ring
  by_cases hE0 : E = 0
  · simp [hE0]
  · exact Nat.le_of_mul_le_mul_left
      (by calc E * (4 * E) = 4 * E ^ 2 := by ring
        _ ≤ E * n ^ 2 := h4E2) (Nat.pos_of_ne_zero hE0)

/-- **Exact `1/50` Erdős Problem #128 for all girth-`≥ 5` graphs with `n ≥ 38`:**
every finite triangle-free, `C₄`-free graph (at most one common neighbor per distinct pair of
vertices) on `n ≥ 38` vertices satisfies `25 * e(G) ≤ 2 * n^2`, hence contains a `⌊n/2⌋`-subset
with at most `n^2 / 50` edges. Matches Razborov (2022)'s girth-`≥ 5` theorem with an explicit
finite threshold (`n ≥ 38`, zero asymptotics). -/
theorem erdos_128_exact_50_girth_ge_five_of_ge_38 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3)
    (hc4 : ∀ u v : V, u ≠ v → {w : V | G.Adj u w ∧ G.Adj v w}.ncard ≤ 1)
    (hn : 38 ≤ Fintype.card V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) : False := by
  classical
  set n := Fintype.card V
  set E := G.edgeSet.ncard
  let d : V → ℕ := fun v => (Finset.univ.filter (G.Adj v)).card
  have hsum_d : ∑ v : V, d v = 2 * E := (twice_edgeSet_ncard G).symm
  have hc4' : ∀ u v : V, u ≠ v →
      (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card ≤ 1 := by
    intro u v huv
    have hset : ((Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w : Finset V) : Set V) =
        {w : V | G.Adj u w ∧ G.Adj v w} := by ext w; simp
    rw [← Set.ncard_coe_finset, hset]
    exact hc4 u v huv
  have hcherry_lhs : ∑ w : V, (d w ^ 2 - d w) =
      ∑ u : V, ∑ v : V, if u ≠ v then
        (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card else 0 := by
    have h1 : ∀ w : V, d w ^ 2 - d w =
        ∑ u : V, ∑ v : V, if u ≠ v ∧ G.Adj w u ∧ G.Adj w v then 1 else 0 := by
      intro w
      have htot : d w ^ 2 =
          ∑ u : V, ∑ v : V, if G.Adj w u ∧ G.Adj w v then 1 else 0 := by
        rw [sq]
        have hd1 : d w = ∑ u : V, if G.Adj w u then 1 else 0 := by
          dsimp only [d]; rw [Finset.card_filter]
        rw [hd1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases hwu : G.Adj w u
          · by_cases hwv : G.Adj w v
            · simp [hwu, hwv]
            · simp [hwu, hwv]
          · simp [hwu]
      have hdiag : d w =
          ∑ u : V, ∑ v : V, if u = v ∧ G.Adj w u ∧ G.Adj w v then 1 else 0 := by
        have hd1 : d w = ∑ u : V, if G.Adj w u then 1 else 0 := by
          dsimp only [d]; rw [Finset.card_filter]
        rw [hd1]
        refine Finset.sum_congr rfl fun u _ => ?_
        have : (∑ v : V, if u = v ∧ G.Adj w u ∧ G.Adj w v then (1 : ℕ) else 0) =
            ∑ v : V, if v = u then (if G.Adj w u then 1 else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ => by
            by_cases huv : v = u
            · subst huv; simp
            · have : u ≠ v := Ne.symm huv; simp [huv, this]
        rw [this, Finset.sum_ite_eq']
        simp
      have hadd : (∑ u : V, ∑ v : V, if u ≠ v ∧ G.Adj w u ∧ G.Adj w v then 1 else 0) +
          (∑ u : V, ∑ v : V, if u = v ∧ G.Adj w u ∧ G.Adj w v then 1 else 0) =
          ∑ u : V, ∑ v : V, if G.Adj w u ∧ G.Adj w v then 1 else 0 := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v <;> simp [huv]
      omega
    rw [Finset.sum_congr rfl fun w _ => h1 w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, true_and, Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : G.Adj w u
      · by_cases h2 : G.Adj w v
        · simp [h1, h2, h1.symm, h2.symm]
        · have h2' : ¬ G.Adj v w := fun h => h2 h.symm
          simp [h2, h2']
      · have h1' : ¬ G.Adj u w := fun h => h1 h.symm
        simp [h1, h1']
  have hcherry_ub : ∑ u : V, ∑ v : V, (if u ≠ v then
      (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card else 0) ≤
      ∑ u : V, (n - 1 - d u) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hnon : (Finset.univ.filter fun v : V => u ≠ v ∧ ¬ G.Adj u v).card = n - 1 - d u := by
      have hdisj : Disjoint ({u} : Finset V) (Finset.univ.filter (G.Adj u)) := by
        rw [Finset.disjoint_singleton_left]; simp
      have hfilt : (Finset.univ.filter fun v : V => u ≠ v ∧ ¬ G.Adj u v) =
          Finset.univ \ ({u} ∪ Finset.univ.filter (G.Adj u)) := by
        ext v; simp [eq_comm, ne_eq, not_or]
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_univ]
      dsimp only [n, d]; omega
    rw [← hnon, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · simp [huv]
    · by_cases hadj : G.Adj u v
      · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, hadj, not_true_eq_false, and_false]
        have hzero : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨huw, hvw⟩
          exact false_of_triangle_of_cliqueFree_three hcf hadj huw hvw
        rw [hzero, Finset.card_empty]
      · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, hadj, not_false_eq_true, and_self]
        exact hc4' u v huv
  have hsum_sq : ∑ w : V, d w ^ 2 ≤ n * (n - 1) := by
    have hle1 : ∑ w : V, (d w ^ 2 - d w) ≤ ∑ u : V, (n - 1 - d u) :=
      hcherry_lhs ▸ hcherry_ub
    have hadd_l : ∑ w : V, (d w ^ 2 - d w) + ∑ w : V, d w = ∑ w : V, d w ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have : d w ≤ d w ^ 2 := by rw [sq]; exact Nat.le_mul_self (d w)
      omega
    have hadd_r : ∑ u : V, (n - 1 - d u) + ∑ u : V, d u = n * (n - 1) := by
      rw [← Finset.sum_add_distrib]
      have hdu : ∀ u : V, d u ≤ n - 1 := by
        intro u
        have hsub : Finset.univ.filter (G.Adj u) ⊆ Finset.univ.erase u := by
          intro v hv
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hv).2).symm, Finset.mem_univ v⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc
        exact hc
      calc ∑ u : V, (n - 1 - d u + d u)
          = ∑ _u : V, (n - 1) := Finset.sum_congr rfl fun u _ => by have := hdu u; omega
        _ = n * (n - 1) := by simp [n]
    omega
  have hcs := sq_sum_le_card_mul_sum_sq_nat Finset.univ d
  rw [hsum_d, Finset.card_univ] at hcs
  have h4E2 : 4 * E ^ 2 ≤ n ^ 2 * (n - 1) := by
    calc 4 * E ^ 2 = (2 * E) ^ 2 := by ring
      _ ≤ n * ∑ w : V, d w ^ 2 := hcs
      _ ≤ n * (n * (n - 1)) := Nat.mul_le_mul_left n hsum_sq
      _ = n ^ 2 * (n - 1) := by ring
  have hsparse : 25 * E ≤ 2 * n ^ 2 := by
    by_cases hn38 : n = 38
    · rw [hn38] at h4E2 ⊢
      have hE115 : E ≤ 115 := by
        by_contra hgt
        have h116 : 116 ≤ E := by omega
        have : 4 * 116 ^ 2 ≤ 4 * E ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h116 2)
        omega
      omega
    · have hn39 : 39 ≤ n := by omega
      have hpoly : 625 * (n - 1) ≤ 16 * n ^ 2 := by
        zify [show 1 ≤ n by omega]
        have hn39' : (39 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn39
        nlinarith
      have hsq_le : (25 * E) ^ 2 ≤ (2 * n ^ 2) ^ 2 := by
        have h1 : 4 * (25 * E) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := by
          calc 4 * (25 * E) ^ 2 = 625 * (4 * E ^ 2) := by ring
            _ ≤ 625 * (n ^ 2 * (n - 1)) := Nat.mul_le_mul_left 625 h4E2
            _ = n ^ 2 * (625 * (n - 1)) := by ring
            _ ≤ n ^ 2 * (16 * n ^ 2) := Nat.mul_le_mul_left (n ^ 2) hpoly
            _ = 4 * (2 * n ^ 2) ^ 2 := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 4)
      by_contra hgt
      have hlt : 2 * n ^ 2 < 25 * E := by omega
      have hsq_lt : (2 * n ^ 2) ^ 2 < (25 * E) ^ 2 := by
        calc (2 * n ^ 2) ^ 2 = (2 * n ^ 2) * (2 * n ^ 2) := sq _
          _ < (25 * E) * (25 * E) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
          _ = (25 * E) ^ 2 := (sq _).symm
      omega
  exact erdos_128_exact_50_edge_sparse V G hdense hsparse

/-- Pure rational edge-elimination lemma for `erdos_128_edge_tr4_bound`. -/
lemma arith_edge_elim {mA mB w eAW eBW E2W eAB E e1 e2 : ℚ}
    (hmA : 0 < mA) (hmB : 0 < mB) (hw : 0 < w)
    (hsum_m : mA + mB ≤ w) (heAW_nn : 0 ≤ eAW) (heBW_nn : 0 ≤ eBW) (hE2_nn : 0 ≤ E2W)
    (htot : 2 * eAW + 2 * eBW + E2W + 2 * eAB = 2 * E)
    (he1 : 2 * e1 ≤ 2 * (mA / w) * eAW + (mA / w) * (mA / w) * E2W)
    (he2 : 2 * e2 ≤ 2 * (mB / w) * eBW + (mB / w) * (mB / w) * E2W) :
    4 * min e1 e2 + eAB ≤ E := by
  set t1 := mA / w
  set t2 := mB / w
  have ht1 : 0 < t1 := div_pos hmA hw
  have ht2 : 0 < t2 := div_pos hmB hw
  have ht12 : t1 + t2 ≤ 1 := by
    dsimp only [t1, t2]; rw [← add_div, div_le_one hw]; exact hsum_m
  have hmin1 : min e1 e2 ≤ e1 := min_le_left e1 e2
  have hmin2 : min e1 e2 ≤ e2 := min_le_right e1 e2
  have h1 : t2 * (2 * min e1 e2) ≤ t2 * (2 * t1 * eAW + t1 * t1 * E2W) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht2)
  have h2 : t1 * (2 * min e1 e2) ≤ t1 * (2 * t2 * eBW + t2 * t2 * E2W) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht1)
  have hcomb : (t1 + t2) * (2 * min e1 e2) ≤
      t1 * t2 * (2 * eAW + 2 * eBW + (t1 + t2) * E2W) := by
    have hlhs : t2 * (2 * min e1 e2) + t1 * (2 * min e1 e2) = (t1 + t2) * (2 * min e1 e2) := by ring
    have hrhs : t2 * (2 * t1 * eAW + t1 * t1 * E2W) + t1 * (2 * t2 * eBW + t2 * t2 * E2W) =
        t1 * t2 * (2 * eAW + 2 * eBW + (t1 + t2) * E2W) := by ring
    linarith
  have hstep : 2 * eAW + 2 * eBW + (t1 + t2) * E2W ≤ 2 * (E - eAB) := by
    have := mul_le_mul_of_nonneg_right ht12 hE2_nn
    linarith
  have hcomb2 : (t1 + t2) * (2 * min e1 e2) ≤ t1 * t2 * (2 * (E - eAB)) :=
    le_trans hcomb (mul_le_mul_of_nonneg_left hstep (le_of_lt (mul_pos ht1 ht2)))
  have ham : 4 * (t1 * t2) ≤ (t1 + t2) ^ 2 := by nlinarith [sq_nonneg (t1 - t2)]
  have ham2 : 4 * (t1 * t2) ≤ t1 + t2 := by nlinarith
  have hE_ge : 0 ≤ E - eAB := by linarith
  have hfinal : (t1 + t2) * (4 * min e1 e2) ≤ (t1 + t2) * (E - eAB) := by
    have := mul_le_mul_of_nonneg_right ham2 hE_ge
    linarith
  have hcancel := le_of_mul_le_mul_left hfinal (by linarith : 0 < t1 + t2)
  linarith

/-- For any edge `p ~ q` in a triangle-free graph with `deg(p), deg(q) < ⌊n/2⌋`, there exists a
`⌊n/2⌋`-subset `S` satisfying `4 * e(G[S]) + e(N(p), N(q)) ≤ e(G)`. -/
lemma exists_half_four_mul_edges_le_edge_sub_codeg [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {p q : V} (hpq : G.Adj p q)
    (hdp : (Finset.univ.filter (G.Adj p)).card < Fintype.card V / 2)
    (hdq : (Finset.univ.filter (G.Adj q)).card < Fintype.card V / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      4 * (G.induce (S : Set V)).edgeSet.ncard +
        ∑ x ∈ Finset.univ.filter (G.Adj p),
          ((Finset.univ.filter (G.Adj q)).filter (G.Adj x)).card ≤ G.edgeSet.ncard := by
  set n := Fintype.card V
  set k := n / 2
  let A : Finset V := Finset.univ.filter (G.Adj p)
  let B : Finset V := Finset.univ.filter (G.Adj q)
  have hA_lt : A.card < k := hdp
  have hB_lt : B.card < k := hdq
  let W : Finset V := Finset.univ \ (A ∪ B)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact false_of_triangle_of_cliqueFree_three hcf hpq
      (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2
  have hABW : Disjoint (A ∪ B) W := Finset.sdiff_disjoint.symm
  have hAW : Disjoint A W := Disjoint.mono_left Finset.subset_union_left hABW
  have hBW : Disjoint B W := Disjoint.mono_left Finset.subset_union_right hABW
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := isIndep_filter_adj_of_cliqueFree_three hcf p
  have hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := isIndep_filter_adj_of_cliqueFree_three hcf q
  have hWcard : W.card = n - A.card - B.card := by
    dsimp only [W, n]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hAB]
    omega
  have hWpos : 0 < W.card := by omega
  obtain ⟨S1, hS1card, hS1le⟩ := exists_half_two_mul_edges_le_indep_part G hAW hAind
    (by omega : A.card ≤ k) hWpos (by omega : k - A.card ≤ W.card)
  obtain ⟨S2, hS2card, hS2le⟩ := exists_half_two_mul_edges_le_indep_part G hBW hBind
    (by omega : B.card ≤ k) hWpos (by omega : k - B.card ≤ W.card)
  let eAB : ℕ := ∑ x ∈ A, (B.filter (G.Adj x)).card
  let eAW : ℕ := ∑ u ∈ W, (A.filter (G.Adj u)).card
  let eBW : ℕ := ∑ u ∈ W, (B.filter (G.Adj u)).card
  let E2W : ℕ := ∑ u ∈ W, (W.filter (G.Adj u)).card
  have htot_nat : 2 * eAW + 2 * eBW + E2W + 2 * eAB = 2 * G.edgeSet.ncard := by
    rw [twice_edgeSet_ncard G]
    have hun : (A ∪ B) ∪ W = Finset.univ := by ext u; simp [W]
    have hdeg_split : ∀ u : V, (Finset.univ.filter (G.Adj u)).card =
        (A.filter (G.Adj u)).card + (B.filter (G.Adj u)).card + (W.filter (G.Adj u)).card := by
      intro u
      have hf : Finset.univ.filter (G.Adj u) =
          (A.filter (G.Adj u) ∪ B.filter (G.Adj u)) ∪ W.filter (G.Adj u) := by
        ext z; simp [W]; tauto
      have hd1 : Disjoint (A.filter (G.Adj u)) (B.filter (G.Adj u)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB
      have hd2 : Disjoint (A.filter (G.Adj u) ∪ B.filter (G.Adj u)) (W.filter (G.Adj u)) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAW,
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hBW⟩
      rw [hf, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hA0 : ∑ u ∈ A, (A.filter (G.Adj u)).card = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (by
        ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hz; exact hAind u hu z hz)
    have hB0 : ∑ u ∈ B, (B.filter (G.Adj u)).card = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (by
        ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hz; exact hBind u hu z hz)
    have hsum_deg : ∑ u : V, (Finset.univ.filter (G.Adj u)).card =
        ∑ u ∈ (A ∪ B) ∪ W, (Finset.univ.filter (G.Adj u)).card := by rw [hun]
    rw [hsum_deg, Finset.sum_union hABW, Finset.sum_union hAB]
    simp_rw [hdeg_split, Finset.sum_add_distrib]
    rw [hA0, hB0, sum_filter_adj_comm G B A, sum_filter_adj_comm G A W, sum_filter_adj_comm G B W]
    dsimp only [eAB, eAW, eBW, E2W]
    omega
  have helim := arith_edge_elim
    (mA := ((k - A.card : ℕ) : ℚ)) (mB := ((k - B.card : ℕ) : ℚ)) (w := (W.card : ℚ))
    (eAW := (eAW : ℚ)) (eBW := (eBW : ℚ)) (E2W := (E2W : ℚ))
    (eAB := (eAB : ℚ)) (E := (G.edgeSet.ncard : ℚ))
    (e1 := ((G.induce (S1 : Set V)).edgeSet.ncard : ℚ))
    (e2 := ((G.induce (S2 : Set V)).edgeSet.ncard : ℚ))
    (by exact_mod_cast (by omega : 0 < k - A.card))
    (by exact_mod_cast (by omega : 0 < k - B.card))
    (by exact_mod_cast hWpos)
    (by exact_mod_cast (by omega : (k - A.card) + (k - B.card) ≤ W.card))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast htot_nat)
    (by simpa [eAW, E2W, Nat.cast_mul] using hS1le)
    (by simpa [eBW, E2W, Nat.cast_mul] using hS2le)
  by_cases hle : (G.induce (S1 : Set V)).edgeSet.ncard ≤ (G.induce (S2 : Set V)).edgeSet.ncard
  · refine ⟨S1, hS1card, ?_⟩
    have hmin : min ((G.induce (S1 : Set V)).edgeSet.ncard : ℚ)
        ((G.induce (S2 : Set V)).edgeSet.ncard : ℚ) =
        ((G.induce (S1 : Set V)).edgeSet.ncard : ℚ) :=
      min_eq_left (by exact_mod_cast hle)
    rw [hmin] at helim
    exact_mod_cast helim
  · refine ⟨S2, hS2card, ?_⟩
    have hmin : min ((G.induce (S1 : Set V)).edgeSet.ncard : ℚ)
        ((G.induce (S2 : Set V)).edgeSet.ncard : ℚ) =
        ((G.induce (S2 : Set V)).edgeSet.ncard : ℚ) :=
      min_eq_right (by exact_mod_cast (le_of_not_ge hle))
    rw [hmin] at helim
    exact_mod_cast helim

/-- Trace identity: summing `e(N(p), N(q))` over all directed edges `(p, q)` equals
`Tr(A⁴) = ∑ u, ∑ v, codeg(u, v)^2`. -/
lemma sum_edge_inter_eq_sum_codeg_sq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ p : V, ∑ q ∈ Finset.univ.filter (G.Adj p),
      ∑ x ∈ Finset.univ.filter (G.Adj p),
        ((Finset.univ.filter (G.Adj q)).filter (G.Adj x)).card) =
    ∑ u : V, ∑ v : V, (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card ^ 2 := by
  have hlhs : (∑ p : V, ∑ q ∈ Finset.univ.filter (G.Adj p),
      ∑ x ∈ Finset.univ.filter (G.Adj p),
        ((Finset.univ.filter (G.Adj q)).filter (G.Adj x)).card) =
      ∑ p : V, ∑ q : V, ∑ x : V, ∑ y : V,
        if G.Adj p q ∧ G.Adj p x ∧ G.Adj q y ∧ G.Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : G.Adj p q
    · simp only [hpq, ↓reduceIte, true_and]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hpx : G.Adj p x
      · simp only [hpx, ↓reduceIte, true_and]
        rw [Finset.card_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases hqy : G.Adj q y <;> by_cases hxy : G.Adj x y <;> simp [hqy, hxy]
      · simp [hpx]
    · simp [hpq]
  have hrhs : (∑ u : V, ∑ v : V,
      (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card ^ 2) =
      ∑ p : V, ∑ y : V, ∑ q : V, ∑ x : V,
        if G.Adj p q ∧ G.Adj p x ∧ G.Adj q y ∧ G.Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : ((G.Adj p q ∧ G.Adj y q) ∧ (G.Adj p x ∧ G.Adj y x)) ↔
        (G.Adj p q ∧ G.Adj p x ∧ G.Adj q y ∧ G.Adj x y) := by
      rw [G.adj_comm y q, G.adj_comm y x]; tauto
    rw [ite_mul, one_mul, zero_mul, ← ite_and]
    simp only [hiff]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc ∑ q : V, ∑ x : V, ∑ y : V,
          (if G.Adj p q ∧ G.Adj p x ∧ G.Adj q y ∧ G.Adj x y then (1 : ℕ) else 0)
      = ∑ q : V, ∑ y : V, ∑ x : V,
          (if G.Adj p q ∧ G.Adj p x ∧ G.Adj q y ∧ G.Adj x y then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y : V, ∑ q : V, ∑ x : V,
          (if G.Adj p q ∧ G.Adj p x ∧ G.Adj q y ∧ G.Adj x y then 1 else 0) :=
        Finset.sum_comm

/-- **Exact Finite-`n` Edge-Neighborhood / `Tr(A⁴)` Sparse-Halves Theorem:**
for every finite triangle-free graph `G` on `n` vertices with `E = G.edgeSet.ncard` edges,
there exists an induced subgraph `S` of size `⌊n/2⌋` satisfying
`4 * n^2 * (n^2 - 2 * E) * e(G[S]) + 8 * E^3 ≤ E * n^2 * (n^2 - 2 * E)`.
This is exact for every finite `n` with zero asymptotic error, matches the Clebsch graph bound
`27/1024` at `p = 5/32`, and beats `27/1024` whenever `E/n^2 ≤ 0.128` or `E/n^2 ≥ 0.184`. -/
theorem erdos_128_edge_tr4_bound (V : Type) [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      4 * Fintype.card V ^ 2 * (Fintype.card V ^ 2 - 2 * G.edgeSet.ncard) *
        (G.induce (S : Set V)).edgeSet.ncard + 8 * G.edgeSet.ncard ^ 3 ≤
        G.edgeSet.ncard * Fintype.card V ^ 2 * (Fintype.card V ^ 2 - 2 * G.edgeSet.ncard) := by
  classical
  set n := Fintype.card V
  set k := n / 2
  set E := G.edgeSet.ncard
  have hmantel : 4 * E ≤ n ^ 2 := mantel_four_mul_edges_le_sq G hcf
  -- Case 1: `E = 0` -> any `k`-subset has `0` edges.
  by_cases hE0 : E = 0
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_univ]; omega : k ≤ (Finset.univ : Finset V).card)
    have heS : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      have hG0 : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hE0
      have hS0 : (G.induce (S : Set V)).edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          have : s(x.1, y.1) ∈ G.edgeSet := he
          rw [hG0] at this
          exact this
      rw [hS0, Set.ncard_empty]
    exact ⟨S, hScard, by rw [heS]; simp [hE0]⟩
  -- Case 2: some vertex has degree `≥ k` -> `N(v)` contains a `k`-element independent set (`0` edges).
  by_cases hdeg_big : ∃ v : V, k ≤ (Finset.univ.filter (G.Adj v)).card
  · obtain ⟨v, hv⟩ := hdeg_big
    obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq hv
    have hSind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy =>
      isIndep_filter_adj_of_cliqueFree_three hcf v x (hSN hx) y (hSN hy)
    have heS : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      have hS0 : (G.induce (S : Set V)).edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          exact hSind x.1 x.2 y.1 y.2 he
      rw [hS0, Set.ncard_empty]
    refine ⟨S, hScard, ?_⟩
    rw [heS, mul_zero, zero_add]
    have h2E_le : 2 * E ≤ n ^ 2 := by omega
    zify [h2E_le]
    have hm_z : 4 * (E : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hmantel
    have hE_nn : (0 : ℤ) ≤ (E : ℤ) := Int.natCast_nonneg E
    have hquad : 8 * (E : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 2 * (E : ℤ)) := by
      have hid : (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 2 * (E : ℤ)) - 8 * (E : ℤ) ^ 2 =
          ((n : ℤ) ^ 2 - 4 * (E : ℤ)) * ((n : ℤ) ^ 2 + 2 * (E : ℤ)) := by ring
      have hprod : 0 ≤ ((n : ℤ) ^ 2 - 4 * (E : ℤ)) * ((n : ℤ) ^ 2 + 2 * (E : ℤ)) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left hquad hE_nn
    linarith
  -- Case 3: `E > 0` and every vertex has degree `< k`!
  push Not at hdeg_big
  let d : V → ℕ := fun v => (Finset.univ.filter (G.Adj v)).card
  let codeg : V × V → ℕ := fun z => (Finset.univ.filter fun w : V => G.Adj z.1 w ∧ G.Adj z.2 w).card
  let dirE : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun z => G.Adj z.1 z.2
  let Z : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun z => ¬ G.Adj z.1 z.2
  let edgeInter : V × V → ℕ := fun z =>
    ∑ x ∈ Finset.univ.filter (G.Adj z.1), ((Finset.univ.filter (G.Adj z.2)).filter (G.Adj x)).card
  have hsum_d : ∑ v : V, d v = 2 * E := (twice_edgeSet_ncard G).symm
  have hdirE_card : dirE.card = 2 * E := by
    rw [← hsum_d]
    dsimp only [dirE, d]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
  have hZ_card : Z.card = n ^ 2 - 2 * E := by
    have htot_pairs : dirE.card + Z.card = n ^ 2 := by
      have hd : Disjoint dirE Z := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : dirE ∪ Z = Finset.univ ×ˢ Finset.univ := by
        ext z; simp [dirE, Z, em]
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_product, Finset.card_univ, sq]
    omega
  have hcodeg_zero : ∀ z : V × V, G.Adj z.1 z.2 → codeg z = 0 := by
    intro z hadj
    refine Finset.card_eq_zero.mpr ?_
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    exact false_of_triangle_of_cliqueFree_three hcf hadj h1 h2
  have hsum_codeg : ∑ z ∈ Z, codeg z = ∑ w : V, d w ^ 2 := by
    have h1 : ∑ z ∈ Z, codeg z = ∑ z ∈ Finset.univ ×ˢ Finset.univ, codeg z := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
      have hadj : G.Adj z.1 z.2 := by
        by_contra h
        exact hz (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩)
      exact hcodeg_zero z hadj
    rw [h1, Finset.sum_product]
    have hsub : ∀ u v : V, codeg (u, v) = ∑ w : V, if G.Adj w u ∧ G.Adj w v then 1 else 0 := by
      intro u v
      dsimp only [codeg]; rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : G.Adj u w
      · by_cases h2 : G.Adj v w
        · simp [h1, h2, h1.symm, h2.symm]
        · have h2' : ¬ G.Adj w v := fun h => h2 h.symm
          simp [h2, h2']
      · have h1' : ¬ G.Adj w u := fun h => h1 h.symm
        simp [h1, h1']
    simp_rw [hsub]
    calc ∑ u : V, ∑ v : V, ∑ w : V, (if G.Adj w u ∧ G.Adj w v then (1 : ℕ) else 0)
        = ∑ u : V, ∑ w : V, ∑ v : V, (if G.Adj w u ∧ G.Adj w v then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w : V, ∑ u : V, ∑ v : V, (if G.Adj w u ∧ G.Adj w v then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ w : V, d w ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [sq]
          have hd1 : d w = ∑ u : V, if G.Adj w u then 1 else 0 := by
            dsimp only [d]; rw [Finset.card_filter]
          rw [hd1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by
            by_cases hwu : G.Adj w u
            · by_cases hwv : G.Adj w v
              · simp [hwu, hwv]
              · simp [hwu, hwv]
            · simp [hwu]
  have hsum_codeg_sq : ∑ z ∈ Z, codeg z ^ 2 = ∑ z ∈ dirE, edgeInter z := by
    have h1 : ∑ z ∈ Z, codeg z ^ 2 = ∑ z ∈ Finset.univ ×ˢ Finset.univ, codeg z ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
      have hadj : G.Adj z.1 z.2 := by
        by_contra h
        exact hz (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩)
      simp [hcodeg_zero z hadj]
    rw [h1, Finset.sum_product, ← sum_edge_inter_eq_sum_codeg_sq G]
    dsimp only [dirE, edgeInter]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_filter _ _
  have hcs1 := sq_sum_le_card_mul_sum_sq_nat Finset.univ d
  rw [hsum_d, Finset.card_univ] at hcs1
  have hcs2 := sq_sum_le_card_mul_sum_sq_nat Z codeg
  rw [hsum_codeg, hZ_card, hsum_codeg_sq] at hcs2
  have hdirE_ne : dirE.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z0, hz0_mem, hz0_max⟩ := Finset.exists_max_image dirE edgeInter hdirE_ne
  have hsum_le_max : ∑ z ∈ dirE, edgeInter z ≤ (2 * E) * edgeInter z0 := by
    calc ∑ z ∈ dirE, edgeInter z
        ≤ ∑ _z ∈ dirE, edgeInter z0 := Finset.sum_le_sum fun z hz => hz0_max z hz
      _ = dirE.card * edgeInter z0 := by simp
      _ = (2 * E) * edgeInter z0 := by rw [hdirE_card]
  have h8E3 : 8 * E ^ 3 ≤ n ^ 2 * (n ^ 2 - 2 * E) * edgeInter z0 := by
    have h4E2_le : 4 * E ^ 2 ≤ n * ∑ w : V, d w ^ 2 := by
      have hsq : 4 * E ^ 2 = (2 * E) ^ 2 := by ring
      rw [hsq]
      exact hcs1
    have h1 : (4 * E ^ 2) ^ 2 ≤ (n * ∑ w : V, d w ^ 2) ^ 2 := Nat.pow_le_pow_left h4E2_le 2
    have h2 : (n * ∑ w : V, d w ^ 2) ^ 2 = n ^ 2 * (∑ w : V, d w ^ 2) ^ 2 := by ring
    have h3 : n ^ 2 * (∑ w : V, d w ^ 2) ^ 2 ≤ n ^ 2 * ((n ^ 2 - 2 * E) * ((2 * E) * edgeInter z0)) :=
      Nat.mul_le_mul_left (n ^ 2) (le_trans hcs2 (Nat.mul_le_mul_left (n ^ 2 - 2 * E) hsum_le_max))
    have h4 : (2 * E) * (8 * E ^ 3) ≤ (2 * E) * (n ^ 2 * (n ^ 2 - 2 * E) * edgeInter z0) := by
      calc (2 * E) * (8 * E ^ 3) = (4 * E ^ 2) ^ 2 := by ring
        _ ≤ n ^ 2 * ((n ^ 2 - 2 * E) * ((2 * E) * edgeInter z0)) := le_trans h1 (h2 ▸ h3)
        _ = (2 * E) * (n ^ 2 * (n ^ 2 - 2 * E) * edgeInter z0) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by omega : 0 < 2 * E)
  have hz0_adj : G.Adj z0.1 z0.2 := (Finset.mem_filter.mp hz0_mem).2
  obtain ⟨S, hScard, hSle⟩ :=
    exists_half_four_mul_edges_le_edge_sub_codeg G hcf hz0_adj (hdeg_big z0.1) (hdeg_big z0.2)
  refine ⟨S, hScard, ?_⟩
  have hmul := Nat.mul_le_mul_left (n ^ 2 * (n ^ 2 - 2 * E)) hSle
  have hlhs : n ^ 2 * (n ^ 2 - 2 * E) * (4 * (G.induce (S : Set V)).edgeSet.ncard + edgeInter z0) =
      4 * n ^ 2 * (n ^ 2 - 2 * E) * (G.induce (S : Set V)).edgeSet.ncard +
        n ^ 2 * (n ^ 2 - 2 * E) * edgeInter z0 := by ring
  have hrhs : n ^ 2 * (n ^ 2 - 2 * E) * E = E * n ^ 2 * (n ^ 2 - 2 * E) := by ring
  dsimp only [edgeInter] at hlhs h8E3
  linarith

end Erdos128
