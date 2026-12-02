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
# Dean's conjecture on cycles of length divisible by `k`

*References:*
- [arxiv/2605.02731](https://arxiv.org/abs/2605.02731)
  **Existence of cycles of length divisible by 3 or 4**
  by *Ilkyoo Choi, Hojin Chu, Ringi Kim, Boram Park*, where this is Conjecture 1.1.
- [De88] Dean, N., Open problem, in Cycles and Rays. (1988).
- [DeLeSa93] Dean, N. and Lesniak, L. and Saito, A., Cycles of length 0 modulo 4 in graphs.
  Discrete Math. (1993), 133--139.
- [ChSa94] Chen, G. and Saito, A., Graphs with a cycle of length divisible by three.
  J. Combin. Theory Ser. B (1994), 277--292.
- [LuMaZh26] Luo, Yufan and Ma, Jie and Zhao, Ziyuan, Dean's conjecture and cycles modulo k.
  [arXiv:2601.13552](https://arxiv.org/abs/2601.13552) (2026).
-/

@[expose] public section

open SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def SimpleGraph.cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

namespace Arxiv.«2605.02731»

section DeanThreeHelpers

/-- A graph has a cycle whose length is divisible by 3. -/
private def HasDiv3Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m ∈ G.cycleLengths, 3 ∣ m

/-- The sum of edge weights of a walk in `ZMod 3`. -/
private def walkWeight {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ZMod 3)
    {u v : V} (p : G.Walk u v) : ZMod 3 :=
  (p.edges.map w).sum

/-- A weighted graph `(G, w)` contains a cycle whose edge-weight sum is `0` in `ZMod 3`. -/
private def HasZeroWeightCycle {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3) : Prop :=
  ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ walkWeight w c = 0

/-- A graph is 2-connected: at least 3 vertices and connected after deleting any single vertex. -/
private def IsTwoConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ∀ c : V, (G.induce ({c}ᶜ : Set V)).Connected

/-- A graph is 3-connected: at least 4 vertices and connected after deleting any two vertices. -/
private def IsThreeConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  4 ≤ Nat.card V ∧ ∀ u v : V, (G.induce ({u, v}ᶜ : Set V)).Connected

private lemma walkWeight_nil {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ZMod 3) (u : V) :
    walkWeight w (Walk.nil : G.Walk u u) = 0 := rfl

private lemma walkWeight_cons {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ZMod 3)
    {u v x : V} (h : G.Adj u v) (p : G.Walk v x) :
    walkWeight w (Walk.cons h p) = w s(u, v) + walkWeight w p := rfl

private lemma walkWeight_append {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ZMod 3)
    {u v x : V} (p : G.Walk u v) (q : G.Walk v x) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  simp [walkWeight, Walk.edges_append]

private lemma walkWeight_reverse {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ZMod 3)
    {u v : V} (p : G.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  simp [walkWeight, Walk.edges_reverse]

private lemma walkWeight_ones {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    walkWeight (fun _ => (1 : ZMod 3)) p = (p.length : ZMod 3) := by
  simp [walkWeight, Walk.length_edges]

private lemma hasDiv3Cycle_iff_hasZeroWeightCycle_ones {V : Type*} (G : SimpleGraph V) :
    HasDiv3Cycle G ↔ HasZeroWeightCycle G (fun _ => (1 : ZMod 3)) := by
  constructor
  · rintro ⟨m, ⟨a, c, hc, rfl⟩, hdiv⟩
    refine ⟨a, c, hc, ?_⟩
    rw [walkWeight_ones]
    exact (ZMod.natCast_eq_zero_iff c.length 3).mpr hdiv
  · rintro ⟨a, c, hc, hw⟩
    rw [walkWeight_ones] at hw
    exact ⟨c.length, ⟨a, c, hc, rfl⟩, (ZMod.natCast_eq_zero_iff c.length 3).mp hw⟩

/-- Mapping a cycle along an injective graph homomorphism preserves `IsCycle`. -/
private lemma isCycle_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    (c.map f).IsCycle := by
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_map]
    exact hc.1.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    exact hc.2.1 (by cases c <;> simp_all)
  · rw [Walk.support_map]
    cases hs : c.support with
    | nil => exact List.nodup_nil
    | cons x l =>
      rw [hs] at hc
      simpa using hc.2.2.map hf

/-- Adding edges preserves `HasDiv3Cycle`. -/
private lemma hasDiv3Cycle_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H)
    (h : HasDiv3Cycle G) : HasDiv3Cycle H := by
  rcases h with ⟨m, ⟨a, w, hw, rfl⟩, hdiv⟩
  exact ⟨w.length, ⟨a, w.map (Hom.ofLE hGH),
    isCycle_map_of_injective (Hom.ofLE hGH) Function.injective_id hw, by simp⟩, hdiv⟩

/-- Adding edges preserves `HasZeroWeightCycle` for the same weighting. -/
private lemma hasZeroWeightCycle_mono {V : Type*} {G H : SimpleGraph V} {w : Sym2 V → ZMod 3}
    (hGH : G ≤ H) (h : HasZeroWeightCycle G w) : HasZeroWeightCycle H w := by
  rcases h with ⟨a, c, hc, hw⟩
  refine ⟨a, c.map (Hom.ofLE hGH),
    isCycle_map_of_injective (Hom.ofLE hGH) Function.injective_id hc, ?_⟩
  simpa [walkWeight, Walk.edges_map, Hom.ofLE] using hw

/-- An induced subgraph inherits `HasDiv3Cycle` into the ambient graph. -/
private lemma hasDiv3Cycle_of_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    (h : HasDiv3Cycle (G.induce s)) : HasDiv3Cycle G := by
  rcases h with ⟨m, ⟨a, w, hw, rfl⟩, hdiv⟩
  let f : G.induce s ↪g G := Embedding.induce s
  exact ⟨w.length, ⟨f.toHom a, w.map f.toHom,
    isCycle_map_of_injective f.toHom f.injective hw, by simp⟩, hdiv⟩

/-- Closing a path of length at least 2 with an edge between its endpoints forms a cycle. -/
private lemma isCycle_cons_of_isPath_length_ge_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk v u) (hp : p.IsPath) (hlen : 2 ≤ p.length) (hadj : G.Adj u v) :
    (Walk.cons hadj p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, ?_⟩
  intro hmem
  rw [Sym2.eq_swap] at hmem
  have h1 := hp.eq_snd_of_mem_edges hmem
  cases p with
  | nil => simp at hlen
  | cons h₁ p₁ =>
    simp only [Walk.snd_cons] at h1
    subst h1
    cases p₁ with
    | nil => simp at hlen
    | cons h₂ p₂ =>
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.2.1 (Walk.end_mem_support p₂)

/-- Concatenating two internally disjoint `u`-`v` paths (total length ≥ 3) yields a cycle. -/
private lemma isCycle_append_reverse_of_internally_disjoint {V : Type*} {G : SimpleGraph V}
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ x, x ∈ p.support → x ∈ q.support → x = u ∨ x = v)
    (hge : 3 ≤ p.length + q.length) :
    (p.append q.reverse).IsCycle := by
  cases p with
  | nil =>
    have hq_nil : q.Nil := Walk.isPath_iff_nil.mp hq
    cases q with
    | nil => simp at hge
    | cons _ _ => simp at hq_nil
  | @cons _ w _ hadj p' =>
    have h_app_path : (p'.append q.reverse).IsPath := by
      rw [Walk.isPath_def]
      have hp_nd := hp.support_nodup
      have hq_nd := hq.reverse.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hp_nd
      rw [Walk.support_append, List.nodup_append]
      refine ⟨hp_nd.2, ?_, ?_⟩
      · cases hqr : q.reverse.support with
        | nil => simp
        | cons a l =>
          rw [hqr] at hq_nd
          exact (List.nodup_cons.mp hq_nd).2
      · intro x hx1 y hy1 hxy
        subst hxy
        have hxp : x ∈ (Walk.cons hadj p').support := List.mem_cons_of_mem _ hx1
        have hxq_rev : x ∈ q.reverse.support := List.mem_of_mem_tail hy1
        have hxq : x ∈ q.support := by simpa [Walk.support_reverse] using hxq_rev
        rcases hdisj x hxp hxq with rfl | rfl
        · exact hp_nd.1 hx1
        · have hcons := Walk.cons_tail_support q.reverse
          rw [← hcons] at hq_nd
          exact (List.nodup_cons.mp hq_nd).1 hy1
    have hlen : 2 ≤ (p'.append q.reverse).length := by
      simp only [Walk.length_append, Walk.length_reverse]
      simp only [Walk.length_cons] at hge
      omega
    simpa [Walk.cons_append] using isCycle_cons_of_isPath_length_ge_two
      (p'.append q.reverse) h_app_path hlen hadj

/-- A triangle in a weighted graph with no zero-weight cycle has non-zero weight sum. -/
private lemma triangle_weight_ne_zero {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    (hno : ¬ HasZeroWeightCycle G w) {u v x : V}
    (huv : G.Adj u v) (hvx : G.Adj v x) (hxu : G.Adj x u) :
    w s(u, v) + w s(v, x) + w s(x, u) ≠ 0 := by
  intro hsum
  apply hno
  let p : G.Walk v u := Walk.cons hvx (Walk.cons hxu Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hvx.ne, hxu.ne, huv.ne.symm]
  refine ⟨u, Walk.cons huv p, isCycle_cons_of_isPath_length_ge_two p hp (by simp [p]) huv, ?_⟩
  simpa [p, walkWeight_cons, walkWeight_nil, add_assoc] using hsum

/-- A 4-cycle in a weighted graph with no zero-weight cycle has non-zero weight sum. -/
private lemma four_cycle_weight_ne_zero {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    (hno : ¬ HasZeroWeightCycle G w) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    w s(a, b) + w s(b, c) + w s(c, d) + w s(d, a) ≠ 0 := by
  intro hsum
  apply hno
  let p : G.Walk b a := Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hbc.ne, hcd.ne, hda.ne, hab.ne.symm, hac.symm, hbd]
  refine ⟨a, Walk.cons hab p, isCycle_cons_of_isPath_length_ge_two p hp (by simp [p]) hab, ?_⟩
  simpa [p, walkWeight_cons, walkWeight_nil, add_assoc] using hsum

/-- End-block induction step: any finite graph on at least 3 vertices with at most one vertex of
degree < 3 inherits a cycle of length divisible by 3 from the 2-connected case. -/
private lemma end_block_aux
    (h2c : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsTwoConnected H → (∃ r : W, ∀ v : W, v ≠ r → 3 ≤ H.degree v) → HasDiv3Cycle H) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ Fintype.card V →
      (∃ r : V, ∀ v : V, v ≠ r → 3 ≤ G.degree v) → HasDiv3Cycle G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard h3 ⟨r, hdeg⟩
    by_cases hG2c : IsTwoConnected G
    · exact h2c V G hG2c ⟨r, hdeg⟩
    · have hnat3 : 3 ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using h3
      have hex : ∃ c : V, ¬ (G.induce ({c}ᶜ : Set V)).Connected := by
        unfold IsTwoConnected at hG2c
        push Not at hG2c
        exact hG2c hnat3
      rcases hex with ⟨c, hnotconn⟩
      have hne_c : Nonempty ({c}ᶜ : Set V) := by
        by_contra hemp
        have hcard_le : Fintype.card V ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hgt
          by_cases hac : a = c
          · exact hemp ⟨⟨b, by simpa [hac] using hab.symm⟩⟩
          · exact hemp ⟨⟨a, hac⟩⟩
        omega
      let Gc := G.induce ({c}ᶜ : Set V)
      have hnotpre : ¬ Gc.Preconnected := fun hpre => hnotconn ⟨hpre⟩
      unfold SimpleGraph.Preconnected at hnotpre
      push Not at hnotpre
      rcases hnotpre with ⟨a, b, hnab⟩
      let S1 : Set V := {x : V | ∃ hx : x ∈ ({c}ᶜ : Set V), Gc.Reachable a ⟨x, hx⟩}
      let S2 : Set V := {x : V | ∃ hx : x ∈ ({c}ᶜ : Set V), ¬ Gc.Reachable a ⟨x, hx⟩}
      have haS1 : a.1 ∈ S1 := ⟨a.2, SimpleGraph.Reachable.refl a⟩
      have hbS2 : b.1 ∈ S2 := ⟨b.2, hnab⟩
      have hpick : ∃ S : Set V, S.Nonempty ∧ c ∉ S ∧ r ∉ S ∧
          (∃ z : V, z ∉ S ∪ {c}) ∧ (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∪ {c}) := by
        by_cases hrS1 : r ∈ S1
        · refine ⟨S2, ⟨b.1, hbS2⟩, fun ⟨hc, _⟩ => hc rfl, ?_, ⟨a.1, ?_⟩, ?_⟩
          · rintro ⟨hr2, hnr⟩
            rcases hrS1 with ⟨hr1, hrr⟩
            exact hnr hrr
          · rintro (⟨ha2, hna⟩ | hac)
            · exact hna (SimpleGraph.Reachable.refl a)
            · exact a.2 hac
          · intro x ⟨hx, hnx⟩ y hxy
            by_cases hyc : y = c
            · exact Or.inr hyc
            · left
              refine ⟨hyc, fun hry => hnx ?_⟩
              exact hry.trans (SimpleGraph.Adj.reachable (show Gc.Adj ⟨y, hyc⟩ ⟨x, hx⟩ from hxy.symm))
        · refine ⟨S1, ⟨a.1, haS1⟩, fun ⟨hc, _⟩ => hc rfl, hrS1, ⟨b.1, ?_⟩, ?_⟩
          · rintro (⟨hb1, hrb⟩ | hbc)
            · exact hnab hrb
            · exact b.2 hbc
          · intro x ⟨hx, hrx⟩ y hxy
            by_cases hyc : y = c
            · exact Or.inr hyc
            · left
              refine ⟨hyc, hrx.trans ?_⟩
              exact SimpleGraph.Adj.reachable (show Gc.Adj ⟨x, hx⟩ ⟨y, hyc⟩ from hxy)
      rcases hpick with ⟨S, ⟨x₀, hx₀S⟩, hcS, hrS, ⟨z, hz⟩, hnb⟩
      classical
      let T : Set V := S ∪ {c}
      have hcard_lt : Fintype.card T < Fintype.card V := by
        have hlt : (Set.toFinset T).card < (Finset.univ : Finset V).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, ?_⟩
          intro heq
          have hz_in : z ∈ Set.toFinset T := by
            rw [heq]; exact Finset.mem_univ z
          exact hz (Set.mem_toFinset.mp hz_in)
        simpa [Fintype.card_coe] using hlt
      have hdegH : ∀ v : T, v ≠ ⟨c, Or.inr rfl⟩ → 3 ≤ (G.induce T).degree v := by
        intro v hvc
        have hvS : v.1 ∈ S := by
          rcases v.2 with h1 | h2
          · exact h1
          · exfalso; exact hvc (Subtype.ext h2)
        have hvr : v.1 ≠ r := fun heq => hrS (heq ▸ hvS)
        have hcard_eq : ((G.induce T).neighborFinset v).card = (G.neighborFinset v.1).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy ⊢
            exact hy
          · intro y₁ _ y₂ _ heq
            exact Subtype.ext heq
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy
            refine ⟨⟨y, hnb v.1 hvS y hy⟩, ?_, rfl⟩
            rw [SimpleGraph.mem_neighborFinset]
            exact hy
        change 3 ≤ ((G.induce T).neighborFinset v).card
        rw [hcard_eq]
        exact hdeg v.1 hvr
      have hx₀_deg : 3 ≤ (G.induce T).degree ⟨x₀, Or.inl hx₀S⟩ := by
        apply hdegH
        intro heq
        have h : x₀ = c := Subtype.ext_iff.mp heq
        exact hcS (h ▸ hx₀S)
      have h3T : 3 ≤ Fintype.card T := by
        have hlt := (G.induce T).degree_lt_card_verts ⟨x₀, Or.inl hx₀S⟩
        omega
      have hHdiv : HasDiv3Cycle (G.induce T) :=
        ih (Fintype.card T) (hcard ▸ hcard_lt) T (G.induce T) rfl h3T ⟨⟨c, Or.inr rfl⟩, hdegH⟩
      exact hasDiv3Cycle_of_induce hHdiv

/-- End-block reduction: if every finite 2-connected graph with at most one vertex of degree < 3
has a cycle of length divisible by 3, then every finite graph with `3 ≤ G.minDegree` has one. -/
private lemma end_block_reduction
    (h2c : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsTwoConnected H → (∃ r : W, ∀ v : W, v ≠ r → 3 ≤ H.degree v) → HasDiv3Cycle H)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 3 ≤ G.minDegree) : HasDiv3Cycle G := by
  have hne : Nonempty V := by
    by_contra hemp
    have : Subsingleton V := ⟨fun a _ => False.elim (hemp ⟨a⟩)⟩
    have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
    omega
  obtain ⟨v₀⟩ := hne
  have hv₀ : 3 ≤ G.degree v₀ := le_trans hG (G.minDegree_le_degree v₀)
  have h3 : 3 ≤ Fintype.card V := by
    have hlt := G.degree_lt_card_verts v₀
    omega
  exact end_block_aux h2c (Fintype.card V) V G rfl h3
    ⟨v₀, fun v _ => le_trans hG (G.minDegree_le_degree v)⟩

/-- Any `{1, 2}`-weighting of `K₄` has a zero-mod-3 cycle. -/
private lemma k4_weighted_has_zero_cycle
    {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3) (hcard : Fintype.card V = 4)
    (hdeg : ∀ v : V, 3 ≤ K.degree v) (hw : ∀ u v : V, K.Adj u v → w s(u, v) ≠ 0) :
    HasZeroWeightCycle K w := by
  by_contra hno
  have hadj : ∀ u v : V, u ≠ v → K.Adj u v := by
    intro u v huv
    have hsub : K.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨((K.mem_neighborFinset u x).mp hx).ne.symm, Finset.mem_univ x⟩
    have hcard_eq : (K.neighborFinset u).card = (Finset.univ.erase u).card := by
      have h1 : 3 ≤ (K.neighborFinset u).card := hdeg u
      have h2 : (Finset.univ.erase u).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      exact le_antisymm (Finset.card_le_card hsub) (by omega)
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hv : v ∈ K.neighborFinset u := by
      rw [heq, Finset.mem_erase]
      exact ⟨huv.symm, Finset.mem_univ v⟩
    exact (K.mem_neighborFinset u v).mp hv
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let a := e.symm 0
  let b := e.symm 1
  let c := e.symm 2
  let d := e.symm 3
  have hab : a ≠ b := fun h => absurd (e.symm.injective h) (by decide)
  have hac : a ≠ c := fun h => absurd (e.symm.injective h) (by decide)
  have had : a ≠ d := fun h => absurd (e.symm.injective h) (by decide)
  have hbc : b ≠ c := fun h => absurd (e.symm.injective h) (by decide)
  have hbd : b ≠ d := fun h => absurd (e.symm.injective h) (by decide)
  have hcd : c ≠ d := fun h => absurd (e.symm.injective h) (by decide)
  have h1 := hw a b (hadj a b hab)
  have h2 := hw b c (hadj b c hbc)
  have h3 := hw c a (hadj c a hac.symm)
  have h4 := hw d a (hadj d a had.symm)
  have h5 := hw d b (hadj d b hbd.symm)
  have h6 := hw d c (hadj d c hcd.symm)
  have t1 := triangle_weight_ne_zero hno (hadj a b hab) (hadj b c hbc) (hadj c a hac.symm)
  have t2 := triangle_weight_ne_zero hno (hadj a b hab) (hadj b d hbd) (hadj d a had.symm)
  have t3 := triangle_weight_ne_zero hno (hadj b c hbc) (hadj c d hcd) (hadj d b hbd.symm)
  have t4 := triangle_weight_ne_zero hno (hadj c a hac.symm) (hadj a d had) (hadj d c hcd.symm)
  have q1 := four_cycle_weight_ne_zero hno (hadj a b hab) (hadj b c hbc) (hadj c d hcd)
    (hadj d a had.symm) hac hbd
  have q2 := four_cycle_weight_ne_zero hno (hadj a b hab) (hadj b d hbd) (hadj d c hcd.symm)
    (hadj c a hac.symm) had hbc
  have q3 := four_cycle_weight_ne_zero hno (hadj a c hac) (hadj c b hbc.symm) (hadj b d hbd)
    (hadj d a had.symm) hab hcd
  rw [Sym2.eq_swap (a := b) (b := d)] at t2 q2 q3
  rw [Sym2.eq_swap (a := c) (b := d)] at t3 q1
  rw [Sym2.eq_swap (a := a) (b := d)] at t4
  rw [Sym2.eq_swap (a := a) (b := c)] at q3
  rw [Sym2.eq_swap (a := c) (b := b)] at q3
  have hdec : ∀ (x1 x2 x3 y1 y2 y3 : ZMod 3),
      x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 → y1 ≠ 0 → y2 ≠ 0 → y3 ≠ 0 →
      x1 + x2 + x3 ≠ 0 → x1 + y2 + y1 ≠ 0 → x2 + y3 + y2 ≠ 0 → x3 + y1 + y3 ≠ 0 →
      x1 + x2 + y3 + y1 ≠ 0 → x1 + y2 + y3 + x3 ≠ 0 → x3 + x2 + y2 + y1 ≠ 0 → False := by
    decide
  exact hdec (w s(a, b)) (w s(b, c)) (w s(c, a)) (w s(d, a)) (w s(d, b)) (w s(d, c))
    h1 h2 h3 h4 h5 h6 t1 t2 t3 t4 q1 q2 q3

/-- Deleting an edge from a 3-connected graph on ≥ 5 vertices preserves 2-connectedness. -/
private lemma isTwoConnected_deleteEdge_of_isThreeConnected
    {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    (h3c : IsThreeConnected K) (h5 : 5 ≤ Fintype.card V) {x y : V} :
    IsTwoConnected (K.deleteEdges {s(x, y)}) := by
  refine ⟨by have := h3c.1; omega, ?_⟩
  intro c
  let K' := K.deleteEdges {s(x, y)}
  have hne : Nonempty ({c}ᶜ : Set V) := by
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    by_cases huc : u = c
    · exact ⟨⟨v, by simpa [huc] using huv.symm⟩⟩
    · exact ⟨⟨u, huc⟩⟩
  refine ⟨?_⟩
  intro a b
  have hconn_c : (K.induce ({c}ᶜ : Set V)).Connected := by
    have hcc : ({c, c}ᶜ : Set V) = ({c}ᶜ : Set V) := by ext z; simp
    rw [← hcc]
    exact h3c.2 c c
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨p⟩ := hconn_c.preconnected a b
    refine ⟨p.map ⟨id, ?_⟩⟩
    intro u v huv
    change K'.Adj u.1 v.1
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huv, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · change K.Adj u.1 v.1 at huv; rw [h1, h2] at huv; exact K.loopless.irrefl x huv
    · change K.Adj u.1 v.1 at huv; rw [h1, h2] at huv; exact K.loopless.irrefl x huv
  · by_cases hcxy : c = x ∨ c = y
    · obtain ⟨p⟩ := hconn_c.preconnected a b
      refine ⟨p.map ⟨id, ?_⟩⟩
      intro u v huv
      change K'.Adj u.1 v.1
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨huv, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rcases hcxy with rfl | rfl
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact u.2 h1
        · exact v.2 h2
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact v.2 h2
        · exact u.2 h1
    · push Not at hcxy
      have hcx : c ≠ x := hcxy.1
      have hcy : c ≠ y := hcxy.2
      have hreach_avoid : ∀ (u v : ({c}ᶜ : Set V)), u.1 ≠ x → v.1 ≠ x →
          (K'.induce ({c}ᶜ : Set V)).Reachable u v := by
        intro u v hux hvx
        have hu' : u.1 ∈ ({c, x}ᶜ : Set V) := by
          rintro (h | h)
          · exact u.2 h
          · exact hux h
        have hv' : v.1 ∈ ({c, x}ᶜ : Set V) := by
          rintro (h | h)
          · exact v.2 h
          · exact hvx h
        obtain ⟨p⟩ := (h3c.2 c x).preconnected ⟨u.1, hu'⟩ ⟨v.1, hv'⟩
        let f : K.induce ({c, x}ᶜ : Set V) →g K'.induce ({c}ᶜ : Set V) :=
          ⟨fun t => ⟨t.1, fun ht => t.2 (Or.inl ht)⟩, by
            intro r s hrs
            change K'.Adj r.1 s.1
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hrs, ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact r.2 (Or.inr h1)
            · exact s.2 (Or.inr h2)⟩
        exact ⟨p.map f⟩
      have hreach_avoid_y : ∀ (u v : ({c}ᶜ : Set V)), u.1 ≠ y → v.1 ≠ y →
          (K'.induce ({c}ᶜ : Set V)).Reachable u v := by
        intro u v huy hvy
        have hu' : u.1 ∈ ({c, y}ᶜ : Set V) := by
          rintro (h | h)
          · exact u.2 h
          · exact huy h
        have hv' : v.1 ∈ ({c, y}ᶜ : Set V) := by
          rintro (h | h)
          · exact v.2 h
          · exact hvy h
        obtain ⟨p⟩ := (h3c.2 c y).preconnected ⟨u.1, hu'⟩ ⟨v.1, hv'⟩
        let f : K.induce ({c, y}ᶜ : Set V) →g K'.induce ({c}ᶜ : Set V) :=
          ⟨fun t => ⟨t.1, fun ht => t.2 (Or.inl ht)⟩, by
            intro r s hrs
            change K'.Adj r.1 s.1
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hrs, ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact s.2 (Or.inr h2)
            · exact r.2 (Or.inr h1)⟩
        exact ⟨p.map f⟩
      have hex_w : ∃ w : V, w ≠ c ∧ w ≠ x ∧ w ≠ y := by
        have hcard_sub : ({c, x, y} : Finset V).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (by
            have := Finset.card_insert_le x ({y} : Finset V)
            simp at this ⊢; omega)
        have hlt : ({c, x, y} : Finset V).card < (Finset.univ : Finset V).card := by
          rw [Finset.card_univ]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
      rcases hex_w with ⟨w, hwc, hwx, hwy⟩
      let w' : ({c}ᶜ : Set V) := ⟨w, hwc⟩
      have ha_w : (K'.induce ({c}ᶜ : Set V)).Reachable a w' := by
        by_cases hax : a.1 = x
        · exact hreach_avoid_y a w' (by simpa [hax] using hxy) hwy
        · exact hreach_avoid a w' hax hwx
      have hb_w : (K'.induce ({c}ᶜ : Set V)).Reachable b w' := by
        by_cases hbx : b.1 = x
        · exact hreach_avoid_y b w' (by simpa [hbx] using hxy) hwy
        · exact hreach_avoid b w' hbx hwx
      exact ha_w.trans hb_w.symm

/-- Given a walk from `a` to `b` and a predicate `P` holding at `b`, extract a simple prefix path
stopping at the first vertex satisfying `P`. -/
private lemma takeUntil_first_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : V → Prop) [DecidablePred P]
    {a b : V} (p : G.Walk a b) (hb : P b) :
    ∃ (w : V) (q : G.Walk a w), P w ∧ q.IsPath ∧
      (∀ x ∈ q.support, x ∈ p.support) ∧ (∀ x ∈ q.support, x ≠ w → ¬ P x) := by
  induction p with
  | @nil u =>
    exact ⟨u, Walk.nil, hb, Walk.IsPath.nil, fun _ hx => hx, fun x hx hne => by
      simp at hx; exact False.elim (hne hx)⟩
  | @cons u v z hadj p' ih =>
    by_cases hu : P u
    · exact ⟨u, Walk.nil, hu, Walk.IsPath.nil,
        fun x hx => by simp at hx; subst hx; exact Walk.start_mem_support _,
        fun x hx hne => by simp at hx; exact False.elim (hne hx)⟩
    · obtain ⟨w, q, hw, hqp, hsub, hfirst⟩ := ih hb
      by_cases huq : u ∈ q.support
      · have hq'p : (q.dropUntil u huq).IsPath :=
          Walk.isPath_of_isSubwalk (Walk.isSubwalk_dropUntil q huq) hqp
        refine ⟨w, q.dropUntil u huq, hw, hq'p,
          fun x hx => List.mem_cons_of_mem u (hsub x (Walk.support_dropUntil_subset_support q huq hx)),
          fun x hx hne => hfirst x (Walk.support_dropUntil_subset_support q huq hx) hne⟩
      · refine ⟨w, Walk.cons hadj q, hw, ?_, ?_, ?_⟩
        · exact (Walk.cons_isPath_iff hadj q).mpr ⟨hqp, huq⟩
        · intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (hsub x hx)
        · intro x hx hne
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact hfirst x hx hne

/-- Any walk from inside `S` to outside `S` crosses an edge exiting `S`. -/
private lemma exists_edge_exiting_set {V : Type*} {G : SimpleGraph V} (S : Set V)
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons u v z hadj p' ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, hxS, y, hyS, hxy, hxp, hyp⟩ := ih hv hb
      exact ⟨x, hxS, y, hyS, hxy, List.mem_cons_of_mem u hxp, List.mem_cons_of_mem u hyp⟩
    · exact ⟨u, ha, v, hv, hadj, List.mem_cons_self,
        List.mem_cons_of_mem u (Walk.start_mem_support p')⟩

/-- A `u`-`v` path of length at least 2 whose internal vertices all lie in `C`. -/
private def IsInternalPath {V : Type*} (K : SimpleGraph V) (C : Set V) (u v : V)
    (p : K.Walk u v) : Prop :=
  p.IsPath ∧ 2 ≤ p.length ∧ ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∈ C

/-- Reversing an internal `u`-`v` path in `C` yields an internal `v`-`u` path in `C`. -/
private lemma isInternalPath_reverse {V : Type*} {K : SimpleGraph V} {C : Set V} {u v : V}
    {p : K.Walk u v} (hp : IsInternalPath K C u v p) :
    IsInternalPath K C v u p.reverse := by
  refine ⟨hp.1.reverse, by simpa using hp.2.1, ?_⟩
  intro x hx hxv hxu
  exact hp.2.2 x (by simpa [Walk.support_reverse] using hx) hxu hxv

/-- A connected set `C ⊆ {u, v}ᶜ` adjacent to both `u` and `v` admits an internal `u`-`v` path. -/
private lemma exists_internalPath_of_component {V : Type*} {K : SimpleGraph V} {C : Set V}
    {u v : V} (huv : u ≠ v) (huC : u ∉ C) (hvC : v ∉ C)
    (hconn : (K.induce C).Connected) {a b : V} (haC : a ∈ C) (hbC : b ∈ C)
    (hua : K.Adj u a) (hbv : K.Adj b v) :
    ∃ p : K.Walk u v, IsInternalPath K C u v p := by
  obtain ⟨q, hqp⟩ := hconn.preconnected.exists_isPath ⟨a, haC⟩ ⟨b, hbC⟩
  let f : K.induce C ↪g K := Embedding.induce C
  have hqK_path0 : (q.map f.toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hqp.support_nodup.map f.injective
  have hqK_in0 : ∀ x ∈ (q.map f.toHom).support, x ∈ C := by
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.2
  let qK : K.Walk a b := q.map f.toHom
  have hqK_path : qK.IsPath := hqK_path0
  have hqK_in : ∀ x ∈ qK.support, x ∈ C := hqK_in0
  have hv_not : v ∉ qK.support := fun h => hvC (hqK_in v h)
  have hu_not : u ∉ (qK.concat hbv).support := by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact huC (hqK_in u h)
    · exact huv h
  let p : K.Walk u v := Walk.cons hua (qK.concat hbv)
  refine ⟨p, ?_, ?_, ?_⟩
  · exact (Walk.cons_isPath_iff hua (qK.concat hbv)).mpr ⟨hqK_path.concat hv_not hbv, hu_not⟩
  · simp [p, Walk.length_concat]
  · intro x hx hxu hxv
    simp only [p, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact False.elim (hxu rfl)
    · exact hqK_in x hx
    · exact False.elim (hxv rfl)

/-- The reachable component of a vertex induces a connected subgraph. -/
private lemma connected_reachable_component {V : Type*} (G : SimpleGraph V) (y₀ : V) :
    (G.induce {x : V | G.Reachable y₀ x}).Connected := by
  let D : Set V := {x : V | G.Reachable y₀ x}
  have hy₀ : y₀ ∈ D := SimpleGraph.Reachable.refl y₀
  have hstep : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ D) (hb : b ∈ D),
      (G.induce D).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ _; exact SimpleGraph.Reachable.refl _
    | @cons u v z hadj q' ih =>
      intro hu hz
      have hv : v ∈ D := hu.trans (SimpleGraph.Adj.reachable hadj)
      exact (SimpleGraph.Adj.reachable (show (G.induce D).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)).trans
        (ih hv hz)
  have : Nonempty D := ⟨⟨y₀, hy₀⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨qa⟩ := a.2
  obtain ⟨qb⟩ := b.2
  exact (hstep qa hy₀ a.2).symm.trans (hstep qb hy₀ b.2)

/-- Transfer a walk along a predicate showing every edge in the walk also belongs to `H`. -/
private def transferWalk {V : Type*} {G H : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x y : V, s(x, y) ∈ p.edges → H.Adj x y) : H.Walk u v :=
  match p with
  | .nil => .nil
  | .cons h q =>
    .cons (hp _ _ (by simp)) (transferWalk q (fun x y hxy => hp x y (by simp [hxy])))

private lemma transferWalk_support {V : Type*} {G H : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x y : V, s(x, y) ∈ p.edges → H.Adj x y) :
    (transferWalk p hp).support = p.support := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [transferWalk, ih]

private lemma transferWalk_edges {V : Type*} {G H : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x y : V, s(x, y) ∈ p.edges → H.Adj x y) :
    (transferWalk p hp).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [transferWalk, ih]

private lemma transferWalk_length {V : Type*} {G H : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x y : V, s(x, y) ∈ p.edges → H.Adj x y) :
    (transferWalk p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [transferWalk, ih]

private lemma transferWalk_isPath {V : Type*} {G H : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x y : V, s(x, y) ∈ p.edges → H.Adj x y) (hpath : p.IsPath) :
    (transferWalk p hp).IsPath := by
  rw [Walk.isPath_def, transferWalk_support]
  exact hpath.support_nodup

private lemma transferWalk_isCycle {V : Type*} {G H : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : ∀ x y : V, s(x, y) ∈ c.edges → H.Adj x y) (hcyc : c.IsCycle) :
    (transferWalk c hc).IsCycle := by
  rw [Walk.isCycle_def] at hcyc ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, transferWalk_edges]
    exact hcyc.1.edges_nodup
  · intro hnil
    exact hcyc.2.1 (by cases c <;> simp_all [transferWalk])
  · rw [transferWalk_support]
    exact hcyc.2.2

/-- Extracting the complementary `b`-`a` path from a cycle containing edge `s(a, b)`. -/
private lemma extract_path_of_mem_edges_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {v₀ a b : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hmem : s(a, b) ∈ c.edges) :
    ∃ p : G.Walk b a, p.IsPath ∧ 2 ≤ p.length ∧ s(a, b) ∉ p.edges ∧
      walkWeight w c = w s(a, b) + walkWeight w p ∧
      (s(a, b) :: p.edges).Perm c.edges := by
  have ha : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c hmem
  let c1 : G.Walk a a := c.rotate a ha
  have hc1 : c1.IsCycle := hc.rotate ha
  have hperm1 : c1.edges.Perm c.edges := (c.rotate_edges a ha).perm
  have hw1 : walkWeight w c1 = walkWeight w c := (hperm1.map w).sum_eq
  have hmem1 : s(a, b) ∈ c1.edges := hperm1.mem_iff.mpr hmem
  cases hc1_eq : c1 with
  | nil => exact False.elim (hc1.ne_nil hc1_eq)
  | @cons _ x _ hadj p =>
    rw [hc1_eq] at hc1 hw1 hmem1 hperm1
    have hp_path : p.IsPath := (Walk.cons_isCycle_iff p hadj).mp hc1 |>.1
    have hnotmem : s(a, x) ∉ p.edges := (Walk.cons_isCycle_iff p hadj).mp hc1 |>.2
    have hlen_p : 2 ≤ p.length := by
      have h3 := hc1.three_le_length
      simp only [Walk.length_cons] at h3
      omega
    by_cases hxb : x = b
    · subst hxb
      exact ⟨p, hp_path, hlen_p, hnotmem, by simpa [walkWeight_cons] using hw1.symm, hperm1⟩
    · have hmem_p : s(a, b) ∈ p.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at hmem1
        rcases hmem1 with heq | hrest
        · exfalso
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hxb h2.symm
          · exact hadj.ne h1
        · exact hrest
      let c2 : G.Walk a a := (Walk.cons hadj p).reverse
      have hc2 : c2.IsCycle := hc1.reverse
      have hperm2 : c2.edges.Perm c.edges := by
        have hr : c2.edges.Perm (Walk.cons hadj p).edges := by
          dsimp [c2]
          rw [Walk.edges_reverse]
          exact List.reverse_perm _
        exact hr.trans hperm1
      have hw2 : walkWeight w c2 = walkWeight w c := by
        rw [← hw1]; exact walkWeight_reverse w _
      have hmem_pr : s(a, b) ∈ p.reverse.edges := by simpa [Walk.edges_reverse] using hmem_p
      have hb_snd : b = p.reverse.snd := hp_path.reverse.eq_snd_of_mem_edges hmem_pr
      cases hpr_eq : p.reverse with
      | nil => simp [hpr_eq] at hmem_pr
      | @cons _ y _ hadj_r q =>
        rw [hpr_eq] at hb_snd
        simp only [Walk.snd_cons] at hb_snd
        subst hb_snd
        have hc2_eq : c2 = Walk.cons hadj_r (q.append (Walk.cons hadj.symm Walk.nil)) := by
          dsimp [c2]
          rw [Walk.reverse_cons, hpr_eq, Walk.cons_append]
        rw [hc2_eq] at hc2 hw2 hperm2
        have hq_path := (Walk.cons_isCycle_iff _ hadj_r).mp hc2
        have hlen_q : 2 ≤ (q.append (Walk.cons hadj.symm Walk.nil)).length := by
          have h3 := hc2.three_le_length
          simp only [Walk.length_cons] at h3
          omega
        exact ⟨q.append (Walk.cons hadj.symm Walk.nil), hq_path.1, hlen_q, hq_path.2,
          by simpa [walkWeight_cons] using hw2.symm, hperm2⟩

/-- Key 2-cut lemma: in a vertex-minimal weighted counterexample `(K, w)`, no proper component
`C` separated by `{u, v}` can have all internal `u`-`v` paths of the same weight in `ZMod 3`. -/
private lemma no_const_mod3_component
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3)
    (ihV : ∀ (W : Type) [Fintype W] [DecidableEq W] (M : SimpleGraph W) [DecidableRel M.Adj]
      (wM : Sym2 W → ZMod 3), Fintype.card W < Fintype.card V → IsTwoConnected M →
      (∀ x : W, 3 ≤ M.degree x) → (∀ x y : W, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (h2c : IsTwoConnected K) (hdeg : ∀ v : V, 3 ≤ K.degree v)
    (hw : ∀ x y : V, K.Adj x y → w s(x, y) ≠ 0) (hno : ¬ HasZeroWeightCycle K w) :
    ∀ (k : ℕ) (u v : V) (C : Set V),
      Nat.card C = k → u ≠ v → C.Nonempty → u ∉ C → v ∉ C →
      (K.induce C).Connected → (∀ x ∈ C, ∀ y, K.Adj x y → y ∈ C ∪ {u, v}) →
      (∃ z : V, z ∉ C ∪ {u, v}) →
      ∃ p₁ p₂ : K.Walk u v, IsInternalPath K C u v p₁ ∧ IsInternalPath K C u v p₂ ∧
        walkWeight w p₁ ≠ walkWeight w p₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    classical
    intro u v C hcard huv ⟨x₀, hx₀C⟩ huC hvC hCconn hCnb ⟨z, hz⟩
    have hcard_fin : (Set.toFinset C).card = k := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hcard
    by_contra hconst
    push Not at hconst
    -- First show `C` has at least one neighbor of `u` and at least one neighbor of `v`.
    have hex_u : ∃ a ∈ C, K.Adj u a := by
      have hx₀_nev : x₀ ≠ v := fun h => hvC (h ▸ hx₀C)
      have hz_nev : z ≠ v := fun h => hz (Or.inr (Or.inr h))
      obtain ⟨p⟩ := (h2c.2 v).preconnected ⟨x₀, hx₀_nev⟩ ⟨z, hz_nev⟩
      obtain ⟨x, hxC, y, hyC, hxy, _, _⟩ :=
        exists_edge_exiting_set {t : ({v}ᶜ : Set V) | t.1 ∈ C} p hx₀C (fun h => hz (Or.inl h))
      have hy_in := hCnb x.1 hxC y.1 hxy
      rcases hy_in with hy1 | rfl | hy2
      · exact False.elim (hyC hy1)
      · exact ⟨x.1, hxC, hxy.symm⟩
      · exact False.elim (y.2 hy2)
    have hex_v : ∃ b ∈ C, K.Adj v b := by
      have hx₀_neu : x₀ ≠ u := fun h => huC (h ▸ hx₀C)
      have hz_neu : z ≠ u := fun h => hz (Or.inr (Or.inl h))
      obtain ⟨p⟩ := (h2c.2 u).preconnected ⟨x₀, hx₀_neu⟩ ⟨z, hz_neu⟩
      obtain ⟨x, hxC, y, hyC, hxy, _, _⟩ :=
        exists_edge_exiting_set {t : ({u}ᶜ : Set V) | t.1 ∈ C} p hx₀C (fun h => hz (Or.inl h))
      have hy_in := hCnb x.1 hxC y.1 hxy
      rcases hy_in with hy1 | hy2 | rfl
      · exact False.elim (hyC hy1)
      · exact False.elim (y.2 hy2)
      · exact ⟨x.1, hxC, hxy.symm⟩
    rcases hex_u with ⟨a₀, ha₀C, hua₀⟩
    rcases hex_v with ⟨b₀, hb₀C, hvb₀⟩
    obtain ⟨p₀, hp₀⟩ := exists_internalPath_of_component huv huC hvC hCconn ha₀C hb₀C hua₀ hvb₀.symm
    let r : ZMod 3 := walkWeight w p₀
    have hall_r : ∀ p : K.Walk u v, IsInternalPath K C u v p → walkWeight w p = r :=
      fun p hp => hconst p p₀ hp hp₀
    -- `C` has size ≥ 2 because `deg_K(x₀) ≥ 3` and `N_K(x₀) ⊆ (C \ {x₀}) ∪ {u, v}`.
    have hC_ge2 : 2 ≤ (Set.toFinset C).card := by
      have hsub : K.neighborFinset x₀ ⊆ (Set.toFinset C).erase x₀ ∪ {u, v} := by
        intro y hy
        have hadj := (K.mem_neighborFinset x₀ y).mp hy
        have hne : y ≠ x₀ := hadj.ne.symm
        rcases hCnb x₀ hx₀C y hadj with h1 | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Set.mem_toFinset.mpr h1⟩)
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_right _ (by simp)
      have h3 : 3 ≤ (K.neighborFinset x₀).card := hdeg x₀
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2uv : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      have her : ((Set.toFinset C).erase x₀).card = (Set.toFinset C).card - 1 :=
        Finset.card_erase_of_mem (Set.mem_toFinset.mpr hx₀C)
      omega
    -- Check neighbor counts of `u` and `v` in `C`.
    let Nu := (K.neighborFinset u).filter (· ∈ C)
    let Nv := (K.neighborFinset v).filter (· ∈ C)
    have hNu_pos : 1 ≤ Nu.card := Finset.card_pos.mpr
      ⟨a₀, Finset.mem_filter.mpr ⟨(K.mem_neighborFinset u a₀).mpr hua₀, ha₀C⟩⟩
    have hNv_pos : 1 ≤ Nv.card := Finset.card_pos.mpr
      ⟨b₀, Finset.mem_filter.mpr ⟨(K.mem_neighborFinset v b₀).mpr hvb₀, hb₀C⟩⟩
    -- Helper for the symmetric `Nu.card = 1` / `Nv.card = 1` reduction.
    have hreduce_one : ∀ (u1 v1 : V), u1 ≠ v1 → u1 ∉ C → v1 ∉ C →
        (∀ x ∈ C, ∀ y, K.Adj x y → y ∈ C ∪ {u1, v1}) →
        (∃ z1 : V, z1 ∉ C ∪ {u1, v1}) →
        (∀ p : K.Walk u1 v1, IsInternalPath K C u1 v1 p → walkWeight w p =
          (if u1 = u then r else r)) →
        ((K.neighborFinset u1).filter (· ∈ C)).card = 1 → False := by
      intro u1 v1 hu1v1 hu1C hv1C hCnb1 ⟨z1, hz1⟩ hconst1 hN1
      obtain ⟨u', hu'_eq⟩ := Finset.card_eq_one.mp hN1
      have hu'_mem : u' ∈ (K.neighborFinset u1).filter (· ∈ C) := by rw [hu'_eq]; simp
      have hu'C : u' ∈ C := (Finset.mem_filter.mp hu'_mem).2
      have huu' : K.Adj u1 u' := (K.mem_neighborFinset u1 u').mp (Finset.mem_filter.mp hu'_mem).1
      have hu'_only : ∀ x ∈ C, K.Adj u1 x → x = u' := by
        intro x hxC hux
        have hxN : x ∈ (K.neighborFinset u1).filter (· ∈ C) :=
          Finset.mem_filter.mpr ⟨(K.mem_neighborFinset u1 x).mpr hux, hxC⟩
        rw [hu'_eq, Finset.mem_singleton] at hxN
        exact hxN
      have hex_y : ∃ y₀ ∈ C, y₀ ≠ u' := by
        have hpos : 0 < ((Set.toFinset C).erase u').card := by
          rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hu'C)]; omega
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, Set.mem_toFinset] at hy₀
        exact ⟨y₀, hy₀.2, hy₀.1⟩
      rcases hex_y with ⟨y₀, hy₀C, hy₀_ne⟩
      let C' : Set V := C \ {u'}
      let D : Set V := {x : V | ∃ hx : x ∈ C', (K.induce C').Reachable ⟨y₀, hy₀C, hy₀_ne⟩ ⟨x, hx⟩}
      have hD_sub : D ⊆ C' := fun x ⟨hx, _⟩ => hx
      have hy₀D : y₀ ∈ D := ⟨⟨hy₀C, hy₀_ne⟩, SimpleGraph.Reachable.refl _⟩
      have hu'_notD : u' ∉ D := fun ⟨hx, _⟩ => hx.2 rfl
      have hv1_notD : v1 ∉ D := fun ⟨hx, _⟩ => hv1C hx.1
      have hu1_notD : u1 ∉ D := fun ⟨hx, _⟩ => hu1C hx.1
      have hu'v1 : u' ≠ v1 := fun h => hv1C (h ▸ hu'C)
      have hD_lt : (Set.toFinset D).card < (Set.toFinset C).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Set.mem_toFinset.mpr (hD_sub (Set.mem_toFinset.mp hx)).1, ?_⟩
        intro heq
        have : u' ∈ Set.toFinset D := by rw [heq]; exact Set.mem_toFinset.mpr hu'C
        exact hu'_notD (Set.mem_toFinset.mp this)
      have hD_conn : (K.induce D).Connected := by
        have hcomp := connected_reachable_component (K.induce C') ⟨y₀, hy₀C, hy₀_ne⟩
        let e : (K.induce C').induce {t : C' | (K.induce C').Reachable ⟨y₀, hy₀C, hy₀_ne⟩ t} →g
            K.induce D :=
          ⟨fun t => ⟨t.1.1, ⟨t.1.2, t.2⟩⟩, fun h => h⟩
        have : Nonempty D := ⟨⟨y₀, hy₀D⟩⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨q⟩ := hcomp.preconnected ⟨⟨a.1, a.2.1⟩, a.2.2⟩ ⟨⟨b.1, b.2.1⟩, b.2.2⟩
        exact ⟨q.map e⟩
      have hD_nb : ∀ x ∈ D, ∀ y, K.Adj x y → y ∈ D ∪ {u', v1} := by
        intro x ⟨hxC', hrx⟩ y hxy
        have hy_in := hCnb1 x hxC'.1 y hxy
        rcases hy_in with hyC | rfl | rfl
        · by_cases hyu' : y = u'
          · exact Or.inr (Or.inl hyu')
          · left
            refine ⟨⟨hyC, hyu'⟩, hrx.trans ?_⟩
            exact SimpleGraph.Adj.reachable
              (show (K.induce C').Adj ⟨x, hxC'⟩ ⟨y, ⟨hyC, hyu'⟩⟩ from hxy)
        · exact False.elim (hxC'.2 (hu'_only x hxC'.1 hxy.symm))
        · exact Or.inr (Or.inr rfl)
      have hu1_out : u1 ∉ D ∪ {u', v1} := by
        rintro (h | h | h)
        · exact hu1_notD h
        · exact hu1C (h ▸ hu'C)
        · exact hu1v1 h
      have hD_lt_k : Nat.card D < k := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← hcard_fin]
        exact hD_lt
      obtain ⟨q₁, q₂, hq₁, hq₂, hne_w⟩ :=
        ih (Nat.card D) hD_lt_k u' v1 D rfl hu'v1 ⟨y₀, hy₀D⟩ hu'_notD hv1_notD
          hD_conn hD_nb ⟨u1, hu1_out⟩
      have hlift_int : ∀ q : K.Walk u' v1, IsInternalPath K D u' v1 q →
          IsInternalPath K C u1 v1 (Walk.cons huu' q) := by
        intro q hq
        have hu1_not_q : u1 ∉ q.support := by
          intro hmem
          by_cases h1 : u1 = u'
          · exact hu1C (h1 ▸ hu'C)
          · by_cases h2 : u1 = v1
            · exact hu1v1 h2
            · exact hu1_notD (hq.2.2 u1 hmem h1 h2)
        refine ⟨(Walk.cons_isPath_iff huu' q).mpr ⟨hq.1, hu1_not_q⟩, ?_, ?_⟩
        · simp only [Walk.length_cons]; have := hq.2.1; omega
        · intro x hx hxu1 hxv1
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact False.elim (hxu1 rfl)
          · by_cases hxu' : x = u'
            · exact hxu' ▸ hu'C
            · exact (hD_sub (hq.2.2 x hx hxu' hxv1)).1
      have hw1 := hconst1 (Walk.cons huu' q₁) (hlift_int q₁ hq₁)
      have hw2 := hconst1 (Walk.cons huu' q₂) (hlift_int q₂ hq₂)
      simp only [walkWeight_cons] at hw1 hw2
      exact hne_w (add_left_cancel (hw1.trans hw2.symm))
    by_cases hNu1 : Nu.card = 1
    · exact hreduce_one u v huv huC hvC hCnb ⟨z, hz⟩
        (fun p hp => by simpa using hall_r p hp) hNu1
    · by_cases hNv1 : Nv.card = 1
      · refine hreduce_one v u huv.symm hvC huC ?_ ?_ ?_ hNv1
        · intro x hx y hxy
          rcases hCnb x hx y hxy with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h3)
        · refine ⟨z, ?_⟩
          rintro (h1 | h2 | h3)
          · exact hz (Or.inl h1)
          · exact hz (Or.inr (Or.inr h2))
          · exact hz (Or.inr (Or.inl h3))
        · intro p hp
          have hp' := isInternalPath_reverse hp
          have := hall_r p.reverse hp'
          simpa [walkWeight_reverse] using this
      · -- Both `Nu.card ≥ 2` and `Nv.card ≥ 2`: build `M = (K[C ∪ {u, v}] - uv) + uv` with weight `s`.
        have hNu2 : 2 ≤ Nu.card := by omega
        have hNv2 : 2 ≤ Nv.card := by omega
        let s : ZMod 3 := if r = 2 then 2 else 1
        have hs0 : s ≠ 0 := by
          have hz3 : ∀ x : ZMod 3, (if x = 2 then (2 : ZMod 3) else 1) ≠ 0 := by decide
          exact hz3 r
        have hrs : r + s ≠ 0 := by
          have hz3 : ∀ x : ZMod 3, x + (if x = 2 then (2 : ZMod 3) else 1) ≠ 0 := by decide
          exact hz3 r
        let T : Set V := C ∪ {u, v}
        let uT : T := ⟨u, Or.inr (Or.inl rfl)⟩
        let vT : T := ⟨v, Or.inr (Or.inr rfl)⟩
        let M : SimpleGraph T :=
          { Adj := fun x y => (K.Adj x.1 y.1 ∧ s(x.1, y.1) ≠ s(u, v)) ∨
              (x = uT ∧ y = vT) ∨ (x = vT ∧ y = uT)
            symm := ⟨fun x y h => by
              rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨h1.symm, by simpa [Sym2.eq_swap] using h2⟩
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            loopless := ⟨fun x h => by
              rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact K.loopless.irrefl x.1 h1
              · exact huv (congrArg Subtype.val (h1.symm.trans h2))
              · exact huv (congrArg Subtype.val (h2.symm.trans h1))⟩ }
        let wM : Sym2 T → ZMod 3 := fun e =>
          if e = s(uT, vT) then s else w (Sym2.map Subtype.val e)
        have hwM : ∀ x y : T, M.Adj x y → wM s(x, y) ≠ 0 := by
          intro x y hxy
          dsimp [wM]
          split_ifs with he
          · exact hs0
          · rcases hxy with ⟨h1, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hw x.1 y.1 h1
            · exact False.elim (he rfl)
            · exact False.elim (he Sym2.eq_swap)
        have hcard_lt : Fintype.card T < Fintype.card V := by
          have hlt : (Set.toFinset T).card < (Finset.univ : Finset V).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, ?_⟩
            intro heq
            have : z ∈ Set.toFinset T := by rw [heq]; exact Finset.mem_univ z
            exact hz (Set.mem_toFinset.mp this)
          simpa [Fintype.card_coe] using hlt
        have hdegM : ∀ x : T, 3 ≤ M.degree x := by
          intro x
          by_cases hxu : x = uT
          · subst hxu
            have hle : Nu.card + 1 ≤ (M.neighborFinset uT).card := by
              have hsub : insert vT (Finset.univ.filter fun y : T => y.1 ∈ Nu) ⊆
                  M.neighborFinset uT := by
                intro y hy
                rw [Finset.mem_insert, Finset.mem_filter] at hy
                rw [SimpleGraph.mem_neighborFinset]
                rcases hy with rfl | ⟨_, hyNu⟩
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · rw [Finset.mem_filter] at hyNu
                  have hadj := (K.mem_neighborFinset u y.1).mp hyNu.1
                  have hyv : y.1 ≠ v := fun h => hvC (h ▸ hyNu.2)
                  refine Or.inl ⟨hadj, ?_⟩
                  intro heq
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hyv h2
                  · exact huv h1
              have hv_not : vT ∉ Finset.univ.filter (fun y : T => y.1 ∈ Nu) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nu, vT]
                intro h; exact hvC h.2
              have hcard_f : (Finset.univ.filter fun y : T => y.1 ∈ Nu).card = Nu.card := by
                refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
                · intro y hy; exact (Finset.mem_filter.mp hy).2
                · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
                · intro y hy
                  have hyC : y ∈ C := (Finset.mem_filter.mp hy).2
                  exact ⟨⟨y, Or.inl hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hv_not, hcard_f] at h1
              exact h1
            change 3 ≤ (M.neighborFinset uT).card
            omega
          · by_cases hxv : x = vT
            · subst hxv
              have hle : Nv.card + 1 ≤ (M.neighborFinset vT).card := by
                have hsub : insert uT (Finset.univ.filter fun y : T => y.1 ∈ Nv) ⊆
                    M.neighborFinset vT := by
                  intro y hy
                  rw [Finset.mem_insert, Finset.mem_filter] at hy
                  rw [SimpleGraph.mem_neighborFinset]
                  rcases hy with rfl | ⟨_, hyNv⟩
                  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                  · rw [Finset.mem_filter] at hyNv
                    have hadj := (K.mem_neighborFinset v y.1).mp hyNv.1
                    have hyu : y.1 ≠ u := fun h => huC (h ▸ hyNv.2)
                    refine Or.inl ⟨hadj, ?_⟩
                    intro heq
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact huv h1.symm
                    · exact hyu h2
                have hu_not : uT ∉ Finset.univ.filter (fun y : T => y.1 ∈ Nv) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nv, uT]
                  intro h; exact huC h.2
                have hcard_f : (Finset.univ.filter fun y : T => y.1 ∈ Nv).card = Nv.card := by
                  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
                  · intro y hy; exact (Finset.mem_filter.mp hy).2
                  · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
                  · intro y hy
                    have hyC : y ∈ C := (Finset.mem_filter.mp hy).2
                    exact ⟨⟨y, Or.inl hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem hu_not, hcard_f] at h1
                exact h1
              change 3 ≤ (M.neighborFinset vT).card
              omega
            · have hxC : x.1 ∈ C := by
                rcases x.2 with h1 | h2 | h3
                · exact h1
                · exact False.elim (hxu (Subtype.ext h2))
                · exact False.elim (hxv (Subtype.ext h3))
              have hcard_eq : (M.neighborFinset x).card = (K.neighborFinset x.1).card := by
                refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
                · intro y hy
                  rw [SimpleGraph.mem_neighborFinset] at hy ⊢
                  rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact h1
                  · exact False.elim (hxu h1)
                  · exact False.elim (hxv h1)
                · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
                · intro y hy
                  rw [SimpleGraph.mem_neighborFinset] at hy
                  refine ⟨⟨y, hCnb x.1 hxC y hy⟩, ?_, rfl⟩
                  rw [SimpleGraph.mem_neighborFinset]
                  refine Or.inl ⟨hy, ?_⟩
                  intro heq
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact huC (h1 ▸ hxC)
                  · exact hvC (h1 ▸ hxC)
              change 3 ≤ (M.neighborFinset x).card
              rw [hcard_eq]
              exact hdeg x.1
        have h2cM : IsTwoConnected M := by
          have hcardM3 : 3 ≤ Nat.card T := by
            rw [Nat.card_eq_fintype_card]
            have hlt := M.degree_lt_card_verts uT
            have h3 := hdegM uT
            omega
          refine ⟨hcardM3, ?_⟩
          intro c
          have hne_c : Nonempty ({c}ᶜ : Set T) := by
            have hc3 : 3 ≤ Fintype.card T := by simpa [Nat.card_eq_fintype_card] using hcardM3
            obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card T)
            by_cases hac : a = c
            · exact ⟨⟨b, by simpa [hac] using hab.symm⟩⟩
            · exact ⟨⟨a, hac⟩⟩
          refine ⟨?_⟩
          intro a b
          -- Three cases for `c`: `c = uT`, `c = vT`, or `c.1 ∈ C`.
          by_cases hcu : c = uT
          · subst hcu
            -- In `M - uT`, `C` is connected and `vT` attaches to `b₀ ∈ C`.
            have hreach_b₀ : ∀ t : ({uT}ᶜ : Set T),
                (M.induce ({uT}ᶜ : Set T)).Reachable t
                  ⟨⟨b₀, Or.inl hb₀C⟩, fun h => huC (by have hb : b₀ = u := congrArg Subtype.val h; exact hb ▸ hb₀C)⟩ := by
              intro t
              by_cases htv : t.1 = vT
              · have hadj : (M.induce ({uT}ᶜ : Set T)).Adj t
                    ⟨⟨b₀, Or.inl hb₀C⟩, fun h => huC (by have hb : b₀ = u := congrArg Subtype.val h; exact hb ▸ hb₀C)⟩ := by
                  change M.Adj t.1 ⟨b₀, Or.inl hb₀C⟩
                  rw [htv]
                  refine Or.inl ⟨hvb₀, ?_⟩
                  intro heq
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact huv h1.symm
                  · exact huC (h2 ▸ hb₀C)
                exact SimpleGraph.Adj.reachable hadj
              · have htC : t.1.1 ∈ C := by
                  rcases t.1.2 with h1 | h2 | h3
                  · exact h1
                  · exact False.elim (t.2 (Subtype.ext h2))
                  · exact False.elim (htv (Subtype.ext h3))
                obtain ⟨q⟩ := hCconn.preconnected ⟨t.1.1, htC⟩ ⟨b₀, hb₀C⟩
                let f : K.induce C →g M.induce ({uT}ᶜ : Set T) :=
                  ⟨fun x => ⟨⟨x.1, Or.inl x.2⟩, fun h => huC (by have hx : x.1 = u := congrArg Subtype.val h; exact hx ▸ x.2)⟩,
                    by
                      intro x y hxy
                      refine Or.inl ⟨hxy, ?_⟩
                      intro heq
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                      · exact huC (h1 ▸ x.2)
                      · exact hvC (h1 ▸ x.2)⟩
                exact ⟨q.map f⟩
            exact (hreach_b₀ a).trans (hreach_b₀ b).symm
          · by_cases hcv : c = vT
            · subst hcv
              have hreach_a₀ : ∀ t : ({vT}ᶜ : Set T),
                  (M.induce ({vT}ᶜ : Set T)).Reachable t
                    ⟨⟨a₀, Or.inl ha₀C⟩, fun h => hvC (by have ha : a₀ = v := congrArg Subtype.val h; exact ha ▸ ha₀C)⟩ := by
                intro t
                by_cases htu : t.1 = uT
                · have hadj : (M.induce ({vT}ᶜ : Set T)).Adj t
                      ⟨⟨a₀, Or.inl ha₀C⟩, fun h => hvC (by have ha : a₀ = v := congrArg Subtype.val h; exact ha ▸ ha₀C)⟩ := by
                    change M.Adj t.1 ⟨a₀, Or.inl ha₀C⟩
                    rw [htu]
                    refine Or.inl ⟨hua₀, ?_⟩
                    intro heq
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hvC (h2 ▸ ha₀C)
                    · exact huv h1
                  exact SimpleGraph.Adj.reachable hadj
                · have htC : t.1.1 ∈ C := by
                    rcases t.1.2 with h1 | h2 | h3
                    · exact h1
                    · exact False.elim (htu (Subtype.ext h2))
                    · exact False.elim (t.2 (Subtype.ext h3))
                  obtain ⟨q⟩ := hCconn.preconnected ⟨t.1.1, htC⟩ ⟨a₀, ha₀C⟩
                  let f : K.induce C →g M.induce ({vT}ᶜ : Set T) :=
                    ⟨fun x => ⟨⟨x.1, Or.inl x.2⟩, fun h => hvC (by have hx : x.1 = v := congrArg Subtype.val h; exact hx ▸ x.2)⟩,
                      by
                        intro x y hxy
                        refine Or.inl ⟨hxy, ?_⟩
                        intro heq
                        rw [Sym2.eq_iff] at heq
                        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                        · exact huC (h1 ▸ x.2)
                        · exact hvC (h1 ▸ x.2)⟩
                  exact ⟨q.map f⟩
              exact (hreach_a₀ a).trans (hreach_a₀ b).symm
            · -- `c.1 ∈ C`: every `t ∈ M - c` reaches `{uT, vT}`, and `uT - vT` is an edge in `M - c`.
              have hcC : c.1 ∈ C := by
                rcases c.2 with h1 | h2 | h3
                · exact h1
                · exact False.elim (hcu (Subtype.ext h2))
                · exact False.elim (hcv (Subtype.ext h3))
              let uTc : ({c}ᶜ : Set T) := ⟨uT, fun h => hcu h.symm⟩
              let vTc : ({c}ᶜ : Set T) := ⟨vT, fun h => hcv h.symm⟩
              have huv_adj : (M.induce ({c}ᶜ : Set T)).Adj uTc vTc :=
                Or.inr (Or.inl ⟨rfl, rfl⟩)
              have hreach_u : ∀ t : ({c}ᶜ : Set T),
                  (M.induce ({c}ᶜ : Set T)).Reachable t uTc := by
                intro t
                by_cases htu : t.1 = uT
                · have hteq : t = uTc := Subtype.ext htu
                  rw [hteq]
                · by_cases htv : t.1 = vT
                  · have hteq : t = vTc := Subtype.ext htv
                    rw [hteq]
                    exact SimpleGraph.Adj.reachable huv_adj.symm
                  · have htC : t.1.1 ∈ C := by
                      rcases t.1.2 with h1 | h2 | h3
                      · exact h1
                      · exact False.elim (htu (Subtype.ext h2))
                      · exact False.elim (htv (Subtype.ext h3))
                    have htc : t.1.1 ≠ c.1 := fun h => t.2 (Subtype.ext h)
                    have hzc : z ≠ c.1 := fun h => hz (Or.inl (h ▸ hcC))
                    obtain ⟨p⟩ := (h2c.2 c.1).preconnected ⟨t.1.1, htc⟩ ⟨z, hzc⟩
                    obtain ⟨w, q, hw_out, _, _, hfirst⟩ :=
                      takeUntil_first_hit (fun x : ({c.1}ᶜ : Set V) => x.1 ∉ C) p
                        (fun h => hz (Or.inl h))
                    -- Lift `q` into `M - c`: all vertices before `w` lie in `C \ {c.1}`, and `w ∈ {u, v}`!
                    have hlift_q : ∀ (x y : ({c.1}ᶜ : Set V))
                        (q0 : (K.induce ({c.1}ᶜ : Set V)).Walk x y)
                        (hx : x.1 ∈ C),
                        (∀ a ∈ q0.support, a ≠ y → a.1 ∈ C) →
                        y.1 ∉ C →
                        (M.induce ({c}ᶜ : Set T)).Reachable
                          ⟨⟨x.1, Or.inl hx⟩, fun h => x.2 (congrArg Subtype.val h)⟩
                          uTc := by
                      intro x y q0
                      induction q0 with
                      | nil => intro hx _ hy; exact False.elim (hy hx)
                      | @cons x₁ x₂ x₃ hadj q' ihq =>
                        intro hx₁C hbef hx₃nC
                        have hx₂T : x₂.1 ∈ T := hCnb x₁.1 hx₁C x₂.1 hadj
                        by_cases hx₂C : x₂.1 ∈ C
                        · have hstep : (M.induce ({c}ᶜ : Set T)).Adj
                              ⟨⟨x₁.1, Or.inl hx₁C⟩, fun h => x₁.2 (congrArg Subtype.val h)⟩
                              ⟨⟨x₂.1, Or.inl hx₂C⟩, fun h => x₂.2 (congrArg Subtype.val h)⟩ := by
                            refine Or.inl ⟨hadj, ?_⟩
                            intro heq
                            rw [Sym2.eq_iff] at heq
                            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                            · exact huC (h1 ▸ hx₁C)
                            · exact hvC (h1 ▸ hx₁C)
                          have hbef' : ∀ a ∈ q'.support, a ≠ x₃ → a.1 ∈ C :=
                            fun a ha hne => hbef a (List.mem_cons_of_mem x₁ ha) hne
                          exact (SimpleGraph.Adj.reachable hstep).trans (ihq hx₂C hbef' hx₃nC)
                        · rcases hx₂T with h1 | h2 | h3
                          · exact False.elim (hx₂C h1)
                          · have h2' : x₂.1 = u := h2
                            have hstep : (M.induce ({c}ᶜ : Set T)).Adj
                                ⟨⟨x₁.1, Or.inl hx₁C⟩, fun h => x₁.2 (congrArg Subtype.val h)⟩ uTc := by
                              refine Or.inl ⟨by simpa [h2'] using hadj, ?_⟩
                              intro heq
                              rw [Sym2.eq_iff] at heq
                              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                              · exact huC (h1 ▸ hx₁C)
                              · exact hvC (h1 ▸ hx₁C)
                            exact SimpleGraph.Adj.reachable hstep
                          · have h3' : x₂.1 = v := h3
                            have hstep : (M.induce ({c}ᶜ : Set T)).Adj
                                ⟨⟨x₁.1, Or.inl hx₁C⟩, fun h => x₁.2 (congrArg Subtype.val h)⟩ vTc := by
                              refine Or.inl ⟨by simpa [h3'] using hadj, ?_⟩
                              intro heq
                              rw [Sym2.eq_iff] at heq
                              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                              · exact huC (h1 ▸ hx₁C)
                              · exact hvC (h1 ▸ hx₁C)
                            exact (SimpleGraph.Adj.reachable hstep).trans
                              (SimpleGraph.Adj.reachable huv_adj.symm)
                    exact hlift_q _ _ q htC (fun a ha hne => by
                      have := hfirst a ha hne
                      simpa using this) hw_out
              exact (hreach_u a).trans (hreach_u b).symm
        obtain ⟨v₀, cyc, hcyc, hcw⟩ := ihV T M wM hcard_lt h2cM hdegM hwM
        by_cases huv_mem : s(uT, vT) ∈ cyc.edges
        · obtain ⟨p, hp, hplen, hnotuv, hpw, _⟩ :=
            extract_path_of_mem_edges_isCycle (w := wM) cyc hcyc huv_mem
          have hp_K : ∀ x y : T, s(x, y) ∈ p.edges → (K.induce T).Adj x y := by
            intro x y hxy
            have hadjM := p.adj_of_mem_edges hxy
            rcases hadjM with ⟨h1, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1
            · exact False.elim (hnotuv hxy)
            · exact False.elim (hnotuv (by simpa [Sym2.eq_swap] using hxy))
          let pK0 : (K.induce T).Walk vT uT := transferWalk p hp_K
          let f : K.induce T ↪g K := Embedding.induce T
          have hpK_path0 : (pK0.map f.toHom).reverse.IsPath := by
            rw [Walk.isPath_reverse_iff, Walk.isPath_def, Walk.support_map]
            exact (transferWalk_isPath p hp_K hp).support_nodup.map f.injective
          have hpK_len0 : 2 ≤ (pK0.map f.toHom).reverse.length := by
            rw [Walk.length_reverse, Walk.length_map, transferWalk_length]
            exact hplen
          have hpK_in0 : ∀ x ∈ (pK0.map f.toHom).reverse.support, x ≠ u → x ≠ v → x ∈ C := by
            intro x hx hxu hxv
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map] at hx
            rcases hx with ⟨y, _, rfl⟩
            rcases y.2 with h1 | h2 | h3
            · exact h1
            · exact False.elim (hxu h2)
            · exact False.elim (hxv h3)
          have hpw_eq0 : walkWeight w (pK0.map f.toHom).reverse = walkWeight wM p := by
            rw [walkWeight_reverse, walkWeight, Walk.edges_map, transferWalk_edges, List.map_map]
            rw [walkWeight]
            congr 1
            apply List.map_congr_left
            intro e he
            dsimp [wM, f]
            rw [if_neg (fun h : e = s(uT, vT) => hnotuv (h ▸ he))]
            rfl
          let pK : K.Walk u v := (pK0.map f.toHom).reverse
          have hpK_int : IsInternalPath K C u v pK := ⟨hpK_path0, hpK_len0, hpK_in0⟩
          have hru : walkWeight w (pK0.map f.toHom).reverse = r := hall_r pK hpK_int
          have hws : wM s(uT, vT) = s := by simp [wM]
          rw [hws, ← hpw_eq0, hru, add_comm] at hpw
          exact hrs (hpw.symm.trans hcw)
        · have hcyc_K : ∀ x y : T, s(x, y) ∈ cyc.edges → (K.induce T).Adj x y := by
            intro x y hxy
            have hadjM := cyc.adj_of_mem_edges hxy
            rcases hadjM with ⟨h1, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1
            · exact False.elim (huv_mem hxy)
            · exact False.elim (huv_mem (by simpa [Sym2.eq_swap] using hxy))
          let cK0 : (K.induce T).Walk v₀ v₀ := transferWalk cyc hcyc_K
          let f : K.induce T ↪g K := Embedding.induce T
          apply hno
          refine ⟨f.toHom v₀, cK0.map f.toHom,
            isCycle_map_of_injective f.toHom f.injective (transferWalk_isCycle cyc hcyc_K hcyc), ?_⟩
          have hcw_eq : walkWeight w (cK0.map f.toHom) = walkWeight wM cyc := by
            dsimp only [cK0]
            rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
            congr 1
            apply List.map_congr_left
            intro e he
            dsimp [wM, f]
            rw [if_neg (fun h : e = s(uT, vT) => huv_mem (h ▸ he))]
            rfl
          rw [hcw_eq]
          exact hcw

/-- Vertex-minimal weighted counterexamples are 3-connected (from `no_const_mod3_component`
plus Cauchy–Davenport `2 + 2 > 3` on `ZMod 3`). -/
private lemma isThreeConnected_of_minimal
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3)
    (ihV : ∀ (W : Type) [Fintype W] [DecidableEq W] (M : SimpleGraph W) [DecidableRel M.Adj]
      (wM : Sym2 W → ZMod 3), Fintype.card W < Fintype.card V → IsTwoConnected M →
      (∀ x : W, 3 ≤ M.degree x) → (∀ x y : W, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (h2c : IsTwoConnected K) (hdeg : ∀ v : V, 3 ≤ K.degree v)
    (hw : ∀ x y : V, K.Adj x y → w s(x, y) ≠ 0) (hno : ¬ HasZeroWeightCycle K w) :
    IsThreeConnected K := by
  have h4 : 4 ≤ Fintype.card V := by
    have hcard3 : 3 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using h2c.1
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hlt := K.degree_lt_card_verts v₀
    have hd := hdeg v₀
    omega
  refine ⟨by simpa [Nat.card_eq_fintype_card] using h4, ?_⟩
  intro u v
  by_cases huv : u = v
  · subst huv
    have hcc : ({u, u}ᶜ : Set V) = ({u}ᶜ : Set V) := by ext z; simp
    rw [hcc]
    exact h2c.2 u
  · by_contra hnotconn
    have hne : Nonempty ({u, v}ᶜ : Set V) := by
      have hcard_sub : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact ⟨⟨z, by rintro (h | h); exact hz.1 h; exact hz.2 h⟩⟩
    let G := K.induce ({u, v}ᶜ : Set V)
    have hnotpre : ¬ G.Preconnected := fun hpre => hnotconn ⟨hpre⟩
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    rcases hnotpre with ⟨a, b, hnab⟩
    let C₁ : Set V := {x : V | ∃ hx : x ∈ ({u, v}ᶜ : Set V), G.Reachable a ⟨x, hx⟩}
    let C₂ : Set V := {x : V | ∃ hx : x ∈ ({u, v}ᶜ : Set V), G.Reachable b ⟨x, hx⟩}
    have hdisj_C : ∀ x, x ∈ C₁ → x ∈ C₂ → False := by
      rintro x ⟨hx1, hra⟩ ⟨_, hrb⟩
      exact hnab (hra.trans hrb.symm)
    have haC₁ : a.1 ∈ C₁ := ⟨a.2, SimpleGraph.Reachable.refl a⟩
    have hbC₂ : b.1 ∈ C₂ := ⟨b.2, SimpleGraph.Reachable.refl b⟩
    have hC₁_conn : (K.induce C₁).Connected := by
      have hcomp := connected_reachable_component G a
      let e : G.induce {t : ({u, v}ᶜ : Set V) | G.Reachable a t} →g K.induce C₁ :=
        ⟨fun t => ⟨t.1.1, ⟨t.1.2, t.2⟩⟩, fun h => h⟩
      have : Nonempty C₁ := ⟨⟨a.1, haC₁⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨q⟩ := hcomp.preconnected ⟨⟨x.1, x.2.1⟩, x.2.2⟩ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      exact ⟨q.map e⟩
    have hC₂_conn : (K.induce C₂).Connected := by
      have hcomp := connected_reachable_component G b
      let e : G.induce {t : ({u, v}ᶜ : Set V) | G.Reachable b t} →g K.induce C₂ :=
        ⟨fun t => ⟨t.1.1, ⟨t.1.2, t.2⟩⟩, fun h => h⟩
      have : Nonempty C₂ := ⟨⟨b.1, hbC₂⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨q⟩ := hcomp.preconnected ⟨⟨x.1, x.2.1⟩, x.2.2⟩ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      exact ⟨q.map e⟩
    have hC₁_nb : ∀ x ∈ C₁, ∀ y, K.Adj x y → y ∈ C₁ ∪ {u, v} := by
      intro x ⟨hx, hrx⟩ y hxy
      by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      · by_cases hyv : y = v
        · exact Or.inr (Or.inr hyv)
        · left
          have hy' : y ∈ ({u, v}ᶜ : Set V) := by rintro (h | h); exact hyu h; exact hyv h
          exact ⟨hy', hrx.trans (SimpleGraph.Adj.reachable (show G.Adj ⟨x, hx⟩ ⟨y, hy'⟩ from hxy))⟩
    have hC₂_nb : ∀ x ∈ C₂, ∀ y, K.Adj x y → y ∈ C₂ ∪ {u, v} := by
      intro x ⟨hx, hrx⟩ y hxy
      by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      · by_cases hyv : y = v
        · exact Or.inr (Or.inr hyv)
        · left
          have hy' : y ∈ ({u, v}ᶜ : Set V) := by rintro (h | h); exact hyu h; exact hyv h
          exact ⟨hy', hrx.trans (SimpleGraph.Adj.reachable (show G.Adj ⟨x, hx⟩ ⟨y, hy'⟩ from hxy))⟩
    obtain ⟨p₁, p₂, hp₁, hp₂, hp_ne⟩ :=
      no_const_mod3_component K w ihV h2c hdeg hw hno (Nat.card C₁) u v C₁ rfl huv
        ⟨a.1, haC₁⟩ (fun ⟨h, _⟩ => h (Or.inl rfl)) (fun ⟨h, _⟩ => h (Or.inr rfl))
        hC₁_conn hC₁_nb ⟨b.1, by
          rintro (h1 | h2 | h3)
          · exact hdisj_C b.1 h1 hbC₂
          · exact b.2 (Or.inl h2)
          · exact b.2 (Or.inr h3)⟩
    obtain ⟨q₁, q₂, hq₁, hq₂, hq_ne⟩ :=
      no_const_mod3_component K w ihV h2c hdeg hw hno (Nat.card C₂) u v C₂ rfl huv
        ⟨b.1, hbC₂⟩ (fun ⟨h, _⟩ => h (Or.inl rfl)) (fun ⟨h, _⟩ => h (Or.inr rfl))
        hC₂_conn hC₂_nb ⟨a.1, by
          rintro (h1 | h2 | h3)
          · exact hdisj_C a.1 haC₁ h1
          · exact a.2 (Or.inl h2)
          · exact a.2 (Or.inr h3)⟩
    have hcd : ∀ r₁ r₂ s₁ s₂ : ZMod 3, r₁ ≠ r₂ → s₁ ≠ s₂ →
        r₁ + s₁ = 0 ∨ r₁ + s₂ = 0 ∨ r₂ + s₁ = 0 ∨ r₂ + s₂ = 0 := by decide
    have hkill : ∀ (p q : K.Walk u v), IsInternalPath K C₁ u v p → IsInternalPath K C₂ u v q →
        walkWeight w p + walkWeight w q = 0 → False := by
      intro p q hp hq hsum
      apply hno
      refine ⟨u, p.append q.reverse,
        isCycle_append_reverse_of_internally_disjoint p q hp.1 hq.1 ?_ (by have := hp.2.1; have := hq.2.1; omega),
        ?_⟩
      · intro x hxp hxq
        by_contra hne
        push Not at hne
        exact hdisj_C x (hp.2.2 x hxp hne.1 hne.2) (hq.2.2 x hxq hne.1 hne.2)
      · rw [walkWeight_append, walkWeight_reverse]
        exact hsum
    rcases hcd _ _ _ _ hp_ne hq_ne with h | h | h | h
    · exact hkill p₁ q₁ hp₁ hq₁ h
    · exact hkill p₁ q₂ hp₁ hq₂ h
    · exact hkill p₂ q₁ hp₂ hq₁ h
    · exact hkill p₂ q₂ hp₂ hq₂ h

/-- Concatenating two simple paths that share only their joining vertex yields a simple path. -/
private lemma isPath_append_of_inter_singleton {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  have hq_nd := hq.support_nodup
  have hcons := Walk.cons_tail_support q
  rw [← hcons, List.nodup_cons] at hq_nd
  refine ⟨hp.support_nodup, hq_nd.2, ?_⟩
  intro x hxp y hyq hxy
  subst hxy
  have hxb : x = b := hinter x hxp (List.mem_of_mem_tail hyq)
  subst hxb
  exact hq_nd.1 hyq

/-- Splitting a simple path at a specified edge `s(p, q)` yields two vertex-disjoint subpaths. -/
private lemma split_path_at_edge {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {x y p q : V} (P : G.Walk x y) (hP : P.IsPath) (hmem : s(p, q) ∈ P.edges) :
    ∃ (p₁ q₁ : V) (P₁ : G.Walk x p₁) (P₂ : G.Walk q₁ y),
      ((p₁ = p ∧ q₁ = q) ∨ (p₁ = q ∧ q₁ = p)) ∧
      P₁.IsPath ∧ P₂.IsPath ∧
      (∀ z, z ∈ P₁.support → z ∈ P₂.support → False) ∧
      (∀ e ∈ P₁.edges, e ∈ P.edges ∧ e ≠ s(p, q)) ∧
      (∀ e ∈ P₂.edges, e ∈ P.edges ∧ e ≠ s(p, q)) ∧
      (∀ z ∈ P₁.support, z ∈ P.support) ∧
      (∀ z ∈ P₂.support, z ∈ P.support) ∧
      walkWeight w P = walkWeight w P₁ + w s(p, q) + walkWeight w P₂ := by
  induction P with
  | nil => simp at hmem
  | @cons u v z hadj Q ih =>
    have hQ : Q.IsPath := hP.of_cons
    have huQ : u ∉ Q.support := ((Walk.cons_isPath_iff hadj Q).mp hP).2
    have hed_nd : s(u, v) ∉ Q.edges := (List.nodup_cons.mp hP.isTrail.edges_nodup).1
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmemQ
    · have hpair : (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
        simpa [Sym2.eq_iff] using heq.symm
      refine ⟨u, v, Walk.nil, Q, hpair, Walk.IsPath.nil, hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha1 ha2
        simp only [Walk.support_nil, List.mem_singleton] at ha1
        subst ha1
        exact huQ ha2
      · intro e he; simp at he
      · intro e he
        exact ⟨List.mem_cons_of_mem _ he, fun h => hed_nd (heq ▸ h ▸ he)⟩
      · intro a ha
        simp only [Walk.support_nil, List.mem_singleton] at ha
        subst ha
        exact Walk.start_mem_support _
      · intro a ha; exact List.mem_cons_of_mem u ha
      · simp [walkWeight_cons, walkWeight_nil, heq]
    · have hne_uv : s(u, v) ≠ s(p, q) := fun h => hed_nd (h ▸ hmemQ)
      obtain ⟨p₁, q₁, Q₁, Q₂, hpair, hQ₁, hQ₂, hdisj, he₁, he₂, hs₁, hs₂, hwQ⟩ := ih hQ hmemQ
      have huQ₁ : u ∉ Q₁.support := fun h => huQ (hs₁ u h)
      refine ⟨p₁, q₁, Walk.cons hadj Q₁, Q₂, hpair,
        (Walk.cons_isPath_iff hadj Q₁).mpr ⟨hQ₁, huQ₁⟩, hQ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha1 ha2
        simp only [Walk.support_cons, List.mem_cons] at ha1
        rcases ha1 with h | ha1
        · exact huQ (hs₂ u (h ▸ ha2))
        · exact hdisj a ha1 ha2
      · intro e he
        simp only [Walk.edges_cons, List.mem_cons] at he ⊢
        rcases he with rfl | he
        · exact ⟨Or.inl rfl, hne_uv⟩
        · exact ⟨Or.inr (he₁ e he).1, (he₁ e he).2⟩
      · intro e he
        exact ⟨List.mem_cons_of_mem _ (he₂ e he).1, (he₂ e he).2⟩
      · intro a ha
        simp only [Walk.support_cons, List.mem_cons] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs₁ a ha)
      · intro a ha; exact List.mem_cons_of_mem u (hs₂ a ha)
      · rw [walkWeight_cons, walkWeight_cons, hwQ]; ring

/-- Step 3: In a minimal counterexample, vertices of degree ≥ 4 form an independent set. -/
private lemma high_deg_independent
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3)
    (ihm : ∀ (M : SimpleGraph V) [DecidableRel M.Adj] (wM : Sym2 V → ZMod 3),
      M.edgeFinset.card < K.edgeFinset.card → IsTwoConnected M →
      (∀ x : V, 3 ≤ M.degree x) → (∀ x y : V, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (h3c : IsThreeConnected K) (h5 : 5 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 3 ≤ K.degree v) (hw : ∀ x y : V, K.Adj x y → w s(x, y) ≠ 0)
    (hno : ¬ HasZeroWeightCycle K w)
    {x y : V} (hxy : K.Adj x y) (hx4 : 4 ≤ K.degree x) (hy4 : 4 ≤ K.degree y) : False := by
  classical
  let K' : SimpleGraph V := K.deleteEdges {s(x, y)}
  have h2c' : IsTwoConnected K' := isTwoConnected_deleteEdge_of_isThreeConnected K h3c h5
  have hm' : K'.edgeFinset.card < K.edgeFinset.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he
    · intro heq
      have hmem : s(x, y) ∈ K'.edgeFinset := by
        rw [heq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hxy
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at hmem
      exact hmem.2 rfl
  have hdeg' : ∀ v : V, 3 ≤ K'.degree v := by
    intro v
    by_cases hvx : v = x
    · rw [hvx]
      have hsub : (K.neighborFinset x).erase y ⊆ K'.neighborFinset x := by
        intro z hz
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
        refine ⟨hz.2, ?_⟩
        intro heq
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hz.1 h2
        · exact hxy.ne h1
      have hle := Finset.card_le_card hsub
      have hy_mem : y ∈ K.neighborFinset x := (K.mem_neighborFinset x y).mpr hxy
      rw [Finset.card_erase_of_mem hy_mem] at hle
      change 3 ≤ (K'.neighborFinset x).card
      change 4 ≤ (K.neighborFinset x).card at hx4
      omega
    · by_cases hvy : v = y
      · rw [hvy]
        have hsub : (K.neighborFinset y).erase x ⊆ K'.neighborFinset y := by
          intro z hz
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
          refine ⟨hz.2, ?_⟩
          intro heq
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hxy.ne h1.symm
          · exact hz.1 h2
        have hle := Finset.card_le_card hsub
        have hx_mem : x ∈ K.neighborFinset y := (K.mem_neighborFinset y x).mpr hxy.symm
        rw [Finset.card_erase_of_mem hx_mem] at hle
        change 3 ≤ (K'.neighborFinset y).card
        change 4 ≤ (K.neighborFinset y).card at hy4
        omega
      · have hsub : K.neighborFinset v ⊆ K'.neighborFinset v := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz ⊢
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hz, ?_⟩
          intro heq
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvx h1
          · exact hvy h1
        have hle := Finset.card_le_card hsub
        have hdv := hdeg v
        change 3 ≤ (K'.neighborFinset v).card
        change 3 ≤ (K.neighborFinset v).card at hdv
        omega
  have hw' : ∀ u v : V, K'.Adj u v → w s(u, v) ≠ 0 := fun u v huv =>
    hw u v (SimpleGraph.deleteEdges_adj.mp huv).1
  exact hno (hasZeroWeightCycle_mono (SimpleGraph.deleteEdges_le _) (ihm K' w hm' h2c' hdeg' hw'))

/-- Suppressing a degree-2 vertex `r` in a 2-connected graph `H` (with `|V(H)| ≥ 4`) preserves
2-connectedness. -/
private lemma isTwoConnected_suppress_deg2
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) {r a b : W} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    (hnbr : H.neighborFinset r = {a, b}) (hcard : 3 ≤ Nat.card {x : W // x ≠ r}) :
    let V' := {x : W // x ≠ r}
    let a' : V' := ⟨a, har⟩
    let b' : V' := ⟨b, hbr⟩
    let K : SimpleGraph V' :=
      { Adj := fun x y => H.Adj x.1 y.1 ∨ (x = a' ∧ y = b') ∨ (x = b' ∧ y = a')
        symm := ⟨fun x y h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun x h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact H.loopless.irrefl x.1 h
          · exact hab (congrArg Subtype.val (h1.symm.trans h2))
          · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩ }
    IsTwoConnected K := by
  intro V' a' b' K
  refine ⟨hcard, ?_⟩
  intro c
  have hne : Nonempty ({c}ᶜ : Set V') := by
    have hcard' : 3 ≤ Fintype.card V' := by rw [← Nat.card_eq_fintype_card]; exact hcard
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V')
    by_cases huc : u = c
    · exact ⟨⟨v, by simpa [huc] using huv.symm⟩⟩
    · exact ⟨⟨u, huc⟩⟩
  refine ⟨?_⟩
  intro x y
  have hx_ne : x.1.1 ≠ c.1 := fun h => x.2 (Subtype.ext h)
  have hy_ne : y.1.1 ≠ c.1 := fun h => y.2 (Subtype.ext h)
  obtain ⟨p, hp⟩ := (h2c.2 c.1).preconnected.exists_isPath ⟨x.1.1, hx_ne⟩ ⟨y.1.1, hy_ne⟩
  have hlift : ∀ (k : ℕ) (u v : ({c.1}ᶜ : Set W))
      (q : (H.induce ({c.1}ᶜ : Set W)).Walk u v),
      q.length = k → q.IsPath → ∀ (hu : u.1 ≠ r) (hv : v.1 ≠ r),
      (K.induce ({c}ᶜ : Set V')).Reachable
        ⟨⟨u.1, hu⟩, fun h => u.2 (congrArg Subtype.val h)⟩
        ⟨⟨v.1, hv⟩, fun h => v.2 (congrArg Subtype.val h)⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u v q hlen hqp hur hvr
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ u₂ _ hadj q' =>
        by_cases hu₂r : u₂.1 = r
        · cases q' with
          | nil => exact False.elim (hvr hu₂r)
          | @cons _ u₄ _ hadj2 q'' =>
            have hu_mem : u.1 ∈ H.neighborFinset r :=
              (H.mem_neighborFinset r u.1).mpr (by simpa [hu₂r] using hadj.symm)
            have hu₄_mem : u₄.1 ∈ H.neighborFinset r :=
              (H.mem_neighborFinset r u₄.1).mpr (by simpa [hu₂r] using hadj2)
            have hu_ne_u₄ : u.1 ≠ u₄.1 := by
              have hnd := hqp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
              intro h
              exact hnd.1.2 (by rw [Subtype.ext h]; exact Walk.start_mem_support q'')
            have hu₄r : u₄.1 ≠ r := fun h => by
              have hadj_rr : H.Adj r r := by
                change H.Adj u₂.1 u₄.1 at hadj2
                rw [hu₂r, h] at hadj2
                exact hadj2
              exact H.loopless.irrefl r hadj_rr
            rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hu_mem hu₄_mem
            have hstep : (K.induce ({c}ᶜ : Set V')).Adj
                ⟨⟨u.1, hur⟩, fun h => u.2 (congrArg Subtype.val h)⟩
                ⟨⟨u₄.1, hu₄r⟩, fun h => u₄.2 (congrArg Subtype.val h)⟩ := by
              rcases hu_mem with h1 | h1 <;> rcases hu₄_mem with h4 | h4
              · exact False.elim (hu_ne_u₄ (h1.trans h4.symm))
              · exact Or.inr (Or.inl ⟨Subtype.ext h1, Subtype.ext h4⟩)
              · exact Or.inr (Or.inr ⟨Subtype.ext h1, Subtype.ext h4⟩)
              · exact False.elim (hu_ne_u₄ (h1.trans h4.symm))
            have hlt_len : q''.length < k := by
              simp only [Walk.length_cons] at hlen; omega
            exact (SimpleGraph.Adj.reachable hstep).trans
              (ih q''.length hlt_len u₄ v q'' rfl hqp.of_cons.of_cons hu₄r hvr)
        · have hstep : (K.induce ({c}ᶜ : Set V')).Adj
              ⟨⟨u.1, hur⟩, fun h => u.2 (congrArg Subtype.val h)⟩
              ⟨⟨u₂.1, hu₂r⟩, fun h => u₂.2 (congrArg Subtype.val h)⟩ := Or.inl hadj
          have hlt_len : q'.length < k := by
            simp only [Walk.length_cons] at hlen; omega
          exact (SimpleGraph.Adj.reachable hstep).trans
            (ih q'.length hlt_len u₂ v q' rfl hqp.of_cons hu₂r hvr)
  exact hlift p.length _ _ p rfl hp x.1.2 y.1.2

private lemma mem_support_exists_getVert {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {x : V} (hx : x ∈ p.support) :
    ∃ j ≤ p.length, p.getVert j = x := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, le_rfl, hx.symm⟩
  | @cons u v z h q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih hx
      exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩

private lemma getVert_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (j : ℕ) : p.getVert j ∈ p.support := by
  induction p generalizing j with
  | nil => simp
  | @cons u v z h q ih =>
    cases j with
    | zero => exact Walk.start_mem_support _
    | succ j => exact List.mem_cons_of_mem u (ih j)

private lemma isPath_getVert_inj {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  induction p generalizing i j with
  | nil => simp only [Walk.length_nil] at hi hj; omega
  | @cons u v z h q ih =>
    have huq : u ∉ q.support := ((Walk.cons_isPath_iff h q).mp hp).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at heq
        exact huq (heq ▸ getVert_mem_support q j)
    | succ i =>
      cases j with
      | zero =>
        exfalso
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at heq
        exact huq (heq.symm ▸ getVert_mem_support q i)
      | succ j =>
        exact congrArg Nat.succ (ih hp.of_cons (Nat.le_of_succ_le_succ hi)
          (Nat.le_of_succ_le_succ hj) heq)

private lemma getVert_append_left {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil =>
    simp only [Walk.length_nil] at hi
    have hi0 : i = 0 := by omega
    rw [hi0]
    simp
  | @cons u v z h p' ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih q (Nat.le_of_succ_le_succ hi)

private lemma getVert_append_right {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (t : ℕ) :
    (p.append q).getVert (p.length + t) = q.getVert t := by
  induction p with
  | nil => simp
  | @cons u v z h p' ih =>
    rw [Walk.length_cons, Nat.succ_add, Walk.cons_append]
    exact ih q

private lemma getVert_length_eq {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : p.getVert p.length = b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

private lemma takeUntil_dropUntil_indices {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) {v : V} (hv : v ∈ p.support)
    {j : ℕ} (hj : j ≤ p.length) (hvj : p.getVert j = v) :
    (p.takeUntil v hv).length = j ∧
    (∀ x ∈ (p.takeUntil v hv).support, ∃ r ≤ j, p.getVert r = x) ∧
    (∀ x ∈ (p.dropUntil v hv).support, ∃ r, j ≤ r ∧ r ≤ p.length ∧ p.getVert r = x) := by
  have hspec : (p.takeUntil v hv).append (p.dropUntil v hv) = p := p.take_spec hv
  have hlen_sum : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
    rw [← Walk.length_append, hspec]
  have hlen_le : (p.takeUntil v hv).length ≤ p.length := by omega
  have hget_t : p.getVert (p.takeUntil v hv).length = v := Walk.getVert_length_takeUntil hv
  have ht_eq : (p.takeUntil v hv).length = j :=
    isPath_getVert_inj p hp hlen_le hj (hget_t.trans hvj.symm)
  refine ⟨ht_eq, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_support_exists_getVert (p.takeUntil v hv) hx
    refine ⟨r, ht_eq ▸ hr, ?_⟩
    conv_lhs => rw [← hspec]
    rw [getVert_append_left _ _ hr]
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_support_exists_getVert (p.dropUntil v hv) hx
    refine ⟨j + s, Nat.le_add_right j s, by omega, ?_⟩
    conv_lhs => rw [← hspec]
    rw [← ht_eq, getVert_append_right]

/-- Elementary Menger 2-fan lemma: if `c` can reach `b` avoiding `d`, `d` avoiding `b`, and
at least one of `{b, d}` avoiding any other vertex `z`, then there exist two simple paths
`c → b` and `c → d` sharing only `c`. -/
private lemma menger_two_paths {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {c b d : V} (hcb : c ≠ b) (hcd : c ≠ d) (hbd : b ≠ d)
    (hr_b : (H.induce ({d}ᶜ : Set V)).Reachable ⟨c, hcd⟩ ⟨b, hbd⟩)
    (hr_d : (H.induce ({b}ᶜ : Set V)).Reachable ⟨c, hcb⟩ ⟨d, hbd.symm⟩)
    (hcut : ∀ z : V, (hzc : z ≠ c) → (hzb : z ≠ b) → (hzd : z ≠ d) →
      (H.induce ({z}ᶜ : Set V)).Reachable ⟨c, hzc.symm⟩ ⟨b, hzb.symm⟩ ∨
      (H.induce ({z}ᶜ : Set V)).Reachable ⟨c, hzc.symm⟩ ⟨d, hzd.symm⟩) :
    ∃ (p₁ : H.Walk c b) (p₂ : H.Walk c d),
      p₁.IsPath ∧ p₂.IsPath ∧ d ∉ p₁.support ∧ b ∉ p₂.support ∧
      ∀ x, x ∈ p₁.support → x ∈ p₂.support → x = c := by
  classical
  have hind : ∀ (k : ℕ) (p₁ : H.Walk c b) (p₂ : H.Walk c d),
      p₁.IsPath → p₂.IsPath → d ∉ p₁.support → b ∉ p₂.support →
      (∀ x, x ∈ p₁.support → x ∈ p₂.support → ∃ j ≤ k, p₁.getVert j = x) →
      ∃ (q₁ : H.Walk c b) (q₂ : H.Walk c d),
        q₁.IsPath ∧ q₂.IsPath ∧ d ∉ q₁.support ∧ b ∉ q₂.support ∧
        ∀ x, x ∈ q₁.support → x ∈ q₂.support → x = c := by
    intro k
    induction k with
    | zero =>
      intro p₁ p₂ hp₁ hp₂ hd1 hb2 hshared
      refine ⟨p₁, p₂, hp₁, hp₂, hd1, hb2, ?_⟩
      intro x hx1 hx2
      obtain ⟨j, hj, rfl⟩ := hshared x hx1 hx2
      have hj0 : j = 0 := by omega
      subst hj0
      exact Walk.getVert_zero p₁
    | succ k ih =>
      intro p₁ p₂ hp₁ hp₂ hd1 hb2 hshared
      by_cases hlen : k + 1 ≤ p₁.length
      · let v : V := p₁.getVert (k + 1)
        have hv_p1 : v ∈ p₁.support := getVert_mem_support p₁ (k + 1)
        by_cases hv_p2 : v ∈ p₂.support
        · have hvb : v ≠ b := fun h => hb2 (h ▸ hv_p2)
          have hvd : v ≠ d := fun h => hd1 (h ▸ hv_p1)
          have hvc : v ≠ c := fun h => by
            have heq : k + 1 = 0 :=
              isPath_getVert_inj p₁ hp₁ hlen (Nat.zero_le _) (by simpa [v, Walk.getVert_zero] using h)
            omega
          have hlt_len : k + 1 < p₁.length := by
            by_contra hge
            have heq : k + 1 = p₁.length := by omega
            exact hvb (by dsimp [v]; rw [heq, getVert_length_eq])
          -- Find the last vertex `v*` on `p₂` lying in `p₁.support`.
          obtain ⟨vstar, tail_rev, hvstar_p1, htr_path, htr_sub, htr_first⟩ :=
            takeUntil_first_hit (· ∈ p₁.support) p₂.reverse (Walk.start_mem_support p₁)
          let tail : H.Walk vstar d := tail_rev.reverse
          have htail_path : tail.IsPath := htr_path.reverse
          have htail_sub_p2 : ∀ x ∈ tail.support, x ∈ p₂.support := fun x hx => by
            have hx' : x ∈ tail_rev.support := by simpa [tail, Walk.support_reverse] using hx
            have := htr_sub x hx'
            simpa [Walk.support_reverse] using this
          have htail_only : ∀ x ∈ tail.support, x ∈ p₁.support → x = vstar := by
            intro x hxt hxp1
            by_contra hne
            have hx' : x ∈ tail_rev.support := by simpa [tail, Walk.support_reverse] using hxt
            exact htr_first x hx' hne hxp1
          have hb_not_tail : b ∉ tail.support := fun h => hb2 (htail_sub_p2 b h)
          have hvstar_p2 : vstar ∈ p₂.support := htail_sub_p2 vstar (Walk.start_mem_support tail)
          obtain ⟨jstar, hjstar_le, hvstar_j⟩ := hshared vstar hvstar_p1 hvstar_p2
          by_cases hvstar_eq : vstar = v
          · -- `tail` goes from `v` to `d` and meets `p₁` ONLY at `v`.
            subst hvstar_eq
            -- Apply `hcut` to `v` to get a walk `R0` in `H - v` from `c` to `b` or `d`.
            let Left : Set V := {x | ∃ j ≤ k, p₁.getVert j = x}
            let Right : Set V :=
              {x | (∃ m, k + 1 < m ∧ m ≤ p₁.length ∧ p₁.getVert m = x) ∨
                (x ∈ tail.support ∧ x ≠ v)}
            have hc_Left : c ∈ Left := ⟨0, Nat.zero_le _, Walk.getVert_zero p₁⟩
            have hv_not_Left : v ∉ Left := by
              rintro ⟨j, hj, hjeq⟩
              have := isPath_getVert_inj p₁ hp₁ (by omega) hlen hjeq
              omega
            have hv_not_Right : v ∉ Right := by
              rintro (⟨m, hm1, hm2, hmeq⟩ | ⟨_, hne⟩)
              · have := isPath_getVert_inj p₁ hp₁ hm2 hlen hmeq
                omega
              · exact hne rfl
            have hLR_disj : ∀ x, x ∈ Left → x ∈ Right → False := by
              rintro x ⟨j, hj, rfl⟩ (⟨m, hm1, hm2, hmeq⟩ | ⟨hxt, hxv⟩)
              · have := isPath_getVert_inj p₁ hp₁ (by omega) hm2 hmeq.symm
                omega
              · exact hxv (htail_only _ hxt (getVert_mem_support p₁ j))
            have hb_Right : b ∈ Right :=
              Or.inl ⟨p₁.length, hlt_len, le_rfl, getVert_length_eq p₁⟩
            have hd_Right : d ∈ Right := Or.inr ⟨Walk.end_mem_support tail, hvd.symm⟩
            have hex_R0 : ∃ (t : V) (R0 : H.Walk c t), t ∈ Right ∧ v ∉ R0.support := by
              let f : H.induce ({v}ᶜ : Set V) ↪g H := Embedding.induce ({v}ᶜ : Set V)
              rcases hcut v hvc hvb hvd with hr | hr
              · obtain ⟨q⟩ := hr
                have hv_not : v ∉ (q.map f.toHom).support := by
                  rw [Walk.support_map, List.mem_map]
                  rintro ⟨x, _, hx⟩
                  exact x.2 hx
                exact ⟨b, q.map f.toHom, hb_Right, hv_not⟩
              · obtain ⟨q⟩ := hr
                have hv_not : v ∉ (q.map f.toHom).support := by
                  rw [Walk.support_map, List.mem_map]
                  rintro ⟨x, _, hx⟩
                  exact x.2 hx
                exact ⟨d, q.map f.toHom, hd_Right, hv_not⟩
            rcases hex_R0 with ⟨t, R0, htR, hv_not_R0⟩
            obtain ⟨w, R1, hwR, _, hR1_sub, hR1_first⟩ :=
              takeUntil_first_hit (· ∈ Right) R0 htR
            obtain ⟨u, R2, huL, hR2_path, hR2_sub, hR2_first⟩ :=
              takeUntil_first_hit (· ∈ Left) R1.reverse hc_Left
            let R : H.Walk u w := R2.reverse
            have hR_path : R.IsPath := hR2_path.reverse
            have hR_sub_R1 : ∀ x ∈ R.support, x ∈ R1.support := fun x hx => by
              have hx' : x ∈ R2.support := by simpa [R, Walk.support_reverse] using hx
              have := hR2_sub x hx'
              simpa [Walk.support_reverse] using this
            have hv_not_R : v ∉ R.support := fun h => hv_not_R0 (hR1_sub v (hR_sub_R1 v h))
            have hR_only_L : ∀ x ∈ R.support, x ∈ Left → x = u := by
              intro x hxR hxL
              by_contra hne
              have hx' : x ∈ R2.support := by simpa [R, Walk.support_reverse] using hxR
              exact hR2_first x hx' hne hxL
            have hR_only_R : ∀ x ∈ R.support, x ∈ Right → x = w := by
              intro x hxR hxR'
              by_contra hne
              exact hR1_first x (hR_sub_R1 x hxR) hne hxR'
            rcases huL with ⟨j₀, hj₀_le, hu_eq⟩
            have hu_p1 : u ∈ p₁.support := hu_eq ▸ getVert_mem_support p₁ j₀
            obtain ⟨htu_len, htu_in, _⟩ :=
              takeUntil_dropUntil_indices p₁ hp₁ hu_p1 (by omega) hu_eq
            have htu_path : (p₁.takeUntil u hu_p1).IsPath :=
              Walk.isPath_of_isSubwalk (Walk.isSubwalk_takeUntil p₁ hu_p1) hp₁
            have htu_Left : ∀ x ∈ (p₁.takeUntil u hu_p1).support, x ∈ Left := fun x hx => by
              obtain ⟨r, hr, rfl⟩ := htu_in x hx
              exact ⟨r, by omega, rfl⟩
            rcases hwR with ⟨m, hm1, hm2, hw_eq⟩ | ⟨hw_tail, hw_nev⟩
            · -- Branch B: `w = p₁.getVert m` with `m > k + 1`.
              have hw_p1 : w ∈ p₁.support := hw_eq ▸ getVert_mem_support p₁ m
              obtain ⟨_, _, hdw_in⟩ := takeUntil_dropUntil_indices p₁ hp₁ hw_p1 hm2 hw_eq
              have hdw_path : (p₁.dropUntil w hw_p1).IsPath :=
                Walk.isPath_of_isSubwalk (Walk.isSubwalk_dropUntil p₁ hw_p1) hp₁
              have hdw_Right : ∀ x ∈ (p₁.dropUntil w hw_p1).support, x ∈ Right := fun x hx => by
                obtain ⟨r, hr1, hr2, rfl⟩ := hdw_in x hx
                exact Or.inl ⟨r, by omega, hr2, rfl⟩
              have hR_dw : (R.append (p₁.dropUntil w hw_p1)).IsPath := by
                refine isPath_append_of_inter_singleton R (p₁.dropUntil w hw_p1) hR_path hdw_path ?_
                intro x hxR hxdw
                exact hR_only_R x hxR (hdw_Right x hxdw)
              let p₁' : H.Walk c b := (p₁.takeUntil u hu_p1).append (R.append (p₁.dropUntil w hw_p1))
              have hp₁'_path : p₁'.IsPath := by
                refine isPath_append_of_inter_singleton (p₁.takeUntil u hu_p1)
                  (R.append (p₁.dropUntil w hw_p1)) htu_path hR_dw ?_
                intro x hxtu hxrest
                rw [Walk.mem_support_append_iff] at hxrest
                rcases hxrest with hxR | hxdw
                · exact hR_only_L x hxR (htu_Left x hxtu)
                · exact False.elim (hLR_disj x (htu_Left x hxtu) (hdw_Right x hxdw))
              have hd_not_p1' : d ∉ p₁'.support := by
                intro hd
                rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hd
                rcases hd with h1 | h2 | h3
                · exact hd1 (Walk.support_takeUntil_subset_support p₁ hu_p1 h1)
                · have hdw_eq : d = w := hR_only_R d h2 hd_Right
                  exact hd1 (hdw_eq ▸ hw_p1)
                · exact hd1 (Walk.support_dropUntil_subset_support p₁ hw_p1 h3)
              -- Define `p₂' := (p₁.takeUntil v) ++ tail`.
              obtain ⟨_, htv_in, _⟩ := takeUntil_dropUntil_indices p₁ hp₁ hv_p1 hlen rfl
              have htv_path : (p₁.takeUntil v hv_p1).IsPath :=
                Walk.isPath_of_isSubwalk (Walk.isSubwalk_takeUntil p₁ hv_p1) hp₁
              let p₂' : H.Walk c d := (p₁.takeUntil v hv_p1).append tail
              have hp₂'_path : p₂'.IsPath := by
                refine isPath_append_of_inter_singleton (p₁.takeUntil v hv_p1) tail
                  htv_path htail_path ?_
                intro x hxtv hxt
                exact htail_only x hxt (Walk.support_takeUntil_subset_support p₁ hv_p1 hxtv)
              have hb_not_p2' : b ∉ p₂'.support := by
                intro hb
                rw [Walk.mem_support_append_iff] at hb
                rcases hb with h1 | h2
                · obtain ⟨r, hr, hreq⟩ := htv_in b h1
                  have := isPath_getVert_inj p₁ hp₁ (by omega) le_rfl
                    (hreq.trans (getVert_length_eq p₁).symm)
                  omega
                · exact hb_not_tail h2
              have hshared' : ∀ x, x ∈ p₁'.support → x ∈ p₂'.support → ∃ j ≤ k, p₁'.getVert j = x := by
                intro x hx1 hx2
                have hx2_in : x ∈ Left ∨ x = v ∨ (x ∈ tail.support ∧ x ≠ v) := by
                  rw [Walk.mem_support_append_iff] at hx2
                  rcases hx2 with htv | hxt
                  · obtain ⟨r, hr, rfl⟩ := htv_in x htv
                    by_cases hrk : r ≤ k
                    · exact Or.inl ⟨r, hrk, rfl⟩
                    · have hr_eq : r = k + 1 := by omega
                      exact Or.inr (Or.inl (by subst hr_eq; rfl))
                  · by_cases hxv : x = v
                    · exact Or.inr (Or.inl hxv)
                    · exact Or.inr (Or.inr ⟨hxt, hxv⟩)
                have hx_in_tu : x ∈ (p₁.takeUntil u hu_p1).support := by
                  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hx1
                  rcases hx1 with htu | hR | hdw
                  · exact htu
                  · rcases hx2_in with hL | hxv | ⟨hxt, hxv⟩
                    · have hxu : x = u := hR_only_L x hR hL
                      rw [hxu]
                      exact Walk.end_mem_support _
                    · exact False.elim (hv_not_R (hxv ▸ hR))
                    · have hxw : x = w := hR_only_R x hR (Or.inr ⟨hxt, hxv⟩)
                      exact False.elim (hxv (htail_only x hxt (hxw ▸ hw_p1)))
                  · rcases hx2_in with hL | hxv | ⟨hxt, hxv⟩
                    · exact False.elim (hLR_disj x hL (hdw_Right x hdw))
                    · exact False.elim (hv_not_Right (hdw_Right v (hxv ▸ hdw)))
                    · exact False.elim (hxv (htail_only x hxt
                        (Walk.support_dropUntil_subset_support p₁ hw_p1 hdw)))
                obtain ⟨r, hr, rfl⟩ := mem_support_exists_getVert (p₁.takeUntil u hu_p1) hx_in_tu
                refine ⟨r, by omega, ?_⟩
                dsimp only [p₁']
                rw [getVert_append_left _ _ hr]
              exact ih p₁' p₂' hp₁'_path hp₂'_path hd_not_p1' hb_not_p2' hshared'
            · -- Branch A: `w ∈ tail.support ∧ w ≠ v`.
              have hdt_path : (tail.dropUntil w hw_tail).IsPath :=
                Walk.isPath_of_isSubwalk (Walk.isSubwalk_dropUntil tail hw_tail) htail_path
              have hv_not_dt : v ∉ (tail.dropUntil w hw_tail).support := by
                intro hvdt
                obtain ⟨j_w, hjw_le, hw_j⟩ := mem_support_exists_getVert tail hw_tail
                obtain ⟨_, _, hdt_idx⟩ := takeUntil_dropUntil_indices tail htail_path hw_tail hjw_le hw_j
                obtain ⟨r, hr1, hr2, hreq⟩ := hdt_idx v hvdt
                have hr0 : r = 0 := isPath_getVert_inj tail htail_path hr2 (Nat.zero_le _)
                  (hreq.trans (Walk.getVert_zero tail).symm)
                have hjw0 : j_w = 0 := by omega
                rw [hjw0, Walk.getVert_zero] at hw_j
                exact hw_nev hw_j.symm
              have hdt_Right : ∀ x ∈ (tail.dropUntil w hw_tail).support, x ∈ Right := fun x hx =>
                Or.inr ⟨Walk.support_dropUntil_subset_support tail hw_tail hx,
                  fun h => hv_not_dt (h ▸ hx)⟩
              have hR_dt : (R.append (tail.dropUntil w hw_tail)).IsPath := by
                refine isPath_append_of_inter_singleton R (tail.dropUntil w hw_tail) hR_path hdt_path ?_
                intro x hxR hxdt
                exact hR_only_R x hxR (hdt_Right x hxdt)
              let p₂' : H.Walk c d := (p₁.takeUntil u hu_p1).append (R.append (tail.dropUntil w hw_tail))
              have hp₂'_path : p₂'.IsPath := by
                refine isPath_append_of_inter_singleton (p₁.takeUntil u hu_p1)
                  (R.append (tail.dropUntil w hw_tail)) htu_path hR_dt ?_
                intro x hxtu hxrest
                rw [Walk.mem_support_append_iff] at hxrest
                rcases hxrest with hxR | hxdt
                · exact hR_only_L x hxR (htu_Left x hxtu)
                · exact False.elim (hLR_disj x (htu_Left x hxtu) (hdt_Right x hxdt))
              have hb_not_p2' : b ∉ p₂'.support := by
                intro hb
                rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hb
                rcases hb with h1 | h2 | h3
                · exact hLR_disj b (htu_Left b h1) hb_Right
                · have hbw : b = w := hR_only_R b h2 hb_Right
                  exact hb_not_tail (hbw ▸ hw_tail)
                · exact hb_not_tail (Walk.support_dropUntil_subset_support tail hw_tail h3)
              have hshared' : ∀ x, x ∈ p₁.support → x ∈ p₂'.support → ∃ j ≤ k, p₁.getVert j = x := by
                intro x hx1 hx2
                rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hx2
                rcases hx2 with htu | hR | hdt
                · obtain ⟨r, hr, rfl⟩ := htu_in x htu
                  exact ⟨r, by omega, rfl⟩
                · obtain ⟨r, hr, rfl⟩ := mem_support_exists_getVert p₁ hx1
                  by_cases hrk : r ≤ k
                  · exact ⟨r, hrk, rfl⟩
                  · by_cases hr_eq : r = k + 1
                    · exact False.elim (hv_not_R (by simpa [v, hr_eq] using hR))
                    · have hxw : p₁.getVert r = w :=
                        hR_only_R _ hR (Or.inl ⟨r, by omega, hr, rfl⟩)
                      exact False.elim (hw_nev (htail_only w hw_tail (hxw ▸ hx1)))
                · have hxt := Walk.support_dropUntil_subset_support tail hw_tail hdt
                  have hxv := htail_only x hxt hx1
                  exact False.elim (hv_not_dt (hxv ▸ hdt))
              exact ih p₁ p₂' hp₁ hp₂'_path hd1 hb_not_p2' hshared'
          · -- `vstar ≠ v`, so `jstar ≤ k`; shortcut `p₂` via `p₁.takeUntil vstar ++ tail`.
            have hjstar_le_k : jstar ≤ k := by
              by_contra hgt
              have heq : jstar = k + 1 := by omega
              exact hvstar_eq (hvstar_j.symm.trans (by rw [heq]))
            obtain ⟨_, htvs_in, _⟩ :=
              takeUntil_dropUntil_indices p₁ hp₁ hvstar_p1 (by omega) hvstar_j
            have htvs_path : (p₁.takeUntil vstar hvstar_p1).IsPath :=
              Walk.isPath_of_isSubwalk (Walk.isSubwalk_takeUntil p₁ hvstar_p1) hp₁
            let p₂' : H.Walk c d := (p₁.takeUntil vstar hvstar_p1).append tail
            have hp₂'_path : p₂'.IsPath := by
              refine isPath_append_of_inter_singleton (p₁.takeUntil vstar hvstar_p1) tail
                htvs_path htail_path ?_
              intro x hxtvs hxt
              exact htail_only x hxt (Walk.support_takeUntil_subset_support p₁ hvstar_p1 hxtvs)
            have hb_not_p2' : b ∉ p₂'.support := by
              intro hb
              rw [Walk.mem_support_append_iff] at hb
              rcases hb with h1 | h2
              · obtain ⟨r, hr, hreq⟩ := htvs_in b h1
                have := isPath_getVert_inj p₁ hp₁ (by omega) le_rfl
                  (hreq.trans (getVert_length_eq p₁).symm)
                omega
              · exact hb_not_tail h2
            have hshared' : ∀ x, x ∈ p₁.support → x ∈ p₂'.support → ∃ j ≤ k, p₁.getVert j = x := by
              intro x hx1 hx2
              rw [Walk.mem_support_append_iff] at hx2
              rcases hx2 with h1 | h2
              · obtain ⟨r, hr, rfl⟩ := htvs_in x h1
                exact ⟨r, by omega, rfl⟩
              · have hxv := htail_only x h2 hx1
                exact ⟨jstar, hjstar_le_k, hvstar_j.trans hxv.symm⟩
            exact ih p₁ p₂' hp₁ hp₂'_path hd1 hb_not_p2' hshared'
        · -- `v ∉ p₂.support`: every shared vertex already has index `≤ k`.
          refine ih p₁ p₂ hp₁ hp₂ hd1 hb2 ?_
          intro x hx1 hx2
          obtain ⟨j, hj, hjeq⟩ := hshared x hx1 hx2
          by_cases hjk : j ≤ k
          · exact ⟨j, hjk, hjeq⟩
          · have hjeq' : j = k + 1 := by omega
            subst hjeq'
            exact False.elim (hv_p2 (by change p₁.getVert (k + 1) ∈ p₂.support; rw [hjeq]; exact hx2))
      · -- `p₁.length ≤ k`: every shared vertex has index `≤ k`.
        refine ih p₁ p₂ hp₁ hp₂ hd1 hb2 ?_
        intro x hx1 _
        obtain ⟨j, hj, rfl⟩ := mem_support_exists_getVert p₁ hx1
        exact ⟨j, by omega, rfl⟩
  -- Build initial `p₁ : c → b` avoiding `d`, and `p₂ : c → d` avoiding `b`.
  obtain ⟨q₁, hq₁⟩ := hr_b.exists_isPath
  obtain ⟨q₂, hq₂⟩ := hr_d.exists_isPath
  let fd : H.induce ({d}ᶜ : Set V) ↪g H := Embedding.induce ({d}ᶜ : Set V)
  let fb : H.induce ({b}ᶜ : Set V) ↪g H := Embedding.induce ({b}ᶜ : Set V)
  have hp₁_path0 : (q₁.map fd.toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hq₁.support_nodup.map fd.injective
  have hd_not0 : d ∉ (q₁.map fd.toHom).support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨x, _, hx⟩
    exact x.2 hx
  have hp₂_path0 : (q₂.map fb.toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hq₂.support_nodup.map fb.injective
  have hb_not0 : b ∉ (q₂.map fb.toHom).support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨x, _, hx⟩
    exact x.2 hx
  let p₁ : H.Walk c b := q₁.map fd.toHom
  let p₂ : H.Walk c d := q₂.map fb.toHom
  exact hind p₁.length p₁ p₂ hp₁_path0 hp₂_path0 hd_not0 hb_not0
    (fun x hx1 _ => mem_support_exists_getVert p₁ hx1)

/-- Step 4 (Splitting off): if a degree-3 vertex `u` has neighbors `a, b, c` with `w(ua) = w(ub)`
and `¬ K.Adj a b`, then `deg(c) = 3`. -/
private lemma splitting_off
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3)
    (ihV : ∀ (W : Type) [Fintype W] [DecidableEq W] (M : SimpleGraph W) [DecidableRel M.Adj]
      (wM : Sym2 W → ZMod 3), Fintype.card W < Fintype.card V → IsTwoConnected M →
      (∀ x : W, 3 ≤ M.degree x) → (∀ x y : W, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (h3c : IsThreeConnected K) (h5 : 5 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 3 ≤ K.degree v) (hw : ∀ x y : V, K.Adj x y → w s(x, y) ≠ 0)
    (hno : ¬ HasZeroWeightCycle K w)
    {u a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnbr : K.neighborFinset u = {a, b, c})
    {s : ZMod 3} (hwa : w s(u, a) = s) (hwb : w s(u, b) = s) (hno_ab : ¬ K.Adj a b) :
    K.degree c = 3 := by
  classical
  have hua : K.Adj u a := (K.mem_neighborFinset u a).mp (by rw [hnbr]; simp)
  have hub : K.Adj u b := (K.mem_neighborFinset u b).mp (by rw [hnbr]; simp)
  have huc : K.Adj u c := (K.mem_neighborFinset u c).mp (by rw [hnbr]; simp)
  have hs0 : s ≠ 0 := hwa ▸ hw u a hua
  have h2s0 : 2 * s ≠ 0 := by
    have hz : ∀ x : ZMod 3, x ≠ 0 → 2 * x ≠ 0 := by decide
    exact hz s hs0
  have hdegc_ge : 3 ≤ K.degree c := hdeg c
  by_contra hne3
  have hc4 : 4 ≤ K.degree c := by omega
  let V' := {x : V // x ≠ u}
  let a' : V' := ⟨a, hua.ne.symm⟩
  let b' : V' := ⟨b, hub.ne.symm⟩
  let c' : V' := ⟨c, huc.ne.symm⟩
  let K' : SimpleGraph V' :=
    { Adj := fun x y => K.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a, b)
      symm := ⟨fun x y h => by
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by simpa [Sym2.eq_swap] using h)⟩
      loopless := ⟨fun x h => by
        rcases h with h | h
        · exact K.loopless.irrefl x.1 h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hab (h1.symm.trans h2)
          · exact hab (h2.symm.trans h1)⟩ }
  let w' : Sym2 V' → ZMod 3 := fun e =>
    if e = s(a', b') then 2 * s else w (Sym2.map Subtype.val e)
  have hw' : ∀ x y : V', K'.Adj x y → w' s(x, y) ≠ 0 := by
    intro x y hxy
    dsimp [w']
    split_ifs with he
    · exact h2s0
    · rcases hxy with h | h
      · exact hw x.1 y.1 h
      · exfalso
        apply he
        rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hcard_lt : Fintype.card V' < Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have hdeg' : ∀ v : V', 3 ≤ K'.degree v := by
    intro v
    by_cases hvc : v = c'
    · subst hvc
      have hsub : (Finset.univ.filter fun y : V' => y.1 ∈ (K.neighborFinset c).erase u) ⊆
          K'.neighborFinset c' := by
        intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
        rw [SimpleGraph.mem_neighborFinset]
        exact Or.inl hy.2.2
      have hcard_f : (Finset.univ.filter fun y : V' => y.1 ∈ (K.neighborFinset c).erase u).card =
          ((K.neighborFinset c).erase u).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy; exact (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
        · intro y hy
          have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
          exact ⟨⟨y, hyu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [hcard_f, Finset.card_erase_of_mem ((K.mem_neighborFinset c u).mpr huc.symm)] at hle
      change 3 ≤ (K'.neighborFinset c').card
      change 4 ≤ (K.neighborFinset c).card at hc4
      omega
    · have hcard_eq : (K'.neighborFinset v).card = (K.neighborFinset v.1).card := by
        refine Finset.card_bij (fun y _ => if s(v.1, y.1) = s(a, b) then u else y.1) ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          split_ifs with he
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ hua.symm
            · exact h1 ▸ hub.symm
          · rcases hy with h | h
            · exact h
            · exact False.elim (he h)
        · intro y₁ _ y₂ _ heq
          by_cases h1 : s(v.1, y₁.1) = s(a, b) <;> by_cases h2 : s(v.1, y₂.1) = s(a, b)
          · rw [Sym2.eq_iff] at h1 h2
            rcases h1 with ⟨hv1, hy1⟩ | ⟨hv1, hy1⟩ <;> rcases h2 with ⟨hv2, hy2⟩ | ⟨hv2, hy2⟩
            · exact Subtype.ext (hy1.trans hy2.symm)
            · exact False.elim (hab (hv1.symm.trans hv2))
            · exact False.elim (hab (hv2.symm.trans hv1))
            · exact Subtype.ext (hy1.trans hy2.symm)
          · simp only [h1, h2, ↓reduceIte] at heq; exact False.elim (y₂.2 heq.symm)
          · simp only [h1, h2, ↓reduceIte] at heq; exact False.elim (y₁.2 heq)
          · simp only [h1, h2, ↓reduceIte] at heq; exact Subtype.ext heq
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyu : y = u
          · rw [hyu] at hy
            have hv_mem : v.1 ∈ K.neighborFinset u := (K.mem_neighborFinset u v.1).mpr hy.symm
            rw [hnbr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with hva | hvb | hvc'
            · refine ⟨b', ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact Or.inr (by dsimp only [b']; rw [hva])
              · dsimp only [b']; rw [hva, if_pos rfl, hyu]
            · refine ⟨a', ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact Or.inr (by dsimp only [a']; rw [hvb, Sym2.eq_swap])
              · dsimp only [a']; rw [hvb, Sym2.eq_swap, if_pos rfl, hyu]
            · exact False.elim (hvc (Subtype.ext hvc'))
          · refine ⟨⟨y, hyu⟩, ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset]; exact Or.inl hy
            · have hne : s(v.1, y) ≠ s(a, b) := by
                intro heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hno_ab (h1 ▸ h2 ▸ hy)
                · exact hno_ab (h1 ▸ h2 ▸ hy.symm)
              simp [hne]
      change 3 ≤ (K'.neighborFinset v).card
      rw [hcard_eq]
      exact hdeg v.1
  have h2c' : IsTwoConnected K' := by
    have hcard3 : 3 ≤ Nat.card V' := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    refine ⟨hcard3, ?_⟩
    intro z
    have hne : Nonempty ({z}ᶜ : Set V') := by
      have hc' : 3 ≤ Fintype.card V' := by simpa [Nat.card_eq_fintype_card] using hcard3
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V')
      by_cases hxz : x = z
      · exact ⟨⟨y, by simpa [hxz] using hxy.symm⟩⟩
      · exact ⟨⟨x, hxz⟩⟩
    refine ⟨?_⟩
    intro x y
    have hconn := h3c.2 u z.1
    have hx_in : x.1.1 ∈ ({u, z.1}ᶜ : Set V) := by
      rintro (h | h)
      · exact x.1.2 h
      · exact x.2 (Subtype.ext h)
    have hy_in : y.1.1 ∈ ({u, z.1}ᶜ : Set V) := by
      rintro (h | h)
      · exact y.1.2 h
      · exact y.2 (Subtype.ext h)
    obtain ⟨q⟩ := hconn.preconnected ⟨x.1.1, hx_in⟩ ⟨y.1.1, hy_in⟩
    let g : K.induce ({u, z.1}ᶜ : Set V) →g K'.induce ({z}ᶜ : Set V') :=
      ⟨fun t => ⟨⟨t.1, fun h => t.2 (Or.inl h)⟩, fun h => t.2 (Or.inr (congrArg Subtype.val h))⟩,
        fun h => Or.inl h⟩
    exact ⟨q.map g⟩
  obtain ⟨v₀, cyc, hcyc, hcw⟩ := ihV V' K' w' hcard_lt h2c' hdeg' hw'
  by_cases hab_mem : s(a', b') ∈ cyc.edges
  · obtain ⟨p, hp, hplen, hnotab, hpw, _⟩ :=
      extract_path_of_mem_edges_isCycle (w := w') cyc hcyc hab_mem
    have hp_K : ∀ x y : V', s(x, y) ∈ p.edges → (K.induce {x : V | x ≠ u}).Adj x y := by
      intro x y hxy
      rcases p.adj_of_mem_edges hxy with h | h
      · exact h
      · exfalso
        apply hnotab
        have heq : s(a', b') = s(x, y) := by
          rw [Sym2.eq_iff] at h ⊢
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
        exact heq ▸ hxy
    let pK0 : (K.induce {x : V | x ≠ u}).Walk b' a' := transferWalk p hp_K
    let f : K.induce {x : V | x ≠ u} ↪g K := Embedding.induce {x : V | x ≠ u}
    have hpK_path0 : (pK0.map f.toHom).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]
      exact (transferWalk_isPath p hp_K hp).support_nodup.map f.injective
    have hu_not_pK0 : u ∉ (pK0.map f.toHom).support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨x, _, hx⟩
      exact x.2 hx
    have hpw_eq0 : walkWeight w (pK0.map f.toHom) = walkWeight w' p := by
      rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
      congr 1
      apply List.map_congr_left
      intro e he
      dsimp [w', f]
      rw [if_neg (fun h : e = s(a', b') => hnotab (h ▸ he))]
      rfl
    let pK : K.Walk b a := pK0.map f.toHom
    have hu_not_pK : u ∉ pK.support := hu_not_pK0
    let qK : K.Walk a b := Walk.cons hua.symm (Walk.cons hub Walk.nil)
    have hqK_path : qK.IsPath := by
      rw [Walk.isPath_def]; simp [qK, hua.ne.symm, hub.ne, hab]
    have hdisj : ∀ x, x ∈ pK.reverse.support → x ∈ qK.support → x = a ∨ x = b := by
      intro x hxp hxq
      simp only [qK, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hxq
      rcases hxq with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (hu_not_pK (by simpa [Walk.support_reverse] using hxp))
      · exact Or.inr rfl
    have hlen_ge3 : 3 ≤ pK.reverse.length + qK.length := by
      have : pK.length = p.length := by
        change (pK0.map f.toHom).length = p.length
        rw [Walk.length_map, transferWalk_length]
      rw [Walk.length_reverse, this]
      simp only [qK, Walk.length_cons, Walk.length_nil]
      omega
    apply hno
    refine ⟨a, pK.reverse.append qK.reverse,
      isCycle_append_reverse_of_internally_disjoint pK.reverse qK hpK_path0.reverse hqK_path
        hdisj hlen_ge3, ?_⟩
    rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse]
    have hqw : walkWeight w qK = 2 * s := by
      simp only [qK, walkWeight_cons, walkWeight_nil, add_zero]
      rw [Sym2.eq_swap, hwa, hwb]; ring
    have hwp : walkWeight w pK = walkWeight w' p := hpw_eq0
    have hwab : w' s(a', b') = 2 * s := by simp [w']
    rw [hwp, hqw, add_comm]
    rw [hwab] at hpw
    exact hpw.symm.trans hcw
  · have hcyc_K : ∀ x y : V', s(x, y) ∈ cyc.edges → (K.induce {x : V | x ≠ u}).Adj x y := by
      intro x y hxy
      rcases cyc.adj_of_mem_edges hxy with h | h
      · exact h
      · exfalso
        apply hab_mem
        have heq : s(a', b') = s(x, y) := by
          rw [Sym2.eq_iff] at h ⊢
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
          · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
        exact heq ▸ hxy
    let cK0 : (K.induce {x : V | x ≠ u}).Walk v₀ v₀ := transferWalk cyc hcyc_K
    let f : K.induce {x : V | x ≠ u} ↪g K := Embedding.induce {x : V | x ≠ u}
    apply hno
    refine ⟨f.toHom v₀, cK0.map f.toHom,
      isCycle_map_of_injective f.toHom f.injective (transferWalk_isCycle cyc hcyc_K hcyc), ?_⟩
    have hcw_eq : walkWeight w (cK0.map f.toHom) = walkWeight w' cyc := by
      rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
      congr 1
      apply List.map_congr_left
      intro e he
      dsimp [w', f]
      rw [if_neg (fun h : e = s(a', b') => hab_mem (h ▸ he))]
      rfl
    rw [hcw_eq]
    exact hcw

/-- Shared structural properties (vertex count drop, min degree ≥ 3, 2-connectedness) for deleting
two adjacent degree-3 vertices `u, c` (`N(u) = {a, b, c}`, `N(c) = {u, p, q}`, `s(a, b) ≠ s(p, q)`,
`¬ K.Adj a b`, `¬ K.Adj p q`) and adding edges `ab` and `pq`. Used in both `double_splitting_off`
and `all_t_triangle_killing`. -/
private lemma doubleSplit_props
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (h3c : IsThreeConnected K) (h5 : 5 ≤ Fintype.card V) (hdeg : ∀ v : V, 3 ≤ K.degree v)
    {u c a b p q : V} (huc : K.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u)
    (hnbr_u : K.neighborFinset u = {a, b, c}) (hnbr_c : K.neighborFinset c = {u, p, q})
    (hno_ab : ¬ K.Adj a b) (hno_pq : ¬ K.Adj p q) (hne_edges : s(a, b) ≠ s(p, q)) :
    let V'' := {x : V // x ≠ u ∧ x ≠ c}
    let K'' : SimpleGraph V'' :=
      { Adj := fun x y => K.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a, b) ∨ s(x.1, y.1) = s(p, q)
        symm := ⟨fun x y h => by
          rcases h with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl (by simpa [Sym2.eq_swap] using h))
          · exact Or.inr (Or.inr (by simpa [Sym2.eq_swap] using h))⟩
        loopless := ⟨fun x h => by
          rcases h with h | h | h
          · exact K.loopless.irrefl x.1 h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hab (h1.symm.trans h2)
            · exact hab (h2.symm.trans h1)
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hpq (h1.symm.trans h2)
            · exact hpq (h2.symm.trans h1)⟩ }
    Fintype.card V'' < Fintype.card V ∧
    (∀ v : V'', 3 ≤ K''.degree v) ∧
    IsTwoConnected K'' := by
  classical
  intro V'' K''
  have hua : K.Adj u a := (K.mem_neighborFinset u a).mp (by rw [hnbr_u]; simp)
  have hub : K.Adj u b := (K.mem_neighborFinset u b).mp (by rw [hnbr_u]; simp)
  have hcp : K.Adj c p := (K.mem_neighborFinset c p).mp (by rw [hnbr_c]; simp)
  have hcq : K.Adj c q := (K.mem_neighborFinset c q).mp (by rw [hnbr_c]; simp)
  let a'' : V'' := ⟨a, hua.ne.symm, hac⟩
  let b'' : V'' := ⟨b, hub.ne.symm, hbc⟩
  let p'' : V'' := ⟨p, hpu, hcp.ne.symm⟩
  let q'' : V'' := ⟨q, hqu, hcq.ne.symm⟩
  have hcard_V'' : Fintype.card V'' = Fintype.card V - 2 := by
    have h1 : Fintype.card V'' = (Finset.univ.filter fun x : V => x ≠ u ∧ x ≠ c).card :=
      Fintype.card_subtype _
    have h2 : (Finset.univ.filter fun x : V => x ≠ u ∧ x ≠ c) =
        ((Finset.univ : Finset V).erase u).erase c := by
      ext x; simp [and_comm]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huc.ne.symm, Finset.mem_univ c⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  have hcard_lt : Fintype.card V'' < Fintype.card V := by omega
  have hdeg'' : ∀ v : V'', 3 ≤ K''.degree v := by
    intro v
    have hcard_eq : (K''.neighborFinset v).card = (K.neighborFinset v.1).card := by
      refine Finset.card_bij
        (fun y _ => if s(v.1, y.1) = s(a, b) then u
          else if s(v.1, y.1) = s(p, q) then c else y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        split_ifs with h1 h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨hv1, _⟩ | ⟨hv1, _⟩
          · exact hv1 ▸ hua.symm
          · exact hv1 ▸ hub.symm
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨hv2, _⟩ | ⟨hv2, _⟩
          · exact hv2 ▸ hcp.symm
          · exact hv2 ▸ hcq.symm
        · rcases hy with h | h | h
          · exact h
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
      · intro y₁ _ y₂ _ heq
        by_cases ha1 : s(v.1, y₁.1) = s(a, b) <;> by_cases ha2 : s(v.1, y₂.1) = s(a, b)
        · rw [Sym2.eq_iff] at ha1 ha2
          rcases ha1 with ⟨hv1, hy1⟩ | ⟨hv1, hy1⟩ <;> rcases ha2 with ⟨hv2, hy2⟩ | ⟨hv2, hy2⟩
          · exact Subtype.ext (hy1.trans hy2.symm)
          · exact False.elim (hab (hv1.symm.trans hv2))
          · exact False.elim (hab (hv2.symm.trans hv1))
          · exact Subtype.ext (hy1.trans hy2.symm)
        · simp only [ha1, ha2, ↓reduceIte] at heq
          split_ifs at heq
          · exact False.elim (huc.ne heq)
          · exact False.elim (y₂.2.1 heq.symm)
        · simp only [ha1, ha2, ↓reduceIte] at heq
          split_ifs at heq
          · exact False.elim (huc.ne heq.symm)
          · exact False.elim (y₁.2.1 heq)
        · simp only [ha1, ha2, ↓reduceIte] at heq
          by_cases hp1 : s(v.1, y₁.1) = s(p, q) <;> by_cases hp2 : s(v.1, y₂.1) = s(p, q)
          · rw [Sym2.eq_iff] at hp1 hp2
            rcases hp1 with ⟨hv1, hy1⟩ | ⟨hv1, hy1⟩ <;> rcases hp2 with ⟨hv2, hy2⟩ | ⟨hv2, hy2⟩
            · exact Subtype.ext (hy1.trans hy2.symm)
            · exact False.elim (hpq (hv1.symm.trans hv2))
            · exact False.elim (hpq (hv2.symm.trans hv1))
            · exact Subtype.ext (hy1.trans hy2.symm)
          · simp only [hp1, hp2, ↓reduceIte] at heq; exact False.elim (y₂.2.2 heq.symm)
          · simp only [hp1, hp2, ↓reduceIte] at heq; exact False.elim (y₁.2.2 heq)
          · simp only [hp1, hp2, ↓reduceIte] at heq; exact Subtype.ext heq
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        by_cases hyu : y = u
        · rw [hyu] at hy
          have hv_mem : v.1 ∈ K.neighborFinset u := (K.mem_neighborFinset u v.1).mpr hy.symm
          rw [hnbr_u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv_mem
          rcases hv_mem with hva | hvb | hvc
          · refine ⟨b'', ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset]
              exact Or.inr (Or.inl (by dsimp only [b'']; rw [hva]))
            · dsimp only [b'']; rw [hva, if_pos rfl, hyu]
          · refine ⟨a'', ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset]
              exact Or.inr (Or.inl (by dsimp only [a'']; rw [hvb, Sym2.eq_swap]))
            · dsimp only [a'']; rw [hvb, Sym2.eq_swap, if_pos rfl, hyu]
          · exact False.elim (v.2.2 hvc)
        · by_cases hyc : y = c
          · rw [hyc] at hy
            have hv_mem : v.1 ∈ K.neighborFinset c := (K.mem_neighborFinset c v.1).mpr hy.symm
            rw [hnbr_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with hvu | hvp | hvq
            · exact False.elim (v.2.1 hvu)
            · refine ⟨q'', ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact Or.inr (Or.inr (by dsimp only [q'']; rw [hvp]))
              · dsimp only [q'']; rw [hvp, if_neg hne_edges.symm, if_pos rfl, hyc]
            · refine ⟨p'', ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact Or.inr (Or.inr (by dsimp only [p'']; rw [hvq, Sym2.eq_swap]))
              · dsimp only [p'']; rw [hvq, Sym2.eq_swap, if_neg hne_edges.symm, if_pos rfl, hyc]
          · refine ⟨⟨y, hyu, hyc⟩, ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset]; exact Or.inl hy
            · have h1 : s(v.1, y) ≠ s(a, b) := by
                intro heq; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hno_ab hy
                · exact hno_ab hy.symm
              have h2 : s(v.1, y) ≠ s(p, q) := by
                intro heq; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hno_pq hy
                · exact hno_pq hy.symm
              simp [h1, h2]
    change 3 ≤ (K''.neighborFinset v).card
    rw [hcard_eq]
    exact hdeg v.1
  have h2c'' : IsTwoConnected K'' := by
    have hcard3 : 3 ≤ Nat.card V'' := by rw [Nat.card_eq_fintype_card]; omega
    refine ⟨hcard3, ?_⟩
    intro z
    have hne_z : Nonempty ({z}ᶜ : Set V'') := by
      have hc3 : 3 ≤ Fintype.card V'' := by omega
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V'')
      by_cases hxz : x = z
      · exact ⟨⟨y, by simpa [hxz] using hxy.symm⟩⟩
      · exact ⟨⟨x, hxz⟩⟩
    by_contra hnotconn
    let Gz := K''.induce ({z}ᶜ : Set V'')
    have hnotpre : ¬ Gz.Preconnected := fun h => hnotconn ⟨h⟩
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    rcases hnotpre with ⟨x₀, y₀, hxy₀⟩
    let A : Set V := {t | ∃ (ht : t ≠ u ∧ t ≠ c) (htz : (⟨t, ht⟩ : V'') ≠ z),
      Gz.Reachable x₀ ⟨⟨t, ht⟩, htz⟩}
    let B : Set V := {t | ∃ (ht : t ≠ u ∧ t ≠ c) (htz : (⟨t, ht⟩ : V'') ≠ z),
      ¬ Gz.Reachable x₀ ⟨⟨t, ht⟩, htz⟩}
    have hx₀A : x₀.1.1 ∈ A := ⟨x₀.1.2, x₀.2, SimpleGraph.Reachable.refl x₀⟩
    have hy₀B : y₀.1.1 ∈ B := ⟨y₀.1.2, y₀.2, hxy₀⟩
    have hAB_disj : ∀ t, t ∈ A → t ∈ B → False := by
      rintro t ⟨_, _, hr⟩ ⟨_, _, hnr⟩; exact hnr hr
    have hAB_no_K : ∀ t₁ ∈ A, ∀ t₂ ∈ B, ¬ K.Adj t₁ t₂ := by
      rintro t₁ ⟨h1, h1z, hr1⟩ t₂ ⟨h2, h2z, hnr2⟩ hadj
      exact hnr2 (hr1.trans (SimpleGraph.Adj.reachable (show Gz.Adj ⟨⟨t₁, h1⟩, h1z⟩ ⟨⟨t₂, h2⟩, h2z⟩ from Or.inl hadj)))
    have hpair_same : ∀ (r₁ r₂ : V), (h1 : r₁ ≠ u ∧ r₁ ≠ c) → (h2 : r₂ ≠ u ∧ r₂ ≠ c) →
        K''.Adj ⟨r₁, h1⟩ ⟨r₂, h2⟩ →
        (∀ t, (t = r₁ ∨ t = r₂) → t ≠ z.1 → t ∈ A) ∨
        (∀ t, (t = r₁ ∨ t = r₂) → t ≠ z.1 → t ∈ B) := by
      intro r₁ r₂ h1 h2 hadj
      by_cases h1z : r₁ = z.1
      · by_cases h2z : r₂ = z.1
        · left; intro t ht htz; rcases ht with rfl | rfl <;> exact False.elim (htz (by assumption))
        · have h2z' : (⟨r₂, h2⟩ : V'') ≠ z := fun h => h2z (congrArg Subtype.val h)
          by_cases hr2 : Gz.Reachable x₀ ⟨⟨r₂, h2⟩, h2z'⟩
          · left; intro t ht htz
            rcases ht with rfl | rfl
            · exact False.elim (htz h1z)
            · exact ⟨h2, h2z', hr2⟩
          · right; intro t ht htz
            rcases ht with rfl | rfl
            · exact False.elim (htz h1z)
            · exact ⟨h2, h2z', hr2⟩
      · have h1z' : (⟨r₁, h1⟩ : V'') ≠ z := fun h => h1z (congrArg Subtype.val h)
        by_cases hr1 : Gz.Reachable x₀ ⟨⟨r₁, h1⟩, h1z'⟩
        · left; intro t ht htz
          rcases ht with ht1 | ht2
          · rw [ht1]; exact ⟨h1, h1z', hr1⟩
          · rw [ht2]
            have h2z' : (⟨r₂, h2⟩ : V'') ≠ z := fun h => htz (ht2.trans (congrArg Subtype.val h))
            exact ⟨h2, h2z', hr1.trans (SimpleGraph.Adj.reachable (show Gz.Adj _ _ from hadj))⟩
        · right; intro t ht htz
          rcases ht with ht1 | ht2
          · rw [ht1]; exact ⟨h1, h1z', hr1⟩
          · rw [ht2]
            have h2z' : (⟨r₂, h2⟩ : V'') ≠ z := fun h => htz (ht2.trans (congrArg Subtype.val h))
            refine ⟨h2, h2z', fun hr2 => hr1 (hr2.trans (SimpleGraph.Adj.reachable
              (show Gz.Adj _ _ from hadj.symm)))⟩
    have hab_same := hpair_same a b a''.2 b''.2 (Or.inr (Or.inl rfl))
    have hpq_same := hpair_same p q p''.2 q''.2 (Or.inr (Or.inr rfl))
    have h2cK : IsTwoConnected K :=
      ⟨by rw [Nat.card_eq_fintype_card]; omega, fun v => by
        have hcc : ({v, v}ᶜ : Set V) = ({v}ᶜ : Set V) := by ext t; simp
        rw [← hcc]; exact h3c.2 v v⟩
    -- Check the 4 cases of where `{a, b} \ {z.1}` and `{p, q} \ {z.1}` lie.
    rcases hab_same with habA | habB <;> rcases hpq_same with hpqA | hpqB
    · -- Both in `A`: `z.1` alone separates `B` from `A ∪ {u, c}` in `K`.
      obtain ⟨w_walk⟩ := (h2cK.2 z.1).preconnected
        ⟨y₀.1.1, fun h => y₀.2 (Subtype.ext h)⟩ ⟨x₀.1.1, fun h => x₀.2 (Subtype.ext h)⟩
      obtain ⟨v1, hv1B, v2, hv2nB, hadj, _, _⟩ :=
        exists_edge_exiting_set {t : ({z.1}ᶜ : Set V) | t.1 ∈ B} w_walk hy₀B
          (fun h => hAB_disj x₀.1.1 hx₀A h)
      have hv1_ne : v1.1 ≠ u ∧ v1.1 ≠ c := hv1B.1
      by_cases hv2u : v2.1 = u
      · have hv1_mem : v1.1 ∈ K.neighborFinset u :=
          (K.mem_neighborFinset u v1.1).mpr (by simpa [hv2u] using hadj.symm)
        rw [hnbr_u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
        rcases hv1_mem with h1 | h1 | h1
        · exact hAB_disj v1.1 (habA v1.1 (Or.inl h1) v1.2) hv1B
        · exact hAB_disj v1.1 (habA v1.1 (Or.inr h1) v1.2) hv1B
        · exact hv1_ne.2 h1
      · by_cases hv2c : v2.1 = c
        · have hv1_mem : v1.1 ∈ K.neighborFinset c :=
            (K.mem_neighborFinset c v1.1).mpr (by simpa [hv2c] using hadj.symm)
          rw [hnbr_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
          rcases hv1_mem with h1 | h1 | h1
          · exact hv1_ne.1 h1
          · exact hAB_disj v1.1 (hpqA v1.1 (Or.inl h1) v1.2) hv1B
          · exact hAB_disj v1.1 (hpqA v1.1 (Or.inr h1) v1.2) hv1B
        · have hv2z' : (⟨v2.1, hv2u, hv2c⟩ : V'') ≠ z := fun h => v2.2 (congrArg Subtype.val h)
          by_cases hr2 : Gz.Reachable x₀ ⟨⟨v2.1, hv2u, hv2c⟩, hv2z'⟩
          · exact hAB_no_K v2.1 ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩ v1.1 hv1B hadj.symm
          · exact hv2nB ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩
    · -- `{a, b} \ {z}` in `A` and `{p, q} \ {z}` in `B`: `{z.1, u}` separates `A` from `B ∪ {c}`.
      have hx_in : x₀.1.1 ∈ ({z.1, u}ᶜ : Set V) := by
        rintro (h | h); exact x₀.2 (Subtype.ext h); exact x₀.1.2.1 h
      have hy_in : y₀.1.1 ∈ ({z.1, u}ᶜ : Set V) := by
        rintro (h | h); exact y₀.2 (Subtype.ext h); exact y₀.1.2.1 h
      obtain ⟨w_walk⟩ := (h3c.2 z.1 u).preconnected ⟨x₀.1.1, hx_in⟩ ⟨y₀.1.1, hy_in⟩
      obtain ⟨v1, hv1A, v2, hv2nA, hadj, _, _⟩ :=
        exists_edge_exiting_set {t : ({z.1, u}ᶜ : Set V) | t.1 ∈ A} w_walk hx₀A
          (fun h => hAB_disj y₀.1.1 h hy₀B)
      have hv1_ne : v1.1 ≠ u ∧ v1.1 ≠ c := hv1A.1
      have hv2u : v2.1 ≠ u := fun h => v2.2 (Or.inr h)
      have hv2z : v2.1 ≠ z.1 := fun h => v2.2 (Or.inl h)
      by_cases hv2c : v2.1 = c
      · have hv1_mem : v1.1 ∈ K.neighborFinset c :=
          (K.mem_neighborFinset c v1.1).mpr (by simpa [hv2c] using hadj.symm)
        rw [hnbr_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
        rcases hv1_mem with h1 | h1 | h1
        · exact hv1_ne.1 h1
        · exact hAB_disj v1.1 hv1A (hpqB v1.1 (Or.inl h1) (fun h => v1.2 (Or.inl h)))
        · exact hAB_disj v1.1 hv1A (hpqB v1.1 (Or.inr h1) (fun h => v1.2 (Or.inl h)))
      · have hv2z' : (⟨v2.1, hv2u, hv2c⟩ : V'') ≠ z := fun h => hv2z (congrArg Subtype.val h)
        by_cases hr2 : Gz.Reachable x₀ ⟨⟨v2.1, hv2u, hv2c⟩, hv2z'⟩
        · exact hv2nA ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩
        · exact hAB_no_K v1.1 hv1A v2.1 ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩ hadj
    · -- `{a, b} \ {z}` in `B` and `{p, q} \ {z}` in `A`: `{z.1, u}` separates `B` from `A ∪ {c}`.
      have hx_in : x₀.1.1 ∈ ({z.1, u}ᶜ : Set V) := by
        rintro (h | h); exact x₀.2 (Subtype.ext h); exact x₀.1.2.1 h
      have hy_in : y₀.1.1 ∈ ({z.1, u}ᶜ : Set V) := by
        rintro (h | h); exact y₀.2 (Subtype.ext h); exact y₀.1.2.1 h
      obtain ⟨w_walk⟩ := (h3c.2 z.1 u).preconnected ⟨y₀.1.1, hy_in⟩ ⟨x₀.1.1, hx_in⟩
      obtain ⟨v1, hv1B, v2, hv2nB, hadj, _, _⟩ :=
        exists_edge_exiting_set {t : ({z.1, u}ᶜ : Set V) | t.1 ∈ B} w_walk hy₀B
          (fun h => hAB_disj x₀.1.1 hx₀A h)
      have hv1_ne : v1.1 ≠ u ∧ v1.1 ≠ c := hv1B.1
      have hv2u : v2.1 ≠ u := fun h => v2.2 (Or.inr h)
      have hv2z : v2.1 ≠ z.1 := fun h => v2.2 (Or.inl h)
      by_cases hv2c : v2.1 = c
      · have hv1_mem : v1.1 ∈ K.neighborFinset c :=
          (K.mem_neighborFinset c v1.1).mpr (by simpa [hv2c] using hadj.symm)
        rw [hnbr_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
        rcases hv1_mem with h1 | h1 | h1
        · exact hv1_ne.1 h1
        · exact hAB_disj v1.1 (hpqA v1.1 (Or.inl h1) (fun h => v1.2 (Or.inl h))) hv1B
        · exact hAB_disj v1.1 (hpqA v1.1 (Or.inr h1) (fun h => v1.2 (Or.inl h))) hv1B
      · have hv2z' : (⟨v2.1, hv2u, hv2c⟩ : V'') ≠ z := fun h => hv2z (congrArg Subtype.val h)
        by_cases hr2 : Gz.Reachable x₀ ⟨⟨v2.1, hv2u, hv2c⟩, hv2z'⟩
        · exact hAB_no_K v2.1 ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩ v1.1 hv1B hadj.symm
        · exact hv2nB ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩
    · -- Both in `B`: `z.1` alone separates `A` from `B ∪ {u, c}` in `K`.
      obtain ⟨w_walk⟩ := (h2cK.2 z.1).preconnected
        ⟨x₀.1.1, fun h => x₀.2 (Subtype.ext h)⟩ ⟨y₀.1.1, fun h => y₀.2 (Subtype.ext h)⟩
      obtain ⟨v1, hv1A, v2, hv2nA, hadj, _, _⟩ :=
        exists_edge_exiting_set {t : ({z.1}ᶜ : Set V) | t.1 ∈ A} w_walk hx₀A
          (fun h => hAB_disj y₀.1.1 h hy₀B)
      have hv1_ne : v1.1 ≠ u ∧ v1.1 ≠ c := hv1A.1
      by_cases hv2u : v2.1 = u
      · have hv1_mem : v1.1 ∈ K.neighborFinset u :=
          (K.mem_neighborFinset u v1.1).mpr (by simpa [hv2u] using hadj.symm)
        rw [hnbr_u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
        rcases hv1_mem with h1 | h1 | h1
        · exact hAB_disj v1.1 hv1A (habB v1.1 (Or.inl h1) v1.2)
        · exact hAB_disj v1.1 hv1A (habB v1.1 (Or.inr h1) v1.2)
        · exact hv1_ne.2 h1
      · by_cases hv2c : v2.1 = c
        · have hv1_mem : v1.1 ∈ K.neighborFinset c :=
            (K.mem_neighborFinset c v1.1).mpr (by simpa [hv2c] using hadj.symm)
          rw [hnbr_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
          rcases hv1_mem with h1 | h1 | h1
          · exact hv1_ne.1 h1
          · exact hAB_disj v1.1 hv1A (hpqB v1.1 (Or.inl h1) v1.2)
          · exact hAB_disj v1.1 hv1A (hpqB v1.1 (Or.inr h1) v1.2)
        · have hv2z' : (⟨v2.1, hv2u, hv2c⟩ : V'') ≠ z := fun h => v2.2 (congrArg Subtype.val h)
          by_cases hr2 : Gz.Reachable x₀ ⟨⟨v2.1, hv2u, hv2c⟩, hv2z'⟩
          · exact hv2nA ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩
          · exact hAB_no_K v1.1 hv1A v2.1 ⟨⟨hv2u, hv2c⟩, hv2z', hr2⟩ hadj
  exact ⟨hcard_lt, hdeg'', h2c''⟩

/-- Step 5 (Double splitting off): if adjacent degree-3 vertices `u, c` have `N(u) = {a, b, c}`
with `w(ua) = w(ub)`, `¬ K.Adj a b`, and `N(c) = {u, p, q}` with `w(cp) = w(cq)`, then
`K.Adj p q`. -/
private lemma double_splitting_off
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3)
    (ihV : ∀ (W : Type) [Fintype W] [DecidableEq W] (M : SimpleGraph W) [DecidableRel M.Adj]
      (wM : Sym2 W → ZMod 3), Fintype.card W < Fintype.card V → IsTwoConnected M →
      (∀ x : W, 3 ≤ M.degree x) → (∀ x y : W, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (h3c : IsThreeConnected K) (h5 : 5 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 3 ≤ K.degree v) (hw : ∀ x y : V, K.Adj x y → w s(x, y) ≠ 0)
    (hno : ¬ HasZeroWeightCycle K w)
    {u c a b p q : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u)
    (hnbr_u : K.neighborFinset u = {a, b, c}) (hnbr_c : K.neighborFinset c = {u, p, q})
    {s t : ZMod 3} (hwa : w s(u, a) = s) (hwb : w s(u, b) = s)
    (hwp : w s(c, p) = t) (hwq : w s(c, q) = t)
    (hno_ab : ¬ K.Adj a b) : K.Adj p q := by
  classical
  by_contra hno_pq
  have hua : K.Adj u a := (K.mem_neighborFinset u a).mp (by rw [hnbr_u]; simp)
  have hub : K.Adj u b := (K.mem_neighborFinset u b).mp (by rw [hnbr_u]; simp)
  have huc : K.Adj u c := (K.mem_neighborFinset u c).mp (by rw [hnbr_u]; simp)
  have hcp : K.Adj c p := (K.mem_neighborFinset c p).mp (by rw [hnbr_c]; simp)
  have hcq : K.Adj c q := (K.mem_neighborFinset c q).mp (by rw [hnbr_c]; simp)
  have hs0 : s ≠ 0 := hwa ▸ hw u a hua
  have ht0 : t ≠ 0 := hwp ▸ hw c p hcp
  have hz2 : ∀ x : ZMod 3, x ≠ 0 → 2 * x ≠ 0 := by decide
  have hne_edges : s(a, b) ≠ s(p, q) := by
    intro heq
    have h4 : ({u, c, a, b} : Finset V).card ≤ 4 := by
      have h1 := Finset.card_insert_le u ({c, a, b} : Finset V)
      have h2 := Finset.card_insert_le c ({a, b} : Finset V)
      have h3 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    have hlt : ({u, c, a, b} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hu_in : u ∈ ({a, b}ᶜ : Set V) := by rintro (h | h); exact hua.ne h; exact hub.ne h
    have hz_in : z ∈ ({a, b}ᶜ : Set V) := by rintro (h | h); exact hz.2.2.1 h; exact hz.2.2.2 h
    obtain ⟨w_walk⟩ := (h3c.2 a b).preconnected ⟨u, hu_in⟩ ⟨z, hz_in⟩
    obtain ⟨v1, hv1, v2, hv2, hadj, _, _⟩ :=
      exists_edge_exiting_set {x : ({a, b}ᶜ : Set V) | x.1 = u ∨ x.1 = c} w_walk (Or.inl rfl)
        (by rintro (h | h); exact hz.1 h; exact hz.2.1 h)
    rcases hv1 with h1 | h1
    · have hv2_mem : v2.1 ∈ K.neighborFinset u :=
        (K.mem_neighborFinset u v2.1).mpr (by simpa [h1] using hadj)
      rw [hnbr_u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv2_mem
      rcases hv2_mem with h | h | h
      · exact v2.2 (Or.inl h)
      · exact v2.2 (Or.inr h)
      · exact hv2 (Or.inr h)
    · have hv2_mem : v2.1 ∈ K.neighborFinset c :=
        (K.mem_neighborFinset c v2.1).mpr (by simpa [h1] using hadj)
      rw [hnbr_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv2_mem
      rw [Sym2.eq_iff] at heq
      rcases hv2_mem with h | h | h
      · exact hv2 (Or.inl h)
      · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact v2.2 (Or.inl h)
        · exact v2.2 (Or.inr h)
      · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact v2.2 (Or.inr h)
        · exact v2.2 (Or.inl h)
  let V'' := {x : V // x ≠ u ∧ x ≠ c}
  let a'' : V'' := ⟨a, hua.ne.symm, hac⟩
  let b'' : V'' := ⟨b, hub.ne.symm, hbc⟩
  let p'' : V'' := ⟨p, hpu, hcp.ne.symm⟩
  let q'' : V'' := ⟨q, hqu, hcq.ne.symm⟩
  let K'' : SimpleGraph V'' :=
    { Adj := fun x y => K.Adj x.1 y.1 ∨ s(x.1, y.1) = s(a, b) ∨ s(x.1, y.1) = s(p, q)
      symm := ⟨fun x y h => by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl (by simpa [Sym2.eq_swap] using h))
        · exact Or.inr (Or.inr (by simpa [Sym2.eq_swap] using h))⟩
      loopless := ⟨fun x h => by
        rcases h with h | h | h
        · exact K.loopless.irrefl x.1 h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hab (h1.symm.trans h2)
          · exact hab (h2.symm.trans h1)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hpq (h1.symm.trans h2)
          · exact hpq (h2.symm.trans h1)⟩ }
  obtain ⟨hcard_lt, hdeg'', h2c''⟩ :=
    doubleSplit_props K h3c h5 hdeg huc hab hac hbc hpq hpu hqu hnbr_u hnbr_c hno_ab hno_pq
      hne_edges
  let w'' : Sym2 V'' → ZMod 3 := fun e =>
    if e = s(a'', b'') then 2 * s else if e = s(p'', q'') then 2 * t else w (Sym2.map Subtype.val e)
  have he_iff_ab : ∀ x y : V'', s(x, y) = s(a'', b'') ↔ s(x.1, y.1) = s(a, b) := by
    intro x y; rw [Sym2.eq_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have he_iff_pq : ∀ x y : V'', s(x, y) = s(p'', q'') ↔ s(x.1, y.1) = s(p, q) := by
    intro x y; rw [Sym2.eq_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hne_e'' : s(a'', b'') ≠ s(p'', q'') := fun h => hne_edges ((he_iff_ab p'' q'').mp h.symm).symm
  have hw'' : ∀ x y : V'', K''.Adj x y → w'' s(x, y) ≠ 0 := by
    intro x y hxy
    dsimp [w'']
    split_ifs with h1 h2
    · exact hz2 s hs0
    · exact hz2 t ht0
    · rcases hxy with h | h | h
      · exact hw x.1 y.1 h
      · exact False.elim (h1 ((he_iff_ab x y).mpr h))
      · exact False.elim (h2 ((he_iff_pq x y).mpr h))
  obtain ⟨v₀, cyc, hcyc, hcw⟩ := ihV V'' K'' w'' hcard_lt h2c'' hdeg'' hw''
  let S : Set V := {x : V | x ≠ u ∧ x ≠ c}
  let f : K.induce S ↪g K := Embedding.induce S
  -- Helper to lift any walk in `K''` avoiding both new edges directly into `K` (avoiding `u, c`).
  have hlift_clean : ∀ {x y : V''} (P : K''.Walk x y),
      s(a'', b'') ∉ P.edges → s(p'', q'') ∉ P.edges →
      ∃ Q : K.Walk x.1 y.1,
        (P.IsPath → Q.IsPath) ∧ Q.length = P.length ∧
        (∀ z ∈ Q.support, ∃ z' ∈ P.support, z'.1 = z) ∧
        walkWeight w Q = walkWeight w'' P := by
    intro x y P hno1 hno2
    have hP_K : ∀ r₁ r₂ : V'', s(r₁, r₂) ∈ P.edges → (K.induce S).Adj r₁ r₂ := by
      intro r₁ r₂ hmem
      rcases P.adj_of_mem_edges hmem with h | h | h
      · exact h
      · exact False.elim (hno1 (((he_iff_ab r₁ r₂).mpr h) ▸ hmem))
      · exact False.elim (hno2 (((he_iff_pq r₁ r₂).mpr h) ▸ hmem))
    let Q0 : (K.induce S).Walk x y := transferWalk P hP_K
    have hpath0 : P.IsPath → (Q0.map f.toHom).IsPath := fun hP => by
      rw [Walk.isPath_def, Walk.support_map]
      exact (transferWalk_isPath P hP_K hP).support_nodup.map f.injective
    have hlen0 : (Q0.map f.toHom).length = P.length := by
      rw [Walk.length_map, transferWalk_length]
    have hsup0 : ∀ z ∈ (Q0.map f.toHom).support, ∃ z' ∈ P.support, z'.1 = z := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z', hz', rfl⟩
      exact ⟨z', by simpa [Q0, transferWalk_support] using hz', rfl⟩
    have hw0 : walkWeight w (Q0.map f.toHom) = walkWeight w'' P := by
      rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
      congr 1
      apply List.map_congr_left
      intro e he
      dsimp [w'', f]
      rw [if_neg (fun h : e = s(a'', b'') => hno1 (h ▸ he)),
          if_neg (fun h : e = s(p'', q'') => hno2 (h ▸ he))]
      rfl
    exact ⟨Q0.map f.toHom, hpath0, hlen0, hsup0, hw0⟩
  by_cases he1 : s(a'', b'') ∈ cyc.edges
  · obtain ⟨P, hP, hPlen, hP_no1, hPw, hPperm⟩ :=
      extract_path_of_mem_edges_isCycle (w := w'') cyc hcyc he1
    have hwa'' : w'' s(a'', b'') = 2 * s := by simp [w'']
    have hwp'' : w'' s(p'', q'') = 2 * t := by simp [w'', hne_e''.symm]
    by_cases he2 : s(p'', q'') ∈ P.edges
    · -- Both `ab` and `pq` used: split `P` at `s(p'', q'')`, replace `pq` by `p₁ - c - q₁` and `ab` by `a - u - b`.
      obtain ⟨p₁, q₁, P₁, P₂, hpair, hP₁, hP₂, hdisjP, heP₁, heP₂, _, _, hPsplit⟩ :=
        split_path_at_edge (w := w'') P hP he2
      have hP₁_no1 : s(a'', b'') ∉ P₁.edges := fun h => hP_no1 (heP₁ _ h).1
      have hP₁_no2 : s(p'', q'') ∉ P₁.edges := fun h => (heP₁ _ h).2 rfl
      have hP₂_no1 : s(a'', b'') ∉ P₂.edges := fun h => hP_no1 (heP₂ _ h).1
      have hP₂_no2 : s(p'', q'') ∉ P₂.edges := fun h => (heP₂ _ h).2 rfl
      obtain ⟨Q₁, hQ₁_p, _, hQ₁_sup, hQ₁_w⟩ := hlift_clean P₁ hP₁_no1 hP₁_no2
      obtain ⟨Q₂, hQ₂_p, _, hQ₂_sup, hQ₂_w⟩ := hlift_clean P₂ hP₂_no1 hP₂_no2
      have hQ₁_path : Q₁.IsPath := hQ₁_p hP₁
      have hQ₂_path : Q₂.IsPath := hQ₂_p hP₂
      have hQ_disj : ∀ z, z ∈ Q₁.support → z ∈ Q₂.support → False := by
        intro z hz1 hz2
        obtain ⟨z₁, hz1', rfl⟩ := hQ₁_sup z hz1
        obtain ⟨z₂, hz2', hzeq⟩ := hQ₂_sup z₁.1 hz2
        exact hdisjP z₁ hz1' (Subtype.ext hzeq ▸ hz2')
      have hc_not_Q₁ : c ∉ Q₁.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ₁_sup c h; exact z'.2.2 hz'
      have hc_not_Q₂ : c ∉ Q₂.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ₂_sup c h; exact z'.2.2 hz'
      have hu_not_Q₁ : u ∉ Q₁.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ₁_sup u h; exact z'.2.1 hz'
      have hu_not_Q₂ : u ∉ Q₂.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ₂_sup u h; exact z'.2.1 hz'
      have hcp₁ : K.Adj p₁.1 c ∧ w s(p₁.1, c) = t ∧ K.Adj c q₁.1 ∧ w s(c, q₁.1) = t ∧ p₁.1 ≠ q₁.1 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hcp.symm, by simpa [Sym2.eq_swap] using hwp, hcq, hwq, hpq⟩
        · exact ⟨hcq.symm, by simpa [Sym2.eq_swap] using hwq, hcp, hwp, hpq.symm⟩
      let bridgeC : K.Walk p₁.1 q₁.1 := Walk.cons hcp₁.1 (Walk.cons hcp₁.2.2.1 Walk.nil)
      have hbC_path : bridgeC.IsPath := by
        rw [Walk.isPath_def]; simp [bridgeC, hcp₁.1.ne, hcp₁.2.2.1.ne, hcp₁.2.2.2.2]
      have hQ₁_bC : (Q₁.append bridgeC).IsPath := by
        refine isPath_append_of_inter_singleton Q₁ bridgeC hQ₁_path hbC_path ?_
        intro z hz1 hzb
        simp only [bridgeC, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hzb
        rcases hzb with rfl | rfl | rfl
        · rfl
        · exact False.elim (hc_not_Q₁ hz1)
        · exact False.elim (hQ_disj q₁.1 hz1 (Walk.start_mem_support Q₂))
      let walk1 : K.Walk b a := (Q₁.append bridgeC).append Q₂
      have hwalk1_path : walk1.IsPath := by
        refine isPath_append_of_inter_singleton (Q₁.append bridgeC) Q₂ hQ₁_bC hQ₂_path ?_
        intro z hz1 hz2
        rw [Walk.mem_support_append_iff] at hz1
        rcases hz1 with h1 | h2
        · exact False.elim (hQ_disj z h1 hz2)
        · simp only [bridgeC, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · exact False.elim (hQ_disj p₁.1 (Walk.end_mem_support Q₁) hz2)
          · exact False.elim (hc_not_Q₂ hz2)
          · rfl
      have hu_not_walk1 : u ∉ walk1.support := by
        intro hu
        rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hu
        rcases hu with (h1 | h2) | h3
        · exact hu_not_Q₁ h1
        · simp only [bridgeC, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h
          · exact p₁.2.1 h.symm
          · exact huc.ne h
          · exact q₁.2.1 h.symm
        · exact hu_not_Q₂ h3
      let bridgeU : K.Walk a b := Walk.cons hua.symm (Walk.cons hub Walk.nil)
      have hbU_path : bridgeU.IsPath := by
        rw [Walk.isPath_def]; simp [bridgeU, hua.ne.symm, hub.ne, hab]
      have hdisj_fin : ∀ z, z ∈ walk1.reverse.support → z ∈ bridgeU.support → z = a ∨ z = b := by
        intro z hz1 hz2
        simp only [bridgeU, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hu_not_walk1 (by simpa [Walk.support_reverse] using hz1))
        · exact Or.inr rfl
      have hlen_fin : 3 ≤ walk1.reverse.length + bridgeU.length := by
        rw [Walk.length_reverse]
        simp only [walk1, bridgeC, bridgeU, Walk.length_append, Walk.length_cons, Walk.length_nil]
        omega
      apply hno
      refine ⟨a, walk1.reverse.append bridgeU.reverse,
        isCycle_append_reverse_of_internally_disjoint walk1.reverse bridgeU hwalk1_path.reverse
          hbU_path hdisj_fin hlen_fin, ?_⟩
      rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse]
      have hw_bC : walkWeight w bridgeC = 2 * t := by
        simp only [bridgeC, walkWeight_cons, walkWeight_nil, add_zero]
        rw [hcp₁.2.1, hcp₁.2.2.2.1]; ring
      have hw_bU : walkWeight w bridgeU = 2 * s := by
        simp only [bridgeU, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap, hwa, hwb]; ring
      have hw_walk1 : walkWeight w walk1 = walkWeight w'' P := by
        simp only [walk1, walkWeight_append]
        rw [hQ₁_w, hw_bC, hQ₂_w, ← hwp'', hPsplit]
      rw [hw_walk1, hw_bU, add_comm, ← hwa'', ← hPw]
      exact hcw
    · -- Only `ab` used (`s(p'', q'') ∉ P.edges`).
      obtain ⟨Q, hQ_p, hQ_len, hQ_sup, hQ_w⟩ := hlift_clean P hP_no1 he2
      have hu_not_Q : u ∉ Q.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ_sup u h; exact z'.2.1 hz'
      let bridgeU : K.Walk a b := Walk.cons hua.symm (Walk.cons hub Walk.nil)
      have hbU_path : bridgeU.IsPath := by
        rw [Walk.isPath_def]; simp [bridgeU, hua.ne.symm, hub.ne, hab]
      have hdisj_fin : ∀ z, z ∈ Q.reverse.support → z ∈ bridgeU.support → z = a ∨ z = b := by
        intro z hz1 hz2
        simp only [bridgeU, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hu_not_Q (by simpa [Walk.support_reverse] using hz1))
        · exact Or.inr rfl
      have hlen_fin : 3 ≤ Q.reverse.length + bridgeU.length := by
        rw [Walk.length_reverse, hQ_len]; simp only [bridgeU, Walk.length_cons, Walk.length_nil]; omega
      apply hno
      refine ⟨a, Q.reverse.append bridgeU.reverse,
        isCycle_append_reverse_of_internally_disjoint Q.reverse bridgeU (hQ_p hP).reverse hbU_path
          hdisj_fin hlen_fin, ?_⟩
      rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse, hQ_w]
      have hw_bU : walkWeight w bridgeU = 2 * s := by
        simp only [bridgeU, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap, hwa, hwb]; ring
      rw [hw_bU, add_comm, ← hwa'', ← hPw]
      exact hcw
  · by_cases he2 : s(p'', q'') ∈ cyc.edges
    · -- Only `pq` used (`s(a'', b'') ∉ cyc.edges`).
      obtain ⟨P, hP, hPlen, hP_no2, hPw, hPperm⟩ :=
        extract_path_of_mem_edges_isCycle (w := w'') cyc hcyc he2
      have hP_no1 : s(a'', b'') ∉ P.edges := fun h => he1 (hPperm.mem_iff.mp (List.mem_cons_of_mem _ h))
      obtain ⟨Q, hQ_p, hQ_len, hQ_sup, hQ_w⟩ := hlift_clean P hP_no1 hP_no2
      have hc_not_Q : c ∉ Q.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ_sup c h; exact z'.2.2 hz'
      let bridgeC : K.Walk p q := Walk.cons hcp.symm (Walk.cons hcq Walk.nil)
      have hbC_path : bridgeC.IsPath := by
        rw [Walk.isPath_def]; simp [bridgeC, hcp.ne.symm, hcq.ne, hpq]
      have hdisj_fin : ∀ z, z ∈ Q.reverse.support → z ∈ bridgeC.support → z = p ∨ z = q := by
        intro z hz1 hz2
        simp only [bridgeC, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hc_not_Q (by simpa [Walk.support_reverse] using hz1))
        · exact Or.inr rfl
      have hlen_fin : 3 ≤ Q.reverse.length + bridgeC.length := by
        rw [Walk.length_reverse, hQ_len]; simp only [bridgeC, Walk.length_cons, Walk.length_nil]; omega
      apply hno
      refine ⟨p, Q.reverse.append bridgeC.reverse,
        isCycle_append_reverse_of_internally_disjoint Q.reverse bridgeC (hQ_p hP).reverse hbC_path
          hdisj_fin hlen_fin, ?_⟩
      rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse, hQ_w]
      have hw_bC : walkWeight w bridgeC = 2 * t := by
        simp only [bridgeC, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap, hwp, hwq]; ring
      have hwp'' : w'' s(p'', q'') = 2 * t := by simp [w'', hne_e''.symm]
      rw [hw_bC, add_comm, ← hwp'', ← hPw]
      exact hcw
    · -- Neither new edge used: lift `cyc` directly into `K`.
      have hcyc_K : ∀ x y : V'', s(x, y) ∈ cyc.edges → (K.induce S).Adj x y := by
        intro x y hxy
        rcases cyc.adj_of_mem_edges hxy with h | h | h
        · exact h
        · exact False.elim (he1 (((he_iff_ab x y).mpr h) ▸ hxy))
        · exact False.elim (he2 (((he_iff_pq x y).mpr h) ▸ hxy))
      let cK0 : (K.induce S).Walk v₀ v₀ := transferWalk cyc hcyc_K
      apply hno
      refine ⟨f.toHom v₀, cK0.map f.toHom,
        isCycle_map_of_injective f.toHom f.injective (transferWalk_isCycle cyc hcyc_K hcyc), ?_⟩
      have hcw_eq : walkWeight w (cK0.map f.toHom) = walkWeight w'' cyc := by
        rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
        congr 1
        apply List.map_congr_left
        intro e he
        dsimp [w'', f]
        rw [if_neg (fun h : e = s(a'', b'') => he1 (h ▸ he)),
            if_neg (fun h : e = s(p'', q'') => he2 (h ▸ he))]
        rfl
      rw [hcw_eq]
      exact hcw

/-- Step 6 (Mixed triangle killing): no mixed degree-3 vertex `u` (`N(u) = {a, b, c}`,
`w(ua) = w(ub) = s`, `w(uc) = 2 * s`) can have `K.Adj a b`. -/
private lemma triangle_killing
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3)
    (ihm : ∀ (M : SimpleGraph V) [DecidableRel M.Adj] (wM : Sym2 V → ZMod 3),
      M.edgeFinset.card < K.edgeFinset.card → IsTwoConnected M →
      (∀ x : V, 3 ≤ M.degree x) → (∀ x y : V, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (h3c : IsThreeConnected K) (h5 : 5 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 3 ≤ K.degree v) (hw : ∀ x y : V, K.Adj x y → w s(x, y) ≠ 0)
    (hno : ¬ HasZeroWeightCycle K w)
    {u a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnbr : K.neighborFinset u = {a, b, c})
    {s : ZMod 3} (hwa : w s(u, a) = s) (hwb : w s(u, b) = s) (hwc : w s(u, c) = 2 * s)
    (hadj_ab : K.Adj a b) : False := by
  classical
  have hcase : ∀ (a b : V), a ≠ b → a ≠ c → b ≠ c →
      K.neighborFinset u = {a, b, c} →
      w s(u, a) = s → w s(u, b) = s → K.Adj a b → K.degree a = 3 → False := by
    intro a b hab hac hbc hnbr hwa hwb hadj_ab hdega
    have hua : K.Adj u a := (K.mem_neighborFinset u a).mp (by rw [hnbr]; simp)
    have hub : K.Adj u b := (K.mem_neighborFinset u b).mp (by rw [hnbr]; simp)
    have huc : K.Adj u c := (K.mem_neighborFinset u c).mp (by rw [hnbr]; simp)
    have hs0 : s ≠ 0 := hwa ▸ hw u a hua
    have hw_ab : w s(a, b) = 2 * s := by
      have htri := triangle_weight_ne_zero hno hua hadj_ab hub.symm
      rw [hwa, Sym2.eq_swap (a := b) (b := u), hwb] at htri
      have hwab0 := hw a b hadj_ab
      have hz : ∀ s x : ZMod 3, s ≠ 0 → x ≠ 0 → s + x + s ≠ 0 → x = 2 * s := by decide
      exact hz s (w s(a, b)) hs0 hwab0 htri
    -- Find the third neighbor `d` of `a` (so `N_K(a) = {u, b, d}`).
    have hu_in_a : u ∈ K.neighborFinset a := (K.mem_neighborFinset a u).mpr hua.symm
    have hb_in_a : b ∈ (K.neighborFinset a).erase u :=
      Finset.mem_erase.mpr ⟨hub.ne.symm, (K.mem_neighborFinset a b).mpr hadj_ab⟩
    have hcard1 : (((K.neighborFinset a).erase u).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem hb_in_a, Finset.card_erase_of_mem hu_in_a]
      change (K.neighborFinset a).card = 3 at hdega
      omega
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard1
    have hd_mem : d ∈ ((K.neighborFinset a).erase u).erase b := by rw [hd_eq]; simp
    rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hd_mem
    have hdb : d ≠ b := hd_mem.1
    have hdu : d ≠ u := hd_mem.2.1
    have had : K.Adj a d := hd_mem.2.2
    have hnbr_a : K.neighborFinset a = {u, b, d} := by
      ext x
      constructor
      · intro hx
        by_cases hxu : x = u
        · simp [hxu]
        · by_cases hxb : x = b
          · simp [hxb]
          · have hxd : x ∈ ((K.neighborFinset a).erase u).erase b :=
              Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
            rw [hd_eq, Finset.mem_singleton] at hxd
            simp [hxd]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact hu_in_a
        · rw [h]; exact (K.mem_neighborFinset a b).mpr hadj_ab
        · rw [h]; exact (K.mem_neighborFinset a d).mpr had
    -- `d ≠ c`, else `{b, c}` separates `{u, a}` from `V \ {u, a, b, c}`.
    have hdc : d ≠ c := by
      intro heq
      subst heq
      have h4 : ({u, a, b, d} : Finset V).card ≤ 4 := by
        have h1 := Finset.card_insert_le u ({a, b, d} : Finset V)
        have h2 := Finset.card_insert_le a ({b, d} : Finset V)
        have h3 : ({b, d} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      have hlt : ({u, a, b, d} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hu_in : u ∈ ({b, d}ᶜ : Set V) := by rintro (h | h); exact hub.ne h; exact huc.ne h
      have hz_in : z ∈ ({b, d}ᶜ : Set V) := by rintro (h | h); exact hz.2.2.1 h; exact hz.2.2.2 h
      obtain ⟨w_walk⟩ := (h3c.2 b d).preconnected ⟨u, hu_in⟩ ⟨z, hz_in⟩
      obtain ⟨v1, hv1, v2, hv2, hadj, _, _⟩ :=
        exists_edge_exiting_set {x : ({b, d}ᶜ : Set V) | x.1 = u ∨ x.1 = a} w_walk (Or.inl rfl)
          (by rintro (h | h); exact hz.1 h; exact hz.2.1 h)
      rcases hv1 with h1 | h1
      · have hm : v2.1 ∈ K.neighborFinset u :=
          (K.mem_neighborFinset u v2.1).mpr (by simpa [h1] using hadj)
        rw [hnbr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hv2 (Or.inr h)
        · exact v2.2 (Or.inl h)
        · exact v2.2 (Or.inr h)
      · have hm : v2.1 ∈ K.neighborFinset a :=
          (K.mem_neighborFinset a v2.1).mpr (by simpa [h1] using hadj)
        rw [hnbr_a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hv2 (Or.inl h)
        · exact v2.2 (Or.inl h)
        · exact v2.2 (Or.inr h)
    -- Work in `H := K.induce ({u, a}ᶜ)` and apply `menger_two_paths` from `c` to `{b, d}`.
    let S : Set V := ({u, a}ᶜ : Set V)
    let H : SimpleGraph S := K.induce S
    let c' : S := ⟨c, by rintro (h | h); exact huc.ne.symm h; exact hac.symm h⟩
    let b' : S := ⟨b, by rintro (h | h); exact hub.ne.symm h; exact hab.symm h⟩
    let d' : S := ⟨d, by rintro (h | h); exact hdu h; exact had.ne.symm h⟩
    have hc'b' : c' ≠ b' := fun h => hbc (congrArg Subtype.val h).symm
    have hc'd' : c' ≠ d' := fun h => hdc (congrArg Subtype.val h).symm
    have hb'd' : b' ≠ d' := fun h => hdb (congrArg Subtype.val h).symm
    -- Helper: any simple walk in `K - {u, z}` starting at `c` whose non-final vertices avoid
    -- `{b, d}` and whose final vertex is `≠ a` cannot contain `a` (since `N_K(a) = {u, b, d}`).
    have ha_not_on_path : ∀ {z w_end : V} {hc_in : c ∈ ({u, z}ᶜ : Set V)}
        {hw_in : w_end ∈ ({u, z}ᶜ : Set V)}
        (q : (K.induce ({u, z}ᶜ : Set V)).Walk ⟨c, hc_in⟩ ⟨w_end, hw_in⟩),
        q.IsPath → w_end ≠ a →
        (∀ x ∈ q.support, x.1 ≠ w_end → x.1 ≠ b ∧ x.1 ≠ d) →
        ∀ x ∈ q.support, x.1 ≠ a := by
      intro z w_end hc_in hw_in q hq hwa_ne hbef x hx hxa
      have ha_in : a ∈ ({u, z}ᶜ : Set V) := hxa ▸ x.2
      have ha_sup : (⟨a, ha_in⟩ : ({u, z}ᶜ : Set V)) ∈ q.support := by
        have heq : (⟨a, ha_in⟩ : ({u, z}ᶜ : Set V)) = x := Subtype.ext hxa.symm
        exact heq ▸ hx
      let q1 := q.takeUntil ⟨a, ha_in⟩ ha_sup
      have hq1_sub : ∀ t ∈ q1.support, t ∈ q.support :=
        fun t ht => Walk.support_takeUntil_subset_support q ha_sup ht
      have hw_not_q1 : (⟨w_end, hw_in⟩ : ({u, z}ᶜ : Set V)) ∉ q1.support := by
        intro hwm
        have hspec := q.take_spec ha_sup
        have hlen_lt : q1.length < q.length := by
          have hsum : q1.length + (q.dropUntil ⟨a, ha_in⟩ ha_sup).length = q.length := by
            rw [← Walk.length_append, hspec]
          have hpos : 0 < (q.dropUntil ⟨a, ha_in⟩ ha_sup).length := by
            cases hdrop : q.dropUntil ⟨a, ha_in⟩ ha_sup with
            | nil => exact False.elim (hwa_ne rfl)
            | cons _ _ => simp
          omega
        obtain ⟨r, hr, hreq⟩ := mem_support_exists_getVert q1 hwm
        have hget : q.getVert r = ⟨w_end, hw_in⟩ := by
          conv_lhs => rw [← hspec]
          rw [getVert_append_left _ _ hr, hreq]
        have heq := isPath_getVert_inj q hq (by omega) le_rfl (hget.trans (getVert_length_eq q).symm)
        omega
      have hq1_len : 1 ≤ q1.length := by
        cases q1 with
        | nil => exact False.elim (hac rfl)
        | cons _ _ => simp
      cases hrev : q1.reverse with
      | nil =>
        exfalso
        have h0 := congrArg Walk.length hrev
        rw [Walk.length_reverse] at h0
        simp only [Walk.length_nil] at h0
        omega
      | @cons _ prev _ hadj_ap _ =>
        have hprev_in : prev ∈ q1.support := by
          have : prev ∈ q1.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
          simpa [Walk.support_reverse] using this
        have hprev_ne_w : prev.1 ≠ w_end := fun h => by
          have heq : (⟨w_end, hw_in⟩ : ({u, z}ᶜ : Set V)) = prev := Subtype.ext h.symm
          exact hw_not_q1 (heq ▸ hprev_in)
        have hprev_nb := hbef prev (hq1_sub prev hprev_in) hprev_ne_w
        have hm : prev.1 ∈ K.neighborFinset a := (K.mem_neighborFinset a prev.1).mpr hadj_ap
        rw [hnbr_a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact prev.2 (Or.inl h)
        · exact hprev_nb.1 h
        · exact hprev_nb.2 h
    -- Helper to lift a `K - {u, z}` walk avoiding `a` into `H - z'` (where `z'.1 = z`).
    have hlift_H : ∀ {z' : S} {t' : S} (htz : t' ≠ z')
        (hc_in : c ∈ ({u, z'.1}ᶜ : Set V)) (ht_in : t'.1 ∈ ({u, z'.1}ᶜ : Set V))
        (q : (K.induce ({u, z'.1}ᶜ : Set V)).Walk ⟨c, hc_in⟩ ⟨t'.1, ht_in⟩),
        (∀ x ∈ q.support, x.1 ≠ a) →
        (H.induce ({z'}ᶜ : Set S)).Reachable
          ⟨c', fun h => hc_in (Or.inr (congrArg Subtype.val h))⟩ ⟨t', htz⟩ := by
      intro z' t' htz hc_in ht_in q hnoa
      have hrec : ∀ {x y : ({u, z'.1}ᶜ : Set V)} (q0 : (K.induce ({u, z'.1}ᶜ : Set V)).Walk x y)
          (hx : x.1 ≠ a) (hy : y.1 ≠ a), (∀ r ∈ q0.support, r.1 ≠ a) →
          (H.induce ({z'}ᶜ : Set S)).Reachable
            ⟨⟨x.1, by rintro (h | h); exact x.2 (Or.inl h); exact hx h⟩,
              fun h => x.2 (Or.inr (congrArg Subtype.val h))⟩
            ⟨⟨y.1, by rintro (h | h); exact y.2 (Or.inl h); exact hy h⟩,
              fun h => y.2 (Or.inr (congrArg Subtype.val h))⟩ := by
        intro x y q0
        induction q0 with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons x₁ x₂ x₃ hadj q' ihq =>
          intro hx₁ hx₃ hno
          have hx₂ : x₂.1 ≠ a := hno x₂ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
          have hstep : (H.induce ({z'}ᶜ : Set S)).Adj
              ⟨⟨x₁.1, by rintro (h | h); exact x₁.2 (Or.inl h); exact hx₁ h⟩,
                fun h => x₁.2 (Or.inr (congrArg Subtype.val h))⟩
              ⟨⟨x₂.1, by rintro (h | h); exact x₂.2 (Or.inl h); exact hx₂ h⟩,
                fun h => x₂.2 (Or.inr (congrArg Subtype.val h))⟩ := hadj
          exact (SimpleGraph.Adj.reachable hstep).trans
            (ihq hx₂ hx₃ (fun r hr => hno r (List.mem_cons_of_mem _ hr)))
      exact hrec q hac.symm (fun h => t'.2 (Or.inr h)) hnoa
    have hr_b : (H.induce ({d'}ᶜ : Set S)).Reachable ⟨c', hc'd'⟩ ⟨b', hb'd'⟩ := by
      have hcd_in : c ∈ ({u, d}ᶜ : Set V) := by rintro (h | h); exact huc.ne.symm h; exact hdc.symm h
      have hbd_in : b ∈ ({u, d}ᶜ : Set V) := by rintro (h | h); exact hub.ne.symm h; exact hdb.symm h
      obtain ⟨q, hqp⟩ := (h3c.2 u d).preconnected.exists_isPath ⟨c, hcd_in⟩ ⟨b, hbd_in⟩
      have hnoa := ha_not_on_path q hqp hab.symm (fun x hx hxb => by
        refine ⟨hxb, fun hxd => x.2 (Or.inr hxd)⟩)
      exact hlift_H hb'd' hcd_in hbd_in q hnoa
    have hr_d : (H.induce ({b'}ᶜ : Set S)).Reachable ⟨c', hc'b'⟩ ⟨d', hb'd'.symm⟩ := by
      have hcb_in : c ∈ ({u, b}ᶜ : Set V) := by rintro (h | h); exact huc.ne.symm h; exact hbc.symm h
      have hdb_in : d ∈ ({u, b}ᶜ : Set V) := by rintro (h | h); exact hdu h; exact hdb h
      obtain ⟨q, hqp⟩ := (h3c.2 u b).preconnected.exists_isPath ⟨c, hcb_in⟩ ⟨d, hdb_in⟩
      have hnoa := ha_not_on_path q hqp had.ne.symm (fun x hx hxd => by
        refine ⟨fun hxb => x.2 (Or.inr hxb), hxd⟩)
      exact hlift_H hb'd'.symm hcb_in hdb_in q hnoa
    have hcut : ∀ z' : S, (hzc : z' ≠ c') → (hzb : z' ≠ b') → (hzd : z' ≠ d') →
        (H.induce ({z'}ᶜ : Set S)).Reachable ⟨c', hzc.symm⟩ ⟨b', hzb.symm⟩ ∨
        (H.induce ({z'}ᶜ : Set S)).Reachable ⟨c', hzc.symm⟩ ⟨d', hzd.symm⟩ := by
      intro z' hzc hzb hzd
      have hcz_in : c ∈ ({u, z'.1}ᶜ : Set V) := by
        rintro (h | h); exact huc.ne.symm h; exact hzc (Subtype.ext h.symm)
      have hbz_in : b ∈ ({u, z'.1}ᶜ : Set V) := by
        rintro (h | h); exact hub.ne.symm h; exact hzb (Subtype.ext h.symm)
      have hdz_in : d ∈ ({u, z'.1}ᶜ : Set V) := by
        rintro (h | h); exact hdu h; exact hzd (Subtype.ext h.symm)
      obtain ⟨p⟩ := (h3c.2 u z'.1).preconnected ⟨c, hcz_in⟩ ⟨b, hbz_in⟩
      obtain ⟨w_hit, q, hw_bd, hqp, _, hfirst⟩ :=
        takeUntil_first_hit (fun t : ({u, z'.1}ᶜ : Set V) => t.1 = b ∨ t.1 = d) p (Or.inl rfl)
      rcases hw_bd with hwb_eq | hwd_eq
      · left
        have hw_eq : w_hit = ⟨b, hbz_in⟩ := Subtype.ext hwb_eq
        subst hw_eq
        have hnoa := ha_not_on_path q hqp hab.symm (fun x hx hxb => by
          have hnf := hfirst x hx (fun h => hxb (congrArg Subtype.val h))
          push Not at hnf; exact hnf)
        exact hlift_H hzb.symm hcz_in hbz_in q hnoa
      · right
        have hw_eq : w_hit = ⟨d, hdz_in⟩ := Subtype.ext hwd_eq
        subst hw_eq
        have hnoa := ha_not_on_path q hqp had.ne.symm (fun x hx hxd => by
          have hnf := hfirst x hx (fun h => hxd (congrArg Subtype.val h))
          push Not at hnf; exact hnf)
        exact hlift_H hzd.symm hcz_in hdz_in q hnoa
    obtain ⟨p₁, p₂, hp₁, hp₂, hd_not1, hb_not2, hshared⟩ :=
      menger_two_paths H hc'b' hc'd' hb'd' hr_b hr_d hcut
    let fS : H ↪g K := Embedding.induce S
    have hP₁_path0 : (p₁.map fS.toHom).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]; exact hp₁.support_nodup.map fS.injective
    have hP₂_path0 : (p₂.map fS.toHom).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]; exact hp₂.support_nodup.map fS.injective
    have hP₁_inS : ∀ x ∈ (p₁.map fS.toHom).support, x ≠ u ∧ x ≠ a := by
      intro x hx
      rw [Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, _, rfl⟩
      exact ⟨fun h => y.2 (Or.inl h), fun h => y.2 (Or.inr h)⟩
    have hP₂_inS : ∀ x ∈ (p₂.map fS.toHom).support, x ≠ u ∧ x ≠ a := by
      intro x hx
      rw [Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, _, rfl⟩
      exact ⟨fun h => y.2 (Or.inl h), fun h => y.2 (Or.inr h)⟩
    have hb_not_P₂0 : b ∉ (p₂.map fS.toHom).support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨y, hy, hyb⟩
      have heq : y = b' := Subtype.ext hyb
      exact hb_not2 (heq ▸ hy)
    have hP_shared : ∀ x, x ∈ (p₁.map fS.toHom).support → x ∈ (p₂.map fS.toHom).support → x = c := by
      intro x hx1 hx2
      rw [Walk.support_map, List.mem_map] at hx1 hx2
      rcases hx1 with ⟨y₁, hy1, rfl⟩
      rcases hx2 with ⟨y₂, hy2, hy12⟩
      have hyeq : y₂ = y₁ := Subtype.ext hy12
      exact congrArg Subtype.val (hshared y₁ hy1 (hyeq ▸ hy2))
    let P₁ : K.Walk c b := p₁.map fS.toHom
    let P₂ : K.Walk c d := p₂.map fS.toHom
    have hP₁_in : ∀ x ∈ P₁.support, x ≠ u ∧ x ≠ a := hP₁_inS
    have hP₂_in : ∀ x ∈ P₂.support, x ≠ u ∧ x ≠ a := hP₂_inS
    have hb_not_P₂ : b ∉ P₂.support := hb_not_P₂0
    have hP_sh : ∀ x, x ∈ P₁.support → x ∈ P₂.support → x = c := hP_shared
    -- Helper to close a path `P : K.Walk x y` with a short path `Q : K.Walk x y` of length ≥ 2.
    have hclose : ∀ {x y : V} (P Q : K.Walk x y), P.IsPath → Q.IsPath → 1 ≤ P.length → 2 ≤ Q.length →
        (∀ z, z ∈ P.support → z ∈ Q.support → z = x ∨ z = y) →
        walkWeight w P + walkWeight w Q ≠ 0 := by
      intro x y P Q hP hQ hPl hQl hdisj hsum
      apply hno
      refine ⟨x, P.append Q.reverse,
        isCycle_append_reverse_of_internally_disjoint P Q hP hQ hdisj (by omega), ?_⟩
      rw [walkWeight_append, walkWeight_reverse]
      exact hsum
    have hP₁_len1 : 1 ≤ P₁.length := by
      cases h : P₁ with
      | nil => exact False.elim (hbc rfl)
      | cons _ _ => simp
    have hP₂_len1 : 1 ≤ P₂.length := by
      cases h : P₂ with
      | nil => exact False.elim (hdc rfl)
      | cons _ _ => simp
    -- Cycle 1: `P₁` + `c - u - b` → `w(P₁) ≠ 0`.
    let Q1 : K.Walk c b := Walk.cons huc.symm (Walk.cons hub Walk.nil)
    have hQ1_p : Q1.IsPath := by rw [Walk.isPath_def]; simp [Q1, huc.ne.symm, hub.ne, hbc.symm]
    have hP1_ne0 : walkWeight w P₁ ≠ 0 := by
      have h := hclose P₁ Q1 hP₁_path0 hQ1_p hP₁_len1 (by simp [Q1]) (by
        intro z hz1 hz2
        simp only [Q1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz2
        rcases hz2 with h | h | h
        · exact Or.inl h
        · exact False.elim ((hP₁_in z hz1).1 h)
        · exact Or.inr h)
      have hQ1w : walkWeight w Q1 = 0 := by
        simp only [Q1, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap, hwc, hwb]
        have hz : ∀ x : ZMod 3, 2 * x + x = 0 := by decide
        exact hz s
      simpa [hQ1w] using h
    -- Cycle 2: `P₁` + `c - u - a - b` → `w(P₁) + 2*s ≠ 0`.
    let Q2 : K.Walk c b := Walk.cons huc.symm (Walk.cons hua (Walk.cons hadj_ab Walk.nil))
    have hQ2_p : Q2.IsPath := by
      rw [Walk.isPath_def]
      simp [Q2, huc.ne.symm, hua.ne, hadj_ab.ne, hac.symm, hbc.symm, hub.ne]
    have hP1_ne_s : walkWeight w P₁ + 2 * s ≠ 0 := by
      have h := hclose P₁ Q2 hP₁_path0 hQ2_p hP₁_len1 (by simp [Q2]) (by
        intro z hz1 hz2
        simp only [Q2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz2
        rcases hz2 with h | h | h | h
        · exact Or.inl h
        · exact False.elim ((hP₁_in z hz1).1 h)
        · exact False.elim ((hP₁_in z hz1).2 h)
        · exact Or.inr h)
      have hQ2w : walkWeight w Q2 = 2 * s := by
        simp only [Q2, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap, hwc, hwa, hw_ab]
        have hz : ∀ x : ZMod 3, 2 * x + (x + 2 * x) = 2 * x := by decide
        exact hz s
      simpa [hQ2w] using h
    have hP1_val : walkWeight w P₁ = 2 * s := by
      have hz : ∀ s x : ZMod 3, s ≠ 0 → x ≠ 0 → x + 2 * s ≠ 0 → x = 2 * s := by decide
      exact hz s _ hs0 hP1_ne0 hP1_ne_s
    -- Cycle 3: `P₂` + `c - u - a - d` → `w(P₂) + w(ad) ≠ 0`.
    let Q3 : K.Walk c d := Walk.cons huc.symm (Walk.cons hua (Walk.cons had Walk.nil))
    have hQ3_p : Q3.IsPath := by
      rw [Walk.isPath_def]
      simp [Q3, huc.ne.symm, hua.ne, had.ne, hac.symm, hdc.symm, hdu.symm]
    have hP2_ne0 : walkWeight w P₂ + w s(a, d) ≠ 0 := by
      have h := hclose P₂ Q3 hP₂_path0 hQ3_p hP₂_len1 (by simp [Q3]) (by
        intro z hz1 hz2
        simp only [Q3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz2
        rcases hz2 with h | h | h | h
        · exact Or.inl h
        · exact False.elim ((hP₂_in z hz1).1 h)
        · exact False.elim ((hP₂_in z hz1).2 h)
        · exact Or.inr h)
      have hQ3w : walkWeight w Q3 = w s(a, d) := by
        simp only [Q3, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap, hwc, hwa]
        have hz : ∀ x y : ZMod 3, 2 * x + (x + y) = y := by decide
        exact hz s (w s(a, d))
      simpa [hQ3w] using h
    -- Cycle 4: `P₂` + `c - u - b - a - d` → `w(P₂) + w(ad) + 2*s ≠ 0`.
    let Q4 : K.Walk c d :=
      Walk.cons huc.symm (Walk.cons hub (Walk.cons hadj_ab.symm (Walk.cons had Walk.nil)))
    have hQ4_p : Q4.IsPath := by
      rw [Walk.isPath_def]
      simp [Q4, huc.ne.symm, hub.ne, hadj_ab.ne.symm, had.ne, hbc.symm, hac.symm, hdc.symm,
        hua.ne, hdu.symm, hdb.symm]
    have hP2_ne_s : walkWeight w P₂ + w s(a, d) + 2 * s ≠ 0 := by
      have h := hclose P₂ Q4 hP₂_path0 hQ4_p hP₂_len1 (by simp [Q4]) (by
        intro z hz1 hz2
        simp only [Q4, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz2
        rcases hz2 with h | h | h | h | h
        · exact Or.inl h
        · exact False.elim ((hP₂_in z hz1).1 h)
        · exact False.elim (hb_not_P₂ (h ▸ hz1))
        · exact False.elim ((hP₂_in z hz1).2 h)
        · exact Or.inr h)
      have hQ4w : walkWeight w Q4 = w s(a, d) + 2 * s := by
        simp only [Q4, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap (a := c) (b := u), Sym2.eq_swap (a := b) (b := a), hwc, hwb, hw_ab]
        have hz : ∀ x y : ZMod 3, 2 * x + (x + (2 * x + y)) = y + 2 * x := by decide
        exact hz s (w s(a, d))
      simpa [hQ4w, add_assoc] using h
    have hP2_val : walkWeight w P₂ + w s(a, d) = 2 * s := by
      have hz : ∀ s x : ZMod 3, s ≠ 0 → x ≠ 0 → x + 2 * s ≠ 0 → x = 2 * s := by decide
      exact hz s _ hs0 hP2_ne0 hP2_ne_s
    -- Cycle 5: `(P₁.reverse.append P₂)` (`b → c → d`) + `(b - a - d)` has weight `6*s = 0`!
    let P12 : K.Walk b d := P₁.reverse.append P₂
    have hP12_p : P12.IsPath := by
      refine isPath_append_of_inter_singleton P₁.reverse P₂ hP₁_path0.reverse hP₂_path0 ?_
      intro x hx1 hx2
      exact hP_sh x (by simpa [Walk.support_reverse] using hx1) hx2
    let Q5 : K.Walk b d := Walk.cons hadj_ab.symm (Walk.cons had Walk.nil)
    have hQ5_p : Q5.IsPath := by
      rw [Walk.isPath_def]; simp [Q5, hadj_ab.ne.symm, had.ne, hdb.symm]
    have hP12_len1 : 1 ≤ P12.length := by
      simp only [P12, Walk.length_append, Walk.length_reverse]; omega
    have h5_ne := hclose P12 Q5 hP12_p hQ5_p hP12_len1 (by simp [Q5]) (by
      intro z hz1 hz2
      simp only [Q5, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz2
      rcases hz2 with h | h | h
      · exact Or.inl h
      · exfalso
        rw [Walk.mem_support_append_iff] at hz1
        rcases hz1 with h1 | h2
        · exact (hP₁_in z (by simpa [Walk.support_reverse] using h1)).2 h
        · exact (hP₂_in z h2).2 h
      · exact Or.inr h)
    apply h5_ne
    have hQ5w : walkWeight w Q5 = 2 * s + w s(a, d) := by
      simp only [Q5, walkWeight_cons, walkWeight_nil, add_zero]
      rw [Sym2.eq_swap, hw_ab]
    have hP12w : walkWeight w P12 = walkWeight w P₁ + walkWeight w P₂ := by
      simp only [P12, walkWeight_append, walkWeight_reverse]
    rw [hP12w, hQ5w, hP1_val]
    have heq : 2 * s + walkWeight w P₂ + (2 * s + w s(a, d)) =
        2 * s + 2 * s + (walkWeight w P₂ + w s(a, d)) := by ring
    rw [heq, hP2_val]
    have hz : ∀ x : ZMod 3, 2 * x + 2 * x + 2 * x = 0 := by decide
    exact hz s
  -- By `high_deg_independent`, at least one of `a, b` has degree 3.
  have hda := hdeg a
  have hdb := hdeg b
  by_cases ha3 : K.degree a = 3
  · exact hcase a b hab hac hbc hnbr hwa hwb hadj_ab ha3
  · by_cases hb3 : K.degree b = 3
    · refine hcase b a hab.symm hbc hac ?_ hwb hwa hadj_ab.symm hb3
      rw [hnbr]; ext x; simp [or_left_comm]
    · exact high_deg_independent K w ihm h3c h5 hdeg hw hno hadj_ab (by omega) (by omega)

/-- Step 7 (Monochromatic triangle killing): no monochromatic degree-3 vertex `c`
(`N(c) = {u, p, q}`, `w(cu) = w(cp) = w(cq) = t`) can have `K.Adj p q`. -/
private lemma all_t_triangle_killing
    {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3)
    (ihV : ∀ (W : Type) [Fintype W] [DecidableEq W] (M : SimpleGraph W) [DecidableRel M.Adj]
      (wM : Sym2 W → ZMod 3), Fintype.card W < Fintype.card V → IsTwoConnected M →
      (∀ x : W, 3 ≤ M.degree x) → (∀ x y : W, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (ihm : ∀ (M : SimpleGraph V) [DecidableRel M.Adj] (wM : Sym2 V → ZMod 3),
      M.edgeFinset.card < K.edgeFinset.card → IsTwoConnected M →
      (∀ x : V, 3 ≤ M.degree x) → (∀ x y : V, M.Adj x y → wM s(x, y) ≠ 0) →
      HasZeroWeightCycle M wM)
    (h3c : IsThreeConnected K) (h5 : 5 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 3 ≤ K.degree v) (hw : ∀ x y : V, K.Adj x y → w s(x, y) ≠ 0)
    (hno : ¬ HasZeroWeightCycle K w)
    {c u p q : V} (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q)
    (hnbr_c : K.neighborFinset c = {u, p, q})
    {t : ZMod 3} (hwu : w s(c, u) = t) (hwp : w s(c, p) = t) (hwq : w s(c, q) = t)
    (hadj_pq : K.Adj p q) : False := by
  classical
  have hcu : K.Adj c u := (K.mem_neighborFinset c u).mp (by rw [hnbr_c]; simp)
  have hcp : K.Adj c p := (K.mem_neighborFinset c p).mp (by rw [hnbr_c]; simp)
  have hcq : K.Adj c q := (K.mem_neighborFinset c q).mp (by rw [hnbr_c]; simp)
  have ht0 : t ≠ 0 := hwu ▸ hw c u hcu
  have h2t0 : 2 * t ≠ 0 := by
    have hz : ∀ x : ZMod 3, x ≠ 0 → 2 * x ≠ 0 := by decide
    exact hz t ht0
  have hw_pq : w s(p, q) = 2 * t := by
    have htri := triangle_weight_ne_zero hno hcp hadj_pq hcq.symm
    rw [hwp, Sym2.eq_swap (a := q) (b := c), hwq] at htri
    have hz : ∀ t x : ZMod 3, t ≠ 0 → x ≠ 0 → t + x + t ≠ 0 → x = 2 * t := by decide
    exact hz t _ ht0 (hw p q hadj_pq) htri
  have hclose : ∀ {x y : V} (P Q : K.Walk x y), P.IsPath → Q.IsPath → 1 ≤ P.length → 2 ≤ Q.length →
      (∀ z, z ∈ P.support → z ∈ Q.support → z = x ∨ z = y) →
      walkWeight w P + walkWeight w Q ≠ 0 := by
    intro x y P Q hP hQ hPl hQl hdisj hsum
    apply hno
    refine ⟨x, P.append Q.reverse,
      isCycle_append_reverse_of_internally_disjoint P Q hP hQ hdisj (by omega), ?_⟩
    rw [walkWeight_append, walkWeight_reverse]
    exact hsum
  have hpath_zero_sym : ∀ {p' q' : V}, u ≠ p' → u ≠ q' → p' ≠ q' →
      K.Adj c p' → K.Adj c q' → K.Adj p' q' →
      w s(c, p') = t → w s(c, q') = t → w s(p', q') = 2 * t →
      ∀ (P : K.Walk u p'), P.IsPath → c ∉ P.support → q' ∉ P.support → walkWeight w P = 0 := by
    intro p' q' hup' huq' hpq' hcp' hcq' hadj' hwp' hwq' hwpq' P hP hc_not hq_not
    have hPl : 1 ≤ P.length := by
      cases P with
      | nil => exact False.elim (hup' rfl)
      | cons _ _ => simp
    let Q1 : K.Walk u p' := Walk.cons hcu.symm (Walk.cons hcp' Walk.nil)
    have hQ1_p : Q1.IsPath := by rw [Walk.isPath_def]; simp [Q1, hcu.ne.symm, hcp'.ne, hup']
    have hne1 : walkWeight w P + 2 * t ≠ 0 := by
      have h := hclose P Q1 hP hQ1_p hPl (by simp [Q1]) (by
        intro z hz1 hz2
        simp only [Q1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz2
        rcases hz2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hc_not hz1)
        · exact Or.inr rfl)
      have hQ1w : walkWeight w Q1 = 2 * t := by
        simp only [Q1, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap, hwu, hwp']; ring
      simpa [hQ1w] using h
    let Q2 : K.Walk u p' := Walk.cons hcu.symm (Walk.cons hcq' (Walk.cons hadj'.symm Walk.nil))
    have hQ2_p : Q2.IsPath := by
      rw [Walk.isPath_def]
      simp [Q2, hcu.ne.symm, hcq'.ne, hadj'.ne.symm, huq', hup', hcp'.ne]
    have hne2 : walkWeight w P + t ≠ 0 := by
      have h := hclose P Q2 hP hQ2_p hPl (by simp [Q2]) (by
        intro z hz1 hz2
        simp only [Q2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz2
        rcases hz2 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hc_not hz1)
        · exact False.elim (hq_not hz1)
        · exact Or.inr rfl)
      have hQ2w : walkWeight w Q2 = t := by
        simp only [Q2, walkWeight_cons, walkWeight_nil, add_zero]
        rw [Sym2.eq_swap (a := u) (b := c), Sym2.eq_swap (a := q') (b := p'), hwu, hwq', hwpq']
        have hz : ∀ x : ZMod 3, x + (x + 2 * x) = x := by decide
        exact hz t
      simpa [hQ2w] using h
    have hz : ∀ t x : ZMod 3, t ≠ 0 → x + 2 * t ≠ 0 → x + t ≠ 0 → x = 0 := by decide
    exact hz t _ ht0 hne1 hne2
  have hpath_zero_p : ∀ (P : K.Walk u p), P.IsPath → c ∉ P.support → q ∉ P.support →
      walkWeight w P = 0 :=
    hpath_zero_sym hup huq hpq hcp hcq hadj_pq hwp hwq hw_pq
  have hpath_zero_q : ∀ (P : K.Walk u q), P.IsPath → c ∉ P.support → p ∉ P.support →
      walkWeight w P = 0 :=
    hpath_zero_sym huq hup hpq.symm hcq hcp hadj_pq.symm hwq hwp (by simpa [Sym2.eq_swap] using hw_pq)
  have hno_up : ¬ K.Adj u p := by
    intro h
    let P : K.Walk u p := Walk.cons h Walk.nil
    have hP : P.IsPath := by rw [Walk.isPath_def]; simp [P, hup]
    have h0 := hpath_zero_p P hP (by simp [P, hcu.ne, hcp.ne]) (by simp [P, huq.symm, hpq.symm])
    simp only [P, walkWeight_cons, walkWeight_nil, add_zero] at h0
    exact hw u p h h0
  have hno_uq : ¬ K.Adj u q := by
    intro h
    let P : K.Walk u q := Walk.cons h Walk.nil
    have hP : P.IsPath := by rw [Walk.isPath_def]; simp [P, huq]
    have h0 := hpath_zero_q P hP (by simp [P, hcu.ne, hcq.ne]) (by simp [P, hup.symm, hpq])
    simp only [P, walkWeight_cons, walkWeight_nil, add_zero] at h0
    exact hw u q h h0
  have hpath_ne_t_sym : ∀ {p' q' : V}, u ≠ p' → u ≠ q' → p' ≠ q' →
      K.Adj c p' → K.Adj c q' →
      w s(c, p') = t → w s(c, q') = t →
      (∀ (P : K.Walk u p'), P.IsPath → c ∉ P.support → q' ∉ P.support → walkWeight w P = 0) →
      (∀ (P : K.Walk u q'), P.IsPath → c ∉ P.support → p' ∉ P.support → walkWeight w P = 0) →
      ∀ (P : K.Walk u p'), P.IsPath → c ∉ P.support → walkWeight w P ≠ t := by
    intro p' q' hup' huq' hpq' hcp' hcq' hwp' hwq' hz_p hz_q P hP hc_not
    by_cases hq_in : q' ∈ P.support
    · let Pa := P.takeUntil q' hq_in
      let Pb := P.dropUntil q' hq_in
      have hspec : Pa.append Pb = P := P.take_spec hq_in
      have hPa_p : Pa.IsPath := Walk.isPath_of_isSubwalk (Walk.isSubwalk_takeUntil P hq_in) hP
      have hPb_p : Pb.IsPath := Walk.isPath_of_isSubwalk (Walk.isSubwalk_dropUntil P hq_in) hP
      have hc_not_a : c ∉ Pa.support := fun h => hc_not (Walk.support_takeUntil_subset_support P hq_in h)
      have hc_not_b : c ∉ Pb.support := fun h => hc_not (Walk.support_dropUntil_subset_support P hq_in h)
      have hp_not_a : p' ∉ Pa.support := by
        intro hpa
        obtain ⟨j, hj, hqj⟩ := mem_support_exists_getVert P hq_in
        obtain ⟨hPa_len, hPa_in, _⟩ := takeUntil_dropUntil_indices P hP hq_in hj hqj
        obtain ⟨r, hr, hreq⟩ := hPa_in p' hpa
        have hlen_lt : j < P.length := by
          by_contra hge
          have hjeq : j = P.length := by omega
          exact hpq' (by rw [← hqj, hjeq, getVert_length_eq])
        have heq := isPath_getVert_inj P hP (by omega) le_rfl (hreq.trans (getVert_length_eq P).symm)
        omega
      have hPa_w : walkWeight w Pa = 0 := hz_q Pa hPa_p hc_not_a hp_not_a
      have hPb_len : 1 ≤ Pb.length := by
        cases Pb with
        | nil => exact False.elim (hpq' rfl)
        | cons _ _ => simp
      let Qc : K.Walk q' p' := Walk.cons hcq'.symm (Walk.cons hcp' Walk.nil)
      have hQc_p : Qc.IsPath := by rw [Walk.isPath_def]; simp [Qc, hcq'.ne.symm, hcp'.ne, hpq'.symm]
      have hPb_ne : walkWeight w Pb + 2 * t ≠ 0 := by
        have h := hclose Pb Qc hPb_p hQc_p hPb_len (by simp [Qc]) (by
          intro z hz1 hz2
          simp only [Qc, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz2
          rcases hz2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hc_not_b hz1)
          · exact Or.inr rfl)
        have hQcw : walkWeight w Qc = 2 * t := by
          simp only [Qc, walkWeight_cons, walkWeight_nil, add_zero]
          rw [Sym2.eq_swap, hwq', hwp']; ring
        simpa [hQcw] using h
      intro hPt
      rw [← hspec, walkWeight_append, hPa_w, zero_add] at hPt
      apply hPb_ne
      rw [hPt]
      have hz : ∀ x : ZMod 3, x + 2 * x = 0 := by decide
      exact hz t
    · rw [hz_p P hP hc_not hq_in]
      exact ht0.symm
  have hbranch : ∀ {p' q' : V}, u ≠ p' → u ≠ q' → p' ≠ q' →
      K.neighborFinset c = {u, p', q'} →
      K.Adj c p' → K.Adj c q' → K.Adj p' q' → ¬ K.Adj u p' → ¬ K.Adj u q' →
      w s(c, p') = t → w s(c, q') = t → w s(p', q') = 2 * t →
      (∀ (P : K.Walk u p'), P.IsPath → c ∉ P.support → walkWeight w P ≠ t) →
      ∃ e' : V, e' ≠ c ∧ e' ≠ p' ∧ e' ≠ u ∧ K.Adj q' e' ∧
        K.neighborFinset q' = {c, p', e'} ∧ w s(q', e') = t := by
    intro p' q' hup' huq' hpq' hnbr_c' hcp' hcq' hadj' hno_up' hno_uq' hwp' hwq' hwpq' hne_t'
    let V₁ := {x : V // x ≠ c}
    let u₁ : V₁ := ⟨u, hcu.ne.symm⟩
    let p₁ : V₁ := ⟨p', hcp'.ne.symm⟩
    let q₁ : V₁ := ⟨q', hcq'.ne.symm⟩
    let K₁ : SimpleGraph V₁ :=
      { Adj := fun x y => K.Adj x.1 y.1 ∨ s(x.1, y.1) = s(u, p')
        symm := ⟨fun x y h => by
          rcases h with h | h
          · exact Or.inl h.symm
          · exact Or.inr (by simpa [Sym2.eq_swap] using h)⟩
        loopless := ⟨fun x h => by
          rcases h with h | h
          · exact K.loopless.irrefl x.1 h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hup' (h1.symm.trans h2)
            · exact hup' (h2.symm.trans h1)⟩ }
    let w₁ : Sym2 V₁ → ZMod 3 := fun e =>
      if e = s(u₁, p₁) then 2 * t else w (Sym2.map Subtype.val e)
    have he1_iff : ∀ x y : V₁, s(x, y) = s(u₁, p₁) ↔ s(x.1, y.1) = s(u, p') := by
      intro x y; rw [Sym2.eq_iff, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hw₁ : ∀ x y : V₁, K₁.Adj x y → w₁ s(x, y) ≠ 0 := by
      intro x y hxy; dsimp [w₁]
      split_ifs with he
      · exact h2t0
      · rcases hxy with h | h
        · exact hw x.1 y.1 h
        · exact False.elim (he ((he1_iff x y).mpr h))
    have hcard1_lt : Fintype.card V₁ < Fintype.card V := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have h2c₁ : IsTwoConnected K₁ := by
      have hcard3 : 3 ≤ Nat.card V₁ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      refine ⟨hcard3, ?_⟩
      intro z
      have hne : Nonempty ({z}ᶜ : Set V₁) := by
        have hc' : 3 ≤ Fintype.card V₁ := by simpa [Nat.card_eq_fintype_card] using hcard3
        obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V₁)
        by_cases hxz : x = z
        · exact ⟨⟨y, by simpa [hxz] using hxy.symm⟩⟩
        · exact ⟨⟨x, hxz⟩⟩
      refine ⟨?_⟩
      intro x y
      have hx_in : x.1.1 ∈ ({c, z.1}ᶜ : Set V) := by
        rintro (h | h); exact x.1.2 h; exact x.2 (Subtype.ext h)
      have hy_in : y.1.1 ∈ ({c, z.1}ᶜ : Set V) := by
        rintro (h | h); exact y.1.2 h; exact y.2 (Subtype.ext h)
      obtain ⟨q_w⟩ := (h3c.2 c z.1).preconnected ⟨x.1.1, hx_in⟩ ⟨y.1.1, hy_in⟩
      let g : K.induce ({c, z.1}ᶜ : Set V) →g K₁.induce ({z}ᶜ : Set V₁) :=
        ⟨fun r => ⟨⟨r.1, fun h => r.2 (Or.inl h)⟩, fun h => r.2 (Or.inr (congrArg Subtype.val h))⟩,
          fun h => Or.inl h⟩
      exact ⟨q_w.map g⟩
    have hno₁ : ¬ HasZeroWeightCycle K₁ w₁ := by
      rintro ⟨v₀, cyc, hcyc, hcw⟩
      let Sc : Set V := {x : V | x ≠ c}
      let fc : K.induce Sc ↪g K := Embedding.induce Sc
      by_cases hup_mem : s(u₁, p₁) ∈ cyc.edges
      · obtain ⟨P, hP, _, hnotup, hPw, _⟩ :=
          extract_path_of_mem_edges_isCycle (w := w₁) cyc hcyc hup_mem
        have hP_K : ∀ x y : V₁, s(x, y) ∈ P.edges → (K.induce Sc).Adj x y := by
          intro x y hxy
          rcases P.adj_of_mem_edges hxy with h | h
          · exact h
          · exact False.elim (hnotup (((he1_iff x y).mpr h) ▸ hxy))
        let PK0 : (K.induce Sc).Walk p₁ u₁ := transferWalk P hP_K
        have hPK_path0 : (PK0.map fc.toHom).reverse.IsPath := by
          rw [Walk.isPath_reverse_iff, Walk.isPath_def, Walk.support_map]
          exact (transferWalk_isPath P hP_K hP).support_nodup.map fc.injective
        have hc_not_PK0 : c ∉ (PK0.map fc.toHom).reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map]
          rintro ⟨x, _, hx⟩; exact x.2 hx
        have hPK_w0 : walkWeight w (PK0.map fc.toHom).reverse = walkWeight w₁ P := by
          rw [walkWeight_reverse, walkWeight, Walk.edges_map, transferWalk_edges, List.map_map,
            walkWeight]
          congr 1
          apply List.map_congr_left
          intro e he
          dsimp [w₁, fc]
          rw [if_neg (fun h : e = s(u₁, p₁) => hnotup (h ▸ he))]
          rfl
        let PK : K.Walk u p' := (PK0.map fc.toHom).reverse
        have hne_t := hne_t' PK hPK_path0 hc_not_PK0
        apply hne_t
        have hwup : w₁ s(u₁, p₁) = 2 * t := by simp [w₁]
        rw [hwup] at hPw
        have hsum0 : 2 * t + walkWeight w PK = 0 := by
          have : walkWeight w PK = walkWeight w₁ P := hPK_w0
          rw [this, ← hPw]; exact hcw
        have hz : ∀ t x : ZMod 3, 2 * t + x = 0 → x = t := by decide
        exact hz t _ hsum0
      · have hcyc_K : ∀ x y : V₁, s(x, y) ∈ cyc.edges → (K.induce Sc).Adj x y := by
          intro x y hxy
          rcases cyc.adj_of_mem_edges hxy with h | h
          · exact h
          · exact False.elim (hup_mem (((he1_iff x y).mpr h) ▸ hxy))
        let cK0 : (K.induce Sc).Walk v₀ v₀ := transferWalk cyc hcyc_K
        apply hno
        refine ⟨fc.toHom v₀, cK0.map fc.toHom,
          isCycle_map_of_injective fc.toHom fc.injective (transferWalk_isCycle cyc hcyc_K hcyc), ?_⟩
        have hcw_eq : walkWeight w (cK0.map fc.toHom) = walkWeight w₁ cyc := by
          rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
          congr 1
          apply List.map_congr_left
          intro e he
          dsimp [w₁, fc]
          rw [if_neg (fun h : e = s(u₁, p₁) => hup_mem (h ▸ he))]
          rfl
        rw [hcw_eq]; exact hcw
    have hdeg1_ne_q : ∀ v : V₁, v ≠ q₁ → 3 ≤ K₁.degree v := by
      intro v hvq
      have hcard_eq : (K₁.neighborFinset v).card = (K.neighborFinset v.1).card := by
        refine Finset.card_bij (fun y _ => if s(v.1, y.1) = s(u, p') then c else y.1) ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          split_ifs with he
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ hcu.symm
            · exact h1 ▸ hcp'.symm
          · rcases hy with h | h
            · exact h
            · exact False.elim (he h)
        · intro y₁ _ y₂ _ heq
          by_cases h1 : s(v.1, y₁.1) = s(u, p') <;> by_cases h2 : s(v.1, y₂.1) = s(u, p')
          · rw [Sym2.eq_iff] at h1 h2
            rcases h1 with ⟨hv1, hy1⟩ | ⟨hv1, hy1⟩ <;> rcases h2 with ⟨hv2, hy2⟩ | ⟨hv2, hy2⟩
            · exact Subtype.ext (hy1.trans hy2.symm)
            · exact False.elim (hup' (hv1.symm.trans hv2))
            · exact False.elim (hup' (hv2.symm.trans hv1))
            · exact Subtype.ext (hy1.trans hy2.symm)
          · simp only [h1, h2, ↓reduceIte] at heq; exact False.elim (y₂.2 heq.symm)
          · simp only [h1, h2, ↓reduceIte] at heq; exact False.elim (y₁.2 heq)
          · simp only [h1, h2, ↓reduceIte] at heq; exact Subtype.ext heq
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyc : y = c
          · rw [hyc] at hy
            have hv_mem : v.1 ∈ K.neighborFinset c := (K.mem_neighborFinset c v.1).mpr hy.symm
            rw [hnbr_c', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with hvu | hvp | hvq'
            · refine ⟨p₁, ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact Or.inr (by dsimp only [p₁]; rw [hvu])
              · dsimp only [p₁]; rw [hvu, if_pos rfl, hyc]
            · refine ⟨u₁, ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]
                exact Or.inr (by dsimp only [u₁]; rw [hvp, Sym2.eq_swap])
              · dsimp only [u₁]; rw [hvp, Sym2.eq_swap, if_pos rfl, hyc]
            · exact False.elim (hvq (Subtype.ext hvq'))
          · refine ⟨⟨y, hyc⟩, ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset]; exact Or.inl hy
            · have hne : s(v.1, y) ≠ s(u, p') := by
                intro heq; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hno_up' hy
                · exact hno_up' hy.symm
              simp [hne]
      change 3 ≤ (K₁.neighborFinset v).card
      rw [hcard_eq]
      exact hdeg v.1
    have hdeg_q' : K.degree q' = 3 := by
      have h3q := hdeg q'
      by_contra hne3
      have h4q : 4 ≤ K.degree q' := by omega
      apply hno₁
      refine ihV V₁ K₁ w₁ hcard1_lt h2c₁ ?_ hw₁
      intro v
      by_cases hvq : v = q₁
      · subst hvq
        have hsub : (Finset.univ.filter fun y : V₁ => y.1 ∈ (K.neighborFinset q').erase c) ⊆
            K₁.neighborFinset q₁ := by
          intro y hy
          rw [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
          rw [SimpleGraph.mem_neighborFinset]
          exact Or.inl hy.2.2
        have hcard_f : (Finset.univ.filter fun y : V₁ => y.1 ∈ (K.neighborFinset q').erase c).card =
            ((K.neighborFinset q').erase c).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy; exact (Finset.mem_filter.mp hy).2
          · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
          · intro y hy
            exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        have hle := Finset.card_le_card hsub
        rw [hcard_f, Finset.card_erase_of_mem ((K.mem_neighborFinset q' c).mpr hcq'.symm)] at hle
        change 3 ≤ (K₁.neighborFinset q₁).card
        change 4 ≤ (K.neighborFinset q').card at h4q
        omega
      · exact hdeg1_ne_q v hvq
    have hc_in_q : c ∈ K.neighborFinset q' := (K.mem_neighborFinset q' c).mpr hcq'.symm
    have hp_in_q : p' ∈ (K.neighborFinset q').erase c :=
      Finset.mem_erase.mpr ⟨hcp'.ne.symm, (K.mem_neighborFinset q' p').mpr hadj'.symm⟩
    have hcard1_q : (((K.neighborFinset q').erase c).erase p').card = 1 := by
      rw [Finset.card_erase_of_mem hp_in_q, Finset.card_erase_of_mem hc_in_q]
      change (K.neighborFinset q').card = 3 at hdeg_q'
      omega
    obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp hcard1_q
    have he'_mem : e' ∈ ((K.neighborFinset q').erase c).erase p' := by rw [he'_eq]; simp
    rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at he'_mem
    have he'p : e' ≠ p' := he'_mem.1
    have he'c : e' ≠ c := he'_mem.2.1
    have hqe' : K.Adj q' e' := he'_mem.2.2
    have he'u : e' ≠ u := fun h => hno_uq' (h ▸ hqe'.symm)
    have hnbr_q' : K.neighborFinset q' = {c, p', e'} := by
      ext x
      constructor
      · intro hx
        by_cases hxc : x = c
        · simp [hxc]
        · by_cases hxp : x = p'
          · simp [hxp]
          · have hxe : x ∈ ((K.neighborFinset q').erase c).erase p' :=
              Finset.mem_erase.mpr ⟨hxp, Finset.mem_erase.mpr ⟨hxc, hx⟩⟩
            rw [he'_eq, Finset.mem_singleton] at hxe
            simp [hxe]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact hc_in_q
        · rw [h]; exact (K.mem_neighborFinset q' p').mpr hadj'.symm
        · rw [h]; exact (K.mem_neighborFinset q' e').mpr hqe'
    have hw_qe' : w s(q', e') = t := by
      by_contra hne_t_qe
      have hw_qe2 : w s(q', e') = 2 * t := by
        have hz : ∀ t x : ZMod 3, t ≠ 0 → x ≠ 0 → x ≠ t → x = 2 * t := by decide
        exact hz t _ ht0 (hw q' e' hqe') hne_t_qe
      have hno_pe' : ¬ K.Adj p' e' := by
        intro hadj_pe
        have hnbr_q2 : K.neighborFinset q' = {p', e', c} := by
          rw [hnbr_q']; ext x; simp [or_comm, or_left_comm]
        have h22t : t = 2 * (2 * t) := by
          have hz : ∀ x : ZMod 3, x = 2 * (2 * x) := by decide
          exact hz t
        exact triangle_killing K w ihm h3c h5 hdeg hw hno he'p.symm hcp'.ne.symm he'c hnbr_q2
          (by simpa [Sym2.eq_swap] using hwpq') hw_qe2 (by rw [Sym2.eq_swap, hwq']; exact h22t) hadj_pe
      let e₁ : V₁ := ⟨e', he'c⟩
      have hp₁_ne_e₁ : p₁ ≠ e₁ := fun h => he'p (congrArg Subtype.val h).symm
      have hp₁_ne_q₁ : p₁ ≠ q₁ := fun h => hpq' (congrArg Subtype.val h)
      have he₁_ne_q₁ : e₁ ≠ q₁ := fun h => hqe'.ne.symm (congrArg Subtype.val h)
      have hno_p1e1 : ¬ K₁.Adj p₁ e₁ := by
        rintro (h | h)
        · exact hno_pe' h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hup' h1.symm
          · exact he'u h2
      have hnbr_q1 : K₁.neighborFinset q₁ = {p₁, e₁} := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · have hm : x.1 ∈ K.neighborFinset q' := (K.mem_neighborFinset q' x.1).mpr h
            rw [hnbr_q', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1
            · exact False.elim (x.2 h1)
            · exact Or.inl (Subtype.ext h1)
            · exact Or.inr (Subtype.ext h1)
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact False.elim (huq' h1.symm)
            · exact False.elim (hpq' h1.symm)
        · rintro (rfl | rfl)
          · exact Or.inl hadj'.symm
          · exact Or.inl hqe'
      let V₂ := {x : V₁ // x ≠ q₁}
      let p₂ : V₂ := ⟨p₁, hp₁_ne_q₁⟩
      let e₂ : V₂ := ⟨e₁, he₁_ne_q₁⟩
      let K₂ : SimpleGraph V₂ :=
        { Adj := fun x y => K₁.Adj x.1 y.1 ∨ (x = p₂ ∧ y = e₂) ∨ (x = e₂ ∧ y = p₂)
          symm := ⟨fun x y h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun x h => by
            rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact K₁.loopless.irrefl x.1 h
            · exact hp₁_ne_e₁ (congrArg Subtype.val (h1.symm.trans h2))
            · exact hp₁_ne_e₁ (congrArg Subtype.val (h2.symm.trans h1))⟩ }
      let w₂ : Sym2 V₂ → ZMod 3 := fun e =>
        if e = s(p₂, e₂) then t else w₁ (Sym2.map Subtype.val e)
      have hw₂ : ∀ x y : V₂, K₂.Adj x y → w₂ s(x, y) ≠ 0 := by
        intro x y hxy; dsimp [w₂]
        split_ifs with he
        · exact ht0
        · rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw₁ x.1 y.1 h
          · exact False.elim (he rfl)
          · exact False.elim (he Sym2.eq_swap)
      have hcard2_lt : Fintype.card V₂ < Fintype.card V := by
        have hlt2 : Fintype.card V₂ < Fintype.card V₁ := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨q₁⟩
          omega
        omega
      have hdeg₂ : ∀ v : V₂, 3 ≤ K₂.degree v := by
        intro v
        have hcard_eq : (K₂.neighborFinset v).card = (K₁.neighborFinset v.1).card := by
          refine Finset.card_bij (fun y _ => if s(v, y) = s(p₂, e₂) then q₁ else y.1) ?_ ?_ ?_
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy ⊢
            split_ifs with he
            · rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl hadj'
              · exact Or.inl hqe'.symm
            · rcases hy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h
              · exact False.elim (he rfl)
              · exact False.elim (he Sym2.eq_swap)
          · intro y₁ _ y₂ _ heq
            by_cases h1 : s(v, y₁) = s(p₂, e₂) <;> by_cases h2 : s(v, y₂) = s(p₂, e₂)
            · rw [Sym2.eq_iff] at h1 h2
              rcases h1 with ⟨hv1, hy1⟩ | ⟨hv1, hy1⟩ <;> rcases h2 with ⟨hv2, hy2⟩ | ⟨hv2, hy2⟩
              · exact hy1.trans hy2.symm
              · exact False.elim (hp₁_ne_e₁ (congrArg Subtype.val (hv1.symm.trans hv2)))
              · exact False.elim (hp₁_ne_e₁ (congrArg Subtype.val (hv2.symm.trans hv1)))
              · exact hy1.trans hy2.symm
            · simp only [h1, h2, ↓reduceIte] at heq; exact False.elim (y₂.2 heq.symm)
            · simp only [h1, h2, ↓reduceIte] at heq; exact False.elim (y₁.2 heq)
            · simp only [h1, h2, ↓reduceIte] at heq; exact Subtype.ext heq
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy
            by_cases hyq : y = q₁
            · subst hyq
              have hv_mem : v.1 ∈ K₁.neighborFinset q₁ := (K₁.mem_neighborFinset q₁ v.1).mpr hy.symm
              rw [hnbr_q1, Finset.mem_insert, Finset.mem_singleton] at hv_mem
              rcases hv_mem with hvp | hve
              · have hvp2 : v = p₂ := Subtype.ext hvp
                refine ⟨e₂, ?_, by simp [hvp2]⟩
                rw [SimpleGraph.mem_neighborFinset]; exact Or.inr (Or.inl ⟨hvp2, rfl⟩)
              · have hve2 : v = e₂ := Subtype.ext hve
                refine ⟨p₂, ?_, by simp [hve2, Sym2.eq_swap]⟩
                rw [SimpleGraph.mem_neighborFinset]; exact Or.inr (Or.inr ⟨hve2, rfl⟩)
            · refine ⟨⟨y, hyq⟩, ?_, ?_⟩
              · rw [SimpleGraph.mem_neighborFinset]; exact Or.inl hy
              · have hne : s(v, (⟨y, hyq⟩ : V₂)) ≠ s(p₂, e₂) := by
                  intro heq; rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have hvp : v.1 = p₁ := congrArg Subtype.val h1
                    have hye : y = e₁ := congrArg Subtype.val h2
                    exact hno_p1e1 (hvp ▸ hye ▸ hy)
                  · have hve : v.1 = e₁ := congrArg Subtype.val h1
                    have hyp : y = p₁ := congrArg Subtype.val h2
                    exact hno_p1e1 (hyp ▸ hve ▸ hy.symm)
                simp [hne]
        change 3 ≤ (K₂.neighborFinset v).card
        rw [hcard_eq]
        exact hdeg1_ne_q v.1 v.2
      have hcard2_ge3 : 3 ≤ Nat.card V₂ := by
        rw [Nat.card_eq_fintype_card]
        have hlt := K₂.degree_lt_card_verts p₂
        have h3p := hdeg₂ p₂
        omega
      have h2c₂ : IsTwoConnected K₂ :=
        isTwoConnected_suppress_deg2 K₁ h2c₁ hp₁_ne_e₁ hp₁_ne_q₁ he₁_ne_q₁ hnbr_q1 hcard2_ge3
      obtain ⟨v₀, cyc, hcyc, hcw⟩ := ihV V₂ K₂ w₂ hcard2_lt h2c₂ hdeg₂ hw₂
      let Sq : Set V₁ := {x : V₁ | x ≠ q₁}
      let fq : K₁.induce Sq ↪g K₁ := Embedding.induce Sq
      apply hno₁
      by_cases hpe_mem : s(p₂, e₂) ∈ cyc.edges
      · obtain ⟨P, hP, hPlen, hnotpe, hPw, _⟩ :=
          extract_path_of_mem_edges_isCycle (w := w₂) cyc hcyc hpe_mem
        have hP_K1 : ∀ x y : V₂, s(x, y) ∈ P.edges → (K₁.induce Sq).Adj x y := by
          intro x y hxy
          rcases P.adj_of_mem_edges hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hnotpe hxy)
          · exact False.elim (hnotpe (by simpa [Sym2.eq_swap] using hxy))
        let P10 : (K₁.induce Sq).Walk e₂ p₂ := transferWalk P hP_K1
        have hP1_path0 : (P10.map fq.toHom).IsPath := by
          rw [Walk.isPath_def, Walk.support_map]
          exact (transferWalk_isPath P hP_K1 hP).support_nodup.map fq.injective
        have hq_not_P10 : q₁ ∉ (P10.map fq.toHom).support := by
          rw [Walk.support_map, List.mem_map]; rintro ⟨x, _, hx⟩; exact x.2 hx
        have hP1_len0 : (P10.map fq.toHom).length = P.length := by
          rw [Walk.length_map, transferWalk_length]
        have hP1_w0 : walkWeight w₁ (P10.map fq.toHom) = walkWeight w₂ P := by
          rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
          congr 1
          apply List.map_congr_left
          intro e he
          dsimp [w₂, fq]
          rw [if_neg (fun h : e = s(p₂, e₂) => hnotpe (h ▸ he))]
          rfl
        let P1 : K₁.Walk e₁ p₁ := P10.map fq.toHom
        have hq_not_P1 : q₁ ∉ P1.support := hq_not_P10
        let Q1 : K₁.Walk p₁ e₁ :=
          Walk.cons (show K₁.Adj p₁ q₁ from Or.inl hadj')
            (Walk.cons (show K₁.Adj q₁ e₁ from Or.inl hqe') Walk.nil)
        have hQ1_p : Q1.IsPath := by
          rw [Walk.isPath_def]; simp [Q1, hp₁_ne_q₁, he₁_ne_q₁.symm, hp₁_ne_e₁]
        have hdisj : ∀ z, z ∈ P1.reverse.support → z ∈ Q1.support → z = p₁ ∨ z = e₁ := by
          intro z hz1 hz2
          simp only [Q1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz2
          rcases hz2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hq_not_P1 (by simpa [Walk.support_reverse] using hz1))
          · exact Or.inr rfl
        have hlen_ge3 : 3 ≤ P1.reverse.length + Q1.length := by
          rw [Walk.length_reverse]
          have : P1.length = P.length := hP1_len0
          simp only [Q1, Walk.length_cons, Walk.length_nil]; omega
        refine ⟨p₁, P1.reverse.append Q1.reverse,
          isCycle_append_reverse_of_internally_disjoint P1.reverse Q1 hP1_path0.reverse hQ1_p
            hdisj hlen_ge3, ?_⟩
        rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse]
        have hP1w : walkWeight w₁ P1 = walkWeight w₂ P := hP1_w0
        have hQ1w : walkWeight w₁ Q1 = t := by
          simp only [Q1, walkWeight_cons, walkWeight_nil, add_zero]
          have hne1 : s(p₁, q₁) ≠ s(u₁, p₁) := by
            intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hup' (congrArg Subtype.val h1).symm
            · exact huq' (congrArg Subtype.val h2).symm
          have hne2 : s(q₁, e₁) ≠ s(u₁, p₁) := by
            intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact huq' (congrArg Subtype.val h1).symm
            · exact hpq' (congrArg Subtype.val h1).symm
          dsimp [w₁]
          rw [if_neg hne1, if_neg hne2]
          change w s(p', q') + w s(q', e') = t
          rw [hwpq', hw_qe2]
          have hz : ∀ x : ZMod 3, 2 * x + 2 * x = x := by decide
          exact hz t
        have hwpe2 : w₂ s(p₂, e₂) = t := by simp [w₂]
        rw [hP1w, hQ1w, add_comm, ← hwpe2, ← hPw]
        exact hcw
      · have hcyc_K1 : ∀ x y : V₂, s(x, y) ∈ cyc.edges → (K₁.induce Sq).Adj x y := by
          intro x y hxy
          rcases cyc.adj_of_mem_edges hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hpe_mem hxy)
          · exact False.elim (hpe_mem (by simpa [Sym2.eq_swap] using hxy))
        let c10 : (K₁.induce Sq).Walk v₀ v₀ := transferWalk cyc hcyc_K1
        refine ⟨fq.toHom v₀, c10.map fq.toHom,
          isCycle_map_of_injective fq.toHom fq.injective (transferWalk_isCycle cyc hcyc_K1 hcyc), ?_⟩
        have hcw_eq : walkWeight w₁ (c10.map fq.toHom) = walkWeight w₂ cyc := by
          rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
          congr 1
          apply List.map_congr_left
          intro e he
          dsimp [w₂, fq]
          rw [if_neg (fun h : e = s(p₂, e₂) => hpe_mem (h ▸ he))]
          rfl
        rw [hcw_eq]; exact hcw
    exact ⟨e', he'c, he'p, he'u, hqe', hnbr_q', hw_qe'⟩
  obtain ⟨e, hec, hep, heu, hqe, hnbr_q, hw_qe⟩ :=
    hbranch hup huq hpq hnbr_c hcp hcq hadj_pq hno_up hno_uq hwp hwq hw_pq
      (hpath_ne_t_sym hup huq hpq hcp hcq hwp hwq hpath_zero_p hpath_zero_q)
  have hnbr_c_swap : K.neighborFinset c = {u, q, p} := by
    rw [hnbr_c]; ext x; simp [or_comm]
  obtain ⟨d, hdc, hdq, hdu, hpd, hnbr_p, hw_pd⟩ :=
    hbranch huq hup hpq.symm hnbr_c_swap hcq hcp hadj_pq.symm hno_uq hno_up hwq hwp
      (by simpa [Sym2.eq_swap] using hw_pq)
      (hpath_ne_t_sym huq hup hpq.symm hcq hcp hwq hwp hpath_zero_q hpath_zero_p)
  have hde : d ≠ e := by
    intro heq
    subst heq
    by_cases h5eq : Fintype.card V = 5
    · have hsub : K.neighborFinset u ⊆ {c, d} := by
        intro y hy
        have huy := (K.mem_neighborFinset u y).mp hy
        have h5_all : ({c, p, q, u, d} : Finset V) = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hcard5 : ({c, p, q, u, d} : Finset V).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hcp.ne, hcq.ne, hcu.ne, hdc.symm]),
              Finset.card_insert_of_notMem (by simp [hpq, hup.symm, hpd.ne]),
              Finset.card_insert_of_notMem (by simp [huq.symm, hdq.symm]),
              Finset.card_insert_of_notMem (by simp [hdu.symm]),
              Finset.card_singleton]
          omega
        have hy_in : y ∈ ({c, p, q, u, d} : Finset V) := by rw [h5_all]; exact Finset.mem_univ y
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in ⊢
        rcases hy_in with h | h | h | h | h
        · exact Or.inl h
        · exact False.elim (hno_up (h ▸ huy))
        · exact False.elim (hno_uq (h ▸ huy))
        · exact False.elim (K.loopless.irrefl u (h ▸ huy))
        · exact Or.inr h
      have hle := Finset.card_le_card hsub
      have h2cd : ({c, d} : Finset V).card ≤ 2 := Finset.card_le_two
      have h3u : 3 ≤ (K.neighborFinset u).card := hdeg u
      omega
    · have h6 : 6 ≤ Fintype.card V := by omega
      have h5_le : ({c, p, q, u, d} : Finset V).card ≤ 5 := by
        have h1 := Finset.card_insert_le c ({p, q, u, d} : Finset V)
        have h2 := Finset.card_insert_le p ({q, u, d} : Finset V)
        have h3 := Finset.card_insert_le q ({u, d} : Finset V)
        have h4 : ({u, d} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      have hlt : ({c, p, q, u, d} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hc_in : c ∈ ({u, d}ᶜ : Set V) := by rintro (h | h); exact hcu.ne h; exact hdc.symm h
      have hz_in : z ∈ ({u, d}ᶜ : Set V) := by rintro (h | h); exact hz.2.2.2.1 h; exact hz.2.2.2.2 h
      obtain ⟨w_walk⟩ := (h3c.2 u d).preconnected ⟨c, hc_in⟩ ⟨z, hz_in⟩
      obtain ⟨v1, hv1, v2, hv2, hadj, _, _⟩ :=
        exists_edge_exiting_set {x : ({u, d}ᶜ : Set V) | x.1 = c ∨ x.1 = p ∨ x.1 = q} w_walk
          (Or.inl rfl) (by rintro (h | h | h); exact hz.1 h; exact hz.2.1 h; exact hz.2.2.1 h)
      rcases hv1 with h1 | h1 | h1
      · have hm : v2.1 ∈ K.neighborFinset c :=
          (K.mem_neighborFinset c v2.1).mpr (by simpa [h1] using hadj)
        rw [hnbr_c, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact v2.2 (Or.inl h)
        · exact hv2 (Or.inr (Or.inl h))
        · exact hv2 (Or.inr (Or.inr h))
      · have hm : v2.1 ∈ K.neighborFinset p :=
          (K.mem_neighborFinset p v2.1).mpr (by simpa [h1] using hadj)
        rw [hnbr_p, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hv2 (Or.inl h)
        · exact hv2 (Or.inr (Or.inr h))
        · exact v2.2 (Or.inr h)
      · have hm : v2.1 ∈ K.neighborFinset q :=
          (K.mem_neighborFinset q v2.1).mpr (by simpa [h1] using hadj)
        rw [hnbr_q, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hv2 (Or.inl h)
        · exact hv2 (Or.inr (Or.inl h))
        · exact v2.2 (Or.inr h)
  have hno_cd : ¬ K.Adj c d := by
    intro hadj_cd
    have hnbr_p2 : K.neighborFinset p = {c, d, q} := by
      rw [hnbr_p]; ext x; simp [or_comm]
    exact triangle_killing K w ihm h3c h5 hdeg hw hno hdc.symm hcq.ne hdq hnbr_p2
      (by simpa [Sym2.eq_swap] using hwp) hw_pd hw_pq hadj_cd
  have hno_ce : ¬ K.Adj c e := by
    intro hadj_ce
    have hnbr_q2 : K.neighborFinset q = {c, e, p} := by
      rw [hnbr_q]; ext x; simp [or_comm]
    exact triangle_killing K w ihm h3c h5 hdeg hw hno hec.symm hcp.ne hep hnbr_q2
      (by simpa [Sym2.eq_swap] using hwq) hw_qe (by simpa [Sym2.eq_swap] using hw_pq) hadj_ce
  have hne_edges : s(c, d) ≠ s(c, e) := by
    intro heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hde h2
    · exact hec h1.symm
  have hnbr_p_ds : K.neighborFinset p = {c, d, q} := by
    rw [hnbr_p]; ext x; simp [or_comm]
  have hnbr_q_ds : K.neighborFinset q = {p, c, e} := by
    rw [hnbr_q]; ext x; simp [or_left_comm]
  let V'' := {x : V // x ≠ p ∧ x ≠ q}
  let c'' : V'' := ⟨c, hcp.ne, hcq.ne⟩
  let d'' : V'' := ⟨d, hpd.ne.symm, hdq⟩
  let e'' : V'' := ⟨e, hep, hqe.ne.symm⟩
  let K'' : SimpleGraph V'' :=
    { Adj := fun x y => K.Adj x.1 y.1 ∨ s(x.1, y.1) = s(c, d) ∨ s(x.1, y.1) = s(c, e)
      symm := ⟨fun x y h => by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl (by simpa [Sym2.eq_swap] using h))
        · exact Or.inr (Or.inr (by simpa [Sym2.eq_swap] using h))⟩
      loopless := ⟨fun x h => by
        rcases h with h | h | h
        · exact K.loopless.irrefl x.1 h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hdc.symm (h1.symm.trans h2)
          · exact hdc.symm (h2.symm.trans h1)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hec.symm (h1.symm.trans h2)
          · exact hec.symm (h2.symm.trans h1)⟩ }
  obtain ⟨hcard_lt, hdeg'', h2c''⟩ :=
    doubleSplit_props K h3c h5 hdeg hadj_pq hdc.symm hcq.ne hdq hec.symm hcp.ne hep
      hnbr_p_ds hnbr_q_ds hno_cd hno_ce hne_edges
  let w'' : Sym2 V'' → ZMod 3 := fun e0 =>
    if e0 = s(c'', d'') then 2 * t else if e0 = s(c'', e'') then 2 * t
    else w (Sym2.map Subtype.val e0)
  have he_iff_cd : ∀ x y : V'', s(x, y) = s(c'', d'') ↔ s(x.1, y.1) = s(c, d) := by
    intro x y; rw [Sym2.eq_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have he_iff_ce : ∀ x y : V'', s(x, y) = s(c'', e'') ↔ s(x.1, y.1) = s(c, e) := by
    intro x y; rw [Sym2.eq_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hne_e'' : s(c'', d'') ≠ s(c'', e'') := fun h => hne_edges ((he_iff_cd c'' e'').mp h.symm).symm
  have hw'' : ∀ x y : V'', K''.Adj x y → w'' s(x, y) ≠ 0 := by
    intro x y hxy; dsimp [w'']
    split_ifs with h1 h2
    · exact h2t0
    · exact h2t0
    · rcases hxy with h | h | h
      · exact hw x.1 y.1 h
      · exact False.elim (h1 ((he_iff_cd x y).mpr h))
      · exact False.elim (h2 ((he_iff_ce x y).mpr h))
  obtain ⟨v₀, cyc, hcyc, hcw⟩ := ihV V'' K'' w'' hcard_lt h2c'' hdeg'' hw''
  let Spq : Set V := {x : V | x ≠ p ∧ x ≠ q}
  let fpq : K.induce Spq ↪g K := Embedding.induce Spq
  have hlift_clean : ∀ {x y : V''} (P : K''.Walk x y),
      s(c'', d'') ∉ P.edges → s(c'', e'') ∉ P.edges →
      ∃ Q : K.Walk x.1 y.1,
        (P.IsPath → Q.IsPath) ∧ Q.length = P.length ∧
        (∀ z ∈ Q.support, ∃ z' ∈ P.support, z'.1 = z) ∧
        walkWeight w Q = walkWeight w'' P := by
    intro x y P hno1 hno2
    have hP_K : ∀ r₁ r₂ : V'', s(r₁, r₂) ∈ P.edges → (K.induce Spq).Adj r₁ r₂ := by
      intro r₁ r₂ hmem
      rcases P.adj_of_mem_edges hmem with h | h | h
      · exact h
      · exact False.elim (hno1 (((he_iff_cd r₁ r₂).mpr h) ▸ hmem))
      · exact False.elim (hno2 (((he_iff_ce r₁ r₂).mpr h) ▸ hmem))
    let Q0 : (K.induce Spq).Walk x y := transferWalk P hP_K
    have hpath0 : P.IsPath → (Q0.map fpq.toHom).IsPath := fun hP => by
      rw [Walk.isPath_def, Walk.support_map]
      exact (transferWalk_isPath P hP_K hP).support_nodup.map fpq.injective
    have hlen0 : (Q0.map fpq.toHom).length = P.length := by
      rw [Walk.length_map, transferWalk_length]
    have hsup0 : ∀ z ∈ (Q0.map fpq.toHom).support, ∃ z' ∈ P.support, z'.1 = z := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z', hz', rfl⟩
      exact ⟨z', by simpa [Q0, transferWalk_support] using hz', rfl⟩
    have hw0 : walkWeight w (Q0.map fpq.toHom) = walkWeight w'' P := by
      rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
      congr 1
      apply List.map_congr_left
      intro e0 he0
      dsimp [w'', fpq]
      rw [if_neg (fun h : e0 = s(c'', d'') => hno1 (h ▸ he0)),
          if_neg (fun h : e0 = s(c'', e'') => hno2 (h ▸ he0))]
      rfl
    exact ⟨Q0.map fpq.toHom, hpath0, hlen0, hsup0, hw0⟩
  have hwcd'' : w'' s(c'', d'') = 2 * t := by simp [w'']
  have hwce'' : w'' s(c'', e'') = 2 * t := by simp [w'', hne_e''.symm]
  by_cases he1 : s(c'', d'') ∈ cyc.edges
  · obtain ⟨P, hP, hPlen, hP_no1, hPw, _⟩ :=
      extract_path_of_mem_edges_isCycle (w := w'') cyc hcyc he1
    by_cases he2 : s(c'', e'') ∈ P.edges
    · obtain ⟨p₁, q₁, P₁, P₂, hpair, hP₁, hP₂, hdisjP, heP₁, _, _, _, hPsplit⟩ :=
        split_path_at_edge (w := w'') P hP he2
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hdisjP c'' (Walk.end_mem_support P₁) (Walk.end_mem_support P₂))
      · have hP2_nil : P₂.Nil := Walk.isPath_iff_nil.mp hP₂
        have hP2_w : walkWeight w'' P₂ = 0 := by
          cases P₂ with
          | nil => rfl
          | cons _ _ => simp at hP2_nil
        have hP₁_no1 : s(c'', d'') ∉ P₁.edges := fun h => hP_no1 (heP₁ _ h).1
        have hP₁_no2 : s(c'', e'') ∉ P₁.edges := fun h => (heP₁ _ h).2 rfl
        obtain ⟨Q₁, hQ₁_p, _, hQ₁_sup, hQ₁_w⟩ := hlift_clean P₁ hP₁_no1 hP₁_no2
        have hp_not_Q₁ : p ∉ Q₁.support := fun h => by
          obtain ⟨z', _, hz'⟩ := hQ₁_sup p h; exact z'.2.1 hz'
        have hq_not_Q₁ : q ∉ Q₁.support := fun h => by
          obtain ⟨z', _, hz'⟩ := hQ₁_sup q h; exact z'.2.2 hz'
        have hQ₁_len : 1 ≤ Q₁.length := by
          cases Q₁ with
          | nil => exact False.elim (hde rfl)
          | cons _ _ => simp
        let bridgePQ : K.Walk d e :=
          Walk.cons hpd.symm (Walk.cons hadj_pq (Walk.cons hqe Walk.nil))
        have hbPQ_p : bridgePQ.IsPath := by
          rw [Walk.isPath_def]
          simp [bridgePQ, hpd.ne.symm, hadj_pq.ne, hqe.ne, hdq, hde, hep.symm]
        have hne := hclose Q₁ bridgePQ (hQ₁_p hP₁) hbPQ_p hQ₁_len (by simp [bridgePQ]) (by
          intro z hz1 hz2
          simp only [bridgePQ, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz2
          rcases hz2 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hp_not_Q₁ hz1)
          · exact False.elim (hq_not_Q₁ hz1)
          · exact Or.inr rfl)
        apply hne
        have hbPQ_w : walkWeight w bridgePQ = t := by
          simp only [bridgePQ, walkWeight_cons, walkWeight_nil, add_zero]
          rw [Sym2.eq_swap (a := d) (b := p), hw_pd, hw_pq, hw_qe]
          have hz : ∀ x : ZMod 3, x + (2 * x + x) = x := by decide
          exact hz t
        rw [hQ₁_w, hbPQ_w]
        rw [hwcd'', hPsplit, hwce'', hP2_w, add_zero] at hPw
        have hz : ∀ t a : ZMod 3, 2 * t + (a + 2 * t) = 0 → a + t = 0 := by decide
        exact hz t _ (hPw.symm.trans hcw)
    · obtain ⟨Q, hQ_p, hQ_len, hQ_sup, hQ_w⟩ := hlift_clean P hP_no1 he2
      have hp_not_Q : p ∉ Q.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ_sup p h; exact z'.2.1 hz'
      let bridgeP : K.Walk c d := Walk.cons hcp (Walk.cons hpd Walk.nil)
      have hbP_p : bridgeP.IsPath := by
        rw [Walk.isPath_def]; simp [bridgeP, hcp.ne, hpd.ne, hdc.symm]
      have hdisj : ∀ z, z ∈ Q.reverse.support → z ∈ bridgeP.support → z = c ∨ z = d := by
        intro z hz1 hz2
        simp only [bridgeP, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hp_not_Q (by simpa [Walk.support_reverse] using hz1))
        · exact Or.inr rfl
      have hlen_fin : 3 ≤ Q.reverse.length + bridgeP.length := by
        rw [Walk.length_reverse, hQ_len]; simp only [bridgeP, Walk.length_cons, Walk.length_nil]; omega
      apply hno
      refine ⟨c, Q.reverse.append bridgeP.reverse,
        isCycle_append_reverse_of_internally_disjoint Q.reverse bridgeP (hQ_p hP).reverse hbP_p
          hdisj hlen_fin, ?_⟩
      rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse, hQ_w]
      have hbP_w : walkWeight w bridgeP = 2 * t := by
        simp only [bridgeP, walkWeight_cons, walkWeight_nil, add_zero]
        rw [hwp, hw_pd]; ring
      rw [hbP_w, add_comm, ← hwcd'', ← hPw]
      exact hcw
  · by_cases he2 : s(c'', e'') ∈ cyc.edges
    · obtain ⟨P, hP, hPlen, hP_no2, hPw, hPperm⟩ :=
        extract_path_of_mem_edges_isCycle (w := w'') cyc hcyc he2
      have hP_no1 : s(c'', d'') ∉ P.edges :=
        fun h => he1 (hPperm.mem_iff.mp (List.mem_cons_of_mem _ h))
      obtain ⟨Q, hQ_p, hQ_len, hQ_sup, hQ_w⟩ := hlift_clean P hP_no1 hP_no2
      have hq_not_Q : q ∉ Q.support := fun h => by
        obtain ⟨z', _, hz'⟩ := hQ_sup q h; exact z'.2.2 hz'
      let bridgeQ : K.Walk c e := Walk.cons hcq (Walk.cons hqe Walk.nil)
      have hbQ_p : bridgeQ.IsPath := by
        rw [Walk.isPath_def]; simp [bridgeQ, hcq.ne, hqe.ne, hec.symm]
      have hdisj : ∀ z, z ∈ Q.reverse.support → z ∈ bridgeQ.support → z = c ∨ z = e := by
        intro z hz1 hz2
        simp only [bridgeQ, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hq_not_Q (by simpa [Walk.support_reverse] using hz1))
        · exact Or.inr rfl
      have hlen_fin : 3 ≤ Q.reverse.length + bridgeQ.length := by
        rw [Walk.length_reverse, hQ_len]; simp only [bridgeQ, Walk.length_cons, Walk.length_nil]; omega
      apply hno
      refine ⟨c, Q.reverse.append bridgeQ.reverse,
        isCycle_append_reverse_of_internally_disjoint Q.reverse bridgeQ (hQ_p hP).reverse hbQ_p
          hdisj hlen_fin, ?_⟩
      rw [walkWeight_append, walkWeight_reverse, walkWeight_reverse, hQ_w]
      have hbQ_w : walkWeight w bridgeQ = 2 * t := by
        simp only [bridgeQ, walkWeight_cons, walkWeight_nil, add_zero]
        rw [hwq, hw_qe]; ring
      rw [hbQ_w, add_comm, ← hwce'', ← hPw]
      exact hcw
    · have hcyc_K : ∀ x y : V'', s(x, y) ∈ cyc.edges → (K.induce Spq).Adj x y := by
        intro x y hxy
        rcases cyc.adj_of_mem_edges hxy with h | h | h
        · exact h
        · exact False.elim (he1 (((he_iff_cd x y).mpr h) ▸ hxy))
        · exact False.elim (he2 (((he_iff_ce x y).mpr h) ▸ hxy))
      let cK0 : (K.induce Spq).Walk v₀ v₀ := transferWalk cyc hcyc_K
      apply hno
      refine ⟨fpq.toHom v₀, cK0.map fpq.toHom,
        isCycle_map_of_injective fpq.toHom fpq.injective (transferWalk_isCycle cyc hcyc_K hcyc), ?_⟩
      have hcw_eq : walkWeight w (cK0.map fpq.toHom) = walkWeight w'' cyc := by
        rw [walkWeight, Walk.edges_map, transferWalk_edges, List.map_map, walkWeight]
        congr 1
        apply List.map_congr_left
        intro e0 he0
        dsimp [w'', fpq]
        rw [if_neg (fun h : e0 = s(c'', d'') => he1 (h ▸ he0)),
            if_neg (fun h : e0 = s(c'', e'') => he2 (h ▸ he0))]
        rfl
      rw [hcw_eq]; exact hcw

/-- A degree-3 vertex `u` is mixed if two incident edges share a color `s` and the third has
color `2 * s`. -/
private def IsMixed {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3) (u : V) : Prop :=
  ∃ (a b c : V) (s : ZMod 3), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    K.neighborFinset u = {a, b, c} ∧ w s(u, a) = s ∧ w s(u, b) = s ∧ w s(u, c) = 2 * s

/-- Sum of incident edge weights at `u`; for a mixed vertex `u` with arm color `s`, this equals
`s + s + 2 * s = s` in `ZMod 3`. -/
private def armColor {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (w : Sym2 V → ZMod 3) (u : V) : ZMod 3 :=
  ∑ x ∈ K.neighborFinset u, w s(u, x)

/-- Walk of length `k` following the functional map `f` from `z`. -/
private def orbitWalk {V : Type*} {K : SimpleGraph V} {M : Type*} (val : M → V)
    (f : M → M) (hf : ∀ x : M, K.Adj (val x) (val (f x))) (z : M) :
    (k : ℕ) → K.Walk (val z) (val (f^[k] z))
  | 0 => Walk.nil
  | k + 1 =>
    (Walk.cons (hf z) (orbitWalk val f hf (f z) k)).copy rfl
      (by rw [← Function.iterate_succ_apply])

/-- Core weighted Chen–Saito theorem: every finite 2-connected simple graph with `δ(K) ≥ 3`
and edge weights in `{1, 2}` (`ZMod 3 \ {0}`) has a cycle of total weight `0` in `ZMod 3`. -/
private lemma weighted_two_connected :
    ∀ (n m : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (K : SimpleGraph V) [DecidableRel K.Adj] (w : Sym2 V → ZMod 3),
      Fintype.card V = n → K.edgeFinset.card = m →
      IsTwoConnected K →
      (∀ v : V, 3 ≤ K.degree v) →
      (∀ u v : V, K.Adj u v → w s(u, v) ≠ 0) →
      HasZeroWeightCycle K w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihN =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihM =>
      intro V _ _ K _ w hcard hedge h2c hdeg hw
      classical
      by_contra hno
      have ihV : ∀ (W : Type) [Fintype W] [DecidableEq W] (M : SimpleGraph W) [DecidableRel M.Adj]
          (wM : Sym2 W → ZMod 3), Fintype.card W < Fintype.card V → IsTwoConnected M →
          (∀ x : W, 3 ≤ M.degree x) → (∀ x y : W, M.Adj x y → wM s(x, y) ≠ 0) →
          HasZeroWeightCycle M wM := fun W _ _ M _ wM hlt h2 h3 hwM =>
        ihN (Fintype.card W) (hcard ▸ hlt) M.edgeFinset.card W M wM rfl rfl h2 h3 hwM
      have ihm : ∀ (M : SimpleGraph V) [DecidableRel M.Adj] (wM : Sym2 V → ZMod 3),
          M.edgeFinset.card < K.edgeFinset.card → IsTwoConnected M →
          (∀ x : V, 3 ≤ M.degree x) → (∀ x y : V, M.Adj x y → wM s(x, y) ≠ 0) →
          HasZeroWeightCycle M wM := fun M _ wM hlt h2 h3 hwM =>
        ihM M.edgeFinset.card (hedge ▸ hlt) V M wM hcard rfl h2 h3 hwM
      have h3c : IsThreeConnected K := isThreeConnected_of_minimal K w ihV h2c hdeg hw hno
      have h4 : 4 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using h3c.1
      have h5 : 5 ≤ Fintype.card V := by
        by_contra hlt5
        have hcard4 : Fintype.card V = 4 := by omega
        exact hno (k4_weighted_has_zero_cycle K w hcard4 hdeg hw)
      have harmColor_eq : ∀ {u a b c : V} {s : ZMod 3}, a ≠ b → a ≠ c → b ≠ c →
          K.neighborFinset u = {a, b, c} → w s(u, a) = s → w s(u, b) = s → w s(u, c) = 2 * s →
          armColor K w u = s := by
        intro u a b c s hab hac hbc hnbr hwa hwb hwc
        unfold armColor
        rw [hnbr, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
          Finset.sum_singleton, hwa, hwb, hwc]
        have hz : ∀ x : ZMod 3, x + (x + 2 * x) = x := by decide
        exact hz s
      have hdeg3_dichot : ∀ u : V, K.degree u = 3 →
          IsMixed K w u ∨ ∃ (a b c : V) (t : ZMod 3), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            K.neighborFinset u = {a, b, c} ∧ w s(u, a) = t ∧ w s(u, b) = t ∧ w s(u, c) = t := by
        intro u hdu
        obtain ⟨a, b, c, hab, hac, hbc, hnbr⟩ := Finset.card_eq_three.mp hdu
        have hua : K.Adj u a := (K.mem_neighborFinset u a).mp (by rw [hnbr]; simp)
        have hub : K.Adj u b := (K.mem_neighborFinset u b).mp (by rw [hnbr]; simp)
        have huc : K.Adj u c := (K.mem_neighborFinset u c).mp (by rw [hnbr]; simp)
        have hz : ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 →
            (x = y ∧ y = z) ∨ (x = y ∧ z = 2 * x) ∨ (x = z ∧ y = 2 * x) ∨ (y = z ∧ x = 2 * y) := by
          decide
        rcases hz _ _ _ (hw u a hua) (hw u b hub) (hw u c huc) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨a, b, c, w s(u, a), hab, hac, hbc, hnbr, rfl, h1.symm, (h1.trans h2).symm⟩
        · exact Or.inl ⟨a, b, c, w s(u, a), hab, hac, hbc, hnbr, rfl, h1.symm, h2⟩
        · refine Or.inl ⟨a, c, b, w s(u, a), hac, hab, hbc.symm, ?_, rfl, h1.symm, h2⟩
          rw [hnbr]; ext x; simp [or_comm]
        · refine Or.inl ⟨b, c, a, w s(u, b), hbc, hab.symm, hac.symm, ?_, rfl, h1.symm, h2⟩
          rw [hnbr]; ext x; simp [or_comm, or_left_comm]
      have hmixed_nonempty : ∃ u : V, IsMixed K w u := by
        obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        have hpos : 0 < (K.neighborFinset v₀).card := by
          have h3 := hdeg v₀; change 3 ≤ (K.neighborFinset v₀).card at h3; omega
        obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos
        have hv01 : K.Adj v₀ v₁ := (K.mem_neighborFinset v₀ v₁).mp hv₁
        have hex3 : ∃ u : V, K.degree u = 3 := by
          have hd0 := hdeg v₀
          have hd1 := hdeg v₁
          by_cases h0 : K.degree v₀ = 3
          · exact ⟨v₀, h0⟩
          · by_cases h1 : K.degree v₁ = 3
            · exact ⟨v₁, h1⟩
            · exact False.elim (high_deg_independent K w ihm h3c h5 hdeg hw hno hv01
                (by omega) (by omega))
        rcases hex3 with ⟨u, hdu⟩
        rcases hdeg3_dichot u hdu with hmix | ⟨a, b, c, t, hab, hac, hbc, hnbr_u, hwa, hwb, hwc⟩
        · exact ⟨u, hmix⟩
        · have hno_ab : ¬ K.Adj a b := fun hadj_ab =>
            all_t_triangle_killing K w ihV ihm h3c h5 hdeg hw hno hac.symm hbc.symm hab
              (by rw [hnbr_u]; ext x; simp [or_comm, or_left_comm]) hwc hwa hwb hadj_ab
          have hdc : K.degree c = 3 :=
            splitting_off K w ihV h3c h5 hdeg hw hno hab hac hbc hnbr_u hwa hwb hno_ab
          rcases hdeg3_dichot c hdc with hmix_c | ⟨x₁, x₂, x₃, t', h12, h13, h23, hnbr_c0, hx1, hx2, hx3⟩
          · exact ⟨c, hmix_c⟩
          · exfalso
            have huc : K.Adj u c := (K.mem_neighborFinset u c).mp (by rw [hnbr_u]; simp)
            have hu_in_c : u ∈ K.neighborFinset c := (K.mem_neighborFinset c u).mpr huc.symm
            have hcard2 : ((K.neighborFinset c).erase u).card = 2 := by
              rw [Finset.card_erase_of_mem hu_in_c]; change (K.neighborFinset c).card = 3 at hdc; omega
            obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hcard2
            have hp_mem : p ∈ (K.neighborFinset c).erase u := by rw [hpq_eq]; simp
            have hq_mem : q ∈ (K.neighborFinset c).erase u := by rw [hpq_eq]; simp
            rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp_mem hq_mem
            have hnbr_c : K.neighborFinset c = {u, p, q} := by
              ext x
              constructor
              · intro hx
                by_cases hxu : x = u
                · simp [hxu]
                · have hxm : x ∈ (K.neighborFinset c).erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
                  rw [hpq_eq, Finset.mem_insert, Finset.mem_singleton] at hxm
                  rcases hxm with rfl | rfl <;> simp
              · intro hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with h | h | h
                · rw [h]; exact hu_in_c
                · rw [h]; exact (K.mem_neighborFinset c p).mpr hp_mem.2
                · rw [h]; exact (K.mem_neighborFinset c q).mpr hq_mem.2
            have hall_t' : ∀ y ∈ K.neighborFinset c, w s(c, y) = t' := by
              intro y hy
              rw [hnbr_c0, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have hwcu : w s(c, u) = t' := hall_t' u hu_in_c
            have hwp : w s(c, p) = t' := hall_t' p ((K.mem_neighborFinset c p).mpr hp_mem.2)
            have hwq : w s(c, q) = t' := hall_t' q ((K.mem_neighborFinset c q).mpr hq_mem.2)
            have hadj_pq : K.Adj p q :=
              double_splitting_off K w ihV h3c h5 hdeg hw hno hab hac hbc hpq hp_mem.1 hq_mem.1
                hnbr_u hnbr_c hwa hwb hwp hwq hno_ab
            exact all_t_triangle_killing K w ihV ihm h3c h5 hdeg hw hno hp_mem.1.symm hq_mem.1.symm
              hpq hnbr_c hwcu hwp hwq hadj_pq
      have hstem_step : ∀ u : V, IsMixed K w u →
          ∃ c : V, IsMixed K w c ∧ K.Adj u c ∧
            w s(u, c) = 2 * armColor K w u ∧
            armColor K w c = 2 * armColor K w u ∧
            armColor K w u ≠ 0 := by
        rintro u ⟨a, b, c, s, hab, hac, hbc, hnbr_u, hwa, hwb, hwc⟩
        have hua : K.Adj u a := (K.mem_neighborFinset u a).mp (by rw [hnbr_u]; simp)
        have huc : K.Adj u c := (K.mem_neighborFinset u c).mp (by rw [hnbr_u]; simp)
        have hs0 : s ≠ 0 := hwa ▸ hw u a hua
        have harm_u : armColor K w u = s := harmColor_eq hab hac hbc hnbr_u hwa hwb hwc
        have hno_ab : ¬ K.Adj a b := fun hadj_ab =>
          triangle_killing K w ihm h3c h5 hdeg hw hno hab hac hbc hnbr_u hwa hwb hwc hadj_ab
        have hdc : K.degree c = 3 :=
          splitting_off K w ihV h3c h5 hdeg hw hno hab hac hbc hnbr_u hwa hwb hno_ab
        have hu_in_c : u ∈ K.neighborFinset c := (K.mem_neighborFinset c u).mpr huc.symm
        have hcard2 : ((K.neighborFinset c).erase u).card = 2 := by
          rw [Finset.card_erase_of_mem hu_in_c]; change (K.neighborFinset c).card = 3 at hdc; omega
        obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hcard2
        have hp_mem : p ∈ (K.neighborFinset c).erase u := by rw [hpq_eq]; simp
        have hq_mem : q ∈ (K.neighborFinset c).erase u := by rw [hpq_eq]; simp
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp_mem hq_mem
        have hnbr_c : K.neighborFinset c = {u, p, q} := by
          ext x
          constructor
          · intro hx
            by_cases hxu : x = u
            · simp [hxu]
            · have hxm : x ∈ (K.neighborFinset c).erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
              rw [hpq_eq, Finset.mem_insert, Finset.mem_singleton] at hxm
              rcases hxm with rfl | rfl <;> simp
          · intro hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h | h | h
            · rw [h]; exact hu_in_c
            · rw [h]; exact (K.mem_neighborFinset c p).mpr hp_mem.2
            · rw [h]; exact (K.mem_neighborFinset c q).mpr hq_mem.2
        have hwcu : w s(c, u) = 2 * s := by simpa [Sym2.eq_swap] using hwc
        have hne_pq_w : w s(c, p) ≠ w s(c, q) := by
          intro heq
          have hadj_pq : K.Adj p q :=
            double_splitting_off K w ihV h3c h5 hdeg hw hno hab hac hbc hpq hp_mem.1 hq_mem.1
              hnbr_u hnbr_c hwa hwb rfl heq.symm hno_ab
          by_cases hsame : w s(c, p) = 2 * s
          · exact all_t_triangle_killing K w ihV ihm h3c h5 hdeg hw hno hp_mem.1.symm hq_mem.1.symm
              hpq hnbr_c hwcu hsame (heq.symm.trans hsame) hadj_pq
          · have h2t : 2 * s = 2 * w s(c, p) := by
              have hz : ∀ s t : ZMod 3, s ≠ 0 → t ≠ 0 → t ≠ 2 * s → 2 * s = 2 * t := by decide
              exact hz s _ hs0 (hw c p hp_mem.2) hsame
            have hnbr_c2 : K.neighborFinset c = {p, q, u} := by
              rw [hnbr_c]; ext x; simp [or_comm, or_left_comm]
            exact triangle_killing K w ihm h3c h5 hdeg hw hno hpq hp_mem.1 hq_mem.1 hnbr_c2
              rfl heq.symm (hwcu.trans h2t) hadj_pq
        have hz_pair : ∀ s x y : ZMod 3, s ≠ 0 → x ≠ 0 → y ≠ 0 → x ≠ y →
            (x = 2 * s ∧ y = 2 * (2 * s)) ∨ (y = 2 * s ∧ x = 2 * (2 * s)) := by decide
        rcases hz_pair s _ _ hs0 (hw c p hp_mem.2) (hw c q hq_mem.2) hne_pq_w with
            ⟨hxp, hyq⟩ | ⟨hyq, hxp⟩
        · have hmix_c : IsMixed K w c :=
            ⟨u, p, q, 2 * s, hp_mem.1.symm, hq_mem.1.symm, hpq, hnbr_c, hwcu, hxp, hyq⟩
          have harm_c : armColor K w c = 2 * s :=
            harmColor_eq hp_mem.1.symm hq_mem.1.symm hpq hnbr_c hwcu hxp hyq
          exact ⟨c, hmix_c, huc, by rw [harm_u]; exact hwc, by rw [harm_u]; exact harm_c,
            harm_u ▸ hs0⟩
        · have hnbr_c2 : K.neighborFinset c = {u, q, p} := by
            rw [hnbr_c]; ext x; simp [or_comm]
          have hmix_c : IsMixed K w c :=
            ⟨u, q, p, 2 * s, hq_mem.1.symm, hp_mem.1.symm, hpq.symm, hnbr_c2, hwcu, hyq, hxp⟩
          have harm_c : armColor K w c = 2 * s :=
            harmColor_eq hq_mem.1.symm hp_mem.1.symm hpq.symm hnbr_c2 hwcu hyq hxp
          exact ⟨c, hmix_c, huc, by rw [harm_u]; exact hwc, by rw [harm_u]; exact harm_c,
            harm_u ▸ hs0⟩
      let M := {u : V // IsMixed K w u}
      let f : M → M := fun x =>
        ⟨Classical.choose (hstem_step x.1 x.2), (Classical.choose_spec (hstem_step x.1 x.2)).1⟩
      have hf_adj : ∀ x : M, K.Adj x.1 (f x).1 :=
        fun x => (Classical.choose_spec (hstem_step x.1 x.2)).2.1
      have hf_w : ∀ x : M, w s(x.1, (f x).1) = 2 * armColor K w x.1 :=
        fun x => (Classical.choose_spec (hstem_step x.1 x.2)).2.2.1
      have hf_arm : ∀ x : M, armColor K w (f x).1 = 2 * armColor K w x.1 :=
        fun x => (Classical.choose_spec (hstem_step x.1 x.2)).2.2.2.1
      have hf_ne0 : ∀ x : M, armColor K w x.1 ≠ 0 :=
        fun x => (Classical.choose_spec (hstem_step x.1 x.2)).2.2.2.2
      have hf_ne : ∀ x : M, f x ≠ x := fun x h =>
        K.loopless.irrefl x.1 (by simpa [h] using hf_adj x)
      have hff_ne : ∀ x : M, f (f x) ≠ x := by
        intro x h
        have h1 : w s((f x).1, x.1) = 2 * armColor K w x.1 := by rw [Sym2.eq_swap]; exact hf_w x
        have h2 : w s((f x).1, x.1) = 2 * (2 * armColor K w x.1) := by
          have := hf_w (f x); rw [h, hf_arm x] at this; exact this
        have h3 : 2 * armColor K w x.1 = 2 * (2 * armColor K w x.1) := h1.symm.trans h2
        have hz : ∀ a : ZMod 3, a ≠ 0 → 2 * a ≠ 2 * (2 * a) := by decide
        exact hz _ (hf_ne0 x) h3
      obtain ⟨x₀, hx₀⟩ := hmixed_nonempty
      have hex_per : ∃ (y : M) (k : ℕ), 0 < k ∧ f^[k] y = y := by
        have hlt : Fintype.card M < Fintype.card (Fin (Fintype.card M + 1)) := by simp
        obtain ⟨i, j, hij, heq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card M + 1) => f^[r.1] ⟨x₀, hx₀⟩) hlt
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt_ij | hlt_ji
        · refine ⟨f^[i.1] ⟨x₀, hx₀⟩, j.1 - i.1, by omega, ?_⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          exact heq.symm
        · refine ⟨f^[j.1] ⟨x₀, hx₀⟩, i.1 - j.1, by omega, ?_⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          exact heq
      rcases hex_per with ⟨y, k₀, hk₀_pos, hk₀_eq⟩
      have hexL : ∃ k : ℕ, 0 < k ∧ f^[k] y = y := ⟨k₀, hk₀_pos, hk₀_eq⟩
      let L : ℕ := Nat.find hexL
      have hL_spec : 0 < L ∧ f^[L] y = y := Nat.find_spec hexL
      have hL_min : ∀ k < L, ¬ (0 < k ∧ f^[k] y = y) := fun k hk => Nat.find_min hexL hk
      have horbit_inj : ∀ i j, i < L → j < L → f^[i] y = f^[j] y → i = j := by
        intro i j hi hj heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply hL_min (L - j + i) (by omega)
          refine ⟨by omega, ?_⟩
          rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (by omega)]
          exact hL_spec.2
        · apply hL_min (L - i + j) (by omega)
          refine ⟨by omega, ?_⟩
          rw [Function.iterate_add_apply, heq.symm, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (by omega)]
          exact hL_spec.2
      have hL_ge3 : 3 ≤ L := by
        by_contra hlt3
        have h12 : L = 1 ∨ L = 2 := by omega
        rcases h12 with h1 | h2
        · exact hf_ne y (by simpa [h1] using hL_spec.2)
        · exact hff_ne y (by simpa [h2] using hL_spec.2)
      have harm_iter : ∀ k : ℕ, armColor K w (f^[k] y).1 = (2 : ZMod 3) ^ k * armColor K w y.1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', hf_arm, ih, pow_succ']
          ring
      have hpow_eq1 : (2 : ZMod 3) ^ L = 1 := by
        have h1 : (2 : ZMod 3) ^ L * armColor K w y.1 = armColor K w y.1 := by
          rw [← harm_iter L, hL_spec.2]
        have hz : ∀ p a : ZMod 3, a ≠ 0 → p * a = a → p = 1 := by decide
        exact hz _ _ (hf_ne0 y) h1
      have hL_even : Even L := by
        have hpow_parity : ∀ k : ℕ, (2 : ZMod 3) ^ k = if Even k then 1 else 2 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, ih]
            by_cases hk : Even k
            · have hne : ¬ Even (k + 1) := by rcases hk with ⟨m, rfl⟩; intro ⟨r, hr⟩; omega
              simp [hk, hne]
            · have hev : Even (k + 1) := by
                rcases Nat.even_or_odd k with h | ⟨m, rfl⟩
                · exact False.elim (hk h)
                · exact ⟨m + 1, by omega⟩
              simp only [hk, hev, ↓reduceIte]; decide
        rw [hpow_parity] at hpow_eq1
        by_contra hodd
        simp only [hodd, ↓reduceIte] at hpow_eq1
        exact (by decide : (2 : ZMod 3) ≠ 1) hpow_eq1
      let ow := orbitWalk (K := K) Subtype.val f hf_adj
      have horbit_len : ∀ (z : M) (k : ℕ), (ow z k).length = k := by
        intro z k
        induction k generalizing z with
        | zero => rfl
        | succ k ih =>
          simp only [ow, orbitWalk, Walk.length_copy, Walk.length_cons, ih]
      have horbit_sup : ∀ (z : M) (k : ℕ) (v : V), v ∈ (ow z k).support →
          ∃ r ≤ k, (f^[r] z).1 = v := by
        intro z k
        induction k generalizing z with
        | zero =>
          intro v hv
          change v ∈ Walk.nil.support at hv
          simp only [Walk.support_nil, List.mem_singleton] at hv
          exact ⟨0, le_rfl, hv.symm⟩
        | succ k ih =>
          intro v hv
          simp only [ow, orbitWalk, Walk.support_copy, Walk.support_cons, List.mem_cons] at hv
          rcases hv with h | hv
          · exact ⟨0, Nat.zero_le _, h.symm⟩
          · obtain ⟨r, hr, rfl⟩ := ih (f z) v hv
            exact ⟨r + 1, Nat.succ_le_succ hr, by rw [Function.iterate_succ_apply]⟩
      have horbit_path : ∀ (s k : ℕ), 1 ≤ s → s + k ≤ L → (ow (f^[s] y) k).IsPath := by
        intro s k
        induction k generalizing s with
        | zero => intro _ _; exact Walk.IsPath.nil
        | succ k ih =>
          intro hs1 hsk
          dsimp only [ow, orbitWalk]
          rw [Walk.isPath_def, Walk.support_copy, ← Walk.isPath_def, Walk.cons_isPath_iff]
          refine ⟨?_, ?_⟩
          · have hih := ih (s + 1) (by omega) (by omega)
            rw [Function.iterate_succ_apply'] at hih
            exact hih
          · intro hmem
            obtain ⟨r, hr, hreq⟩ := horbit_sup (f (f^[s] y)) k (f^[s] y).1 hmem
            have hreq' : f^[s + 1 + r] y = f^[s] y := by
              apply Subtype.ext
              have h1 : f^[r] (f (f^[s] y)) = f^[s + 1 + r] y := by
                rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply,
                  show r + 1 + s = s + 1 + r by omega]
              rw [← h1]
              exact hreq
            by_cases hlt : s + 1 + r < L
            · have heq := horbit_inj (s + 1 + r) s hlt (by omega) hreq'
              omega
            · have hEqL : s + 1 + r = L := by omega
              rw [hEqL, hL_spec.2] at hreq'
              have heq := horbit_inj 0 s hL_spec.1 (by omega) hreq'
              omega
      have horbit_step_w : ∀ (a : M) (k : ℕ),
          walkWeight w (ow a (k + 1)) = 2 * armColor K w a.1 + walkWeight w (ow (f a) k) := by
        intro a k
        simp only [ow, orbitWalk, walkWeight, Walk.edges_copy, Walk.edges_cons, List.map_cons,
          List.sum_cons, hf_w]
      have horbit_w_even : ∀ (m : ℕ) (z : M), walkWeight w (ow z (2 * m)) = 0 := by
        intro m
        induction m with
        | zero => intro z; rfl
        | succ m ih =>
          intro z
          change walkWeight w (ow z ((2 * m + 1) + 1)) = 0
          rw [horbit_step_w z (2 * m + 1), horbit_step_w (f z) (2 * m), ih (f (f z)), hf_arm z,
            add_zero]
          have hz : ∀ x : ZMod 3, 2 * x + 2 * (2 * x) = 0 := by decide
          exact hz (armColor K w z.1)
      have horbit_w_odd : ∀ (m : ℕ) (z : M), walkWeight w (ow z (2 * m + 1)) = 2 * armColor K w z.1 := by
        intro m z
        rw [horbit_step_w z (2 * m), horbit_w_even m (f z), add_zero]
      let q : K.Walk (f y).1 y.1 := (ow (f y) (L - 1)).copy rfl (by
        rw [← Function.iterate_succ_apply, show (L - 1).succ = L by omega, hL_spec.2])
      have hq_path : q.IsPath := by
        dsimp only [q]
        rw [Walk.isPath_def, Walk.support_copy, ← Walk.isPath_def]
        have := horbit_path 1 (L - 1) le_rfl (by omega)
        simpa using this
      have hq_len : 2 ≤ q.length := by
        dsimp only [q]; rw [Walk.length_copy, horbit_len]; omega
      let cyc : K.Walk y.1 y.1 := Walk.cons (hf_adj y) q
      have hcyc : cyc.IsCycle := isCycle_cons_of_isPath_length_ge_two q hq_path hq_len (hf_adj y)
      have hcyc_w : walkWeight w cyc = 0 := by
        rcases hL_even with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by omega
        have hL1 : L - 1 = 2 * (m - 1) + 1 := by omega
        have hw_q : walkWeight w q = 2 * armColor K w (f y).1 := by
          dsimp only [q]
          rw [walkWeight, Walk.edges_copy, ← walkWeight]
          generalize hk : L - 1 = k at hL1 ⊢
          subst hL1
          exact horbit_w_odd (m - 1) (f y)
        simp only [cyc, walkWeight_cons, hf_w, hw_q, hf_arm y]
        have hz : ∀ x : ZMod 3, 2 * x + 2 * (2 * x) = 0 := by decide
        exact hz (armColor K w y.1)
      exact hno ⟨y.1, cyc, hcyc, hcyc_w⟩

/-- Every vertex of a 2-connected graph has degree at least 2. -/
private lemma two_le_degree_of_isTwoConnected
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) (r : V) : 2 ≤ H.degree r := by
  have hcard : 3 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using h2c.1
  by_contra hlt
  push Not at hlt
  have hle1 : (H.neighborFinset r).card ≤ 1 := by
    change H.degree r ≤ 1; omega
  by_cases h0 : (H.neighborFinset r).card = 0
  · obtain ⟨u, hu⟩ : ∃ u : V, u ≠ r := by
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      by_cases har : a = r
      · exact ⟨b, by simpa [har] using hab.symm⟩
      · exact ⟨a, har⟩
    obtain ⟨v, hvr, hvu⟩ : ∃ v : V, v ≠ r ∧ v ≠ u := by
      have hcard_sub : ({r, u} : Finset V).card ≤ 2 := Finset.card_le_two
      have hlt2 : ({r, u} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact ⟨v, hv.1, hv.2⟩
    obtain ⟨p⟩ := (h2c.2 v).preconnected ⟨r, hvr.symm⟩ ⟨u, hvu.symm⟩
    cases p with
    | nil => exact hu rfl
    | @cons _ w _ hadj _ =>
      have hw : w.1 ∈ H.neighborFinset r := (H.mem_neighborFinset r w.1).mpr hadj
      have hpos : 0 < (H.neighborFinset r).card := Finset.card_pos.mpr ⟨w.1, hw⟩
      omega
  · have h1 : (H.neighborFinset r).card = 1 := by omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    have har : a ≠ r := by
      have hmem : a ∈ H.neighborFinset r := by rw [ha_eq]; simp
      exact ((H.mem_neighborFinset r a).mp hmem).ne.symm
    obtain ⟨b, hbr, hba⟩ : ∃ b : V, b ≠ r ∧ b ≠ a := by
      have hcard_sub : ({r, a} : Finset V).card ≤ 2 := Finset.card_le_two
      have hlt2 : ({r, a} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact ⟨b, hb.1, hb.2⟩
    obtain ⟨p⟩ := (h2c.2 a).preconnected ⟨r, har.symm⟩ ⟨b, hba⟩
    cases p with
    | nil => exact hbr rfl
    | @cons _ w _ hadj _ =>
      have hw : w.1 ∈ H.neighborFinset r := (H.mem_neighborFinset r w.1).mpr hadj
      rw [ha_eq, Finset.mem_singleton] at hw
      exact w.2 hw

/-- Core Chen–Saito theorem for 2-connected graphs with at most one vertex of degree < 3,
reduced to `weighted_two_connected` by suppressing the possible degree-2 vertex `r`. -/
private lemma chen_saito_two_connected
    (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (h2c : IsTwoConnected H) (hdeg : ∃ r : W, ∀ v : W, v ≠ r → 3 ≤ H.degree v) :
    HasDiv3Cycle H := by
  rcases hdeg with ⟨r, hr⟩
  by_cases h3r : 3 ≤ H.degree r
  · rw [hasDiv3Cycle_iff_hasZeroWeightCycle_ones]
    refine weighted_two_connected (Fintype.card W) H.edgeFinset.card W H (fun _ => 1) rfl rfl h2c
      ?_ (fun _ _ _ => by decide)
    intro v
    by_cases hvr : v = r
    · subst hvr; exact h3r
    · exact hr v hvr
  · have h2r : 2 ≤ H.degree r := two_le_degree_of_isTwoConnected H h2c r
    have hdegr : (H.neighborFinset r).card = 2 := by
      change H.degree r = 2; omega
    obtain ⟨a, b, hab, hnbr⟩ := Finset.card_eq_two.mp hdegr
    have hra : H.Adj r a := (H.mem_neighborFinset r a).mp (by rw [hnbr]; simp)
    have hrb : H.Adj r b := (H.mem_neighborFinset r b).mp (by rw [hnbr]; simp)
    by_cases hadj_ab : H.Adj a b
    · rw [hasDiv3Cycle_iff_hasZeroWeightCycle_ones]
      by_contra hno
      have htri := triangle_weight_ne_zero hno hra hadj_ab hrb.symm
      exact htri (by decide)
    · -- Suppress `r` by replacing the 2-path `a - r - b` with an edge `a - b` of weight 2.
      classical
      let V' := {x : W // x ≠ r}
      let a' : V' := ⟨a, hra.ne.symm⟩
      let b' : V' := ⟨b, hrb.ne.symm⟩
      let K : SimpleGraph V' :=
        { Adj := fun x y => H.Adj x.1 y.1 ∨ (x = a' ∧ y = b') ∨ (x = b' ∧ y = a')
          symm := ⟨fun x y h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun x h => by
            rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact H.loopless.irrefl x.1 h
            · exact hab (congrArg Subtype.val (h1.symm.trans h2))
            · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩ }
      let w : Sym2 V' → ZMod 3 := fun e => if e = s(a', b') then 2 else 1
      have hw : ∀ u v : V', K.Adj u v → w s(u, v) ≠ 0 := by
        intro u v _
        dsimp [w]
        split_ifs <;> decide
      have hdegK : ∀ v : V', 3 ≤ K.degree v := by
        intro v
        have hv_orig : 3 ≤ (H.neighborFinset v.1).card := hr v.1 v.2
        by_cases hva : v = a'
        · subst hva
          have hcard_eq : (K.neighborFinset a').card = (H.neighborFinset a).card := by
            refine Finset.card_bij (fun y _ => if y = b' then r else y.1) ?_ ?_ ?_
            · intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy ⊢
              by_cases hyb : y = b'
              · subst hyb; simp [hra.symm]
              · simp only [hyb, ↓reduceIte]
                rcases hy with hy | ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hy
                · exact False.elim (hyb h2)
                · exact False.elim (hab (congrArg Subtype.val h1))
            · intro y₁ hy₁ y₂ hy₂ heq
              by_cases h1 : y₁ = b' <;> by_cases h2 : y₂ = b'
              · exact h1.trans h2.symm
              · simp only [h1, h2, ↓reduceIte] at heq
                exact False.elim (y₂.2 heq.symm)
              · simp only [h1, h2, ↓reduceIte] at heq
                exact False.elim (y₁.2 heq)
              · simp only [h1, h2, ↓reduceIte] at heq
                exact Subtype.ext heq
            · intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              by_cases hyr : y = r
              · subst hyr
                refine ⟨b', ?_, by simp⟩
                rw [SimpleGraph.mem_neighborFinset]
                exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · refine ⟨⟨y, hyr⟩, ?_, ?_⟩
                · rw [SimpleGraph.mem_neighborFinset]
                  exact Or.inl hy
                · have hyb : (⟨y, hyr⟩ : V') ≠ b' := fun heq => by
                    have h : y = b := Subtype.ext_iff.mp heq
                    exact hadj_ab (h ▸ hy)
                  simp [hyb]
          change 3 ≤ (K.neighborFinset a').card
          rw [hcard_eq]
          exact hv_orig
        · by_cases hvb : v = b'
          · subst hvb
            have hcard_eq : (K.neighborFinset b').card = (H.neighborFinset b).card := by
              refine Finset.card_bij (fun y _ => if y = a' then r else y.1) ?_ ?_ ?_
              · intro y hy
                rw [SimpleGraph.mem_neighborFinset] at hy ⊢
                by_cases hya : y = a'
                · subst hya; simp [hrb.symm]
                · simp only [hya, ↓reduceIte]
                  rcases hy with hy | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hy
                  · exact False.elim (hab (congrArg Subtype.val h1).symm)
                  · exact False.elim (hya h2)
              · intro y₁ _ y₂ _ heq
                by_cases h1 : y₁ = a' <;> by_cases h2 : y₂ = a'
                · exact h1.trans h2.symm
                · simp only [h1, h2, ↓reduceIte] at heq
                  exact False.elim (y₂.2 heq.symm)
                · simp only [h1, h2, ↓reduceIte] at heq
                  exact False.elim (y₁.2 heq)
                · simp only [h1, h2, ↓reduceIte] at heq
                  exact Subtype.ext heq
              · intro y hy
                rw [SimpleGraph.mem_neighborFinset] at hy
                by_cases hyr : y = r
                · subst hyr
                  refine ⟨a', ?_, by simp⟩
                  rw [SimpleGraph.mem_neighborFinset]
                  exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · refine ⟨⟨y, hyr⟩, ?_, ?_⟩
                  · rw [SimpleGraph.mem_neighborFinset]
                    exact Or.inl hy
                  · have hya : (⟨y, hyr⟩ : V') ≠ a' := fun heq => by
                      have h : y = a := Subtype.ext_iff.mp heq
                      exact hadj_ab (h ▸ hy.symm)
                    simp [hya]
            change 3 ≤ (K.neighborFinset b').card
            rw [hcard_eq]
            exact hv_orig
          · have hcard_eq : (K.neighborFinset v).card = (H.neighborFinset v.1).card := by
              refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
              · intro y hy
                rw [SimpleGraph.mem_neighborFinset] at hy ⊢
                rcases hy with hy | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hy
                · exact False.elim (hva h1)
                · exact False.elim (hvb h1)
              · intro y₁ _ y₂ _ heq
                exact Subtype.ext heq
              · intro y hy
                rw [SimpleGraph.mem_neighborFinset] at hy
                have hyr : y ≠ r := by
                  intro h
                  rw [h] at hy
                  have hmem : v.1 ∈ H.neighborFinset r := (H.mem_neighborFinset r v.1).mpr hy.symm
                  rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with h1 | h2
                  · exact hva (Subtype.ext h1)
                  · exact hvb (Subtype.ext h2)
                refine ⟨⟨y, hyr⟩, ?_, rfl⟩
                rw [SimpleGraph.mem_neighborFinset]
                exact Or.inl hy
            change 3 ≤ (K.neighborFinset v).card
            rw [hcard_eq]
            exact hv_orig
      have hcardK : 3 ≤ Nat.card V' := by
        rw [Nat.card_eq_fintype_card]
        have hlt := K.degree_lt_card_verts a'
        have h3a := hdegK a'
        omega
      have h2cK : IsTwoConnected K := by
        refine ⟨hcardK, ?_⟩
        intro c
        have hne : Nonempty ({c}ᶜ : Set V') := by
          have hcard' : 3 ≤ Fintype.card V' := by simpa [Nat.card_eq_fintype_card] using hcardK
          obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V')
          by_cases huc : u = c
          · exact ⟨⟨v, by simpa [huc] using huv.symm⟩⟩
          · exact ⟨⟨u, huc⟩⟩
        refine ⟨?_⟩
        intro x y
        -- Lift path in `H - c.1` from `x.1.1` to `y.1.1` into `K - c`
        have hx_ne : x.1.1 ≠ c.1 := fun h => x.2 (Subtype.ext h)
        have hy_ne : y.1.1 ≠ c.1 := fun h => y.2 (Subtype.ext h)
        obtain ⟨p, hp⟩ := (h2c.2 c.1).preconnected.exists_isPath ⟨x.1.1, hx_ne⟩ ⟨y.1.1, hy_ne⟩
        -- Induct on `k = q.length` for any path `q` in `H - c.1` between vertices ≠ `r`
        have hlift : ∀ (k : ℕ) (u v : ({c.1}ᶜ : Set W))
            (q : (H.induce ({c.1}ᶜ : Set W)).Walk u v),
            q.length = k → q.IsPath → ∀ (hu : u.1 ≠ r) (hv : v.1 ≠ r),
            (K.induce ({c}ᶜ : Set V')).Reachable
              ⟨⟨u.1, hu⟩, fun h => u.2 (congrArg Subtype.val h)⟩
              ⟨⟨v.1, hv⟩, fun h => v.2 (congrArg Subtype.val h)⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro u v q hlen hqp hur hvr
            cases q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons _ u₂ _ hadj q' =>
              by_cases hu₂r : u₂.1 = r
              · cases q' with
                | nil => exact False.elim (hvr hu₂r)
                | @cons _ u₄ _ hadj2 q'' =>
                  have hu_mem : u.1 ∈ H.neighborFinset r :=
                    (H.mem_neighborFinset r u.1).mpr (by simpa [hu₂r] using hadj.symm)
                  have hu₄_mem : u₄.1 ∈ H.neighborFinset r :=
                    (H.mem_neighborFinset r u₄.1).mpr (by simpa [hu₂r] using hadj2)
                  have hu_ne_u₄ : u.1 ≠ u₄.1 := by
                    have hnd := hqp.support_nodup
                    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
                    intro h
                    exact hnd.1.2 (by rw [Subtype.ext h]; exact Walk.start_mem_support q'')
                  have hu₄r : u₄.1 ≠ r := fun h => by
                    have hadj_rr : H.Adj r r := by
                      change H.Adj u₂.1 u₄.1 at hadj2
                      rw [hu₂r, h] at hadj2
                      exact hadj2
                    exact H.loopless.irrefl r hadj_rr
                  rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hu_mem hu₄_mem
                  have hstep : (K.induce ({c}ᶜ : Set V')).Adj
                      ⟨⟨u.1, hur⟩, fun h => u.2 (congrArg Subtype.val h)⟩
                      ⟨⟨u₄.1, hu₄r⟩, fun h => u₄.2 (congrArg Subtype.val h)⟩ := by
                    rcases hu_mem with h1 | h1 <;> rcases hu₄_mem with h4 | h4
                    · exact False.elim (hu_ne_u₄ (h1.trans h4.symm))
                    · exact Or.inr (Or.inl ⟨Subtype.ext h1, Subtype.ext h4⟩)
                    · exact Or.inr (Or.inr ⟨Subtype.ext h1, Subtype.ext h4⟩)
                    · exact False.elim (hu_ne_u₄ (h1.trans h4.symm))
                  have hlt_len : q''.length < k := by
                    simp only [Walk.length_cons] at hlen; omega
                  exact (SimpleGraph.Adj.reachable hstep).trans
                    (ih q''.length hlt_len u₄ v q'' rfl hqp.of_cons.of_cons hu₄r hvr)
              · have hstep : (K.induce ({c}ᶜ : Set V')).Adj
                    ⟨⟨u.1, hur⟩, fun h => u.2 (congrArg Subtype.val h)⟩
                    ⟨⟨u₂.1, hu₂r⟩, fun h => u₂.2 (congrArg Subtype.val h)⟩ := Or.inl hadj
                have hlt_len : q'.length < k := by
                  simp only [Walk.length_cons] at hlen; omega
                exact (SimpleGraph.Adj.reachable hstep).trans
                  (ih q'.length hlt_len u₂ v q' rfl hqp.of_cons hu₂r hvr)
        exact hlift p.length _ _ p rfl hp x.1.2 y.1.2
      obtain ⟨v₀, cyc, hcyc, hcw⟩ :=
        weighted_two_connected (Fintype.card V') K.edgeFinset.card V' K w rfl rfl h2cK hdegK hw
      rw [hasDiv3Cycle_iff_hasZeroWeightCycle_ones]
      by_cases hab_mem : s(a', b') ∈ cyc.edges
      · obtain ⟨p, hp, hplen, hnotab, hpw, _⟩ :=
          extract_path_of_mem_edges_isCycle (w := w) cyc hcyc hab_mem
        have hp_H : ∀ x y : V', s(x, y) ∈ p.edges → (H.induce {x : W | x ≠ r}).Adj x y := by
          intro x y hxy
          have hadjK : K.Adj x y := p.adj_of_mem_edges hxy
          rcases hadjK with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hnotab hxy)
          · exact False.elim (hnotab (by simpa [Sym2.eq_swap] using hxy))
        let pH0 : (H.induce {x : W | x ≠ r}).Walk b' a' := transferWalk p hp_H
        let f : H.induce {x : W | x ≠ r} ↪g H := Embedding.induce {x : W | x ≠ r}
        have hpH_path0 : (pH0.map f.toHom).IsPath := by
          rw [Walk.isPath_def, Walk.support_map]
          exact (transferWalk_isPath p hp_H hp).support_nodup.map f.injective
        have hr_not_pH0 : r ∉ (pH0.map f.toHom).support := by
          rw [Walk.support_map, List.mem_map]
          rintro ⟨x, _, hx⟩
          exact x.2 hx
        have hlen_pH0 : (pH0.map f.toHom).length = p.length := by
          rw [Walk.length_map, transferWalk_length]
        let pH : H.Walk b a := pH0.map f.toHom
        have hpH_path : pH.IsPath := hpH_path0
        have hr_not_pH : r ∉ pH.support := hr_not_pH0
        let qH : H.Walk a b := Walk.cons hra.symm (Walk.cons hrb Walk.nil)
        have hqH_path : qH.IsPath := by
          rw [Walk.isPath_def]
          simp [qH, hra.ne.symm, hrb.ne, hab]
        have hdisj : ∀ x, x ∈ pH.reverse.support → x ∈ qH.support → x = a ∨ x = b := by
          intro x hxp hxq
          simp only [qH, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hxq
          rcases hxq with rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso
            exact hr_not_pH (by simpa [Walk.support_reverse] using hxp)
          · exact Or.inr rfl
        have hlen_pH : pH.length = p.length := hlen_pH0
        have hge3 : 3 ≤ pH.reverse.length + qH.length := by
          rw [Walk.length_reverse, hlen_pH]
          simp only [qH, Walk.length_cons, Walk.length_nil]
          omega
        refine ⟨a, pH.reverse.append qH.reverse,
          isCycle_append_reverse_of_internally_disjoint pH.reverse qH hpH_path.reverse hqH_path
            hdisj hge3, ?_⟩
        have hpw_ones : walkWeight w p = (p.length : ZMod 3) := by
          have hall : ∀ e ∈ p.edges, w e = 1 := by
            intro e he
            dsimp [w]
            exact if_neg (fun h : e = s(a', b') => hnotab (h ▸ he))
          rw [walkWeight, List.map_congr_left hall]
          simp [Walk.length_edges]
        have hwa : w s(a', b') = 2 := by simp [w]
        rw [walkWeight_ones, Walk.length_append, Walk.length_reverse, Walk.length_reverse, hlen_pH]
        have hqlen : qH.length = 2 := rfl
        rw [hqlen, Nat.cast_add, Nat.cast_ofNat]
        rw [hwa, hpw_ones] at hpw
        rw [add_comm, ← hpw]
        exact hcw
      · have hcyc_H : ∀ x y : V', s(x, y) ∈ cyc.edges → (H.induce {x : W | x ≠ r}).Adj x y := by
          intro x y hxy
          have hadjK : K.Adj x y := cyc.adj_of_mem_edges hxy
          rcases hadjK with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (hab_mem hxy)
          · exact False.elim (hab_mem (by simpa [Sym2.eq_swap] using hxy))
        let cH0 : (H.induce {x : W | x ≠ r}).Walk v₀ v₀ := transferWalk cyc hcyc_H
        let f : H.induce {x : W | x ≠ r} ↪g H := Embedding.induce {x : W | x ≠ r}
        refine ⟨f.toHom v₀, cH0.map f.toHom,
          isCycle_map_of_injective f.toHom f.injective (transferWalk_isCycle cyc hcyc_H hcyc), ?_⟩
        have hall : ∀ e ∈ cyc.edges, w e = 1 := by
          intro e he
          dsimp [w]
          exact if_neg (fun h : e = s(a', b') => hab_mem (h ▸ he))
        have hcw_ones : walkWeight w cyc = (cyc.length : ZMod 3) := by
          rw [walkWeight, List.map_congr_left hall]
          simp [Walk.length_edges]
        rw [walkWeight_ones, Walk.length_map]
        dsimp only [cH0]
        rw [transferWalk_length, ← hcw_ones]
        exact hcw

end DeanThreeHelpers

/--
The case $k = 3$, proved by Chen and Saito [ChSa94].
-/
theorem dean_conjecture.variants.three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree) :
    ∃ m ∈ G.cycleLengths, 3 ∣ m :=
  end_block_reduction chen_saito_two_connected G hG


end Arxiv.«2605.02731»
