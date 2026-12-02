module

public import Erdos128Const39.Erdos128Base
public import Erdos128Const39.Flag6Defs
public import Erdos128Const39.Flag6GraphLemmas
public import Erdos128Const39.Flag6EngineA
public import Erdos128Const39.Flag6EngineB
public import Erdos128Const39.Flag6CertS1
public import Erdos128Const39.Flag6CertS2
public import Erdos128Const39.Flag6CertS3
public import Erdos128Const39.Flag6CertS4
public import Erdos128Const39.Flag6CertS5
public import Erdos128Const39.Flag6CertS6
public import Erdos128Const39.Flag6CertS7
public import Erdos128Const39.Flag6CertS8

@[expose] public section

namespace Erdos128

open Erdos128Flag6

private lemma fin7_cases (P : Fin 7 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (b : Fin 7) : P b := by
  fin_cases b <;> assumption

/-- **Unconditional All-`n` `1/39` Sparse-Halves Theorem (Erdős Problem #128):**
Every finite triangle-free graph on `n` vertices contains an induced subgraph on at least `⌊n/2⌋`
vertices with at most `n^2 / 39` edges (strictly: if every `V'` with `2 * |V'| + 1 ≥ n` has
`39 * e(G[V']) > n^2`, then `G` contains a triangle).

Proved unconditionally for every finite `n ≥ 1` with zero asymptotic `o(1)` error by combining the
exact edge-dense theorem (`e(G) ≥ n^2/5`) with an 8-slice exact rational 6-vertex homomorphism-flag
algebra certificate verified purely in the Lean 4 kernel (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem erdos_128_constant_39 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      39 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  by_cases hn0 : Fintype.card V = 0
  · have h := hdense ∅ (by simp [hn0])
    have hempty : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e; simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with | _ a _ => exact False.elim a.2
    rw [hempty, Set.ncard_empty, hn0] at h; omega
  have hn : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  have hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 39 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    intro S hScard
    have hcard : 2 * (S : Set V).ncard + 1 ≥ Fintype.card V := by
      rw [Set.ncard_coe_finset, hScard]; omega
    have hgt : Fintype.card V ^ 2 < 39 * (G.induce (S : Set V)).edgeSet.ncard := hdense (S : Set V) hcard
    have hq : (Fintype.card V : ℚ) ^ 2 < 39 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by exact_mod_cast hgt
    linarith
  by_cases h5 : Fintype.card V ^ 2 ≤ 5 * G.edgeSet.ncard
  · refine erdos_128_exact_50_edge_dense V G ?_ h5 hcf
    intro V' hcard; have h := hdense V' hcard; omega
  have hfloor_q := four_mul_le_edge_density G hn hmin
  have hlo1 : (240000 : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ K_CON * (G.edgeSet.ncard : ℤ) := by
    have hq : (240000 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ (K_CON : ℚ) * (G.edgeSet.ncard : ℚ) := by
      dsimp only [K_CON]; push_cast; linarith
    exact_mod_cast hq
  have hhi8 : K_CON * (G.edgeSet.ncard : ℤ) ≤ (11700 * (40 : ℤ)) * (Fintype.card V : ℤ) ^ 2 := by
    have hlt : 5 * G.edgeSet.ncard < Fintype.card V ^ 2 := Nat.lt_of_not_ge h5
    have hz : 5 * (G.edgeSet.ncard : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 := by exact_mod_cast (le_of_lt hlt)
    dsimp only [K_CON]; nlinarith
  rcases le_or_gt (K_CON * (G.edgeSet.ncard : ℤ)) ((11700 * (27 : ℤ)) * (Fintype.card V : ℤ) ^ 2) with h | h
  · exact flag6_slice_contra G hcf hn hmin slice_1
      (by change (240000 : ℤ) * _ ≤ _; exact hlo1)
      (by change _ ≤ (11700 * (27 : ℤ)) * _; exact h)
      slice_1_ok_WE2 slice_1_ok_WK2
      (fin7_cases _ slice_1_ok_WR4R_0 slice_1_ok_WR4R_1 slice_1_ok_WR4R_2 slice_1_ok_WR4R_3 slice_1_ok_WR4R_4 slice_1_ok_WR4R_5 slice_1_ok_WR4R_6)
      (fin7_cases _ slice_1_ok_WR4S_0 slice_1_ok_WR4S_1 slice_1_ok_WR4S_2 slice_1_ok_WR4S_3 slice_1_ok_WR4S_4 slice_1_ok_WR4S_5 slice_1_ok_WR4S_6)
      slice_1_ok_Fold slice_1_ok_Slack0 slice_1_ok_Slack1 slice_1_ok_Slack2 slice_1_ok_Slack3
  rcases le_or_gt (K_CON * (G.edgeSet.ncard : ℤ)) ((11700 * (28 : ℤ)) * (Fintype.card V : ℤ) ^ 2) with h2 | h2
  · exact flag6_slice_contra G hcf hn hmin slice_2
      (by change (315900 : ℤ) * _ ≤ _; linarith)
      (by change _ ≤ (11700 * (28 : ℤ)) * _; exact h2)
      slice_2_ok_WE2 slice_2_ok_WK2
      (fin7_cases _ slice_2_ok_WR4R_0 slice_2_ok_WR4R_1 slice_2_ok_WR4R_2 slice_2_ok_WR4R_3 slice_2_ok_WR4R_4 slice_2_ok_WR4R_5 slice_2_ok_WR4R_6)
      (fin7_cases _ slice_2_ok_WR4S_0 slice_2_ok_WR4S_1 slice_2_ok_WR4S_2 slice_2_ok_WR4S_3 slice_2_ok_WR4S_4 slice_2_ok_WR4S_5 slice_2_ok_WR4S_6)
      slice_2_ok_Fold slice_2_ok_Slack0 slice_2_ok_Slack1 slice_2_ok_Slack2 slice_2_ok_Slack3
  rcases le_or_gt (K_CON * (G.edgeSet.ncard : ℤ)) ((11700 * (29 : ℤ)) * (Fintype.card V : ℤ) ^ 2) with h3 | h3
  · exact flag6_slice_contra G hcf hn hmin slice_3
      (by change (327600 : ℤ) * _ ≤ _; linarith)
      (by change _ ≤ (11700 * (29 : ℤ)) * _; exact h3)
      slice_3_ok_WE2 slice_3_ok_WK2
      (fin7_cases _ slice_3_ok_WR4R_0 slice_3_ok_WR4R_1 slice_3_ok_WR4R_2 slice_3_ok_WR4R_3 slice_3_ok_WR4R_4 slice_3_ok_WR4R_5 slice_3_ok_WR4R_6)
      (fin7_cases _ slice_3_ok_WR4S_0 slice_3_ok_WR4S_1 slice_3_ok_WR4S_2 slice_3_ok_WR4S_3 slice_3_ok_WR4S_4 slice_3_ok_WR4S_5 slice_3_ok_WR4S_6)
      slice_3_ok_Fold slice_3_ok_Slack0 slice_3_ok_Slack1 slice_3_ok_Slack2 slice_3_ok_Slack3
  rcases le_or_gt (K_CON * (G.edgeSet.ncard : ℤ)) ((11700 * (30 : ℤ)) * (Fintype.card V : ℤ) ^ 2) with h4 | h4
  · exact flag6_slice_contra G hcf hn hmin slice_4
      (by change (339300 : ℤ) * _ ≤ _; linarith)
      (by change _ ≤ (11700 * (30 : ℤ)) * _; exact h4)
      slice_4_ok_WE2 slice_4_ok_WK2
      (fin7_cases _ slice_4_ok_WR4R_0 slice_4_ok_WR4R_1 slice_4_ok_WR4R_2 slice_4_ok_WR4R_3 slice_4_ok_WR4R_4 slice_4_ok_WR4R_5 slice_4_ok_WR4R_6)
      (fin7_cases _ slice_4_ok_WR4S_0 slice_4_ok_WR4S_1 slice_4_ok_WR4S_2 slice_4_ok_WR4S_3 slice_4_ok_WR4S_4 slice_4_ok_WR4S_5 slice_4_ok_WR4S_6)
      slice_4_ok_Fold slice_4_ok_Slack0 slice_4_ok_Slack1 slice_4_ok_Slack2 slice_4_ok_Slack3
  rcases le_or_gt (K_CON * (G.edgeSet.ncard : ℤ)) ((11700 * (31 : ℤ)) * (Fintype.card V : ℤ) ^ 2) with h5' | h5'
  · exact flag6_slice_contra G hcf hn hmin slice_5
      (by change (351000 : ℤ) * _ ≤ _; linarith)
      (by change _ ≤ (11700 * (31 : ℤ)) * _; exact h5')
      slice_5_ok_WE2 slice_5_ok_WK2
      (fin7_cases _ slice_5_ok_WR4R_0 slice_5_ok_WR4R_1 slice_5_ok_WR4R_2 slice_5_ok_WR4R_3 slice_5_ok_WR4R_4 slice_5_ok_WR4R_5 slice_5_ok_WR4R_6)
      (fin7_cases _ slice_5_ok_WR4S_0 slice_5_ok_WR4S_1 slice_5_ok_WR4S_2 slice_5_ok_WR4S_3 slice_5_ok_WR4S_4 slice_5_ok_WR4S_5 slice_5_ok_WR4S_6)
      slice_5_ok_Fold slice_5_ok_Slack0 slice_5_ok_Slack1 slice_5_ok_Slack2 slice_5_ok_Slack3
  rcases le_or_gt (K_CON * (G.edgeSet.ncard : ℤ)) ((11700 * (32 : ℤ)) * (Fintype.card V : ℤ) ^ 2) with h6 | h6
  · exact flag6_slice_contra G hcf hn hmin slice_6
      (by change (362700 : ℤ) * _ ≤ _; linarith)
      (by change _ ≤ (11700 * (32 : ℤ)) * _; exact h6)
      slice_6_ok_WE2 slice_6_ok_WK2
      (fin7_cases _ slice_6_ok_WR4R_0 slice_6_ok_WR4R_1 slice_6_ok_WR4R_2 slice_6_ok_WR4R_3 slice_6_ok_WR4R_4 slice_6_ok_WR4R_5 slice_6_ok_WR4R_6)
      (fin7_cases _ slice_6_ok_WR4S_0 slice_6_ok_WR4S_1 slice_6_ok_WR4S_2 slice_6_ok_WR4S_3 slice_6_ok_WR4S_4 slice_6_ok_WR4S_5 slice_6_ok_WR4S_6)
      slice_6_ok_Fold slice_6_ok_Slack0 slice_6_ok_Slack1 slice_6_ok_Slack2 slice_6_ok_Slack3
  rcases le_or_gt (K_CON * (G.edgeSet.ncard : ℤ)) ((11700 * (33 : ℤ)) * (Fintype.card V : ℤ) ^ 2) with h7 | h7
  · exact flag6_slice_contra G hcf hn hmin slice_7
      (by change (374400 : ℤ) * _ ≤ _; linarith)
      (by change _ ≤ (11700 * (33 : ℤ)) * _; exact h7)
      slice_7_ok_WE2 slice_7_ok_WK2
      (fin7_cases _ slice_7_ok_WR4R_0 slice_7_ok_WR4R_1 slice_7_ok_WR4R_2 slice_7_ok_WR4R_3 slice_7_ok_WR4R_4 slice_7_ok_WR4R_5 slice_7_ok_WR4R_6)
      (fin7_cases _ slice_7_ok_WR4S_0 slice_7_ok_WR4S_1 slice_7_ok_WR4S_2 slice_7_ok_WR4S_3 slice_7_ok_WR4S_4 slice_7_ok_WR4S_5 slice_7_ok_WR4S_6)
      slice_7_ok_Fold slice_7_ok_Slack0 slice_7_ok_Slack1 slice_7_ok_Slack2 slice_7_ok_Slack3
  exact flag6_slice_contra G hcf hn hmin slice_8
    (by change (386100 : ℤ) * _ ≤ _; linarith)
    (by change _ ≤ (11700 * (40 : ℤ)) * _; exact hhi8)
    slice_8_ok_WE2 slice_8_ok_WK2
    (fin7_cases _ slice_8_ok_WR4R_0 slice_8_ok_WR4R_1 slice_8_ok_WR4R_2 slice_8_ok_WR4R_3 slice_8_ok_WR4R_4 slice_8_ok_WR4R_5 slice_8_ok_WR4R_6)
    (fin7_cases _ slice_8_ok_WR4S_0 slice_8_ok_WR4S_1 slice_8_ok_WR4S_2 slice_8_ok_WR4S_3 slice_8_ok_WR4S_4 slice_8_ok_WR4S_5 slice_8_ok_WR4S_6)
    slice_8_ok_Fold slice_8_ok_Slack0 slice_8_ok_Slack1 slice_8_ok_Slack2 slice_8_ok_Slack3

end Erdos128
