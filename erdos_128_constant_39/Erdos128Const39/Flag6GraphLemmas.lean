module

public import Erdos128Const39.Erdos128Base
public import Erdos128Const39.Flag6Defs

@[expose] public section

namespace Erdos128Flag6

open Erdos128

/-- Scale any fractional `n/2`-weighting `y : V → [0, 1]` down by `2 * ⌊n/2⌋ / n ≤ 1` to obtain an
actual `⌊n/2⌋`-element subset `S` with `2 * e(G[S]) ≤ y^T A y` (exact for BOTH even and odd `n ≥ 1`,
zero `O(1/n)` error). -/
lemma exists_half_two_mul_edges_le_weighted_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (y : V → ℚ) (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1)
    (hsum : ∑ v : V, y v = (Fintype.card V : ℚ) / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0 := by
  set n := Fintype.card V
  set k := n / 2
  set s : ℚ := (2 * (k : ℚ)) / (n : ℚ)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have h2k_le : (2 * (k : ℚ)) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 * k ≤ n)
  have hs_nn : 0 ≤ s := div_nonneg (by positivity) (le_of_lt hn_pos)
  have hs_le : s ≤ 1 := (div_le_one hn_pos).mpr h2k_le
  let x : V → ℚ := fun v => s * y v
  have hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v =>
    ⟨mul_nonneg hs_nn (hy v).1,
      calc s * y v ≤ 1 * 1 := mul_le_mul hs_le (hy v).2 (hy v).1 zero_le_one
        _ = 1 := one_mul 1⟩
  have hx_sum : ∑ v : V, x v = (k : ℚ) := by
    dsimp only [x]
    rw [← Finset.mul_sum, hsum]
    dsimp only [s]
    field_simp [ne_of_gt hn_pos]
  obtain ⟨S, hScard, hSle⟩ := exists_finset_card_two_mul_edges_le_weighted G x (fun v => (hx v).1) (fun v => (hx v).2) hx_sum
  push_cast at hSle
  refine ⟨S, hScard, le_trans hSle ?_⟩
  have hfactor : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      (s * s) * (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · simp [h, x]; ring
    · simp [h]
  have hquad_nn : 0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      by_cases h : G.Adj u v
      · simp [h]; exact mul_nonneg (hy u).1 (hy v).1
      · simp [h]
  have hs2_le : s * s ≤ 1 := by nlinarith
  rw [hfactor]
  nlinarith

/-- Uniform `1/2` weighting gives `4 * c * n^2 ≤ E` for any lower bound `c` on `⌊n/2⌋`-subgraphs. -/
lemma four_mul_le_edge_density {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) :
    4 * c * (Fintype.card V : ℚ) ^ 2 ≤ (G.edgeSet.ncard : ℚ) := by
  obtain ⟨S, hScard, hSle⟩ := exists_half_two_mul_edges_le_weighted_half G hn (fun _ => (1 / 2 : ℚ))
    (fun _ => ⟨by norm_num, by norm_num⟩) (by simp; ring)
  have h2E : (∑ u : V, ∑ v : V, if G.Adj u v then (1 / 2 : ℚ) * (1 / 2 : ℚ) else 0) =
      (G.edgeSet.ncard : ℚ) / 2 := by
    have htw : (2 * G.edgeSet.ncard : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0 := by
      have h1 := twice_edgeSet_ncard G
      have h2 : ∑ u : V, ((Finset.univ.filter (G.Adj u)).card : ℚ) =
          ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_filter]; push_cast; rfl
      rw [← h2]; exact_mod_cast h1
    have hmul : (∑ u : V, ∑ v : V, if G.Adj u v then (1 / 2 : ℚ) * (1 / 2 : ℚ) else 0) =
        (1 / 4 : ℚ) * (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by by_cases h : G.Adj u v <;> simp [h]; norm_num
    rw [hmul, ← htw]; ring
  have hSc := hmin S hScard
  linarith

/-- Pure rational cut-combination lemma (`S_B + (3 - 4u) S_A`). -/
lemma arith_cut_combine {u c p eU eUW eW : ℚ}
    (_hu0 : 0 ≤ u) (hu1 : 2 * u ≤ 1) (htot : eU + eUW + eW = p)
    (hA : 4 * (1 - u) ^ 2 * c ≤ eW)
    (hB : 4 * (1 - u) ^ 2 * c ≤ 4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) :
    8 * (1 - u) ^ 2 * c + eUW ≤ 2 * (1 - u) * p := by
  have h1u : 0 < 1 - u := by linarith
  have h34 : 0 ≤ 3 - 4 * u := by linarith
  have hA' : (3 - 4 * u) * (4 * (1 - u) ^ 2 * c) ≤ (3 - 4 * u) * eW :=
    mul_le_mul_of_nonneg_left hA h34
  have hsum : 4 * (1 - u) ^ 2 * (4 * (1 - u) * c) ≤
      4 * (1 - u) ^ 2 * (eU + eW) + 2 * (1 - 2 * u) * (1 - u) * eUW := by
    have hl : 4 * (1 - u) ^ 2 * c + (3 - 4 * u) * (4 * (1 - u) ^ 2 * c) =
        4 * (1 - u) ^ 2 * (4 * (1 - u) * c) := by ring
    have hr : (4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) +
        (3 - 4 * u) * eW =
        4 * (1 - u) ^ 2 * (eU + eW) + 2 * (1 - 2 * u) * (1 - u) * eUW := by ring
    linarith
  have hmul : (2 * (1 - u)) * (8 * (1 - u) ^ 2 * c + eUW) ≤ (2 * (1 - u)) * (2 * (1 - u) * p) := by
    have h1 : (2 * (1 - u)) * (8 * (1 - u) ^ 2 * c + eUW) =
        4 * (1 - u) ^ 2 * (4 * (1 - u) * c) + 2 * (1 - u) * eUW := by ring
    have h2 : (2 * (1 - u)) * (2 * (1 - u) * p) =
        4 * (1 - u) ^ 2 * (eU + eW) + 4 * (1 - u) ^ 2 * eUW := by rw [← htot]; ring
    have h3 : 4 * (1 - u) ^ 2 * eUW - 2 * (1 - u) * eUW = 2 * (1 - 2 * u) * (1 - u) * eUW := by ring
    linarith
  exact le_of_mul_le_mul_left hmul (by linarith)

/-- Pure rational polynomialization of `8 * max(u, 1-u)^2 * c + eUW ≤ 2 * max(u, 1-u) * p`. -/
lemma arith_cut_poly {u c p pmax al eUW : ℚ}
    (hal : 0 < al) (h4c : 4 * c ≤ p) (hpmax : p ≤ pmax)
    (hcut : (2 * u ≤ 1 ∧ 8 * (1 - u) ^ 2 * c + eUW ≤ 2 * (1 - u) * p) ∨
            (1 ≤ 2 * u ∧ 8 * u ^ 2 * c + eUW ≤ 2 * u * p)) :
    c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) ≤
      p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax := by
  have hmain : ∀ s : ℚ, 0 ≤ s → s ^ 2 = (2 * u - 1) ^ 2 →
      2 * (1 + s ^ 2) * c - p + eUW ≤ s * (p - 4 * c) →
      c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) ≤
        p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax := by
    intro s hs hsq hle
    have h1 : s * (p - 4 * c) ≤ s * (pmax - 4 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) hs
    have h2 : s ≤ al / 2 + s ^ 2 / (2 * al) := by
      have hnn : 0 ≤ (s - al) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (s - al) ^ 2 / (2 * al) := div_nonneg hnn (by linarith)
      have hid : (s - al) ^ 2 / (2 * al) = al / 2 + s ^ 2 / (2 * al) - s := by
        field_simp [ne_of_gt hal]; ring
      linarith
    have h3 : s * (pmax - 4 * c) ≤ (al / 2 + s ^ 2 / (2 * al)) * (pmax - 4 * c) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [hsq] at hle h3
    have halg : c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) -
        (p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax) =
        (2 * (1 + (2 * u - 1) ^ 2) * c - p + eUW) -
          (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * (pmax - 4 * c) := by
      field_simp [ne_of_gt hal]; ring
    linarith
  rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine hmain (1 - 2 * u) (by linarith) (by ring) ?_
    have : 8 * (1 - u) ^ 2 = 2 * (1 + (1 - 2 * u) ^ 2) + 4 * (1 - 2 * u) := by ring
    have : 2 * (1 - u) = 1 + (1 - 2 * u) := by ring
    linarith
  · refine hmain (2 * u - 1) (by linarith) (by ring) ?_
    have : 8 * u ^ 2 = 2 * (1 + (2 * u - 1) ^ 2) + 4 * (2 * u - 1) := by ring
    have : 2 * u = 1 + (2 * u - 1) := by ring
    linarith

/-- Helper: quadratic form `∑ u, ∑ v, if G.Adj u v then y u * y v else 0` for a 2-valued function
constant `a` on `U` and `b` on `W = univ \ U`. -/
lemma quad_two_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (a b : ℚ) :
    let W := Finset.univ \ U
    let e2U : ℕ := ∑ u ∈ U, (U.filter (G.Adj u)).card
    let eUW : ℕ := ∑ u ∈ U, (W.filter (G.Adj u)).card
    let e2W : ℕ := ∑ u ∈ W, (W.filter (G.Adj u)).card
    (∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
      a * a * (e2U : ℚ) + 2 * a * b * (eUW : ℚ) + b * b * (e2W : ℚ) := by
  intro W e2U eUW e2W
  have hd : Disjoint U W := Finset.sdiff_disjoint.symm
  have hu : U ∪ W = Finset.univ := by ext x; simp [W]
  have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
      (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) := by
    intro u
    have hsplit : ∑ v : V, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
        ∑ v ∈ U ∪ W, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) := by
      rw [hu]
    rw [hsplit, Finset.sum_union hd]
    have hU : ∑ v ∈ U, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
        (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ)) := by
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by by_cases h : G.Adj u v <;> simp [h, hv]
    have hW : ∑ v ∈ W, (if G.Adj u v then (if u ∈ U then a else b) * (if v ∈ U then a else b) else 0) =
        (if u ∈ U then a else b) * (b * ((W.filter (G.Adj u)).card : ℚ)) := by
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by
        have hnotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
        by_cases h : G.Adj u v <;> simp [h, hnotU]
    rw [hU, hW]; ring
  simp_rw [hinner]
  have houter : ∑ u : V, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) =
      ∑ u ∈ U ∪ W, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) := by
    rw [hu]
  rw [houter, Finset.sum_union hd]
  have hU_out : ∑ u ∈ U, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) =
      a * a * (e2U : ℚ) + a * b * (eUW : ℚ) := by
    dsimp only [e2U, eUW]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu' => by simp [hu']; ring
  have hW_out : ∑ u ∈ W, (if u ∈ U then a else b) * (a * ((U.filter (G.Adj u)).card : ℚ) + b * ((W.filter (G.Adj u)).card : ℚ)) =
      a * b * (eUW : ℚ) + b * b * (e2W : ℚ) := by
    have hcomm : (∑ u ∈ W, (U.filter (G.Adj u)).card) = eUW := (sum_filter_adj_comm G U W).symm
    rw [← hcomm]; dsimp only [e2W]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu' => by
      have hnotU : u ∉ U := (Finset.mem_sdiff.mp hu').2
      simp [hnotU]; ring
  rw [hU_out, hW_out]; ring

/-- Edge total decomposition across `(U, univ \ U)`. -/
lemma twice_edges_two_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    let W := Finset.univ \ U
    (∑ u ∈ U, (U.filter (G.Adj u)).card) + 2 * (∑ u ∈ U, (W.filter (G.Adj u)).card) +
      (∑ u ∈ W, (W.filter (G.Adj u)).card) = 2 * G.edgeSet.ncard := by
  intro W
  have hd : Disjoint U W := Finset.sdiff_disjoint.symm
  have hu : U ∪ W = Finset.univ := by ext x; simp [W]
  rw [twice_edgeSet_ncard G]
  have hdeg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card =
      (U.filter (G.Adj u)).card + (W.filter (G.Adj u)).card := by
    intro u
    have hf : Finset.univ.filter (G.Adj u) = U.filter (G.Adj u) ∪ W.filter (G.Adj u) := by
      ext x; simp [W]; tauto
    rw [hf, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd)]
  have hsum : ∑ u : V, (Finset.univ.filter (G.Adj u)).card =
      ∑ u ∈ U ∪ W, (Finset.univ.filter (G.Adj u)).card := by rw [hu]
  rw [hsum, Finset.sum_union hd]
  simp_rw [hdeg, Finset.sum_add_distrib]
  rw [sum_filter_adj_comm G W U]
  omega

/-- Exact finite-`n` cut bound when `2 * |U| ≤ n`. -/
lemma cut_bound_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) (hU : 2 * U.card ≤ Fintype.card V) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eUW : ℚ := ((∑ x ∈ U, ((Finset.univ \ U).filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    8 * (1 - u) ^ 2 * c + eUW ≤ 2 * (1 - u) * p := by
  intro n u p eUW
  set W := Finset.univ \ U
  have hWcard : W.card = Fintype.card V - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hW_pos : (0 : ℚ) < (W.card : ℚ) := by
    have : 0 < W.card := by omega
    exact_mod_cast this
  have hW_eq : (W.card : ℚ) = n * (1 - u) := by
    have : (W.card : ℚ) = n - (U.card : ℚ) := by
      rw [hWcard, Nat.cast_sub (by omega)]
    rw [this]; dsimp only [u]; field_simp [ne_of_gt hn_pos]
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
  have hu1 : 2 * u ≤ 1 := by
    dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
  -- Weighting A: 0 on U, n / (2 * W.card) on W
  let bA : ℚ := n / (2 * (W.card : ℚ))
  have hbA0 : 0 ≤ bA := div_nonneg (le_of_lt hn_pos) (by linarith)
  have hbA1 : bA ≤ 1 := by
    dsimp only [bA]; rw [div_le_one (by linarith)]
    have : Fintype.card V ≤ 2 * W.card := by omega
    dsimp only [n]; exact_mod_cast this
  have hsumA : ∑ v : V, (if v ∈ U then (0 : ℚ) else bA) = n / 2 := by
    have hd : Disjoint U W := Finset.sdiff_disjoint.symm
    have hu_eq : U ∪ W = Finset.univ := by ext x; simp [W]
    have hs : ∑ v : V, (if v ∈ U then (0 : ℚ) else bA) = ∑ v ∈ U ∪ W, (if v ∈ U then (0 : ℚ) else bA) := by
      rw [hu_eq]
    rw [hs, Finset.sum_union hd]
    have h1 : ∑ v ∈ U, (if v ∈ U then (0 : ℚ) else bA) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [hv]
    have h2 : ∑ v ∈ W, (if v ∈ U then (0 : ℚ) else bA) = (W.card : ℚ) * bA := by
      calc ∑ v ∈ W, (if v ∈ U then (0 : ℚ) else bA)
          = ∑ _v ∈ W, bA := Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
        _ = (W.card : ℚ) * bA := by simp
    rw [h1, zero_add, h2]; dsimp only [bA]; field_simp [ne_of_gt hW_pos]
  obtain ⟨SA, hSAcard, hSAle⟩ := exists_half_two_mul_edges_le_weighted_half G hn
    (fun v => if v ∈ U then (0 : ℚ) else bA)
    (fun v => by by_cases hv : v ∈ U <;> simp [hv, hbA0, hbA1]) hsumA
  rw [quad_two_part G U 0 bA] at hSAle
  -- Weighting B: 1 on U, (n/2 - U.card) / W.card on W
  let bB : ℚ := (n / 2 - (U.card : ℚ)) / (W.card : ℚ)
  have hbB0 : 0 ≤ bB := div_nonneg (by
    have : (2 * U.card : ℚ) ≤ n := by dsimp only [n]; exact_mod_cast hU
    linarith) (le_of_lt hW_pos)
  have hbB1 : bB ≤ 1 := by
    dsimp only [bB]; rw [div_le_one hW_pos, hW_eq]
    dsimp only [u]; field_simp [ne_of_gt hn_pos]; linarith
  have hsumB : ∑ v : V, (if v ∈ U then (1 : ℚ) else bB) = n / 2 := by
    have hd : Disjoint U W := Finset.sdiff_disjoint.symm
    have hu_eq : U ∪ W = Finset.univ := by ext x; simp [W]
    have hs : ∑ v : V, (if v ∈ U then (1 : ℚ) else bB) = ∑ v ∈ U ∪ W, (if v ∈ U then (1 : ℚ) else bB) := by
      rw [hu_eq]
    rw [hs, Finset.sum_union hd]
    have h1 : ∑ v ∈ U, (if v ∈ U then (1 : ℚ) else bB) = (U.card : ℚ) := by
      calc ∑ v ∈ U, (if v ∈ U then (1 : ℚ) else bB) = ∑ _v ∈ U, (1 : ℚ) :=
            Finset.sum_congr rfl fun v hv => by simp [hv]
        _ = (U.card : ℚ) := by simp
    have h2 : ∑ v ∈ W, (if v ∈ U then (1 : ℚ) else bB) = (W.card : ℚ) * bB := by
      calc ∑ v ∈ W, (if v ∈ U then (1 : ℚ) else bB) = ∑ _v ∈ W, bB :=
            Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
        _ = (W.card : ℚ) * bB := by simp
    rw [h1, h2]; dsimp only [bB]; field_simp [ne_of_gt hW_pos]; ring
  obtain ⟨SB, hSBcard, hSBle⟩ := exists_half_two_mul_edges_le_weighted_half G hn
    (fun v => if v ∈ U then (1 : ℚ) else bB)
    (fun v => by by_cases hv : v ∈ U <;> simp [hv, hbB0, hbB1]) hsumB
  rw [quad_two_part G U 1 bB] at hSBle
  -- Normalize into densities eU, eUW, eW
  set eU : ℚ := ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
  set eW : ℚ := ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (2 * n ^ 2)
  have htot : eU + eUW + eW = p := by
    have h2 := twice_edges_two_part G U
    have h2q : ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) +
        2 * ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) +
        ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) = 2 * (G.edgeSet.ncard : ℚ) := by
      exact_mod_cast h2
    dsimp only [eU, eUW, eW, p]
    field_simp [ne_of_gt hn_pos]
    linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hbA_eq : bA = 1 / (2 * (1 - u)) := by
    dsimp only [bA]; rw [hW_eq]; field_simp [ne_of_gt hn_pos, ne_of_gt h1u_pos]
  have hbB_eq : bB = (1 - 2 * u) / (2 * (1 - u)) := by
    dsimp only [bB]; rw [hW_eq]; dsimp only [u]
    field_simp [ne_of_gt hn_pos, ne_of_gt h1u_pos]
  have hdiv2 : ∀ x : ℚ, x = 2 * n ^ 2 * (x / (2 * n ^ 2)) := fun x => by
    have hne : (2 * n ^ 2 : ℚ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hne]
  have hdiv1 : ∀ x : ℚ, x = n ^ 2 * (x / n ^ 2) := fun x => by
    have hne : (n ^ 2 : ℚ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hne]
  have hA_fin : 4 * (1 - u) ^ 2 * c ≤ eW := by
    have hSAc := hmin SA hSAcard
    have h1 : 2 * (c * n ^ 2) ≤ bA * bA * ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) := by
      linarith
    rw [hbA_eq, hdiv2 ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ)] at h1
    change 2 * (c * n ^ 2) ≤ 1 / (2 * (1 - u)) * (1 / (2 * (1 - u))) * (2 * n ^ 2 * eW) at h1
    have h3 : (2 * n ^ 2) * (4 * (1 - u) ^ 2 * c) ≤ (2 * n ^ 2) * eW := by
      have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 4 * (1 - u) ^ 2 by positivity)
      have hne : (2 * (1 - u) : ℚ) ≠ 0 := by linarith
      have hr : 4 * (1 - u) ^ 2 * (1 / (2 * (1 - u)) * (1 / (2 * (1 - u))) * (2 * n ^ 2 * eW)) = 2 * n ^ 2 * eW := by
        have hsq : 4 * (1 - u) ^ 2 = (2 * (1 - u)) * (2 * (1 - u)) := by ring
        rw [hsq]; field_simp [hne]
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hB_fin : 4 * (1 - u) ^ 2 * c ≤
      4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW := by
    have hSBc := hmin SB hSBcard
    have h1 : 2 * (c * n ^ 2) ≤
        ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ) +
        2 * bB * ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) +
        bB * bB * ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ) := by
      linarith
    rw [hbB_eq,
        hdiv2 ((∑ x ∈ U, (U.filter (G.Adj x)).card : ℕ) : ℚ),
        hdiv1 ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ),
        hdiv2 ((∑ x ∈ W, (W.filter (G.Adj x)).card : ℕ) : ℚ)] at h1
    change 2 * (c * n ^ 2) ≤ 2 * n ^ 2 * eU +
        2 * ((1 - 2 * u) / (2 * (1 - u))) * (n ^ 2 * eUW) +
        (1 - 2 * u) / (2 * (1 - u)) * ((1 - 2 * u) / (2 * (1 - u))) * (2 * n ^ 2 * eW) at h1
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 4 * (1 - u) ^ 2 by positivity)
    have h3 : (2 * n ^ 2) * (4 * (1 - u) ^ 2 * c) ≤
        (2 * n ^ 2) * (4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) := by
      have hne : (1 - u : ℚ) ≠ 0 := ne_of_gt h1u_pos
      have hr : 4 * (1 - u) ^ 2 * (2 * n ^ 2 * eU + 2 * ((1 - 2 * u) / (2 * (1 - u))) * (n ^ 2 * eUW) +
          (1 - 2 * u) / (2 * (1 - u)) * ((1 - 2 * u) / (2 * (1 - u))) * (2 * n ^ 2 * eW)) =
          2 * n ^ 2 * (4 * (1 - u) ^ 2 * eU + 2 * (1 - 2 * u) * (1 - u) * eUW + (1 - 2 * u) ^ 2 * eW) := by
        field_simp [hne]; ring
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  exact arith_cut_combine hu0 hu1 htot hA_fin hB_fin

/-- **Exact Finite-`n` Polynomial Cut-Subset Inequality:** for EVERY subset `U : Finset V` (any size!),
every `α > 0`, and every `pmax ≥ E / n^2`,
`c * ((2 + 2 * α) + (2 + 2 / α) * (2u - 1)^2) ≤ p - e(U, V \ U)/n^2 + (α/2 + (2u - 1)^2 / (2α)) * pmax`. -/
lemma cut_poly_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {c pmax al : ℚ}
    (hal : 0 < al)
    (hpmax : (G.edgeSet.ncard : ℚ) ≤ pmax * (Fintype.card V : ℚ) ^ 2)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (U : Finset V) :
    let n : ℚ := Fintype.card V
    let u : ℚ := (U.card : ℚ) / n
    let p : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eUW : ℚ := ((∑ x ∈ U, ((Finset.univ \ U).filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    c * ((2 + 2 * al) + (2 + 2 / al) * (2 * u - 1) ^ 2) ≤
      p - eUW + (al / 2 + (2 * u - 1) ^ 2 / (2 * al)) * pmax := by
  intro n u p eUW
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have h4c : 4 * c ≤ p := by
    have h := four_mul_le_edge_density G hn hmin
    dsimp only [p]; rw [le_div_iff₀ (by positivity)]; linarith
  have hp_le : p ≤ pmax := by
    dsimp only [p]; rw [div_le_iff₀ (by positivity)]; exact hpmax
  refine arith_cut_poly hal h4c hp_le ?_
  by_cases hU : 2 * U.card ≤ Fintype.card V
  · left
    refine ⟨?_, cut_bound_of_le_half G hn hmin U hU⟩
    dsimp only [u, n]; rw [← mul_div_assoc, div_le_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hU
  · right
    set W := Finset.univ \ U
    have hWcard : W.card = Fintype.card V - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hWle : 2 * W.card ≤ Fintype.card V := by omega
    have hcb := cut_bound_of_le_half G hn hmin W hWle
    have hWU : Finset.univ \ W = U := by ext x; simp [W]
    have hcomm : ∑ x ∈ W, ((Finset.univ \ W).filter (G.Adj x)).card =
        ∑ x ∈ U, (W.filter (G.Adj x)).card := by
      rw [hWU]; exact sum_filter_adj_comm G W U
    have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
    have h1w : 1 - (W.card : ℚ) / n = u := by
      have : (W.card : ℚ) = n - (U.card : ℚ) := by
        rw [hWcard, Nat.cast_sub hUle]
      rw [this]; dsimp only [u]; field_simp [ne_of_gt hn_pos]; ring
    dsimp only at hcb
    rw [hcomm] at hcb
    change 8 * (1 - (W.card : ℚ) / n) ^ 2 * c + eUW ≤ 2 * (1 - (W.card : ℚ) / n) * p at hcb
    rw [h1w] at hcb
    refine ⟨?_, hcb⟩
    dsimp only [u, n]; rw [← mul_div_assoc, one_le_div (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast (by omega : Fintype.card V ≤ 2 * U.card)

/-- Pure rational degree-variance edge elimination lemma. -/
lemma arith_edge_var {d0 d1 c p eAB eAW eBW eW e1 e2 : ℚ}
    (hd0 : 2 * d0 < 1) (hd1 : 2 * d1 < 1) (htot : eAB + eAW + eBW + eW = p)
    (hc1 : c ≤ e1) (hc2 : c ≤ e2)
    (he1 : e1 ≤ ((1 / 2 - d0) / (1 - d0 - d1)) * eAW + ((1 / 2 - d0) / (1 - d0 - d1)) ^ 2 * eW)
    (he2 : e2 ≤ ((1 / 2 - d1) / (1 - d0 - d1)) * eBW + ((1 / 2 - d1) / (1 - d0 - d1)) ^ 2 * eW) :
    (1 - d0 - d1) ^ 2 * c ≤ (1 / 2 - d0) * (1 / 2 - d1) * (p - eAB) := by
  have hden : 0 < 1 - d0 - d1 := by linarith
  set t1 := (1 / 2 - d0) / (1 - d0 - d1)
  set t2 := (1 / 2 - d1) / (1 - d0 - d1)
  have ht1 : 0 < t1 := div_pos (by linarith) hden
  have ht2 : 0 < t2 := div_pos (by linarith) hden
  have ht12 : t1 + t2 = 1 := by
    dsimp only [t1, t2]; field_simp [ne_of_gt hden]; ring
  have h1 : t2 * c ≤ t2 * (t1 * eAW + t1 ^ 2 * eW) :=
    mul_le_mul_of_nonneg_left (le_trans hc1 he1) (le_of_lt ht2)
  have h2 : t1 * c ≤ t1 * (t2 * eBW + t2 ^ 2 * eW) :=
    mul_le_mul_of_nonneg_left (le_trans hc2 he2) (le_of_lt ht1)
  have hcomb : c ≤ t1 * t2 * (p - eAB) := by
    have hl : t2 * c + t1 * c = c := by rw [← add_mul, add_comm, ht12, one_mul]
    have hr : t2 * (t1 * eAW + t1 ^ 2 * eW) + t1 * (t2 * eBW + t2 ^ 2 * eW) =
        t1 * t2 * (eAW + eBW + (t1 + t2) * eW) := by ring
    rw [ht12, one_mul] at hr
    have hp : eAW + eBW + eW = p - eAB := by linarith
    rw [hp] at hr
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℚ) ≤ (1 - d0 - d1) ^ 2 by positivity)
  have hr : (1 - d0 - d1) ^ 2 * (t1 * t2 * (p - eAB)) = (1 / 2 - d0) * (1 / 2 - d1) * (p - eAB) := by
    dsimp only [t1, t2]; field_simp [ne_of_gt hden]
  linarith

/-- Exact finite-`n` degree-variance edge elimination for any edge `p ~ q` with `2*deg(p) < n` and
`2*deg(q) < n`: `(1 - d_p - d_q)^2 * c ≤ (1/2 - d_p) * (1/2 - d_q) * (p - e(N(p), N(q))/n^2)`. -/
lemma edge_elim_exact_var_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    {p q : V} (hpq : G.Adj p q)
    (hdp : 2 * (Finset.univ.filter (G.Adj p)).card < Fintype.card V)
    (hdq : 2 * (Finset.univ.filter (G.Adj q)).card < Fintype.card V) :
    let n : ℚ := Fintype.card V
    let d0 : ℚ := ((Finset.univ.filter (G.Adj p)).card : ℚ) / n
    let d1 : ℚ := ((Finset.univ.filter (G.Adj q)).card : ℚ) / n
    let pe : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eAB : ℚ := ((∑ x ∈ Finset.univ.filter (G.Adj p),
      ((Finset.univ.filter (G.Adj q)).filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    (1 - d0 - d1) ^ 2 * c ≤ (1 / 2 - d0) * (1 / 2 - d1) * (pe - eAB) := by
  intro n d0 d1 pe eAB
  let A : Finset V := Finset.univ.filter (G.Adj p)
  let B : Finset V := Finset.univ.filter (G.Adj q)
  let W : Finset V := Finset.univ \ (A ∪ B)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    exact false_of_triangle_of_cliqueFree_three hcf hpq
      (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2
  have hABW : Disjoint (A ∪ B) W := Finset.sdiff_disjoint.symm
  have hAW : Disjoint A W := Disjoint.mono_left Finset.subset_union_left hABW
  have hBW : Disjoint B W := Disjoint.mono_left Finset.subset_union_right hABW
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := isIndep_filter_adj_of_cliqueFree_three hcf p
  have hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := isIndep_filter_adj_of_cliqueFree_three hcf q
  have hA_lt : 2 * A.card < Fintype.card V := hdp
  have hB_lt : 2 * B.card < Fintype.card V := hdq
  have hWcard : W.card = Fintype.card V - A.card - B.card := by
    dsimp only [W]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hAB]
    omega
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hW_pos : (0 : ℚ) < (W.card : ℚ) := by
    have : 0 < W.card := by omega
    exact_mod_cast this
  have hW_eq : (W.card : ℚ) = n * (1 - d0 - d1) := by
    have : (W.card : ℚ) = n - (A.card : ℚ) - (B.card : ℚ) := by
      have h1 : A.card + B.card ≤ Fintype.card V := by omega
      have : W.card + A.card + B.card = Fintype.card V := by omega
      have hq : (W.card : ℚ) + (A.card : ℚ) + (B.card : ℚ) = n := by dsimp only [n]; exact_mod_cast this
      linarith
    rw [this]; dsimp only [d0, d1, A, B]; field_simp [ne_of_gt hn_pos]
  -- Helper: fractional weighting supported on independent I (weight 1) + W (weight t) + 0 elsewhere
  have hpart : ∀ (I J : Finset V), Disjoint I J → Disjoint I W → Disjoint J W →
      (I ∪ J) ∪ W = Finset.univ → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      2 * I.card < Fintype.card V → 2 * J.card < Fintype.card V →
      let t : ℚ := (n / 2 - (I.card : ℚ)) / (W.card : ℚ)
      c * n ^ 2 ≤ t * ((∑ u ∈ W, (I.filter (G.Adj u)).card : ℕ) : ℚ) +
        t ^ 2 * (((∑ u ∈ W, (W.filter (G.Adj u)).card : ℕ) : ℚ) / 2) := by
    intro I J hIJ hIW hJW hun hIind hIlt hJlt t
    have hIJW : Disjoint (I ∪ J) W := Finset.disjoint_union_left.mpr ⟨hIW, hJW⟩
    have hIcard_le : (I.card : ℚ) < n / 2 := by
      have : (2 * I.card : ℚ) < n := by dsimp only [n]; exact_mod_cast hIlt
      linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hW_pos)
    have ht1 : t ≤ 1 := by
      dsimp only [t]; rw [div_le_one hW_pos]
      have htot : I.card + J.card + W.card = Fintype.card V := by
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hIJW, Finset.card_union_of_disjoint hIJ, Finset.card_univ] at hc
        exact hc
      have h1 : (I.card : ℚ) + (J.card : ℚ) + (W.card : ℚ) = n := by dsimp only [n]; exact_mod_cast htot
      have h2 : (2 * J.card : ℚ) < n := by dsimp only [n]; exact_mod_cast hJlt
      linarith
    let y : V → ℚ := fun v => if v ∈ I then 1 else if v ∈ W then t else 0
    have hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := fun v => by
      dsimp only [y]; split_ifs <;> constructor <;> linarith
    have hsum_y : ∑ v : V, y v = n / 2 := by
      have hs : ∑ v : V, y v = ∑ v ∈ (I ∪ J) ∪ W, y v := by rw [hun]
      rw [hs, Finset.sum_union hIJW, Finset.sum_union hIJ]
      have h1 : ∑ v ∈ I, y v = (I.card : ℚ) := by
        calc ∑ v ∈ I, y v = ∑ _v ∈ I, (1 : ℚ) := Finset.sum_congr rfl fun v hv => by simp [y, hv]
          _ = (I.card : ℚ) := by simp
      have h2 : ∑ v ∈ J, y v = 0 := Finset.sum_eq_zero fun v hv => by
        have h1' : v ∉ I := Finset.disjoint_right.mp hIJ hv
        have h2' : v ∉ W := Finset.disjoint_left.mp hJW hv
        simp [y, h1', h2']
      have h3 : ∑ v ∈ W, y v = (W.card : ℚ) * t := by
        calc ∑ v ∈ W, y v = ∑ _v ∈ W, t := Finset.sum_congr rfl fun v hv => by
              simp [y, Finset.disjoint_right.mp hIW hv, hv]
          _ = (W.card : ℚ) * t := by simp
      rw [h1, h2, h3, add_zero]; dsimp only [t]; field_simp [ne_of_gt hW_pos]; ring
    obtain ⟨S, hScard, hSle⟩ := exists_half_two_mul_edges_le_weighted_half G hn y hy hsum_y
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) =
        2 * t * ((∑ u ∈ W, (I.filter (G.Adj u)).card : ℕ) : ℚ) +
        t ^ 2 * ((∑ u ∈ W, (W.filter (G.Adj u)).card : ℕ) : ℚ) := by
      -- Split outer & inner sums over I, J, W (y = 0 on J, I is independent!)
      have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then y u * y v else 0) =
          y u * (((I.filter (G.Adj u)).card : ℚ) + t * ((W.filter (G.Adj u)).card : ℚ)) := by
        intro u
        have hs : (∑ v : V, if G.Adj u v then y u * y v else 0) =
            ∑ v ∈ (I ∪ J) ∪ W, if G.Adj u v then y u * y v else 0 := by rw [hun]
        rw [hs, Finset.sum_union hIJW, Finset.sum_union hIJ]
        have hI' : (∑ v ∈ I, if G.Adj u v then y u * y v else 0) = y u * ((I.filter (G.Adj u)).card : ℚ) := by
          rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => by by_cases h : G.Adj u v <;> simp [h, y, hv]
        have hJ' : (∑ v ∈ J, if G.Adj u v then y u * y v else 0) = 0 :=
          Finset.sum_eq_zero fun v hv => by
            have h1' : v ∉ I := Finset.disjoint_right.mp hIJ hv
            have h2' : v ∉ W := Finset.disjoint_left.mp hJW hv
            by_cases h : G.Adj u v <;> simp [h, y, h1', h2']
        have hW' : (∑ v ∈ W, if G.Adj u v then y u * y v else 0) = y u * (t * ((W.filter (G.Adj u)).card : ℚ)) := by
          rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => by
            have h1' : v ∉ I := Finset.disjoint_right.mp hIW hv
            by_cases h : G.Adj u v <;> simp [h, y, h1', hv]
        rw [hI', hJ', hW']; ring
      simp_rw [hinner]
      have hs : (∑ u : V, y u * (((I.filter (G.Adj u)).card : ℚ) + t * ((W.filter (G.Adj u)).card : ℚ))) =
          ∑ u ∈ (I ∪ J) ∪ W, y u * (((I.filter (G.Adj u)).card : ℚ) + t * ((W.filter (G.Adj u)).card : ℚ)) := by
        rw [hun]
      rw [hs, Finset.sum_union hIJW, Finset.sum_union hIJ]
      have hI0 : ∀ u ∈ I, (I.filter (G.Adj u)).card = 0 := fun u hu => Finset.card_eq_zero.mpr (by
        ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hz; exact hIind u hu z hz)
      have h1 : ∑ u ∈ I, y u * (((I.filter (G.Adj u)).card : ℚ) + t * ((W.filter (G.Adj u)).card : ℚ)) =
          t * ((∑ u ∈ W, (I.filter (G.Adj u)).card : ℕ) : ℚ) := by
        rw [← sum_filter_adj_comm G I W]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => by simp [y, hu, hI0 u hu]
      have h2 : ∑ u ∈ J, y u * (((I.filter (G.Adj u)).card : ℚ) + t * ((W.filter (G.Adj u)).card : ℚ)) = 0 :=
        Finset.sum_eq_zero fun u hu => by
          simp [y, Finset.disjoint_right.mp hIJ hu, Finset.disjoint_left.mp hJW hu]
      have h3 : ∑ u ∈ W, y u * (((I.filter (G.Adj u)).card : ℚ) + t * ((W.filter (G.Adj u)).card : ℚ)) =
          t * ((∑ u ∈ W, (I.filter (G.Adj u)).card : ℕ) : ℚ) +
          t ^ 2 * ((∑ u ∈ W, (W.filter (G.Adj u)).card : ℕ) : ℚ) := by
        push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => by simp [y, Finset.disjoint_right.mp hIW hu, hu]; ring
      rw [h1, h2, h3]; ring
    have hSc := hmin S hScard
    rw [hquad] at hSle
    linarith
  have hun1 : (A ∪ B) ∪ W = Finset.univ := by ext u; simp [W]
  have hun2 : (B ∪ A) ∪ W = Finset.univ := by rw [Finset.union_comm B A]; exact hun1
  have hpA := hpart A B hAB hAW hBW hun1 hAind hA_lt hB_lt
  have hpB := hpart B A hAB.symm hBW hAW hun2 hBind hB_lt hA_lt
  -- Total edge count: 2*eAW + 2*eBW + E2W + 2*eAB = 2*E
  let eAW_n : ℕ := ∑ u ∈ W, (A.filter (G.Adj u)).card
  let eBW_n : ℕ := ∑ u ∈ W, (B.filter (G.Adj u)).card
  let E2W_n : ℕ := ∑ u ∈ W, (W.filter (G.Adj u)).card
  let eAB_n : ℕ := ∑ x ∈ A, (B.filter (G.Adj x)).card
  have htot_nat : 2 * eAW_n + 2 * eBW_n + E2W_n + 2 * eAB_n = 2 * G.edgeSet.ncard := by
    rw [twice_edgeSet_ncard G]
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
        ∑ u ∈ (A ∪ B) ∪ W, (Finset.univ.filter (G.Adj u)).card := by rw [hun1]
    rw [hsum_deg, Finset.sum_union hABW, Finset.sum_union hAB]
    simp_rw [hdeg_split, Finset.sum_add_distrib]
    rw [hA0, hB0, sum_filter_adj_comm G B A, sum_filter_adj_comm G A W, sum_filter_adj_comm G B W]
    dsimp only [eAB_n, eAW_n, eBW_n, E2W_n]; omega
  set eAW : ℚ := (eAW_n : ℚ) / n ^ 2
  set eBW : ℚ := (eBW_n : ℚ) / n ^ 2
  set eW : ℚ := (E2W_n : ℚ) / (2 * n ^ 2)
  have htot : eAB + eAW + eBW + eW = pe := by
    have hq : 2 * (eAW_n : ℚ) + 2 * (eBW_n : ℚ) + (E2W_n : ℚ) + 2 * (eAB_n : ℚ) =
        2 * (G.edgeSet.ncard : ℚ) := by exact_mod_cast htot_nat
    dsimp only [eAB, eAW, eBW, eW, pe, eAB_n, A, B] at hq ⊢
    field_simp [ne_of_gt hn_pos]; linarith
  have hd0_lt : 2 * d0 < 1 := by
    dsimp only [d0, n]; rw [← mul_div_assoc, div_lt_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hdp
  have hd1_lt : 2 * d1 < 1 := by
    dsimp only [d1, n]; rw [← mul_div_assoc, div_lt_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hdq
  have hden_pos : 0 < 1 - d0 - d1 := by linarith
  have htA : (n / 2 - (A.card : ℚ)) / (W.card : ℚ) = (1 / 2 - d0) / (1 - d0 - d1) := by
    rw [hW_eq]; dsimp only [d0, A]; field_simp [ne_of_gt hn_pos, ne_of_gt hden_pos]
  have htB : (n / 2 - (B.card : ℚ)) / (W.card : ℚ) = (1 / 2 - d1) / (1 - d0 - d1) := by
    rw [hW_eq]; dsimp only [d1, B]; field_simp [ne_of_gt hn_pos, ne_of_gt hden_pos]
  have he1 : c ≤ ((1 / 2 - d0) / (1 - d0 - d1)) * eAW + ((1 / 2 - d0) / (1 - d0 - d1)) ^ 2 * eW := by
    rw [htA] at hpA
    have hmul := div_le_div_of_nonneg_right hpA (show (0 : ℚ) ≤ n ^ 2 by positivity)
    have hl : c * n ^ 2 / n ^ 2 = c := by field_simp [ne_of_gt hn_pos]
    have hr : (((1 / 2 - d0) / (1 - d0 - d1)) * (eAW_n : ℚ) +
        ((1 / 2 - d0) / (1 - d0 - d1)) ^ 2 * ((E2W_n : ℚ) / 2)) / n ^ 2 =
        ((1 / 2 - d0) / (1 - d0 - d1)) * eAW + ((1 / 2 - d0) / (1 - d0 - d1)) ^ 2 * eW := by
      dsimp only [eAW, eW]; ring
    linarith
  have he2 : c ≤ ((1 / 2 - d1) / (1 - d0 - d1)) * eBW + ((1 / 2 - d1) / (1 - d0 - d1)) ^ 2 * eW := by
    rw [htB] at hpB
    have hmul := div_le_div_of_nonneg_right hpB (show (0 : ℚ) ≤ n ^ 2 by positivity)
    have hl : c * n ^ 2 / n ^ 2 = c := by field_simp [ne_of_gt hn_pos]
    have hr : (((1 / 2 - d1) / (1 - d0 - d1)) * (eBW_n : ℚ) +
        ((1 / 2 - d1) / (1 - d0 - d1)) ^ 2 * ((E2W_n : ℚ) / 2)) / n ^ 2 =
        ((1 / 2 - d1) / (1 - d0 - d1)) * eBW + ((1 / 2 - d1) / (1 - d0 - d1)) ^ 2 * eW := by
      dsimp only [eBW, eW]; ring
    linarith
  exact arith_edge_var hd0_lt hd1_lt htot he1 he2 le_rfl le_rfl

end Erdos128Flag6
