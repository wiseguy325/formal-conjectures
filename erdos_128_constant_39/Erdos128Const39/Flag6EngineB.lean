module

public import Erdos128Const39.Erdos128Base
public import Erdos128Const39.Flag6Defs
public import Erdos128Const39.Flag6GraphLemmas
public import Erdos128Const39.Flag6CertEngineInit
public import Erdos128Const39.Flag6EngineA

@[expose] public section

namespace Erdos128Flag6

open Erdos128

noncomputable section

/-! ### Pure-`Nat` (`PN`) Slice Certificate Record & Master Contradiction Theorem -/

lemma matFromSqPN_val {d : ℕ} (sq : List (Nat → PN)) (i j : Fin d) :
    (matFromSqPN sq i.1 j.1).val = matFromSq (sq.map fun v (k : Fin d) => (v k.1).val) i j := by
  dsimp only [matFromSqPN, matFromSq]
  rw [pnSumList_val, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun v _ => PN.mul_val _ _

/-! ### Exact Equivalence Between `PN` 60-Slot Evaluator and `sym6` Integral Functional -/

lemma slot45K2FHalfPN_val (sd : SliceData) (e02 e03 e12 e13 e23 e04 e05 e14 e15 e45 : Bool) :
    (slot45K2FHalfPN sd (fK2N e02 e03 e12 e13 e23) e04 e05 e14 e15 e45).val =
      slotK2FHalf (fun i : Fin 10 => sd.lam_k2f i.1) e02 e03 e12 e13 e23 e04 e05 e14 e15 e45 := by
  dsimp only [slot45K2FHalfPN, slotK2FHalf, fK2, swapK2, K_CON]
  by_cases hlw : Nat.beq (sd.lam_k2f (fK2N e02 e03 e12 e13 e23) + sd.lam_k2f (swapK2N (fK2N e02 e03 e12 e13 e23))) 0 = true
  · simp only [hlw, ↓reduceIte, PN.zero_val]
    have h0 : sd.lam_k2f (fK2N e02 e03 e12 e13 e23) + sd.lam_k2f (swapK2N (fK2N e02 e03 e12 e13 e23)) = 0 :=
      Nat.eq_of_beq_eq_true hlw
    have h1 : (sd.lam_k2f (fK2N e02 e03 e12 e13 e23) : ℤ) + (sd.lam_k2f (swapK2N (fK2N e02 e03 e12 e13 e23)) : ℤ) = 0 := by
      exact_mod_cast h0
    rw [h1, zero_mul]
  · simp only [hlw, Bool.false_eq_true, ↓reduceIte, PN.mulNat_val]
    cases e45 <;> cases e04 <;> cases e15 <;> cases e05 <;> cases e14 <;>
      simp [PN.val]

lemma slot45VarHalfPN_val (lam_var : Nat) (e02 e03 e12 e13 e04 e05 e14 e15 e45 : Bool) :
    (slot45VarHalfPN lam_var e02 e03 e12 e13 e04 e05 e14 e15 e45).val =
      (lam_var : ℤ) * slotEdgeVarHalf e02 e03 e12 e13 e04 e05 e14 e15 e45 := by
  dsimp only [slot45VarHalfPN, slotEdgeVarHalf, K_CON]
  by_cases h0 : Nat.beq lam_var 0 = true
  · have hv : lam_var = 0 := Nat.eq_of_beq_eq_true h0
    subst hv; simp [PN.zero_val]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; rw [PN.mulNat_val, PN.add_val]
    congr 1
    have hA : ((PN.mul ⟨1, (if e02 then 1 else 0) + (if e12 then 1 else 0)⟩
        ⟨1, (if e03 then 1 else 0) + (if e13 then 1 else 0)⟩).mulNat 480000).val =
        8 * (1 - (if e02 then (1 : ℤ) else 0) - (if e12 then 1 else 0)) *
        (1 - (if e03 then 1 else 0) - (if e13 then 1 else 0)) * (2340000 / 39) := by
      rw [PN.mulNat_val, PN.mul_val]
      cases e02 <;> cases e12 <;> cases e03 <;> cases e13 <;> decide
    have hfw : (PN.add (PN.mul (if e02 then ⟨0, 1⟩ else ⟨1, 0⟩) (if e13 then ⟨0, 1⟩ else ⟨1, 0⟩))
        (PN.mul (if e03 then ⟨0, 1⟩ else ⟨1, 0⟩) (if e12 then ⟨0, 1⟩ else ⟨1, 0⟩))).val =
        (1 - 2 * (if e02 then (1 : ℤ) else 0)) * (1 - 2 * (if e13 then 1 else 0)) +
        (1 - 2 * (if e03 then 1 else 0)) * (1 - 2 * (if e12 then 1 else 0)) := by
      rw [PN.add_val, PN.mul_val, PN.mul_val]
      cases e02 <;> cases e12 <;> cases e03 <;> cases e13 <;> decide
    have hB : ∀ (fwP : PN),
        (if e45 = true then
          if Nat.beq ((if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0)) 1 = true then PN.zero
          else if Nat.beq ((if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0)) 0 = true then
            (fwP.mulNat 1170000).negate
          else fwP.mulNat 1170000
        else PN.zero).val =
        -(if e45 = true then
          fwP.val * (2340000 / 2) * (1 - ((if e04 && e15 then (1 : ℤ) else 0) + (if e05 && e14 then 1 else 0)))
        else 0) := by
      intro fwP
      cases e45 <;> cases e04 <;> cases e15 <;> cases e05 <;> cases e14 <;>
        simp [PN.zero_val, PN.negate_val, PN.mulNat_val] <;> ring
    rw [hA, hB, hfw]; ring

lemma slot45E2CutHalfPN_val (sd : SliceData) (e02 e03 e12 e13 e23 e04 e05 e14 e15 e45 : Bool) :
    (slot45E2CutHalfPN sd (fE2N e02 e03 e12 e13 e23) e04 e05 e14 e15 e45).val =
      slotE2CutHalf (fun i : Fin 15 => (sd.C1 i.1).val) (fun i : Fin 15 => (sd.Cs2 i.1).val)
        (fun i : Fin 15 => sd.w_tot i.1) e02 e03 e12 e13 e23 e04 e05 e14 e15 e45 := by
  dsimp only [slot45E2CutHalfPN, slotE2CutHalf, fE2, swapE2, K_CON, K_CON_NAT]
  generalize (e04 || e14) = u4
  generalize (e05 || e15) = u5
  have hft : (false == true) = false := rfl
  have htf_b : (true == false) = false := rfl
  cases e45 <;> cases u4 <;> cases u5 <;>
    simp only [beqB, hft, htf_b, beq_self_eq_true, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte,
      PN.add_val, PN.mulNat_val, PN.negate_val, PN.zero_val]
  all_goals (simp only [PN.val]; push_cast; ring)

lemma evalSlot45PN_val (sd : SliceData) (g : Graph6) :
    (evalSlot45PN sd g).val =
      slotK2F (fun i : Fin 10 => sd.lam_k2f i.1) g +
      (sd.lam_var : ℤ) * slotEdgeVar g +
      slotE2Cut (fun i : Fin 15 => (sd.C1 i.1).val) (fun i : Fin 15 => (sd.Cs2 i.1).val)
        (fun i : Fin 15 => sd.w_tot i.1) g -
      8 * K_CON * rawE2 (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val) g -
      8 * K_CON * rawK2 (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val) g := by
  dsimp only [evalSlot45PN, slotK2F, slotEdgeVar, slotE2Cut, rawE2, rawK2, fE2, fK2, K_CON, K_CON_NAT]
  by_cases h01 : g.e01 = true
  · simp only [h01, ↓reduceIte, PN.sub_val, PN.add_val, PN.mulNat_val,
      slot45K2FHalfPN_val, slot45VarHalfPN_val]
    push_cast; ring
  · have hf : g.e01 = false := Bool.eq_false_iff.mpr h01
    simp only [hf, Bool.false_eq_true, ↓reduceIte, PN.sub_val, PN.add_val, PN.mulNat_val,
      slot45E2CutHalfPN_val]
    push_cast; ring

lemma evalSlot15PN_val (sd : SliceData) (hfold : checkFolded sd = true)
    (g : Graph6) (htf : isTF6 g = true) :
    (evalSlot15PN sd g).val =
      48 * rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ))
          (fun i : Fin 7 => sd.lam_le i.1) (fun i : Fin 7 => sd.lam_ge i.1) g -
      2 * K_CON * ∑ b : Fin 7, evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) g := by
  have hm : packR4 (root4Of g) < 64 := pack6_lt _ _ _ _ _ _
  have hok := List.all_eq_true.mp t_r4_canon (packR4 (root4Of g)) (List.mem_range.mpr hm)
  rw [mkR4_packR4] at hok
  have hr : isTFR4 (root4Of g) = true := isTFR4_of_isTF6 g htf
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hb_blt, hq_blt⟩, _⟩
  have hb_lt : (canonR4InfoP (packR4 (root4Of g))).1 < 7 := lt_of_blt hb_blt
  have hq_lt : (canonR4InfoP (packR4 (root4Of g))).2 < 24 := lt_of_blt hq_blt
  set info := canonR4InfoP (packR4 (root4Of g))
  have htype : canonR4Type (root4Of g) = ⟨info.1, hb_lt⟩ := by
    dsimp only [canonR4Type]; simp [info, hb_lt]
  have hperm : canonR4Perm (root4Of g) = perm4 ⟨info.2, hq_lt⟩ := by
    dsimp only [canonR4Perm]; simp [info, hq_lt]
  -- Evaluate the 7-term sum: only b = ⟨info.1, hb_lt⟩ survives!
  have hsum7 : ∑ b : Fin 7, evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) g =
      (symAt (sd.wR4Sym info.1)
        (mask4N (adj6N g (perm4P info.2).q0 4) (adj6N g (perm4P info.2).q1 4)
                (adj6N g (perm4P info.2).q2 4) (adj6N g (perm4P info.2).q3 4))
        (mask4N (adj6N g (perm4P info.2).q0 5) (adj6N g (perm4P info.2).q1 5)
                (adj6N g (perm4P info.2).q2 5) (adj6N g (perm4P info.2).q3 5))).val := by
    rw [Finset.sum_eq_single ⟨info.1, hb_lt⟩]
    · dsimp only [evalCanonR4]
      rw [htype, if_pos rfl, hperm]
      have hql : ∀ c : Fin 6, ∀ i : Fin 4,
          adj6 g (liftPerm4 (perm4 ⟨info.2, hq_lt⟩) ⟨i.1, by omega⟩) c =
            adj6N g ((perm4P info.2).apply i.1) c.1 := fun c i => by
        have hlv : (liftPerm4 (perm4 ⟨info.2, hq_lt⟩) ⟨i.1, by omega⟩).1 = (perm4P info.2).apply i.1 := by
          dsimp only [liftPerm4]; rw [Equiv.coe_fn_mk, dif_pos i.2]; rfl
        dsimp only [adj6]; rw [hlv]
      have hg4 : (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e04 = adj6N g (perm4P info.2).q0 4 ∧
          (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e14 = adj6N g (perm4P info.2).q1 4 ∧
          (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e24 = adj6N g (perm4P info.2).q2 4 ∧
          (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e34 = adj6N g (perm4P info.2).q3 4 :=
        ⟨hql 4 0, hql 4 1, hql 4 2, hql 4 3⟩
      have hg5 : (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e05 = adj6N g (perm4P info.2).q0 5 ∧
          (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e15 = adj6N g (perm4P info.2).q1 5 ∧
          (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e25 = adj6N g (perm4P info.2).q2 5 ∧
          (permGraph6 (liftPerm4 (perm4 ⟨info.2, hq_lt⟩)) g).e35 = adj6N g (perm4P info.2).q3 5 :=
        ⟨hql 5 0, hql 5 1, hql 5 2, hql 5 3⟩
      dsimp only [mask4]
      rw [hg4.1, hg4.2.1, hg4.2.2.1, hg4.2.2.2, hg5.1, hg5.2.1, hg5.2.2.1, hg5.2.2.2]
    · intro b _ hne
      dsimp only [evalCanonR4]; rw [htype, if_neg (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Evaluate window term from checkFolded
  have hwin_ok : (sd.Cwin0 info.1).val =
        48 * (sd.lam_ge info.1 : ℤ) * (sd.p0K : ℤ) - 48 * (sd.lam_le info.1 : ℤ) * (11700 * (sd.p1_200 : ℤ)) ∧
      (sd.Cwin1 info.1).val =
        24 * (sd.lam_le info.1 : ℤ) * K_CON - 24 * (sd.lam_ge info.1 : ℤ) * K_CON := by
    simp only [checkFolded, Bool.and_eq_true] at hfold
    have hci := List.all_eq_true.mp hfold.2 info.1 (List.mem_range.mpr hb_lt)
    simp only [Bool.and_eq_true] at hci
    have h0 := PN.val_eq_of_eqb hci.1
    have h1 := PN.val_eq_of_eqb hci.2
    simp only [PN.val, K_CON, K_CON_NAT] at h0 h1 ⊢
    constructor <;> push_cast at h0 h1 ⊢ <;> linarith
  have hpk : canonR4InfoP (packR4N (root4Of g)) = info := rfl
  dsimp only [evalSlot15PN, rawWin]
  rw [hpk, hsum7, htype, PN.sub_val, PN.mulNat_val]
  cases h45 : g.e45
  · simp only [Bool.false_eq_true, ↓reduceIte, hwin_ok.1, K_CON, K_CON_NAT]; push_cast; ring
  · simp only [↓reduceIte, PN.add_val, hwin_ok.1, hwin_ok.2, K_CON, K_CON_NAT]; push_cast; ring


def slots45List (g : Graph6) : List Graph6 := [⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩, ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e12, g.e14, g.e13, g.e15, g.e24, g.e23, g.e25, g.e34, g.e45, g.e35⟩, ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e12, g.e15, g.e13, g.e14, g.e25, g.e23, g.e24, g.e35, g.e45, g.e34⟩, ⟨g.e02, g.e01, g.e03, g.e04, g.e05, g.e12, g.e23, g.e24, g.e25, g.e13, g.e14, g.e15, g.e34, g.e35, g.e45⟩, ⟨g.e02, g.e01, g.e04, g.e03, g.e05, g.e12, g.e24, g.e23, g.e25, g.e14, g.e13, g.e15, g.e34, g.e45, g.e35⟩, ⟨g.e02, g.e01, g.e05, g.e03, g.e04, g.e12, g.e25, g.e23, g.e24, g.e15, g.e13, g.e14, g.e35, g.e45, g.e34⟩, ⟨g.e03, g.e01, g.e02, g.e04, g.e05, g.e13, g.e23, g.e34, g.e35, g.e12, g.e14, g.e15, g.e24, g.e25, g.e45⟩, ⟨g.e03, g.e01, g.e04, g.e02, g.e05, g.e13, g.e34, g.e23, g.e35, g.e14, g.e12, g.e15, g.e24, g.e45, g.e25⟩, ⟨g.e03, g.e01, g.e05, g.e02, g.e04, g.e13, g.e35, g.e23, g.e34, g.e15, g.e12, g.e14, g.e25, g.e45, g.e24⟩, ⟨g.e04, g.e01, g.e02, g.e03, g.e05, g.e14, g.e24, g.e34, g.e45, g.e12, g.e13, g.e15, g.e23, g.e25, g.e35⟩, ⟨g.e04, g.e01, g.e03, g.e02, g.e05, g.e14, g.e34, g.e24, g.e45, g.e13, g.e12, g.e15, g.e23, g.e35, g.e25⟩, ⟨g.e04, g.e01, g.e05, g.e02, g.e03, g.e14, g.e45, g.e24, g.e34, g.e15, g.e12, g.e13, g.e25, g.e35, g.e23⟩, ⟨g.e05, g.e01, g.e02, g.e03, g.e04, g.e15, g.e25, g.e35, g.e45, g.e12, g.e13, g.e14, g.e23, g.e24, g.e34⟩, ⟨g.e05, g.e01, g.e03, g.e02, g.e04, g.e15, g.e35, g.e25, g.e45, g.e13, g.e12, g.e14, g.e23, g.e34, g.e24⟩, ⟨g.e05, g.e01, g.e04, g.e02, g.e03, g.e15, g.e45, g.e25, g.e35, g.e14, g.e12, g.e13, g.e24, g.e34, g.e23⟩, ⟨g.e12, g.e01, g.e13, g.e14, g.e15, g.e02, g.e23, g.e24, g.e25, g.e03, g.e04, g.e05, g.e34, g.e35, g.e45⟩, ⟨g.e12, g.e01, g.e14, g.e13, g.e15, g.e02, g.e24, g.e23, g.e25, g.e04, g.e03, g.e05, g.e34, g.e45, g.e35⟩, ⟨g.e12, g.e01, g.e15, g.e13, g.e14, g.e02, g.e25, g.e23, g.e24, g.e05, g.e03, g.e04, g.e35, g.e45, g.e34⟩, ⟨g.e13, g.e01, g.e12, g.e14, g.e15, g.e03, g.e23, g.e34, g.e35, g.e02, g.e04, g.e05, g.e24, g.e25, g.e45⟩, ⟨g.e13, g.e01, g.e14, g.e12, g.e15, g.e03, g.e34, g.e23, g.e35, g.e04, g.e02, g.e05, g.e24, g.e45, g.e25⟩, ⟨g.e13, g.e01, g.e15, g.e12, g.e14, g.e03, g.e35, g.e23, g.e34, g.e05, g.e02, g.e04, g.e25, g.e45, g.e24⟩, ⟨g.e14, g.e01, g.e12, g.e13, g.e15, g.e04, g.e24, g.e34, g.e45, g.e02, g.e03, g.e05, g.e23, g.e25, g.e35⟩, ⟨g.e14, g.e01, g.e13, g.e12, g.e15, g.e04, g.e34, g.e24, g.e45, g.e03, g.e02, g.e05, g.e23, g.e35, g.e25⟩, ⟨g.e14, g.e01, g.e15, g.e12, g.e13, g.e04, g.e45, g.e24, g.e34, g.e05, g.e02, g.e03, g.e25, g.e35, g.e23⟩, ⟨g.e15, g.e01, g.e12, g.e13, g.e14, g.e05, g.e25, g.e35, g.e45, g.e02, g.e03, g.e04, g.e23, g.e24, g.e34⟩, ⟨g.e15, g.e01, g.e13, g.e12, g.e14, g.e05, g.e35, g.e25, g.e45, g.e03, g.e02, g.e04, g.e23, g.e34, g.e24⟩, ⟨g.e15, g.e01, g.e14, g.e12, g.e13, g.e05, g.e45, g.e25, g.e35, g.e04, g.e02, g.e03, g.e24, g.e34, g.e23⟩, ⟨g.e23, g.e02, g.e12, g.e24, g.e25, g.e03, g.e13, g.e34, g.e35, g.e01, g.e04, g.e05, g.e14, g.e15, g.e45⟩, ⟨g.e23, g.e02, g.e24, g.e12, g.e25, g.e03, g.e34, g.e13, g.e35, g.e04, g.e01, g.e05, g.e14, g.e45, g.e15⟩, ⟨g.e23, g.e02, g.e25, g.e12, g.e24, g.e03, g.e35, g.e13, g.e34, g.e05, g.e01, g.e04, g.e15, g.e45, g.e14⟩, ⟨g.e24, g.e02, g.e12, g.e23, g.e25, g.e04, g.e14, g.e34, g.e45, g.e01, g.e03, g.e05, g.e13, g.e15, g.e35⟩, ⟨g.e24, g.e02, g.e23, g.e12, g.e25, g.e04, g.e34, g.e14, g.e45, g.e03, g.e01, g.e05, g.e13, g.e35, g.e15⟩, ⟨g.e24, g.e02, g.e25, g.e12, g.e23, g.e04, g.e45, g.e14, g.e34, g.e05, g.e01, g.e03, g.e15, g.e35, g.e13⟩, ⟨g.e25, g.e02, g.e12, g.e23, g.e24, g.e05, g.e15, g.e35, g.e45, g.e01, g.e03, g.e04, g.e13, g.e14, g.e34⟩, ⟨g.e25, g.e02, g.e23, g.e12, g.e24, g.e05, g.e35, g.e15, g.e45, g.e03, g.e01, g.e04, g.e13, g.e34, g.e14⟩, ⟨g.e25, g.e02, g.e24, g.e12, g.e23, g.e05, g.e45, g.e15, g.e35, g.e04, g.e01, g.e03, g.e14, g.e34, g.e13⟩, ⟨g.e34, g.e03, g.e13, g.e23, g.e35, g.e04, g.e14, g.e24, g.e45, g.e01, g.e02, g.e05, g.e12, g.e15, g.e25⟩, ⟨g.e34, g.e03, g.e23, g.e13, g.e35, g.e04, g.e24, g.e14, g.e45, g.e02, g.e01, g.e05, g.e12, g.e25, g.e15⟩, ⟨g.e34, g.e03, g.e35, g.e13, g.e23, g.e04, g.e45, g.e14, g.e24, g.e05, g.e01, g.e02, g.e15, g.e25, g.e12⟩, ⟨g.e35, g.e03, g.e13, g.e23, g.e34, g.e05, g.e15, g.e25, g.e45, g.e01, g.e02, g.e04, g.e12, g.e14, g.e24⟩, ⟨g.e35, g.e03, g.e23, g.e13, g.e34, g.e05, g.e25, g.e15, g.e45, g.e02, g.e01, g.e04, g.e12, g.e24, g.e14⟩, ⟨g.e35, g.e03, g.e34, g.e13, g.e23, g.e05, g.e45, g.e15, g.e25, g.e04, g.e01, g.e02, g.e14, g.e24, g.e12⟩, ⟨g.e45, g.e04, g.e14, g.e24, g.e34, g.e05, g.e15, g.e25, g.e35, g.e01, g.e02, g.e03, g.e12, g.e13, g.e23⟩, ⟨g.e45, g.e04, g.e24, g.e14, g.e34, g.e05, g.e25, g.e15, g.e35, g.e02, g.e01, g.e03, g.e12, g.e23, g.e13⟩, ⟨g.e45, g.e04, g.e34, g.e14, g.e24, g.e05, g.e35, g.e15, g.e25, g.e03, g.e01, g.e02, g.e13, g.e23, g.e12⟩]
def slots15List (g : Graph6) : List Graph6 := [⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩, ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e12, g.e14, g.e13, g.e15, g.e24, g.e23, g.e25, g.e34, g.e45, g.e35⟩, ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e12, g.e15, g.e13, g.e14, g.e25, g.e23, g.e24, g.e35, g.e45, g.e34⟩, ⟨g.e01, g.e03, g.e04, g.e02, g.e05, g.e13, g.e14, g.e12, g.e15, g.e34, g.e23, g.e35, g.e24, g.e45, g.e25⟩, ⟨g.e01, g.e03, g.e05, g.e02, g.e04, g.e13, g.e15, g.e12, g.e14, g.e35, g.e23, g.e34, g.e25, g.e45, g.e24⟩, ⟨g.e01, g.e04, g.e05, g.e02, g.e03, g.e14, g.e15, g.e12, g.e13, g.e45, g.e24, g.e34, g.e25, g.e35, g.e23⟩, ⟨g.e02, g.e03, g.e04, g.e01, g.e05, g.e23, g.e24, g.e12, g.e25, g.e34, g.e13, g.e35, g.e14, g.e45, g.e15⟩, ⟨g.e02, g.e03, g.e05, g.e01, g.e04, g.e23, g.e25, g.e12, g.e24, g.e35, g.e13, g.e34, g.e15, g.e45, g.e14⟩, ⟨g.e02, g.e04, g.e05, g.e01, g.e03, g.e24, g.e25, g.e12, g.e23, g.e45, g.e14, g.e34, g.e15, g.e35, g.e13⟩, ⟨g.e03, g.e04, g.e05, g.e01, g.e02, g.e34, g.e35, g.e13, g.e23, g.e45, g.e14, g.e24, g.e15, g.e25, g.e12⟩, ⟨g.e12, g.e13, g.e14, g.e01, g.e15, g.e23, g.e24, g.e02, g.e25, g.e34, g.e03, g.e35, g.e04, g.e45, g.e05⟩, ⟨g.e12, g.e13, g.e15, g.e01, g.e14, g.e23, g.e25, g.e02, g.e24, g.e35, g.e03, g.e34, g.e05, g.e45, g.e04⟩, ⟨g.e12, g.e14, g.e15, g.e01, g.e13, g.e24, g.e25, g.e02, g.e23, g.e45, g.e04, g.e34, g.e05, g.e35, g.e03⟩, ⟨g.e13, g.e14, g.e15, g.e01, g.e12, g.e34, g.e35, g.e03, g.e23, g.e45, g.e04, g.e24, g.e05, g.e25, g.e02⟩, ⟨g.e23, g.e24, g.e25, g.e02, g.e12, g.e34, g.e35, g.e03, g.e13, g.e45, g.e04, g.e14, g.e05, g.e15, g.e01⟩]

lemma map_perm45P_eq (g : Graph6) :
    (List.finRange 45).map (fun k => permGraph6P (perm45P k.1) g) = slots45List g := rfl

lemma map_perm15P_eq (g : Graph6) :
    (List.finRange 15).map (fun k => permGraph6P (perm15P k.1) g) = slots15List g := rfl

lemma sum_fin_eq_finRange {n : ℕ} (f : Fin n → ℤ) :
    ∑ k : Fin n, f k = ((List.finRange n).map f).sum := by
  have h : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext x; simp
  rw [h, List.sum_toFinset f (List.nodup_finRange n)]

lemma sum45DirectPN_val (sd : SliceData) (g : Graph6) :
    (sum45DirectPN sd g).val = ∑ k : Fin 45, (evalSlot45PN sd (permGraph6 (perm45 k) g)).val := by
  have hrew : ∀ k : Fin 45, permGraph6 (perm45 k) g = permGraph6P (perm45P k.1) g := fun k =>
    permGraph6_toEquiv _ _ g
  simp_rw [hrew]
  rw [sum_fin_eq_finRange]
  change (sum45DirectPN sd g).val =
    (((List.finRange 45).map (fun k => permGraph6P (perm45P k.1) g)).map (fun x => (evalSlot45PN sd x).val)).sum
  rw [map_perm45P_eq]
  simp only [sum45DirectPN, sum45DirectPN_c0, sum45DirectPN_c1, sum45DirectPN_c2,
    slots45List, PN.add_val, PN.zero_val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zero_add, add_zero, add_assoc]

lemma sum15DirectPN_val (sd : SliceData) (g : Graph6) :
    (sum15DirectPN sd g).val = ∑ k : Fin 15, (evalSlot15PN sd (permGraph6 (perm15 k) g)).val := by
  have hrew : ∀ k : Fin 15, permGraph6 (perm15 k) g = permGraph6P (perm15P k.1) g := fun k =>
    permGraph6_toEquiv _ _ g
  simp_rw [hrew]
  rw [sum_fin_eq_finRange]
  change (sum15DirectPN sd g).val =
    (((List.finRange 15).map (fun k => permGraph6P (perm15P k.1) g)).map (fun x => (evalSlot15PN sd x).val)).sum
  rw [map_perm15P_eq]
  simp only [sum15DirectPN, sum15DirectPN_c0,
    slots15List, PN.add_val, PN.zero_val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zero_add, add_zero, add_assoc]


/-- **Master Exact Flag-Algebra Slice Contradiction Theorem:**
If a slice `[p0K / K_CON, p1_200 / 200]` satisfies all 5 pure-`Nat` kernel checks (`checkWE2`, `checkWK2`,
`checkWR4Raw`, `checkWR4Sym`, `checkFolded`, `checkSlack38`), then NO finite triangle-free graph `G`
with edge density in `[p0K / K_CON, p1_200 / 200]` can have `39 * e(G[S]) > n^2` on every `⌊n/2⌋`-subset! -/
theorem flag6_slice_contra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 39 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (sd : SliceData)
    (hp_lo : (sd.p0K : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤ K_CON * (G.edgeSet.ncard : ℤ))
    (hp_hi : K_CON * (G.edgeSet.ncard : ℤ) ≤ (11700 * (sd.p1_200 : ℤ)) * (Fintype.card V : ℤ) ^ 2)
    (hWE2 : checkWE2 sd = true)
    (hWK2 : checkWK2 sd = true)
    (hWR4R : ∀ b : Fin 7, checkWR4RawB sd b.1 = true)
    (hWR4S : ∀ b : Fin 7, checkWR4SymB sd b.1 = true)
    (hFold : checkFolded sd = true)
    (hSlack0 : checkSlackQ sd 0 10 = true)
    (hSlack1 : checkSlackQ sd 10 10 = true)
    (hSlack2 : checkSlackQ sd 20 9 = true)
    (hSlack3 : checkSlackQ sd 29 9 = true) :
    False := by
  -- 1. Bridge each pre-expanded matrix to symAut (matFromSq sq) using half-triangle symmetry!
  let sqE2Z : List (Fin 15 → ℤ) := sd.sqE2.map fun v i => (v i.1).val
  let sqK2Z : List (Fin 10 → ℤ) := sd.sqK2.map fun v i => (v i.1).val
  let sqR4Z : Fin 7 → List (Fin 16 → ℤ) := fun b => (sd.sqR4 b.1).map fun v i => (v i.1).val
  have hWE2_le : ∀ a b : Fin 15, a.1 ≤ b.1 → (sd.wE2Sym a.1 b.1).val = symAutE2 (matFromSq sqE2Z) a b := by
    intro a b hab
    have h1 := List.all_eq_true.mp hWE2 b.1 (List.mem_range.mpr b.2)
    have h2 := List.all_eq_true.mp h1 a.1 (List.mem_range.mpr (by omega))
    rw [PN.val_eq_of_eqb h2, PN.add_val]
    exact congrArg₂ (· + ·) (matFromSqPN_val sd.sqE2 a b) (matFromSqPN_val sd.sqE2 (swapE2 a) (swapE2 b))
  have hWE2_eq : ∀ i j : Fin 15, (symAt sd.wE2Sym i.1 j.1).val = symAutE2 (matFromSq sqE2Z) i j := fun i j => by
    dsimp only [symAt]
    by_cases h : Nat.ble i.1 j.1 = true
    · simp only [h, ↓reduceIte]; exact hWE2_le i j (le_of_ble h)
    · have hf : Nat.ble i.1 j.1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hji : j.1 ≤ i.1 := by exact le_of_lt (gt_of_ble_false hf)
      rw [hWE2_le j i hji, symAutE2_symm _ (matFromSq_symm _)]
  have hWK2_le : ∀ a b : Fin 10, a.1 ≤ b.1 → (sd.wK2Sym a.1 b.1).val = symAutK2 (matFromSq sqK2Z) a b := by
    intro a b hab
    have h1 := List.all_eq_true.mp hWK2 b.1 (List.mem_range.mpr b.2)
    have h2 := List.all_eq_true.mp h1 a.1 (List.mem_range.mpr (by omega))
    rw [PN.val_eq_of_eqb h2, PN.add_val]
    exact congrArg₂ (· + ·) (matFromSqPN_val sd.sqK2 a b) (matFromSqPN_val sd.sqK2 (swapK2 a) (swapK2 b))
  have hWK2_eq : ∀ i j : Fin 10, (symAt sd.wK2Sym i.1 j.1).val = symAutK2 (matFromSq sqK2Z) i j := fun i j => by
    dsimp only [symAt]
    by_cases h : Nat.ble i.1 j.1 = true
    · simp only [h, ↓reduceIte]; exact hWK2_le i j (le_of_ble h)
    · have hf : Nat.ble i.1 j.1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hji : j.1 ≤ i.1 := by exact le_of_lt (gt_of_ble_false hf)
      rw [hWK2_le j i hji, symAutK2_symm _ (matFromSq_symm _)]
  have hWR4R_le : ∀ (b : Fin 7) (x y : Fin 16), x.1 ≤ y.1 → (sd.wR4Raw b.1 x.1 y.1).val = matFromSq (sqR4Z b) x y := by
    intro b x y hxy
    have h1 := List.all_eq_true.mp (hWR4R b) y.1 (List.mem_range.mpr y.2)
    have h2 := List.all_eq_true.mp h1 x.1 (List.mem_range.mpr (by omega))
    rw [PN.val_eq_of_eqb h2, matFromSqPN_val]
  have hWR4R_eq : ∀ (b : Fin 7) (i j : Fin 16), (symAt (sd.wR4Raw b.1) i.1 j.1).val = matFromSq (sqR4Z b) i j := fun b i j => by
    dsimp only [symAt]
    by_cases h : Nat.ble i.1 j.1 = true
    · simp only [h, ↓reduceIte]; exact hWR4R_le b i j (le_of_ble h)
    · have hf : Nat.ble i.1 j.1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hji : j.1 ≤ i.1 := by exact le_of_lt (gt_of_ble_false hf)
      rw [hWR4R_le b j i hji, matFromSq_symm]
  have hWR4S_le : ∀ (b : Fin 7) (x y : Fin 16), x.1 ≤ y.1 →
      (sd.wR4Sym b.1 x.1 y.1).val = symAutR4 b (matFromSq (sqR4Z b)) x y := by
    intro b x y hxy
    have h1 := List.all_eq_true.mp (hWR4S b) y.1 (List.mem_range.mpr y.2)
    have h2 := List.all_eq_true.mp h1 x.1 (List.mem_range.mpr (by omega))
    rw [PN.val_eq_of_eqb h2, pnSumList_val, List.map_map, List.map_map]
    dsimp only [symAutR4, autR4List]
    rw [List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun idx hidx1 hidx2 => ?_
    have hidx : idx < (autR4IdxList b.1).length := by simpa using hidx1
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
    have hqi_lt : (autR4IdxList b.1)[idx]'hidx < 24 := by
      have hb := List.all_eq_true.mp t_r4_aut_bounds b.1 (List.mem_range.mpr b.2)
      exact lt_of_blt (List.all_eq_true.mp hb _ (List.getElem_mem hidx))
    have hm_x : (permMask4 (perm4 ⟨(autR4IdxList b.1)[idx]'hidx, hqi_lt⟩) x).1 =
        permMask4P (perm4P ((autR4IdxList b.1)[idx]'hidx)) x.1 := by
      rw [permMask4_val]; dsimp only [perm4]; rw [Perm4.ofEquiv_toEquiv]
    have hm_y : (permMask4 (perm4 ⟨(autR4IdxList b.1)[idx]'hidx, hqi_lt⟩) y).1 =
        permMask4P (perm4P ((autR4IdxList b.1)[idx]'hidx)) y.1 := by
      rw [permMask4_val]; dsimp only [perm4]; rw [Perm4.ofEquiv_toEquiv]
    rw [← hm_x, ← hm_y, hWR4R_eq]
  have hWR4S_eq : ∀ (b : Fin 7) (i j : Fin 16), (symAt (sd.wR4Sym b.1) i.1 j.1).val = symAutR4 b (matFromSq (sqR4Z b)) i j := fun b i j => by
    dsimp only [symAt]
    by_cases h : Nat.ble i.1 j.1 = true
    · simp only [h, ↓reduceIte]; exact hWR4S_le b i j (le_of_ble h)
    · have hf : Nat.ble i.1 j.1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hji : j.1 ≤ i.1 := by exact le_of_lt (gt_of_ble_false hf)
      rw [hWR4S_le b j i hji, symAutR4_symm b _ (matFromSq_symm _)]
  -- 2. Define the combined raw functional `F : Graph6 → ℤ` such that:
  --    (a) `∑ v : Fin 6 → V, F (graph6Of G v) ≤ 0`
  --    (b) `sym6 F g = (evalSlackPN sd g).val` for every triangle-free `g`!
  let F : Graph6 → ℤ := fun g =>
    rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ)) (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1) g +
    rawK2F (fun i => sd.lam_k2f i.1) g +
    (sd.lam_var : ℤ) * rawEdgeVar g +
    rawE2Cut (fun i => (sd.C1 i.1).val) (fun i => (sd.Cs2 i.1).val) (fun i => sd.w_tot i.1) g -
    K_CON * rawE2 (matFromSq sqE2Z) g -
    K_CON * rawK2 (matFromSq sqK2Z) g -
    ∑ b : Fin 7, K_CON * rawR4 b (matFromSq (sqR4Z b)) g
  -- Wait: check the `|Aut|` factor!
  -- `sum_rawE2_symAut`: `2 * ∑ rawE2 W = ∑ rawE2 (symAutE2 W)`, and `sym6 (rawE2 (symAutE2 W)) = 16 * sum45 (rawE2 (symAutE2 W))`,
  -- so `720 * 2 * ∑ rawE2 W = ∑ sym6 (rawE2 (symAutE2 W)) = 16 * ∑ sum45`, hence `720 * ∑ rawE2 W = 8 * ∑ sum45`!!
  -- Likewise `sum_rawR4_symAut`: `|Aut(b)| * ∑ rawR4 b W = ∑ rawR4 b (symAutR4 b W)`,
  -- and `sym6 (rawR4 b (symAutR4 b W)) = 2 * |Aut(b)| * sum15 (evalCanonR4 b (symAutR4 b W))`,
  -- so `720 * ∑ rawR4 b W = 2 * ∑ sum15 (evalCanonR4 b (symAutR4 b W))`!!
  -- Let's check EACH piece on `V^6` directly:
  have hWin_le : ∑ v : Fin 6 → V, rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ))
      (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1) (graph6Of G v) ≤ 0 :=
    sum_rawWin_nonpos G _ _ _ _ hp_lo hp_hi
  have hK2F_le : ∑ v : Fin 6 → V, rawK2F (fun i => sd.lam_k2f i.1) (graph6Of G v) ≤ 0 :=
    sum_rawK2F_nonpos G hcf hn hmin _
  have hVar_le : (sd.lam_var : ℤ) * ∑ v : Fin 6 → V, rawEdgeVar (graph6Of G v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sum_rawEdgeVar_nonpos G hcf hn hmin)
  have hpmax_q : (G.edgeSet.ncard : ℚ) ≤ ((sd.p1_200 : ℚ) / 200) * (Fintype.card V : ℚ) ^ 2 := by
    have hq : (K_CON : ℚ) * (G.edgeSet.ncard : ℚ) ≤ (11700 * (sd.p1_200 : ℚ)) * (Fintype.card V : ℚ) ^ 2 := by
      exact_mod_cast hp_hi
    dsimp only [K_CON] at hq; push_cast at hq
    have heq : (11700 * (sd.p1_200 : ℚ)) * (Fintype.card V : ℚ) ^ 2 =
        (2340000 : ℚ) * (((sd.p1_200 : ℚ) / 200) * (Fintype.card V : ℚ) ^ 2) := by ring
    linarith
  have hE2Cut_le : ∑ v : Fin 6 → V, rawE2Cut (fun i => (sd.C1 i.1).val) (fun i => (sd.Cs2 i.1).val)
      (fun i => sd.w_tot i.1) (graph6Of G v) ≤ 0 := by
    have h0 := sum_rawE2CutSingle_nonpos G hn (al := 3 / 50) (by norm_num) hpmax_q hmin
      (127200 - 351 * (sd.p1_200 : ℤ)) (2120000 - 97500 * (sd.p1_200 : ℤ))
      (by dsimp only [K_CON]; push_cast; ring) (by dsimp only [K_CON]; push_cast; ring) (fun i => sd.w_e2_a0 i.1)
    have h1 := sum_rawE2CutSingle_nonpos G hn (al := 1 / 10) (by norm_num) hpmax_q hmin
      (132000 - 585 * (sd.p1_200 : ℤ)) (1320000 - 58500 * (sd.p1_200 : ℤ))
      (by dsimp only [K_CON]; push_cast; ring) (by dsimp only [K_CON]; push_cast; ring) (fun i => sd.w_e2_a1 i.1)
    have h2 := sum_rawE2CutSingle_nonpos G hn (al := 1 / 5) (by norm_num) hpmax_q hmin
      (144000 - 1170 * (sd.p1_200 : ℤ)) (720000 - 29250 * (sd.p1_200 : ℤ))
      (by dsimp only [K_CON]; push_cast; ring) (by dsimp only [K_CON]; push_cast; ring) (fun i => sd.w_e2_a2 i.1)
    have hsplit : ∀ g : Graph6, rawE2Cut (fun i => (sd.C1 i.1).val) (fun i => (sd.Cs2 i.1).val) (fun i => sd.w_tot i.1) g =
        rawE2CutSingle (127200 - 351 * (sd.p1_200 : ℤ)) (2120000 - 97500 * (sd.p1_200 : ℤ)) (fun i => sd.w_e2_a0 i.1) g +
        rawE2CutSingle (132000 - 585 * (sd.p1_200 : ℤ)) (1320000 - 58500 * (sd.p1_200 : ℤ)) (fun i => sd.w_e2_a1 i.1) g +
        rawE2CutSingle (144000 - 1170 * (sd.p1_200 : ℤ)) (720000 - 29250 * (sd.p1_200 : ℤ)) (fun i => sd.w_e2_a2 i.1) g := by
      intro g
      dsimp only [rawE2Cut, rawE2CutSingle]
      by_cases h01 : g.e01 = true
      · simp [h01]
      · simp only [h01, Bool.false_eq_true, ↓reduceIte]
        set fi := fE2 g.e02 g.e03 g.e12 g.e13 g.e23
        simp only [checkFolded, Bool.and_eq_true] at hFold
        have hfi := List.all_eq_true.mp hFold.1 fi.1 (List.mem_range.mpr fi.2)
        simp only [Bool.and_eq_true] at hfi
        have hc1 := PN.val_eq_of_eqb hfi.1.1
        have hcs2 := PN.val_eq_of_eqb hfi.1.2
        have hwt : (sd.w_tot fi.1 : ℤ) = (sd.w_e2_a0 fi.1 : ℤ) + (sd.w_e2_a1 fi.1 : ℤ) + (sd.w_e2_a2 fi.1 : ℤ) := by
          exact_mod_cast Nat.eq_of_beq_eq_true hfi.2
        rw [hc1, hcs2, hwt]; simp only [PN.add_val, PN.mulNat_val]; simp only [PN.val]; push_cast; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    linarith
  have hE2_ge : 0 ≤ ∑ v : Fin 6 → V, rawE2 (matFromSq sqE2Z) (graph6Of G v) := sum_rawE2_nonneg G sqE2Z
  have hK2_ge : 0 ≤ ∑ v : Fin 6 → V, rawK2 (matFromSq sqK2Z) (graph6Of G v) := sum_rawK2_nonneg G sqK2Z
  have hR4_ge : ∀ b : Fin 7, 0 ≤ ∑ v : Fin 6 → V, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v) :=
    fun b => sum_rawR4_nonneg G b (sqR4Z b)
  -- 3. Combine: `720 * ∑ F ≤ 0`!
  have h720_le : 720 * ∑ v : Fin 6 → V, F (graph6Of G v) ≤ 0 := by
    have hF_le : ∑ v : Fin 6 → V, F (graph6Of G v) ≤ 0 := by
      dsimp only [F]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hR4_sum : 0 ≤ ∑ v : Fin 6 → V, ∑ b : Fin 7, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v) := by
        rw [Finset.sum_comm]
        exact Finset.sum_nonneg fun b _ => hR4_ge b
      have hK_nn : (0 : ℤ) ≤ K_CON := by dsimp only [K_CON]; omega
      nlinarith
    linarith
  -- 4. Now prove `720 * ∑ v, F (graph6Of G v) = ∑ v, (evalSlackPN sd (graph6Of G v)).val`!
  have h720_eq : 720 * ∑ v : Fin 6 → V, F (graph6Of G v) =
      ∑ v : Fin 6 → V, (evalSlackPN sd (graph6Of G v)).val := by
    -- Compute `720 * ∑` of each piece separately using `sum_graph6Of_mul_720` + `sym6_*`!
    have hP_win : 720 * ∑ v : Fin 6 → V, rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ))
        (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1) (graph6Of G v) =
        ∑ v : Fin 6 → V, 48 * ∑ k : Fin 15, rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ))
          (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1) (permGraph6 (perm15 k) (graph6Of G v)) := by
      rw [sum_graph6Of_mul_720]
      exact Finset.sum_congr rfl fun v _ => sym6_rawWin_eq _ _ _ _ _ (isTF6_graph6Of G hcf v)
    have hP_k2f : 720 * ∑ v : Fin 6 → V, rawK2F (fun i => sd.lam_k2f i.1) (graph6Of G v) =
        ∑ v : Fin 6 → V, ∑ k : Fin 45, slotK2F (fun i => sd.lam_k2f i.1) (permGraph6 (perm45 k) (graph6Of G v)) := by
      rw [sum_graph6Of_mul_720]
      exact Finset.sum_congr rfl fun v _ => sym6_rawK2F_eq _ _ (isTF6_graph6Of G hcf v)
    have hP_var : 720 * ∑ v : Fin 6 → V, rawEdgeVar (graph6Of G v) =
        ∑ v : Fin 6 → V, ∑ k : Fin 45, slotEdgeVar (permGraph6 (perm45 k) (graph6Of G v)) := by
      rw [sum_graph6Of_mul_720]
      exact Finset.sum_congr rfl fun v _ => sym6_rawEdgeVar_eq _
    have hP_e2c : 720 * ∑ v : Fin 6 → V, rawE2Cut (fun i => (sd.C1 i.1).val) (fun i => (sd.Cs2 i.1).val)
        (fun i => sd.w_tot i.1) (graph6Of G v) =
        ∑ v : Fin 6 → V, ∑ k : Fin 45, slotE2Cut (fun i => (sd.C1 i.1).val) (fun i => (sd.Cs2 i.1).val)
          (fun i => sd.w_tot i.1) (permGraph6 (perm45 k) (graph6Of G v)) := by
      rw [sum_graph6Of_mul_720]
      exact Finset.sum_congr rfl fun v _ => sym6_rawE2Cut_eq _ _ _ _ (isTF6_graph6Of G hcf v)
    have hP_e2 : 720 * ∑ v : Fin 6 → V, rawE2 (matFromSq sqE2Z) (graph6Of G v) =
        ∑ v : Fin 6 → V, 8 * ∑ k : Fin 45, rawE2 (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val)
          (permGraph6 (perm45 k) (graph6Of G v)) := by
      have h2 : 2 * (720 * ∑ v : Fin 6 → V, rawE2 (matFromSq sqE2Z) (graph6Of G v)) =
          2 * (∑ v : Fin 6 → V, 8 * ∑ k : Fin 45, rawE2 (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val)
            (permGraph6 (perm45 k) (graph6Of G v))) := by
        calc 2 * (720 * ∑ v : Fin 6 → V, rawE2 (matFromSq sqE2Z) (graph6Of G v))
            = 720 * (2 * ∑ v : Fin 6 → V, rawE2 (matFromSq sqE2Z) (graph6Of G v)) := by ring
          _ = 720 * ∑ v : Fin 6 → V, rawE2 (symAutE2 (matFromSq sqE2Z)) (graph6Of G v) := by
              rw [sum_rawE2_symAut G hcf]
          _ = ∑ v : Fin 6 → V, sym6 (rawE2 (symAutE2 (matFromSq sqE2Z))) (graph6Of G v) :=
              sum_graph6Of_mul_720 G _
          _ = ∑ v : Fin 6 → V, 16 * ∑ k : Fin 45, rawE2 (symAutE2 (matFromSq sqE2Z)) (permGraph6 (perm45 k) (graph6Of G v)) :=
              Finset.sum_congr rfl fun v _ => sym6_rawE2_eq_16 _ (symAutE2_symm _ (matFromSq_symm _))
                (symAutE2_aut _) _ (isTF6_graph6Of G hcf v)
          _ = 2 * ∑ v : Fin 6 → V, 8 * ∑ k : Fin 45, rawE2 (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val)
                (permGraph6 (perm45 k) (graph6Of G v)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              have heq : (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val) = symAutE2 (matFromSq sqE2Z) := by
                funext i j; exact hWE2_eq i j
              rw [heq]; ring
      linarith
    have hP_k2 : 720 * ∑ v : Fin 6 → V, rawK2 (matFromSq sqK2Z) (graph6Of G v) =
        ∑ v : Fin 6 → V, 8 * ∑ k : Fin 45, rawK2 (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val)
          (permGraph6 (perm45 k) (graph6Of G v)) := by
      have h2 : 2 * (720 * ∑ v : Fin 6 → V, rawK2 (matFromSq sqK2Z) (graph6Of G v)) =
          2 * (∑ v : Fin 6 → V, 8 * ∑ k : Fin 45, rawK2 (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val)
            (permGraph6 (perm45 k) (graph6Of G v))) := by
        calc 2 * (720 * ∑ v : Fin 6 → V, rawK2 (matFromSq sqK2Z) (graph6Of G v))
            = 720 * (2 * ∑ v : Fin 6 → V, rawK2 (matFromSq sqK2Z) (graph6Of G v)) := by ring
          _ = 720 * ∑ v : Fin 6 → V, rawK2 (symAutK2 (matFromSq sqK2Z)) (graph6Of G v) := by
              rw [sum_rawK2_symAut G hcf]
          _ = ∑ v : Fin 6 → V, sym6 (rawK2 (symAutK2 (matFromSq sqK2Z))) (graph6Of G v) :=
              sum_graph6Of_mul_720 G _
          _ = ∑ v : Fin 6 → V, 16 * ∑ k : Fin 45, rawK2 (symAutK2 (matFromSq sqK2Z)) (permGraph6 (perm45 k) (graph6Of G v)) :=
              Finset.sum_congr rfl fun v _ => sym6_rawK2_eq_16 _ (symAutK2_symm _ (matFromSq_symm _))
                (symAutK2_aut _) _ (isTF6_graph6Of G hcf v)
          _ = 2 * ∑ v : Fin 6 → V, 8 * ∑ k : Fin 45, rawK2 (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val)
                (permGraph6 (perm45 k) (graph6Of G v)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              have heq : (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val) = symAutK2 (matFromSq sqK2Z) := by
                funext i j; exact hWK2_eq i j
              rw [heq]; ring
      linarith
    have hP_r4 : ∀ b : Fin 7, 720 * ∑ v : Fin 6 → V, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v) =
        ∑ v : Fin 6 → V, 2 * ∑ k : Fin 15, evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val)
          (permGraph6 (perm15 k) (graph6Of G v)) := by
      intro b
      have hlen_pos : (0 : ℤ) < ((autR4List b).length : ℤ) := by
        have h1 : (1 : Equiv.Perm (Fin 4)) ∈ autR4List b :=
          ((permRoot4_target_iff b b 1).mp (permRoot4_one _)).2
        have hne : (autR4List b).length ≠ 0 := List.length_pos_of_mem h1 |>.ne'
        omega
      have hmul : ((autR4List b).length : ℤ) * (720 * ∑ v : Fin 6 → V, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v)) =
          ((autR4List b).length : ℤ) * (∑ v : Fin 6 → V, 2 * ∑ k : Fin 15,
            evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) (graph6Of G v))) := by
        calc ((autR4List b).length : ℤ) * (720 * ∑ v : Fin 6 → V, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v))
            = 720 * (((autR4List b).length : ℤ) * ∑ v : Fin 6 → V, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v)) := by ring
          _ = 720 * ∑ v : Fin 6 → V, rawR4 b (symAutR4 b (matFromSq (sqR4Z b))) (graph6Of G v) := by
              rw [sum_rawR4_symAut G b]
          _ = ∑ v : Fin 6 → V, sym6 (rawR4 b (symAutR4 b (matFromSq (sqR4Z b)))) (graph6Of G v) :=
              sum_graph6Of_mul_720 G _
          _ = ∑ v : Fin 6 → V, 2 * ((autR4List b).length : ℤ) * ∑ k : Fin 15,
                evalCanonR4 b (symAutR4 b (matFromSq (sqR4Z b))) (permGraph6 (perm15 k) (graph6Of G v)) :=
              Finset.sum_congr rfl fun v _ => sym6_rawR4_eq b _ (symAutR4_symm b _ (matFromSq_symm _))
                (fun π hπ => symAutR4_aut b _ π hπ) _ (isTF6_graph6Of G hcf v)
          _ = ((autR4List b).length : ℤ) * ∑ v : Fin 6 → V, 2 * ∑ k : Fin 15,
                evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) (graph6Of G v)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              have heq : (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) = symAutR4 b (matFromSq (sqR4Z b)) := by
                funext i j; exact hWR4S_eq b i j
              rw [heq]; ring
      exact mul_left_cancel₀ (ne_of_gt hlen_pos) hmul
    -- Expand `720 * ∑ v, F (graph6Of G v)` and match term-by-term with `evalSlackPN`!
    dsimp only [F]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      mul_sub, mul_add]
    rw [show 720 * ((sd.lam_var : ℤ) * ∑ v : Fin 6 → V, rawEdgeVar (graph6Of G v)) =
          (sd.lam_var : ℤ) * (720 * ∑ v : Fin 6 → V, rawEdgeVar (graph6Of G v)) by ring,
        show 720 * (K_CON * ∑ v : Fin 6 → V, rawE2 (matFromSq sqE2Z) (graph6Of G v)) =
          K_CON * (720 * ∑ v : Fin 6 → V, rawE2 (matFromSq sqE2Z) (graph6Of G v)) by ring,
        show 720 * (K_CON * ∑ v : Fin 6 → V, rawK2 (matFromSq sqK2Z) (graph6Of G v)) =
          K_CON * (720 * ∑ v : Fin 6 → V, rawK2 (matFromSq sqK2Z) (graph6Of G v)) by ring]
    rw [hP_win, hP_k2f, hP_var, hP_e2c, hP_e2, hP_k2]
    have hP_r4_tot : 720 * (K_CON * ∑ v : Fin 6 → V, ∑ b : Fin 7, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v)) =
        ∑ v : Fin 6 → V, 2 * K_CON * ∑ k : Fin 15, ∑ b : Fin 7,
          evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) (graph6Of G v)) := by
      rw [show 720 * (K_CON * ∑ v : Fin 6 → V, ∑ b : Fin 7, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v)) =
            K_CON * (720 * ∑ v : Fin 6 → V, ∑ b : Fin 7, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v)) by ring]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∀ b : Fin 7, K_CON * (720 * ∑ v : Fin 6 → V, rawR4 b (matFromSq (sqR4Z b)) (graph6Of G v)) =
          ∑ v : Fin 6 → V, 2 * K_CON * ∑ k : Fin 15,
            evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) (graph6Of G v)) := by
        intro b
        rw [hP_r4 b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hP_r4_tot]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have htfv := isTF6_graph6Of G hcf v
    dsimp only [evalSlackPN]
    rw [PN.add_val, sum45DirectPN_val, sum15DirectPN_val]
    have h45 : ∑ k : Fin 45, (evalSlot45PN sd (permGraph6 (perm45 k) (graph6Of G v))).val =
        (∑ k : Fin 45, slotK2F (fun i => sd.lam_k2f i.1) (permGraph6 (perm45 k) (graph6Of G v))) +
        (∑ k : Fin 45, (sd.lam_var : ℤ) * slotEdgeVar (permGraph6 (perm45 k) (graph6Of G v))) +
        (∑ k : Fin 45, slotE2Cut (fun i => (sd.C1 i.1).val) (fun i => (sd.Cs2 i.1).val) (fun i => sd.w_tot i.1)
          (permGraph6 (perm45 k) (graph6Of G v))) -
        (∑ k : Fin 45, 8 * K_CON * rawE2 (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val) (permGraph6 (perm45 k) (graph6Of G v))) -
        (∑ k : Fin 45, 8 * K_CON * rawK2 (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val) (permGraph6 (perm45 k) (graph6Of G v))) := by
      simp_rw [evalSlot45PN_val, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h15 : ∑ k : Fin 15, (evalSlot15PN sd (permGraph6 (perm15 k) (graph6Of G v))).val =
        (∑ k : Fin 15, 48 * rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ))
          (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1) (permGraph6 (perm15 k) (graph6Of G v))) -
        (∑ k : Fin 15, 2 * K_CON * ∑ b : Fin 7,
          evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) (graph6Of G v))) := by
      have hstep15 : ∀ k : Fin 15, (evalSlot15PN sd (permGraph6 (perm15 k) (graph6Of G v))).val =
          48 * rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ))
            (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1) (permGraph6 (perm15 k) (graph6Of G v)) -
          2 * K_CON * ∑ b : Fin 7, evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val)
            (permGraph6 (perm15 k) (graph6Of G v)) := fun k =>
        evalSlot15PN_val sd hFold _ (isTF6_permGraph6 _ _ htfv)
      simp_rw [hstep15, Finset.sum_sub_distrib]
    rw [h45, h15]
    simp_rw [← Finset.mul_sum]
    ring
  -- 5. Finally, EVERY term `(evalSlackPN sd (graph6Of G v)).val` is STRICTLY POSITIVE because `evalSlackPN` is `S_6`-invariant and positive on all 38 canonical graphs!
  have hslack_inv : ∀ (g : Graph6), isTF6 g = true → ∀ (τ : Equiv.Perm (Fin 6)),
      (evalSlackPN sd (permGraph6 τ g)).val = (evalSlackPN sd g).val := by
    intro g htf τ
    -- Write `(evalSlackPN sd g).val` as a linear combination of `sym6` functionals!
    have heq_sym : ∀ (x : Graph6), isTF6 x = true →
        (evalSlackPN sd x).val =
          sym6 (rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ)) (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1)) x +
          sym6 (rawK2F (fun i => sd.lam_k2f i.1)) x +
          (sd.lam_var : ℤ) * sym6 rawEdgeVar x +
          sym6 (rawE2Cut (fun i => (sd.C1 i.1).val) (fun i => (sd.Cs2 i.1).val) (fun i => sd.w_tot i.1)) x -
          (K_CON / 2) * sym6 (rawE2 (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val)) x -
          (K_CON / 2) * sym6 (rawK2 (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val)) x -
          ∑ b : Fin 7, K_CON * (2 * ∑ k : Fin 15,
            evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) x)) := by
      intro x htfx
      have he2_eq : (fun i j : Fin 15 => (symAt sd.wE2Sym i.1 j.1).val) = symAutE2 (matFromSq sqE2Z) := by
        funext i j; exact hWE2_eq i j
      have hk2_eq : (fun i j : Fin 10 => (symAt sd.wK2Sym i.1 j.1).val) = symAutK2 (matFromSq sqK2Z) := by
        funext i j; exact hWK2_eq i j
      rw [sym6_rawWin_eq _ _ _ _ x htfx, sym6_rawK2F_eq _ x htfx, sym6_rawEdgeVar_eq x,
          sym6_rawE2Cut_eq _ _ _ x htfx, he2_eq,
          sym6_rawE2_eq_16 _ (symAutE2_symm _ (matFromSq_symm _)) (symAutE2_aut _) x htfx,
          hk2_eq,
          sym6_rawK2_eq_16 _ (symAutK2_symm _ (matFromSq_symm _)) (symAutK2_aut _) x htfx,
          ← he2_eq, ← hk2_eq]
      dsimp only [evalSlackPN]
      rw [PN.add_val, sum45DirectPN_val, sum15DirectPN_val]
      simp_rw [evalSlot45PN_val]
      have h15x : ∀ k : Fin 15, (evalSlot15PN sd (permGraph6 (perm15 k) x)).val =
          48 * rawWin (sd.p0K : ℤ) (11700 * (sd.p1_200 : ℤ)) (fun i => sd.lam_le i.1) (fun i => sd.lam_ge i.1)
            (permGraph6 (perm15 k) x) -
          2 * K_CON * ∑ b : Fin 7, evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val)
            (permGraph6 (perm15 k) x) := fun k => evalSlot15PN_val sd hFold _ (isTF6_permGraph6 _ _ htfx)
      simp_rw [h15x, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap_r4 : ∑ b : Fin 7, ∑ k : Fin 15, evalCanonR4 b
          (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) x) =
          ∑ k : Fin 15, ∑ b : Fin 7, evalCanonR4 b
            (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) x) :=
        Finset.sum_comm
      rw [← hswap_r4]; dsimp only [K_CON]; ring
    have hr4_inv : ∀ b : Fin 7,
        2 * ∑ k : Fin 15, evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) (permGraph6 τ g)) =
        2 * ∑ k : Fin 15, evalCanonR4 b (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) (permGraph6 (perm15 k) g) := by
      intro b
      have hlen_pos : (0 : ℤ) < ((autR4List b).length : ℤ) := by
        have h1 : (1 : Equiv.Perm (Fin 4)) ∈ autR4List b :=
          ((permRoot4_target_iff b b 1).mp (permRoot4_one _)).2
        have hne : (autR4List b).length ≠ 0 := (List.length_pos_of_mem h1).ne'
        omega
      have heq_b : (fun i j : Fin 16 => (symAt (sd.wR4Sym b.1) i.1 j.1).val) = symAutR4 b (matFromSq (sqR4Z b)) := by
        funext i j; exact hWR4S_eq b i j
      have h1 := sym6_rawR4_eq b (symAutR4 b (matFromSq (sqR4Z b)))
        (symAutR4_symm b _ (matFromSq_symm _)) (fun π hπ => symAutR4_aut b _ π hπ) (permGraph6 τ g) (isTF6_permGraph6 τ g htf)
      have h2 := sym6_rawR4_eq b (symAutR4 b (matFromSq (sqR4Z b)))
        (symAutR4_symm b _ (matFromSq_symm _)) (fun π hπ => symAutR4_aut b _ π hπ) g htf
      rw [sym6_permGraph6] at h1
      have hmul : ((autR4List b).length : ℤ) * (2 * ∑ k : Fin 15, evalCanonR4 b (symAutR4 b (matFromSq (sqR4Z b))) (permGraph6 (perm15 k) (permGraph6 τ g))) =
          ((autR4List b).length : ℤ) * (2 * ∑ k : Fin 15, evalCanonR4 b (symAutR4 b (matFromSq (sqR4Z b))) (permGraph6 (perm15 k) g)) := by
        linarith
      rw [heq_b]
      exact mul_left_cancel₀ (ne_of_gt hlen_pos) hmul
    rw [heq_sym (permGraph6 τ g) (isTF6_permGraph6 τ g htf), heq_sym g htf]
    simp_rw [sym6_permGraph6, hr4_inv]
  have hpos_all : ∀ v : Fin 6 → V, 0 < (evalSlackPN sd (graph6Of G v)).val := by
    intro v
    have htfv := isTF6_graph6Of G hcf v
    obtain ⟨σ, idx, hcan⟩ := exists_canon6 (graph6Of G v) htfv
    rw [← hslack_inv (graph6Of G v) htfv σ, hcan]
    by_cases h0 : idx.1 < 10
    · have hok := List.all_eq_true.mp hSlack0 idx.1 (List.mem_range.mpr h0)
      have heq : 0 + idx.1 = idx.1 := Nat.zero_add _
      rw [heq] at hok; exact PN.val_pos_of_lt (lt_of_blt hok)
    · by_cases h1 : idx.1 < 20
      · have hok := List.all_eq_true.mp hSlack1 (idx.1 - 10) (List.mem_range.mpr (by omega))
        have heq : 10 + (idx.1 - 10) = idx.1 := by omega
        rw [heq] at hok; exact PN.val_pos_of_lt (lt_of_blt hok)
      · by_cases h2 : idx.1 < 29
        · have hok := List.all_eq_true.mp hSlack2 (idx.1 - 20) (List.mem_range.mpr (by omega))
          have heq : 20 + (idx.1 - 20) = idx.1 := by omega
          rw [heq] at hok; exact PN.val_pos_of_lt (lt_of_blt hok)
        · have hok := List.all_eq_true.mp hSlack3 (idx.1 - 29) (List.mem_range.mpr (by omega))
          have heq : 29 + (idx.1 - 29) = idx.1 := by omega
          rw [heq] at hok; exact PN.val_pos_of_lt (lt_of_blt hok)
  have hne : (Finset.univ : Finset (Fin 6 → V)).Nonempty := by
    have : Nonempty V := Fintype.card_pos_iff.mp hn
    exact Finset.univ_nonempty
  have hpos_sum : 0 < ∑ v : Fin 6 → V, (evalSlackPN sd (graph6Of G v)).val :=
    Finset.sum_pos (fun v _ => hpos_all v) hne
  linarith

end

end Erdos128Flag6

