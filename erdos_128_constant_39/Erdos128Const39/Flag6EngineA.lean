module

public import Erdos128Const39.Erdos128Base
public import Erdos128Const39.Flag6Defs
public import Erdos128Const39.Flag6GraphLemmas
public import Erdos128Const39.Flag6CertEngineInit

@[expose] public section

namespace Erdos128Flag6

open Erdos128

noncomputable section

/-- Global exact integer denominator `K_CON = 39 * 60000 = 2340000`. -/
def K_CON : ℤ := 2340000

lemma fin6_vals : (0 : Fin 6).1 = 0 ∧ (1 : Fin 6).1 = 1 ∧ (2 : Fin 6).1 = 2 ∧
    (3 : Fin 6).1 = 3 ∧ (4 : Fin 6).1 = 4 ∧ (5 : Fin 6).1 = 5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma sum_fin16 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ h : Fin 16, f h = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [Fin.sum_univ_def]
  have hfr : (List.finRange 16) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

/-- Extract the 15-Boolean `Graph6` induced by a 6-tuple `v : Fin 6 → V` in `G`. -/
def graph6Of {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 6 → V) : Graph6 :=
  ⟨decide (G.Adj (v 0) (v 1)), decide (G.Adj (v 0) (v 2)), decide (G.Adj (v 0) (v 3)),
   decide (G.Adj (v 0) (v 4)), decide (G.Adj (v 0) (v 5)),
   decide (G.Adj (v 1) (v 2)), decide (G.Adj (v 1) (v 3)), decide (G.Adj (v 1) (v 4)),
   decide (G.Adj (v 1) (v 5)),
   decide (G.Adj (v 2) (v 3)), decide (G.Adj (v 2) (v 4)), decide (G.Adj (v 2) (v 5)),
   decide (G.Adj (v 3) (v 4)), decide (G.Adj (v 3) (v 5)),
   decide (G.Adj (v 4) (v 5))⟩

lemma adj6_graph6Of {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : Fin 6 → V) (i j : Fin 6) :
    adj6 (graph6Of G v) i j = decide (G.Adj (v i) (v j)) := by
  have hsym : ∀ a b : V, decide (G.Adj a b) = decide (G.Adj b a) := fun a b => by
    by_cases h : G.Adj a b
    · simp [h, h.symm]
    · have h' : ¬ G.Adj b a := fun hb => h hb.symm
      simp [h, h']
  have hirr : ∀ a : V, decide (G.Adj a a) = false := fun a => by simp
  fin_cases i <;> fin_cases j <;> first | rfl | exact hsym _ _ | exact (hirr _).symm

lemma graph6Of_comp {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : Fin 6 → V) (σ : Equiv.Perm (Fin 6)) :
    graph6Of G (v ∘ σ) = permGraph6 σ (graph6Of G v) := by
  apply Graph6.ext <;> exact (adj6_graph6Of G v _ _).symm

lemma isTF6_graph6Of {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : Fin 6 → V) :
    isTF6 (graph6Of G v) = true := by
  rw [isTF6_iff]
  intro i j k ⟨h1, h2, h3⟩
  rw [adj6_graph6Of, decide_eq_true_eq] at h1 h2 h3
  exact false_of_triangle_of_cliqueFree_three hcf h1 h2 h3

/-- `S_6` symmetrization of a `Graph6 → ℤ` functional. -/
def sym6 (f : Graph6 → ℤ) (g : Graph6) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 6), f (permGraph6 σ g)

lemma sym6_permGraph6 (f : Graph6 → ℤ) (τ : Equiv.Perm (Fin 6)) (g : Graph6) :
    sym6 f (permGraph6 τ g) = sym6 f g := by
  dsimp only [sym6]
  have hrew : ∀ σ : Equiv.Perm (Fin 6), f (permGraph6 σ (permGraph6 τ g)) = f (permGraph6 (τ * σ) g) :=
    fun σ => by rw [permGraph6_mul]
  simp_rw [hrew]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

lemma sum_graph6Of_mul_720 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Graph6 → ℤ) :
    720 * ∑ v : Fin 6 → V, f (graph6Of G v) = ∑ v : Fin 6 → V, sym6 f (graph6Of G v) := by
  dsimp only [sym6]
  rw [Finset.sum_comm]
  have hconst : ∀ σ : Equiv.Perm (Fin 6),
      ∑ v : Fin 6 → V, f (permGraph6 σ (graph6Of G v)) = ∑ v : Fin 6 → V, f (graph6Of G v) := by
    intro σ
    have hcomp : ∀ v : Fin 6 → V, f (permGraph6 σ (graph6Of G v)) = f (graph6Of G (v ∘ σ)) :=
      fun v => by rw [graph6Of_comp]
    simp_rw [hcomp]
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V))
      (fun v => f (graph6Of G (v ∘ σ))) (fun v => f (graph6Of G v)) (fun _ => rfl)
  simp_rw [hconst]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Equiv.Perm (Fin 6)) : ℤ) = 720 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [hcard]

/-! ### Exact Flag Index Functions (`E2`, `K2`, and uniform `Fin 16` for all 7 `r = 4` types) -/

def fE2 (b0 b1 b2 b3 b4 : Bool) : Fin 15 :=
  ⟨fE2N b0 b1 b2 b3 b4, by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

def swapE2 (i : Fin 15) : Fin 15 :=
  ⟨swapE2N i.1, by fin_cases i <;> decide⟩

def fK2 (b0 b1 b2 b3 b4 : Bool) : Fin 10 :=
  ⟨fK2N b0 b1 b2 b3 b4, by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

def swapK2 (i : Fin 10) : Fin 10 :=
  ⟨swapK2N i.1, by fin_cases i <;> decide⟩

lemma fE2_swapXY (b0 b1 b2 b3 b4 : Bool) : fE2 b1 b0 b3 b2 b4 = fE2 b0 b1 b2 b3 b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

lemma fE2_swapR01 (b0 b1 b2 b3 b4 : Bool)
    (htf : ((!(b0 && b1 && b4)) && (!(b2 && b3 && b4))) = true) :
    fE2 b2 b3 b0 b1 b4 = swapE2 (fE2 b0 b1 b2 b3 b4) := by
  revert htf; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

lemma fK2_swapXY (b0 b1 b2 b3 b4 : Bool) : fK2 b1 b0 b3 b2 b4 = fK2 b0 b1 b2 b3 b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

lemma fK2_swapR01 (b0 b1 b2 b3 b4 : Bool)
    (htf : ((!(b0 && b2)) && (!(b1 && b3)) && (!(b0 && b1 && b4)) && (!(b2 && b3 && b4))) = true) :
    fK2 b2 b3 b0 b1 b4 = swapK2 (fK2 b0 b1 b2 b3 b4) := by
  revert htf; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

lemma swapE2_swapE2 (i : Fin 15) : swapE2 (swapE2 i) = i := by fin_cases i <;> rfl
lemma swapK2_swapK2 (i : Fin 10) : swapK2 (swapK2 i) = i := by fin_cases i <;> rfl

def mask4 (a0 a1 a2 a3 : Bool) : Fin 16 :=
  ⟨mask4N a0 a1 a2 a3, by cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide⟩

def permMask4 (π : Equiv.Perm (Fin 4)) (m : Fin 16) : Fin 16 :=
  mask4 (bit m.1 (π 0).1) (bit m.1 (π 1).1) (bit m.1 (π 2).1) (bit m.1 (π 3).1)

lemma bit4_eq_bit (m : Nat) (k : Fin 4) : bit4 m k.1 = bit m k.1 := by
  rcases k with ⟨k, hk⟩; dsimp only; interval_cases k <;> simp [bit4, bit]

lemma permMask4_val (π : Equiv.Perm (Fin 4)) (m : Fin 16) :
    (permMask4 π m).1 = permMask4P (Perm4.ofEquiv π) m.1 := by
  dsimp only [permMask4, mask4, permMask4P, Perm4.ofEquiv]
  rw [bit4_eq_bit m.1 (π 0), bit4_eq_bit m.1 (π 1), bit4_eq_bit m.1 (π 2), bit4_eq_bit m.1 (π 3)]

lemma mask4_perm (π : Equiv.Perm (Fin 4)) (f : Fin 4 → Bool) :
    mask4 (f (π 0)) (f (π 1)) (f (π 2)) (f (π 3)) = permMask4 π (mask4 (f 0) (f 1) (f 2) (f 3)) := by
  have hb : ∀ (a0 a1 a2 a3 : Bool) (i : Fin 4),
      bit (mask4N a0 a1 a2 a3) i.1 =
        (match i.1 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) := by
    intro a0 a1 a2 a3 i
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> fin_cases i <;> decide
  have hf : ∀ j : Fin 4, f (π j) = bit (mask4N (f 0) (f 1) (f 2) (f 3)) (π j).1 := fun j => by
    have h1 := hb (f 0) (f 1) (f 2) (f 3) (π j)
    generalize π j = u at h1 ⊢
    fin_cases u <;> simpa using h1.symm
  dsimp only [permMask4, mask4]
  rw [hf 0, hf 1, hf 2, hf 3]

lemma mask4_bits (m : Fin 16) :
    mask4 (bit m.1 0) (bit m.1 1) (bit m.1 2) (bit m.1 3) = m := by
  fin_cases m <;> decide

lemma permMask4_mul (π τ : Equiv.Perm (Fin 4)) (m : Fin 16) :
    permMask4 (π * τ) m = permMask4 τ (permMask4 π m) := by
  let f : Fin 4 → Bool := fun i => bit m.1 i.1
  have hm : mask4 (f 0) (f 1) (f 2) (f 3) = m := mask4_bits m
  conv_lhs => rw [← hm, ← mask4_perm]
  conv_rhs => rw [← hm, ← mask4_perm]
  rw [← mask4_perm τ (fun i => f (π i))]
  rfl

/-! ### Pure-`Nat` Signed-Pair (`PN`) Arithmetic for Zero-`Int` Kernel Evaluation -/

def PN.val (a : PN) : ℤ := (a.pos : ℤ) - (a.neg : ℤ)

lemma PN.zero_val : PN.zero.val = 0 := rfl
lemma PN.ofNat_val (n : Nat) : (PN.ofNat n).val = (n : ℤ) := by simp [PN.ofNat, PN.val]
lemma PN.ofNegNat_val (n : Nat) : (PN.ofNegNat n).val = -(n : ℤ) := by simp [PN.ofNegNat, PN.val]
lemma PN.add_val (a b : PN) : (a.add b).val = a.val + b.val := by simp [PN.add, PN.val]; ring
lemma PN.sub_val (a b : PN) : (a.sub b).val = a.val - b.val := by simp [PN.sub, PN.val]; ring
lemma PN.negate_val (a : PN) : a.negate.val = -a.val := by simp [PN.negate, PN.val]
lemma PN.mulNat_val (k : Nat) (a : PN) : (a.mulNat k).val = (k : ℤ) * a.val := by simp [PN.mulNat, PN.val]; ring
lemma PN.mul_val (a b : PN) : (a.mul b).val = a.val * b.val := by simp [PN.mul, PN.val]; ring
lemma PN.val_eq_of_eqb {a b : PN} (h : a.eqb b = true) : a.val = b.val := by
  simp only [PN.eqb, Nat.beq_eq] at h
  have hq : (a.pos : ℤ) + (b.neg : ℤ) = (b.pos : ℤ) + (a.neg : ℤ) := by exact_mod_cast h
  simp only [PN.val]; linarith

lemma PN.val_pos_of_lt {a : PN} (h : a.neg < a.pos) : 0 < a.val := by
  have hq : (a.neg : ℤ) < (a.pos : ℤ) := by exact_mod_cast h
  simp only [PN.val]; linarith

lemma pnSumList_val (l : List PN) : (pnSumList l).val = (l.map PN.val).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [pnSumList, PN.add_val, ih, List.map_cons, List.sum_cons]

/-! ### Sum-of-Squares Non-Negativity Lemmas on `V^6` (All 9 PSD Blocks) -/

def matFromSq {d : ℕ} (sq : List (Fin d → ℤ)) (i j : Fin d) : ℤ :=
  (sq.map fun v => v i * v j).sum

lemma matFromSq_symm {d : ℕ} (sq : List (Fin d → ℤ)) (i j : Fin d) :
    matFromSq sq i j = matFromSq sq j i := by
  dsimp only [matFromSq]
  congr 1
  exact List.map_congr_left fun v _ => mul_comm _ _

def rawE2 (W : Fin 15 → Fin 15 → ℤ) (g : Graph6) : ℤ :=
  if g.e01 then 0 else
    W (fE2 g.e02 g.e03 g.e12 g.e13 g.e23) (fE2 g.e04 g.e05 g.e14 g.e15 g.e45)

def rawK2 (W : Fin 10 → Fin 10 → ℤ) (g : Graph6) : ℤ :=
  if g.e01 then
    W (fK2 g.e02 g.e03 g.e12 g.e13 g.e23) (fK2 g.e04 g.e05 g.e14 g.e15 g.e45)
  else 0

def rawR4 (b : Fin 7) (W : Fin 16 → Fin 16 → ℤ) (g : Graph6) : ℤ :=
  if root4Of g = root4Target b then
    W (mask4 g.e04 g.e14 g.e24 g.e34) (mask4 g.e05 g.e15 g.e25 g.e35)
  else 0

def equivFin6R2 (V : Type*) : ((V × V) × (V × V) × (V × V)) ≃ (Fin 6 → V) where
  toFun x i := match i.1 with
    | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1.1 | 3 => x.2.1.2 | 4 => x.2.2.1 | _ => x.2.2.2
  invFun v := ((v 0, v 1), (v 2, v 3), (v 4, v 5))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv v := by funext i; fin_cases i <;> rfl

lemma equivFin6R2_apply {V : Type*} (r w : V × V) (x y : V) :
    equivFin6R2 V (r, w, x, y) 0 = r.1 ∧ equivFin6R2 V (r, w, x, y) 1 = r.2 ∧
    equivFin6R2 V (r, w, x, y) 2 = w.1 ∧ equivFin6R2 V (r, w, x, y) 3 = w.2 ∧
    equivFin6R2 V (r, w, x, y) 4 = x ∧ equivFin6R2 V (r, w, x, y) 5 = y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def equivFin6R4 (V : Type*) : ((V × V × V × V) × V × V) ≃ (Fin 6 → V) where
  toFun x i := match i.1 with
    | 0 => x.1.1 | 1 => x.1.2.1 | 2 => x.1.2.2.1 | 3 => x.1.2.2.2 | 4 => x.2.1 | _ => x.2.2
  invFun v := ((v 0, v 1, v 2, v 3), v 4, v 5)
  left_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ => rfl
  right_inv v := by funext i; fin_cases i <;> rfl

lemma equivFin6R4_apply {V : Type*} (r : V × V × V × V) (x y : V) :
    equivFin6R4 V (r, x, y) 0 = r.1 ∧ equivFin6R4 V (r, x, y) 1 = r.2.1 ∧
    equivFin6R4 V (r, x, y) 2 = r.2.2.1 ∧ equivFin6R4 V (r, x, y) 3 = r.2.2.2 ∧
    equivFin6R4 V (r, x, y) 4 = x ∧ equivFin6R4 V (r, x, y) 5 = y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma fin16_vals :
    (0 : Fin 16).1 = 0 ∧ (1 : Fin 16).1 = 1 ∧ (2 : Fin 16).1 = 2 ∧ (3 : Fin 16).1 = 3 ∧
    (4 : Fin 16).1 = 4 ∧ (5 : Fin 16).1 = 5 ∧ (6 : Fin 16).1 = 6 ∧ (7 : Fin 16).1 = 7 ∧
    (8 : Fin 16).1 = 8 ∧ (9 : Fin 16).1 = 9 ∧ (10 : Fin 16).1 = 10 ∧ (11 : Fin 16).1 = 11 ∧
    (12 : Fin 16).1 = 12 ∧ (13 : Fin 16).1 = 13 ∧ (14 : Fin 16).1 = 14 ∧ (15 : Fin 16).1 = 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma sum_list_map_mul_nonneg {α : Type*} [Fintype α] {d : ℕ} (sq : List (Fin d → ℤ))
    (fl : α → Fin d) :
    0 ≤ ∑ x : α, ∑ y : α, matFromSq sq (fl x) (fl y) := by
  induction sq with
  | nil => simp [matFromSq]
  | cons u us ih =>
    have hstep : ∀ x y : α, matFromSq (u :: us) (fl x) (fl y) =
        u (fl x) * u (fl y) + matFromSq us (fl x) (fl y) := fun _ _ => rfl
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsq : ∑ x : α, ∑ y : α, u (fl x) * u (fl y) = (∑ x : α, u (fl x)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hsq]
    exact add_nonneg (sq_nonneg _) ih

lemma sum_rawE2_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (sq : List (Fin 15 → ℤ)) :
    0 ≤ ∑ v : Fin 6 → V, rawE2 (matFromSq sq) (graph6Of G v) := by
  rw [← Fintype.sum_equiv (equivFin6R2 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases h : decide (G.Adj r.1 r.2) = true
  · simp [rawE2, graph6Of, equivFin6R2, h]
  · have hf : decide (G.Adj r.1 r.2) = false := Bool.eq_false_iff.mpr h
    simpa [rawE2, graph6Of, equivFin6R2, hf] using
      sum_list_map_mul_nonneg sq (fun p : V × V =>
        fE2 (decide (G.Adj r.1 p.1)) (decide (G.Adj r.1 p.2))
            (decide (G.Adj r.2 p.1)) (decide (G.Adj r.2 p.2)) (decide (G.Adj p.1 p.2)))

lemma sum_rawK2_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (sq : List (Fin 10 → ℤ)) :
    0 ≤ ∑ v : Fin 6 → V, rawK2 (matFromSq sq) (graph6Of G v) := by
  rw [← Fintype.sum_equiv (equivFin6R2 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases h : decide (G.Adj r.1 r.2) = true
  · simpa [rawK2, graph6Of, equivFin6R2, h] using
      sum_list_map_mul_nonneg sq (fun p : V × V =>
        fK2 (decide (G.Adj r.1 p.1)) (decide (G.Adj r.1 p.2))
            (decide (G.Adj r.2 p.1)) (decide (G.Adj r.2 p.2)) (decide (G.Adj p.1 p.2)))
  · have hf : decide (G.Adj r.1 r.2) = false := Bool.eq_false_iff.mpr h
    simp [rawK2, graph6Of, equivFin6R2, hf]

lemma sum_rawR4_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin 7) (sq : List (Fin 16 → ℤ)) :
    0 ≤ ∑ v : Fin 6 → V, rawR4 b (matFromSq sq) (graph6Of G v) := by
  rw [← Fintype.sum_equiv (equivFin6R4 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  let rt : Root4 := ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2.1), decide (G.Adj r.1 r.2.2.2),
    decide (G.Adj r.2.1 r.2.2.1), decide (G.Adj r.2.1 r.2.2.2), decide (G.Adj r.2.2.1 r.2.2.2)⟩
  by_cases h : rt = root4Target b
  · simpa [rawR4, root4Of, graph6Of, equivFin6R4, rt, h] using
      sum_list_map_mul_nonneg sq (fun x : V =>
        mask4 (decide (G.Adj r.1 x)) (decide (G.Adj r.2.1 x))
              (decide (G.Adj r.2.2.1 x)) (decide (G.Adj r.2.2.2 x)))
  · simp [rawR4, root4Of, graph6Of, equivFin6R4, rt, h]

/-! ### Automorphism Symmetrization & Orbit Reductions (`720` -> `45` and `15` slots) -/

def symAutE2 (W : Fin 15 → Fin 15 → ℤ) (i j : Fin 15) : ℤ := W i j + W (swapE2 i) (swapE2 j)
def symAutK2 (W : Fin 10 → Fin 10 → ℤ) (i j : Fin 10) : ℤ := W i j + W (swapK2 i) (swapK2 j)
def symAutR4 (b : Fin 7) (W : Fin 16 → Fin 16 → ℤ) (i j : Fin 16) : ℤ :=
  ((autR4List b).map fun π => W (permMask4 π i) (permMask4 π j)).sum

lemma symAutE2_symm (W : Fin 15 → Fin 15 → ℤ) (hsym : ∀ i j, W i j = W j i) (i j : Fin 15) :
    symAutE2 W i j = symAutE2 W j i := by dsimp only [symAutE2]; rw [hsym i j, hsym (swapE2 i) (swapE2 j)]

lemma symAutE2_aut (W : Fin 15 → Fin 15 → ℤ) (i j : Fin 15) :
    symAutE2 W (swapE2 i) (swapE2 j) = symAutE2 W i j := by
  dsimp only [symAutE2]; rw [swapE2_swapE2, swapE2_swapE2, add_comm]

lemma symAutK2_symm (W : Fin 10 → Fin 10 → ℤ) (hsym : ∀ i j, W i j = W j i) (i j : Fin 10) :
    symAutK2 W i j = symAutK2 W j i := by dsimp only [symAutK2]; rw [hsym i j, hsym (swapK2 i) (swapK2 j)]

lemma symAutK2_aut (W : Fin 10 → Fin 10 → ℤ) (i j : Fin 10) :
    symAutK2 W (swapK2 i) (swapK2 j) = symAutK2 W i j := by
  dsimp only [symAutK2]; rw [swapK2_swapK2, swapK2_swapK2, add_comm]

lemma symAutR4_symm (b : Fin 7) (W : Fin 16 → Fin 16 → ℤ) (hsym : ∀ i j, W i j = W j i) (i j : Fin 16) :
    symAutR4 b W i j = symAutR4 b W j i := by
  dsimp only [symAutR4]; congr 1
  exact List.map_congr_left fun π _ => hsym _ _

lemma symAutR4_aut (b : Fin 7) (W : Fin 16 → Fin 16 → ℤ) (π : Equiv.Perm (Fin 4))
    (hπ : π ∈ autR4List b) (i j : Fin 16) :
    symAutR4 b W (permMask4 π i) (permMask4 π j) = symAutR4 b W i j := by
  let S : Finset (Equiv.Perm (Fin 4)) := (autR4List b).toFinset
  have hS : ∀ f : Equiv.Perm (Fin 4) → ℤ, ((autR4List b).map f).sum = ∑ τ ∈ S, f τ := fun f =>
    (List.sum_toFinset f (autR4List_nodup b)).symm
  dsimp only [symAutR4]
  rw [hS, hS]
  have hmem : ∀ τ ∈ S, π * τ ∈ S := fun τ hτ => by
    rw [List.mem_toFinset] at hτ ⊢
    have h1 := permRoot4_aut_fix b π hπ
    have h2 := permRoot4_aut_fix b τ hτ
    exact ((permRoot4_target_iff b b (π * τ)).mp (by rw [← permRoot4_mul, h1, h2])).2
  have hmem_inv : ∀ τ ∈ S, π⁻¹ * τ ∈ S := fun τ hτ => by
    rw [List.mem_toFinset] at hτ ⊢
    have h1 := permRoot4_aut_fix b π hπ
    have h1' : permRoot4 π⁻¹ (root4Target b) = root4Target b := by
      conv_lhs => rw [← h1]
      rw [permRoot4_mul, mul_inv_cancel, permRoot4_one]
    have h2 := permRoot4_aut_fix b τ hτ
    exact ((permRoot4_target_iff b b (π⁻¹ * τ)).mp (by rw [← permRoot4_mul, h1', h2])).2
  refine Finset.sum_bij (fun τ _ => π * τ) hmem (fun _ _ _ _ h => mul_left_cancel h)
    (fun τ hτ => ⟨π⁻¹ * τ, hmem_inv τ hτ, mul_inv_cancel_left π τ⟩) fun τ _ => ?_
  rw [← permMask4_mul, ← permMask4_mul]

lemma sum_rawE2_symAut {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (W : Fin 15 → Fin 15 → ℤ) :
    2 * ∑ v : Fin 6 → V, rawE2 W (graph6Of G v) =
      ∑ v : Fin 6 → V, rawE2 (symAutE2 W) (graph6Of G v) := by
  have hswap : ∑ v : Fin 6 → V, rawE2 W (graph6Of G v) =
      ∑ v : Fin 6 → V, rawE2 (fun i j => W (swapE2 i) (swapE2 j)) (graph6Of G v) := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 1
    rw [← Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl V))
      (fun v => rawE2 W (graph6Of G (v ∘ τ))) (fun v => rawE2 W (graph6Of G v))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have htf := isTF6_graph6Of G hcf v
    rw [graph6Of_comp]
    generalize graph6Of G v = g at htf ⊢
    rcases g with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
    by_cases h01 : e01 = true
    · simp [rawE2, permGraph6, adj6, adj6N, τ, h01]
    · have hf : e01 = false := Bool.eq_false_iff.mpr h01
      have hsw2 : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → Equiv.swap (0 : Fin 6) 1 i = i := fun i h0 h1 =>
        Equiv.swap_apply_of_ne_of_ne h0 h1
      simp only [rawE2, permGraph6, adj6, τ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        hsw2 2 (by decide) (by decide), hsw2 3 (by decide) (by decide),
        hsw2 4 (by decide) (by decide), hsw2 5 (by decide) (by decide),
        fin6_vals, adj6N, hf, Bool.false_eq_true, ↓reduceIte]
      have htf1 : ((!(e02 && e03 && e23)) && (!(e12 && e13 && e23))) = true := by
        simp only [isTF6, Bool.and_eq_true] at htf ⊢; tauto
      have htf2 : ((!(e04 && e05 && e45)) && (!(e14 && e15 && e45))) = true := by
        simp only [isTF6, Bool.and_eq_true] at htf ⊢; tauto
      rw [fE2_swapR01 e02 e03 e12 e13 e23 htf1, fE2_swapR01 e04 e05 e14 e15 e45 htf2]
  have hadd : ∀ v : Fin 6 → V, rawE2 (symAutE2 W) (graph6Of G v) =
      rawE2 W (graph6Of G v) + rawE2 (fun i j => W (swapE2 i) (swapE2 j)) (graph6Of G v) := fun v => by
    dsimp only [rawE2, symAutE2]; split_ifs <;> ring
  simp_rw [hadd, Finset.sum_add_distrib]
  linarith

lemma sum_rawK2_symAut {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (W : Fin 10 → Fin 10 → ℤ) :
    2 * ∑ v : Fin 6 → V, rawK2 W (graph6Of G v) =
      ∑ v : Fin 6 → V, rawK2 (symAutK2 W) (graph6Of G v) := by
  have hswap : ∑ v : Fin 6 → V, rawK2 W (graph6Of G v) =
      ∑ v : Fin 6 → V, rawK2 (fun i j => W (swapK2 i) (swapK2 j)) (graph6Of G v) := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 1
    rw [← Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl V))
      (fun v => rawK2 W (graph6Of G (v ∘ τ))) (fun v => rawK2 W (graph6Of G v))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have htf := isTF6_graph6Of G hcf v
    rw [graph6Of_comp]
    generalize graph6Of G v = g at htf ⊢
    rcases g with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
    by_cases h01 : e01 = true
    · subst h01
      have hsw2 : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → Equiv.swap (0 : Fin 6) 1 i = i := fun i h0 h1 =>
        Equiv.swap_apply_of_ne_of_ne h0 h1
      simp only [rawK2, permGraph6, adj6, τ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        hsw2 2 (by decide) (by decide), hsw2 3 (by decide) (by decide),
        hsw2 4 (by decide) (by decide), hsw2 5 (by decide) (by decide), fin6_vals, adj6N, ↓reduceIte]
      have htf1 : ((!(e02 && e12)) && (!(e03 && e13)) && (!(e02 && e03 && e23)) && (!(e12 && e13 && e23))) = true := by
        simp only [isTF6, Bool.and_eq_true, Bool.true_and] at htf ⊢; tauto
      have htf2 : ((!(e04 && e14)) && (!(e05 && e15)) && (!(e04 && e05 && e45)) && (!(e14 && e15 && e45))) = true := by
        simp only [isTF6, Bool.and_eq_true, Bool.true_and] at htf ⊢; tauto
      rw [fK2_swapR01 e02 e03 e12 e13 e23 htf1, fK2_swapR01 e04 e05 e14 e15 e45 htf2]
    · have hf : e01 = false := Bool.eq_false_iff.mpr h01
      simp [rawK2, permGraph6, adj6, adj6N, τ, hf]
  have hadd : ∀ v : Fin 6 → V, rawK2 (symAutK2 W) (graph6Of G v) =
      rawK2 W (graph6Of G v) + rawK2 (fun i j => W (swapK2 i) (swapK2 j)) (graph6Of G v) := fun v => by
    dsimp only [rawK2, symAutK2]; split_ifs <;> ring
  simp_rw [hadd, Finset.sum_add_distrib]
  linarith

lemma rawR4_liftPerm4_aut (b : Fin 7) (π : Equiv.Perm (Fin 4)) (hπ : π ∈ autR4List b)
    (W : Fin 16 → Fin 16 → ℤ) (g : Graph6) :
    rawR4 b W (permGraph6 (liftPerm4 π) g) =
      rawR4 b (fun i j => W (permMask4 π i) (permMask4 π j)) g := by
  have hfix : permRoot4 π (root4Target b) = root4Target b := permRoot4_aut_fix b π hπ
  have hroot_iff : permRoot4 π (root4Of g) = root4Target b ↔ root4Of g = root4Target b := by
    constructor
    · intro h
      have hinv := congrArg (permRoot4 π⁻¹) h
      rw [permRoot4_mul, mul_inv_cancel, permRoot4_one] at hinv
      have h2 : permRoot4 π⁻¹ (root4Target b) = root4Target b := by
        conv_lhs => rw [← hfix]
        rw [permRoot4_mul, mul_inv_cancel, permRoot4_one]
      rwa [h2] at hinv
    · intro h; rw [h, hfix]
  dsimp only [rawR4]
  rw [root4Of_permGraph6_lift4]
  by_cases hr : root4Of g = root4Target b
  · have hr' : permRoot4 π (root4Of g) = root4Target b := hroot_iff.mpr hr
    rw [if_pos hr', if_pos hr]
    have hm : ∀ (c : Fin 6),
        mask4 (adj6 g (liftPerm4 π 0) c) (adj6 g (liftPerm4 π 1) c)
              (adj6 g (liftPerm4 π 2) c) (adj6 g (liftPerm4 π 3) c) =
        permMask4 π (mask4 (adj6 g 0 c) (adj6 g 1 c) (adj6 g 2 c) (adj6 g 3 c)) := by
      intro c
      let f : Fin 4 → Bool := fun i => adj6 g ⟨i.1, by omega⟩ c
      exact mask4_perm π f
    have hfix4 : liftPerm4 π 4 = 4 := rfl
    have hfix5 : liftPerm4 π 5 = 5 := rfl
    change W (mask4 (adj6 g (liftPerm4 π 0) (liftPerm4 π 4)) (adj6 g (liftPerm4 π 1) (liftPerm4 π 4))
                    (adj6 g (liftPerm4 π 2) (liftPerm4 π 4)) (adj6 g (liftPerm4 π 3) (liftPerm4 π 4)))
             (mask4 (adj6 g (liftPerm4 π 0) (liftPerm4 π 5)) (adj6 g (liftPerm4 π 1) (liftPerm4 π 5))
                    (adj6 g (liftPerm4 π 2) (liftPerm4 π 5)) (adj6 g (liftPerm4 π 3) (liftPerm4 π 5))) = _
    rw [hfix4, hfix5, hm 4, hm 5]; rfl
  · have hr' : permRoot4 π (root4Of g) ≠ root4Target b := fun h => hr (hroot_iff.mp h)
    simp [hr, hr']

lemma sum_rawR4_symAut {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin 7) (W : Fin 16 → Fin 16 → ℤ) :
    ((autR4List b).length : ℤ) * ∑ v : Fin 6 → V, rawR4 b W (graph6Of G v) =
      ∑ v : Fin 6 → V, rawR4 b (symAutR4 b W) (graph6Of G v) := by
  have hpi : ∀ π ∈ autR4List b,
      ∑ v : Fin 6 → V, rawR4 b W (graph6Of G v) =
        ∑ v : Fin 6 → V, rawR4 b (fun i j => W (permMask4 π i) (permMask4 π j)) (graph6Of G v) := by
    intro π hπ
    let τ : Equiv.Perm (Fin 6) := liftPerm4 π
    rw [← Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl V))
      (fun v => rawR4 b W (graph6Of G (v ∘ τ))) (fun v => rawR4 b W (graph6Of G v))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [graph6Of_comp]
    exact rawR4_liftPerm4_aut b π hπ W (graph6Of G v)
  have hsum_list : ∀ l : List (Equiv.Perm (Fin 4)), (∀ π ∈ l, π ∈ autR4List b) →
      (l.length : ℤ) * ∑ v : Fin 6 → V, rawR4 b W (graph6Of G v) =
        ∑ v : Fin 6 → V, rawR4 b (fun i j => (l.map fun π => W (permMask4 π i) (permMask4 π j)).sum) (graph6Of G v) := by
    intro l
    induction l with
    | nil => intro _; simp [rawR4]
    | cons π ps ih =>
      intro hall
      have hhead := hpi π (hall π List.mem_cons_self)
      have htail := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hadd : ∀ v : Fin 6 → V,
          rawR4 b (fun i j => ((π :: ps).map fun p => W (permMask4 p i) (permMask4 p j)).sum) (graph6Of G v) =
          rawR4 b (fun i j => W (permMask4 π i) (permMask4 π j)) (graph6Of G v) +
          rawR4 b (fun i j => (ps.map fun p => W (permMask4 p i) (permMask4 p j)).sum) (graph6Of G v) := fun v => by
        dsimp only [rawR4]; split_ifs <;> simp
      simp_rw [hadd, Finset.sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  exact hsum_list (autR4List b) (fun _ h => h)

def evalCanonR4 (b : Fin 7) (W : Fin 16 → Fin 16 → ℤ) (g : Graph6) : ℤ :=
  if canonR4Type (root4Of g) = b then
    let q := canonR4Perm (root4Of g)
    let g' := permGraph6 (liftPerm4 q) g
    W (mask4 g'.e04 g'.e14 g'.e24 g'.e34) (mask4 g'.e05 g'.e15 g'.e25 g'.e35)
  else 0

lemma permGraph6_permH16_cases (g : Graph6) :
    permGraph6P (permH16P 0) g = ⟨g.e01,g.e02,g.e03,g.e04,g.e05,g.e12,g.e13,g.e14,g.e15,g.e23,g.e24,g.e25,g.e34,g.e35,g.e45⟩ ∧
    permGraph6P (permH16P 1) g = ⟨g.e01,g.e04,g.e05,g.e02,g.e03,g.e14,g.e15,g.e12,g.e13,g.e45,g.e24,g.e34,g.e25,g.e35,g.e23⟩ ∧
    permGraph6P (permH16P 2) g = ⟨g.e01,g.e02,g.e03,g.e05,g.e04,g.e12,g.e13,g.e15,g.e14,g.e23,g.e25,g.e24,g.e35,g.e34,g.e45⟩ ∧
    permGraph6P (permH16P 3) g = ⟨g.e01,g.e05,g.e04,g.e02,g.e03,g.e15,g.e14,g.e12,g.e13,g.e45,g.e25,g.e35,g.e24,g.e34,g.e23⟩ ∧
    permGraph6P (permH16P 4) g = ⟨g.e01,g.e03,g.e02,g.e04,g.e05,g.e13,g.e12,g.e14,g.e15,g.e23,g.e34,g.e35,g.e24,g.e25,g.e45⟩ ∧
    permGraph6P (permH16P 5) g = ⟨g.e01,g.e04,g.e05,g.e03,g.e02,g.e14,g.e15,g.e13,g.e12,g.e45,g.e34,g.e24,g.e35,g.e25,g.e23⟩ ∧
    permGraph6P (permH16P 6) g = ⟨g.e01,g.e03,g.e02,g.e05,g.e04,g.e13,g.e12,g.e15,g.e14,g.e23,g.e35,g.e34,g.e25,g.e24,g.e45⟩ ∧
    permGraph6P (permH16P 7) g = ⟨g.e01,g.e05,g.e04,g.e03,g.e02,g.e15,g.e14,g.e13,g.e12,g.e45,g.e35,g.e25,g.e34,g.e24,g.e23⟩ ∧
    permGraph6P (permH16P 8) g = ⟨g.e01,g.e12,g.e13,g.e14,g.e15,g.e02,g.e03,g.e04,g.e05,g.e23,g.e24,g.e25,g.e34,g.e35,g.e45⟩ ∧
    permGraph6P (permH16P 9) g = ⟨g.e01,g.e14,g.e15,g.e12,g.e13,g.e04,g.e05,g.e02,g.e03,g.e45,g.e24,g.e34,g.e25,g.e35,g.e23⟩ ∧
    permGraph6P (permH16P 10) g = ⟨g.e01,g.e12,g.e13,g.e15,g.e14,g.e02,g.e03,g.e05,g.e04,g.e23,g.e25,g.e24,g.e35,g.e34,g.e45⟩ ∧
    permGraph6P (permH16P 11) g = ⟨g.e01,g.e15,g.e14,g.e12,g.e13,g.e05,g.e04,g.e02,g.e03,g.e45,g.e25,g.e35,g.e24,g.e34,g.e23⟩ ∧
    permGraph6P (permH16P 12) g = ⟨g.e01,g.e13,g.e12,g.e14,g.e15,g.e03,g.e02,g.e04,g.e05,g.e23,g.e34,g.e35,g.e24,g.e25,g.e45⟩ ∧
    permGraph6P (permH16P 13) g = ⟨g.e01,g.e14,g.e15,g.e13,g.e12,g.e04,g.e05,g.e03,g.e02,g.e45,g.e34,g.e24,g.e35,g.e25,g.e23⟩ ∧
    permGraph6P (permH16P 14) g = ⟨g.e01,g.e13,g.e12,g.e15,g.e14,g.e03,g.e02,g.e05,g.e04,g.e23,g.e35,g.e34,g.e25,g.e24,g.e45⟩ ∧
    permGraph6P (permH16P 15) g = ⟨g.e01,g.e15,g.e14,g.e13,g.e12,g.e05,g.e04,g.e03,g.e02,g.e45,g.e35,g.e25,g.e34,g.e24,g.e23⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

lemma sym6_rawE2_eq_16 (W : Fin 15 → Fin 15 → ℤ)
    (hsym : ∀ i j, W i j = W j i) (haut : ∀ i j, W (swapE2 i) (swapE2 j) = W i j)
    (g : Graph6) (htf : isTF6 g = true) :
    sym6 (rawE2 W) g = 16 * ∑ k : Fin 45, rawE2 W (permGraph6 (perm45 k) g) := by
  dsimp only [sym6]
  rw [sum_perm6_eq_sum45, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htfk : isTF6 (permGraph6 (perm45 k) g) = true := isTF6_permGraph6 _ _ htf
  have hconst : ∀ h : Fin 16,
      rawE2 W (permGraph6 (perm45 k * permH16 h) g) = rawE2 W (permGraph6 (perm45 k) g) := by
    intro h
    rw [← permGraph6_mul, permGraph6_permH16]
    generalize permGraph6 (perm45 k) g = g' at htfk ⊢
    rcases g' with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
    by_cases h01 : e01 = true
    · subst h01; fin_cases h <;> simp [rawE2, permGraph6_permH16_cases]
    · have hf : e01 = false := Bool.eq_false_iff.mpr h01
      subst hf
      have htf1 : ((!(e02 && e03 && e23)) && (!(e12 && e13 && e23))) = true := by
        simp only [isTF6, Bool.and_eq_true] at htfk ⊢; tauto
      have htf2 : ((!(e04 && e05 && e45)) && (!(e14 && e15 && e45))) = true := by
        simp only [isTF6, Bool.and_eq_true] at htfk ⊢; tauto
      fin_cases h <;>
        simp only [rawE2, permGraph6_permH16_cases, Bool.false_eq_true, ↓reduceIte,
          fE2_swapXY, fE2_swapR01 _ _ _ _ _ htf1, fE2_swapR01 _ _ _ _ _ htf2, haut]
      all_goals first | rfl | exact hsym _ _
  simp_rw [hconst]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

lemma sym6_rawK2_eq_16 (W : Fin 10 → Fin 10 → ℤ)
    (hsym : ∀ i j, W i j = W j i) (haut : ∀ i j, W (swapK2 i) (swapK2 j) = W i j)
    (g : Graph6) (htf : isTF6 g = true) :
    sym6 (rawK2 W) g = 16 * ∑ k : Fin 45, rawK2 W (permGraph6 (perm45 k) g) := by
  dsimp only [sym6]
  rw [sum_perm6_eq_sum45, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htfk : isTF6 (permGraph6 (perm45 k) g) = true := isTF6_permGraph6 _ _ htf
  have hconst : ∀ h : Fin 16,
      rawK2 W (permGraph6 (perm45 k * permH16 h) g) = rawK2 W (permGraph6 (perm45 k) g) := by
    intro h
    rw [← permGraph6_mul, permGraph6_permH16]
    generalize permGraph6 (perm45 k) g = g' at htfk ⊢
    rcases g' with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
    by_cases h01 : e01 = true
    · subst h01
      have htf1 : ((!(e02 && e12)) && (!(e03 && e13)) && (!(e02 && e03 && e23)) && (!(e12 && e13 && e23))) = true := by
        simp only [isTF6, Bool.and_eq_true, Bool.true_and] at htfk ⊢; tauto
      have htf2 : ((!(e04 && e14)) && (!(e05 && e15)) && (!(e04 && e05 && e45)) && (!(e14 && e15 && e45))) = true := by
        simp only [isTF6, Bool.and_eq_true, Bool.true_and] at htfk ⊢; tauto
      fin_cases h <;>
        simp only [rawK2, permGraph6_permH16_cases, ↓reduceIte,
          fK2_swapXY, fK2_swapR01 _ _ _ _ _ htf1, fK2_swapR01 _ _ _ _ _ htf2, haut]
      all_goals first | rfl | exact hsym _ _
    · have hf : e01 = false := Bool.eq_false_iff.mpr h01
      subst hf; fin_cases h <;> simp [rawK2, permGraph6_permH16_cases]
  simp_rw [hconst]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

lemma sym6_rawR4_eq (b : Fin 7) (W : Fin 16 → Fin 16 → ℤ)
    (hsym : ∀ i j, W i j = W j i)
    (haut : ∀ π ∈ autR4List b, ∀ i j, W (permMask4 π i) (permMask4 π j) = W i j)
    (g : Graph6) (htf : isTF6 g = true) :
    sym6 (rawR4 b W) g =
      2 * ((autR4List b).length : ℤ) * ∑ k : Fin 15, evalCanonR4 b W (permGraph6 (perm15 k) g) := by
  dsimp only [sym6]
  rw [sum_perm6_eq_sum15, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htfk : isTF6 (permGraph6 (perm15 k) g) = true := isTF6_permGraph6 _ _ htf
  have hstep : ∀ (q : Equiv.Perm (Fin 4)) (sw : Bool),
      rawR4 b W (permGraph6 (perm15 k * liftPerm4 q * swap45 sw) g) =
        rawR4 b W (permGraph6 (liftPerm4 q * swap45 sw) (permGraph6 (perm15 k) g)) := fun q sw => by
    rw [mul_assoc, permGraph6_mul]
  simp_rw [hstep]
  generalize permGraph6 (perm15 k) g = g' at htfk ⊢
  have hsw : ∀ q : Equiv.Perm (Fin 4),
      (∑ sw : Bool, rawR4 b W (permGraph6 (liftPerm4 q * swap45 sw) g')) =
        2 * rawR4 b W (permGraph6 (liftPerm4 q) g') := by
    intro q
    rw [Fintype.sum_bool]
    have hf : permGraph6 (liftPerm4 q * swap45 false) g' = permGraph6 (liftPerm4 q) g' := by
      simp [swap45]
    have ht : rawR4 b W (permGraph6 (liftPerm4 q * swap45 true) g') =
        rawR4 b W (permGraph6 (liftPerm4 q) g') := by
      rw [← permGraph6_mul]
      generalize permGraph6 (liftPerm4 q) g' = g''
      rcases g'' with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
      dsimp only [rawR4, root4Of, permGraph6, swap45, adj6]
      have hs4 : Equiv.swap (4 : Fin 6) 5 4 = 5 := Equiv.swap_apply_left 4 5
      have hs5 : Equiv.swap (4 : Fin 6) 5 5 = 4 := Equiv.swap_apply_right 4 5
      have hs0 : Equiv.swap (4 : Fin 6) 5 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hs1 : Equiv.swap (4 : Fin 6) 5 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hs2 : Equiv.swap (4 : Fin 6) 5 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hs3 : Equiv.swap (4 : Fin 6) 5 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp only [↓reduceIte, hs0, hs1, hs2, hs3, hs4, hs5, fin6_vals, adj6N]
      by_cases hrt : ({ r01 := e01, r02 := e02, r03 := e03, r12 := e12, r13 := e13, r23 := e23 } : Root4) = root4Target b
      · simp only [hrt, ↓reduceIte]; exact hsym _ _
      · simp only [hrt, ↓reduceIte]
    rw [hf, ht]; ring
  simp_rw [hsw, ← Finset.mul_sum]
  have hfilter : ∑ q : Equiv.Perm (Fin 4), rawR4 b W (permGraph6 (liftPerm4 q) g') =
      ∑ q ∈ Finset.univ.filter (fun q : Equiv.Perm (Fin 4) => permRoot4 q (root4Of g') = root4Target b),
        rawR4 b W (permGraph6 (liftPerm4 q) g') := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [rawR4]
    rw [root4Of_permGraph6_lift4]
    split_ifs <;> rfl
  rw [hfilter, filter_permRoot4_eq (root4Of g') (isTFR4_of_isTF6 g' htfk) b]
  dsimp only [evalCanonR4]
  by_cases hb : b = canonR4Type (root4Of g')
  · have hbc : canonR4Type (root4Of g') = b := hb.symm
    rw [if_pos hb, if_pos hbc]
    set g'' := permGraph6 (liftPerm4 (canonR4Perm (root4Of g'))) g'
    set v0 : ℤ := W (mask4 g''.e04 g''.e14 g''.e24 g''.e34) (mask4 g''.e05 g''.e15 g''.e25 g''.e35)
    have hconst : ∀ q ∈ ((autR4List b).map fun π => canonR4Perm (root4Of g') * π).toFinset,
        rawR4 b W (permGraph6 (liftPerm4 q) g') = v0 := by
      intro q hq
      rw [List.mem_toFinset, List.mem_map] at hq
      rcases hq with ⟨π, hπ, rfl⟩
      have hlift : liftPerm4 (canonR4Perm (root4Of g') * π) =
          liftPerm4 (canonR4Perm (root4Of g')) * liftPerm4 π := by
        ext i; by_cases h : i.1 < 4
        · have h2 : (π ⟨i.1, h⟩).1 < 4 := (π ⟨i.1, h⟩).2
          simp [liftPerm4, h, h2]
        · simp [liftPerm4, h]
      rw [hlift, ← permGraph6_mul, rawR4_liftPerm4_aut b π hπ W g'']
      have hr'' : root4Of g'' = root4Target b := by
        dsimp only [g'']; rw [root4Of_permGraph6_lift4, canonR4_spec _ (isTFR4_of_isTF6 g' htfk), hbc]
      dsimp only [rawR4]
      rw [if_pos hr'', haut π hπ]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hnodup : ((autR4List b).map fun π => canonR4Perm (root4Of g') * π).Nodup :=
      (autR4List_nodup b).map (mul_right_injective _)
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    ring
  · have hbc : canonR4Type (root4Of g') ≠ b := fun h => hb h.symm
    rw [if_neg hb, if_neg hbc, Finset.sum_empty, mul_zero, mul_zero]

/-! ### The 4 Raw Constraint Families (`V^6` Non-Positivity + `sym6` Orbit Reductions) -/

/-- For any triangle-free graph whose `⌊n/2⌋`-subgraphs all have `≥ c * n^2` edges (`c > 0`, `n > 0`),
every vertex satisfies `2 * deg(v) < n`. -/
lemma two_mul_deg_lt_of_min_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    {c : ℚ} (hc : 0 < c)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (v : V) :
    2 * (Finset.univ.filter (G.Adj v)).card < Fintype.card V := by
  by_contra hge
  push Not at hge
  have hle : Fintype.card V / 2 ≤ (Finset.univ.filter (G.Adj v)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  have hS0 : (G.induce (S : Set V)).edgeSet.ncard = 0 := by
    have hind := isIndep_filter_adj_of_cliqueFree_three hcf v
    have hempty : (G.induce (S : Set V)).edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ a b =>
        exact hind a.1 (hSsub a.2) b.1 (hSsub b.2)
    rw [hempty, Set.ncard_empty]
  have hbound := hmin S hScard
  rw [hS0, Nat.cast_zero] at hbound
  have hpos : 0 < c * (Fintype.card V : ℚ) ^ 2 := by
    have hn' : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
    positivity
  linarith

/-- Uniform edge-elimination corollary (`4 * c ≤ p - e(N(p), N(q))/n^2`), deduced in 5 lines from
`edge_elim_exact_var_bound` via `4 * a * b ≤ (a + b)^2`. -/
lemma edge_elim_uniform_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    {c : ℚ}
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      c * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    {p q : V} (hpq : G.Adj p q)
    (hdp : 2 * (Finset.univ.filter (G.Adj p)).card < Fintype.card V)
    (hdq : 2 * (Finset.univ.filter (G.Adj q)).card < Fintype.card V) :
    let n : ℚ := Fintype.card V
    let pe : ℚ := (G.edgeSet.ncard : ℚ) / n ^ 2
    let eAB : ℚ := ((∑ x ∈ Finset.univ.filter (G.Adj p),
      ((Finset.univ.filter (G.Adj q)).filter (G.Adj x)).card : ℕ) : ℚ) / n ^ 2
    4 * c ≤ pe - eAB := by
  intro n pe eAB
  have hvar := edge_elim_exact_var_bound G hcf hn hmin hpq hdp hdq
  set d0 : ℚ := ((Finset.univ.filter (G.Adj p)).card : ℚ) / n
  set d1 : ℚ := ((Finset.univ.filter (G.Adj q)).card : ℚ) / n
  have hn_pos : (0 : ℚ) < n := by dsimp only [n]; exact_mod_cast hn
  have hd0 : 2 * d0 < 1 := by
    dsimp only [d0, n]; rw [← mul_div_assoc, div_lt_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hdp
  have hd1 : 2 * d1 < 1 := by
    dsimp only [d1, n]; rw [← mul_div_assoc, div_lt_one (by dsimp only [n] at hn_pos; exact hn_pos)]; exact_mod_cast hdq
  have hden : 0 < 1 - d0 - d1 := by linarith
  have hdiff_nn : 0 ≤ pe - eAB := by
    have heAB_le : (∑ x ∈ Finset.univ.filter (G.Adj p),
        ((Finset.univ.filter (G.Adj q)).filter (G.Adj x)).card) ≤ G.edgeSet.ncard := by
      have h2 := twice_edgeSet_ncard G
      let A := Finset.univ.filter (G.Adj p)
      let B := Finset.univ.filter (G.Adj q)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro z hzA hzB
        exact false_of_triangle_of_cliqueFree_three hcf hpq
          (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2
      have hsub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
      have hle1 : ∑ x ∈ A, (B.filter (G.Adj x)).card ≤ ∑ x ∈ A, (Finset.univ.filter (G.Adj x)).card :=
        Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hle2 : ∑ x ∈ B, (A.filter (G.Adj x)).card ≤ ∑ x ∈ B, (Finset.univ.filter (G.Adj x)).card :=
        Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hsum_le : ∑ x ∈ A ∪ B, (Finset.univ.filter (G.Adj x)).card ≤
          ∑ x : V, (Finset.univ.filter (G.Adj x)).card :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_union hAB] at hsum_le
      have hcomm := sum_filter_adj_comm G B A
      rw [hcomm] at hle2; dsimp only [A, B] at hle1 hle2 hsum_le; omega
    dsimp only [pe, eAB]
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast heAB_le) (by positivity)
  have ham : 4 * ((1 / 2 - d0) * (1 / 2 - d1)) ≤ (1 - d0 - d1) ^ 2 := by
    have : (1 - d0 - d1) ^ 2 - 4 * ((1 / 2 - d0) * (1 / 2 - d1)) = (d0 - d1) ^ 2 := by ring
    nlinarith [sq_nonneg (d0 - d1)]
  have h1 : (1 - d0 - d1) ^ 2 * (4 * c) ≤ (1 - d0 - d1) ^ 2 * (pe - eAB) := by
    have hmul := mul_le_mul_of_nonneg_right ham hdiff_nn
    linarith
  exact le_of_mul_le_mul_left h1 (by positivity)

/-! #### Constraint 1: `p_le` / `p_ge` (`rawWin`) -/

def rawWin (p0K p1K : ℤ) (lam_le lam_ge : Fin 7 → ℕ) (g : Graph6) : ℤ :=
  let ci := canonR4Type (root4Of g)
  let e45 : ℤ := if g.e45 then 1 else 0
  (lam_le ci : ℤ) * ((K_CON / 2) * e45 - p1K) +
  (lam_ge ci : ℤ) * (p0K - (K_CON / 2) * e45)

lemma sum_rawWin_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p0K p1K : ℤ) (lam_le lam_ge : Fin 7 → ℕ)
    (hp_lo : p0K * (Fintype.card V : ℤ) ^ 2 ≤ K_CON * (G.edgeSet.ncard : ℤ))
    (hp_hi : K_CON * (G.edgeSet.ncard : ℤ) ≤ p1K * (Fintype.card V : ℤ) ^ 2) :
    ∑ v : Fin 6 → V, rawWin p0K p1K lam_le lam_ge (graph6Of G v) ≤ 0 := by
  rw [← Fintype.sum_equiv (equivFin6R4 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  rw [Fintype.sum_prod_type]
  set ci := canonR4Type ⟨decide (G.Adj r.1 r.2.1), decide (G.Adj r.1 r.2.2.1), decide (G.Adj r.1 r.2.2.2),
    decide (G.Adj r.2.1 r.2.2.1), decide (G.Adj r.2.1 r.2.2.2), decide (G.Adj r.2.2.1 r.2.2.2)⟩
  have h2E : (∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have h1 := twice_edgeSet_ncard G
    have h2 : ∑ x : V, ((Finset.univ.filter (G.Adj x)).card : ℤ) =
        ∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
    rw [← h2]; exact_mod_cast h1.symm
  have h1s : (∑ _x : V, ∑ _y : V, (1 : ℤ)) = (Fintype.card V : ℤ) ^ 2 := by
    simp [sq]
  have hrew : ∀ x y : V,
      rawWin p0K p1K lam_le lam_ge (graph6Of G (equivFin6R4 V (r, x, y))) =
      ((lam_le ci : ℤ) * (K_CON / 2) - (lam_ge ci : ℤ) * (K_CON / 2)) * (if decide (G.Adj x y) then (1 : ℤ) else 0) +
      ((lam_ge ci : ℤ) * p0K - (lam_le ci : ℤ) * p1K) * 1 := fun x y => by
    dsimp only [rawWin, root4Of, graph6Of, ci]
    simp only [equivFin6R4_apply]; ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, h2E, h1s]
  have hK2 : (K_CON / 2) * (2 * (G.edgeSet.ncard : ℤ)) = K_CON * (G.edgeSet.ncard : ℤ) := by
    dsimp only [K_CON]; ring
  have h_eq : ((lam_le ci : ℤ) * (K_CON / 2) - (lam_ge ci : ℤ) * (K_CON / 2)) * (2 * (G.edgeSet.ncard : ℤ)) +
      ((lam_ge ci : ℤ) * p0K - (lam_le ci : ℤ) * p1K) * (Fintype.card V : ℤ) ^ 2 =
      (lam_le ci : ℤ) * (K_CON * (G.edgeSet.ncard : ℤ) - p1K * (Fintype.card V : ℤ) ^ 2) +
      (lam_ge ci : ℤ) * (p0K * (Fintype.card V : ℤ) ^ 2 - K_CON * (G.edgeSet.ncard : ℤ)) := by
    dsimp only [K_CON]; ring
  rw [h_eq]
  have hle_nn : (0 : ℤ) ≤ (lam_le ci : ℤ) := Nat.cast_nonneg _
  have hge_nn : (0 : ℤ) ≤ (lam_ge ci : ℤ) := Nat.cast_nonneg _
  nlinarith

lemma sym6_rawWin_eq (p0K p1K : ℤ) (lam_le lam_ge : Fin 7 → ℕ) (g : Graph6) (htf : isTF6 g = true) :
    sym6 (rawWin p0K p1K lam_le lam_ge) g =
      48 * ∑ k : Fin 15, rawWin p0K p1K lam_le lam_ge (permGraph6 (perm15 k) g) := by
  dsimp only [sym6]
  rw [sum_perm6_eq_sum15, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htfk : isTF6 (permGraph6 (perm15 k) g) = true := isTF6_permGraph6 _ _ htf
  have hstep : ∀ (q : Equiv.Perm (Fin 4)) (sw : Bool),
      rawWin p0K p1K lam_le lam_ge (permGraph6 (perm15 k * liftPerm4 q * swap45 sw) g) =
        rawWin p0K p1K lam_le lam_ge (permGraph6 (perm15 k) g) := by
    intro q sw
    rw [mul_assoc, ← permGraph6_mul, ← permGraph6_mul]
    generalize permGraph6 (perm15 k) g = g' at htfk ⊢
    have hsw_inv : ∀ x : Graph6,
        rawWin p0K p1K lam_le lam_ge (permGraph6 (swap45 sw) x) = rawWin p0K p1K lam_le lam_ge x := by
      intro x
      cases sw
      · simp [swap45, permGraph6_one]
      · rcases x with ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩
        have hs0 : Equiv.swap (4 : Fin 6) 5 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hs1 : Equiv.swap (4 : Fin 6) 5 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hs2 : Equiv.swap (4 : Fin 6) 5 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hs3 : Equiv.swap (4 : Fin 6) 5 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hs4 : Equiv.swap (4 : Fin 6) 5 4 = 5 := Equiv.swap_apply_left 4 5
        have hs5 : Equiv.swap (4 : Fin 6) 5 5 = 4 := Equiv.swap_apply_right 4 5
        simp only [rawWin, root4Of, permGraph6, swap45, ↓reduceIte, hs0, hs1, hs2, hs3, hs4, hs5, adj6, fin6_vals, adj6N]
    rw [hsw_inv]
    dsimp only [rawWin]
    rw [root4Of_permGraph6_lift4, canonR4Type_permRoot4 (root4Of g') (isTFR4_of_isTF6 g' htfk) q]
    have h45 : (permGraph6 (liftPerm4 q) g').e45 = g'.e45 := rfl
    rw [h45]
  simp_rw [hstep]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card Bool : ℤ) = 2 := by decide
  have h2 : (Fintype.card (Equiv.Perm (Fin 4)) : ℤ) = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [h1, h2]; ring

/-! #### Constraint 2: `edge_elim_K2F` (`rawK2F`) -/

def rawK2F (lam_k2f : Fin 10 → ℕ) (g : Graph6) : ℤ :=
  if g.e01 then
    let fi := fK2 g.e02 g.e03 g.e12 g.e13 g.e23
    let e45 : ℤ := if g.e45 then 1 else 0
    let eAB : ℤ := if g.e04 && g.e15 && g.e45 then 1 else 0
    (lam_k2f fi : ℤ) * (4 * (K_CON / 39) - (K_CON / 2) * e45 + K_CON * eAB)
  else 0

lemma sum_rawK2F_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 39 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (lam_k2f : Fin 10 → ℕ) :
    ∑ v : Fin 6 → V, rawK2F lam_k2f (graph6Of G v) ≤ 0 := by
  rw [← Fintype.sum_equiv (equivFin6R2 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hr : G.Adj r.1 r.2
  · refine Finset.sum_nonpos fun w _ => ?_
    set fi := fK2 (decide (G.Adj r.1 w.1)) (decide (G.Adj r.1 w.2))
      (decide (G.Adj r.2 w.1)) (decide (G.Adj r.2 w.2)) (decide (G.Adj w.1 w.2))
    have hdp := two_mul_deg_lt_of_min_pos G hcf hn (by norm_num) hmin r.1
    have hdq := two_mul_deg_lt_of_min_pos G hcf hn (by norm_num) hmin r.2
    have hub := edge_elim_uniform_bound G hcf hn hmin hr hdp hdq
    have h2E : (∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
      have h1 := twice_edgeSet_ncard G
      have h2 : ∑ x : V, ((Finset.univ.filter (G.Adj x)).card : ℤ) =
          ∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
      rw [← h2]; exact_mod_cast h1.symm
    have heAB_sum : (∑ x : V, ∑ y : V,
        if decide (G.Adj r.1 x) && decide (G.Adj r.2 y) && decide (G.Adj x y) then (1 : ℤ) else 0) =
        ((∑ x ∈ Finset.univ.filter (G.Adj r.1), ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : G.Adj r.1 x
      · simp only [hx, decide_true, Bool.true_and, ↓reduceIte, Finset.card_filter]
        push_cast; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by by_cases hy : G.Adj r.2 y <;> by_cases hxy : G.Adj x y <;> simp [hy, hxy]
      · simp [hx]
    have hinner : ∑ p : V × V, rawK2F lam_k2f (graph6Of G (equivFin6R2 V (r, w, p))) =
        (lam_k2f fi : ℤ) * (4 * (K_CON / 39) * (Fintype.card V : ℤ) ^ 2 -
          K_CON * ((G.edgeSet.ncard : ℤ) -
            ((∑ x ∈ Finset.univ.filter (G.Adj r.1), ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℤ))) := by
      rw [Fintype.sum_prod_type]
      have hrew : ∀ x y : V, rawK2F lam_k2f (graph6Of G (equivFin6R2 V (r, w, x, y))) =
          (lam_k2f fi : ℤ) * (4 * (K_CON / 39)) * 1 -
          ((lam_k2f fi : ℤ) * (K_CON / 2)) * (if decide (G.Adj x y) then (1 : ℤ) else 0) +
          ((lam_k2f fi : ℤ) * K_CON) * (if decide (G.Adj r.1 x) && decide (G.Adj r.2 y) && decide (G.Adj x y) then (1 : ℤ) else 0) := by
        intro x y; dsimp only [rawK2F, graph6Of, fi]
        have hrt : decide (G.Adj r.1 r.2) = true := decide_eq_true hr
        simp only [equivFin6R2_apply, hrt, ↓reduceIte]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2E, heAB_sum]
      have h1s : (∑ _x : V, ∑ _y : V, (1 : ℤ)) = (Fintype.card V : ℤ) ^ 2 := by simp [sq]
      rw [h1s]; dsimp only [K_CON]; ring
    rw [hinner]
    have hz_nonpos : 4 * (K_CON / 39) * (Fintype.card V : ℤ) ^ 2 -
        K_CON * ((G.edgeSet.ncard : ℤ) -
          ((∑ x ∈ Finset.univ.filter (G.Adj r.1), ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℤ)) ≤ 0 := by
      have hK39 : (K_CON / 39 : ℤ) = 60000 := rfl
      rw [hK39]
      have hq : ((4 * (60000 : ℤ) * (Fintype.card V : ℤ) ^ 2 -
          K_CON * ((G.edgeSet.ncard : ℤ) -
            ((∑ x ∈ Finset.univ.filter (G.Adj r.1), ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℤ)) : ℤ) : ℚ) ≤ 0 := by
        have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
        have hmul := mul_le_mul_of_nonneg_left hub (show (0 : ℚ) ≤ (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 2 by dsimp only [K_CON]; positivity)
        have hl : (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 2 * (4 * (1 / 39 : ℚ)) =
            4 * (60000 : ℚ) * (Fintype.card V : ℚ) ^ 2 := by dsimp only [K_CON]; ring
        have hr' : (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 2 *
            ((G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 -
              ((∑ x ∈ Finset.univ.filter (G.Adj r.1), ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2) =
            (K_CON : ℚ) * ((G.edgeSet.ncard : ℚ) -
              ((∑ x ∈ Finset.univ.filter (G.Adj r.1), ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℚ)) := by
          field_simp [ne_of_gt hn_pos]
        rw [hl, hr'] at hmul; push_cast at hmul ⊢; linarith
      exact_mod_cast hq
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz_nonpos
  · simp [rawK2F, graph6Of, equivFin6R2, hr]

def slotK2FHalf (lam_k2f : Fin 10 → ℕ) (e02 e03 e12 e13 e23 e04 e05 e14 e15 e45 : Bool) : ℤ :=
  let fi := fK2 e02 e03 e12 e13 e23
  let lw : ℤ := (lam_k2f fi : ℤ) + (lam_k2f (swapK2 fi) : ℤ)
  let e_int : ℤ := (if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0)
  lw * (16 * (K_CON / 39) + (if e45 then 2 * K_CON * (e_int - 1) else 0))

def slotK2F (lam_k2f : Fin 10 → ℕ) (g : Graph6) : ℤ :=
  if g.e01 then
    slotK2FHalf lam_k2f g.e02 g.e03 g.e12 g.e13 g.e23 g.e04 g.e05 g.e14 g.e15 g.e45 +
    slotK2FHalf lam_k2f g.e04 g.e05 g.e14 g.e15 g.e45 g.e02 g.e03 g.e12 g.e13 g.e23
  else 0

lemma sum8_k2f_half (a b : ℤ) (e04 e05 e14 e15 e45 : Bool) :
    let t (x04 x15 : Bool) : ℤ := 4 * (K_CON / 39) - (K_CON / 2) * (if e45 then 1 else 0) +
      K_CON * (if x04 && x15 && e45 then 1 else 0)
    a * t e04 e15 + a * t e05 e14 + a * t e04 e15 + a * t e05 e14 +
    b * t e14 e05 + b * t e15 e04 + b * t e14 e05 + b * t e15 e04 =
    (a + b) * (16 * (K_CON / 39) +
      (if e45 then 2 * K_CON * ((if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0) - 1) else 0)) := by
  dsimp only [K_CON]
  cases e45 <;> cases e04 <;> cases e15 <;> cases e05 <;> cases e14 <;> simp <;> ring

lemma sym6_rawK2F_eq (lam_k2f : Fin 10 → ℕ) (g : Graph6) (htf : isTF6 g = true) :
    sym6 (rawK2F lam_k2f) g = ∑ k : Fin 45, slotK2F lam_k2f (permGraph6 (perm45 k) g) := by
  dsimp only [sym6]
  rw [sum_perm6_eq_sum45]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htfk : isTF6 (permGraph6 (perm45 k) g) = true := isTF6_permGraph6 _ _ htf
  have hstep : ∀ h : Fin 16, rawK2F lam_k2f (permGraph6 (perm45 k * permH16 h) g) =
      rawK2F lam_k2f (permGraph6P (permH16P h.1) (permGraph6 (perm45 k) g)) := fun h => by
    rw [← permGraph6_mul, permGraph6_permH16]
  simp_rw [hstep]
  generalize permGraph6 (perm45 k) g = g' at htfk ⊢
  rcases g' with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
  by_cases h01 : e01 = true
  · subst h01
    have htf1 : ((!(e02 && e12)) && (!(e03 && e13)) && (!(e02 && e03 && e23)) && (!(e12 && e13 && e23))) = true := by
      simp only [isTF6, Bool.and_eq_true, Bool.true_and] at htfk ⊢; tauto
    have htf2 : ((!(e04 && e14)) && (!(e05 && e15)) && (!(e04 && e05 && e45)) && (!(e14 && e15 && e45))) = true := by
      simp only [isTF6, Bool.and_eq_true, Bool.true_and] at htfk ⊢; tauto
    rw [sum_fin16]
    simp only [fin16_vals, permGraph6_permH16_cases, rawK2F, slotK2F, slotK2FHalf, ↓reduceIte,
      fK2_swapXY, fK2_swapR01 _ _ _ _ _ htf1, fK2_swapR01 _ _ _ _ _ htf2]
    have h1 := sum8_k2f_half (lam_k2f (fK2 e02 e03 e12 e13 e23) : ℤ) (lam_k2f (swapK2 (fK2 e02 e03 e12 e13 e23)) : ℤ)
      e04 e05 e14 e15 e45
    have h2 := sum8_k2f_half (lam_k2f (fK2 e04 e05 e14 e15 e45) : ℤ) (lam_k2f (swapK2 (fK2 e04 e05 e14 e15 e45)) : ℤ)
      e02 e03 e12 e13 e23
    dsimp only at h1 h2
    linarith
  · have hf : e01 = false := Bool.eq_false_iff.mpr h01
    subst hf
    rw [sum_fin16]
    simp only [fin16_vals, permGraph6_permH16_cases, rawK2F, slotK2F, Bool.false_eq_true, ↓reduceIte, add_zero]

/-! #### Constraint 3: `edge_elim_exact_var` (`rawEdgeVar`) -/

def rawEdgeVar (g : Graph6) : ℤ :=
  if g.e01 then
    let a02 : ℤ := if g.e02 then 1 else 0
    let a12 : ℤ := if g.e12 then 1 else 0
    let a03 : ℤ := if g.e03 then 1 else 0
    let a13 : ℤ := if g.e13 then 1 else 0
    let e45 : ℤ := if g.e45 then 1 else 0
    let eAB : ℤ := if g.e04 && g.e15 && g.e45 then 1 else 0
    (K_CON / 39) * (1 - a02 - a12) * (1 - a03 - a13) -
      (K_CON / 8) * (1 - 2 * a02) * (1 - 2 * a13) * (e45 - 2 * eAB)
  else 0

lemma sum_rawEdgeVar_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 39 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ)) :
    ∑ v : Fin 6 → V, rawEdgeVar (graph6Of G v) ≤ 0 := by
  rw [← Fintype.sum_equiv (equivFin6R2 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hr : G.Adj r.1 r.2
  · have hdp := two_mul_deg_lt_of_min_pos G hcf hn (by norm_num) hmin r.1
    have hdq := two_mul_deg_lt_of_min_pos G hcf hn (by norm_num) hmin r.2
    have hvar := edge_elim_exact_var_bound G hcf hn hmin hr hdp hdq
    set D0 : ℤ := ((Finset.univ.filter (G.Adj r.1)).card : ℤ)
    set D1 : ℤ := ((Finset.univ.filter (G.Adj r.2)).card : ℤ)
    set N : ℤ := (Fintype.card V : ℤ)
    set E : ℤ := (G.edgeSet.ncard : ℤ)
    set EAB : ℤ := ((∑ x ∈ Finset.univ.filter (G.Adj r.1),
      ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℤ)
    have hdeg_sum : ∀ u : V, (∑ x : V, if decide (G.Adj u x) then (1 : ℤ) else 0) =
        ((Finset.univ.filter (G.Adj u)).card : ℤ) := fun u => by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun x _ => by by_cases h : G.Adj u x <;> simp [h]
    have hsum_w : (∑ w0 : V, (1 - (if decide (G.Adj r.1 w0) then (1 : ℤ) else 0) -
        (if decide (G.Adj r.2 w0) then (1 : ℤ) else 0))) = N - D0 - D1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hdeg_sum, hdeg_sum]
    have hsum_d0 : (∑ w0 : V, (1 - 2 * (if decide (G.Adj r.1 w0) then (1 : ℤ) else 0))) = N - 2 * D0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hdeg_sum]
    have hsum_d1 : (∑ w1 : V, (1 - 2 * (if decide (G.Adj r.2 w1) then (1 : ℤ) else 0))) = N - 2 * D1 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hdeg_sum]
    have hsum_xy : (∑ x : V, ∑ y : V, ((if decide (G.Adj x y) then (1 : ℤ) else 0) -
        2 * (if decide (G.Adj r.1 x) && decide (G.Adj r.2 y) && decide (G.Adj x y) then (1 : ℤ) else 0))) =
        2 * E - 2 * EAB := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2E : (∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0) = 2 * E := by
        have h1 := twice_edgeSet_ncard G
        have h2 : ∑ x : V, ((Finset.univ.filter (G.Adj x)).card : ℤ) =
            ∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun x _ => (hdeg_sum x).symm
        rw [← h2]; dsimp only [E]; exact_mod_cast h1.symm
      have heAB : (∑ x : V, ∑ y : V,
          if decide (G.Adj r.1 x) && decide (G.Adj r.2 y) && decide (G.Adj x y) then (1 : ℤ) else 0) = EAB := by
        dsimp only [EAB]; push_cast; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : G.Adj r.1 x
        · simp only [hx, decide_true, Bool.true_and, ↓reduceIte, Finset.card_filter]
          push_cast; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by by_cases hy : G.Adj r.2 y <;> by_cases hxy : G.Adj x y <;> simp [hy, hxy]
        · simp [hx]
      rw [h2E, heAB]
    have htot : ∑ w : V × V, ∑ p : V × V, rawEdgeVar (graph6Of G (equivFin6R2 V (r, w, p))) =
        (K_CON / 39) * (N - D0 - D1) ^ 2 * N ^ 2 -
          (K_CON / 8) * (N - 2 * D0) * (N - 2 * D1) * (2 * E - 2 * EAB) := by
      have hrew : ∀ w : V × V, ∑ p : V × V, rawEdgeVar (graph6Of G (equivFin6R2 V (r, w, p))) =
          ((K_CON / 39) * (1 - (if decide (G.Adj r.1 w.1) then (1 : ℤ) else 0) -
              (if decide (G.Adj r.2 w.1) then (1 : ℤ) else 0)) *
            (1 - (if decide (G.Adj r.1 w.2) then (1 : ℤ) else 0) -
              (if decide (G.Adj r.2 w.2) then (1 : ℤ) else 0))) * N ^ 2 -
          ((K_CON / 8) * (1 - 2 * (if decide (G.Adj r.1 w.1) then (1 : ℤ) else 0)) *
            (1 - 2 * (if decide (G.Adj r.2 w.2) then (1 : ℤ) else 0))) * (2 * E - 2 * EAB) := by
        intro w
        rw [Fintype.sum_prod_type]
        have hstep : ∀ x y : V, rawEdgeVar (graph6Of G (equivFin6R2 V (r, w, x, y))) =
            ((K_CON / 39) * (1 - (if decide (G.Adj r.1 w.1) then (1 : ℤ) else 0) -
                (if decide (G.Adj r.2 w.1) then (1 : ℤ) else 0)) *
              (1 - (if decide (G.Adj r.1 w.2) then (1 : ℤ) else 0) -
                (if decide (G.Adj r.2 w.2) then (1 : ℤ) else 0))) * 1 -
            ((K_CON / 8) * (1 - 2 * (if decide (G.Adj r.1 w.1) then (1 : ℤ) else 0)) *
              (1 - 2 * (if decide (G.Adj r.2 w.2) then (1 : ℤ) else 0))) *
              ((if decide (G.Adj x y) then (1 : ℤ) else 0) -
                2 * (if decide (G.Adj r.1 x) && decide (G.Adj r.2 y) && decide (G.Adj x y) then (1 : ℤ) else 0)) := by
          intro x y; dsimp only [rawEdgeVar, graph6Of]
          have hrt : decide (G.Adj r.1 r.2) = true := decide_eq_true hr
          simp only [equivFin6R2_apply, hrt, ↓reduceIte]; ring
        simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_xy]
        have h1s : (∑ _x : V, ∑ _y : V, (1 : ℤ)) = N ^ 2 := by simp [N, sq]
        rw [h1s]
      simp_rw [hrew, Finset.sum_sub_distrib, Fintype.sum_prod_type, ← Finset.sum_mul]
      have h1 : (∑ w0 : V, ∑ w1 : V, (K_CON / 39) *
          (1 - (if decide (G.Adj r.1 w0) then (1 : ℤ) else 0) - (if decide (G.Adj r.2 w0) then (1 : ℤ) else 0)) *
          (1 - (if decide (G.Adj r.1 w1) then (1 : ℤ) else 0) - (if decide (G.Adj r.2 w1) then (1 : ℤ) else 0))) =
          (K_CON / 39) * (N - D0 - D1) ^ 2 := by
        simp_rw [← Finset.mul_sum, hsum_w, ← Finset.sum_mul, ← Finset.mul_sum, hsum_w]; ring
      have h2 : (∑ w0 : V, ∑ w1 : V, (K_CON / 8) *
          (1 - 2 * (if decide (G.Adj r.1 w0) then (1 : ℤ) else 0)) *
          (1 - 2 * (if decide (G.Adj r.2 w1) then (1 : ℤ) else 0))) =
          (K_CON / 8) * (N - 2 * D0) * (N - 2 * D1) := by
        simp_rw [← Finset.mul_sum, hsum_d1, ← Finset.sum_mul, ← Finset.mul_sum, hsum_d0]
      rw [h1, h2]
    rw [htot]
    have hK39 : (K_CON / 39 : ℤ) = 60000 := rfl
    have hK8 : (K_CON / 8 : ℤ) = 292500 := rfl
    rw [hK39, hK8]
    have hq : (((60000 : ℤ) * (N - D0 - D1) ^ 2 * N ^ 2 -
        (292500 : ℤ) * (N - 2 * D0) * (N - 2 * D1) * (2 * E - 2 * EAB) : ℤ) : ℚ) ≤ 0 := by
      have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_left hvar (show (0 : ℚ) ≤ (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 4 by dsimp only [K_CON]; positivity)
      have hl : (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 4 *
          ((1 - ((Finset.univ.filter (G.Adj r.1)).card : ℚ) / (Fintype.card V : ℚ) -
            ((Finset.univ.filter (G.Adj r.2)).card : ℚ) / (Fintype.card V : ℚ)) ^ 2 * (1 / 39 : ℚ)) =
          (60000 : ℚ) * ((N : ℚ) - (D0 : ℚ) - (D1 : ℚ)) ^ 2 * (N : ℚ) ^ 2 := by
        dsimp only [K_CON, N, D0, D1]; push_cast; field_simp [ne_of_gt hn_pos]; ring
      have hr' : (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 4 *
          ((1 / 2 - ((Finset.univ.filter (G.Adj r.1)).card : ℚ) / (Fintype.card V : ℚ)) *
           (1 / 2 - ((Finset.univ.filter (G.Adj r.2)).card : ℚ) / (Fintype.card V : ℚ)) *
           ((G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 -
            ((∑ x ∈ Finset.univ.filter (G.Adj r.1), ((Finset.univ.filter (G.Adj r.2)).filter (G.Adj x)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2)) =
          (292500 : ℚ) * ((N : ℚ) - 2 * (D0 : ℚ)) * ((N : ℚ) - 2 * (D1 : ℚ)) * (2 * (E : ℚ) - 2 * (EAB : ℚ)) := by
        dsimp only [K_CON, N, D0, D1, E, EAB]; push_cast; field_simp [ne_of_gt hn_pos]; ring
      rw [hl, hr'] at hmul; push_cast; linarith
    exact_mod_cast hq
  · simp [rawEdgeVar, graph6Of, equivFin6R2, hr]

def slotEdgeVarHalf (e02 e03 e12 e13 e04 e05 e14 e15 e45 : Bool) : ℤ :=
  let a02 : ℤ := if e02 then 1 else 0
  let a12 : ℤ := if e12 then 1 else 0
  let a03 : ℤ := if e03 then 1 else 0
  let a13 : ℤ := if e13 then 1 else 0
  let sw0 : ℤ := 1 - a02 - a12
  let sw1 : ℤ := 1 - a03 - a13
  let Fw : ℤ := (1 - 2 * a02) * (1 - 2 * a13) + (1 - 2 * a03) * (1 - 2 * a12)
  let e_int : ℤ := (if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0)
  8 * sw0 * sw1 * (K_CON / 39) - (if e45 then Fw * (K_CON / 2) * (1 - e_int) else 0)

def slotEdgeVar (g : Graph6) : ℤ :=
  if g.e01 then
    slotEdgeVarHalf g.e02 g.e03 g.e12 g.e13 g.e04 g.e05 g.e14 g.e15 g.e45 +
    slotEdgeVarHalf g.e04 g.e05 g.e14 g.e15 g.e02 g.e03 g.e12 g.e13 g.e23
  else 0

lemma sum2_var_edge (e04 e05 e14 e15 e45 : Bool) :
    let q (x04 x15 : Bool) : ℤ := (if e45 then 1 else 0) - 2 * (if x04 && x15 && e45 then 1 else 0)
    (q e04 e15 + q e05 e14 = if e45 then 2 * (1 - ((if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0))) else 0) ∧
    (q e14 e05 + q e15 e04 = if e45 then 2 * (1 - ((if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0))) else 0) := by
  dsimp only
  cases e45 <;> cases e04 <;> cases e15 <;> cases e05 <;> cases e14 <;> decide

lemma sum8_var_half (e02 e03 e12 e13 : Bool) (q0 q1 q2 q3 Q : ℤ) (hq01 : q0 + q1 = Q) (hq23 : q2 + q3 = Q) :
    let a02 : ℤ := if e02 then 1 else 0
    let a12 : ℤ := if e12 then 1 else 0
    let a03 : ℤ := if e03 then 1 else 0
    let a13 : ℤ := if e13 then 1 else 0
    let term (x02 x12 x03 x13 q : ℤ) : ℤ :=
      (K_CON / 39) * (1 - x02 - x12) * (1 - x03 - x13) - (K_CON / 8) * (1 - 2 * x02) * (1 - 2 * x13) * q
    term a02 a12 a03 a13 q0 + term a02 a12 a03 a13 q1 +
    term a03 a13 a02 a12 q0 + term a03 a13 a02 a12 q1 +
    term a12 a02 a13 a03 q2 + term a12 a02 a13 a03 q3 +
    term a13 a03 a12 a02 q2 + term a13 a03 a12 a02 q3 =
    8 * (1 - a02 - a12) * (1 - a03 - a13) * (K_CON / 39) -
      ((1 - 2 * a02) * (1 - 2 * a13) + (1 - 2 * a03) * (1 - 2 * a12)) * (K_CON / 4) * Q := by
  dsimp only [K_CON]
  have : q1 = Q - q0 := by linarith
  have : q3 = Q - q2 := by linarith
  subst ‹q1 = Q - q0› ‹q3 = Q - q2›
  ring

lemma sym6_rawEdgeVar_eq (g : Graph6) :
    sym6 rawEdgeVar g = ∑ k : Fin 45, slotEdgeVar (permGraph6 (perm45 k) g) := by
  dsimp only [sym6]
  rw [sum_perm6_eq_sum45]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstep : ∀ h : Fin 16, rawEdgeVar (permGraph6 (perm45 k * permH16 h) g) =
      rawEdgeVar (permGraph6P (permH16P h.1) (permGraph6 (perm45 k) g)) := fun h => by
    rw [← permGraph6_mul, permGraph6_permH16]
  simp_rw [hstep]
  generalize permGraph6 (perm45 k) g = g'
  rcases g' with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
  by_cases h01 : e01 = true
  · subst h01
    rw [sum_fin16]
    simp only [fin16_vals, permGraph6_permH16_cases, rawEdgeVar, slotEdgeVar, slotEdgeVarHalf, ↓reduceIte]
    obtain ⟨h1a, h1b⟩ := sum2_var_edge e04 e05 e14 e15 e45
    obtain ⟨h2a, h2b⟩ := sum2_var_edge e02 e03 e12 e13 e23
    have s1 := sum8_var_half e02 e03 e12 e13 _ _ _ _ _ h1a h1b
    have s2 := sum8_var_half e04 e05 e14 e15 _ _ _ _ _ h2a h2b
    dsimp only [K_CON] at s1 s2 ⊢
    have hmul2 : ∀ a b : ℤ, a * (2340000 / 4) * (2 * b) = a * (2340000 / 2) * b := fun a b => by ring
    cases e45 <;> cases e23 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, hmul2] at s1 s2 ⊢ <;> linarith
  · have hf : e01 = false := Bool.eq_false_iff.mpr h01
    subst hf
    rw [sum_fin16]
    simp only [fin16_vals, permGraph6_permH16_cases, rawEdgeVar, slotEdgeVar, Bool.false_eq_true, ↓reduceIte, add_zero]

/-! #### Constraint 4: `e2cut` (`rawE2Cut`) -/

def rawE2CutSingle (c1 cs2 : ℤ) (w : Fin 15 → ℕ) (g : Graph6) : ℤ :=
  if g.e01 then 0 else
    let fi := fE2 g.e02 g.e03 g.e12 g.e13 g.e23
    let u4 : Bool := g.e04 || g.e14
    let u5 : Bool := g.e05 || g.e15
    let s2 : ℤ := (if u4 then 1 else -1) * (if u5 then 1 else -1)
    let e45 : ℤ := if g.e45 then 1 else 0
    let cut45 : ℤ := if g.e45 && u4 && !u5 then 1 else 0
    (w fi : ℤ) * (c1 + cs2 * s2 - (K_CON / 2) * e45 + K_CON * cut45)

lemma sum_rawE2CutSingle_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    {p1 al : ℚ} (hal : 0 < al)
    (hpmax : (G.edgeSet.ncard : ℚ) ≤ p1 * (Fintype.card V : ℚ) ^ 2)
    (hmin : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (1 / 39 : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (c1 cs2 : ℤ)
    (hc1 : (c1 : ℚ) = (K_CON : ℚ) * ((1 / 39 : ℚ) * (2 + 2 * al) - (al / 2) * p1))
    (hcs2 : (cs2 : ℚ) = (K_CON : ℚ) * ((1 / 39 : ℚ) * (2 + 2 / al) - (1 / (2 * al)) * p1))
    (w : Fin 15 → ℕ) :
    ∑ v : Fin 6 → V, rawE2CutSingle c1 cs2 w (graph6Of G v) ≤ 0 := by
  rw [← Fintype.sum_equiv (equivFin6R2 V) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun r _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hr : G.Adj r.1 r.2
  · simp [rawE2CutSingle, graph6Of, equivFin6R2, hr]
  · refine Finset.sum_nonpos fun z _ => ?_
    set fi := fE2 (decide (G.Adj r.1 z.1)) (decide (G.Adj r.1 z.2))
      (decide (G.Adj r.2 z.1)) (decide (G.Adj r.2 z.2)) (decide (G.Adj z.1 z.2))
    let U : Finset V := Finset.univ.filter fun x => G.Adj r.1 x ∨ G.Adj r.2 x
    let W : Finset V := Finset.univ \ U
    have hcut := cut_poly_of_subset G hn hal hpmax hmin U
    have hu_iff : ∀ x : V, (decide (G.Adj r.1 x) || decide (G.Adj r.2 x)) = true ↔ x ∈ U := fun x => by
      simp [U]
    have hsum_s : (∑ x : V, if decide (G.Adj r.1 x) || decide (G.Adj r.2 x) then (1 : ℤ) else -1) =
        2 * (U.card : ℤ) - (Fintype.card V : ℤ) := by
      have hd : Disjoint U W := Finset.sdiff_disjoint.symm
      have hun : U ∪ W = Finset.univ := by ext x; simp [W]
      have hs : (∑ x : V, if decide (G.Adj r.1 x) || decide (G.Adj r.2 x) then (1 : ℤ) else -1) =
          ∑ x ∈ U ∪ W, if decide (G.Adj r.1 x) || decide (G.Adj r.2 x) then (1 : ℤ) else -1 := by rw [hun]
      rw [hs, Finset.sum_union hd]
      have h1 : (∑ x ∈ U, if decide (G.Adj r.1 x) || decide (G.Adj r.2 x) then (1 : ℤ) else -1) = (U.card : ℤ) := by
        calc ∑ x ∈ U, _ = ∑ _x ∈ U, (1 : ℤ) := Finset.sum_congr rfl fun x hx => by simp [(hu_iff x).mpr hx]
          _ = (U.card : ℤ) := by simp
      have h2 : (∑ x ∈ W, if decide (G.Adj r.1 x) || decide (G.Adj r.2 x) then (1 : ℤ) else -1) = -(W.card : ℤ) := by
        calc ∑ x ∈ W, _ = ∑ _x ∈ W, (-1 : ℤ) := Finset.sum_congr rfl fun x hx => by
              have hnu : x ∉ U := (Finset.mem_sdiff.mp hx).2
              have hf : (decide (G.Adj r.1 x) || decide (G.Adj r.2 x)) = false :=
                Bool.eq_false_iff.mpr fun ht => hnu ((hu_iff x).mp ht)
              simp [hf]
          _ = -(W.card : ℤ) := by simp
      have hWcard : (W.card : ℤ) = (Fintype.card V : ℤ) - (U.card : ℤ) := by
        have hc : W.card + U.card = Fintype.card V := by
          rw [add_comm, ← Finset.card_union_of_disjoint hd, hun, Finset.card_univ]
        have hcz : (W.card : ℤ) + (U.card : ℤ) = (Fintype.card V : ℤ) := by exact_mod_cast hc
        linarith
      rw [h1, h2, hWcard]; ring
    have h2E : (∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
      have h1 := twice_edgeSet_ncard G
      have h2 : ∑ x : V, ((Finset.univ.filter (G.Adj x)).card : ℤ) =
          ∑ x : V, ∑ y : V, if decide (G.Adj x y) then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
      rw [← h2]; exact_mod_cast h1.symm
    have hsum_cut : (∑ x : V, ∑ y : V,
        if decide (G.Adj x y) && (decide (G.Adj r.1 x) || decide (G.Adj r.2 x)) &&
          !(decide (G.Adj r.1 y) || decide (G.Adj r.2 y)) then (1 : ℤ) else 0) =
        ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℤ) := by
      push_cast; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : G.Adj r.1 x ∨ G.Adj r.2 x
      · have hxt : (decide (G.Adj r.1 x) || decide (G.Adj r.2 x)) = true := by simp [hx]
        simp only [hx, ↓reduceIte, hxt, Bool.and_true, Finset.card_filter]
        push_cast
        have hWsum : ∑ y ∈ W, (if G.Adj x y then (1 : ℤ) else 0) =
            ∑ y : V, if y ∈ W then (if G.Adj x y then (1 : ℤ) else 0) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hWsum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : G.Adj r.1 y ∨ G.Adj r.2 y
        · have hyt : (decide (G.Adj r.1 y) || decide (G.Adj r.2 y)) = true := by simp [hy]
          have hnw : y ∉ W := by simp [W, U, hy]
          simp [hyt, hnw]
        · have hyf : (decide (G.Adj r.1 y) || decide (G.Adj r.2 y)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
          have hw : y ∈ W := by simp [W, U, hy]
          by_cases hxy : G.Adj x y <;> simp [hyf, hw, hxy]
      · have hxf : (decide (G.Adj r.1 x) || decide (G.Adj r.2 x)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp [hx, hxf]
    have hinner : ∑ p : V × V, rawE2CutSingle c1 cs2 w (graph6Of G (equivFin6R2 V (r, z, p))) =
        (w fi : ℤ) * (c1 * (Fintype.card V : ℤ) ^ 2 +
          cs2 * (2 * (U.card : ℤ) - (Fintype.card V : ℤ)) ^ 2 -
          K_CON * (G.edgeSet.ncard : ℤ) +
          K_CON * ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℤ)) := by
      rw [Fintype.sum_prod_type]
      have hrew : ∀ x y : V, rawE2CutSingle c1 cs2 w (graph6Of G (equivFin6R2 V (r, z, x, y))) =
          ((w fi : ℤ) * c1) * 1 +
          ((w fi : ℤ) * cs2) * ((if decide (G.Adj r.1 x) || decide (G.Adj r.2 x) then (1 : ℤ) else -1) *
            (if decide (G.Adj r.1 y) || decide (G.Adj r.2 y) then (1 : ℤ) else -1)) -
          ((w fi : ℤ) * (K_CON / 2)) * (if decide (G.Adj x y) then (1 : ℤ) else 0) +
          ((w fi : ℤ) * K_CON) * (if decide (G.Adj x y) && (decide (G.Adj r.1 x) || decide (G.Adj r.2 x)) &&
            !(decide (G.Adj r.1 y) || decide (G.Adj r.2 y)) then (1 : ℤ) else 0) := by
        intro x y; dsimp only [rawE2CutSingle, graph6Of, fi]
        have hrf : decide (G.Adj r.1 r.2) = false := decide_eq_false hr
        simp only [equivFin6R2_apply, hrf, Bool.false_eq_true, ↓reduceIte]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hsum_s, ← Finset.sum_mul, hsum_s, ← sq, h2E, hsum_cut]
      have h1s : (∑ _x : V, ∑ _y : V, (1 : ℤ)) = (Fintype.card V : ℤ) ^ 2 := by simp [sq]
      rw [h1s]; dsimp only [K_CON]; ring
    rw [hinner]
    have hq_nonpos : ((c1 * (Fintype.card V : ℤ) ^ 2 +
        cs2 * (2 * (U.card : ℤ) - (Fintype.card V : ℤ)) ^ 2 -
        K_CON * (G.edgeSet.ncard : ℤ) +
        K_CON * ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℤ) : ℤ) : ℚ) ≤ 0 := by
      have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
      dsimp only at hcut
      have hmul := mul_le_mul_of_nonneg_left hcut (show (0 : ℚ) ≤ (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 2 by dsimp only [K_CON]; positivity)
      push_cast; rw [hc1, hcs2]
      have hgoal : (K_CON : ℚ) * ((1 / 39 : ℚ) * (2 + 2 * al) - al / 2 * p1) * (Fintype.card V : ℚ) ^ 2 +
          (K_CON : ℚ) * ((1 / 39 : ℚ) * (2 + 2 / al) - 1 / (2 * al) * p1) * (2 * (U.card : ℚ) - (Fintype.card V : ℚ)) ^ 2 -
          (K_CON : ℚ) * (G.edgeSet.ncard : ℚ) +
          (K_CON : ℚ) * (∑ x ∈ U, ((W.filter (G.Adj x)).card : ℚ)) =
          (K_CON : ℚ) * (Fintype.card V : ℚ) ^ 2 *
            ((1 / 39 : ℚ) * ((2 + 2 * al) + (2 + 2 / al) * (2 * ((U.card : ℚ) / (Fintype.card V : ℚ)) - 1) ^ 2) -
              ((G.edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 -
                ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℚ) / (Fintype.card V : ℚ) ^ 2 +
                (al / 2 + (2 * ((U.card : ℚ) / (Fintype.card V : ℚ)) - 1) ^ 2 / (2 * al)) * p1)) := by
        push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt hal]; ring
      linarith
    have hz_nonpos : c1 * (Fintype.card V : ℤ) ^ 2 +
        cs2 * (2 * (U.card : ℤ) - (Fintype.card V : ℤ)) ^ 2 -
        K_CON * (G.edgeSet.ncard : ℤ) +
        K_CON * ((∑ x ∈ U, (W.filter (G.Adj x)).card : ℕ) : ℤ) ≤ 0 := by exact_mod_cast hq_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz_nonpos

def rawE2Cut (C1 Cs2 : Fin 15 → ℤ) (w_tot : Fin 15 → ℕ) (g : Graph6) : ℤ :=
  if g.e01 then 0 else
    let fi := fE2 g.e02 g.e03 g.e12 g.e13 g.e23
    let u4 : Bool := g.e04 || g.e14
    let u5 : Bool := g.e05 || g.e15
    let s2 : ℤ := (if u4 then 1 else -1) * (if u5 then 1 else -1)
    let e45 : ℤ := if g.e45 then 1 else 0
    let cut45 : ℤ := if g.e45 && u4 && !u5 then 1 else 0
    C1 fi + Cs2 fi * s2 - (w_tot fi : ℤ) * (K_CON / 2) * e45 + (w_tot fi : ℤ) * K_CON * cut45

def slotE2CutHalf (C1 Cs2 : Fin 15 → ℤ) (w_tot : Fin 15 → ℕ)
    (e02 e03 e12 e13 e23 e04 e05 e14 e15 e45 : Bool) : ℤ :=
  let fi := fE2 e02 e03 e12 e13 e23
  let fi' := swapE2 fi
  let u4 : Bool := e04 || e14
  let u5 : Bool := e05 || e15
  let s2 : ℤ := (if u4 then 1 else -1) * (if u5 then 1 else -1)
  let same : ℤ := if e45 && (u4 == u5) then 1 else 0
  4 * (C1 fi + C1 fi') + 4 * (Cs2 fi + Cs2 fi') * s2 -
    2 * ((w_tot fi : ℤ) + (w_tot fi' : ℤ)) * K_CON * same

def slotE2Cut (C1 Cs2 : Fin 15 → ℤ) (w_tot : Fin 15 → ℕ) (g : Graph6) : ℤ :=
  if g.e01 then 0 else
    slotE2CutHalf C1 Cs2 w_tot g.e02 g.e03 g.e12 g.e13 g.e23 g.e04 g.e05 g.e14 g.e15 g.e45 +
    slotE2CutHalf C1 Cs2 w_tot g.e04 g.e05 g.e14 g.e15 g.e45 g.e02 g.e03 g.e12 g.e13 g.e23

lemma sum8_e2cut_half (c1a c1b cs2a cs2b wa wb : ℤ) (u4 u5 e45 : Bool) :
    let t (c1 cs2 w : ℤ) (x y : Bool) : ℤ :=
      c1 + cs2 * ((if x then 1 else -1) * (if y then 1 else -1)) -
        w * (K_CON / 2) * (if e45 then 1 else 0) + w * K_CON * (if e45 && x && !y then 1 else 0)
    t c1a cs2a wa u4 u5 + t c1a cs2a wa u5 u4 + t c1a cs2a wa u4 u5 + t c1a cs2a wa u5 u4 +
    t c1b cs2b wb u4 u5 + t c1b cs2b wb u5 u4 + t c1b cs2b wb u4 u5 + t c1b cs2b wb u5 u4 =
    4 * (c1a + c1b) + 4 * (cs2a + cs2b) * ((if u4 then 1 else -1) * (if u5 then 1 else -1)) -
      2 * (wa + wb) * K_CON * (if e45 && (u4 == u5) then 1 else 0) := by
  dsimp only [K_CON]
  cases e45 <;> cases u4 <;> cases u5 <;> simp <;> ring

lemma sym6_rawE2Cut_eq (C1 Cs2 : Fin 15 → ℤ) (w_tot : Fin 15 → ℕ) (g : Graph6) (htf : isTF6 g = true) :
    sym6 (rawE2Cut C1 Cs2 w_tot) g = ∑ k : Fin 45, slotE2Cut C1 Cs2 w_tot (permGraph6 (perm45 k) g) := by
  dsimp only [sym6]
  rw [sum_perm6_eq_sum45]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htfk : isTF6 (permGraph6 (perm45 k) g) = true := isTF6_permGraph6 _ _ htf
  have hstep : ∀ h : Fin 16, rawE2Cut C1 Cs2 w_tot (permGraph6 (perm45 k * permH16 h) g) =
      rawE2Cut C1 Cs2 w_tot (permGraph6P (permH16P h.1) (permGraph6 (perm45 k) g)) := fun h => by
    rw [← permGraph6_mul, permGraph6_permH16]
  simp_rw [hstep]
  generalize permGraph6 (perm45 k) g = g' at htfk ⊢
  rcases g' with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
  by_cases h01 : e01 = true
  · subst h01
    rw [sum_fin16]
    simp only [fin16_vals, permGraph6_permH16_cases, rawE2Cut, slotE2Cut, ↓reduceIte, add_zero]
  · have hf : e01 = false := Bool.eq_false_iff.mpr h01
    subst hf
    have htf1 : ((!(e02 && e03 && e23)) && (!(e12 && e13 && e23))) = true := by
      simp only [isTF6, Bool.and_eq_true] at htfk ⊢; tauto
    have htf2 : ((!(e04 && e05 && e45)) && (!(e14 && e15 && e45))) = true := by
      simp only [isTF6, Bool.and_eq_true] at htfk ⊢; tauto
    rw [sum_fin16]
    simp only [fin16_vals, permGraph6_permH16_cases, rawE2Cut, slotE2Cut, slotE2CutHalf, Bool.false_eq_true, ↓reduceIte,
      fE2_swapXY, fE2_swapR01 _ _ _ _ _ htf1, fE2_swapR01 _ _ _ _ _ htf2]
    have hc14 : (e14 || e04) = (e04 || e14) := Bool.or_comm e14 e04
    have hc15 : (e15 || e05) = (e05 || e15) := Bool.or_comm e15 e05
    have hc12 : (e12 || e02) = (e02 || e12) := Bool.or_comm e12 e02
    have hc13 : (e13 || e03) = (e03 || e13) := Bool.or_comm e13 e03
    rw [hc14, hc15, hc12, hc13]
    have h1 := sum8_e2cut_half (C1 (fE2 e02 e03 e12 e13 e23)) (C1 (swapE2 (fE2 e02 e03 e12 e13 e23)))
      (Cs2 (fE2 e02 e03 e12 e13 e23)) (Cs2 (swapE2 (fE2 e02 e03 e12 e13 e23)))
      (w_tot (fE2 e02 e03 e12 e13 e23) : ℤ) (w_tot (swapE2 (fE2 e02 e03 e12 e13 e23)) : ℤ)
      (e04 || e14) (e05 || e15) e45
    have h2 := sum8_e2cut_half (C1 (fE2 e04 e05 e14 e15 e45)) (C1 (swapE2 (fE2 e04 e05 e14 e15 e45)))
      (Cs2 (fE2 e04 e05 e14 e15 e45)) (Cs2 (swapE2 (fE2 e04 e05 e14 e15 e45)))
      (w_tot (fE2 e04 e05 e14 e15 e45) : ℤ) (w_tot (swapE2 (fE2 e04 e05 e14 e15 e45)) : ℤ)
      (e02 || e12) (e03 || e13) e23
    dsimp only at h1 h2
    linarith

end

end Erdos128Flag6
