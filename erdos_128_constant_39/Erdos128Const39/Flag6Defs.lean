module

public import Erdos128Const39.Erdos128Base
public import Erdos128Const39.Flag6DefsInit

@[expose] public section

namespace Erdos128Flag6

noncomputable section

lemma lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.blt_eq.mp h

lemma le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h

lemma gt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have h1 : Nat.ble a b = true := Nat.ble_eq.mpr (Nat.not_lt.mp hle)
  rw [h] at h1; cases h1

lemma nat_beq_eq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

lemma Graph6.ext {a b : Graph6}
    (h01 : a.e01 = b.e01) (h02 : a.e02 = b.e02) (h03 : a.e03 = b.e03) (h04 : a.e04 = b.e04) (h05 : a.e05 = b.e05)
    (h12 : a.e12 = b.e12) (h13 : a.e13 = b.e13) (h14 : a.e14 = b.e14) (h15 : a.e15 = b.e15)
    (h23 : a.e23 = b.e23) (h24 : a.e24 = b.e24) (h25 : a.e25 = b.e25)
    (h34 : a.e34 = b.e34) (h35 : a.e35 = b.e35) (h45 : a.e45 = b.e45) : a = b := by
  cases a; cases b
  cases h01; cases h02; cases h03; cases h04; cases h05
  cases h12; cases h13; cases h14; cases h15; cases h23
  cases h24; cases h25; cases h34; cases h35; cases h45; rfl

lemma fin6_lt3_mem (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
    (i, j, k) ∈ ([(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
      (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)] :
      List (Fin 6 × Fin 6 × Fin 6)) := by
  revert i j k hij hjk; decide

lemma fin4_lt3_mem (a b c : Fin 4) (hab : a < b) (hbc : b < c) :
    (a, b, c) ∈ ([(0,1,2),(0,1,3),(0,2,3),(1,2,3)] : List (Fin 4 × Fin 4 × Fin 4)) := by
  revert a b c hab hbc; decide

lemma beqB_eq_true {a b : Bool} (h : beqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

lemma Graph6.eq_of_eqb {a b : Graph6} (h : a.eqb b = true) : a = b := by
  rcases a with ⟨a01,a02,a03,a04,a05,a12,a13,a14,a15,a23,a24,a25,a34,a35,a45⟩
  rcases b with ⟨b01,b02,b03,b04,b05,b12,b13,b14,b15,b23,b24,b25,b34,b35,b45⟩
  simp only [Graph6.eqb, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01,h02⟩,h03⟩,h04⟩,h05⟩,h12⟩,h13⟩,h14⟩,h15⟩,h23⟩,h24⟩,h25⟩,h34⟩,h35⟩,h45⟩
  rw [beqB_eq_true h01, beqB_eq_true h02, beqB_eq_true h03, beqB_eq_true h04, beqB_eq_true h05,
      beqB_eq_true h12, beqB_eq_true h13, beqB_eq_true h14, beqB_eq_true h15,
      beqB_eq_true h23, beqB_eq_true h24, beqB_eq_true h25,
      beqB_eq_true h34, beqB_eq_true h35, beqB_eq_true h45]

lemma Root4.eqb_eq_true_iff (a b : Root4) : a.eqb b = true ↔ a = b := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6⟩; rcases b with ⟨b1,b2,b3,b4,b5,b6⟩
  simp only [Root4.eqb, Bool.and_eq_true, Root4.mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
    exact ⟨beqB_eq_true h1, beqB_eq_true h2, beqB_eq_true h3, beqB_eq_true h4, beqB_eq_true h5, beqB_eq_true h6⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hb : ∀ x : Bool, beqB x x = true := fun x => by cases x <;> rfl
    simp [hb]

def adj6 (g : Graph6) (i j : Fin 6) : Bool := adj6N g i.1 j.1

lemma adj6_symm (g : Graph6) (i j : Fin 6) : adj6 g i j = adj6 g j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma adj6_irrefl (g : Graph6) (i : Fin 6) : adj6 g i i = false := by
  fin_cases i <;> rfl

def permGraph6 (σ : Equiv.Perm (Fin 6)) (g : Graph6) : Graph6 :=
  ⟨adj6 g (σ 0) (σ 1), adj6 g (σ 0) (σ 2), adj6 g (σ 0) (σ 3), adj6 g (σ 0) (σ 4), adj6 g (σ 0) (σ 5),
   adj6 g (σ 1) (σ 2), adj6 g (σ 1) (σ 3), adj6 g (σ 1) (σ 4), adj6 g (σ 1) (σ 5),
   adj6 g (σ 2) (σ 3), adj6 g (σ 2) (σ 4), adj6 g (σ 2) (σ 5),
   adj6 g (σ 3) (σ 4), adj6 g (σ 3) (σ 5), adj6 g (σ 4) (σ 5)⟩

lemma adj6_permGraph6 (σ : Equiv.Perm (Fin 6)) (g : Graph6) (i j : Fin 6) :
    adj6 (permGraph6 σ g) i j = adj6 g (σ i) (σ j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact adj6_symm g _ _ | exact (adj6_irrefl g _).symm

lemma permGraph6_mul (σ τ : Equiv.Perm (Fin 6)) (g : Graph6) :
    permGraph6 σ (permGraph6 τ g) = permGraph6 (τ * σ) g := by
  apply Graph6.ext <;> exact adj6_permGraph6 τ g _ _

lemma permGraph6_one (g : Graph6) : permGraph6 1 g = g := by
  rcases g with ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩; rfl

lemma Perm6.apply_lt (p : Perm6) (hp : p.isBij = true) (i : Fin 6) : p.apply i.1 < 6 := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5⟩
  simp only [Perm6.isBij, Bool.and_eq_true, Nat.blt_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  fin_cases i <;> assumption

lemma Perm6.apply_inj (p : Perm6) (hp : p.isBij = true) {i j : Fin 6}
    (h : p.apply i.1 = p.apply j.1) : i = j := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5⟩
  simp only [Perm6.isBij, Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false_iff] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, h01⟩, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  fin_cases i <;> fin_cases j <;> dsimp only [Perm6.apply] at h <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

def Perm6.toEquiv (p : Perm6) (hp : p.isBij = true) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (fun i : Fin 6 => ⟨p.apply i.1, p.apply_lt hp i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => p.apply_inj hp (congrArg Fin.val h))

lemma Perm6.toEquiv_apply (p : Perm6) (hp : p.isBij = true) (i : Fin 6) :
    (p.toEquiv hp i).1 = p.apply i.1 := rfl

def Perm6.ofEquiv (σ : Equiv.Perm (Fin 6)) : Perm6 :=
  ⟨(σ 0).1, (σ 1).1, (σ 2).1, (σ 3).1, (σ 4).1, (σ 5).1⟩

lemma Perm6.ofEquiv_toEquiv (p : Perm6) (hp : p.isBij = true) :
    Perm6.ofEquiv (p.toEquiv hp) = p := by cases p; rfl

lemma permGraph6_toEquiv (p : Perm6) (hp : p.isBij = true) (g : Graph6) :
    permGraph6 (p.toEquiv hp) g = permGraph6P p g := by
  simp only [permGraph6, permGraph6P, adj6, Perm6.toEquiv_apply]; rfl

lemma Perm4.apply_lt (q : Perm4) (hq : q.isBij = true) (i : Fin 4) : q.apply i.1 < 4 := by
  rcases q with ⟨q0, q1, q2, q3⟩
  simp only [Perm4.isBij, Bool.and_eq_true, Nat.blt_eq] at hq
  rcases hq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  fin_cases i <;> assumption

lemma Perm4.apply_inj (q : Perm4) (hq : q.isBij = true) {i j : Fin 4}
    (h : q.apply i.1 = q.apply j.1) : i = j := by
  rcases q with ⟨q0, q1, q2, q3⟩
  simp only [Perm4.isBij, Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false_iff] at hq
  rcases hq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  fin_cases i <;> fin_cases j <;> dsimp only [Perm4.apply] at h <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

def Perm4.toEquiv (q : Perm4) (hq : q.isBij = true) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun i : Fin 4 => ⟨q.apply i.1, q.apply_lt hq i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => q.apply_inj hq (congrArg Fin.val h))

lemma Perm4.toEquiv_apply (q : Perm4) (hq : q.isBij = true) (i : Fin 4) :
    (q.toEquiv hq i).1 = q.apply i.1 := rfl

def Perm4.ofEquiv (q : Equiv.Perm (Fin 4)) : Perm4 :=
  ⟨(q 0).1, (q 1).1, (q 2).1, (q 3).1⟩

lemma Perm4.ofEquiv_toEquiv (q : Perm4) (hq : q.isBij = true) :
    Perm4.ofEquiv (q.toEquiv hq) = q := by cases q; rfl

lemma isTF6_of_lt (g : Graph6) (h : isTF6 g = true) {i j k : Fin 6}
    (hij : i < j) (hjk : j < k) (h1 : adj6 g i j = true) (h2 : adj6 g i k = true) (h3 : adj6 g j k = true) : False := by
  rcases g with ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩
  simp only [isTF6, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h012, h013⟩, h014⟩, h015⟩, h023⟩, h024⟩, h025⟩, h034⟩, h035⟩, h045⟩,
    h123⟩, h124⟩, h125⟩, h134⟩, h135⟩, h145⟩, h234⟩, h235⟩, h245⟩, h345⟩
  have htri : ∀ a b c : Bool, a = true → b = true → c = true → (a && b && c) = false → False := by
    intro a b c ha hb hc hf; rw [ha, hb, hc] at hf; cases hf
  have hmem := fin6_lt3_mem i j k hij hjk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact htri _ _ _ h1 h2 h3 h012
  · exact htri _ _ _ h1 h2 h3 h013
  · exact htri _ _ _ h1 h2 h3 h014
  · exact htri _ _ _ h1 h2 h3 h015
  · exact htri _ _ _ h1 h2 h3 h023
  · exact htri _ _ _ h1 h2 h3 h024
  · exact htri _ _ _ h1 h2 h3 h025
  · exact htri _ _ _ h1 h2 h3 h034
  · exact htri _ _ _ h1 h2 h3 h035
  · exact htri _ _ _ h1 h2 h3 h045
  · exact htri _ _ _ h1 h2 h3 h123
  · exact htri _ _ _ h1 h2 h3 h124
  · exact htri _ _ _ h1 h2 h3 h125
  · exact htri _ _ _ h1 h2 h3 h134
  · exact htri _ _ _ h1 h2 h3 h135
  · exact htri _ _ _ h1 h2 h3 h145
  · exact htri _ _ _ h1 h2 h3 h234
  · exact htri _ _ _ h1 h2 h3 h235
  · exact htri _ _ _ h1 h2 h3 h245
  · exact htri _ _ _ h1 h2 h3 h345

lemma isTF6_iff (g : Graph6) :
    isTF6 g = true ↔ ∀ i j k : Fin 6, ¬ (adj6 g i j = true ∧ adj6 g i k = true ∧ adj6 g j k = true) := by
  constructor
  · intro h i j k ⟨h1, h2, h3⟩
    have hij : i ≠ j := fun heq => by subst heq; rw [adj6_irrefl] at h1; cases h1
    have hik : i ≠ k := fun heq => by subst heq; rw [adj6_irrefl] at h2; cases h2
    have hjk : j ≠ k := fun heq => by subst heq; rw [adj6_irrefl] at h3; cases h3
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · exact isTF6_of_lt g h hij' hjk' h1 h2 h3
      · rcases lt_or_gt_of_ne hik with hik' | hki'
        · exact isTF6_of_lt g h hik' hkj' h2 h1 (by rwa [adj6_symm])
        · exact isTF6_of_lt g h hki' hij' (by rwa [adj6_symm]) (by rwa [adj6_symm]) h1
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · exact isTF6_of_lt g h hji' hik' (by rwa [adj6_symm]) h3 h2
      · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
        · exact isTF6_of_lt g h hjk' hki' h3 (by rwa [adj6_symm]) (by rwa [adj6_symm])
        · exact isTF6_of_lt g h hkj' hji' (by rwa [adj6_symm]) (by rwa [adj6_symm]) (by rwa [adj6_symm])
  · intro hall
    rcases g with ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩
    have htri : ∀ a b c : Fin 6, (!(adj6 ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ a b &&
        adj6 ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ a c &&
        adj6 ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ b c)) = true := by
      intro a b c
      cases h1 : adj6 ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ a b <;>
      cases h2 : adj6 ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ a c <;>
      cases h3 : adj6 ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ b c
      all_goals first | rfl | exact absurd ⟨h1, h2, h3⟩ (hall a b c)
    simp only [isTF6, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htri 0 1 2, htri 0 1 3⟩, htri 0 1 4⟩, htri 0 1 5⟩,
      htri 0 2 3⟩, htri 0 2 4⟩, htri 0 2 5⟩, htri 0 3 4⟩, htri 0 3 5⟩, htri 0 4 5⟩,
      htri 1 2 3⟩, htri 1 2 4⟩, htri 1 2 5⟩, htri 1 3 4⟩, htri 1 3 5⟩, htri 1 4 5⟩,
      htri 2 3 4⟩, htri 2 3 5⟩, htri 2 4 5⟩, htri 3 4 5⟩

lemma isTF6_permGraph6 (σ : Equiv.Perm (Fin 6)) (g : Graph6) (h : isTF6 g = true) :
    isTF6 (permGraph6 σ g) = true := by
  rw [isTF6_iff] at h ⊢
  intro i j k ⟨h1, h2, h3⟩
  rw [adj6_permGraph6] at h1 h2 h3
  exact h (σ i) (σ j) (σ k) ⟨h1, h2, h3⟩

def deg6 (g : Graph6) (i : Fin 6) : Nat :=
  ∑ j : Fin 6, if adj6 g i j then 1 else 0

lemma deg6_permGraph6 (σ : Equiv.Perm (Fin 6)) (g : Graph6) (i : Fin 6) :
    deg6 (permGraph6 σ g) i = deg6 g (σ i) := by
  dsimp only [deg6]; simp_rw [adj6_permGraph6]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

lemma deg6_0 (g : Graph6) : deg6 g 0 = (if g.e01 then 1 else 0) + (if g.e02 then 1 else 0) +
    (if g.e03 then 1 else 0) + (if g.e04 then 1 else 0) + (if g.e05 then 1 else 0) := by
  have h0 : (0 : Fin 6).1 = 0 := rfl; have h1 : (1 : Fin 6).1 = 1 := rfl
  have h2 : (2 : Fin 6).1 = 2 := rfl; have h3 : (3 : Fin 6).1 = 3 := rfl
  have h4 : (4 : Fin 6).1 = 4 := rfl; have h5 : (5 : Fin 6).1 = 5 := rfl
  simp only [deg6, Fin.sum_univ_six, adj6, h0, h1, h2, h3, h4, h5, adj6N, Bool.false_eq_true, ↓reduceIte, zero_add]

lemma deg6_1 (g : Graph6) : deg6 g 1 = (if g.e01 then 1 else 0) + (if g.e12 then 1 else 0) +
    (if g.e13 then 1 else 0) + (if g.e14 then 1 else 0) + (if g.e15 then 1 else 0) := by
  have h0 : (0 : Fin 6).1 = 0 := rfl; have h1 : (1 : Fin 6).1 = 1 := rfl
  have h2 : (2 : Fin 6).1 = 2 := rfl; have h3 : (3 : Fin 6).1 = 3 := rfl
  have h4 : (4 : Fin 6).1 = 4 := rfl; have h5 : (5 : Fin 6).1 = 5 := rfl
  simp only [deg6, Fin.sum_univ_six, adj6, h0, h1, h2, h3, h4, h5, adj6N, Bool.false_eq_true, ↓reduceIte, add_zero]

def canonG6 (i : Fin 38) : Graph6 := canonG6P i.1

lemma checkZip_sound (mkG : Nat → Graph6) :
    ∀ (start : Nat) (l : List (Perm6 × Nat)),
      checkZip mkG start l = true →
      ∀ (i : Nat), start ≤ i → i < start + l.length → isTF6 (mkG i) = true →
      ∃ σ : Equiv.Perm (Fin 6), ∃ idx : Fin 38, permGraph6 σ (mkG i) = canonG6 idx := by
  intro start l
  induction l generalizing start with
  | nil => intro _ i h1 h2 _; simp at h2; omega
  | cons hd rest ih =>
    rcases hd with ⟨p, idx⟩
    intro hok i h1 h2 htf
    simp only [checkZip, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    by_cases hi : i = start
    · subst hi
      rcases hok.1 with hf | ⟨⟨hbij, hlt⟩, heq⟩
      · rw [htf] at hf; cases hf
      · exact ⟨p.toEquiv hbij, ⟨idx, lt_of_blt hlt⟩,
          by rw [permGraph6_toEquiv, Graph6.eq_of_eqb heq]; rfl⟩
    · exact ih (start + 1) hok.2 i (by omega) (by simp only [List.length_cons] at h2; omega) htf

def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

def pack4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

def pack5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0)

lemma pack6_lt (b0 b1 b2 b3 b4 b5 : Bool) : pack6 b0 b1 b2 b3 b4 b5 < 64 := by
  revert b0 b1 b2 b3 b4 b5; decide

lemma pack5_lt (b0 b1 b2 b3 b4 : Bool) : pack5 b0 b1 b2 b3 b4 < 32 := by
  revert b0 b1 b2 b3 b4; decide

lemma pack4_lt (b0 b1 b2 b3 : Bool) : pack4 b0 b1 b2 b3 < 16 := by
  revert b0 b1 b2 b3; decide

lemma bit_pack6 (b0 b1 b2 b3 b4 b5 : Bool) :
    bit (pack6 b0 b1 b2 b3 b4 b5) 0 = b0 ∧ bit (pack6 b0 b1 b2 b3 b4 b5) 1 = b1 ∧
    bit (pack6 b0 b1 b2 b3 b4 b5) 2 = b2 ∧ bit (pack6 b0 b1 b2 b3 b4 b5) 3 = b3 ∧
    bit (pack6 b0 b1 b2 b3 b4 b5) 4 = b4 ∧ bit (pack6 b0 b1 b2 b3 b4 b5) 5 = b5 := by
  revert b0 b1 b2 b3 b4 b5; decide

lemma bit_pack4 (b0 b1 b2 b3 : Bool) :
    bit (pack4 b0 b1 b2 b3) 0 = b0 ∧ bit (pack4 b0 b1 b2 b3) 1 = b1 ∧
    bit (pack4 b0 b1 b2 b3) 2 = b2 ∧ bit (pack4 b0 b1 b2 b3) 3 = b3 := by
  revert b0 b1 b2 b3; decide

lemma nbhdPerm0P_spec (b1 b2 b3 b4 b5 : Bool) :
    let p := nbhdPerm0P (pack5 b1 b2 b3 b4 b5)
    let d := (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
             (if b4 then 1 else 0) + (if b5 then 1 else 0)
    let get (i : Nat) : Bool := match i with | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false
    get p.p1 = Nat.ble 1 d ∧ get p.p2 = Nat.ble 2 d ∧ get p.p3 = Nat.ble 3 d ∧
    get p.p4 = Nat.ble 4 d ∧ get p.p5 = Nat.ble 5 d := by
  revert b1 b2 b3 b4 b5; decide

theorem exists_canon6 (g : Graph6) (htf : isTF6 g = true) :
    ∃ σ : Equiv.Perm (Fin 6), ∃ idx : Fin 38, permGraph6 σ g = canonG6 idx := by
  obtain ⟨v0, _, hv0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6)) (deg6 g) Finset.univ_nonempty
  let σ1 : Equiv.Perm (Fin 6) := Equiv.swap 0 v0
  let g1 : Graph6 := permGraph6 σ1 g
  have htf1 : isTF6 g1 = true := isTF6_permGraph6 σ1 g htf
  have hmax1 : ∀ i : Fin 6, deg6 g1 i ≤ deg6 g1 0 := fun i => by
    change deg6 (permGraph6 σ1 g) i ≤ deg6 (permGraph6 σ1 g) 0
    rw [deg6_permGraph6, deg6_permGraph6]
    have h0 : σ1 0 = v0 := Equiv.swap_apply_left 0 v0
    rw [h0]; exact hv0 (σ1 i) (Finset.mem_univ _)
  let m5 : Nat := pack5 g1.e01 g1.e02 g1.e03 g1.e04 g1.e05
  have hm5 : m5 < 32 := pack5_lt _ _ _ _ _
  have hp2_all := List.all_eq_true.mp nbhdPerm0P_bij m5 (List.mem_range.mpr hm5)
  simp only [Bool.and_eq_true, Nat.beq_eq] at hp2_all
  let σ2 : Equiv.Perm (Fin 6) := (nbhdPerm0P m5).toEquiv hp2_all.1
  let g2 : Graph6 := permGraph6 σ2 g1
  have htf2 : isTF6 g2 = true := isTF6_permGraph6 σ2 g1 htf1
  have hσ2_0 : σ2 0 = 0 := Fin.ext hp2_all.2
  have hmax2 : ∀ i : Fin 6, deg6 g2 i ≤ deg6 g2 0 := fun i => by
    change deg6 (permGraph6 σ2 g1) i ≤ deg6 (permGraph6 σ2 g1) 0
    rw [deg6_permGraph6 σ2 g1 i, deg6_permGraph6 σ2 g1 0, hσ2_0]; exact hmax1 (σ2 i)
  have hspec := nbhdPerm0P_spec g1.e01 g1.e02 g1.e03 g1.e04 g1.e05
  have hdeg0_eq : deg6 g1 0 = (if g1.e01 then 1 else 0) + (if g1.e02 then 1 else 0) +
      (if g1.e03 then 1 else 0) + (if g1.e04 then 1 else 0) + (if g1.e05 then 1 else 0) := deg6_0 g1
  have hdeg2_0 : deg6 g2 0 = deg6 g1 0 := by
    change deg6 (permGraph6 σ2 g1) 0 = deg6 g1 0
    rw [deg6_permGraph6, hσ2_0]
  have hget : ∀ k : Nat, adj6N g1 0 k =
      (match k with | 1 => g1.e01 | 2 => g1.e02 | 3 => g1.e03 | 4 => g1.e04 | 5 => g1.e05 | _ => false) := by
    intro k; match k with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  have hg2_0 : g2.e01 = Nat.ble 1 (deg6 g2 0) ∧ g2.e02 = Nat.ble 2 (deg6 g2 0) ∧
      g2.e03 = Nat.ble 3 (deg6 g2 0) ∧ g2.e04 = Nat.ble 4 (deg6 g2 0) ∧
      g2.e05 = Nat.ble 5 (deg6 g2 0) := by
    have hpg : g2 = permGraph6P (nbhdPerm0P m5) g1 := permGraph6_toEquiv _ _ g1
    rw [hdeg2_0, hdeg0_eq, hpg]
    dsimp only [permGraph6P]; rw [hp2_all.2]
    simpa only [hget] using hspec
  suffices hfin : ∃ τ : Equiv.Perm (Fin 6), ∃ idx : Fin 38, permGraph6 τ g2 = canonG6 idx by
    rcases hfin with ⟨τ, idx, heq⟩
    refine ⟨σ1 * σ2 * τ, idx, ?_⟩
    rw [← permGraph6_mul, ← permGraph6_mul]; exact heq
  have hd_le : deg6 g2 0 ≤ 5 := by
    rw [hdeg2_0, hdeg0_eq]
    have h1 : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
    have := h1 g1.e01; have := h1 g1.e02; have := h1 g1.e03; have := h1 g1.e04; have := h1 g1.e05; omega
  generalize g2 = gx at htf2 hmax2 hg2_0 hd_le ⊢
  set d := deg6 gx 0
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hg2_0 with ⟨he01, he02, he03, he04, he05⟩
  rcases hd_cases with hd | hd | hd | hd | hd | hd
  · have hall0 : ∀ i : Fin 6, deg6 gx i = 0 := fun i => Nat.eq_zero_of_le_zero (hd ▸ hmax2 i)
    have hno : ∀ i j : Fin 6, adj6 gx i j = false := fun i j => by
      by_contra hc
      have ht : adj6 gx i j = true := Bool.eq_true_of_not_eq_false hc
      have hge : 1 ≤ deg6 gx i := by
        dsimp only [deg6]
        calc 1 = (if adj6 gx i j then 1 else 0) := by simp [ht]
          _ ≤ ∑ k : Fin 6, if adj6 gx i k then 1 else 0 :=
            Finset.single_le_sum (f := fun k : Fin 6 => if adj6 gx i k then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have := hall0 i; omega
    have hgx_e6 : gx = canonG6 ⟨0, by decide⟩ :=
      Graph6.ext (hno 0 1) (hno 0 2) (hno 0 3) (hno 0 4) (hno 0 5)
        (hno 1 2) (hno 1 3) (hno 1 4) (hno 1 5) (hno 2 3) (hno 2 4) (hno 2 5) (hno 3 4) (hno 3 5) (hno 4 5)
    exact ⟨1, ⟨0, by decide⟩, by rw [permGraph6_one, hgx_e6]⟩
  · rw [hd] at he01 he02 he03 he04 he05
    change gx.e01 = true at he01; change gx.e02 = false at he02; change gx.e03 = false at he03
    change gx.e04 = false at he04; change gx.e05 = false at he05
    have hdeg1 : deg6 gx 1 ≤ 1 := hd ▸ hmax2 1
    rw [deg6_1, he01] at hdeg1; simp only [↓reduceIte] at hdeg1
    have hbit0 : ∀ b : Bool, (if b then 1 else 0) = 0 → b = false := fun b hb => by cases b <;> [rfl; simp at hb]
    have he12 : gx.e12 = false := hbit0 _ (by omega)
    have he13 : gx.e13 = false := hbit0 _ (by omega)
    have he14 : gx.e14 = false := hbit0 _ (by omega)
    have he15 : gx.e15 = false := hbit0 _ (by omega)
    have hmk : gx = mkD1 (pack6 gx.e23 gx.e24 gx.e25 gx.e34 gx.e35 gx.e45) := by
      rcases bit_pack6 gx.e23 gx.e24 gx.e25 gx.e34 gx.e35 gx.e45 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
      exact Graph6.ext he01 he02 he03 he04 he05 he12 he13 he14 he15 hb0.symm hb1.symm hb2.symm hb3.symm hb4.symm hb5.symm
    rw [hmk] at htf2 ⊢
    exact checkZip_sound mkD1 0 witD1 t_d1 _ (Nat.zero_le _) (by change _ < 64; exact pack6_lt _ _ _ _ _ _) htf2
  · rw [hd] at he01 he02 he03 he04 he05
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = false at he03
    change gx.e04 = false at he04; change gx.e05 = false at he05
    have he12 : gx.e12 = false := by
      have htf_c := htf2
      simp only [isTF6, Bool.and_eq_true, Bool.not_eq_true', he01, he02, Bool.true_and] at htf_c
      exact htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hdeg1 : deg6 gx 1 ≤ 2 := hd ▸ hmax2 1
    rw [deg6_1, he01, he12] at hdeg1
    have h1_sum : (if gx.e13 then 1 else 0) + (if gx.e14 then 1 else 0) + (if gx.e15 then 1 else 0) ≤ 1 := by
      simp only [↓reduceIte, Bool.false_eq_true] at hdeg1; omega
    have hbit0 : ∀ b : Bool, (if b then 1 else 0) = 0 → b = false := fun b hb => by cases b <;> [rfl; simp at hb]
    have hcase_d2 : ∃ (σ3 : Equiv.Perm (Fin 6)),
        let g3 := permGraph6 σ3 gx
        g3.e01 = true ∧ g3.e02 = true ∧ g3.e03 = false ∧ g3.e04 = false ∧ g3.e05 = false ∧
        g3.e12 = false ∧ g3.e14 = false ∧ g3.e15 = false := by
      by_cases h13 : gx.e13 = true
      · rw [h13] at h1_sum; simp only [↓reduceIte] at h1_sum
        refine ⟨1, ?_⟩
        rw [permGraph6_one]
        exact ⟨he01, he02, he03, he04, he05, he12, hbit0 _ (by omega), hbit0 _ (by omega)⟩
      · have h13f : gx.e13 = false := Bool.eq_false_iff.mpr h13
        by_cases h14 : gx.e14 = true
        · rw [h13f, h14] at h1_sum; simp only [↓reduceIte, Bool.false_eq_true] at h1_sum
          have h15f : gx.e15 = false := hbit0 _ (by omega)
          let p34 : Perm6 := ⟨0,1,2,4,3,5⟩
          have hp34 : p34.isBij = true := by decide
          refine ⟨p34.toEquiv hp34, ?_⟩
          rw [permGraph6_toEquiv]
          exact ⟨he01, he02, he04, he03, he05, he12, h13f, h15f⟩
        · have h14f : gx.e14 = false := Bool.eq_false_iff.mpr h14
          by_cases h15 : gx.e15 = true
          · let p35 : Perm6 := ⟨0,1,2,5,4,3⟩
            have hp35 : p35.isBij = true := by decide
            refine ⟨p35.toEquiv hp35, ?_⟩
            rw [permGraph6_toEquiv]
            exact ⟨he01, he02, he05, he04, he03, he12, h14f, h13f⟩
          · have h15f : gx.e15 = false := Bool.eq_false_iff.mpr h15
            refine ⟨1, ?_⟩
            rw [permGraph6_one]
            exact ⟨he01, he02, he03, he04, he05, he12, h14f, h15f⟩
    rcases hcase_d2 with ⟨σ3, h01, h02, h03, h04, h05, h12, h14, h15⟩
    have htf3 : isTF6 (permGraph6 σ3 gx) = true := isTF6_permGraph6 σ3 gx htf2
    suffices hfin3 : ∃ τ : Equiv.Perm (Fin 6), ∃ idx : Fin 38, permGraph6 τ (permGraph6 σ3 gx) = canonG6 idx by
      rcases hfin3 with ⟨τ, idx, heq⟩
      exact ⟨σ3 * τ, idx, by rw [← permGraph6_mul]; exact heq⟩
    generalize permGraph6 σ3 gx = g3 at htf3 h01 h02 h03 h04 h05 h12 h14 h15 ⊢
    by_cases h13 : g3.e13 = true
    · have hmk : g3 = mkD2b (pack6 g3.e23 g3.e24 g3.e25 g3.e34 g3.e35 g3.e45) := by
        rcases bit_pack6 g3.e23 g3.e24 g3.e25 g3.e34 g3.e35 g3.e45 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
        exact Graph6.ext h01 h02 h03 h04 h05 h12 h13 h14 h15 hb0.symm hb1.symm hb2.symm hb3.symm hb4.symm hb5.symm
      rw [hmk] at htf3 ⊢
      exact checkZip_sound mkD2b 0 witD2b t_d2b _ (Nat.zero_le _) (by change _ < 64; exact pack6_lt _ _ _ _ _ _) htf3
    · have h13f : g3.e13 = false := Bool.eq_false_iff.mpr h13
      have hmk : g3 = mkD2a (pack6 g3.e23 g3.e24 g3.e25 g3.e34 g3.e35 g3.e45) := by
        rcases bit_pack6 g3.e23 g3.e24 g3.e25 g3.e34 g3.e35 g3.e45 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
        exact Graph6.ext h01 h02 h03 h04 h05 h12 h13f h14 h15 hb0.symm hb1.symm hb2.symm hb3.symm hb4.symm hb5.symm
      rw [hmk] at htf3 ⊢
      exact checkZip_sound mkD2a 0 witD2a t_d2a _ (Nat.zero_le _) (by change _ < 64; exact pack6_lt _ _ _ _ _ _) htf3
  · rw [hd] at he01 he02 he03 he04 he05
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = true at he03
    change gx.e04 = false at he04; change gx.e05 = false at he05
    have hind : gx.e12 = false ∧ gx.e13 = false ∧ gx.e23 = false := by
      have htf_c := htf2
      simp only [isTF6, Bool.and_eq_true, Bool.not_eq_true', he01, he02, he03, Bool.true_and] at htf_c
      exact ⟨htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
             htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
    rcases hind with ⟨he12, he13, he23⟩
    by_cases h45 : gx.e45 = true
    · have hmk : gx = mkD3b (pack6 gx.e14 gx.e15 gx.e24 gx.e25 gx.e34 gx.e35) := by
        rcases bit_pack6 gx.e14 gx.e15 gx.e24 gx.e25 gx.e34 gx.e35 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
        exact Graph6.ext he01 he02 he03 he04 he05 he12 he13 hb0.symm hb1.symm he23 hb2.symm hb3.symm hb4.symm hb5.symm h45
      rw [hmk] at htf2 ⊢
      exact checkZip_sound mkD3b 0 witD3b t_d3b _ (Nat.zero_le _) (by change _ < 64; exact pack6_lt _ _ _ _ _ _) htf2
    · have h45f : gx.e45 = false := Bool.eq_false_iff.mpr h45
      have hmk : gx = mkD3a (pack6 gx.e14 gx.e15 gx.e24 gx.e25 gx.e34 gx.e35) := by
        rcases bit_pack6 gx.e14 gx.e15 gx.e24 gx.e25 gx.e34 gx.e35 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
        exact Graph6.ext he01 he02 he03 he04 he05 he12 he13 hb0.symm hb1.symm he23 hb2.symm hb3.symm hb4.symm hb5.symm h45f
      rw [hmk] at htf2 ⊢
      exact checkZip_sound mkD3a 0 witD3a t_d3a _ (Nat.zero_le _) (by change _ < 64; exact pack6_lt _ _ _ _ _ _) htf2
  · rw [hd] at he01 he02 he03 he04 he05
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = true at he03
    change gx.e04 = true at he04; change gx.e05 = false at he05
    have hind : gx.e12 = false ∧ gx.e13 = false ∧ gx.e14 = false ∧
        gx.e23 = false ∧ gx.e24 = false ∧ gx.e34 = false := by
      have htf_c := htf2
      simp only [isTF6, Bool.and_eq_true, Bool.not_eq_true', he01, he02, he03, he04, Bool.true_and] at htf_c
      exact ⟨htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
             htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             htf_c.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             htf_c.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
    rcases hind with ⟨he12, he13, he14, he23, he24, he34⟩
    have hmk : gx = mkD4 (pack4 gx.e15 gx.e25 gx.e35 gx.e45) := by
      rcases bit_pack4 gx.e15 gx.e25 gx.e35 gx.e45 with ⟨hb0, hb1, hb2, hb3⟩
      exact Graph6.ext he01 he02 he03 he04 he05 he12 he13 he14 hb0.symm he23 he24 hb1.symm he34 hb2.symm hb3.symm
    rw [hmk] at htf2 ⊢
    exact checkZip_sound mkD4 0 witD4 t_d4 _ (Nat.zero_le _) (by change _ < 16; exact pack4_lt _ _ _ _) htf2
  · rw [hd] at he01 he02 he03 he04 he05
    change gx.e01 = true at he01; change gx.e02 = true at he02; change gx.e03 = true at he03
    change gx.e04 = true at he04; change gx.e05 = true at he05
    have hmk : gx = ⟨true,true,true,true,true,false,false,false,false,false,false,false,false,false,false⟩ := by
      have htf_c := htf2
      simp only [isTF6, Bool.and_eq_true, Bool.not_eq_true', he01, he02, he03, he04, he05, Bool.true_and] at htf_c
      rcases htf_c.1.1.1.1.1.1.1.1.1.1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
      exact Graph6.ext he01 he02 he03 he04 he05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    rw [hmk]
    let pk : Perm6 := ⟨1,2,3,4,5,0⟩
    have hpk : pk.isBij = true := by decide
    refine ⟨pk.toEquiv hpk, ⟨23, by decide⟩, ?_⟩
    rw [permGraph6_toEquiv]; rfl

def perm45 (k : Fin 45) : Equiv.Perm (Fin 6) :=
  (perm45P k.1).toEquiv (List.all_eq_true.mp perm45P_bij k.1 (List.mem_range.mpr k.2))

def permH16 (h : Fin 16) : Equiv.Perm (Fin 6) :=
  (permH16P h.1).toEquiv (List.all_eq_true.mp permH16P_bij h.1 (List.mem_range.mpr h.2))

lemma permGraph6_permH16 (h : Fin 16) (g : Graph6) :
    permGraph6 (permH16 h) g = permGraph6P (permH16P h.1) g := permGraph6_toEquiv _ _ g

def part45Set (σ : Equiv.Perm (Fin 6)) : Finset (Fin 6) × Finset (Finset (Fin 6)) :=
  ({σ 0, σ 1}, {{σ 2, σ 3}, {σ 4, σ 5}})

lemma fin16_cases (h : Fin 16) :
    h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
    h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 ∨ h = 12 ∨ h = 13 ∨ h = 14 ∨ h = 15 := by
  revert h; decide

lemma part45Set_mul_permH16 (σ : Equiv.Perm (Fin 6)) (h : Fin 16) :
    part45Set (σ * permH16 h) = part45Set σ := by
  have h1 : ∀ a b : Fin 6, ({b, a} : Finset (Fin 6)) = {a, b} := fun a b => Finset.pair_comm b a
  have h2 : ∀ s t : Finset (Fin 6), ({t, s} : Finset (Finset (Fin 6))) = {s, t} := fun s t => Finset.pair_comm t s
  rcases fin16_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change ({σ 0, σ 1}, {{σ 2, σ 3}, {σ 4, σ 5}}) = _; rfl
  · change ({σ 0, σ 1}, {{σ 4, σ 5}, {σ 2, σ 3}}) = _; rw [h2]; rfl
  · change ({σ 0, σ 1}, {{σ 2, σ 3}, {σ 5, σ 4}}) = _; rw [h1 (σ 4) (σ 5)]; rfl
  · change ({σ 0, σ 1}, {{σ 5, σ 4}, {σ 2, σ 3}}) = _; rw [h1 (σ 4) (σ 5), h2]; rfl
  · change ({σ 0, σ 1}, {{σ 3, σ 2}, {σ 4, σ 5}}) = _; rw [h1 (σ 2) (σ 3)]; rfl
  · change ({σ 0, σ 1}, {{σ 4, σ 5}, {σ 3, σ 2}}) = _; rw [h1 (σ 2) (σ 3), h2]; rfl
  · change ({σ 0, σ 1}, {{σ 3, σ 2}, {σ 5, σ 4}}) = _; rw [h1 (σ 2) (σ 3), h1 (σ 4) (σ 5)]; rfl
  · change ({σ 0, σ 1}, {{σ 5, σ 4}, {σ 3, σ 2}}) = _; rw [h1 (σ 2) (σ 3), h1 (σ 4) (σ 5), h2]; rfl
  · change ({σ 1, σ 0}, {{σ 2, σ 3}, {σ 4, σ 5}}) = _; rw [h1 (σ 0) (σ 1)]; rfl
  · change ({σ 1, σ 0}, {{σ 4, σ 5}, {σ 2, σ 3}}) = _; rw [h1 (σ 0) (σ 1), h2]; rfl
  · change ({σ 1, σ 0}, {{σ 2, σ 3}, {σ 5, σ 4}}) = _; rw [h1 (σ 0) (σ 1), h1 (σ 4) (σ 5)]; rfl
  · change ({σ 1, σ 0}, {{σ 5, σ 4}, {σ 2, σ 3}}) = _; rw [h1 (σ 0) (σ 1), h1 (σ 4) (σ 5), h2]; rfl
  · change ({σ 1, σ 0}, {{σ 3, σ 2}, {σ 4, σ 5}}) = _; rw [h1 (σ 0) (σ 1), h1 (σ 2) (σ 3)]; rfl
  · change ({σ 1, σ 0}, {{σ 4, σ 5}, {σ 3, σ 2}}) = _; rw [h1 (σ 0) (σ 1), h1 (σ 2) (σ 3), h2]; rfl
  · change ({σ 1, σ 0}, {{σ 3, σ 2}, {σ 5, σ 4}}) = _; rw [h1 (σ 0) (σ 1), h1 (σ 2) (σ 3), h1 (σ 4) (σ 5)]; rfl
  · change ({σ 1, σ 0}, {{σ 5, σ 4}, {σ 3, σ 2}}) = _; rw [h1 (σ 0) (σ 1), h1 (σ 2) (σ 3), h1 (σ 4) (σ 5), h2]; rfl

lemma pair_eq_of_lt {a b c d : Fin 6} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset (Fin 6)) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset (Fin 6)) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset (Fin 6)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

lemma sum_perm6_eq_sum45 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 6) → M) :
    ∑ σ : Equiv.Perm (Fin 6), f σ = ∑ k : Fin 45, ∑ h : Fin 16, f (perm45 k * permH16 h) := by
  let g : Fin 45 × Fin 16 → Equiv.Perm (Fin 6) := fun x => perm45 x.1 * permH16 x.2
  have hinj : Function.Injective g := by
    intro ⟨k1, h1⟩ ⟨k2, h2⟩ heq
    have hset : part45Set (perm45 k1) = part45Set (perm45 k2) := by
      rw [← part45Set_mul_permH16 (perm45 k1) h1, ← part45Set_mul_permH16 (perm45 k2) h2]
      exact congrArg part45Set heq
    have hord : ∀ k : Fin 45, perm45 k 0 < perm45 k 1 ∧ perm45 k 2 < perm45 k 3 ∧
        perm45 k 4 < perm45 k 5 ∧ perm45 k 2 < perm45 k 4 := fun k => by
      have ho := List.all_eq_true.mp t_perm45_ord k.1 (List.mem_range.mpr k.2)
      simp only [Bool.and_eq_true] at ho
      exact ⟨Fin.mk_lt_mk.mpr (lt_of_blt ho.1.1.1),
             Fin.mk_lt_mk.mpr (lt_of_blt ho.1.1.2),
             Fin.mk_lt_mk.mpr (lt_of_blt ho.1.2),
             Fin.mk_lt_mk.mpr (lt_of_blt ho.2)⟩
    have ho1 := hord k1; have ho2 := hord k2
    have h01 := pair_eq_of_lt ho1.1 ho2.1 (Prod.mk.inj hset).1
    have hblks : ({{perm45 k1 2, perm45 k1 3}, {perm45 k1 4, perm45 k1 5}} : Finset (Finset (Fin 6))) =
        {{perm45 k2 2, perm45 k2 3}, {perm45 k2 4, perm45 k2 5}} := (Prod.mk.inj hset).2
    have hm1 : ({perm45 k1 2, perm45 k1 3} : Finset (Fin 6)) ∈
        ({{perm45 k2 2, perm45 k2 3}, {perm45 k2 4, perm45 k2 5}} : Finset (Finset (Fin 6))) :=
      hblks ▸ Finset.mem_insert_self _ _
    have hm2 : ({perm45 k1 4, perm45 k1 5} : Finset (Fin 6)) ∈
        ({{perm45 k2 2, perm45 k2 3}, {perm45 k2 4, perm45 k2 5}} : Finset (Finset (Fin 6))) :=
      hblks ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have h2345 : perm45 k1 2 = perm45 k2 2 ∧ perm45 k1 3 = perm45 k2 3 ∧
        perm45 k1 4 = perm45 k2 4 ∧ perm45 k1 5 = perm45 k2 5 := by
      rcases hm1 with h23 | h24
      · have p23 := pair_eq_of_lt ho1.2.1 ho2.2.1 h23
        rcases hm2 with h42 | h45
        · have p42 := pair_eq_of_lt ho1.2.2.1 ho2.2.1 h42
          exfalso; have := ho1.2.2.2; rw [p23.1, p42.1] at this; exact lt_irrefl _ this
        · have p45 := pair_eq_of_lt ho1.2.2.1 ho2.2.2.1 h45
          exact ⟨p23.1, p23.2, p45.1, p45.2⟩
      · have p24 := pair_eq_of_lt ho1.2.1 ho2.2.2.1 h24
        rcases hm2 with h42 | h45
        · have p42 := pair_eq_of_lt ho1.2.2.1 ho2.2.1 h42
          exfalso
          have h1 := congrArg Fin.val p24.1; have h2 := congrArg Fin.val p42.1
          have h3 : (perm45 k1 2).1 < (perm45 k1 4).1 := ho1.2.2.2
          have h4 : (perm45 k2 2).1 < (perm45 k2 4).1 := ho2.2.2.2
          omega
        · have p45 := pair_eq_of_lt ho1.2.2.1 ho2.2.2.1 h45
          exfalso; have := ho1.2.2.2; rw [p24.1, p45.1] at this; exact lt_irrefl _ this
    have hk : k1 = k2 := by
      have hnd := List.all_eq_true.mp (List.all_eq_true.mp t_perm45_nodup k1.1 (List.mem_range.mpr k1.2))
        k2.1 (List.mem_range.mpr k2.2)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hnd
      rcases hnd with hkeq | hne
      · exact Fin.ext (Nat.eq_of_beq_eq_true hkeq)
      · exfalso
        have e0 : (perm45P k1.1).p0 = (perm45P k2.1).p0 := congrArg Fin.val h01.1
        have e1 : (perm45P k1.1).p1 = (perm45P k2.1).p1 := congrArg Fin.val h01.2
        have e2 : (perm45P k1.1).p2 = (perm45P k2.1).p2 := congrArg Fin.val h2345.1
        have e3 : (perm45P k1.1).p3 = (perm45P k2.1).p3 := congrArg Fin.val h2345.2.1
        have e4 : (perm45P k1.1).p4 = (perm45P k2.1).p4 := congrArg Fin.val h2345.2.2.1
        have e5 : (perm45P k1.1).p5 = (perm45P k2.1).p5 := congrArg Fin.val h2345.2.2.2
        simp [e0, e1, e2, e3, e4, e5] at hne
    subst hk
    have hh_eq : permH16 h1 = permH16 h2 := mul_left_cancel heq
    have hh : h1 = h2 := by
      have hi1 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp t_permH16_inv h1.1 (List.mem_range.mpr h1.2))
      have hi2 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp t_permH16_inv h2.1 (List.mem_range.mpr h2.2))
      have hof : Perm6.ofEquiv (permH16 h1) = Perm6.ofEquiv (permH16 h2) := congrArg Perm6.ofEquiv hh_eq
      rw [permH16, permH16, Perm6.ofEquiv_toEquiv, Perm6.ofEquiv_toEquiv] at hof
      exact Fin.ext (by rw [← hi1, ← hi2, hof])
    subst hh; rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hinj, by simp [Fintype.card_perm, Nat.factorial]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun x => f (g x)) f (fun _ => rfl),
      Fintype.sum_prod_type]

def perm15 (k : Fin 15) : Equiv.Perm (Fin 6) :=
  (perm15P k.1).toEquiv (List.all_eq_true.mp perm15P_bij k.1 (List.mem_range.mpr k.2))

def perm4 (qi : Fin 24) : Equiv.Perm (Fin 4) :=
  (perm4P qi.1).toEquiv (List.all_eq_true.mp perm4P_bij qi.1 (List.mem_range.mpr qi.2))

def perm4Equiv : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective perm4 ((Fintype.bijective_iff_injective_and_card perm4).mpr ⟨by
    intro i j heq
    have hinv : ∀ k : Fin 24,
        let q := Perm4.ofEquiv (perm4 k)
        p4Idx q.q0 q.q1 q.q2 = k.1 := fun k => by
      dsimp only [perm4]; rw [Perm4.ofEquiv_toEquiv]
      exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp t_perm4_inv k.1 (List.mem_range.mpr k.2))
    exact Fin.ext (by rw [← hinv i, ← hinv j, heq]),
    by simp [Fintype.card_perm, Nat.factorial]⟩)

def liftPerm4 (q : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun i := if h : i.1 < 4 then ⟨(q ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < 4 then ⟨(q.symm ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases h : i.1 < 4
    · have h2 : (q ⟨i.1, h⟩).1 < 4 := (q ⟨i.1, h⟩).2
      simp only [h, h2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.1 < 4
    · have h2 : (q.symm ⟨i.1, h⟩).1 < 4 := (q.symm ⟨i.1, h⟩).2
      simp only [h, h2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

def swap45 (sw : Bool) : Equiv.Perm (Fin 6) := if sw then Equiv.swap 4 5 else 1

lemma sum_perm6_eq_sum15 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 6) → M) :
    ∑ σ : Equiv.Perm (Fin 6), f σ =
      ∑ k : Fin 15, ∑ q : Equiv.Perm (Fin 4), ∑ sw : Bool, f (perm15 k * liftPerm4 q * swap45 sw) := by
  let g : Fin 15 × Equiv.Perm (Fin 4) × Bool → Equiv.Perm (Fin 6) :=
    fun x => perm15 x.1 * liftPerm4 x.2.1 * swap45 x.2.2
  have hinj : Function.Injective g := by
    intro ⟨k1, q1, sw1⟩ ⟨k2, q2, sw2⟩ heq
    have hord : ∀ k : Fin 15, (perm15 k 4).1 < (perm15 k 5).1 ∧ invK15P (perm15 k 4).1 (perm15 k 5).1 = k.1 := fun k => by
      have ho := List.all_eq_true.mp t_perm15_inv k.1 (List.mem_range.mpr k.2)
      simp only [Bool.and_eq_true] at ho
      exact ⟨lt_of_blt ho.1, Nat.eq_of_beq_eq_true ho.2⟩
    have heval : ∀ (k : Fin 15) (q : Equiv.Perm (Fin 4)) (sw : Bool),
        (g (k, q, sw) 4, g (k, q, sw) 5) =
          if sw then (perm15 k 5, perm15 k 4) else (perm15 k 4, perm15 k 5) := fun k q sw => by
      cases sw
      · simp [g, swap45, liftPerm4]
      · simp [g, swap45, liftPerm4, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h45 : (if sw1 then (perm15 k1 5, perm15 k1 4) else (perm15 k1 4, perm15 k1 5)) =
        (if sw2 then (perm15 k2 5, perm15 k2 4) else (perm15 k2 4, perm15 k2 5)) := by
      rw [← heval k1 q1 sw1, ← heval k2 q2 sw2, heq]
    have hsw : sw1 = sw2 := by
      have ho1 := (hord k1).1; have ho2 := (hord k2).1
      cases sw1 <;> cases sw2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h45
      · rfl
      · exfalso; have h1 := congrArg Fin.val h45.1; have h2 := congrArg Fin.val h45.2; omega
      · exfalso; have h1 := congrArg Fin.val h45.1; have h2 := congrArg Fin.val h45.2; omega
      · rfl
    subst hsw
    have hk : k1 = k2 := by
      have hp : perm15 k1 4 = perm15 k2 4 ∧ perm15 k1 5 = perm15 k2 5 := by
        cases sw1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h45
        · exact h45
        · exact ⟨h45.2, h45.1⟩
      exact Fin.ext (by rw [← (hord k1).2, ← (hord k2).2, hp.1, hp.2])
    subst hk
    have hlift : liftPerm4 q1 = liftPerm4 q2 := mul_left_cancel (mul_right_cancel heq)
    have hq : q1 = q2 := by
      ext i
      have hi := congrArg (fun σ => (σ ⟨i.1, by omega⟩).1) hlift
      simpa [liftPerm4, i.2] using hi
    subst hq; rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hinj, by simp [Fintype.card_perm, Nat.factorial]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun x => f (g x)) f (fun _ => rfl),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _

def adjR4 (r : Root4) (i j : Fin 4) : Bool := adjR4N r i.1 j.1

lemma adjR4_symm (r : Root4) (i j : Fin 4) : adjR4 r i j = adjR4 r j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma adjR4_irrefl (r : Root4) (i : Fin 4) : adjR4 r i i = false := by
  fin_cases i <;> rfl

def permRoot4 (q : Equiv.Perm (Fin 4)) (r : Root4) : Root4 :=
  ⟨adjR4 r (q 0) (q 1), adjR4 r (q 0) (q 2), adjR4 r (q 0) (q 3),
   adjR4 r (q 1) (q 2), adjR4 r (q 1) (q 3), adjR4 r (q 2) (q 3)⟩

lemma permRoot4_eq_P (q : Equiv.Perm (Fin 4)) (r : Root4) :
    permRoot4 q r = permRoot4P (Perm4.ofEquiv q) r := rfl

lemma adjR4_permRoot4 (q : Equiv.Perm (Fin 4)) (r : Root4) (i j : Fin 4) :
    adjR4 (permRoot4 q r) i j = adjR4 r (q i) (q j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact adjR4_symm r _ _ | exact (adjR4_irrefl r _).symm

lemma Root4.ext {a b : Root4} (h1 : a.r01 = b.r01) (h2 : a.r02 = b.r02) (h3 : a.r03 = b.r03)
    (h4 : a.r12 = b.r12) (h5 : a.r13 = b.r13) (h6 : a.r23 = b.r23) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

lemma permRoot4_mul (p q : Equiv.Perm (Fin 4)) (r : Root4) :
    permRoot4 p (permRoot4 q r) = permRoot4 (q * p) r := by
  apply Root4.ext <;> exact adjR4_permRoot4 q r _ _

lemma permRoot4_one (r : Root4) : permRoot4 1 r = r := by rcases r with ⟨a,b,c,d,e,f⟩; rfl

lemma isTFR4_of_isTF6 (g : Graph6) (h : isTF6 g = true) : isTFR4 (root4Of g) = true := by
  rcases g with ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
  simp only [isTF6, isTFR4, root4Of, Bool.and_eq_true] at h ⊢; tauto

def root4Target (b : Fin 7) : Root4 := root4TargetP b.1

def packR4 (r : Root4) : Nat := pack6 r.r01 r.r02 r.r03 r.r12 r.r13 r.r23

lemma mkR4_packR4 (r : Root4) : mkR4 (packR4 r) = r := by
  rcases r with ⟨a,b,c,d,e,f⟩
  have hb := bit_pack6 a b c d e f
  dsimp only [mkR4, packR4] at hb ⊢; simp [hb]

def canonR4Type (r : Root4) : Fin 7 :=
  let info := canonR4InfoP (packR4 r)
  if h : info.1 < 7 then ⟨info.1, h⟩ else ⟨0, by decide⟩

def canonR4Perm (r : Root4) : Equiv.Perm (Fin 4) :=
  let info := canonR4InfoP (packR4 r)
  if h : info.2 < 24 then perm4 ⟨info.2, h⟩ else 1

lemma listNodupNat_sound : ∀ l : List Nat, listNodupNat l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def autR4List (b : Fin 7) : List (Equiv.Perm (Fin 4)) :=
  (autR4IdxList b.1).attach.map fun ⟨qi, hmem⟩ =>
    perm4 ⟨qi, lt_of_blt
      (List.all_eq_true.mp (List.all_eq_true.mp t_r4_aut_bounds b.1 (List.mem_range.mpr b.2)) qi hmem)⟩

lemma canonR4_spec (r : Root4) (hr : isTFR4 r = true) :
    permRoot4 (canonR4Perm r) r = root4Target (canonR4Type r) := by
  have hm : packR4 r < 64 := pack6_lt _ _ _ _ _ _
  have hok := List.all_eq_true.mp t_r4_canon (packR4 r) (List.mem_range.mpr hm)
  rw [mkR4_packR4] at hok
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨h1, h2⟩, heq⟩
  have h1' : (canonR4InfoP (packR4 r)).1 < 7 := lt_of_blt h1
  have h2' : (canonR4InfoP (packR4 r)).2 < 24 := lt_of_blt h2
  dsimp only [canonR4Perm, canonR4Type, root4Target]
  simp only [h1', h2', ↓reduceDIte]
  rw [permRoot4_eq_P, perm4, Perm4.ofEquiv_toEquiv]
  exact (Root4.eqb_eq_true_iff _ _).mp heq

lemma permRoot4_target_iff (c b : Fin 7) (π : Equiv.Perm (Fin 4)) :
    permRoot4 π (root4Target c) = root4Target b ↔ (c = b ∧ π ∈ autR4List b) := by
  obtain ⟨qi, rfl⟩ := perm4Equiv.surjective π
  have h1 := List.all_eq_true.mp t_r4_aut_char c.1 (List.mem_range.mpr c.2)
  have h2 := List.all_eq_true.mp h1 qi.1 (List.mem_range.mpr qi.2)
  have h3 := beqB_eq_true (List.all_eq_true.mp h2 b.1 (List.mem_range.mpr b.2))
  have hl : permRoot4 (perm4Equiv qi) (root4Target c) = root4Target b ↔
      (permRoot4P (perm4P qi.1) (root4TargetP c.1)).eqb (root4TargetP b.1) = true := by
    rw [Root4.eqb_eq_true_iff, permRoot4_eq_P]
    change permRoot4P (Perm4.ofEquiv (perm4 qi)) (root4TargetP c.1) = root4TargetP b.1 ↔ _
    dsimp only [perm4]; rw [Perm4.ofEquiv_toEquiv]
  rw [hl, h3, Bool.and_eq_true, Nat.beq_eq, List.elem_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨hcb, hmem⟩
    refine ⟨Fin.ext hcb, ?_⟩
    dsimp only [autR4List]; rw [List.mem_map]
    exact ⟨⟨qi.1, hmem⟩, List.mem_attach _ _, rfl⟩
  · rintro ⟨hcb, hmem⟩
    refine ⟨congrArg Fin.val hcb, ?_⟩
    dsimp only [autR4List] at hmem; rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨qj, hj⟩, _, heq⟩
    have hqj : (⟨qj, _⟩ : Fin 24) = qi := perm4Equiv.injective heq
    cases hqj; exact hj

lemma permRoot4_aut_fix (b : Fin 7) (π : Equiv.Perm (Fin 4)) (hπ : π ∈ autR4List b) :
    permRoot4 π (root4Target b) = root4Target b :=
  (permRoot4_target_iff b b π).mpr ⟨rfl, hπ⟩

lemma canonR4Type_permRoot4 (r : Root4) (hr : isTFR4 r = true) (q : Equiv.Perm (Fin 4)) :
    canonR4Type (permRoot4 q r) = canonR4Type r := by
  have htfq : isTFR4 (permRoot4 q r) = true := by
    have hiff : ∀ x : Root4, isTFR4 x = true ↔ ∀ i j k : Fin 4, ¬ (adjR4 x i j = true ∧ adjR4 x i k = true ∧ adjR4 x j k = true) := by
      intro x
      constructor
      · intro hx i j k ⟨h1, h2, h3⟩
        have hlt : ∀ a b c : Fin 4, a < b → b < c → adjR4 x a b = true → adjR4 x a c = true → adjR4 x b c = true → False := by
          intro a b c hab hbc h1' h2' h3'
          rcases x with ⟨r01,r02,r03,r12,r13,r23⟩
          simp only [isTFR4, Bool.and_eq_true, Bool.not_eq_true'] at hx
          rcases hx with ⟨⟨⟨h012, h013⟩, h023⟩, h123⟩
          have htri : ∀ u v w : Bool, u = true → v = true → w = true → (u && v && w) = false → False := by
            intro u v w hu hv hw hf; rw [hu, hv, hw] at hf; cases hf
          have hmem := fin4_lt3_mem a b c hab hbc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact htri _ _ _ h1' h2' h3' h012
          · exact htri _ _ _ h1' h2' h3' h013
          · exact htri _ _ _ h1' h2' h3' h023
          · exact htri _ _ _ h1' h2' h3' h123
        have hij : i ≠ j := fun heq => by subst heq; rw [adjR4_irrefl] at h1; cases h1
        have hik : i ≠ k := fun heq => by subst heq; rw [adjR4_irrefl] at h2; cases h2
        have hjk : j ≠ k := fun heq => by subst heq; rw [adjR4_irrefl] at h3; cases h3
        rcases lt_or_gt_of_ne hij with hij' | hji'
        · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
          · exact hlt i j k hij' hjk' h1 h2 h3
          · rcases lt_or_gt_of_ne hik with hik' | hki'
            · exact hlt i k j hik' hkj' h2 h1 (by rwa [adjR4_symm])
            · exact hlt k i j hki' hij' (by rwa [adjR4_symm]) (by rwa [adjR4_symm]) h1
        · rcases lt_or_gt_of_ne hik with hik' | hki'
          · exact hlt j i k hji' hik' (by rwa [adjR4_symm]) h3 h2
          · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
            · exact hlt j k i hjk' hki' h3 (by rwa [adjR4_symm]) (by rwa [adjR4_symm])
            · exact hlt k j i hkj' hji' (by rwa [adjR4_symm]) (by rwa [adjR4_symm]) (by rwa [adjR4_symm])
      · intro hall
        rcases x with ⟨a,b,c,d,e,f⟩
        have htri : ∀ i j k : Fin 4, (!(adjR4 ⟨a,b,c,d,e,f⟩ i j && adjR4 ⟨a,b,c,d,e,f⟩ i k && adjR4 ⟨a,b,c,d,e,f⟩ j k)) = true := by
          intro i j k
          cases h1 : adjR4 ⟨a,b,c,d,e,f⟩ i j <;> cases h2 : adjR4 ⟨a,b,c,d,e,f⟩ i k <;> cases h3 : adjR4 ⟨a,b,c,d,e,f⟩ j k
          all_goals first | rfl | exact absurd ⟨h1, h2, h3⟩ (hall i j k)
        simp only [isTFR4, Bool.and_eq_true]
        exact ⟨⟨⟨htri 0 1 2, htri 0 1 3⟩, htri 0 2 3⟩, htri 1 2 3⟩
    rw [hiff] at hr ⊢
    intro i j k ⟨h1, h2, h3⟩
    rw [adjR4_permRoot4] at h1 h2 h3
    exact hr _ _ _ ⟨h1, h2, h3⟩
  have h1 := canonR4_spec (permRoot4 q r) htfq
  have h2 := canonR4_spec r hr
  have h3 : permRoot4 ((canonR4Perm r)⁻¹ * (q * canonR4Perm (permRoot4 q r))) (root4Target (canonR4Type r)) =
      root4Target (canonR4Type (permRoot4 q r)) := by
    rw [← h2, permRoot4_mul, ← mul_assoc, mul_inv_cancel, one_mul, ← permRoot4_mul, h1]
  exact ((permRoot4_target_iff _ _ _).mp h3).1.symm

lemma filter_permRoot4_eq (r : Root4) (hr : isTFR4 r = true) (b : Fin 7) :
    (Finset.univ.filter fun q : Equiv.Perm (Fin 4) => permRoot4 q r = root4Target b) =
      if b = canonR4Type r then
        ((autR4List b).map fun π => canonR4Perm r * π).toFinset
      else ∅ := by
  ext q
  have hsp := canonR4_spec r hr
  have hiff : permRoot4 q r = root4Target b ↔
      canonR4Type r = b ∧ (canonR4Perm r)⁻¹ * q ∈ autR4List b := by
    rw [← permRoot4_target_iff (canonR4Type r) b ((canonR4Perm r)⁻¹ * q),
        ← hsp, permRoot4_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  by_cases hb : b = canonR4Type r
  · subst hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
      List.mem_toFinset, List.mem_map, hiff]
    constructor
    · intro hmem; exact ⟨(canonR4Perm r)⁻¹ * q, hmem, mul_inv_cancel_left _ _⟩
    · rintro ⟨π, hmem, rfl⟩; simpa using hmem
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb, ↓reduceIte, Finset.notMem_empty,
      iff_false, hiff]
    rintro ⟨hcb, _⟩; exact hb hcb.symm

lemma autR4List_nodup (b : Fin 7) : (autR4List b).Nodup := by
  have hnd := listNodupNat_sound _ (List.all_eq_true.mp t_r4_aut_nodup b.1 (List.mem_range.mpr b.2))
  dsimp only [autR4List]
  refine List.Nodup.map (fun ⟨a, ha⟩ ⟨c, hc⟩ heq => ?_) (List.nodup_attach.mpr hnd)
  have hfin : (⟨a, _⟩ : Fin 24) = ⟨c, _⟩ := perm4Equiv.injective heq
  exact Subtype.ext (congrArg Fin.val hfin)

lemma adj6_liftPerm4_eq_adjR4 (g : Graph6) (a b : Fin 4) :
    adj6 g ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = adjR4 (root4Of g) a b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma root4Of_permGraph6_lift4 (q : Equiv.Perm (Fin 4)) (g : Graph6) :
    root4Of (permGraph6 (liftPerm4 q) g) = permRoot4 q (root4Of g) := by
  simp only [root4Of, permGraph6, permRoot4, liftPerm4]
  congr 1 <;> exact adj6_liftPerm4_eq_adjR4 g _ _

end

end Erdos128Flag6
