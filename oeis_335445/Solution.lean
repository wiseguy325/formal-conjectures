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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Find

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace OeisA335445

abbrev Cell (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

/-- A square on any of the four edges. -/
def onEdge (p : Cell n) : Bool :=
  p.1.val == 0 || p.2.val == 0 || p.1.val + 1 == n || p.2.val + 1 == n

/-- A single horizontal or vertical step. -/
def adjacent (p q : Cell n) : Bool :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val == 1

/-- Can the rook reach an edge in at most the given number of steps through empty squares? -/
def canExit (holes : Finset (Cell n)) : ℕ → Cell n → Bool
  | 0, p => onEdge p
  | k + 1, p => onEdge p || decide (∃ q ∈ holes, adjacent p q ∧ canExit holes k q)

/-- Only interior rooks need a path. A shortest path visits each empty square at most once. -/
def valid (holes : Finset (Cell n)) : Bool :=
  let interior := (Finset.univ : Finset (Cell n)).filter fun p => !onEdge p
  decide (∀ p ∈ interior, p ∈ holes ∨ canExit holes holes.card p)

/-- All valid placements with exactly $k$ empty squares, represented by those squares. -/
def layouts (n k : ℕ) : Finset (Finset (Cell n)) :=
  ((Finset.univ : Finset (Cell n)).powersetCard k).filter fun s => valid s

theorem mem_layouts {k : ℕ} {s : Finset (Cell n)} :
    s ∈ layouts n k ↔ s.card = k ∧ valid s := by
  simp [layouts]

/-- The board without rooks is valid. -/
theorem exists_layout (n : ℕ) : ∃ k, (layouts n k).Nonempty :=
  ⟨_, Finset.univ, mem_layouts.mpr ⟨rfl, by simp [valid]⟩⟩

/-- Subtract the minimum number of empty squares from the board area. -/
def a (n : ℕ) : ℕ := n ^ 2 - Nat.find (exists_layout n)

section Proof

/-! ### Part 1: Exact 3x3 integer divergence calibration tables (scale 32, shifted by +32) -/

private abbrev T4 := Bool → Bool → Bool → Bool → Nat
private abbrev T6 := Bool → Bool → Bool → Bool → Bool → Bool → Nat

private def mk4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Nat) : T4 :=
  fun b0 b1 b2 b3 =>
    cond b3
      (cond b2 (cond b1 (cond b0 x15 x14) (cond b0 x13 x12))
               (cond b1 (cond b0 x11 x10) (cond b0 x9 x8)))
      (cond b2 (cond b1 (cond b0 x7 x6) (cond b0 x5 x4))
               (cond b1 (cond b0 x3 x2) (cond b0 x1 x0)))

private def mk6 (f0 f1 f2 f3 : T4) : T6 :=
  fun b0 b1 b2 b3 b4 b5 =>
    cond b5 (cond b4 f3 f2) (cond b4 f1 f0) b0 b1 b2 b3

private def rev6 (t : T6) : T6 :=
  fun a0 a1 a2 b0 b1 b2 => Nat.sub 64 (t b2 b1 b0 a2 a1 a0)

private def allB1 (f : Bool → Bool) : Bool := f false && f true

private def allB4 (f : Bool → Bool → Bool → Bool → Bool) : Bool :=
  allB1 fun a => allB1 fun b => allB1 fun c => allB1 fun d => f a b c d

private def allB6 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allB1 fun a => allB1 fun b => allB4 (f a b)

private def allB9
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allB1 fun a => allB1 fun b => allB1 fun c => allB6 (f a b c)

private lemma of_allB1 {f : Bool → Bool} (h : allB1 f = true) (b : Bool) : f b = true := by
  cases b <;> simp_all [allB1]

private lemma of_allB4 {f : Bool → Bool → Bool → Bool → Bool} (h : allB4 f = true)
    (a b c d : Bool) : f a b c d = true :=
  of_allB1 (of_allB1 (of_allB1 (of_allB1 h a) b) c) d

private lemma of_allB6 {f : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : allB6 f = true) (a b c d e g : Bool) : f a b c d e g = true :=
  of_allB4 (of_allB1 (of_allB1 h a) b) c d e g

private lemma of_allB9
    {f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : allB9 f = true) (a b c d e g x y z : Bool) : f a b c d e g x y z = true :=
  of_allB6 (of_allB1 (of_allB1 (of_allB1 h a) b) c) d e g x y z

private def qP1 : T4 :=
  mk4 1 2 2 1 2 1 3 0 2 3 1 0 1 0 0 9

private def degCost : T4 :=
  mk4 64 0 0 32 0 32 32 64 0 32 32 64 32 64 64 96

private def chkInt (fy0 fy1 fx0 fx1 : Nat)
    (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool) : Bool :=
  let s := Nat.add (Nat.add (qP1 g00 g01 g10 g11) (qP1 g01 g02 g11 g12))
                   (Nat.add (qP1 g10 g11 g20 g21) (qP1 g11 g12 g21 g22))
  let cp := cond g11 0 (degCost g01 g21 g10 g12)
  Nat.ble (Nat.add (Nat.add fy1 fx1) 8)
          (Nat.add (Nat.add fy0 fx0) (Nat.add cp (Nat.add s s)))

private def chkInt4 (ty0 ty1 tx0 tx1 : T6) : Bool :=
  allB9 fun g00 g01 g02 g10 g11 g12 g20 g21 g22 =>
    chkInt (ty0 g00 g01 g02 g10 g11 g12) (ty1 g10 g11 g12 g20 g21 g22)
           (tx0 g00 g10 g20 g01 g11 g21) (tx1 g01 g11 g21 g02 g12 g22)
           g00 g01 g02 g10 g11 g12 g20 g21 g22

private def wt0 (b : Nat) : Nat := cond (Nat.beq b 1) 2 1
private def wt1 (b : Nat) : Nat := cond (Nat.beq b 2) 2 1

private def chkWin (bi bj fy0 fy1 fx0 fx1 : Nat)
    (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool) : Bool :=
  let wi0 := wt0 bi; let wi1 := wt1 bi; let wj0 := wt0 bj; let wj1 := wt1 bj
  let cp := cond g11 (Nat.mul 32 (Nat.add (cond (Nat.beq bi 0) 0 1) (cond (Nat.beq bj 0) 0 1)))
    (degCost g01 g21 g10 g12)
  let s := Nat.add
    (Nat.add (Nat.mul (Nat.mul wi0 wj0) (qP1 g00 g01 g10 g11))
             (Nat.mul (Nat.mul wi0 wj1) (qP1 g01 g02 g11 g12)))
    (Nat.add (Nat.mul (Nat.mul wi1 wj0) (qP1 g10 g11 g20 g21))
             (Nat.mul (Nat.mul wi1 wj1) (qP1 g11 g12 g21 g22)))
  let off := Nat.mul 2 (Nat.mul (Nat.add wi0 wi1) (Nat.add wj0 wj1))
  Nat.ble (Nat.add (Nat.add fy1 fx1) off)
          (Nat.add (Nat.add fy0 fx0) (Nat.add cp (Nat.add s s)))

private def b2z (b : Bool) : ℤ := if b then 1 else 0

private def qZ (a b c d : Bool) : ℤ :=
  b2z a + b2z b + b2z c + b2z d
    - 2 * (b2z a * b2z b + b2z c * b2z d + b2z a * b2z c + b2z b * b2z d)
    + 12 * (b2z a * b2z b * b2z c * b2z d)

private lemma qP1_eq (a b c d : Bool) : (qP1 a b c d : ℤ) = qZ a b c d + 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def undomZ (u d l r c : Bool) : ℤ :=
  if !c && !u && !d && !l && !r then 1 else 0

private lemma degCost_eq (u d l r : Bool) :
    (degCost u d l r : ℤ) =
      32 * (b2z u + b2z d + b2z l + b2z r - 1 + 3 * undomZ u d l r false) := by
  cases u <;> cases d <;> cases l <;> cases r <;> rfl

private def cost32Z (bi bj : Nat) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool) : ℤ :=
  let wi0 : ℤ := if bi = 1 then 2 else 1
  let wi1 : ℤ := if bi = 2 then 2 else 1
  let wj0 : ℤ := if bj = 1 then 2 else 1
  let wj1 : ℤ := if bj = 2 then 2 else 1
  let eB : ℤ := (if bi = 1 then 1 else 0) + (if bi = 2 then 1 else 0)
    + (if bj = 1 then 1 else 0) + (if bj = 2 then 1 else 0)
  let cp : ℤ := 32 * (b2z g11 * eB +
    (1 - b2z g11) * (b2z g01 + b2z g21 + b2z g10 + b2z g12 - 1) +
    3 * undomZ g01 g21 g10 g12 g11)
  let ps : ℤ := 2 * (wi0 * wj0 * qZ g00 g01 g10 g11 + wi0 * wj1 * qZ g01 g02 g11 g12 +
    wi1 * wj0 * qZ g10 g11 g20 g21 + wi1 * wj1 * qZ g11 g12 g21 g22)
  cp + ps

private lemma cost32Z_symm (bi bj : Nat) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool) :
    cost32Z bj bi g00 g10 g20 g01 g11 g21 g02 g12 g22 =
      cost32Z bi bj g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  have hu : undomZ g10 g12 g01 g21 g11 = undomZ g01 g21 g10 g12 g11 := by
    cases g01 <;> cases g21 <;> cases g10 <;> cases g12 <;> cases g11 <;> rfl
  simp only [cost32Z, qZ, hu]
  ring

private lemma le_of_chkInt {fy0 fy1 fx0 fx1 : Nat}
    {g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool}
    (h : chkInt fy0 fy1 fx0 fx1 g00 g01 g02 g10 g11 g12 g20 g21 g22 = true) :
    (fy1 : ℤ) - fy0 + fx1 - fx0 ≤ cost32Z 0 0 g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  have hle : fy1 + fx1 + 8 ≤ fy0 + fx0 +
      (cond g11 0 (degCost g01 g21 g10 g12) +
        (qP1 g00 g01 g10 g11 + qP1 g01 g02 g11 g12 +
          (qP1 g10 g11 g20 g21 + qP1 g11 g12 g21 g22) +
        (qP1 g00 g01 g10 g11 + qP1 g01 g02 g11 g12 +
          (qP1 g10 g11 g20 g21 + qP1 g11 g12 g21 g22)))) := Nat.le_of_ble_eq_true h
  have hz : (fy1 : ℤ) + fx1 + 8 ≤ (fy0 : ℤ) + fx0 +
      ((cond g11 0 (degCost g01 g21 g10 g12) : Nat) : ℤ) +
      2 * ((qP1 g00 g01 g10 g11 : ℤ) + qP1 g01 g02 g11 g12 +
           qP1 g10 g11 g20 g21 + qP1 g11 g12 g21 g22) := by omega
  rw [qP1_eq, qP1_eq, qP1_eq, qP1_eq] at hz
  cases g11
  · simp only [Bool.cond_false, degCost_eq] at hz
    have hc : cost32Z 0 0 g00 g01 g02 g10 false g12 g20 g21 g22 =
        32 * (b2z g01 + b2z g21 + b2z g10 + b2z g12 - 1 + 3 * undomZ g01 g21 g10 g12 false) +
        2 * (qZ g00 g01 g10 false + qZ g01 g02 false g12 +
             qZ g10 false g20 g21 + qZ false g12 g21 g22) := by
      dsimp only [cost32Z]; rw [show b2z false = 0 from rfl]; norm_num
    omega
  · simp only [Bool.cond_true, Nat.cast_zero] at hz
    have hc : cost32Z 0 0 g00 g01 g02 g10 true g12 g20 g21 g22 =
        2 * (qZ g00 g01 g10 true + qZ g01 g02 true g12 +
             qZ g10 true g20 g21 + qZ true g12 g21 g22) := by
      dsimp only [cost32Z]
      rw [show b2z true = 1 from rfl, show undomZ g01 g21 g10 g12 true = 0 from rfl]
      norm_num
    omega

private lemma le_of_chkWin {bi bj fy0 fy1 fx0 fx1 : Nat}
    {g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool}
    (hbi : bi < 3) (hbj : bj < 3)
    (h : chkWin bi bj fy0 fy1 fx0 fx1 g00 g01 g02 g10 g11 g12 g20 g21 g22 = true) :
    (fy1 : ℤ) - fy0 + fx1 - fx0 ≤ cost32Z bi bj g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  have hle := Nat.le_of_ble_eq_true h
  have hq1 := qP1_eq g00 g01 g10 g11
  have hq2 := qP1_eq g01 g02 g11 g12
  have hq3 := qP1_eq g10 g11 g20 g21
  have hq4 := qP1_eq g11 g12 g21 g22
  have hd := degCost_eq g01 g21 g10 g12
  have hbi' : bi = 0 ∨ bi = 1 ∨ bi = 2 := by omega
  have hbj' : bj = 0 ∨ bj = 1 ∨ bj = 2 := by omega
  have hbf : b2z false = 0 := rfl
  have hbt : b2z true = 1 := rfl
  have hut : undomZ g01 g21 g10 g12 true = 0 := rfl
  rcases hbi' with rfl | rfl | rfl <;> rcases hbj' with rfl | rfl | rfl <;>
    cases g11 <;>
    (dsimp only [wt0, wt1, cost32Z] at hle ⊢
     simp only [Nat.add_eq, Nat.mul_eq] at hle
     norm_num at hle ⊢
     first | (rw [hbf]; norm_num; omega) | (rw [hbt, hut]; norm_num; omega))

private def m1_00 : T6 := mk6
  (mk4 16 15 0 16 15 50 16 32 54 40 2 5 53 39 6 9)
  (mk4 30 29 64 34 29 28 34 4 15 47 49 64 14 46 19 52)
  (mk4 54 53 2 6 40 39 5 9 44 64 4 7 64 64 7 10)
  (mk4 15 14 49 19 47 46 64 52 0 32 34 25 32 64 25 64)
private def m1_01 : T6 := mk6
  (mk4 16 52 37 46 34 64 29 56 29 16 38 64 35 22 30 18)
  (mk4 28 28 40 31 0 56 33 60 62 49 28 58 28 53 21 64)
  (mk4 6 42 19 28 16 52 10 19 0 0 0 14 5 0 11 5)
  (mk4 14 50 38 47 12 12 16 52 48 47 26 56 46 45 4 61)
private def m1_02 : T6 := mk6
  (mk4 16 34 37 29 52 64 46 56 6 16 19 10 42 52 28 19)
  (mk4 28 0 40 33 28 56 31 60 14 12 38 16 50 12 47 52)
  (mk4 29 35 38 30 16 22 64 18 0 5 0 11 0 0 14 5)
  (mk4 62 28 28 21 49 53 58 64 48 46 26 4 47 45 56 61)
private def m1_10 : T6 := mk6
  (mk4 48 10 34 49 10 20 49 64 49 24 35 17 11 0 50 32)
  (mk4 64 62 0 15 62 60 15 30 48 59 30 0 58 57 45 39)
  (mk4 49 11 35 50 24 0 17 32 14 25 36 18 25 0 18 0)
  (mk4 48 58 30 45 59 57 0 39 32 55 60 12 55 54 12 0)
private def m1_11 : T6 := mk6
  (mk4 48 35 36 2 58 64 50 16 12 48 36 15 22 64 14 17)
  (mk4 27 26 24 36 45 64 26 38 18 0 33 6 36 50 17 8)
  (mk4 30 29 64 36 48 59 52 18 0 42 8 11 12 64 52 19)
  (mk4 35 34 31 43 54 53 48 60 8 46 4 0 45 59 12 3)
private def m1_12 : T6 := mk6
  (mk4 48 58 36 50 35 64 2 16 30 48 64 52 29 59 36 18)
  (mk4 27 45 24 26 26 64 36 38 35 54 31 48 34 53 43 60)
  (mk4 12 22 36 14 48 64 15 17 0 12 8 52 42 64 11 19)
  (mk4 18 36 33 17 0 50 6 8 8 45 4 12 46 59 0 3)
private def m1_20 : T6 := mk6
  (mk4 32 24 64 56 24 64 56 48 40 32 32 47 32 54 24 39)
  (mk4 0 32 32 36 32 64 36 40 8 17 28 32 40 49 32 36)
  (mk4 40 32 32 24 32 54 47 39 0 10 0 15 10 32 15 30)
  (mk4 8 40 28 32 17 49 32 36 16 25 24 28 25 34 28 32)
private def m1_21 : T6 := mk6
  (mk4 32 20 19 15 25 13 30 0 44 32 51 15 49 37 50 0)
  (mk4 45 13 32 11 50 64 35 0 49 49 53 32 48 64 52 26)
  (mk4 39 15 14 16 32 20 17 1 51 27 0 0 44 32 3 1)
  (mk4 34 14 29 12 47 61 32 9 64 64 64 38 63 63 55 32)
private def m1_22 : T6 := mk6
  (mk4 32 25 19 30 20 13 15 0 39 32 14 17 15 20 16 1)
  (mk4 45 50 32 35 13 64 11 0 34 47 29 32 14 61 12 9)
  (mk4 44 49 51 50 32 37 15 0 51 44 0 3 27 32 0 1)
  (mk4 49 48 53 52 49 64 32 26 64 63 64 55 64 63 38 32)
private def m1b_0 : T4 :=
  mk4 16 36 15 52 19 64 52 34 54 38 40 29 4 49 36 64
private def m1b_1 : T4 :=
  mk4 48 45 10 60 28 0 26 15 49 12 24 28 12 30 35 0
private def m1b_2 : T4 :=
  mk4 32 52 24 44 12 32 44 36 40 20 32 35 20 28 29 32

private def m2_00 : T6 := mk6
  (mk4 12 11 64 30 18 41 50 16 12 48 16 43 18 54 50 17)
  (mk4 33 56 8 28 51 64 6 26 50 32 25 16 64 50 23 38)
  (mk4 30 49 41 7 44 64 64 30 0 22 41 0 0 64 64 43)
  (mk4 47 64 38 58 45 64 16 60 64 46 55 64 62 44 57 64)
private def m2_01 : T6 := mk6
  (mk4 12 18 64 50 11 41 30 16 30 44 41 64 49 64 7 30)
  (mk4 33 51 8 6 56 64 28 26 47 45 38 16 64 64 58 60)
  (mk4 12 18 16 50 48 54 43 17 0 0 41 64 22 64 0 43)
  (mk4 50 64 25 23 32 50 16 38 64 62 55 57 46 44 64 64)
private def m2_02 : T6 := mk6
  (mk4 24 22 34 49 22 20 49 64 25 44 35 17 23 42 50 32)
  (mk4 64 62 0 15 62 60 15 30 40 59 30 24 38 57 45 39)
  (mk4 25 23 35 50 44 42 17 32 26 45 36 18 45 64 18 0)
  (mk4 40 38 30 45 59 57 24 39 16 35 60 54 35 54 54 48)
private def m2_10 : T6 := mk6
  (mk4 32 24 37 25 19 63 52 40 40 32 53 0 27 43 64 0)
  (mk4 27 11 32 36 46 53 47 51 39 64 28 32 58 42 43 0)
  (mk4 45 37 18 6 32 64 17 5 1 21 11 22 0 32 14 0)
  (mk4 12 0 17 21 47 50 32 60 24 64 13 64 59 64 4 32)
private def m2_11 : T6 := mk6
  (mk4 32 19 37 52 24 63 25 40 45 32 18 17 37 64 6 5)
  (mk4 27 46 32 47 11 53 36 51 12 47 17 32 0 50 21 60)
  (mk4 40 27 53 64 32 43 0 0 1 0 11 14 21 32 22 0)
  (mk4 39 58 28 43 64 42 32 0 24 59 13 4 64 64 64 32)
private def m2_12 : T6 := mk6
  (mk4 32 44 8 36 44 64 36 64 20 32 33 4 32 48 61 32)
  (mk4 56 31 32 48 31 64 48 64 28 60 16 32 3 64 32 48)
  (mk4 20 32 33 61 32 48 4 32 0 16 0 0 16 32 0 0)
  (mk4 28 3 16 32 60 64 32 48 0 32 0 16 32 64 16 32)
private def m2_20 : T6 := mk6
  (mk4 52 52 31 14 34 64 17 0 53 16 8 32 15 42 0 18)
  (mk4 0 48 56 39 23 23 26 9 34 21 36 48 57 64 6 0)
  (mk4 46 46 13 0 20 64 19 2 23 10 0 14 0 0 0 20)
  (mk4 14 14 58 41 0 0 48 7 48 47 38 26 34 21 4 0)
private def m2_21 : T6 := mk6
  (mk4 52 34 31 17 52 64 14 0 46 20 13 19 46 64 0 2)
  (mk4 0 23 56 26 48 23 39 9 14 0 58 48 14 0 41 7)
  (mk4 53 15 8 0 16 42 32 18 23 0 0 0 10 0 14 20)
  (mk4 34 57 36 6 21 64 48 0 48 34 38 4 47 21 26 0)
private def m2_22 : T6 := mk6
  (mk4 40 39 0 24 39 38 24 48 42 20 2 5 41 19 26 29)
  (mk4 30 29 64 34 29 28 34 4 15 47 49 40 14 46 19 10)
  (mk4 42 41 2 26 20 19 5 29 44 22 4 7 22 0 7 10)
  (mk4 15 14 49 19 47 46 40 10 0 32 34 25 32 64 25 16)
private def m2b_0 : T4 :=
  mk4 12 58 14 44 30 24 48 22 26 0 40 58 40 54 42 56
private def m2b_1 : T4 :=
  mk4 32 53 19 64 11 32 38 0 45 26 32 33 0 64 31 32
private def m2b_2 : T4 :=
  mk4 52 34 38 24 6 40 64 10 50 16 24 22 20 42 6 8

private def m0_00 : T6 := mk6
  (mk4 26 31 33 37 40 35 34 37 40 42 31 28 33 36 32 27)
  (mk4 37 33 38 34 36 32 35 31 36 36 35 32 34 34 34 32)
  (mk4 30 45 31 32 36 51 28 28 32 32 32 30 24 32 29 22)
  (mk4 38 32 39 33 47 36 32 32 35 37 35 32 44 45 32 32)
private def m0_01 : T6 := mk6
  (mk4 26 32 35 38 45 33 33 36 38 43 30 27 35 40 32 28)
  (mk4 34 38 38 37 36 32 35 30 41 46 42 32 32 36 32 32)
  (mk4 34 37 31 32 39 42 29 26 32 32 32 31 32 32 31 24)
  (mk4 36 32 38 32 44 34 32 32 33 38 35 32 39 44 32 32)
private def m0_02 : T6 := mk6
  (mk4 20 32 42 34 37 35 42 34 48 46 32 28 30 32 32 27)
  (mk4 38 32 39 33 37 32 36 31 34 36 36 32 35 34 35 32)
  (mk4 37 36 31 32 39 39 30 26 32 32 32 31 29 32 31 27)
  (mk4 36 32 37 33 39 33 32 32 34 38 37 32 40 41 32 32)
private def m0_10 : T6 := mk6
  (mk4 37 31 40 38 40 34 38 34 46 40 32 29 32 32 32 28)
  (mk4 35 32 40 33 37 32 36 31 31 35 34 32 33 34 33 32)
  (mk4 35 34 31 32 38 44 30 26 32 27 32 30 12 32 30 22)
  (mk4 28 32 34 32 38 34 32 32 24 37 34 32 40 42 32 32)
private def m0_11 : T6 := mk6
  (mk4 36 31 36 36 45 33 36 35 42 41 32 28 31 32 32 27)
  (mk4 36 33 40 37 33 32 34 29 37 35 40 32 36 34 33 32)
  (mk4 38 41 32 32 40 43 28 27 32 29 32 30 25 32 31 23)
  (mk4 30 32 37 33 36 34 32 32 24 37 36 32 39 42 32 32)
private def m0_12 : T6 := mk6
  (mk4 34 34 40 36 35 35 37 33 53 42 32 28 32 32 32 27)
  (mk4 38 32 40 34 37 32 36 30 28 34 34 32 36 34 33 32)
  (mk4 35 35 32 31 39 40 30 25 32 30 32 31 21 32 32 25)
  (mk4 34 32 39 32 40 34 32 32 24 36 34 32 36 39 32 32)
private def m0_20 : T6 := mk6
  (mk4 37 39 34 33 39 39 32 25 40 40 32 28 36 38 32 19)
  (mk4 38 32 40 33 36 32 31 24 34 36 37 32 34 36 34 32)
  (mk4 33 30 32 29 37 39 26 21 32 30 32 29 27 30 29 15)
  (mk4 35 32 37 30 40 35 32 32 35 41 39 32 46 49 32 32)
private def m0_21 : T6 := mk6
  (mk4 33 32 33 34 45 37 32 25 38 41 32 29 33 38 32 21)
  (mk4 38 37 39 37 33 32 31 23 39 39 41 32 35 35 33 32)
  (mk4 38 34 32 32 42 37 29 20 32 31 32 31 32 32 31 15)
  (mk4 34 32 34 32 37 34 32 32 36 36 37 32 42 41 32 32)
private def m0_22 : T6 := mk6
  (mk4 32 31 44 26 37 32 40 22 49 44 32 24 34 36 32 20)
  (mk4 37 32 38 32 37 32 32 25 33 37 34 32 33 34 33 32)
  (mk4 37 33 32 27 39 35 30 19 32 32 32 29 32 32 31 15)
  (mk4 40 32 41 35 45 34 32 32 36 40 36 32 41 41 32 32)
private def m0b_0 : T4 :=
  mk4 33 28 44 44 42 33 32 32 24 32 32 32 18 32 32 32
private def m0b_1 : T4 :=
  mk4 33 25 46 42 44 33 32 32 25 32 32 32 19 32 32 32
private def m0b_2 : T4 :=
  mk4 30 26 43 43 41 33 32 32 16 32 32 32 20 32 32 32

private def m1Int (r c : Nat) : T6 :=
  match r, c with
  | 0, 0 => m1_00
  | 0, 1 => m1_01
  | 0, 2 => m1_02
  | 1, 0 => m1_10
  | 1, 1 => m1_11
  | 1, 2 => m1_12
  | 2, 0 => m1_20
  | 2, 1 => m1_21
  | _, _ => m1_22
private def m1Bnd (r : Nat) : T4 :=
  match r with | 0 => m1b_0 | 1 => m1b_1 | _ => m1b_2
private def eval1 (er ec bs : Nat) : T6 := fun a0 a1 a2 b0 b1 b2 =>
  match bs with
  | 0 => m1Int er ec a0 a1 a2 b0 b1 b2
  | 1 => m1Bnd er a1 a2 b1 b2
  | _ => m1Bnd er a1 a0 b1 b0

private lemma c1_i00 : chkInt4 m1_00 m1_10 m1_00 m1_10 = true := by decide +kernel
private lemma c1_i01 : chkInt4 m1_01 m1_11 m1_10 m1_20 = true := by decide +kernel
private lemma c1_i02 : chkInt4 m1_02 m1_12 m1_20 m1_00 = true := by decide +kernel
private lemma c1_i11 : chkInt4 m1_11 m1_21 m1_11 m1_21 = true := by decide +kernel
private lemma c1_i12 : chkInt4 m1_12 m1_22 m1_21 m1_01 = true := by decide +kernel
private lemma c1_i22 : chkInt4 m1_22 m1_02 m1_22 m1_02 = true := by decide +kernel
private lemma c1_t0 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 16 (m1_10 g10 g11 g12 g20 g21 g22)
      (m1b_0 g10 g20 g11 g21) (m1b_1 g11 g21 g12 g22)
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c1_t1 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 16 (m1_11 g10 g11 g12 g20 g21 g22)
      (m1b_1 g10 g20 g11 g21) (m1b_2 g11 g21 g12 g22)
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c1_t2 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 16 (m1_12 g10 g11 g12 g20 g21 g22)
      (m1b_2 g10 g20 g11 g21) (m1b_0 g11 g21 g12 g22)
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c1_b0 : allB6 (fun g00 g01 g02 g10 g11 g12 =>
    chkWin 2 0 (m1_00 g00 g01 g02 g10 g11 g12) 48
      (m1b_0 g10 g00 g11 g01) (m1b_1 g11 g01 g12 g02)
      g00 g01 g02 g10 g11 g12 false false false) = true := rfl
private lemma c1_b1 : allB6 (fun g00 g01 g02 g10 g11 g12 =>
    chkWin 2 0 (m1_01 g00 g01 g02 g10 g11 g12) 48
      (m1b_1 g10 g00 g11 g01) (m1b_2 g11 g01 g12 g02)
      g00 g01 g02 g10 g11 g12 false false false) = true := rfl
private lemma c1_b2 : allB6 (fun g00 g01 g02 g10 g11 g12 =>
    chkWin 2 0 (m1_02 g00 g01 g02 g10 g11 g12) 48
      (m1b_2 g10 g00 g11 g01) (m1b_0 g11 g01 g12 g02)
      g00 g01 g02 g10 g11 g12 false false false) = true := rfl
private lemma c1_c11 : allB4 (fun g11 g12 g21 g22 =>
    chkWin 1 1 16 (m1b_1 g11 g12 g21 g22) 16 (m1b_1 g11 g21 g12 g22)
      false false false false g11 g12 false g21 g22) = true := rfl
private lemma c1_c12 : allB4 (fun g10 g11 g20 g21 =>
    chkWin 1 2 16 (m1b_1 g11 g10 g21 g20) (m1b_0 g10 g20 g11 g21) 48
      false false false g10 g11 false g20 g21 false) = true := rfl
private lemma c1_c22 : allB4 (fun g00 g01 g10 g11 =>
    chkWin 2 2 (m1b_0 g01 g00 g11 g10) 48 (m1b_0 g10 g00 g11 g01) 48
      g00 g01 false g10 g11 false false false false) = true := rfl

private lemma step1_aux (bi bj r c : Nat) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool)
    (hbi : bi < 3) (hr : r < 3) (hc : c < 3)
    (hr1 : bi = 1 → r = 0) (hr2 : bi = 2 → r = 0)
    (hc1 : bj = 1 → c = 0) (hc2 : bj = 2 → c = 0)
    (ht : bi = 1 → g00 = false ∧ g01 = false ∧ g02 = false)
    (hb : bi = 2 → g20 = false ∧ g21 = false ∧ g22 = false)
    (hl : bj = 1 → g00 = false ∧ g10 = false ∧ g20 = false)
    (hri : bj = 2 → g02 = false ∧ g12 = false ∧ g22 = false)
    (hord : (bi = 0 ∧ bj = 0 ∧ r ≤ c) ∨ (bi ≠ 0 ∧ bj = 0) ∨ (bi = 1 ∧ bj = 1) ∨
            (bi = 1 ∧ bj = 2) ∨ (bi = 2 ∧ bj = 2)) :
    ((if bi = 2 then 48 else eval1 ((r + 1) % 3) c bj g10 g11 g12 g20 g21 g22 : Nat) : ℤ)
    - ((if bi = 1 then 16 else eval1 r c bj g00 g01 g02 g10 g11 g12 : Nat) : ℤ)
    + ((if bj = 2 then 48 else eval1 ((c + 1) % 3) r bi g01 g11 g21 g02 g12 g22 : Nat) : ℤ)
    - ((if bj = 1 then 16 else eval1 c r bi g00 g10 g20 g01 g11 g21 : Nat) : ℤ)
    ≤ cost32Z bi bj g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  rcases hord with ⟨rfl, rfl, hrc⟩ | ⟨hbi0, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcases : (r = 0 ∧ c = 0) ∨ (r = 0 ∧ c = 1) ∨ (r = 0 ∧ c = 2) ∨
        (r = 1 ∧ c = 1) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_of_chkInt (of_allB9 c1_i00 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c1_i01 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c1_i02 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c1_i11 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c1_i12 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c1_i22 g00 g01 g02 g10 g11 g12 g20 g21 g22)
  · have hbi' : bi = 1 ∨ bi = 2 := by omega
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hbi' with rfl | rfl
    · obtain rfl := hr1 rfl; obtain ⟨rfl, rfl, rfl⟩ := ht rfl
      rcases hc' with rfl | rfl | rfl
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c1_t0 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c1_t1 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c1_t2 g10 g11 g12 g20 g21 g22)
    · obtain rfl := hr2 rfl; obtain ⟨rfl, rfl, rfl⟩ := hb rfl
      rcases hc' with rfl | rfl | rfl
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c1_b0 g00 g01 g02 g10 g11 g12)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c1_b1 g00 g01 g02 g10 g11 g12)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c1_b2 g00 g01 g02 g10 g11 g12)
  · obtain rfl := hr1 rfl; obtain rfl := hc1 rfl
    obtain ⟨rfl, rfl, rfl⟩ := ht rfl; obtain ⟨_, rfl, rfl⟩ := hl rfl
    exact le_of_chkWin (by omega) (by omega) (of_allB4 c1_c11 g11 g12 g21 g22)
  · obtain rfl := hr1 rfl; obtain rfl := hc2 rfl
    obtain ⟨rfl, rfl, rfl⟩ := ht rfl; obtain ⟨_, rfl, rfl⟩ := hri rfl
    exact le_of_chkWin (by omega) (by omega) (of_allB4 c1_c12 g10 g11 g20 g21)
  · obtain rfl := hr2 rfl; obtain rfl := hc2 rfl
    obtain ⟨rfl, rfl, rfl⟩ := hb rfl; obtain ⟨rfl, rfl, _⟩ := hri rfl
    exact le_of_chkWin (by omega) (by omega) (of_allB4 c1_c22 g00 g01 g10 g11)

private lemma step1 (bi bj r c : Nat) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool)
    (hbi : bi < 3) (hbj : bj < 3) (hr : r < 3) (hc : c < 3)
    (hr1 : bi = 1 → r = 0) (hr2 : bi = 2 → r = 0)
    (hc1 : bj = 1 → c = 0) (hc2 : bj = 2 → c = 0)
    (ht : bi = 1 → g00 = false ∧ g01 = false ∧ g02 = false)
    (hb : bi = 2 → g20 = false ∧ g21 = false ∧ g22 = false)
    (hl : bj = 1 → g00 = false ∧ g10 = false ∧ g20 = false)
    (hri : bj = 2 → g02 = false ∧ g12 = false ∧ g22 = false) :
    ((if bi = 2 then 48 else eval1 ((r + 1) % 3) c bj g10 g11 g12 g20 g21 g22 : Nat) : ℤ)
    - ((if bi = 1 then 16 else eval1 r c bj g00 g01 g02 g10 g11 g12 : Nat) : ℤ)
    + ((if bj = 2 then 48 else eval1 ((c + 1) % 3) r bi g01 g11 g21 g02 g12 g22 : Nat) : ℤ)
    - ((if bj = 1 then 16 else eval1 c r bi g00 g10 g20 g01 g11 g21 : Nat) : ℤ)
    ≤ cost32Z bi bj g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  by_cases hord : (bi = 0 ∧ bj = 0 ∧ r ≤ c) ∨ (bi ≠ 0 ∧ bj = 0) ∨ (bi = 1 ∧ bj = 1) ∨
      (bi = 1 ∧ bj = 2) ∨ (bi = 2 ∧ bj = 2)
  · exact step1_aux bi bj r c g00 g01 g02 g10 g11 g12 g20 g21 g22
      hbi hr hc hr1 hr2 hc1 hc2 ht hb hl hri hord
  · have h := step1_aux bj bi c r g00 g10 g20 g01 g11 g21 g02 g12 g22
      hbj hc hr hc1 hc2 hr1 hr2 hl hri ht hb (by omega)
    rw [cost32Z_symm] at h
    omega

private def m2Int (r c : Nat) : T6 :=
  match r, c with
  | 0, 0 => m2_00
  | 0, 1 => m2_01
  | 0, 2 => m2_02
  | 1, 0 => m2_10
  | 1, 1 => m2_11
  | 1, 2 => m2_12
  | 2, 0 => m2_20
  | 2, 1 => m2_21
  | _, _ => m2_22
private def m2Bnd (r : Nat) : T4 :=
  match r with | 0 => m2b_0 | 1 => m2b_1 | _ => m2b_2
private def eval2 (er ec bs : Nat) : T6 := fun a0 a1 a2 b0 b1 b2 =>
  match bs with
  | 0 => m2Int er ec a0 a1 a2 b0 b1 b2
  | 1 => m2Bnd er a1 a2 b1 b2
  | _ => m2Bnd er a1 a0 b1 b0

private lemma c2_i00 : chkInt4 m2_00 m2_10 m2_00 m2_10 = true := by decide +kernel
private lemma c2_i01 : chkInt4 m2_01 m2_11 m2_10 m2_20 = true := by decide +kernel
private lemma c2_i02 : chkInt4 m2_02 m2_12 m2_20 m2_00 = true := by decide +kernel
private lemma c2_i11 : chkInt4 m2_11 m2_21 m2_11 m2_21 = true := by decide +kernel
private lemma c2_i12 : chkInt4 m2_12 m2_22 m2_21 m2_01 = true := by decide +kernel
private lemma c2_i22 : chkInt4 m2_22 m2_02 m2_22 m2_02 = true := by decide +kernel
private lemma c2_t0 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 16 (m2_10 g10 g11 g12 g20 g21 g22)
      (m2b_0 g10 g20 g11 g21) (m2b_1 g11 g21 g12 g22)
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c2_t1 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 16 (m2_11 g10 g11 g12 g20 g21 g22)
      (m2b_1 g10 g20 g11 g21) (m2b_2 g11 g21 g12 g22)
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c2_t2 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 16 (m2_12 g10 g11 g12 g20 g21 g22)
      (m2b_2 g10 g20 g11 g21) (m2b_0 g11 g21 g12 g22)
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c2_b0 : allB6 (fun g00 g01 g02 g10 g11 g12 =>
    chkWin 2 0 (m2_10 g00 g01 g02 g10 g11 g12) 48
      (m2b_0 g10 g00 g11 g01) (m2b_1 g11 g01 g12 g02)
      g00 g01 g02 g10 g11 g12 false false false) = true := rfl
private lemma c2_b1 : allB6 (fun g00 g01 g02 g10 g11 g12 =>
    chkWin 2 0 (m2_11 g00 g01 g02 g10 g11 g12) 48
      (m2b_1 g10 g00 g11 g01) (m2b_2 g11 g01 g12 g02)
      g00 g01 g02 g10 g11 g12 false false false) = true := rfl
private lemma c2_b2 : allB6 (fun g00 g01 g02 g10 g11 g12 =>
    chkWin 2 0 (m2_12 g00 g01 g02 g10 g11 g12) 48
      (m2b_2 g10 g00 g11 g01) (m2b_0 g11 g01 g12 g02)
      g00 g01 g02 g10 g11 g12 false false false) = true := rfl
private lemma c2_c11 : allB4 (fun g11 g12 g21 g22 =>
    chkWin 1 1 16 (m2b_1 g11 g12 g21 g22) 16 (m2b_1 g11 g21 g12 g22)
      false false false false g11 g12 false g21 g22) = true := rfl
private lemma c2_c12 : allB4 (fun g10 g11 g20 g21 =>
    chkWin 1 2 16 (m2b_1 g11 g10 g21 g20) (m2b_1 g10 g20 g11 g21) 48
      false false false g10 g11 false g20 g21 false) = true := rfl
private lemma c2_c22 : allB4 (fun g00 g01 g10 g11 =>
    chkWin 2 2 (m2b_1 g01 g00 g11 g10) 48 (m2b_1 g10 g00 g11 g01) 48
      g00 g01 false g10 g11 false false false false) = true := rfl

private lemma step2_aux (bi bj r c : Nat) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool)
    (hbi : bi < 3) (hr : r < 3) (hc : c < 3)
    (hr1 : bi = 1 → r = 0) (hr2 : bi = 2 → r = 1)
    (hc1 : bj = 1 → c = 0) (hc2 : bj = 2 → c = 1)
    (ht : bi = 1 → g00 = false ∧ g01 = false ∧ g02 = false)
    (hb : bi = 2 → g20 = false ∧ g21 = false ∧ g22 = false)
    (hl : bj = 1 → g00 = false ∧ g10 = false ∧ g20 = false)
    (hri : bj = 2 → g02 = false ∧ g12 = false ∧ g22 = false)
    (hord : (bi = 0 ∧ bj = 0 ∧ r ≤ c) ∨ (bi ≠ 0 ∧ bj = 0) ∨ (bi = 1 ∧ bj = 1) ∨
            (bi = 1 ∧ bj = 2) ∨ (bi = 2 ∧ bj = 2)) :
    ((if bi = 2 then 48 else eval2 ((r + 1) % 3) c bj g10 g11 g12 g20 g21 g22 : Nat) : ℤ)
    - ((if bi = 1 then 16 else eval2 r c bj g00 g01 g02 g10 g11 g12 : Nat) : ℤ)
    + ((if bj = 2 then 48 else eval2 ((c + 1) % 3) r bi g01 g11 g21 g02 g12 g22 : Nat) : ℤ)
    - ((if bj = 1 then 16 else eval2 c r bi g00 g10 g20 g01 g11 g21 : Nat) : ℤ)
    ≤ cost32Z bi bj g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  rcases hord with ⟨rfl, rfl, hrc⟩ | ⟨hbi0, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcases : (r = 0 ∧ c = 0) ∨ (r = 0 ∧ c = 1) ∨ (r = 0 ∧ c = 2) ∨
        (r = 1 ∧ c = 1) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_of_chkInt (of_allB9 c2_i00 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c2_i01 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c2_i02 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c2_i11 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c2_i12 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · exact le_of_chkInt (of_allB9 c2_i22 g00 g01 g02 g10 g11 g12 g20 g21 g22)
  · have hbi' : bi = 1 ∨ bi = 2 := by omega
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hbi' with rfl | rfl
    · obtain rfl := hr1 rfl; obtain ⟨rfl, rfl, rfl⟩ := ht rfl
      rcases hc' with rfl | rfl | rfl
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c2_t0 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c2_t1 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c2_t2 g10 g11 g12 g20 g21 g22)
    · obtain rfl := hr2 rfl; obtain ⟨rfl, rfl, rfl⟩ := hb rfl
      rcases hc' with rfl | rfl | rfl
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c2_b0 g00 g01 g02 g10 g11 g12)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c2_b1 g00 g01 g02 g10 g11 g12)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c2_b2 g00 g01 g02 g10 g11 g12)
  · obtain rfl := hr1 rfl; obtain rfl := hc1 rfl
    obtain ⟨rfl, rfl, rfl⟩ := ht rfl; obtain ⟨_, rfl, rfl⟩ := hl rfl
    exact le_of_chkWin (by omega) (by omega) (of_allB4 c2_c11 g11 g12 g21 g22)
  · obtain rfl := hr1 rfl; obtain rfl := hc2 rfl
    obtain ⟨rfl, rfl, rfl⟩ := ht rfl; obtain ⟨_, rfl, rfl⟩ := hri rfl
    exact le_of_chkWin (by omega) (by omega) (of_allB4 c2_c12 g10 g11 g20 g21)
  · obtain rfl := hr2 rfl; obtain rfl := hc2 rfl
    obtain ⟨rfl, rfl, rfl⟩ := hb rfl; obtain ⟨rfl, rfl, _⟩ := hri rfl
    exact le_of_chkWin (by omega) (by omega) (of_allB4 c2_c22 g00 g01 g10 g11)

private lemma step2 (bi bj r c : Nat) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool)
    (hbi : bi < 3) (hbj : bj < 3) (hr : r < 3) (hc : c < 3)
    (hr1 : bi = 1 → r = 0) (hr2 : bi = 2 → r = 1)
    (hc1 : bj = 1 → c = 0) (hc2 : bj = 2 → c = 1)
    (ht : bi = 1 → g00 = false ∧ g01 = false ∧ g02 = false)
    (hb : bi = 2 → g20 = false ∧ g21 = false ∧ g22 = false)
    (hl : bj = 1 → g00 = false ∧ g10 = false ∧ g20 = false)
    (hri : bj = 2 → g02 = false ∧ g12 = false ∧ g22 = false) :
    ((if bi = 2 then 48 else eval2 ((r + 1) % 3) c bj g10 g11 g12 g20 g21 g22 : Nat) : ℤ)
    - ((if bi = 1 then 16 else eval2 r c bj g00 g01 g02 g10 g11 g12 : Nat) : ℤ)
    + ((if bj = 2 then 48 else eval2 ((c + 1) % 3) r bi g01 g11 g21 g02 g12 g22 : Nat) : ℤ)
    - ((if bj = 1 then 16 else eval2 c r bi g00 g10 g20 g01 g11 g21 : Nat) : ℤ)
    ≤ cost32Z bi bj g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  by_cases hord : (bi = 0 ∧ bj = 0 ∧ r ≤ c) ∨ (bi ≠ 0 ∧ bj = 0) ∨ (bi = 1 ∧ bj = 1) ∨
      (bi = 1 ∧ bj = 2) ∨ (bi = 2 ∧ bj = 2)
  · exact step2_aux bi bj r c g00 g01 g02 g10 g11 g12 g20 g21 g22
      hbi hr hc hr1 hr2 hc1 hc2 ht hb hl hri hord
  · have h := step2_aux bj bi c r g00 g10 g20 g01 g11 g21 g02 g12 g22
      hbj hc hr hc1 hc2 hr1 hr2 hl hri ht hb (by omega)
    rw [cost32Z_symm] at h
    omega

private def m0Int (r c : Nat) : T6 :=
  match r, c with
  | 0, 0 => m0_00
  | 0, 1 => m0_01
  | 0, 2 => m0_02
  | 1, 0 => m0_10
  | 1, 1 => m0_11
  | 1, 2 => m0_12
  | 2, 0 => m0_20
  | 2, 1 => m0_21
  | _, _ => m0_22
private def m0Bnd (r : Nat) : T4 :=
  match r with | 0 => m0b_0 | 1 => m0b_1 | _ => m0b_2
private def eval0 (hi : Bool) (er ec bs : Nat) : T6 :=
  fun a0 a1 a2 b0 b1 b2 =>
    if hi then
      if bs = 0 then m0Int er ec a0 a1 a2 b0 b1 b2 else m0Bnd er a0 a1 b0 b1
    else
      if bs = 0 then rev6 (m0Int ((3 - er) % 3) ((2 - ec) % 3)) a0 a1 a2 b0 b1 b2
      else Nat.sub 64 (m0Bnd ((3 - er) % 3) b2 b1 a2 a1)

private lemma c0_u00 : chkInt4 m0_00 m0_10 (rev6 m0_02) (rev6 m0_22) = true := by decide +kernel
private lemma c0_u01 : chkInt4 m0_01 m0_11 (rev6 m0_22) (rev6 m0_12) = true := by decide +kernel
private lemma c0_u02 : chkInt4 m0_02 m0_12 (rev6 m0_12) (rev6 m0_02) = true := by decide +kernel
private lemma c0_u10 : chkInt4 m0_10 m0_20 (rev6 m0_01) (rev6 m0_21) = true := by decide +kernel
private lemma c0_u11 : chkInt4 m0_11 m0_21 (rev6 m0_21) (rev6 m0_11) = true := by decide +kernel
private lemma c0_u12 : chkInt4 m0_12 m0_22 (rev6 m0_11) (rev6 m0_01) = true := by decide +kernel
private lemma c0_u20 : chkInt4 m0_20 m0_00 (rev6 m0_00) (rev6 m0_20) = true := by decide +kernel
private lemma c0_u21 : chkInt4 m0_21 m0_01 (rev6 m0_20) (rev6 m0_10) = true := by decide +kernel
private lemma c0_u22 : chkInt4 m0_22 m0_02 (rev6 m0_10) (rev6 m0_00) = true := by decide +kernel
private lemma c0_d0 : chkInt4 m0_00 (rev6 m0_22) m0_00 (rev6 m0_22) = true := by decide +kernel
private lemma c0_d1 : chkInt4 m0_11 (rev6 m0_11) m0_11 (rev6 m0_11) = true := by decide +kernel
private lemma c0_d2 : chkInt4 m0_22 (rev6 m0_00) m0_22 (rev6 m0_00) = true := by decide +kernel
private lemma c0_t0 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 24 (m0_10 g10 g11 g12 g20 g21 g22)
      (Nat.sub 64 (m0b_0 g21 g11 g20 g10))
      (Nat.sub 64 (m0b_2 g22 g12 g21 g11))
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c0_t1 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 24 (m0_11 g10 g11 g12 g20 g21 g22)
      (Nat.sub 64 (m0b_2 g21 g11 g20 g10))
      (Nat.sub 64 (m0b_1 g22 g12 g21 g11))
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c0_t2 : allB6 (fun g10 g11 g12 g20 g21 g22 =>
    chkWin 1 0 24 (m0_12 g10 g11 g12 g20 g21 g22)
      (Nat.sub 64 (m0b_1 g21 g11 g20 g10))
      (Nat.sub 64 (m0b_0 g22 g12 g21 g11))
      false false false g10 g11 g12 g20 g21 g22) = true := rfl
private lemma c0_r0 : allB6 (fun g00 g01 g10 g11 g20 g21 =>
    chkWin 0 2 (m0b_0 g00 g01 g10 g11) (m0b_1 g10 g11 g20 g21)
      (rev6 m0_12 g00 g10 g20 g01 g11 g21) 40
      g00 g01 false g10 g11 false g20 g21 false) = true := rfl
private lemma c0_r1 : allB6 (fun g00 g01 g10 g11 g20 g21 =>
    chkWin 0 2 (m0b_1 g00 g01 g10 g11) (m0b_2 g10 g11 g20 g21)
      (rev6 m0_11 g00 g10 g20 g01 g11 g21) 40
      g00 g01 false g10 g11 false g20 g21 false) = true := rfl
private lemma c0_r2 : allB6 (fun g00 g01 g10 g11 g20 g21 =>
    chkWin 0 2 (m0b_2 g00 g01 g10 g11) (m0b_0 g10 g11 g20 g21)
      (rev6 m0_10 g00 g10 g20 g01 g11 g21) 40
      g00 g01 false g10 g11 false g20 g21 false) = true := rfl
private lemma c0_c12 : allB4 (fun g10 g11 g20 g21 =>
    chkWin 1 2 24 (m0b_1 g10 g11 g20 g21)
      (Nat.sub 64 (m0b_1 g21 g11 g20 g10)) 40
      false false false g10 g11 false g20 g21 false) = true := rfl
private lemma c0_c11 : allB4 (fun g11 g12 g21 g22 =>
    chkWin 1 1 24 (Nat.sub 64 (m0b_2 g22 g21 g12 g11))
      24 (Nat.sub 64 (m0b_2 g22 g12 g21 g11))
      false false false false g11 g12 false g21 g22) = true := rfl
private lemma c0_c22 : allB4 (fun g00 g01 g10 g11 =>
    chkWin 2 2 (m0b_2 g00 g01 g10 g11) 40 (m0b_2 g00 g10 g01 g11) 40
      g00 g01 false g10 g11 false false false false) = true := rfl

private lemma step0_le (i j bi bj r c : Nat) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : Bool)
    (hij : i ≤ j) (hbi : bi < 3) (hbj : bj < 3) (hr : r < 3) (hc : c < 3)
    (hr1 : bi = 1 → r = 0) (hr2 : bi = 2 → r = 2)
    (hc2 : bj = 2 → c = 2)
    (heq : i = j → bi = bj ∧ r = c)
    (hlt : i < j → bj ≠ 1 ∧ bi ≠ 2)
    (ht : bi = 1 → g00 = false ∧ g01 = false ∧ g02 = false)
    (hb : bi = 2 → g20 = false ∧ g21 = false ∧ g22 = false)
    (hl : bj = 1 → g00 = false ∧ g10 = false ∧ g20 = false)
    (hri : bj = 2 → g02 = false ∧ g12 = false ∧ g22 = false) :
    ((if bi = 2 then 40 else
        eval0 (decide (i + 1 ≤ j)) ((r + 1) % 3) c bj g10 g11 g12 g20 g21 g22 : Nat) : ℤ)
    - ((if bi = 1 then 24 else
        eval0 (decide (i ≤ j)) r c bj g00 g01 g02 g10 g11 g12 : Nat) : ℤ)
    + ((if bj = 2 then 40 else
        eval0 (decide (j + 1 ≤ i)) ((c + 1) % 3) r bi g01 g11 g21 g02 g12 g22 : Nat) : ℤ)
    - ((if bj = 1 then 24 else
        eval0 (decide (j ≤ i)) c r bi g00 g10 g20 g01 g11 g21 : Nat) : ℤ)
    ≤ cost32Z bi bj g00 g01 g02 g10 g11 g12 g20 g21 g22 := by
  rcases Nat.eq_or_lt_of_le hij with h1 | h1
  · obtain ⟨hbb, hrc⟩ := heq h1; subst hbb; subst hrc
    have d1 : decide (i + 1 ≤ j) = false := decide_eq_false (by omega)
    have d2 : decide (i ≤ j) = true := decide_eq_true (by omega)
    have d3 : decide (j + 1 ≤ i) = false := decide_eq_false (by omega)
    have d4 : decide (j ≤ i) = true := decide_eq_true (by omega)
    rw [d1, d2, d3, d4]
    have hbi' : bi = 0 ∨ bi = 1 ∨ bi = 2 := by omega
    rcases hbi' with rfl | rfl | rfl
    · have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr' with rfl | rfl | rfl
      · exact le_of_chkInt (of_allB9 c0_d0 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_d1 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_d2 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · obtain rfl := hr1 rfl; obtain ⟨rfl, rfl, rfl⟩ := ht rfl; obtain ⟨_, rfl, rfl⟩ := hl rfl
      exact le_of_chkWin (by omega) (by omega) (of_allB4 c0_c11 g11 g12 g21 g22)
    · obtain rfl := hr2 rfl; obtain ⟨rfl, rfl, rfl⟩ := hb rfl; obtain ⟨rfl, rfl, _⟩ := hri rfl
      exact le_of_chkWin (by omega) (by omega) (of_allB4 c0_c22 g00 g01 g10 g11)
  · obtain ⟨hbj1, hbi2⟩ := hlt h1
    have d1 : decide (i + 1 ≤ j) = true := decide_eq_true (by omega)
    have d2 : decide (i ≤ j) = true := decide_eq_true (by omega)
    have d3 : decide (j + 1 ≤ i) = false := decide_eq_false (by omega)
    have d4 : decide (j ≤ i) = false := decide_eq_false (by omega)
    rw [d1, d2, d3, d4]
    have hbi' : bi = 0 ∨ bi = 1 := by omega
    have hbj' : bj = 0 ∨ bj = 2 := by omega
    rcases hbi' with rfl | rfl <;> rcases hbj' with rfl | rfl
    · have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hr' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
      · exact le_of_chkInt (of_allB9 c0_u00 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u01 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u02 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u10 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u11 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u12 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u20 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u21 g00 g01 g02 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkInt (of_allB9 c0_u22 g00 g01 g02 g10 g11 g12 g20 g21 g22)
    · obtain rfl := hc2 rfl; obtain ⟨rfl, rfl, rfl⟩ := hri rfl
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr' with rfl | rfl | rfl
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c0_r0 g00 g01 g10 g11 g20 g21)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c0_r1 g00 g01 g10 g11 g20 g21)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c0_r2 g00 g01 g10 g11 g20 g21)
    · obtain rfl := hr1 rfl; obtain ⟨rfl, rfl, rfl⟩ := ht rfl
      have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hc' with rfl | rfl | rfl
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c0_t0 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c0_t1 g10 g11 g12 g20 g21 g22)
      · exact le_of_chkWin (by omega) (by omega) (of_allB6 c0_t2 g10 g11 g12 g20 g21 g22)
    · obtain rfl := hr1 rfl; obtain rfl := hc2 rfl
      obtain ⟨rfl, rfl, rfl⟩ := ht rfl; obtain ⟨_, rfl, rfl⟩ := hri rfl
      exact le_of_chkWin (by omega) (by omega) (of_allB4 c0_c12 g10 g11 g20 g21)

/-! ### Part 2: Exact 32 * w_local summation identity and 2D telescoping -/

private def btag (M k : Nat) : Nat := if k = 0 then 1 else if k + 1 = M then 2 else 0

private lemma btag_lt (M k : Nat) : btag M k < 3 := by
  unfold btag; by_cases h1 : k = 0
  · simp [h1]
  · by_cases h2 : k + 1 = M <;> simp [h1, h2]

private lemma btag_eq_one {M : Nat} (k : Nat) : btag M k = 1 ↔ k = 0 := by
  unfold btag; by_cases h1 : k = 0
  · simp [h1]
  · by_cases h2 : k + 1 = M <;> simp [h1, h2]

private lemma btag_eq_two {M : Nat} (hM : 2 ≤ M) (k : Nat) : btag M k = 2 ↔ k + 1 = M := by
  unfold btag; by_cases h1 : k = 0
  · simp [h1]; omega
  · by_cases h2 : k + 1 = M <;> simp [h1, h2]

private lemma sum_ite_eq_zero {M : Nat} (hM : 1 ≤ M) (f : Nat → ℤ) :
    ∑ i ∈ Finset.range M, (if i = 0 then f i else 0) = f 0 := by
  rw [Finset.sum_ite_eq' (Finset.range M) 0 f, ite_eq_left (Finset.mem_range.mpr (by omega))]

private lemma sum_ite_eq_last {M : Nat} (hM : 1 ≤ M) (f : Nat → ℤ) :
    ∑ i ∈ Finset.range M, (if i + 1 = M then f i else 0) = f (M - 1) := by
  have heq : ∀ i ∈ Finset.range M,
      (if i + 1 = M then f i else 0) = if i = M - 1 then f i else 0 := by
    intro i _; by_cases h : i + 1 = M
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq' (Finset.range M) (M - 1) f,
    ite_eq_left (Finset.mem_range.mpr (by omega))]

private lemma sum_share_1d {M : Nat} (hM : 1 ≤ M) (f : Nat → ℤ) :
    ∑ i ∈ Finset.range M,
      ((if i = 0 then (2 : ℤ) else 1) * f i + (if i + 1 = M then (2 : ℤ) else 1) * f (i + 1)) =
      2 * ∑ p ∈ Finset.range (M + 1), f p := by
  have hrew : ∀ i ∈ Finset.range M,
      (if i = 0 then (2 : ℤ) else 1) * f i + (if i + 1 = M then (2 : ℤ) else 1) * f (i + 1) =
      (f i + if i + 1 = M then f (i + 1) else 0) +
      (f (i + 1) + if i = 0 then f i else 0) := by
    intro i _; split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_ite_eq_zero hM f, sum_ite_eq_last hM (fun i => f (i + 1)),
    show M - 1 + 1 = M by omega, ← Finset.sum_range_succ, ← Finset.sum_range_succ']
  ring

private lemma sum_shift_pad {M : Nat} (f : Nat → ℤ) (h0 : f 0 = 0) (h1 : f (M + 1) = 0) :
    ∑ i ∈ Finset.range (M + 1), f (i + 1) = ∑ i ∈ Finset.range (M + 1), f i := by
  have a1 := Finset.sum_range_succ f (M + 1)
  have a2 := Finset.sum_range_succ' f (M + 1)
  omega

private lemma sum_deg_1d {M : Nat} (hM : 1 ≤ M) (f : Nat → ℤ)
    (h0 : f 0 = 0) (h1 : f (M + 1) = 0) :
    ∑ i ∈ Finset.range M,
      (f (i + 1) * ((if i = 0 then (1 : ℤ) else 0) + (if i + 1 = M then 1 else 0)) +
        (1 - f (i + 1)) * (f i + f (i + 2))) =
      2 * (∑ p ∈ Finset.range (M + 1), f p) -
      2 * (∑ p ∈ Finset.range (M + 1), f p * f (p + 1)) := by
  have hrew : ∀ i ∈ Finset.range M,
      f (i + 1) * ((if i = 0 then (1 : ℤ) else 0) + (if i + 1 = M then 1 else 0)) +
        (1 - f (i + 1)) * (f i + f (i + 2)) =
      (f i + if i + 1 = M then f (i + 1) else 0) +
      (f (i + 2) + if i = 0 then f (i + 1) else 0) -
      f i * f (i + 1) - f (i + 1) * f (i + 2) := by
    intro i _; split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ite_eq_last hM (fun i => f (i + 1)), sum_ite_eq_zero hM (fun i => f (i + 1)),
    show M - 1 + 1 = M by omega]
  have s1 : ∑ i ∈ Finset.range M, f i + f M = ∑ p ∈ Finset.range (M + 1), f p :=
    (Finset.sum_range_succ f M).symm
  have s2 : ∑ i ∈ Finset.range M, f (i + 2) + f 1 = ∑ p ∈ Finset.range (M + 1), f p := by
    have := (Finset.sum_range_succ' (fun p => f (p + 1)) M).symm
    rw [this, sum_shift_pad f h0 h1]
  have e1 : ∑ i ∈ Finset.range M, f i * f (i + 1) =
      ∑ p ∈ Finset.range (M + 1), f p * f (p + 1) := by
    rw [Finset.sum_range_succ (fun p => f p * f (p + 1)) M, h1, mul_zero, add_zero]
  have e2 : ∑ i ∈ Finset.range M, f (i + 1) * f (i + 2) =
      ∑ p ∈ Finset.range (M + 1), f p * f (p + 1) := by
    rw [Finset.sum_range_succ' (fun p => f p * f (p + 1)) M, h0, zero_mul, add_zero]
  rw [Nat.zero_add]; omega

private def cntV (M : Nat) (h : Nat → Nat → Bool) : ℤ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), b2z (h i j)
private def cntEH (M : Nat) (h : Nat → Nat → Bool) : ℤ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), b2z (h i j) * b2z (h i (j + 1))
private def cntEV (M : Nat) (h : Nat → Nat → Bool) : ℤ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), b2z (h i j) * b2z (h (i + 1) j)
private def cntF4 (M : Nat) (h : Nat → Nat → Bool) : ℤ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
    b2z (h i j) * b2z (h i (j + 1)) * b2z (h (i + 1) j) * b2z (h (i + 1) (j + 1))
private def cntU (M : Nat) (h : Nat → Nat → Bool) : ℤ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
    undomZ (h i (j + 1)) (h (i + 2) (j + 1)) (h (i + 1) j) (h (i + 1) (j + 2))
      (h (i + 1) (j + 1))

private lemma sum_cost32Z {M : Nat} (hM : 2 ≤ M) (h : Nat → Nat → Bool)
    (hpad : ∀ i j, i = 0 ∨ M < i ∨ j = 0 ∨ M < j → h i j = false) :
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      cost32Z (btag M i) (btag M j)
        (h i j) (h i (j + 1)) (h i (j + 2))
        (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
        (h (i + 2) j) (h (i + 2) (j + 1)) (h (i + 2) (j + 2)) =
      32 * (3 * (2 * cntV M h - cntEH M h - cntEV M h + cntF4 M h + cntU M h) -
        (M : ℤ) * M) := by
  have hz0 : ∀ i j, i = 0 ∨ M < i ∨ j = 0 ∨ M < j → b2z (h i j) = 0 := by
    intro i j hp; simp [hpad i j hp, b2z]
  have hb1 : ∀ k, (btag M k = 1) ↔ k = 0 := btag_eq_one
  have hb2 : ∀ k, (btag M k = 2) ↔ k + 1 = M := btag_eq_two hM
  let q : Nat → Nat → ℤ := fun p r => qZ (h p r) (h p (r + 1)) (h (p + 1) r) (h (p + 1) (r + 1))
  let dv : Nat → Nat → ℤ := fun i j =>
    b2z (h (i + 1) (j + 1)) * ((if i = 0 then 1 else 0) + (if i + 1 = M then 1 else 0)) +
      (1 - b2z (h (i + 1) (j + 1))) * (b2z (h i (j + 1)) + b2z (h (i + 2) (j + 1)))
  let dh : Nat → Nat → ℤ := fun i j =>
    b2z (h (i + 1) (j + 1)) * ((if j = 0 then 1 else 0) + (if j + 1 = M then 1 else 0)) +
      (1 - b2z (h (i + 1) (j + 1))) * (b2z (h (i + 1) j) + b2z (h (i + 1) (j + 2)))
  let ps : Nat → Nat → ℤ := fun i j =>
    (if i = 0 then (2 : ℤ) else 1) *
      ((if j = 0 then (2 : ℤ) else 1) * q i j +
        (if j + 1 = M then (2 : ℤ) else 1) * q i (j + 1)) +
    (if i + 1 = M then (2 : ℤ) else 1) *
      ((if j = 0 then (2 : ℤ) else 1) * q (i + 1) j +
        (if j + 1 = M then (2 : ℤ) else 1) * q (i + 1) (j + 1))
  have hsplit : ∀ i j,
      cost32Z (btag M i) (btag M j)
        (h i j) (h i (j + 1)) (h i (j + 2))
        (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
        (h (i + 2) j) (h (i + 2) (j + 1)) (h (i + 2) (j + 2)) =
      32 * dv i j + 32 * dh i j + 32 * (b2z (h (i + 1) (j + 1)) - 1) +
      96 * undomZ (h i (j + 1)) (h (i + 2) (j + 1)) (h (i + 1) j) (h (i + 1) (j + 2))
        (h (i + 1) (j + 1)) + 2 * ps i j := by
    intro i j
    simp only [cost32Z, hb1, hb2, dv, dh, ps, q]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdh : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, dh i j =
      2 * cntV M h - 2 * cntEH M h := by
    have h1 : ∀ i, ∑ j ∈ Finset.range M, dh i j =
        2 * (∑ r ∈ Finset.range (M + 1), b2z (h (i + 1) r)) -
        2 * (∑ r ∈ Finset.range (M + 1), b2z (h (i + 1) r) * b2z (h (i + 1) (r + 1))) := by
      intro i
      exact sum_deg_1d (by omega) (fun r => b2z (h (i + 1) r))
        (hz0 _ 0 (by omega)) (hz0 _ (M + 1) (by omega))
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hv : ∑ i ∈ Finset.range M, ∑ r ∈ Finset.range (M + 1), b2z (h (i + 1) r) = cntV M h := by
      rw [cntV, Finset.sum_range_succ']
      simp [hz0 0 _ (Or.inl rfl)]
    have he : ∑ i ∈ Finset.range M, ∑ r ∈ Finset.range (M + 1),
        b2z (h (i + 1) r) * b2z (h (i + 1) (r + 1)) = cntEH M h := by
      rw [cntEH, Finset.sum_range_succ']
      simp [hz0 0 _ (Or.inl rfl)]
    rw [hv, he]
  have hdv : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, dv i j =
      2 * cntV M h - 2 * cntEV M h := by
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ i ∈ Finset.range M, dv i j =
        2 * (∑ p ∈ Finset.range (M + 1), b2z (h p (j + 1))) -
        2 * (∑ p ∈ Finset.range (M + 1), b2z (h p (j + 1)) * b2z (h (p + 1) (j + 1))) := by
      intro j
      exact sum_deg_1d (by omega) (fun p => b2z (h p (j + 1)))
        (hz0 0 _ (by omega)) (hz0 (M + 1) _ (by omega))
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hv : ∑ j ∈ Finset.range M, ∑ p ∈ Finset.range (M + 1), b2z (h p (j + 1)) = cntV M h := by
      conv_rhs => rw [cntV, Finset.sum_comm, Finset.sum_range_succ']
      simp [hz0 _ 0 (Or.inr (Or.inr (Or.inl rfl)))]
    have he : ∑ j ∈ Finset.range M, ∑ p ∈ Finset.range (M + 1),
        b2z (h p (j + 1)) * b2z (h (p + 1) (j + 1)) = cntEV M h := by
      conv_rhs => rw [cntEV, Finset.sum_comm, Finset.sum_range_succ']
      simp [hz0 _ 0 (Or.inr (Or.inr (Or.inl rfl)))]
    rw [hv, he]
  have hvm : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (b2z (h (i + 1) (j + 1)) - 1) =
      cntV M h - (M : ℤ) * M := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hv : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, b2z (h (i + 1) (j + 1)) = cntV M h := by
      rw [cntV, Finset.sum_range_succ']
      simp only [hz0 0 _ (Or.inl rfl), Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ', hz0 _ 0 (by omega), add_zero]
    rw [hv]
  have hps : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ps i j =
      4 * ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1), q p r := by
    have h1 : ∀ i, ∑ j ∈ Finset.range M, ps i j =
        2 * ((if i = 0 then (2 : ℤ) else 1) * (∑ r ∈ Finset.range (M + 1), q i r) +
          (if i + 1 = M then (2 : ℤ) else 1) * (∑ r ∈ Finset.range (M + 1), q (i + 1) r)) := by
      intro i
      simp only [ps, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_share_1d (by omega : 1 ≤ M) (q i), sum_share_1d (by omega : 1 ≤ M) (q (i + 1))]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [sum_share_1d (by omega : 1 ≤ M) (fun p => ∑ r ∈ Finset.range (M + 1), q p r)]
    ring
  have hq : ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1), q p r =
      4 * cntV M h - 4 * cntEH M h - 4 * cntEV M h + 12 * cntF4 M h := by
    have hsh_j : ∀ p, ∑ r ∈ Finset.range (M + 1), b2z (h p (r + 1)) =
        ∑ r ∈ Finset.range (M + 1), b2z (h p r) := fun p =>
      sum_shift_pad (fun r => b2z (h p r)) (hz0 p 0 (by omega)) (hz0 p (M + 1) (by omega))
    have hsh_i : ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1), b2z (h (p + 1) r) =
        cntV M h :=
      sum_shift_pad (fun p => ∑ r ∈ Finset.range (M + 1), b2z (h p r))
        (by simp [hz0 0 _ (Or.inl rfl)]) (by simp [hz0 (M + 1) _ (by omega)])
    have hsh_eh : ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
        b2z (h (p + 1) r) * b2z (h (p + 1) (r + 1)) = cntEH M h :=
      sum_shift_pad (fun p => ∑ r ∈ Finset.range (M + 1), b2z (h p r) * b2z (h p (r + 1)))
        (by simp [hz0 0 _ (Or.inl rfl)]) (by simp [hz0 (M + 1) _ (by omega)])
    have hsh_ev : ∀ p, ∑ r ∈ Finset.range (M + 1), b2z (h p (r + 1)) * b2z (h (p + 1) (r + 1)) =
        ∑ r ∈ Finset.range (M + 1), b2z (h p r) * b2z (h (p + 1) r) := fun p =>
      sum_shift_pad (fun r => b2z (h p r) * b2z (h (p + 1) r))
        (by simp [hz0 p 0 (by omega)]) (by simp [hz0 p (M + 1) (by omega)])
    simp only [q, qZ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hsh_j, hsh_ev]
    rw [hsh_i, hsh_eh]
    change cntV M h + cntV M h + cntV M h + cntV M h -
      2 * (cntEH M h + cntEH M h + cntEV M h + cntEV M h) + 12 * cntF4 M h = _
    ring
  rw [hdv, hdh, hvm, hps, hq]
  change 32 * _ + 32 * _ + 32 * _ + 96 * cntU M h + 2 * _ = _
  ring

private lemma sum_telescope_2d (M lo hi : Nat) (Fy Fx : Nat → Nat → Nat)
    (hy0 : ∀ j < M, Fy 0 j = lo) (hy1 : ∀ j < M, Fy M j = hi)
    (hx0 : ∀ i < M, Fx i 0 = lo) (hx1 : ∀ i < M, Fx i M = hi) :
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      ((Fy (i + 1) j : ℤ) - Fy i j + Fx i (j + 1) - Fx i j) =
      2 * (M : ℤ) * ((hi : ℤ) - lo) := by
  have hrew : ∀ i j, (Fy (i + 1) j : ℤ) - Fy i j + Fx i (j + 1) - Fx i j =
      ((Fy (i + 1) j : ℤ) - Fy i j) + ((Fx i (j + 1) : ℤ) - Fx i j) := fun _ _ => by ring
  simp_rw [hrew, Finset.sum_add_distrib]
  have sy : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ((Fy (i + 1) j : ℤ) - Fy i j) =
      (M : ℤ) * ((hi : ℤ) - lo) := by
    rw [Finset.sum_comm]
    have : ∀ j ∈ Finset.range M,
        ∑ i ∈ Finset.range M, ((Fy (i + 1) j : ℤ) - Fy i j) = (hi : ℤ) - lo := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => (Fy i j : ℤ)) M,
        hy1 j (Finset.mem_range.mp hj), hy0 j (Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have sx : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ((Fx i (j + 1) : ℤ) - Fx i j) =
      (M : ℤ) * ((hi : ℤ) - lo) := by
    have : ∀ i ∈ Finset.range M,
        ∑ j ∈ Finset.range M, ((Fx i (j + 1) : ℤ) - Fx i j) = (hi : ℤ) - lo := by
      intro i hi'
      rw [Finset.sum_range_sub (fun j => (Fx i j : ℤ)) M,
        hx1 i (Finset.mem_range.mp hi'), hx0 i (Finset.mem_range.mp hi')]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [sy, sx]; ring

private lemma wlocal_ge_of_flux {M lo hi : Nat} (hM : 2 ≤ M) (h : Nat → Nat → Bool)
    (hpad : ∀ i j, i = 0 ∨ M < i ∨ j = 0 ∨ M < j → h i j = false)
    (Fy Fx : Nat → Nat → Nat)
    (hy0 : ∀ j < M, Fy 0 j = lo) (hy1 : ∀ j < M, Fy M j = hi)
    (hx0 : ∀ i < M, Fx i 0 = lo) (hx1 : ∀ i < M, Fx i M = hi)
    (hcell : ∀ i < M, ∀ j < M,
      (Fy (i + 1) j : ℤ) - Fy i j + Fx i (j + 1) - Fx i j ≤
        cost32Z (btag M i) (btag M j)
          (h i j) (h i (j + 1)) (h i (j + 2))
          (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
          (h (i + 2) j) (h (i + 2) (j + 1)) (h (i + 2) (j + 2))) :
    2 * (M : ℤ) * ((hi : ℤ) - lo) ≤
      32 * (3 * (2 * cntV M h - cntEH M h - cntEV M h + cntF4 M h + cntU M h) -
        (M : ℤ) * M) := by
  rw [← sum_telescope_2d M lo hi Fy Fx hy0 hy1 hx0 hx1, ← sum_cost32Z hM h hpad]
  exact Finset.sum_le_sum fun i hi' => Finset.sum_le_sum fun j hj' =>
    hcell i (Finset.mem_range.mp hi') j (Finset.mem_range.mp hj')

private lemma wlocal_bound {M : Nat} (hM : 2 ≤ M) (h : Nat → Nat → Bool)
    (hpad : ∀ i j, i = 0 ∨ M < i ∨ j = 0 ∨ M < j → h i j = false) :
    (if M % 3 = 0 then (M : ℤ) else 2 * M) ≤
      3 * (2 * cntV M h - cntEH M h - cntEV M h + cntF4 M h + cntU M h) - (M : ℤ) * M := by
  have hm : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · rw [ite_eq_left hm]
    let Fy : Nat → Nat → Nat := fun i j =>
      if i = 0 then 24 else if i = M then 40 else
        eval0 (decide (i ≤ j)) (i % 3) (j % 3) (btag M j)
          (h i j) (h i (j + 1)) (h i (j + 2)) (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
    let Fx : Nat → Nat → Nat := fun i j =>
      if j = 0 then 24 else if j = M then 40 else
        eval0 (decide (j ≤ i)) (j % 3) (i % 3) (btag M i)
          (h i j) (h (i + 1) j) (h (i + 2) j) (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1))
    have hmain := wlocal_ge_of_flux (lo := 24) (hi := 40) hM h hpad Fy Fx
      (fun _ _ => by simp [Fy])
      (fun _ _ => by simp [Fy, show M ≠ 0 by omega])
      (fun _ _ => by simp [Fx])
      (fun _ _ => by simp [Fx, show M ≠ 0 by omega])
      (fun i hi j hj => by
        have hfy1 : Fy (i + 1) j = if btag M i = 2 then 40 else
            eval0 (decide (i + 1 ≤ j)) ((i % 3 + 1) % 3) (j % 3) (btag M j)
              (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
              (h (i + 2) j) (h (i + 2) (j + 1)) (h (i + 2) (j + 2)) := by
          simp only [Fy, btag_eq_two hM, show i + 1 ≠ 0 by omega, ↓reduceIte,
            show (i + 1) % 3 = (i % 3 + 1) % 3 by omega]
        have hfy0 : Fy i j = if btag M i = 1 then 24 else
            eval0 (decide (i ≤ j)) (i % 3) (j % 3) (btag M j)
              (h i j) (h i (j + 1)) (h i (j + 2))
              (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2)) := by
          simp only [Fy, btag_eq_one, show i ≠ M by omega, ↓reduceIte]
        have hfx1 : Fx i (j + 1) = if btag M j = 2 then 40 else
            eval0 (decide (j + 1 ≤ i)) ((j % 3 + 1) % 3) (i % 3) (btag M i)
              (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1))
              (h i (j + 2)) (h (i + 1) (j + 2)) (h (i + 2) (j + 2)) := by
          simp only [Fx, btag_eq_two hM, show j + 1 ≠ 0 by omega, ↓reduceIte,
            show (j + 1) % 3 = (j % 3 + 1) % 3 by omega]
        have hfx0 : Fx i j = if btag M j = 1 then 24 else
            eval0 (decide (j ≤ i)) (j % 3) (i % 3) (btag M i)
              (h i j) (h (i + 1) j) (h (i + 2) j)
              (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1)) := by
          simp only [Fx, btag_eq_one, show j ≠ M by omega, ↓reduceIte]
        rw [hfy1, hfy0, hfx1, hfx0]
        by_cases hij : i ≤ j
        · exact step0_le i j (btag M i) (btag M j) (i % 3) (j % 3)
            _ _ _ _ _ _ _ _ _ hij
            (btag_lt _ _) (btag_lt _ _) (by omega) (by omega)
            (fun hx => by have := (btag_eq_one _).mp hx; omega)
            (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
            (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
            (by rintro rfl; exact ⟨rfl, rfl⟩)
            (fun _ => by simp only [ne_eq, btag_eq_one, btag_eq_two hM]; omega)
            (by intro hx; have := (btag_eq_one _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
            (by intro hx; have := (btag_eq_two hM _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
            (by intro hx; have := (btag_eq_one _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
            (by intro hx; have := (btag_eq_two hM _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
        · have hs := step0_le j i (btag M j) (btag M i) (j % 3) (i % 3)
            (h i j) (h (i + 1) j) (h (i + 2) j)
            (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1))
            (h i (j + 2)) (h (i + 1) (j + 2)) (h (i + 2) (j + 2)) (by omega)
            (btag_lt _ _) (btag_lt _ _) (by omega) (by omega)
            (fun hx => by have := (btag_eq_one _).mp hx; omega)
            (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
            (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
            (by rintro rfl; exact ⟨rfl, rfl⟩)
            (fun _ => by simp only [ne_eq, btag_eq_one, btag_eq_two hM]; omega)
            (by intro hx; have := (btag_eq_one _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
            (by intro hx; have := (btag_eq_two hM _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
            (by intro hx; have := (btag_eq_one _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
            (by intro hx; have := (btag_eq_two hM _).mp hx
                exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
          rw [cost32Z_symm] at hs; omega)
    norm_num at hmain; omega
  · rw [ite_eq_right (by omega)]
    let Fy : Nat → Nat → Nat := fun i j =>
      if i = 0 then 16 else if i = M then 48 else
        eval1 (i % 3) (j % 3) (btag M j)
          (h i j) (h i (j + 1)) (h i (j + 2)) (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
    let Fx : Nat → Nat → Nat := fun i j =>
      if j = 0 then 16 else if j = M then 48 else
        eval1 (j % 3) (i % 3) (btag M i)
          (h i j) (h (i + 1) j) (h (i + 2) j) (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1))
    have hmain := wlocal_ge_of_flux (lo := 16) (hi := 48) hM h hpad Fy Fx
      (fun _ _ => by simp [Fy]) (fun _ _ => by simp [Fy, show M ≠ 0 by omega])
      (fun _ _ => by simp [Fx]) (fun _ _ => by simp [Fx, show M ≠ 0 by omega])
      (fun i hi j hj => by
        have hfy1 : Fy (i + 1) j = if btag M i = 2 then 48 else
            eval1 ((i % 3 + 1) % 3) (j % 3) (btag M j)
              (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
              (h (i + 2) j) (h (i + 2) (j + 1)) (h (i + 2) (j + 2)) := by
          simp only [Fy, btag_eq_two hM, show i + 1 ≠ 0 by omega, ↓reduceIte,
            show (i + 1) % 3 = (i % 3 + 1) % 3 by omega]
        have hfy0 : Fy i j = if btag M i = 1 then 16 else
            eval1 (i % 3) (j % 3) (btag M j)
              (h i j) (h i (j + 1)) (h i (j + 2))
              (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2)) := by
          simp only [Fy, btag_eq_one, show i ≠ M by omega, ↓reduceIte]
        have hfx1 : Fx i (j + 1) = if btag M j = 2 then 48 else
            eval1 ((j % 3 + 1) % 3) (i % 3) (btag M i)
              (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1))
              (h i (j + 2)) (h (i + 1) (j + 2)) (h (i + 2) (j + 2)) := by
          simp only [Fx, btag_eq_two hM, show j + 1 ≠ 0 by omega, ↓reduceIte,
            show (j + 1) % 3 = (j % 3 + 1) % 3 by omega]
        have hfx0 : Fx i j = if btag M j = 1 then 16 else
            eval1 (j % 3) (i % 3) (btag M i)
              (h i j) (h (i + 1) j) (h (i + 2) j)
              (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1)) := by
          simp only [Fx, btag_eq_one, show j ≠ M by omega, ↓reduceIte]
        rw [hfy1, hfy0, hfx1, hfx0]
        exact step1 (btag M i) (btag M j) (i % 3) (j % 3) _ _ _ _ _ _ _ _ _
          (btag_lt _ _) (btag_lt _ _) (by omega) (by omega)
          (fun hx => by have := (btag_eq_one _).mp hx; omega)
          (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
          (fun hx => by have := (btag_eq_one _).mp hx; omega)
          (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
          (by intro hx; have := (btag_eq_one _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
          (by intro hx; have := (btag_eq_two hM _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
          (by intro hx; have := (btag_eq_one _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
          (by intro hx; have := (btag_eq_two hM _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩))
    norm_num at hmain; omega
  · rw [ite_eq_right (by omega)]
    let Fy : Nat → Nat → Nat := fun i j =>
      if i = 0 then 16 else if i = M then 48 else
        eval2 (i % 3) (j % 3) (btag M j)
          (h i j) (h i (j + 1)) (h i (j + 2)) (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
    let Fx : Nat → Nat → Nat := fun i j =>
      if j = 0 then 16 else if j = M then 48 else
        eval2 (j % 3) (i % 3) (btag M i)
          (h i j) (h (i + 1) j) (h (i + 2) j) (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1))
    have hmain := wlocal_ge_of_flux (lo := 16) (hi := 48) hM h hpad Fy Fx
      (fun _ _ => by simp [Fy]) (fun _ _ => by simp [Fy, show M ≠ 0 by omega])
      (fun _ _ => by simp [Fx]) (fun _ _ => by simp [Fx, show M ≠ 0 by omega])
      (fun i hi j hj => by
        have hfy1 : Fy (i + 1) j = if btag M i = 2 then 48 else
            eval2 ((i % 3 + 1) % 3) (j % 3) (btag M j)
              (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2))
              (h (i + 2) j) (h (i + 2) (j + 1)) (h (i + 2) (j + 2)) := by
          simp only [Fy, btag_eq_two hM, show i + 1 ≠ 0 by omega, ↓reduceIte,
            show (i + 1) % 3 = (i % 3 + 1) % 3 by omega]
        have hfy0 : Fy i j = if btag M i = 1 then 16 else
            eval2 (i % 3) (j % 3) (btag M j)
              (h i j) (h i (j + 1)) (h i (j + 2))
              (h (i + 1) j) (h (i + 1) (j + 1)) (h (i + 1) (j + 2)) := by
          simp only [Fy, btag_eq_one, show i ≠ M by omega, ↓reduceIte]
        have hfx1 : Fx i (j + 1) = if btag M j = 2 then 48 else
            eval2 ((j % 3 + 1) % 3) (i % 3) (btag M i)
              (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1))
              (h i (j + 2)) (h (i + 1) (j + 2)) (h (i + 2) (j + 2)) := by
          simp only [Fx, btag_eq_two hM, show j + 1 ≠ 0 by omega, ↓reduceIte,
            show (j + 1) % 3 = (j % 3 + 1) % 3 by omega]
        have hfx0 : Fx i j = if btag M j = 1 then 16 else
            eval2 (j % 3) (i % 3) (btag M i)
              (h i j) (h (i + 1) j) (h (i + 2) j)
              (h i (j + 1)) (h (i + 1) (j + 1)) (h (i + 2) (j + 1)) := by
          simp only [Fx, btag_eq_one, show j ≠ M by omega, ↓reduceIte]
        rw [hfy1, hfy0, hfx1, hfx0]
        exact step2 (btag M i) (btag M j) (i % 3) (j % 3) _ _ _ _ _ _ _ _ _
          (btag_lt _ _) (btag_lt _ _) (by omega) (by omega)
          (fun hx => by have := (btag_eq_one _).mp hx; omega)
          (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
          (fun hx => by have := (btag_eq_one _).mp hx; omega)
          (fun hx => by have := (btag_eq_two hM _).mp hx; omega)
          (by intro hx; have := (btag_eq_one _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
          (by intro hx; have := (btag_eq_two hM _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
          (by intro hx; have := (btag_eq_one _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩)
          (by intro hx; have := (btag_eq_two hM _).mp hx
              exact ⟨hpad _ _ (by omega), hpad _ _ (by omega), hpad _ _ (by omega)⟩))
    norm_num at hmain; omega

/-! ### Part 3: BFS-forest Euler bound -/

private lemma canExit_mono {m : Nat} (holes : Finset (Cell m)) :
    ∀ {k1 k2 : Nat} {p : Cell m}, k1 ≤ k2 → canExit holes k1 p = true →
      canExit holes k2 p = true := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 p _ h
    cases k2 <;> simp_all [canExit]
  | succ k1 ih =>
    intro k2 p hle h
    cases k2 with
    | zero => omega
    | succ k2 =>
      simp only [canExit, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      rcases h with he | ⟨q, hq, hadj, hce⟩
      · exact Or.inl he
      · exact Or.inr ⟨q, hq, hadj, ih (by omega) hce⟩

private lemma adj_iff {m : Nat} (p q : Cell m) :
    adjacent p q = true ↔
      (p.1.val = q.1.val ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (p.2.val = q.2.val ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) := by
  simp only [adjacent, beq_iff_eq, Nat.dist]
  omega

private lemma onEdge_false_iff {m : Nat} (p : Cell m) :
    onEdge p = false ↔ 0 < p.1.val ∧ p.1.val + 1 < m ∧ 0 < p.2.val ∧ p.2.val + 1 < m := by
  have h1 := p.1.isLt; have h2 := p.2.isLt
  simp only [onEdge, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private lemma onEdge_true_iff {m : Nat} (p : Cell m) :
    onEdge p = true ↔ p.1.val = 0 ∨ p.2.val = 0 ∨ p.1.val + 1 = m ∨ p.2.val + 1 = m := by
  simp only [onEdge, Bool.or_eq_true, beq_iff_eq]
  omega

private lemma edge_unique_int_nbr {m : Nat} {q p1 p2 : Cell m}
    (hq : onEdge q = true) (hp1 : onEdge p1 = false) (hp2 : onEdge p2 = false)
    (ha1 : adjacent p1 q = true) (ha2 : adjacent p2 q = true) : p1 = p2 := by
  rw [onEdge_true_iff] at hq
  rw [onEdge_false_iff] at hp1 hp2
  rw [adj_iff] at ha1 ha2
  ext <;> omega

private abbrev GEdge := Bool × Nat × Nat

private def mkEdge (p q : Nat × Nat) : GEdge :=
  if p.1 = q.1 then (false, p.1, min p.2 q.2) else (true, min p.1 q.1, p.2)

private def incEdge (e : GEdge) (v : Nat × Nat) : Prop :=
  match e with
  | (false, i, j) => v = (i, j) ∨ v = (i, j + 1)
  | (true, i, j) => v = (i, j) ∨ v = (i + 1, j)

private def incEdgeB (e : GEdge) (v : Nat × Nat) : Bool :=
  match e with
  | (false, i, j) => (v == (i, j)) || (v == (i, j + 1))
  | (true, i, j) => (v == (i, j)) || (v == (i + 1, j))

private lemma incEdgeB_iff (e : GEdge) (v : Nat × Nat) :
    incEdgeB e v = true ↔ incEdge e v := by
  rcases e with ⟨b, i, j⟩; cases b <;> simp [incEdgeB, incEdge]

private lemma mkEdge_inc {p q : Nat × Nat}
    (ha : (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
          (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))) (v : Nat × Nat) :
    incEdge (mkEdge p q) v ↔ v = p ∨ v = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; rcases v with ⟨v1, v2⟩
  dsimp only [mkEdge] at ha ⊢
  rcases ha with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;>
    split_ifs <;> simp only [incEdge, Prod.mk.injEq] <;> omega

private def bdryBit (S : Finset (Nat × Nat)) (e : GEdge) : Bool :=
  match e with
  | (false, i, j) => xor (decide ((i, j) ∈ S)) (decide (0 < i ∧ (i - 1, j) ∈ S))
  | (true, i, j) => xor (decide ((i, j) ∈ S)) (decide (0 < j ∧ (i, j - 1) ∈ S))

private lemma xor_xor_comm (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma xor_four_false (a b c d : Bool) :
    xor (xor (xor a b) (xor c d)) (xor (xor a c) (xor b d)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma card_filter_prod_eq_sum (A B : Nat) (P : Nat × Nat → Bool) :
    (((Finset.range A ×ˢ Finset.range B).filter fun p => P p = true).card : ℤ) =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, b2z (P (i, j)) := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases P (i, j) <;> simp [b2z]

private lemma euler_forest_bound {M : Nat} (holes : Finset (Cell (M + 2)))
    (hv : valid holes = true) :
    let HI := holes.filter fun p => !onEdge p && canExit holes holes.card p
    let h : Nat → Nat → Bool := fun i j =>
      if hi : i < M + 2 then if hj : j < M + 2 then decide ((⟨i, hi⟩, ⟨j, hj⟩) ∈ HI)
      else false else false
    (∀ i j, i = 0 ∨ M < i ∨ j = 0 ∨ M < j → h i j = false) ∧
    2 * cntV M h - cntEH M h - cntEV M h + cntF4 M h + cntU M h ≤ (holes.card : ℤ) := by
  intro HI h
  have hmemHI : ∀ p : Cell (M + 2), p ∈ HI ↔
      p ∈ holes ∧ onEdge p = false ∧ canExit holes holes.card p = true := by
    intro p; simp [HI]
  have hpad : ∀ i j, i = 0 ∨ M < i ∨ j = 0 ∨ M < j → h i j = false := by
    intro i j hp
    dsimp only [h]
    split_ifs with hi hj
    · rw [decide_eq_false_iff_not]
      intro hm
      have hoe := (onEdge_false_iff _).mp ((hmemHI _).mp hm).2.1
      dsimp only at hoe; omega
    · rfl
    · rfl
  refine ⟨hpad, ?_⟩
  have h_iff : ∀ i j, h i j = true ↔
      ∃ (hi : i < M + 2) (hj : j < M + 2), (⟨i, hi⟩, ⟨j, hj⟩) ∈ HI := by
    intro i j; dsimp only [h]
    split_ifs with hi hj
    · simp [hi, hj]
    · simp [hj]
    · simp [hi]
  have h_bounds : ∀ i j, h i j = true → 1 ≤ i ∧ i ≤ M ∧ 1 ≤ j ∧ j ≤ M := by
    intro i j hh; by_contra hc
    exact Bool.false_ne_true ((hpad i j (by omega)).symm.trans hh)
  -- Shortest exit distance and parent for each active interior hole
  have hex : ∀ p ∈ HI, ∃ k, canExit holes k p = true :=
    fun p hp => ⟨holes.card, ((hmemHI p).mp hp).2.2⟩
  let dist : Cell (M + 2) → Nat := fun p =>
    if hp : p ∈ HI then Nat.find (hex p hp) else 0
  have hpar_ex : ∀ p : Cell (M + 2), p ∈ HI →
      ∃ q ∈ holes, adjacent p q = true ∧ canExit holes holes.card q = true ∧
        (onEdge q = false → q ∈ HI ∧ dist q < dist p) := by
    intro p hp
    have hspec := Nat.find_spec (hex p hp)
    have hle : Nat.find (hex p hp) ≤ holes.card :=
      Nat.find_min' (hex p hp) ((hmemHI p).mp hp).2.2
    have hoe := ((hmemHI p).mp hp).2.1
    cases hk : Nat.find (hex p hp) with
    | zero => rw [hk, canExit, hoe] at hspec; exact absurd hspec Bool.false_ne_true
    | succ k =>
      rw [hk, canExit, hoe, Bool.false_or, decide_eq_true_eq] at hspec
      obtain ⟨q, hq, hadj, hce⟩ := hspec
      have hce' := canExit_mono holes (by omega : k ≤ holes.card) hce
      refine ⟨q, hq, hadj, hce', fun hqe => ?_⟩
      have hqHI : q ∈ HI := (hmemHI q).mpr ⟨hq, hqe, hce'⟩
      refine ⟨hqHI, ?_⟩
      have hdq : dist q ≤ k := by
        simp only [dist, dite_eq_left hqHI]; exact Nat.find_min' (hex q hqHI) hce
      have hdp : dist p = k + 1 := by simp only [dist, dite_eq_left hp, hk]
      omega
  let par : Cell (M + 2) → Cell (M + 2) := fun p =>
    if hp : p ∈ HI then Classical.choose (hpar_ex p hp) else p
  have hpar : ∀ p ∈ HI, par p ∈ holes ∧ adjacent p (par p) = true ∧
      (onEdge (par p) = false → par p ∈ HI ∧ dist (par p) < dist p) := by
    intro p hp
    have hs := Classical.choose_spec (hpar_ex p hp)
    have heq : par p = Classical.choose (hpar_ex p hp) := dite_eq_left hp
    rw [heq]; exact ⟨hs.1, hs.2.1, hs.2.2.2⟩
  let R := HI.filter fun p => onEdge (par p) = true
  let NR := HI.filter fun p => onEdge (par p) = false
  have hRNR : R.card + NR.card = HI.card := by
    have hd : Disjoint R NR := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Bool.false_ne_true ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
    have hu : R ∪ NR = HI := by
      ext p; simp only [R, NR, Finset.mem_union, Finset.mem_filter]
      cases onEdge (par p) <;> simp
    rw [← Finset.card_union_of_disjoint hd, hu]
  -- Undominated interior cells (as Cell (M + 2))
  let Uset : Finset (Cell (M + 2)) := Finset.univ.filter fun p =>
    onEdge p = false ∧
      (!h p.1.val p.2.val && !h (p.1.val - 1) p.2.val && !h (p.1.val + 1) p.2.val &&
       !h p.1.val (p.2.val - 1) && !h p.1.val (p.2.val + 1)) = true
  have hU_card : (Uset.card : ℤ) = cntU M h := by
    let U2 := (Finset.range M ×ˢ Finset.range M).filter fun x =>
      (!h (x.1 + 1) (x.2 + 1) && !h x.1 (x.2 + 1) && !h (x.1 + 2) (x.2 + 1) &&
       !h (x.1 + 1) x.2 && !h (x.1 + 1) (x.2 + 2)) = true
    have hc : Uset.card = U2.card := by
      refine Finset.card_bij (fun p _ => (p.1.val - 1, p.2.val - 1)) ?_ ?_ ?_
      · intro p hp
        simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hoe := (onEdge_false_iff p).mp hp.1
        simp only [U2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show p.1.val - 1 + 2 = p.1.val + 1 by omega,
            show p.2.val - 1 + 2 = p.2.val + 1 by omega,
            show p.1.val - 1 + 1 = p.1.val by omega,
            show p.2.val - 1 + 1 = p.2.val by omega]
        exact hp.2
      · intro p1 hp1 p2 hp2 heq
        have o1 := (onEdge_false_iff p1).mp (Finset.mem_filter.mp hp1).2.1
        have o2 := (onEdge_false_iff p2).mp (Finset.mem_filter.mp hp2).2.1
        simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro x hx
        simp only [U2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        refine ⟨(⟨x.1 + 1, by omega⟩, ⟨x.2 + 1, by omega⟩), ?_, by simp⟩
        simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.add_sub_cancel]
        exact ⟨(onEdge_false_iff _).mpr (by dsimp; omega), hx.2⟩
    rw [hc]; dsimp only [U2]; rw [card_filter_prod_eq_sum, cntU]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [b2z, undomZ]
  -- Each p in Uset \ holes has a neighbor in holes with onEdge = true
  have hU_wit : ∀ p : Cell (M + 2), p ∈ Uset → p ∉ holes →
      ∃ q ∈ holes, onEdge q = true ∧ adjacent p q = true := by
    intro p hp hph
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hv' : ∀ x : Cell (M + 2), onEdge x = false →
        x ∈ holes ∨ canExit holes holes.card x = true := by
      simpa [valid] using hv
    have hce : canExit holes holes.card p = true :=
      (hv' p hp.1).resolve_left hph
    cases hk : holes.card with
    | zero => rw [hk, canExit, hp.1] at hce; exact absurd hce Bool.false_ne_true
    | succ k =>
      rw [hk, canExit, hp.1, Bool.false_or, decide_eq_true_eq] at hce
      obtain ⟨q, hq, hadj, hceq⟩ := hce
      refine ⟨q, hq, ?_, hadj⟩
      by_contra hqe
      have hqf : onEdge q = false := Bool.eq_false_iff.mpr hqe
      have hqHI : q ∈ HI :=
        (hmemHI q).mpr ⟨hq, hqf, canExit_mono holes (by omega : k ≤ holes.card) hceq⟩
      have hqh : h q.1.val q.2.val = true := (h_iff _ _).mpr ⟨q.1.isLt, q.2.isLt, hqHI⟩
      have ha := (adj_iff p q).mp hadj
      rcases hp.2 with ⟨⟨⟨⟨_, hu⟩, hd⟩, hl⟩, hr⟩
      rcases ha with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
      · rw [← e1, ← e2] at hqh; exact Bool.false_ne_true (hr.symm.trans hqh)
      · rw [← e1, show q.2.val = p.2.val - 1 by omega] at hqh
        exact Bool.false_ne_true (hl.symm.trans hqh)
      · rw [← e1, ← e2] at hqh; exact Bool.false_ne_true (hd.symm.trans hqh)
      · rw [← e1, show q.1.val = p.1.val - 1 by omega] at hqh
        exact Bool.false_ne_true (hu.symm.trans hqh)
  -- Inject R ∪ Uset into holes \ HI
  have hRU_disj : Disjoint R Uset := by
    rw [Finset.disjoint_left]
    intro p hpR hpU
    have hpHI : p ∈ HI := (Finset.mem_filter.mp hpR).1
    have hph : h p.1.val p.2.val = true := (h_iff _ _).mpr ⟨p.1.isLt, p.2.isLt, hpHI⟩
    simp only [Uset, Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpU
    exact Bool.false_ne_true (hpU.2.2.1.1.1.1.symm.trans hph)
  let wit : Cell (M + 2) → Cell (M + 2) := fun p =>
    if p ∈ R then par p
    else if hp : p ∈ Uset then
      if hph : p ∈ holes then p else Classical.choose (hU_wit p hp hph)
    else p
  have hwit_spec : ∀ p ∈ R ∪ Uset, wit p ∈ holes \ HI ∧ onEdge p = false ∧
      ((onEdge (wit p) = false ∧ wit p = p) ∨
       (onEdge (wit p) = true ∧ adjacent p (wit p) = true)) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpR | hpU
    · have hpHI := (Finset.mem_filter.mp hpR).1
      have hpe := (Finset.mem_filter.mp hpR).2
      have hs := hpar p hpHI
      simp only [wit, ite_eq_left hpR, Finset.mem_sdiff, hmemHI]
      exact ⟨⟨hs.1, fun hx => Bool.false_ne_true (hx.2.1.symm.trans hpe)⟩,
        ((hmemHI p).mp hpHI).2.1, Or.inr ⟨hpe, hs.2.1⟩⟩
    · have hnpR : p ∉ R := fun hx => Finset.disjoint_left.mp hRU_disj hx hpU
      have hoe : onEdge p = false := (Finset.mem_filter.mp hpU).2.1
      have hnpHI : p ∉ HI := by
        intro hx
        have hph : h p.1.val p.2.val = true := (h_iff _ _).mpr ⟨p.1.isLt, p.2.isLt, hx⟩
        simp only [Uset, Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpU
        exact Bool.false_ne_true (hpU.2.2.1.1.1.1.symm.trans hph)
      by_cases hph : p ∈ holes
      · simp only [wit, ite_eq_right hnpR, dite_eq_left hpU, dite_eq_left hph, Finset.mem_sdiff]
        exact ⟨⟨hph, hnpHI⟩, hoe, Or.inl ⟨hoe, trivial⟩⟩
      · have hs := Classical.choose_spec (hU_wit p hpU hph)
        simp only [wit, ite_eq_right hnpR, dite_eq_left hpU, dite_eq_right hph,
          Finset.mem_sdiff, hmemHI]
        exact ⟨⟨hs.1, fun hx => Bool.false_ne_true (hx.2.1.symm.trans hs.2.1)⟩,
          hoe, Or.inr ⟨hs.2.1, hs.2.2⟩⟩
  have hRU_le : R.card + Uset.card ≤ (holes \ HI).card := by
    rw [← Finset.card_union_of_disjoint hRU_disj]
    refine Finset.card_le_card_of_injOn wit (fun p hp => (hwit_spec p hp).1) ?_
    intro p1 hp1 p2 hp2 heq
    have s1 := hwit_spec p1 hp1; have s2 := hwit_spec p2 hp2
    rcases s1.2.2 with ⟨e1, r1⟩ | ⟨e1, a1⟩ <;> rcases s2.2.2 with ⟨e2, r2⟩ | ⟨e2, a2⟩
    · rw [← r1, ← r2, heq]
    · rw [heq, e2] at e1; exact absurd e1 Bool.false_ne_true.symm
    · rw [heq, e2] at e1; exact absurd e1 Bool.false_ne_true
    · rw [← heq] at a2; exact edge_unique_int_nbr e1 s1.2.1 s2.2.1 a1 a2
  -- Edge and 2x2-square sets
  let grid := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  let EH := grid.filter fun p => (h p.1 p.2 && h p.1 (p.2 + 1)) = true
  let EV := grid.filter fun p => (h p.1 p.2 && h (p.1 + 1) p.2) = true
  let E : Finset GEdge :=
    EH.image (fun p => (false, p.1, p.2)) ∪ EV.image (fun p => (true, p.1, p.2))
  let F4 := grid.filter fun p =>
    (h p.1 p.2 && h p.1 (p.2 + 1) && h (p.1 + 1) p.2 && h (p.1 + 1) (p.2 + 1)) = true
  have hE_card : (E.card : ℤ) = cntEH M h + cntEV M h := by
    have hdisj : Disjoint (EH.image fun p => (false, p.1, p.2))
        (EV.image fun p => (true, p.1, p.2)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hx⟩; simp at hx
    have c1 : (EH.image fun p => (false, p.1, p.2)).card = EH.card :=
      Finset.card_image_of_injective _ (fun x y hx => by
        simp only [Prod.mk.injEq] at hx; exact Prod.ext hx.2.1 hx.2.2)
    have c2 : (EV.image fun p => (true, p.1, p.2)).card = EV.card :=
      Finset.card_image_of_injective _ (fun x y hx => by
        simp only [Prod.mk.injEq] at hx; exact Prod.ext hx.2.1 hx.2.2)
    rw [Finset.card_union_of_disjoint hdisj, c1, c2, Nat.cast_add]
    dsimp only [EH, EV, grid]
    rw [card_filter_prod_eq_sum, card_filter_prod_eq_sum, cntEH, cntEV]
    congr 1 <;>
      (refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    · cases h i j <;> cases h i (j + 1) <;> simp [b2z]
    · cases h i j <;> cases h (i + 1) j <;> simp [b2z]
  have hF4_card : (F4.card : ℤ) = cntF4 M h := by
    dsimp only [F4, grid]; rw [card_filter_prod_eq_sum, cntF4]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases h i j <;> cases h i (j + 1) <;> cases h (i + 1) j <;> cases h (i + 1) (j + 1) <;>
      simp [b2z]
  have hV_card : (HI.card : ℤ) = cntV M h := by
    let V2 := grid.filter fun p => h p.1 p.2 = true
    have hc : HI.card = V2.card := by
      refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        have hoe := (onEdge_false_iff p).mp ((hmemHI p).mp hp).2.1
        simp only [V2, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, (h_iff _ _).mpr ⟨p.1.isLt, p.2.isLt, hp⟩⟩
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro x hx
        obtain ⟨hi, hj, hm⟩ := (h_iff x.1 x.2).mp (Finset.mem_filter.mp hx).2
        exact ⟨(⟨x.1, hi⟩, ⟨x.2, hj⟩), hm, rfl⟩
    rw [hc]; dsimp only [V2, grid]; rw [card_filter_prod_eq_sum, cntV]
  -- Spanning forest edges T from NR
  let toE : Cell (M + 2) → GEdge := fun p =>
    mkEdge (p.1.val, p.2.val) ((par p).1.val, (par p).2.val)
  let T : Finset GEdge := NR.image toE
  have hT_sub : T ⊆ E := by
    intro e he
    obtain ⟨p, hpNR, rfl⟩ := Finset.mem_image.mp he
    have hpHI := (Finset.mem_filter.mp hpNR).1
    have hpe := (Finset.mem_filter.mp hpNR).2
    have hs := hpar p hpHI
    have hqHI := (hs.2.2 hpe).1
    have hph : h p.1.val p.2.val = true := (h_iff _ _).mpr ⟨p.1.isLt, p.2.isLt, hpHI⟩
    have hqh : h (par p).1.val (par p).2.val = true :=
      (h_iff _ _).mpr ⟨(par p).1.isLt, (par p).2.isLt, hqHI⟩
    have bp := h_bounds _ _ hph; have bq := h_bounds _ _ hqh
    have ha := (adj_iff p (par p)).mp hs.2.1
    dsimp only [toE, mkEdge]
    rcases ha with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
    · rw [ite_eq_left e1, show min p.2.val (par p).2.val = p.2.val by omega]
      apply Finset.mem_union_left; refine Finset.mem_image.mpr ⟨(p.1.val, p.2.val), ?_, rfl⟩
      simp only [EH, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true]
      exact ⟨⟨by omega, by omega⟩, hph, by rwa [e1, e2]⟩
    · rw [ite_eq_left e1, show min p.2.val (par p).2.val = (par p).2.val by omega]
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(p.1.val, (par p).2.val), ?_, rfl⟩
      simp only [EH, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true]
      exact ⟨⟨by omega, by omega⟩, by rwa [e1], by rwa [e2]⟩
    · rw [ite_eq_right (by omega), show min p.1.val (par p).1.val = p.1.val by omega]
      apply Finset.mem_union_right; refine Finset.mem_image.mpr ⟨(p.1.val, p.2.val), ?_, rfl⟩
      simp only [EV, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true]
      exact ⟨⟨by omega, by omega⟩, hph, by rwa [e1, e2]⟩
    · rw [ite_eq_right (by omega), show min p.1.val (par p).1.val = (par p).1.val by omega]
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨((par p).1.val, p.2.val), ?_, rfl⟩
      simp only [EV, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true]
      exact ⟨⟨by omega, by omega⟩, by rwa [e1], by rwa [e2]⟩
  have hT_card : T.card = NR.card := by
    refine Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq => ?_
    have s1 := hpar p1 (Finset.mem_filter.mp hp1).1
    have s2 := hpar p2 (Finset.mem_filter.mp hp2).1
    have d1 := (s1.2.2 (Finset.mem_filter.mp hp1).2).2
    have d2 := (s2.2.2 (Finset.mem_filter.mp hp2).2).2
    have i1 : incEdge (toE p1) (p1.1.val, p1.2.val) :=
      (mkEdge_inc ((adj_iff _ _).mp s1.2.1) _).mpr (Or.inl rfl)
    have i2 : incEdge (toE p2) (p2.1.val, p2.2.val) :=
      (mkEdge_inc ((adj_iff _ _).mp s2.2.1) _).mpr (Or.inl rfl)
    rw [heq] at i1; rw [← heq] at i2
    have c1 := (mkEdge_inc ((adj_iff _ _).mp s2.2.1) _).mp i1
    have c2 := (mkEdge_inc ((adj_iff _ _).mp s1.2.1) _).mp i2
    rcases c1 with hx | hx
    · simp only [Prod.mk.injEq] at hx; ext <;> omega
    · rcases c2 with hy | hy
      · simp only [Prod.mk.injEq] at hy; ext <;> omega
      · have ep1 : p1 = par p2 := by simp only [Prod.mk.injEq] at hx; ext <;> omega
        have ep2 : p2 = par p1 := by simp only [Prod.mk.injEq] at hy; ext <;> omega
        rw [← ep1] at d2; rw [← ep2] at d1; omega
  -- Every edge of a square in F4 lies in E
  have hsq_E : ∀ i j, (i, j) ∈ F4 →
      (false, i, j) ∈ E ∧ (false, i + 1, j) ∈ E ∧ (true, i, j) ∈ E ∧ (true, i, j + 1) ∈ E := by
    intro i j hs
    simp only [F4, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Bool.and_eq_true] at hs
    rcases hs with ⟨_, ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩⟩
    have b11 := h_bounds _ _ h11
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j),
        by simp [EH, grid, h00, h01]; omega, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i + 1, j),
        by simp [EH, grid, h10, h11]; omega, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j),
        by simp [EV, grid, h00, h10]; omega, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j + 1),
        by simp [EV, grid, h01, h11]; omega, rfl⟩)
  have hbdry_memE : ∀ S ⊆ F4, ∀ e : GEdge, bdryBit S e = true → e ∈ E := by
    intro S hS e hb
    rcases e with ⟨b, i, j⟩; cases b <;> dsimp only [bdryBit] at hb
    · by_cases h1 : (i, j) ∈ S
      · exact (hsq_E i j (hS h1)).1
      · have h2 : 0 < i ∧ (i - 1, j) ∈ S := by
          by_contra hc; simp [h1, hc] at hb
        have := (hsq_E (i - 1) j (hS h2.2)).2.1
        rwa [show i - 1 + 1 = i by omega] at this
    · by_cases h1 : (i, j) ∈ S
      · exact (hsq_E i j (hS h1)).2.2.1
      · have h2 : 0 < j ∧ (i, j - 1) ∈ S := by
          by_contra hc; simp [h1, hc] at hb
        have := (hsq_E i (j - 1) (hS h2.2)).2.2.2
        rwa [show j - 1 + 1 = j by omega] at this
  -- If bdry(S) ⊆ T for S ⊆ F4, then S = ∅
  have hbdry_empty : ∀ S ⊆ F4, (∀ e ∈ E, bdryBit S e = true → e ∈ T) → S = ∅ := by
    intro S hS hsub
    by_contra hne
    obtain ⟨s0, hs0, hmin⟩ :=
      Finset.exists_min_image S Prod.fst (Finset.nonempty_iff_ne_empty.mpr hne)
    have he0 : bdryBit S (false, s0.1, s0.2) = true := by
      have hno : ¬ (0 < s0.1 ∧ (s0.1 - 1, s0.2) ∈ S) := by
        rintro ⟨hp, hm⟩; have := hmin _ hm; dsimp at this; omega
      simp [bdryBit, hs0, hno]
    have he0E : (false, s0.1, s0.2) ∈ E := hbdry_memE S hS _ he0
    have he0T : (false, s0.1, s0.2) ∈ T := hsub _ he0E he0
    let B := E.filter fun e => bdryBit S e = true
    let Vinc := HI.filter fun v => ∃ e ∈ B, incEdgeB e (v.1.val, v.2.val) = true
    have hVne : Vinc.Nonempty := by
      obtain ⟨p, hpNR, hpe⟩ := Finset.mem_image.mp he0T
      refine ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpNR).1,
        (false, s0.1, s0.2), Finset.mem_filter.mpr ⟨he0E, he0⟩, ?_⟩⟩
      rw [incEdgeB_iff, ← hpe]
      exact (mkEdge_inc ((adj_iff _ _).mp (hpar p (Finset.mem_filter.mp hpNR).1).2.1) _).mpr
        (Or.inl rfl)
    obtain ⟨v, hvV, hvmax⟩ := Finset.exists_max_image Vinc dist hVne
    obtain ⟨hvHI, e0, he0B, he0inc⟩ := Finset.mem_filter.mp hvV
    have huniq : ∀ e : GEdge, bdryBit S e = true → incEdge e (v.1.val, v.2.val) → e = toE v := by
      intro e hbe hinc
      have heE := hbdry_memE S hS e hbe
      obtain ⟨p, hpNR, rfl⟩ := Finset.mem_image.mp (hsub e heE hbe)
      have hpHI := (Finset.mem_filter.mp hpNR).1
      have hs := hpar p hpHI
      have hdp := (hs.2.2 (Finset.mem_filter.mp hpNR).2).2
      rcases (mkEdge_inc ((adj_iff _ _).mp hs.2.1) _).mp hinc with hx | hx
      · have : v = p := by simp only [Prod.mk.injEq] at hx; ext <;> omega
        rw [this]
      · have hvp : v = par p := by simp only [Prod.mk.injEq] at hx; ext <;> omega
        have hpV : p ∈ Vinc := Finset.mem_filter.mpr ⟨hpHI, toE p,
          Finset.mem_filter.mpr ⟨heE, hbe⟩, (incEdgeB_iff _ _).mpr
            ((mkEdge_inc ((adj_iff _ _).mp hs.2.1) _).mpr (Or.inl rfl))⟩
        have := hvmax p hpV; rw [hvp] at this; omega
    have hvo := (onEdge_false_iff v).mp ((hmemHI v).mp hvHI).2.1
    set i := v.1.val; set j := v.2.val
    have hi0 : 0 < i := hvo.1; have hj0 : 0 < j := hvo.2.2.1
    let eR : GEdge := (false, i, j)
    let eL : GEdge := (false, i, j - 1)
    let eD : GEdge := (true, i, j)
    let eU : GEdge := (true, i - 1, j)
    have hfour : e0 = eR ∨ e0 = eL ∨ e0 = eD ∨ e0 = eU := by
      rw [incEdgeB_iff] at he0inc
      rcases e0 with ⟨b, x, y⟩; cases b <;>
        simp [incEdge, eR, eL, eD, eU] at he0inc ⊢ <;> omega
    have hxor : xor (xor (bdryBit S eR) (bdryBit S eL))
        (xor (bdryBit S eD) (bdryBit S eU)) = false := by
      simp only [bdryBit, eR, eL, eD, eU, hi0, hj0, true_and]
      exact xor_four_false _ _ _ _
    have he0b : bdryBit S e0 = true := (Finset.mem_filter.mp he0B).2
    have hne_pair : ∀ ea eb : GEdge, ea ≠ eb →
        incEdge ea (i, j) → incEdge eb (i, j) →
        bdryBit S ea = true → bdryBit S eb = true → False :=
      fun ea eb hne' ia ib ba bb => hne' ((huniq ea ba ia).trans (huniq eb bb ib).symm)
    have iR : incEdge eR (i, j) := Or.inl rfl
    have iL : incEdge eL (i, j) := Or.inr (by simp; omega)
    have iD : incEdge eD (i, j) := Or.inl rfl
    have iU : incEdge eU (i, j) := Or.inr (by simp; omega)
    have hRL : eR ≠ eL := by intro hx; simp only [eR, eL, Prod.mk.injEq] at hx; omega
    have hRD : eR ≠ eD := by intro hx; exact Bool.false_ne_true (congrArg Prod.fst hx)
    have hRU : eR ≠ eU := by intro hx; exact Bool.false_ne_true (congrArg Prod.fst hx)
    have hLD : eL ≠ eD := by intro hx; exact Bool.false_ne_true (congrArg Prod.fst hx)
    have hLU : eL ≠ eU := by intro hx; exact Bool.false_ne_true (congrArg Prod.fst hx)
    have hDU : eD ≠ eU := by intro hx; simp only [eD, eU, Prod.mk.injEq] at hx; omega
    cases bR : bdryBit S eR <;> cases bL : bdryBit S eL <;>
      cases bD : bdryBit S eD <;> cases bU : bdryBit S eU
    all_goals first
      | (rw [bR, bL, bD, bU] at hxor; exact Bool.false_ne_true hxor.symm)
      | (exact hne_pair eR eL hRL iR iL bR bL)
      | (exact hne_pair eR eD hRD iR iD bR bD)
      | (exact hne_pair eR eU hRU iR iU bR bU)
      | (exact hne_pair eL eD hLD iL iD bL bD)
      | (exact hne_pair eL eU hLU iL iU bL bU)
      | (exact hne_pair eD eU hDU iD iU bD bU)
      | (rcases hfour with rfl | rfl | rfl | rfl <;>
          first
          | exact Bool.false_ne_true (bR.symm.trans he0b)
          | exact Bool.false_ne_true (bL.symm.trans he0b)
          | exact Bool.false_ne_true (bD.symm.trans he0b)
          | exact Bool.false_ne_true (bU.symm.trans he0b))
  -- Inject F4.powerset into (E \ T).powerset
  let φ : Finset (Nat × Nat) → Finset GEdge := fun S =>
    (E \ T).filter fun e => bdryBit S e = true
  have hpow : 2 ^ F4.card ≤ 2 ^ (E \ T).card := by
    rw [← Finset.card_powerset, ← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn φ
      (fun S _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)) ?_
    intro S1 hS1 S2 hS2 heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS1 hS2
    let S := (S1 \ S2) ∪ (S2 \ S1)
    have hSsub : S ⊆ F4 := by
      intro x hx; simp only [S, Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hS1 h1
      · exact hS2 h2
    have hmemS : ∀ x, decide (x ∈ S) = xor (decide (x ∈ S1)) (decide (x ∈ S2)) := by
      intro x; by_cases h1 : x ∈ S1 <;> by_cases h2 : x ∈ S2 <;> simp [S, h1, h2]
    have hmemS' : ∀ (P : Prop) [Decidable P] x,
        decide (P ∧ x ∈ S) = xor (decide (P ∧ x ∈ S1)) (decide (P ∧ x ∈ S2)) := by
      intro P _ x; by_cases hp : P <;> by_cases h1 : x ∈ S1 <;> by_cases h2 : x ∈ S2 <;>
        simp [S, hp, h1, h2]
    have hSemp : S = ∅ := hbdry_empty S hSsub fun e heE hbe => by
      by_contra heT
      have hsame : bdryBit S1 e = bdryBit S2 e := by
        apply Bool.eq_iff_iff.mpr
        have hm := Finset.ext_iff.mp heq e
        constructor <;> intro h1
        · exact (Finset.mem_filter.mp (hm.mp (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨heE, heT⟩, h1⟩))).2
        · exact (Finset.mem_filter.mp (hm.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨heE, heT⟩, h1⟩))).2
      have hbx : bdryBit S e = xor (bdryBit S1 e) (bdryBit S2 e) := by
        rcases e with ⟨b, i, j⟩; cases b <;>
          (simp only [bdryBit, hmemS, hmemS']; exact xor_xor_comm _ _ _ _)
      rw [hbx, hsame] at hbe; cases bdryBit S2 e <;> simp at hbe
    ext x; by_cases h1 : x ∈ S1 <;> by_cases h2 : x ∈ S2
    · simp [h1, h2]
    · have : x ∈ S := by simp [S, h1, h2]
      rw [hSemp] at this; simp at this
    · have : x ∈ S := by simp [S, h1, h2]
      rw [hSemp] at this; simp at this
    · simp [h1, h2]
  have hF4_le : F4.card ≤ (E \ T).card :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hET : (E \ T).card + T.card = E.card := Finset.card_sdiff_add_card_eq_card hT_sub
  have hHI_sub : HI ⊆ holes := Finset.filter_subset _ _
  have hHH : (holes \ HI).card + HI.card = holes.card :=
    Finset.card_sdiff_add_card_eq_card hHI_sub
  omega

private lemma holes_lower_bound_aux {M : Nat} (hM : 2 ≤ M) (holes : Finset (Cell (M + 2)))
    (hv : valid holes = true) :
    (M : ℤ) * M + (if M % 3 = 0 then (M : ℤ) else 2 * M) ≤ 3 * (holes.card : ℤ) := by
  obtain ⟨hpad, heul⟩ := euler_forest_bound holes hv
  have hw := wlocal_bound hM _ hpad
  omega

private lemma holes_lower_bound {m M : Nat} (hm : m = M + 2) (hM : 2 ≤ M)
    (holes : Finset (Cell m)) (hv : valid holes = true) :
    (M : ℤ) * M + (if M % 3 = 0 then (M : ℤ) else 2 * M) ≤ 3 * (holes.card : ℤ) := by
  subst hm; exact holes_lower_bound_aux hM holes hv

/-! ### Part 4: Explicit optimal layouts and conclusion -/

private lemma a_eq_of_bounds {m : Nat} (s : Finset (Cell m)) (hs : valid s = true)
    (hlb : ∀ t : Finset (Cell m), valid t = true → s.card ≤ t.card) :
    a m = m ^ 2 - s.card := by
  apply congrArg (m ^ 2 - ·)
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨s, mem_layouts.mpr ⟨rfl, hs⟩⟩, fun k hk ⟨t, ht⟩ => ?_⟩
  obtain ⟨htc, htv⟩ := mem_layouts.mp ht
  have := hlb t htv
  omega

private lemma canExit_row {m : Nat} (holes : Finset (Cell m)) (r : Fin m) :
    ∀ j : Nat, (hj : j < m) → (∀ c : Nat, (hc : c ≤ j) → (r, ⟨c, by omega⟩) ∈ holes) →
      canExit holes j (r, ⟨j, hj⟩) = true := by
  intro j
  induction j with
  | zero =>
    intro hj _
    simp [canExit, onEdge]
  | succ j ih =>
    intro hj hrow
    simp only [canExit, Bool.or_eq_true, decide_eq_true_eq]
    right
    refine ⟨(r, ⟨j, by omega⟩), hrow j (by omega), ?_,
      ih (by omega) (fun c hc => hrow c (by omega))⟩
    rw [adj_iff]; left; exact ⟨rfl, Or.inr rfl⟩

private lemma canExit_step {m k : Nat} (holes : Finset (Cell m)) {p q : Cell m}
    (hq : q ∈ holes) (hadj : adjacent p q = true) (hce : canExit holes k q = true) :
    canExit holes (k + 1) p = true := by
  simp only [canExit, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨q, hq, hadj, hce⟩

private lemma card_fin_mod3 (k m : Nat) (hkm : 3 * k ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter fun i => i.val < 3 * k ∧ i.val % 3 = 2).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine (Finset.card_bij
    (fun t ht => (⟨3 * t + 2, by rw [Finset.mem_range] at ht; omega⟩ : Fin m)) ?_ ?_ ?_).symm
  · intro t ht; rw [Finset.mem_range] at ht; simp; omega
  · intro t1 _ t2 _ heq; simp only [Fin.mk.injEq] at heq; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.val / 3, Finset.mem_range.mpr (by omega), by ext; dsimp; omega⟩

private lemma card_fin_lt (L m : Nat) (hL : L ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter fun j => j.val < L).card = L := by
  conv_rhs => rw [← Finset.card_range L]
  refine (Finset.card_bij
    (fun t ht => (⟨t, by rw [Finset.mem_range] at ht; omega⟩ : Fin m)) ?_ ?_ ?_).symm
  · intro t ht; rw [Finset.mem_range] at ht; simp [ht]
  · intro t1 _ t2 _ heq; simp only [Fin.mk.injEq] at heq; exact heq
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.val, Finset.mem_range.mpr hj, rfl⟩

private lemma cover_by_row {m L : Nat} (holes : Finset (Cell m)) (r : Fin m) (p : Cell m)
    (hLm : L ≤ m) (hrow : ∀ c : Nat, (hc : c < L) → (r, ⟨c, by omega⟩) ∈ holes)
    (hpj : p.2.val < L) (hcard : L ≤ holes.card)
    (hri : p.1.val = r.val ∨ p.1.val + 1 = r.val ∨ r.val + 1 = p.1.val) :
    p ∈ holes ∨ canExit holes holes.card p = true := by
  rcases hri with he | he | he
  · left
    have : p = (r, ⟨p.2.val, p.2.isLt⟩) := by ext <;> simp [he]
    rw [this]; exact hrow p.2.val hpj
  · right
    have hce := canExit_row holes r p.2.val p.2.isLt (fun c hc => hrow c (by omega))
    exact canExit_mono holes (by omega : p.2.val + 1 ≤ holes.card)
      (canExit_step holes (hrow p.2.val hpj) ((adj_iff _ _).mpr (Or.inr ⟨rfl, Or.inl he⟩)) hce)
  · right
    have hce := canExit_row holes r p.2.val p.2.isLt (fun c hc => hrow c (by omega))
    exact canExit_mono holes (by omega : p.2.val + 1 ≤ holes.card)
      (canExit_step holes (hrow p.2.val hpj) ((adj_iff _ _).mpr (Or.inr ⟨rfl, Or.inr he⟩)) hce)

private lemma rook_mod2 (k : Nat) : a (3 * k + 2) = (2 * k + 1) * (3 * k + 4) := by
  let rows : Finset (Fin (3 * k + 2)) :=
    Finset.univ.filter fun i => i.val < 3 * k ∧ i.val % 3 = 2
  let cols : Finset (Fin (3 * k + 2)) :=
    Finset.univ.filter fun j => j.val < 3 * k + 1
  let s : Finset (Cell (3 * k + 2)) := rows ×ˢ cols
  have hsc : s.card = k * (3 * k + 1) := by
    rw [Finset.card_product, card_fin_mod3 k (3 * k + 2) (by omega),
      card_fin_lt (3 * k + 1) (3 * k + 2) (by omega)]
  have hsv : valid s = true := by
    simp only [valid, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true']
    intro p hp
    have hoe := (onEdge_false_iff p).mp hp
    have hk1 : 1 ≤ k := by omega
    let t := (p.1.val - 1) / 3
    let r : Fin (3 * k + 2) := ⟨3 * t + 2, by omega⟩
    refine cover_by_row (L := 3 * k + 1) s r p (by omega) ?_ (by omega) ?_ (by dsimp [r, t]; omega)
    · intro c hc; simp [s, rows, cols, r, t]; omega
    · rw [hsc]; exact Nat.le_mul_of_pos_left _ hk1
  have hlb : ∀ t : Finset (Cell (3 * k + 2)), valid t = true → s.card ≤ t.card := by
    intro t ht
    cases k with
    | zero => simp [hsc]
    | succ k' =>
      have hb := holes_lower_bound (M := 3 * (k' + 1)) rfl (by omega) t ht
      rw [ite_eq_left (by omega)] at hb
      rw [hsc]
      have heq : (3 * (k' + 1) : ℤ) * (3 * (k' + 1)) + 3 * (k' + 1) =
          3 * (((k' + 1) * (3 * (k' + 1) + 1) : Nat) : ℤ) := by push_cast; ring
      push_cast at hb; omega
  rw [a_eq_of_bounds s hsv hlb, hsc]
  have hle : k * (3 * k + 1) + (2 * k + 1) * (3 * k + 4) = (3 * k + 2) ^ 2 := by ring
  omega

private lemma rook_mod1 (k : Nat) : a (3 * k + 1) = 6 * k ^ 2 + 6 * k + 1 := by
  cases k with
  | zero =>
    have hsv : valid (∅ : Finset (Cell 1)) = true := by
      simp only [valid, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, Bool.not_eq_true', onEdge_false_iff]
      intro x hx; omega
    rw [a_eq_of_bounds ∅ hsv (fun _ _ => Nat.zero_le _)]; simp
  | succ k' =>
    let m := 3 * (k' + 1) + 1
    let rows : Finset (Fin m) :=
      Finset.univ.filter fun i => i.val < 3 * (k' + 1) ∧ i.val % 3 = 2
    let cols : Finset (Fin m) :=
      Finset.univ.filter fun j => j.val < 3 * (k' + 1)
    let s : Finset (Cell m) := rows ×ˢ cols
    have hsc : s.card = (k' + 1) * (3 * (k' + 1)) := by
      rw [Finset.card_product, card_fin_mod3 (k' + 1) m (by dsimp [m]; omega),
        card_fin_lt (3 * (k' + 1)) m (by dsimp [m]; omega)]
    have hsv : valid s = true := by
      simp only [valid, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true']
      intro p hp
      have hoe := (onEdge_false_iff p).mp hp
      let t := (p.1.val - 1) / 3
      let r : Fin m := ⟨3 * t + 2, by dsimp [m, t] at hoe ⊢; omega⟩
      refine cover_by_row (L := 3 * (k' + 1)) s r p (by dsimp [m]; omega) ?_
        (by dsimp [m] at hoe; omega) ?_
        (by dsimp [r, t]; omega)
      · intro c hc; simp [s, rows, cols, r, t]; omega
      · rw [hsc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hlb : ∀ t : Finset (Cell m), valid t = true → s.card ≤ t.card := by
      intro t ht
      have hb := holes_lower_bound (M := 3 * k' + 2) (by dsimp [m]; omega) (by omega) t ht
      rw [ite_eq_right (by omega)] at hb
      rw [hsc]
      have heq : ((3 * k' + 2 : Nat) : ℤ) * (3 * k' + 2 : Nat) + 2 * (3 * k' + 2 : Nat) + 1 =
          3 * (((k' + 1) * (3 * (k' + 1)) : Nat) : ℤ) := by push_cast; ring
      omega
    change a m = _
    rw [a_eq_of_bounds s hsv hlb, hsc]
    have hle : (k' + 1) * (3 * (k' + 1)) + (6 * (k' + 1) ^ 2 + 6 * (k' + 1) + 1) = m ^ 2 := by
      dsimp [m]; ring
    omega

private lemma rook_mod0 (k : Nat) (hk : 1 ≤ k) : a (3 * k) = 2 * k * (3 * k + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let m := 3 * (k' + 1)
  let rows : Finset (Fin m) :=
    Finset.univ.filter fun i => i.val < 3 * k' ∧ i.val % 3 = 2
  let cols : Finset (Fin m) :=
    Finset.univ.filter fun j => j.val < 3 * k' + 2
  let s1 : Finset (Cell m) := rows ×ˢ cols
  let bcols : Finset (Fin m) :=
    Finset.univ.filter fun j => j.val < 3 * k' ∧ j.val % 3 = 2
  let r1 : Fin m := ⟨3 * k' + 1, by dsimp [m]; omega⟩
  let r2 : Fin m := ⟨3 * k' + 2, by dsimp [m]; omega⟩
  let s2 : Finset (Cell m) := ({r1, r2} : Finset (Fin m)) ×ˢ bcols
  let pLast : Cell m := (r1, r1)
  let s : Finset (Cell m) := insert pLast (s1 ∪ s2)
  have hsc : s.card = k' * (3 * k' + 2) + 2 * k' + 1 := by
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [s1, s2, rows, Finset.mem_product, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      rcases h2.1 with he | he <;> (rw [he] at h1; dsimp [r1, r2] at h1; omega)
    have hnp : pLast ∉ s1 ∪ s2 := by
      simp only [Finset.mem_union, s1, s2, rows, bcols, pLast, Finset.mem_product,
        Finset.mem_filter, r1, not_or]
      constructor <;> (rintro ⟨h1, h2⟩; omega)
    have hr12 : ({r1, r2} : Finset (Fin m)).card = 2 :=
      Finset.card_pair (by intro he; simp [r1, r2] at he)
    rw [Finset.card_insert_of_notMem hnp, Finset.card_union_of_disjoint hd12,
      Finset.card_product, Finset.card_product, hr12,
      card_fin_mod3 k' m (by dsimp [m]; omega), card_fin_lt (3 * k' + 2) m (by dsimp [m]; omega)]
  have hsv : valid s = true := by
    simp only [valid, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true']
    intro p hp
    have hoe := (onEdge_false_iff p).mp hp
    by_cases hpi : p.1.val ≤ 3 * k'
    · have hk1 : 1 ≤ k' := by omega
      let t := (p.1.val - 1) / 3
      let r : Fin m := ⟨3 * t + 2, by dsimp [m, t] at hoe ⊢; omega⟩
      refine cover_by_row (L := 3 * k' + 2) s r p (by dsimp [m]; omega) ?_
        (by dsimp [m] at hoe; omega) ?_
        (by dsimp [r, t]; omega)
      · intro c hc
        apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
        simp [s1, rows, cols, r, t]; omega
      · rw [hsc]; have := Nat.le_mul_of_pos_left (3 * k' + 2) hk1; omega
    · have hpr1 : p.1 = r1 := by ext; dsimp [r1, m] at hoe ⊢; omega
      by_cases hpj : p.2.val = 3 * k' + 1
      · left
        have : p = pLast := Prod.ext hpr1 (Fin.ext hpj)
        rw [this]; exact Finset.mem_insert_self _ _
      · let u := (p.2.val - 1) / 3
        let c : Fin m := ⟨3 * u + 2, by dsimp [m] at hoe ⊢; omega⟩
        have hcb : c ∈ bcols := by simp [bcols, c, u]; dsimp [m] at hoe; omega
        have hm1 : (r1, c) ∈ s := Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨by simp, hcb⟩))
        have hm2 : (r2, c) ∈ s := Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨by simp, hcb⟩))
        have hce2 : canExit s 0 (r2, c) = true := by
          simp only [canExit, onEdge_true_iff, r2, m]; omega
        have hce1 : canExit s 1 (r1, c) = true :=
          canExit_step s hm2 ((adj_iff _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp [r1, r2])⟩)) hce2
        have hpc : p.2.val = c.val ∨ p.2.val + 1 = c.val ∨ c.val + 1 = p.2.val := by
          dsimp [c, u]; omega
        rcases hpc with he | he | he
        · left; have : p = (r1, c) := Prod.ext hpr1 (Fin.ext he)
          rwa [this]
        · right
          exact canExit_mono s (by rw [hsc]; dsimp [m] at hoe; omega : 2 ≤ s.card)
            (canExit_step s hm1 ((adj_iff _ _).mpr (Or.inl ⟨by simp [hpr1], Or.inl he⟩)) hce1)
        · right
          exact canExit_mono s (by rw [hsc]; dsimp [m] at hoe; omega : 2 ≤ s.card)
            (canExit_step s hm1 ((adj_iff _ _).mpr (Or.inl ⟨by simp [hpr1], Or.inr he⟩)) hce1)
  have hlb : ∀ t : Finset (Cell m), valid t = true → s.card ≤ t.card := by
    intro t ht
    cases k' with
    | zero =>
      rw [hsc]; simp only [zero_mul, mul_zero, add_zero, zero_add]
      by_contra hc
      have hte : t = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hte
      have hv' : ∀ x : Cell 3, onEdge x = false →
          x ∈ (∅ : Finset (Cell 3)) ∨ canExit ∅ 0 x = true := by simpa [valid] using ht
      have := hv' (⟨1, by omega⟩, ⟨1, by omega⟩) (by simp [onEdge])
      simp [canExit, onEdge] at this
    | succ k'' =>
      have hb := holes_lower_bound (M := 3 * k'' + 4) (by dsimp [m]; omega) (by omega) t ht
      rw [ite_eq_right (by omega)] at hb
      rw [hsc]
      have heq : ((3 * k'' + 4 : Nat) : ℤ) * (3 * k'' + 4 : Nat) + 2 * (3 * k'' + 4 : Nat) =
          3 * (((k'' + 1) * (3 * (k'' + 1) + 2) + 2 * (k'' + 1) + 1 : Nat) : ℤ) := by
        push_cast; ring
      omega
  change a m = _
  rw [a_eq_of_bounds s hsv hlb, hsc]
  have hle : (k' * (3 * k' + 2) + 2 * k' + 1) + 2 * (k' + 1) * (3 * (k' + 1) + 1) = m ^ 2 := by
    dsimp [m]; ring
  omega

end Proof

/--
"a(3*k) >= 2*k*(3*k + 1); a(3*k+1) >= 6*k^2 + 6*k + 1; a(3*k+2) >= (2*k + 1)*(3*k + 4).
Conjecturally these inequalities hold with equality."
- Andrew Howroyd, Nov 29 2026, [A335445](https://oeis.org/A335445).

The three constructions are conjectured to be optimal for every positive board size.
-/
theorem rook_escape :
    (∀ k : ℕ, 1 ≤ k → a (3 * k) = 2 * k * (3 * k + 1)) ∧
    (∀ k : ℕ, a (3 * k + 1) = 6 * k ^ 2 + 6 * k + 1) ∧
    (∀ k : ℕ, a (3 * k + 2) = (2 * k + 1) * (3 * k + 4)) :=
  ⟨rook_mod0, rook_mod1, rook_mod2⟩

end OeisA335445
