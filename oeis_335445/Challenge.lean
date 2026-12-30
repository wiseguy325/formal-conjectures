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

/--
"a(3*k) >= 2*k*(3*k + 1); a(3*k+1) >= 6*k^2 + 6*k + 1; a(3*k+2) >= (2*k + 1)*(3*k + 4).
Conjecturally these inequalities hold with equality."
- Andrew Howroyd, Nov 29 2026, [A335445](https://oeis.org/A335445).

The three constructions are conjectured to be optimal for every positive board size.
-/
theorem rook_escape :
    (∀ k : ℕ, 1 ≤ k → a (3 * k) = 2 * k * (3 * k + 1)) ∧
    (∀ k : ℕ, a (3 * k + 1) = 6 * k ^ 2 + 6 * k + 1) ∧
    (∀ k : ℕ, a (3 * k + 2) = (2 * k + 1) * (3 * k + 4)) := by
  sorry

end OeisA335445
