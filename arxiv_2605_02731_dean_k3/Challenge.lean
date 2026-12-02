module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

/-!
# Dean's Conjecture for $k = 3$ (Chen–Saito 1994)

Every finite simple graph with minimum degree at least $3$ contains a cycle whose length
is divisible by $3$ (Chen and Saito, J. Combin. Theory Ser. B, 1994; arXiv:2605.02731).
-/

open SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def SimpleGraph.cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

namespace Arxiv.«2605.02731»

/--
The case $k = 3$, proved by Chen and Saito [ChSa94].
-/
theorem dean_conjecture.variants.three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree) :
    ∃ m ∈ G.cycleLengths, 3 ∣ m := by
  sorry

end Arxiv.«2605.02731»
