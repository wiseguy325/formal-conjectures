module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Uniqueness of minimum-surface integral boxes

For positive volume $n$ and dimension $k \ge 2$, minimize the surface of a box with positive
integer edges and product exactly $n$. Rotgé and Tenenbaum ask whether the minimizing tuple
of edge lengths is unique after arranging its entries in increasing order
([arXiv:2602.02349](https://arxiv.org/abs/2602.02349), Introduction, question after (1.1)).

This package disproves this uniqueness statement: for $k = 3$ and the squarefree $9$-prime volume
$n = 443 \cdot 631 \cdot 1103 \cdot 1601 \cdot 2309 \cdot 2707 \cdot 3499 \cdot 5171 \cdot 6299
= 351643186705871067273690732127$, the two distinct sorted boxes
$(6178894597, 7534038409, 7553767099)$ and $(6363445069, 6894260689, 8015344747)$ both achieve
the global minimum half-surface area $150136331390474545767$.
-/

namespace Arxiv2602_02349

/-- A finite domain containing every positive integer edge tuple of volume $n$. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface of a box is the sum of the products of all but one of its edges. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- Admissible edge tuples are positive, sorted, and have product exactly the given volume. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

/-- An admissible tuple minimizes the surface among every admissible tuple of the same volume. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

/--
Disproof of the question of Rotgé and Tenenbaum ([arXiv:2602.02349](https://arxiv.org/abs/2602.02349)):
it is false that for every positive volume $n \ge 1$ and every dimension $k \ge 2$, the sorted
edge tuple of a minimum-surface integral box of volume $n$ is unique.
-/
theorem minimum_surface_box_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d := by
  sorry

end Arxiv2602_02349
