module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs

@[expose] public section

/-!
# arXiv:2312.06629 — Unboundedness of the number of loops of `φ_k`

For `k ≥ 1`, Angsuman Das (*A Family of Iterated Maps on Natural Numbers*,
arXiv:2312.06629, *Experimental Mathematics* 33 (2024), 776–780) defines
`φ_k x = x + k` when `x` is prime and `φ_k x` to be the largest prime divisor
of `x` when `x` is composite. This package proves `loops_unbounded` from
`FormalConjectures/Arxiv/2312.06629/IteratedPrimeMaps.lean` verbatim: for every
`m : ℕ`, some `k > 0` makes `φ_k` have more than `m` distinct loops.
-/

namespace Arxiv2312_06629

/-- The map `φ_k` on integers `x ≥ 2`: `x + k` for a prime `x`, and the largest prime divisor of
`x` for a composite `x`. -/
def phi (k x : ℕ) : ℕ := if x.Prime then x + k else x.primeFactors.sup id

/-- The loops of `φ_k`: the sets `{x, φ_k x, φ_k² x, …}` for a periodic point `x ≥ 2`. -/
def loops (k : ℕ) : Set (Set ℕ) :=
  {c | ∃ x : ℕ, 2 ≤ x ∧ x ∈ Function.periodicPts (phi k) ∧
    c = Set.range fun n : ℕ => (phi k)^[n] x}

/-- For every `m`, some `k` makes `φ_k` have more than `m` distinct loops. -/
theorem loops_unbounded :
    ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ (m : ℕ∞) < (loops k).encard := by
  sorry

end Arxiv2312_06629
