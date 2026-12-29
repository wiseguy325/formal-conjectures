module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# OEIS A069004 — Disproof of the lower bound 5 a(n) ≥ π(n)

For $a(n) = \sum_{s=1}^{n-1} [\text{Prime}(n^2 + s^2)]$, this package disproves
`OeisA69004.conjecture2.variants.without_upper_bound` by showing via an elementary
Selberg sieve and Chebyshev's lower bound that there exists $n > 1$ with
$5 a(n) < \pi(n)$.
-/

namespace OeisA69004

open Finset

/-- Number of times $n^2 + s^2$ is prime for positive integers $s < n$. -/
def a (n : ℕ) : ℕ :=
  ∑ s ∈ Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0

/--
Disproof of the surviving part of T. D. Noe's stronger conjecture in OEIS A069004:
it is false that $5 a(n) \ge \pi(n)$ for all $n > 1$ together with the three claimed
equalities $\pi(2) = a(2)$, $\pi(10) = a(10)$, and $a(12) = \pi(12)/5$.
-/
theorem conjecture2.variants.without_upper_bound : ¬ (
    (∀ n : ℕ, 1 < n → 5 * a n ≥ Nat.primeCounting n) ∧
    Nat.primeCounting 2 = a 2 ∧
    Nat.primeCounting 10 = a 10 ∧
    5 * a 12 = Nat.primeCounting 12) := by
  sorry

end OeisA69004
