module

public import Solution.SumOfSquaresSieve
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace OeisA69004

open Finset

/-- Number of times $n^2 + s^2$ is prime for positive integers $s < n$. -/
def a (n : ℕ) : ℕ :=
  ∑ s ∈ Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0

theorem conjecture2.variants.without_upper_bound : ¬ (
    (∀ n : ℕ, 1 < n → 5 * a n ≥ Nat.primeCounting n) ∧
    Nat.primeCounting 2 = a 2 ∧
    Nat.primeCounting 10 = a 10 ∧
    5 * a 12 = Nat.primeCounting 12) := by
  rintro ⟨h, -, -, -⟩
  obtain ⟨n, hn, hlt⟩ := SumOfSquaresSieve.exists_five_mul_sumOfSquaresPrimeCount_lt_primeCounting
  exact absurd (h n hn) (not_le_of_gt hlt)

end OeisA69004
