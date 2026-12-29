module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
import Solution.PrimeGapBitmask

@[expose] public section

namespace OeisA92243

/-- The $n$-th prime gap $g(n) = p_n - p_{n-1}$ for $n \ge 1$,
where $p_i$ is the $i$-th prime (0-indexed). -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

/-- Score at stage $n$ in "tug of war" between prime gap increases vs. prime gap decreases. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n ≤ 1 then 0
  else
    ∑ k ∈ Finset.Icc 2 n,
      ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign

theorem conjecture1 : ∃ n > 250000, a n > 0 := by
  refine ⟨261150, by decide, ?_⟩
  unfold a primeGap
  rw [ite_eq_right (by decide)]
  exact PrimeGapBitmask.primeGapTugOfWar_pos_of_bitmask 21 1833291
    (PrimeGapBitmask.compMask 957 0 5 21) 10 956 77 261150
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun k hk =>
      (PrimeGapBitmask.testBit_compMask_sound 957 0 5 21 k (by decide) (by decide) hk).2)
    (by rfl)

end OeisA92243
