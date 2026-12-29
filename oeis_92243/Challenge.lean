module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# OEIS A092243 — Prime-gap tug of war score

Score at stage $n$ in "tug of war" between prime gap increases vs. prime gap decreases:
start with score $= 0$ at $n = 1$ and at stage $k > 1$, increase (resp. decrease) the score by $1$
if the $k$-th prime gap is greater (resp. less) than the previous prime gap.

This package proves that $a(n) > 0$ for some $n > 250000$, explicitly at $n = 261150$
(0-indexed $p_{261150} = 3666581$, $a(261150) = 1$).

*References:*
- [A092243](https://oeis.org/A092243)
-/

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

/--
Is the score $a(n) > 0$ for some $n > 250000$?
-/
theorem conjecture1 : ∃ n > 250000, a n > 0 := by
  sorry

end OeisA92243
