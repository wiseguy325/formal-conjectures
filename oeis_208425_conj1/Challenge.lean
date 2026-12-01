module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# OEIS A208425 — Zhi-Wei Sun's $p$-adic integrality supercongruence (conjecture_1)

For any prime $p > 3$ and positive integer $n$, $(a(pn) - a(n)) / (pn)^3$ is a $p$-adic integer,
where $a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k}$.
-/

namespace OeisA208425

/-- Expansion of $\sum_{n \ge 0} \frac{(3n)!}{n!^3} \frac{x^{2n}}{(1-x)^{3n+1}}$, given by
$a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k}$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k

/--
Conjecture (i): For any prime $p > 3$ and positive integer $n$, the number
$(a(pn)-a(n))/(pn)^3$ is always a $p$-adic integer.
- _Zhi-Wei Sun_, Nov 12 2016
-/
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hpgt3 : 3 < p) (n : ℕ) (hn : 0 < n) :
    0 ≤ padicValRat p (((a (p * n) : ℚ) - (a n : ℚ)) / ((p * n : ℚ) ^ 3)) := by
  sorry

end OeisA208425
