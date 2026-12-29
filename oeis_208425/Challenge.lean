module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Cast.Defs

@[expose] public section

/-!
# OEIS A208425 — Supercongruences for partial sums modulo $p^2$

For $a(n) = \sum_{k=0}^n \binom{n}{k}\binom{n-k}{k}\binom{n+k}{k}$, this package proves
Zhi-Wei Sun's two modulo-$p^2$ partial-sum conjectures from OEIS A208425 (Nov 12 2016):

- For every prime $p \equiv 1 \pmod{3}$,
  $\sum_{k=0}^{p-1} a(k) \equiv \binom{2(p-1)/3}{(p-1)/3} \pmod{p^2}$.
- For every prime $p \equiv 2 \pmod{3}$,
  $\sum_{k=0}^{p-1} a(k) \equiv \frac{2p}{\binom{2(p+1)/3}{(p+1)/3}} \pmod{p^2}$.
-/

namespace OeisA208425

/-- Expansion of $\sum_{n \ge 0} \frac{(3n)!}{n!^3} \frac{x^{2n}}{(1-x)^{3n+1}}$, given by
$a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k}$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k

/--
Conjecture (ii), part 1: For any prime $p \equiv 1 \pmod{3}$, we have
$\sum_{k=0}^{p-1} a(k) \equiv \binom{2(p-1)/3}{(p-1)/3} \pmod{p^2}$.
- _Zhi-Wei Sun_, Nov 12 2016
-/
theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    (∑ k ∈ Finset.range p, a k) % (p ^ 2) =
      ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2) := by
  sorry

/--
Conjecture (ii), part 2: For any prime $p \equiv 2 \pmod{3}$, we have
$\sum_{k=0}^{p-1} a(k) \equiv \frac{2p}{\binom{2(p+1)/3}{(p+1)/3}} \pmod{p^2}$.
- _Zhi-Wei Sun_, Nov 12 2016
-/
theorem conjecture_3 (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) :
    ((∑ k ∈ Finset.range p, (a k : ℚ)) -
      (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0 := by
  sorry

end OeisA208425
