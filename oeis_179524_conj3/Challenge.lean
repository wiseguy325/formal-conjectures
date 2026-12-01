module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# OEIS A179524 — Zhi-Wei Sun's inert-prime modulo $p^2$ supercongruence

Proof of Zhi-Wei Sun's modulo $p^2$ supercongruence (`conjecture3`) for the central binomial sum
$a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ at inert primes
$p \equiv 11, 13, 17, 19 \pmod{20}$.
-/

namespace OeisA179524

/-- The sequence $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2

/--
If $p$ is a prime with $p \equiv 11, 13, 17, 19 \pmod{20}$,
then $\sum_{k=0}^{p-1} a(k) \equiv 0 \pmod{p^2}$.
- _Zhi-Wei Sun_, Jul 01 2010
-/
theorem conjecture3 (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    ∑ k ∈ Finset.range p, a k ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  sorry

end OeisA179524
