module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# OEIS A079727 — Peter Bala's modulo $p^4$ supercongruence (conjecture3)

For every prime $p \equiv 3, 5, 6 \pmod 7$ (OEIS A003625),
$a((p^2 - 1)/2) \equiv p^2 \pmod{p^4}$, where $a(n) = \sum_{k=0}^n \binom{2k}{k}^3$.
-/

namespace OeisA3625

/-- A prime $p$ is in A003625 if $p \equiv 3, 5, \text{ or } 6 \pmod 7$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

end OeisA3625

namespace OeisA79727

/-- $a(n) = \sum_{k=0}^n \binom{2k}{k}^3$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3

/--
Conjecture 3 (Peter Bala, 2024):
If prime $p$ is in A003625 then $a((p^2-1)/2) \equiv p^2 \pmod{p^4}$.
-/
theorem conjecture3 (p : ℕ) (hp : OeisA3625.A p) :
    a ((p ^ 2 - 1) / 2) ≡ p ^ 2 [MOD p ^ 4] := by
  sorry

end OeisA79727
