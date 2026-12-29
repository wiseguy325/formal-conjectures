/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A079727 Conjectures 1 and 2 (Challenge)

Statements of Peter Bala's first and second conjectures on OEIS A079727, matching
`FormalConjectures/OEIS/79727.lean` (with `OeisA3625.A` copied from
`FormalConjectures/OEIS/3625.lean`).
-/

@[expose] public section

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
Conjecture 1 (Peter Bala, 2024):
If prime $p$ is in A003625 then $a(p^2) \equiv 8 + p^2 \pmod{p^3}$.
-/
theorem conjecture1 (p : ℕ) (hp : OeisA3625.A p) :
    a (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3] := by
  sorry

/--
Conjecture 2 (Peter Bala, 2024):
If prime $p$ is in A003625 then $a(p(p-1)) \equiv p^2 \pmod{p^3}$.
-/
theorem conjecture2 (p : ℕ) (hp : OeisA3625.A p) :
    a (p * (p - 1)) ≡ p ^ 2 [MOD p ^ 3] := by
  sorry

end OeisA79727
