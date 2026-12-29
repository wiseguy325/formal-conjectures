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
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Solution.AlternatingCentralBinomialMod

/-!
# OEIS A179537 Conjectures 2 and 4 (Solution)

Proves Zhi-Wei Sun's conjectures 2 and 4 on OEIS A179537 (including `p = 7` in
`conjecture4`) using `Solution/AlternatingCentralBinomialMod.lean`.
-/

@[expose] public section

namespace OeisA179537

/-- The sequence $a(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n-k}{k}^2 (-16)^k$. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 * (-16 : ℤ) ^ k

/--
If $p$ is a prime with $(p/7) = -1$, then
$\sum_{k=0}^{p-1} (-1)^k a(k) \equiv 0 \pmod{p^2}$.
- _Zhi-Wei Sun_, Jul 17 2010
-/
theorem conjecture2 (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7)
    (h_leg : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD (p : ℤ) ^ 2] :=
  AlternatingCentralBinomialMod.sum_alt_a_modEq_zero p hp7 h_leg

/--
$\sum_{k=0}^{p-1} (42k + 37) (-1)^k a(k) \equiv p(21(p/7) + 16) \pmod{p^2}$ for any prime $p$.
- _Zhi-Wei Sun_, Jul 17 2010
-/
theorem conjecture4 (p : ℕ) [Fact p.Prime] :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2] := by
  rcases eq_or_ne p 7 with rfl | hp7
  · have hleg : @legendreSym 7 ⟨by decide⟩ (7 : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff]
      decide
    simp only [Nat.cast_ofNat, hleg, mul_zero, zero_add]
    decide
  · exact AlternatingCentralBinomialMod.sum_weighted_alt_a_modEq p hp7

end OeisA179537
