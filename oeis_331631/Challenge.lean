module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.List.Infix

@[expose] public section

/-!
# OEIS A331631 — Tripling-digits greedy block sequence

Starting with the least positive integer not used previously, repeatedly triple it and stop
the block at the first positive power whose decimal expansion contains the seed's digits.
This package proves that the resulting sequence is a permutation of the positive integers.
-/

namespace OeisA331631

/-- The decimal digits of `seed` occur contiguously in the decimal digits of `value`. -/
def ContainsSeed (seed value : ℕ) : Prop :=
  (Nat.digits 10 seed).IsInfix (Nat.digits 10 value)

/-- `exponent` is the first positive tripling exponent whose value contains the seed. -/
def StopsAt (seed exponent : ℕ) : Prop :=
  0 < exponent ∧
    ContainsSeed seed (seed * 3 ^ exponent) ∧
    ∀ j, 0 < j → j < exponent → ¬ContainsSeed seed (seed * 3 ^ j)

/-- `value` is positive and has not occurred before index `start`. -/
def MissingBefore (a : ℕ → ℕ) (start value : ℕ) : Prop :=
  0 < value ∧ ∀ i < start, a i ≠ value

/-- `seed` is the least positive value missing before a block boundary. -/
def LeastMissingBefore (a : ℕ → ℕ) (start seed : ℕ) : Prop :=
  MissingBefore a start seed ∧
    ∀ value, MissingBefore a start value → seed ≤ value

/--
A total sequence follows the construction when explicit consecutive block boundaries and finite
first-stopping exponents witness every block.
-/
def FollowsRule (a : ℕ → ℕ) : Prop :=
  ∃ boundary stop : ℕ → ℕ,
    boundary 0 = 0 ∧
    ∀ blockIndex,
      let start := boundary blockIndex
      let seed := a start
      LeastMissingBefore a start seed ∧
        StopsAt seed (stop blockIndex) ∧
        (∀ j ≤ stop blockIndex, a (start + j) = seed * 3 ^ j) ∧
        boundary (blockIndex + 1) = start + stop blockIndex + 1

/--
[OEIS A331631](https://oeis.org/A331631):
The tripling-digits greedy block sequence is a permutation of the positive integers.
-/
theorem conjecture :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k := by
  sorry

end OeisA331631
