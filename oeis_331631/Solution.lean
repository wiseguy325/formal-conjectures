module

public import Solution.Powers
public import Solution.GreedyGeometricBlock
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.List.Infix

@[expose] public section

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

theorem conjecture :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k := by
  classical
  have hlog : Irrational (Real.log (3 : ℝ) / Real.log (10 : ℝ)) := by
    apply Nat.irrational_log_div_log_of_pow_ne (by decide) (by decide)
    intro p q hq heq
    rcases p with _ | p
    · have : 3 ^ q ≥ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hq
      simp only [pow_zero, pow_one] at heq this
      omega
    · have hodd : Odd (3 ^ q) := (by decide : Odd 3).pow
      have heven : Even (10 ^ (p + 1)) := Even.pow_of_ne_zero (by decide) (Nat.succ_ne_zero p)
      rw [heq] at hodd
      exact Nat.not_even_iff_odd.mpr hodd heven
  have hex : ∀ s : ℕ, 0 < s → ∃ e : ℕ, 0 < e ∧ ContainsSeed s (s * 3 ^ e) := fun s hs => by
    obtain ⟨e, he, hsuf⟩ := Nat.exists_digits_isSuffix_mul_pow (by decide) (by decide) hs hlog
    exact ⟨e, he, hsuf.isInfix⟩
  let stopFn : ℕ → ℕ := fun s => if h : 0 < s then Nat.find (hex s h) else 1
  obtain ⟨a, boundary, stop, hbd0, hblk, hinj, hsurj⟩ :=
    Nat.exists_greedyGeometricBlock_perm (r := 3) (stopFn := stopFn) (by decide)
  refine ⟨a, ⟨boundary, stop, hbd0, fun k => ?_⟩, hinj, hsurj⟩
  obtain ⟨⟨hpos, hmiss, hleast⟩, hstop, hvals, hnext⟩ := hblk k
  refine ⟨⟨⟨hpos, hmiss⟩, fun v hv => hleast v hv.1 hv.2⟩, ?_, hvals, hnext⟩
  rw [hstop]
  simp only [stopFn, dite_eq_left hpos]
  exact ⟨(Nat.find_spec (hex _ hpos)).1, (Nat.find_spec (hex _ hpos)).2,
    fun j hj hlt hcont => Nat.find_min (hex _ hpos) hlt ⟨hj, hcont⟩⟩

end OeisA331631
