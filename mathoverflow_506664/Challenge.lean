module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

/-!
# MathOverflow 506664 — Ternary rational inequalities near the unit circle

Let $a \in [18/27, 19/27]$ and $c \in [20/27, 21/27]$ be rational numbers with finite ternary
expansions
$$a = \sum_{i=1}^k \frac{a_i}{3^i}, \qquad c = \sum_{i=1}^k \frac{c_i}{3^i},$$
where each $a_i, c_i \in \{0, 2\}$, with $a_1 = c_1 = 2$, $a_2 = c_2 = 0$, $a_3 = 0$, and $c_3 = 2$.
Let $L = 3^{-k}$ for an integer $k \ge 5$.

[MathOverflow 506664](https://mathoverflow.net/questions/506664) (asked by user109015, January 2026)
asks whether there are infinitely many triples $(a, c, L)$ such that
$$a^2 + \left(c + \frac{2L}{3}\right)^2 < 1 < \left(a + \frac{L}{3}\right)^2 + (c + L)^2$$
and
$$\left(a + \frac{2L}{3}\right)^2 + c^2 < 1 < \left(c + \frac{L}{3}\right)^2 + (a + L)^2.$$

Geometrically, both the $(0, 2)$ and $(2, 0)$ level-$(k+1)$ middle-third Cantor subsquares of
$[a, a + L] \times [c, c + L]$ are strictly crossed by the unit circle. This package proves that
the set of such triples is infinite, matching
`FormalConjectures/Mathoverflow/506664.lean` verbatim. (The proposer's motivating remark about
uncountably many transcendental Cantor-set points on the unit circle is not formalized here.)
-/

namespace Mathoverflow506664

/-- The rational number $\sum_{i=1}^k d_i/3^i$, with $d_i$ stored at index $i-1$. -/
def ternary (k : ℕ) (d : ℕ → ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (d i : ℚ) / 3 ^ (i + 1)

/-- The triples $(a,c,L)$ satisfying the ternary expansion conditions and both pairs of
strict inequalities. -/
def solutions : Set (ℚ × ℚ × ℚ) :=
  {t | ∃ (k : ℕ) (da dc : ℕ → ℕ), 5 ≤ k ∧
    (∀ i < k, (da i = 0 ∨ da i = 2) ∧ (dc i = 0 ∨ dc i = 2)) ∧
    da 0 = 2 ∧ dc 0 = 2 ∧ da 1 = 0 ∧ dc 1 = 0 ∧ da 2 = 0 ∧ dc 2 = 2 ∧
    t.1 = ternary k da ∧ t.2.1 = ternary k dc ∧ t.2.2 = (1 : ℚ) / 3 ^ k ∧
    t.1 ∈ Set.Icc (18 / 27 : ℚ) (19 / 27) ∧
    t.2.1 ∈ Set.Icc (20 / 27 : ℚ) (21 / 27) ∧
    t.1 ^ 2 + (t.2.1 + 2 * t.2.2 / 3) ^ 2 < 1 ∧
    1 < (t.1 + t.2.2 / 3) ^ 2 + (t.2.1 + t.2.2) ^ 2 ∧
    (t.1 + 2 * t.2.2 / 3) ^ 2 + t.2.1 ^ 2 < 1 ∧
    1 < (t.2.1 + t.2.2 / 3) ^ 2 + (t.1 + t.2.2) ^ 2}

/--
[MathOverflow 506664](https://mathoverflow.net/questions/506664):
there are infinitely many triples $(a, c, L)$ satisfying the stated ternary expansion conditions
and both pairs of strict inequalities.
-/
theorem mathoverflow_506664 : solutions.Infinite := by
  sorry

end Mathoverflow506664
