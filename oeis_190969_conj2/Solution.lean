module

import Oeis190969Conj2
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace OeisA190969

/--
The sequence defined by $a(0) = 0$, $a(1) = 1$, and $a(n+2) = 5a(n+1) - 8a(n)$.
-/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 5 * a (n + 1) - 8 * a n

/--
The modular sum $S(p) = \sum_{k=0}^{p-1} \frac{a(4k) \binom{2k}{k}^3}{(-4096)^k}$ evaluated in
$\mathbb{Z}/p^m\mathbb{Z}$.
-/
def sMod (p m : ℕ) : ZMod (p ^ m) :=
  ∑ k ∈ Finset.range p,
    (a (4 * k) : ZMod (p ^ m)) * ((2 * k).choose k : ZMod (p ^ m)) ^ 3 *
      ((-4096 : ZMod (p ^ m)) ^ k)⁻¹

theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h7 : p % 7 ∈ ({1, 2, 4} : Finset ℕ)) :
    sMod p 3 = 0 := by
  have ha : ∀ n, a n = Oeis190969Conj2.a190969 n := by
    intro n
    suffices h : ∀ m, a m = Oeis190969Conj2.a190969 m ∧
        a (m + 1) = Oeis190969Conj2.a190969 (m + 1) from (h n).1
    intro m
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [a, Oeis190969Conj2.a190969, ih.1, ih.2]
  have hs : sMod p 3 = Oeis190969Conj2.sMod p 3 := by
    unfold sMod Oeis190969Conj2.sMod
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha]
  rw [hs]
  exact Oeis190969Conj2.sum_a190969_mod_cube p hp hp2 h7

end OeisA190969
