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

public import Mathlib

@[expose] public section

open Finset

namespace Green21

/--
The largest $d \leq r$ such that $\sum_{i \in I} a_i \equiv 0 \pmod{2^d}$ for some non-empty
subset $I \subseteq [k]$, where $a_1, \dots, a_k \in \mathbb{Z}/2^r\mathbb{Z}$.

Congruence mod $2^d$ of an element of $\mathbb{Z}/2^r\mathbb{Z}$ is expressed through its
canonical representative `ZMod.val`; this is unambiguous because $d$ is capped at $r$.
-/
noncomputable def maxDepth {k r : ℕ} (a : Fin k → ZMod (2 ^ r)) : ℕ :=
  sSup {d | d ≤ r ∧ ∃ I : Finset (Fin k), I.Nonempty ∧ 2 ^ d ∣ (∑ i ∈ I, a i).val}

/--
Strong $k = 3$ counterexample to Milićević's 2-adic variant of Rado's boundedness conjecture
([ElJo23, Conjecture 11.1]): for every $K$, there exist $r > 0$ and $a : \mathrm{Fin}\ 3 \to \mathbb{Z}/2^r\mathbb{Z}$
such that every $K$-colouring admits a monochromatic solution with pairwise distinct entries,
none divisible by $2^{r - \mathrm{maxDepth}(a)}$, and $2^{r - \mathrm{maxDepth}(a)} \nmid (x_2 - x_0)$.
-/
theorem milicevic_k3_strong_counterexample (K : ℕ) :
    ∃ (r : ℕ) (_ : 0 < r) (a : Fin 3 → ZMod (2 ^ r)),
      ∀ col : ZMod (2 ^ r) → Fin K,
        ∃ x : Fin 3 → ZMod (2 ^ r),
          (∀ i j, col (x i) = col (x j)) ∧
          ∑ i, a i * x i = 0 ∧
          (∀ i, ¬ (2 ^ (r - maxDepth a) ∣ (x i).val)) ∧
          (x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2) ∧
          ¬ (2 ^ (r - maxDepth a) ∣ (x 2 - x 0).val) := by
  sorry

/--
Disproof of Milićević's 2-adic variant of Rado's boundedness conjecture [ElJo23, Conjecture 11.1].
-/
theorem green_21.variants.milicevic : ¬ (∀ k : ℕ, ∃ K : ℕ, ∀ r : ℕ, 0 < r →
    ∀ a : Fin k → ZMod (2 ^ r), ∃ col : ZMod (2 ^ r) → Fin K,
      ∀ x : Fin k → ZMod (2 ^ r), (∀ i j, col (x i) = col (x j)) →
        ∑ i, a i * x i = 0 → ∀ i, 2 ^ (r - maxDepth a) ∣ (x i).val) := by
  sorry

end Green21
