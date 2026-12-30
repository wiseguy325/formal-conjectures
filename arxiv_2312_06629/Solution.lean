module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
import Solution.Combinatorics
import Solution.SmoothedPNT

@[expose] public section

namespace Arxiv2312_06629

/-- The map `φ_k` on integers `x ≥ 2`: `x + k` for a prime `x`, and the largest prime divisor of
`x` for a composite `x`. -/
def phi (k x : ℕ) : ℕ := if x.Prime then x + k else x.primeFactors.sup id

/-- The loops of `φ_k`: the sets `{x, φ_k x, φ_k² x, …}` for a periodic point `x ≥ 2`. -/
def loops (k : ℕ) : Set (Set ℕ) :=
  {c | ∃ x : ℕ, 2 ≤ x ∧ x ∈ Function.periodicPts (phi k) ∧
    c = Set.range fun n : ℕ => (phi k)^[n] x}

/-- For every `m`, some `k` makes `φ_k` have more than `m` distinct loops. -/
theorem loops_unbounded :
    ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ (m : ℕ∞) < (loops k).encard :=
  LoopsUnboundedAux.loops_unbounded_of_prime_ap_lower
    LoopsUnboundedAux.exists_prime_ap_lower

end Arxiv2312_06629
