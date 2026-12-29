# Disproof of OEIS A069004 Lower Bound (`5 a(n) ≥ π(n)`)

Formal Lean 4 disproof of `OeisA69004.conjecture2.variants.without_upper_bound`, proving
there exists `n > 1` with `5 * a n < Nat.primeCounting n` (the three stated equalities
`π(2) = a(2) = 1`, `π(10) = a(10) = 4`, and `5 * a(12) = 5 = π(12)` all hold, so the
proof refutes the lower-bound conjunct directly).

## Proof structure

- `Challenge.lean`: standalone definition `a` and negated statement (Mathlib-only imports),
  matching `FormalConjectures/OEIS/69004.lean` verbatim.
- `Solution/SumOfSquaresSieve.lean`: Chebyshev's lower bound on `π(n)`, elementary Selberg
  sieve upper bound along odd integers divisible by many primes `p ≡ 3 (mod 4)`, unboundedness
  of the Euler product `∏_{p ≤ X, p ≡ 3 (4)} p / (p - 1)`, and a lattice-point count on
  coprime sums of two squares.
- `Solution.lean`: derives the contradiction using only `propext`, `Classical.choice`, and `Quot.sound`.

## Related independent work

This proof was first posted on 2026-11-29 in `google-deepmind/formal-conjectures` PR #8674.
Sheikh Azizul Hakim independently proved that `a(n) / π(n)` has limit inferior `0` in
*A Vanishing Lower Ratio for Primes of the Form n^2+s^2* (`https://arxiv.org/abs/2611.36944`,
submitted 2026-11-27). That preprint was not consulted, and no priority is claimed.
