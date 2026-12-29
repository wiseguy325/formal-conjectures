# OEIS A079727 Conjecture 4

Kernel-verified Lean 4 proof of `OeisA79727.conjecture4` (Peter Bala, 2024):
if $n$ is a product of distinct primes $p \equiv 3, 5, 6 \pmod 7$ (OEIS A003625)
and $a(m) = \sum_{k=0}^m \binom{2k}{k}^3$, then $n^2 \mid a((n - 1) / 2)$.

## Proof structure

- `Challenge.lean`: standalone statement (Mathlib-only imports), matching
  `FormalConjectures/OEIS/79727.lean` verbatim (with `OeisA3625.A` copied from
  `FormalConjectures/OEIS/3625.lean`). Note that `∏ p ∈ S, p - 1` parses as
  `(∏ p ∈ S, p) - 1`.
- `Solution/HalfSumModP2.lean`: inert-prime half-sum congruence modulo $p^2$.
- `Solution/HarmonicHalfSum.lean`: harmonic-sum cancellation modulo $p$.
- `Solution/Main.lean`: shifted-block argument and pairwise coprimality.
- `Solution.lean`: exports `OeisA79727.conjecture4` with only standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Divergences & Sources

None. Proof first posted on `google-deepmind/formal-conjectures` PR #8790 (2026-11-30).
Problem statement from [OEIS A079727](https://oeis.org/A079727).
A separate public proof by Sai Smaran S B (posted 2026-12-02,
https://hexagonmath.org/2612.00230v1) was not opened or consulted; no priority is claimed.
