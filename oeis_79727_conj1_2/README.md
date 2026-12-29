# OEIS A079727 Conjectures 1 and 2

Kernel-verified Lean 4 proofs of `OeisA79727.conjecture1` and `OeisA79727.conjecture2`
(Peter Bala, July 2024): for any prime $p \equiv 3, 5, 6 \pmod 7$ (OEIS A003625) and
$a(n) = \sum_{k=0}^n \binom{2k}{k}^3$,

- $a(p^2) \equiv 8 + p^2 \pmod{p^3}$,
- $a(p(p-1)) \equiv p^2 \pmod{p^3}$.

## Proof structure

- `Challenge.lean`: standalone statements (Mathlib-only imports), matching
  `FormalConjectures/OEIS/79727.lean` verbatim (with `OeisA3625.A` copied from
  `FormalConjectures/OEIS/3625.lean`).
- `Solution/BinomModP3.lean`: binomial congruences modulo $p^3$.
- `Solution/InertSupercong.lean`: inert-prime supercongruence modulo $p^2$.
- `Solution/ClausenWronskian.lean`: Clausen/Wronskian differential identities.
- `Solution/Main.lean`: reduction combining the helper results (handling $p = 3$ directly).
- `Solution.lean`: exports `OeisA79727.conjecture1` and `OeisA79727.conjecture2`
  with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Divergences & Sources

None. Proof first posted on `google-deepmind/formal-conjectures` PR #8761 (2026-11-30).
Problem statement from [OEIS A079727](https://oeis.org/A079727).
A separate public proof by Sai Smaran S B (posted 2026-12-02,
https://hexagonmath.org/2612.00230v1) was not opened or consulted; no priority is claimed.
