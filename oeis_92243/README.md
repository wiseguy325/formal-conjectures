# OEIS A092243 — Positive Return Beyond 250000

Kernel-verified Lean 4 proof of `OeisA92243.conjecture1`, showing that the prime-gap
tug-of-war score satisfies $a(n) > 0$ for some $n > 250000$, explicitly at
$n = 261150$ (0-indexed $p_{261150} = 3666581$, $a(261150) = 1$).

## Proof structure

- `Challenge.lean`: standalone statement (Mathlib-only imports), matching
  `FormalConjectures/OEIS/92243.lean` verbatim.
- `Solution/PrimeGapBitmask.lean`: self-contained bit-parallel odd prime sieve,
  SWAR bit-parallel popcount, and consecutive prime-gap transition scanner over
  natural-number bitmasks, proved sound against `Nat.nth Nat.Prime`.
- `Solution.lean`: proves `OeisA92243.conjecture1` purely in Lean's kernel
  (no `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound`).

## Related independent work

This proof was first posted on 2026-11-29 in `google-deepmind/formal-conjectures` PR #8626.
An earlier open GitHub issue (`google-deepmind/formal-conjectures` issue #8403, posted
2026-11-27 by GitHub user `mrigankswork`) also reports a Lean 4 proof of
`OeisA92243.conjecture1` at `a(261150) = 1`. That issue was not consulted, and no priority
is claimed.
