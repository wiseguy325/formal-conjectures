# OEIS A190969 Conjecture 1

Kernel-verified Lean 4 proof of `OeisA190969.conjecture_1` (Zhi-Wei Sun, Mar 13 2013):
for every odd prime $p$,

$$\sum_{k=0}^{p-1} a(4k) \binom{2k}{k}^3 (-4096)^{-k} \equiv 0 \pmod{p^2},$$

where $a(0) = 0$, $a(1) = 1$, and $a(n+2) = 5 a(n+1) - 8 a(n)$.

## Proof structure

- `Challenge.lean`: standalone statement (Mathlib-only imports), matching
  `FormalConjectures/OEIS/190969.lean` verbatim.
- `Solution/A190969ModBase.lean`: recurrence bridge, $p = 7$ case, and inert-prime case
  $(\frac{-7}{p}) = -1$ in `ZMod (p ^ 2)`.
- `Solution/SplitPrimePartC1.lean` & `Solution/SplitPrimePartC2.lean`: split-prime case
  $(\frac{-7}{p}) = 1$ in `ZMod (p ^ 2)`.
- `Solution.lean`: exports `OeisA190969.conjecture_1` with only standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Divergences & Sources

None. Proof first posted on `google-deepmind/formal-conjectures` PR #8760 (2026-11-30).
Problem statement from [OEIS A190969](https://oeis.org/A190969); background reference
Zhi-Wei Sun, *Conjectures on representations involving primes* (arXiv:1211.1588).
An independent public Lean 4 formalization (`OEIS_A190969_c1.lean`) is also listed in
`presencis/verified-proof-ledger` (not opened or consulted); no priority is claimed.
The public repository `https://github.com/kolinhuang0427/open-math-results` also lists an `oeis-A190969` entry (not opened or consulted).
