# OEIS A179537 Conjectures 2 and 4

Kernel-verified Lean 4 proofs of `OeisA179537.conjecture2` and
`OeisA179537.conjecture4` (Zhi-Wei Sun, July 2010) for
$a(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n-k}{k}^2 (-16)^k$:

- `conjecture2`: alternating partial sum modulo $p^2$ when $(\frac{p}{7}) = -1$.
- `conjecture4`: weighted partial sum $\sum_{k=0}^{p-1} (42k+37)(-1)^k a(k) \equiv p(21(\frac{p}{7})+16) \pmod{p^2}$
  for every prime $p$ (including $p = 7$).

## Proof structure

- `Challenge.lean`: standalone statements (Mathlib-only imports), matching
  `FormalConjectures/OEIS/179537.lean` with `_hp7 : p ≠ 7` dropped from `conjecture4`
  per PR #8673 review commit `3dd34f60f2f09250586a0cf82a43d2e296ddc23f`.
- `Solution/AlternatingCentralBinomialMod.lean`: supercongruence proofs for `conjecture2` and the $p \ne 7$ case of `conjecture4`.
- `Solution.lean`: handles the $p = 7$ case of `conjecture4` by pure kernel `decide` (no `native_decide`) and exports both theorems with only standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Divergences & Sources

`conjecture4` removes `_hp7 : p ≠ 7` from `main` so it covers all primes including
$p = 7$, as requested and approved in PR #8673 (2026-11-30).
Problem statements from [OEIS A179537](https://oeis.org/A179537).
Independent public Lean 4 entries (`OEIS_A179537_c2.lean`, `OEIS_A179537_c4.lean`)
are listed in `presencis/verified-proof-ledger` (not opened or consulted); no priority is claimed.
A separate public preprint by Riley Sturgill (hexagon:2612.04000v1, December 2026, https://hexagonmath.org/2612.04000v1) was also not opened or consulted.
