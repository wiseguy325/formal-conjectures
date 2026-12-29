# OEIS A208425 Partial-Sum Supercongruences

Formal Lean 4 proof of both parts of Zhi-Wei Sun's conjecture (ii) in OEIS A208425:

- `OeisA208425.conjecture_2`: for every prime `p ≡ 1 (mod 3)`,
  `∑ k < p, a k ≡ C(2(p-1)/3, (p-1)/3) (mod p^2)`.
- `OeisA208425.conjecture_3`: for every prime `p ≡ 2 (mod 3)`,
  `∑ k < p, a k ≡ 2p / C(2(p+1)/3, (p+1)/3) (mod p^2)`.

## Proof structure

- `Challenge.lean`: standalone statement (Mathlib-only imports), matching
  `FormalConjectures/OEIS/208425.lean` verbatim.
- `Solution/CentralBinomialSumMod.lean`: elementary hockey-stick reduction, pairing
  `(p - j)(p + j) ≡ -j^2 (mod p^2)`, polynomial 3-isogeny evaluation over `ZMod p`,
  and direct handling of `p = 2`.
- `Solution.lean`: proves `OeisA208425.conjecture_2` and `OeisA208425.conjecture_3`
  using only `propext`, `Classical.choice`, and `Quot.sound`.

## Context and related independent work

This proof was first posted on 2026-11-29 in `google-deepmind/formal-conjectures` PR #8670.
The sibling theorem `OeisA208425.conjecture_1` is linked separately via
`PALOMAR-2026-12-04-000046`. Separately, Yi Yu posted a Zenodo preprint on 2026-12-04
(`https://zenodo.org/records/24805733`) addressing the `p ≡ 2 (mod 3)` branch
(`conjecture_3`) and prime-power extensions; it was not consulted, and no priority is claimed.
