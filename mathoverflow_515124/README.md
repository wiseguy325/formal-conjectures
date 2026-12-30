# MathOverflow 515124 — Disproof of three Alaoglu–Erdős highly abundant variants

This package contains a self-contained Lean 4 disproof of all four open
statements in `FormalConjectures/Mathoverflow/515124.lean` (MathOverflow
question 515124, asked by José Damián Espinosa).

The three constructions `Phi 0 n`, `Phi 1 n`, and `Phi 2 n` (denoted
`Phi_1(n)`, `Phi_2(n)`, and `Phi_3(n)` in the question) all fail to be highly
abundant for explicit positive integers `n`:

- `Phi 0 264047` (`variants.first`, 8 primes adjusted):
  `2: 18 -> 17`, `3: 11 -> 10`, `7: 6 -> 5`, `41: 2 -> 3`,
  `25703: 1 -> 0`, `25771: 1 -> 0`, `25999: 0 -> 1`, `26099: 0 -> 1`.
  Multiplying `N` by `27820463941 / 27820464546 < 1` strictly increases
  `sigma(N)` (by a relative factor of about `2.47e-7`).
- `Phi 1 880918` (`variants.second`, 11 primes adjusted):
  `2: 18 -> 19`, `3: 11 -> 12`, `5: 7 -> 8`, `23: 3 -> 4`, `59: 2 -> 3`,
  `383: 1 -> 2`, `389: 1 -> 2`, `78017: 1 -> 0`, `78101: 1 -> 0`,
  `78137: 1 -> 0`, `78497: 0 -> 1`.
  Multiplying `N` by `476104774662690 / 476104815109229 < 1` strictly
  increases `sigma(N)` (by a relative factor of about `8.65e-8`).
- `Phi 2 4614928` (`variants.third`, 11 primes adjusted):
  `2: 21 -> 22`, `5: 8 -> 9`, `11: 5 -> 6`, `17: 4 -> 5`, `101: 2 -> 3`,
  `827: 1 -> 2`, `829: 1 -> 2`, `360193: 1 -> 0`, `360287: 1 -> 0`,
  `360293: 1 -> 0`, `361091: 0 -> 1`.
  Multiplying `N` by `46756251328380110 / 46756251387389563 < 1` strictly
  increases `sigma(N)` (by a relative factor of about `2.03e-8`).
- `mathoverflow_515124` follows directly from the `i = 0` counterexample.

## Proof overview

None of the huge integers `N = Phi i n` is ever expanded. Given a finite list
of distinct primes `p <= n` with verified exponents `e_p` and replacement
exponents `e'_p`, assuming `(N : Q) = Phi i n` factors `N = prod_old * A` with
`A > 0` coprime to the listed primes (any negative-exponent factor divides a
coprime product and is therefore `1`). Setting `m = prod_new * A`, the
inequality `prod_new < prod_old` gives `0 < m < N`, and multiplicativity of
`ArithmeticFunction.sigma 1` reduces `sigma(N) <= sigma(m)` to an exact
integer comparison on the listed prime powers.

Each of the 30 exponents `floor(log_p(arg i n p)) - 1 = e_p` (across 26
distinct primes, all at most `361091`) is certified using `Real.log_two_gt_d9`,
`Real.log_two_lt_d9`, `Real.exp_bound` (orders 4 and 8),
`Real.sum_le_exp_of_nonneg`, and exact rational arithmetic.

## Provenance

All proof code and counterexample witnesses in this package were produced from
scratch directly on top of Lean 4 and Mathlib v4.36.0 (Apache-2.0). The
definitions `arg`, `Phi`, and `IsHighlyAbundant` are copied verbatim from
`FormalConjectures/Mathoverflow/515124.lean` (Apache-2.0).
