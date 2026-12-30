# MathOverflow 519616 — Zero density of predecessor divisor sums

This package contains a self-contained elementary Lean 4 proof resolving both
open statements in `FormalConjectures/Mathoverflow/519616.lean` (MathOverflow
question 519616, asked by G. Melfi).

Let `S` be the set of positive integers `n` such that `n - 1` is a sum of
distinct positive divisors of `n`. The package proves:

- `Mathoverflow519616.mathoverflow_519616.variants.zero_density`: `S.HasDensity 0` (Yes).
- `Mathoverflow519616.mathoverflow_519616`: `¬ 0 < S.lowerDensity` (No).

Specifically, `S.partialDensity Set.univ N <= 125 / log (log N)` for every
`N >= 2` with `log (log N) >= 2000`.

## Proof overview

Fix `N >= 2` with `L = log N` and `u = log L >= 2000`. Set `y = exp (L / u)`,
`Y = floor y`, `K = floor (L / (2 * u))`, `W = floor ((13 / 10) * u)`, and
`E = floor ((1 / 20) * u)`.

1. **Elementary Mertens bounds:** From `prod_{p <= M} p^(floor(M/p)) | M! <= M^M`
   and `primorial_le_four_pow`, `sum_{p <= M} (log p) / p <= log M + 2` for
   `M >= 1`. A discrete summation-by-parts induction using
   `1 - a / b <= log b - log a` gives `sum_{p <= M} 1 / p <= log (log M) + 8`
   for `M >= 2`.
2. **Smooth integers (`B1`):** For integers in `[1, N]` with all prime factors
   `<= Y`, Rankin's trick with `sigma = 1 - u * log u / L` and a finite Euler
   product (plus convexity of `exp` and a telescoping bound for
   `sum 1 / (k * sqrt k) <= 2`) gives `|B1| <= 2 * N / u`.
3. **Large prime squares (`B2`):** Integers divisible by `p^2` for some prime
   `p > Y` number at most `N * sum_{k > Y} 1 / (k * (k - 1)) <= N / Y <= 2 * N / u`.
4. **Many prime factors (`B3a`, `B3b`):** With `H = sum_{p <= N} 1 / p <= 1.1 * u`,
   Turan's second-moment bound `sum_{n <= N} (omega(n) - H)^2 <= 3 * N * H`
   gives `|B3a| <= 100 * N / u` for `omega(n) > W`. Bounding
   `sum_{n <= N} (Omega(n) - omega(n)) <= N` gives `|B3b| <= 20 * N / u` for
   `Omega(n) - omega(n) > E`. Every remaining `n` has `Omega(n) <= 1.35 * u`,
   so `tau(n) <= 2^(Omega(n)) <= exp(0.95 * u) <= L / (2 * u)`, hence `tau(n) <= K`.
5. **Modular subset-sum count (`B4`):** Any remaining `n` in `S` has a prime
   factor `p > Y` with `n = m * p`, `1 <= m <= floor(N / (Y + 1)) < N`, and
   `tau(m) <= tau(n) <= K`. Splitting a witnessing subset of `n.divisors` by
   divisibility by `p` yields a subset `s` of `m.divisors` such that `p`
   divides `A = 1 + sum_{d in s} d`, where `1 <= A <= 1 + m^2 <= N^2`. Since
   `y^|Q| <= A <= N^2`, at most `floor(2 * u)` primes `p > Y` divide `A`.
   Summing over `m` and the at most `2^K <= exp(L / (2 * u))` subsets `s` gives
   `|B4| <= N * (2 * u) / exp(L / (2 * u)) <= N / u`.
6. **Conclusion:** Adding the five bounds gives `|S cap [0, N)| / N <= 125 / u`,
   which tends to `0` as `N -> infinity`. Thus `S.HasDensity 0`, and
   `Tendsto.liminf_eq` gives `S.lowerDensity = 0`, hence `¬ 0 < S.lowerDensity`.

## Provenance

All proof code in this package was written from scratch directly on top of
Lean 4 and Mathlib v4.36.0 (Apache-2.0). The three definitions
`Set.partialDensity`, `Set.lowerDensity`, and `Set.HasDensity` are copied
verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean` (Apache-2.0).
