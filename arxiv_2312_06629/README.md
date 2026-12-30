# arXiv:2312.06629 — Unboundedness of the number of loops of `phi_k`

This package contains a self-contained Lean 4 proof of `loops_unbounded` from
`FormalConjectures/Arxiv/2312.06629/IteratedPrimeMaps.lean`, resolving an
open question posed by Angsuman Das in *A Family of Iterated Maps on Natural
Numbers* (arXiv:2312.06629, *Experimental Mathematics* 33 (2024), no. 4, 776–780).

For `k >= 1`, `phi k x` equals `x + k` when `x` is prime and the largest prime
divisor of `x` otherwise. The theorem proves that for every `m : Nat`, there
exists `k > 0` such that `phi k` has strictly more than `m` distinct periodic
orbits (loops) in `{x : Nat | x >= 2}`.

## Proof overview

1. `Solution/Combinatorics.lean`: Fix the nine odd primes
   `P = {3, 5, 7, 11, 13, 17, 19, 23, 29}` and the box
   `B = {prod p_i^(a_i) : 0 <= a_i < L}` of size `L^9`, whose product set sits
   in a box of size `(2L)^9 = 512 L^9`. Whenever `r >= 29` and `u <= v` in `B`
   make `p = r u + 1` and `q = r v + 1` both prime, setting `k = r^2 u v - 1`
   gives `p + k = r u q` (composite, largest prime factor `q`) and
   `q + k = r v p` (composite, largest prime factor `p`), producing a periodic
   orbit of `phi k` with unique minimum element `p`. Two pigeonhole steps with
   `R = floor(exp(L^4))` reduce `loops_unbounded` to a uniform lower bound
   `c R / L^4` on primes `r s + 1` (`29 <= r <= R`) for each `s in B`.
2. `Solution/LocalLogDeriv.lean`: Local Borel-Caratheodory and Cauchy estimates
   for `f'/f` on a disk, factoring out zeros in the half-disk (no Hadamard
   product or explicit formula).
3. `Solution/LBounds.lean`: Elementary partial-summation bounds on `L(chi, s)`
   and `zeta(s)` for `Re s >= 1/2`, Mobius-inversion bounds on `1/L(chi, s)` and
   `1/zeta(s)` for `Re s = 1 + eta`, a bound on `sum Lambda(n) / n^(1 + eta)`,
   and the 3-4-1 trigonometric inequality.
4. `Solution/ZeroFree.lean`: Because every `d in B` is odd and `P`-smooth, the
   kernel of `(Z/dZ)* -> (Z/rad(d)Z)*` has odd order `d / rad(d)`, so every
   nontrivial quadratic character mod `d` factors through one of finitely many
   characters mod `rad(d) | prod P` with the exact same `L`-function (avoiding
   Siegel zeros via compactness and nonvanishing on `Re s = 1`). Combined with
   3-4-1, this yields a uniform classical zero-free region and an
   `O(log^2(d(|t| + 5)))` bound on `L'/L(chi, s)`.
5. `Solution/SmoothedPNT.lean`: Smooths `Lambda(n)` with `w(x) = (1 - x)^2` on
   `(0, 1]` (Mellin transform `2 / (s(s+1)(s+2))`), shifts the vertical contour
   only for nontrivial `chi` (which are entire, so no residue is needed), and
   bounds the principal character directly from Chebyshev's lower bound on
   `psi`, subtracting primes dividing `d` and higher prime powers.

## Originality and provenance

The `original-proof` designation in `formalization.yaml` covers only the
combinatorial reduction in `Solution/Combinatorics.lean` (the `k = r^2 u v - 1`
loop family over a multiplicative box of nine fixed odd primes and the two-step
pigeonhole argument) and its assembly into a proof of `loops_unbounded`. The
analytic components in `Solution/LocalLogDeriv.lean`, `Solution/LBounds.lean`,
`Solution/ZeroFree.lean`, and `Solution/SmoothedPNT.lean` (local
Borel-Caratheodory and Cauchy estimates, partial-summation and Mobius bounds,
the classical 3-4-1 zero-free region, factoring quadratic characters modulo odd
smooth moduli through the radical, and the smoothed prime number theorem in
arithmetic progressions via Mellin inversion and Chebyshev's bound) are
standard classical analytic number theory.

All Lean 4 code in this package was written from scratch directly on top of
Lean 4 and Mathlib v4.36.0 (Apache-2.0); no code was copied or adapted from any
other Lean library. The sibling statement `every_period_occurs` in
`IteratedPrimeMaps.lean` is not addressed.

## Namespace note

The namespace `Arxiv2312_06629` removes the guillemets and dot from upstream
`Arxiv.«2312.06629»` for `comparator.json` compatibility. The definitions `phi`
and `loops` and the statement of `loops_unbounded` are otherwise verbatim.
