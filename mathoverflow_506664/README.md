# MathOverflow 506664 — Lean 4 Proof

This package proves `Mathoverflow506664.mathoverflow_506664` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Mathoverflow/506664.lean`,
commit `d8846cee7bed206cd3fb2a96431a7dbe0c897c8c`), answering
[MathOverflow 506664](https://mathoverflow.net/questions/506664) (*Rational solutions to
some inequalities*, asked by user109015 in January 2026) in the affirmative.

## Statement

Let `a = sum_{i=1}^k a_i / 3^i` and `c = sum_{i=1}^k c_i / 3^i` with `k >= 5`,
`a_i, c_i in {0, 2}`, `(a_1, a_2, a_3) = (2, 0, 0)`, `(c_1, c_2, c_3) = (2, 0, 2)`,
`a in [18/27, 19/27]`, `c in [20/27, 21/27]`, and `L = 3^(-k)`. The theorem states that
there are infinitely many triples `(a, c, L)` satisfying both

- `a^2 + (c + 2L/3)^2 < 1 < (a + L/3)^2 + (c + L)^2`, and
- `(a + 2L/3)^2 + c^2 < 1 < (c + L/3)^2 + (a + L)^2`.

Geometrically, the unit circle strictly crosses both the `(0, 2)` and `(2, 0)`
level-`(k + 1)` middle-third Cantor subsquares of `[a, a + L] x [c, c + L]`.

## Proof overview

1. **Base box and invariant (`Good`, `good_base`).** Fix the level-17 Cantor square
   `A_0 = 86605274` (`20000222000002202` in base 3) and `C_0 = 95795136`
   (`20200020220020000` in base 3), with `P_0 = 3^17 = 129140163`. For any nested
   level-`k` Cantor subsquare `(A, C)` (`k >= 17`), track the rescaled residual
   `d = 3^k (1 - a^2 - c^2)` in the single closed interval `[201/200, 364/200] = [1.005, 1.82]`.
   At `k = 17`, `d_0 = (P_0^2 - A_0^2 - C_0^2) / P_0` is approximately `1.03602933`,
   inside `[201/200, 364/200]`.
2. **Uniform return step (`cert`, `checkCover_sound`, `good_step`).** Appending `m >= 1`
   ternary digits in `{0, 2}` encoded as integers `0 <= u, v < 3^m` gives
   `A' = A * 3^m + u`, `C' = C * 3^m + v`, and the exact integer identity
   `R' = 3^(2m) R - u (2 A * 3^m + u) - v (2 C * 3^m + v)` for `R = 3^(2k) - A^2 - C^2`.
   Because `2 A_0 / P_0 <= (2 A * 3^m + u) / 3^(k+m) <= 2 (A_0 + 1) / P_0` (and likewise
   for `C, v`), each triple `(m, u, v)` yields a conservative rational preimage interval
   guaranteed to send `d` back into `[201/200, 364/200]` uniformly over all descendants of
   `(A_0, C_0)`. A 118-word certificate (`1 <= m <= 14`) covers `[201/200, 364/200]` with
   strict overlap past `364/200`, checked by pure natural-number kernel reduction (`rfl`).
3. **Membership and infinitude (`good_mem_solutions`, `mathoverflow_506664`).** Because
   `670/1000 <= a`, `a + L <= 671/1000`, `741/1000 <= c`, and `c + L <= 742/1000` (so
   `4/3 * (c + L) < 201/200` and `364/200 < 2 a + 2/3 * c`), every `Good` triple yields a
   member of `solutions`. Iterating
   `good_step` produces a sequence with strictly increasing `k`, hence strictly distinct
   third coordinates `L = 1 / 3^k`.

## Scope, axioms, and license

- Only `solutions.Infinite` is proved; the proposer's motivating remark concerning
  uncountably many transcendental middle-third Cantor-set points on the unit circle is
  not formalized (and a single nested chain of branching squares is all that is used here).
- Related background: Jiang, Kong, Li, and Wang (arXiv:2507.16510, July 2025, not
  consulted) study intersections of the unit circle with `K_lambda x K_lambda`, reporting
  non-trivial intersection for `lambda in [0.330384, 1/2)` and continuum cardinality for
  `lambda in [0.407493, 1/2)`.
- Permitted axioms: `propext`, `Classical.choice`, and `Quot.sound` only (no `sorry`,
  no `native_decide`, no custom axioms).
- Toolchain: Lean `v4.36.0` and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Files: `Challenge.lean` (Mathlib-only statement), `Solution.lean` (self-contained proof),
  `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`,
  `lean-toolchain`, `LICENSE` (Apache-2.0).
- Author and maintainer: Chris Wiseman. Proof and formalization were produced with
  AI assistance (Gemini) and a deterministic Python search script, as recorded in
  `formalization.yaml`; self-assessed, with no external peer review prior to submission.
