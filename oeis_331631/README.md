# OEIS A331631 Permutation Proof

Formal Lean 4 proof that the OEIS A331631 greedy tripling-digits block sequence is well-defined
and forms a permutation of the positive integers (`OeisA331631.conjecture`).

## Proof structure

- `Challenge.lean`: standalone statement (Mathlib-only imports), matching
  `FormalConjectures/OEIS/331631.lean` verbatim.
- `Solution/Powers.lean`: proves irrationality of `log 3 / log 10` helper and a general
  leading-digit suffix theorem for irrational `log a / log b` via Dirichlet pigeonhole.
- `Solution/GreedyGeometricBlock.lean`: general bijection theorem for greedy least-missing
  geometric-block sequences (`Nat.exists_greedyGeometricBlock_perm`).
- `Solution.lean`: proves `OeisA331631.conjecture` using only `propext`, `Classical.choice`,
  and `Quot.sound`.

## Prior work

This proof was first posted on 2026-11-29 in google-deepmind/formal-conjectures PR #8625.
An earlier open GitHub issue (google-deepmind/formal-conjectures issue #7826, posted
2026-11-06 by GitHub user JENW1N) reports an elementary proof manuscript for the OEIS
A331631 permutation conjecture. That issue was not consulted, and no priority is claimed.
