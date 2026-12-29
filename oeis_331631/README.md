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
