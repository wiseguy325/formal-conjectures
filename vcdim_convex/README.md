# Uniform Additive VC_n Dimension Bound for Convex Sets in R^{n+1}

Formal Lean 4 proof of both open bounds in `FormalConjectures/Other/VCDimConvex.lean`:

- `VCDimConvex.hasAddVCNDimAtMost_n_two_of_convex_rn_add_one`: every convex set in
  `EuclideanSpace ℝ (Fin (n + 1))` (`n ≠ 0`) has additive `VC_n` dimension at most `3`
  (the upstream declaration name retains `_two_` while stating the bound `3`; internally
  `Solution/VCDimConvex.lean` proves the sharper bound `2` for `n ≥ 2` and `3` for `n = 1`).
- `VCDimConvex.exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one`:
  exponential bound `c ^ n` for all `n ≥ 1` with `c = 3`.

## Proof structure

- `Challenge.lean`: standalone definition (`HasAddVCNDimAtMost`) and statements
  (Mathlib-only imports), matching `FormalConjectures/Other/VCDimConvex.lean` verbatim.
- `Solution/SetFamilyVCDim.lean`, `Solution/AdditiveVCDim.lean`: vendored minimal
  `VCDim` definitions from `FormalConjecturesForMathlib`.
- `Solution/VCDimConvex.lean`: perturbation into general position, `3^(n-2)` odd-parity
  chamber count, bipartite parity handshaking, primal convex combination, planar VC bound
  for `n = 1`, and `c = 3` exponential corollary.
- `Solution.lean`: proves both theorems using only `propext`, `Classical.choice`, and `Quot.sound`.

## Context and related independent work

This proof was first posted on 2026-11-29 in `google-deepmind/formal-conjectures` PR #8685.
Sibling theorems in `VCDimConvex.lean` are linked to `PALOMAR-2026-11-27-000053` (`n = 2`
in `R^3`) and `PALOMAR-2026-11-29-000134` (three `R^2`, `R^3`, and `R^{n+2}` theorems).
Separately, Sai Smaran S B posted *Exact Additive VC_2-Dimension in R^3 and a
Single-Exponential VC_n Bound for Convex Sets in R^{n+1}* (`https://hexagonmath.org/2612.00229v1`,
2026-12-02), and the public repository `https://github.com/lefttosolve2/open-math-agents`
also contains a Lean file for `VCDimConvex.hasAddVCNDimAtMost_n_two_of_convex_rn_add_one`.
None of those external works were consulted, and no priority is claimed.
