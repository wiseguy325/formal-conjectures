# Balister–Győri–Schelp Conjecture

Kernel-verified Lean 4 proof of `Arxiv2607_08630.balister_gyori_schelp_conjecture`
(sufficiency direction): for $s \ge 2$, every zero-sum list of $2^{s-1}$ nonzero
vectors in $\mathbb{F}_2^s$ is the prescribed-difference profile of a perfect
matching of $\mathbb{F}_2^s$.

## Proof structure

- `Challenge.lean`: standalone statement (Mathlib-only imports), matching
  `FormalConjectures/Arxiv/2607.08630/BalisterGyoriSchelp.lean` verbatim (namespace
  `Arxiv.«2607.08630»` renamed to `Arxiv2607_08630`, and `𝔽`, `𝔽₂` inlined from
  `FormalConjecturesForMathlib/Data/ZMod/Fp.lean`).
- `Solution/EvenFlag.lean`: even-flag change of coordinates on `(ZMod 2)^s`.
- `Solution/SubsetAlg.lean`: nilpotent subset algebra, `sexp`, and Jacobi determinant identity.
- `Solution/Pfaffian.lean`: Pfaffian definition and skew-symmetric matrix identities.
- `Solution/Pauli.lean`: symplectic Pauli operators and sign calculus.
- `Solution/TreeParity.lean`: 2-adic valuation and odd tree-count parity arguments
  (uses `set_option maxHeartbeats 1200000` at line 1581).
- `Solution/Main.lean`: combines the above to extract the indexed matching.
- `Solution.lean`: exports `Arxiv2607_08630.balister_gyori_schelp_conjecture` with only
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Divergences & Sources

Namespace `Arxiv.«2607.08630»` renamed to `Arxiv2607_08630` for comparator compatibility.
Formalizes Theorem 1.1 (sufficiency direction, sections 2–5) of Aryeh Lev Zabokritskiy
(Yohananov), *A Proof of the Balister–Győri–Schelp Conjecture on Perfect Matchings with
Prescribed Differences* (arXiv:2611.32557). Conjecture statement from arXiv:2607.08630.
