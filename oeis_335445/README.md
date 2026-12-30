# OEIS A335445: Proof of Howroyd's Rook Escape Conjecture

This package contains a self-contained Lean 4 proof of `OeisA335445.rook_escape`
from `FormalConjectures/OEIS/335445.lean` (commit
`53841f2d323f80ce0df7791e2462271084acc89e`, added in PR #11786).

## Theorem

Let $a(n)$ be the maximum number of rooks on an $n \times n$ board such that
each rook can individually reach a boundary square by moving orthogonally
through empty squares (rooks on the boundary can leave immediately). Then:

- $a(3k) = 2k(3k + 1)$ for all $k \ge 1$,
- $a(3k + 1) = 6k^2 + 6k + 1$ for all $k \ge 0$,
- $a(3k + 2) = (2k + 1)(3k + 4)$ for all $k \ge 0$.

These formulas match the lower bounds and conjectured equalities of Andrew
Howroyd (November 29, 2026) on [OEIS A335445](https://oeis.org/A335445)
(sequence originally submitted by Nicholas Tran, July 2020).

## Proof Overview

1. **Explicit valid layouts (upper bound on the minimum number of holes).**
   - $n = 3k + 2$: empty rows $3t + 2$ ($0 \le t < k$) across columns $0, \dots, 3k$ ($3k^2 + k$ holes).
   - $n = 3k + 1$: empty set for $k = 0$; for $k \ge 1$, empty rows $3t + 2$ ($0 \le t < k$) across columns $0, \dots, 3k - 1$ ($3k^2$ holes).
   - $n = 3k$ ($k \ge 1$): empty rows $3t + 2$ ($0 \le t < k - 1$) across columns $0, \dots, 3k - 2$, plus $(3k - 2, 3s + 2)$ and $(3k - 1, 3s + 2)$ for $0 \le s < k - 1$, plus $(3k - 2, 3k - 2)$ ($3k^2 - 2k$ holes).

2. **Shortest-path-forest Euler bound.** For $n = M + 2$ ($M \ge 2$), let $H$ be
   the set of interior holes that can exit, with $e$ adjacent pairs in $H$,
   $f_4$ full $2 \times 2$ squares in $H$, and $u$ interior cells outside $H$
   with no neighbor in $H$. Choosing a shortest-exit parent for each cell of $H$
   splits $H$ into $r$ boundary-adjacent roots and a forest $T$ of $|H| - r$
   edges in $H$. Each boundary cell touches at most one interior cell, so
   $|\mathrm{holes} \setminus H| \ge r + u$. The mod-2 boundary map from
   subsets of the $2 \times 2$ squares to subsets of $E \setminus T$ is
   injective (a nonempty boundary inside $T$ would have a vertex of maximum
   exit distance incident to at most one edge of $T$, contradicting even
   degree), so $2^{f_4} \le 2^{e - |T|}$ and hence
   $|\mathrm{holes}| \ge 2|H| - e + f_4 + u$.

3. **Exact $3 \times 3$ divergence calibration.** Setting
   $w = 3(2|H| - e + f_4 + u) - M^2$, two one-dimensional telescoping
   identities rewrite $32w$ as a sum of local $3 \times 3$ window costs over the
   $M \times M$ interior. For each residue class $M \bmod 3$, an explicit
   integer flux table on $2 \times 3$ edge patches (values in $[-32, 32]$,
   shifted by $+32$ to natural numbers in $[0, 64]$) satisfies
   $F_y(i+1, j) - F_y(i, j) + F_x(i, j+1) - F_x(i, j) \le \mathrm{cost}_{32}(i, j)$
   on every $3 \times 3$ window (checked in-kernel by `decide +kernel` and `rfl`, using a
   diagonal-split flux for $M \equiv 0 \pmod 3$). Telescoping gives $w \ge M$
   for $M \equiv 0 \pmod 3$ and $w \ge 2M$ for $M \equiv 1, 2 \pmod 3$ (which
   forces $w \ge 2M + 1$ when $M \equiv 2 \pmod 3$ by divisibility by $3$).

The cases $n = 1, 2, 3$ are handled directly. The proof uses only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry` and no
`native_decide`.

## Build

Requires `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```sh
lake --wfail build
```
