# MathOverflow 352937 — Lean 4 Disproof

This package disproves `Mathoverflow352937.exists_equivariant_flow` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Mathoverflow/352937.lean`,
commit `6c60b83ad70fb3ea33b780d8b3d765836aec8910`, added in PR #9712), answering
[MathOverflow 352937](https://mathoverflow.net/questions/352937) (asked by Bedovlat)
in the negative as formalized there.

## Statement

Let `G` be a Lie group acting smoothly on a connected, finite-dimensional, Hausdorff,
second-countable smooth manifold `M` without boundary, and let `f : M -> R` be smooth
and `G`-invariant. Suppose that for any two nonempty open intervals `I, J` in `R`, the
slabs `f^(-1)(I)` and `f^(-1)(J)` are `G`-equivariantly diffeomorphic over a smooth
diffeomorphism `I -> J`. The theorem proves it is false that `f` must always admit a
smooth `G`-equivariant flow `Fl : R x M -> M` satisfying `f(Fl(t, x)) = f(x) + t`.

## Proof overview

1. **Counterexample (`punctOpen`).** Fix an enumeration `q : N -> Q` and remove the
   closed discrete set `{(q_n, n) : n in N}` from `R^2`. The complement `M` is a
   connected open submanifold of `R^2` (every point connects via a vertical
   segment and two axis-parallel lines to `(sqrt 2, 0)`). Take the trivial 0-dimensional Lie group
   `G = PUnit` acting trivially and `f(x, y) = x`.
2. **Interval to `R` (`exists_diffeo_interval_univ`).** Every nonempty open interval
   `I` admits an explicit smooth diffeomorphism `h : I -> R` (identity, shifted `log`,
   or logit `log(x - a) - log(b - x)` with sigmoid inverse). Thus `h(I cap Q)` is
   countable and dense in `R`.
3. **Smooth back-and-forth (`exists_smooth_diffeo_dense`).** Any two countable dense
   subsets of `R` are related by a smooth diffeomorphism `phi : R -> R`, built as
   `x + sum_k u_k(x)` from compactly supported bump functions avoiding previously
   matched points, with `||D^j u_k|| <= 2^(-(k+2))` for all `j <= k + 1`. Then
   `|phi(x) - x| <= 1/2` and `phi'(x) >= 1/2`, so `phi` is a smooth bijection with
   smooth inverse by the inverse function theorem. (This is a smooth counterpart of
   the classical 1925 theorem of Philip Franklin on analytic transformations of
   countable dense sets, *Trans. Amer. Math. Soc.* 27 (1925), no. 1, 91-100.)
4. **Vertical height alignment (`exists_global_vertical_diffeo`).** After applying
   `(phi o h, id)`, the missing points are `(q_m, sigma(m))` for an injective
   `sigma : N -> N`. Because `min(sigma(m), m) -> +infty`, one can choose closed
   rectangles `R_m = [q_m - eps_m, q_m + eps_m] x [min(sigma(m), m) - 1, max(sigma(m), m) + 1]`
   that are pairwise disjoint and locally finite. On each `R_m`, iterating a small
   vertical bump shift `(x, y) -> (x, y + s * chi(x) * beta(y))` produces a smooth
   fiber-preserving diffeomorphism equal to the identity outside `R_m` and sending
   `(q_m, sigma(m))` to `(q_m, m)`. Gluing across the disjoint locally finite
   rectangles yields a smooth diffeomorphism of `R^2` sending `f^(-1)(I)` onto `M`
   over `phi o h`. Composing gives `SlabIso f I J` for all open intervals `I, J`.
5. **No flow.** If `Fl` existed, `y -> (Fl(-sqrt 2, (sqrt 2, y))).2` would be a
   continuous map `R -> R` avoiding `n_0 = q^(-1)(0)` while taking the values
   `n_0 - 1` and `n_0 + 1`, contradicting the intermediate value theorem.

## Scope, axioms, and license

- Only the negation of the formalized statement is proved. The counterexample uses
  `G = {1}` and a non-proper smooth surjective submersion whose rational fibers miss
  one point while irrational fibers are all of `R`; stronger variants requiring `f`
  to be proper or all fibers to be isomorphic are not addressed.
- Permitted axioms: `propext`, `Classical.choice`, and `Quot.sound` only (no `sorry`,
  no `native_decide`, no custom axioms).
- Toolchain: Lean `v4.36.0` and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Files: `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`,
  `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE` (Apache-2.0).
- Author and maintainer: Chris Wiseman. Proof and formalization were produced with
  AI assistance (Gemini), as recorded in `formalization.yaml`; self-assessed, with no
  external peer review prior to submission.
