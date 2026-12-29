# Disproof of Uniqueness of Minimum-Surface Integral Boxes

This package disproves Rotgé and Tenenbaum's open question (`arXiv:2602.02349`, Introduction,
question after equation (1.1)) asking whether the sorted edge tuple of a minimum-surface positive
integral box of volume $n \ge 1$ and dimension $k \ge 2$ is always unique.

## Result

For $k = 3$ and the squarefree 9-prime volume
$$n = 443 \cdot 631 \cdot 1103 \cdot 1601 \cdot 2309 \cdot 2707 \cdot 3499 \cdot 5171 \cdot 6299
= 351643186705871067273690732127,$$
the two distinct sorted boxes $(6178894597, 7534038409, 7553767099)$ and
$(6363445069, 6894260689, 8015344747)$ both achieve the global minimum half-surface area
$150136331390474545767$.

## Proof structure

- `Challenge.lean`: standalone statement (Mathlib-only imports), negated from upstream
  `FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean` (`Arxiv2602_02349.minimum_surface_box_unique`).
- `Solution/IntegralBox.lean`: lower bound lemma ruling out any bucket of size $\le 2$ by
  inequality and checking all remaining $3+3+3$ partitions via kernel-verified recursion
  (`checkThreeWayBound_sound` and `halfSurface_ge_of_nine_primes`).
- `Solution.lean`: instantiates the 9-prime counterexample and derives a contradiction with
  uniqueness using only `propext`, `Classical.choice`, and `Quot.sound`.

## Divergence from upstream Formal Conjectures

The namespace is spelled `Arxiv2602_02349` instead of `Arxiv.«2602.02349»` to avoid escaped
guillemets in Palomar's exported declaration name, and the theorem states the negation of the
upstream open question.

## Related independent work

This counterexample and Lean proof were first posted on 2026-11-29 in
`google-deepmind/formal-conjectures` PR #8687. Concurrent and later independent
work includes Robert Smith's $k = 3$ counterexample (2026-11-29), Yi Yu's
all-dimensions ($k \ge 3$) preprint (2026-12-06,
[doi:10.5281/zenodo.24889582](https://doi.org/10.5281/zenodo.24889582)), and the
separate all-dimensions Palomar entry `PALOMAR-2026-12-25-000241`; no priority
is claimed.
