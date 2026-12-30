# MathOverflow 513363 — Disproof at n = 4007

This package contains a self-contained Lean 4 disproof of
`Mathoverflow513363.mathoverflow_513363` from
`FormalConjectures/Mathoverflow/513363.lean` (MathOverflow question 513363,
"When is Conway's nim-multiplication table singular", asked by Philip Weiss).

The upstream statement asserts that the integer nim-multiplication matrix `M n`
is nonsingular for all `1162 <= n <= 65538`, singular for all
`65539 <= n <= 131068`, and nonsingular at `n = 131069`. This package proves
`(M 4007).det = 0`, refuting the first clause and hence the conjunction. It
does not prove that `4007` is the smallest singular index in `[1162, 65538]`,
and it does not address the second or third clauses.

## Proof overview

1. **Conway's Fermat 2-power tower.** A single inductive step lifts the
   quadratic Artin-Schreier extension from `2^(2^k)` to `2^(2^(k+1))` together
   with inverses, square roots, Artin-Schreier preimages, and the mex
   surjectivity property. Strong induction on `a + b` then shows
   `nimMul a b = nm 4 a b` for all `a, b < 65536`.
2. **Four-nibble expansion.** For `i = 256*x + 16*y + z` and
   `j = 256*a + 16*b + c` with nibbles in `Fin 16`, the four 4-bit nibbles of
   `nm 4 i j` are `n3 = x*b + y*a`, `n2 = (x + z)*a + x*c`,
   `n1 = (8*x)*a + (y + z)*b + y*c`, and `n0 = (8*y)*b + z*c` in the
   16-element nimber field `nm 2` (with `+` denoting bitwise XOR).
3. **Explicit 15-term character nullvector.** Using the additive character
   `psi u v = (-1)^(nm 2 u v mod 2)` on `Fin 16`, `vecV a b c` is defined as a
   15-term sum over nonzero `p : Fin 16` with explicit integer coefficients
   `coeff p` (generated in three blocks of five along powers of `5` with ratio
   `-4` from `1044478`, `4196353`, and `-2098172`). All three single-nibble
   marginals of `vecV` vanish, eliminating `n3`, `n2`, and `n0`. For `n1`,
   character orthogonality and scaling invariance collapse each row sum to a
   product of a 4-term linear combination of `coeff` (zero for `x < 15`) and a
   factor supported only on `y in {11, 14, 15}` when `x = 15`. Thus every row
   sum over `0 <= j < 4096` vanishes for `i <= 4007` (in fact for `i <= 4015`).
4. **Support and determinant.** Since `nm 4 i 0 = 0`, `vecV` vanishes on
   `4008 <= j <= 4095`, and `vecV 15 10 7 = 4297065472` is nonzero (at
   `j = 4007`, twice in magnitude the primitive integer nullvector of support
   size `1407`), restricting to `1 <= j <= 4007` gives a nonzero integer vector
   `v` with `M 4007 *v v = 0`. Multiplying by the adjugate matrix gives
   `(M 4007).det = 0`.

## Provenance

Conway's Fermat 2-power description of nim-multiplication is classical. The
counterexample at `n = 4007`, its 15-term character representation, and all
Lean 4 proof code in this package were produced from scratch directly on top of
Lean 4 and Mathlib v4.36.0 (Apache-2.0). The definitions `nimMul` and `M` are
copied verbatim from `FormalConjectures/Mathoverflow/513363.lean` (Apache-2.0).
