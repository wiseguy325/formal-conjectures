/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Oeis179524Split.LucasBridge
public import Mathlib.Algebra.CharP.Frobenius

/-!
# Mod-$p$ CM Eigendifferential Vanishing and Master Mod-$p^2$ Reduction

For every prime $p \neq 2, 5$ with $\left(\frac{-5}{p}\right) = +1$ (equivalently
$p \equiv 1, 3, 7, 9 \pmod{20}$), this file proves that on the Legendre-type quartic
$Y^2 = Q(z) = 1 - 2z^2 + A z^4$ over $\mathbb{F}_p[\sqrt{5}]$ ($A = (2+\sqrt{5})/4$),
the second-kind CM eigendifferential $\eta_0 = (z^2 + \alpha) Q^h dz$ with
$\alpha = 2 - \frac{6}{5}\sqrt{5}$ has vanishing Cartier image:
$$M_2 + \alpha M_0 = 0 \quad \text{in } \mathbb{F}_p[\sqrt{5}],$$
where $M_0 = [z^{p-1}] Q^h = T_h(A)$ and $M_2 = [z^{p-3}] Q^h$.

Combining this with the elementary identity $M_0 - M_2 = 4(1 - X) T_h'(X)$ and the
mod-$p$ reduction of `LucasBridge.cPoly_mul_comp_one_sub` yields
$$5\bigl(C_h(-1/4) + 4 \cdot (-1/4) C_h'(-1/4)\bigr) \equiv 2 C_h(-1/4) \pmod p.$$
Consequently, the factor $C_h(-1/4) + 4 u_0 C_h'(-1/4)$ in Universal Identity #2 is a unit
in $\mathbb{Z}/p^2\mathbb{Z}$ whenever $C_h(-1/4) \not\equiv 0 \pmod p$, giving the unified
**Master Reduction Theorem** (`master_reduction_of_Ch_CN`) for both split-prime conjectures.
-/

@[expose] public section

namespace Oeis179524Split

open Polynomial Finset

/-! ### Part 1: The quadratic ring $R[\sqrt{5}]$ -/

/-- Elements of the quadratic extension $R[\sqrt{5}]$ represented as pairs `(re, im)` with
$\sqrt{5}^2 = 5$. -/
@[ext]
structure Quad5 (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

namespace Quad5

section Ring

variable {R : Type*} [CommRing R]

instance : Zero (Quad5 R) := ⟨⟨0, 0⟩⟩
instance : One (Quad5 R) := ⟨⟨1, 0⟩⟩
instance : Add (Quad5 R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (Quad5 R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (Quad5 R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (Quad5 R) :=
  ⟨fun a b => ⟨a.re * b.re + 5 * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (Quad5 R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Quad5 R) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : Quad5 R).re = 0 := rfl
@[simp] lemma zero_im : (0 : Quad5 R).im = 0 := rfl
@[simp] lemma one_re : (1 : Quad5 R).re = 1 := rfl
@[simp] lemma one_im : (1 : Quad5 R).im = 0 := rfl
@[simp] lemma add_re (a b : Quad5 R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : Quad5 R) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : Quad5 R) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : Quad5 R) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : Quad5 R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : Quad5 R) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : Quad5 R) : (a * b).re = a.re * b.re + 5 * a.im * b.im := rfl
@[simp] lemma mul_im (a b : Quad5 R) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : Quad5 R).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Quad5 R).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : Quad5 R).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : Quad5 R).im = 0 := rfl

instance : CommRing (Quad5 R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : Quad5 R).re = OfNat.ofNat n := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : Quad5 R).im = 0 := rfl

/-- Canonical ring homomorphism $R \to R[\sqrt{5}]$. -/
def toQuad (R : Type*) [CommRing R] : R →+* Quad5 R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma toQuad_re (r : R) : (toQuad R r).re = r := rfl
@[simp] lemma toQuad_im (r : R) : (toQuad R r).im = 0 := rfl

/-- Galois conjugation $\sqrt{5} \mapsto -\sqrt{5}$ on $R[\sqrt{5}]$. -/
def conj (R : Type*) [CommRing R] : Quad5 R →+* Quad5 R where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp; ring

@[simp] lemma conj_re (z : Quad5 R) : (conj R z).re = z.re := rfl
@[simp] lemma conj_im (z : Quad5 R) : (conj R z).im = -z.im := rfl
@[simp] lemma conj_toQuad (r : R) : conj R (toQuad R r) = toQuad R r := by ext <;> simp

end Ring

lemma charP_quad5 (p : ℕ) : CharP (Quad5 (ZMod p)) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : (n : ZMod p) = 0 := by
      have := congrArg Quad5.re hn
      simpa using this
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    ext
    · simp [(ZMod.natCast_eq_zero_iff n p).mpr hdvd]
    · simp

end Quad5

/-! ### Part 2: Polynomial congruence modulo $X^m$ and inversion -/

private def ModX (m : ℕ) {R : Type*} [CommRing R] (P Q : Polynomial R) : Prop :=
  ∀ k < m, P.coeff k = Q.coeff k

private lemma modX_refl {R : Type*} [CommRing R] (m : ℕ) (P : Polynomial R) : ModX m P P :=
  fun _ _ => rfl

private lemma modX_symm {R : Type*} [CommRing R] {m : ℕ} {P Q : Polynomial R}
    (h : ModX m P Q) : ModX m Q P :=
  fun k hk => (h k hk).symm

private lemma modX_trans {R : Type*} [CommRing R] {m : ℕ} {P Q S : Polynomial R}
    (h1 : ModX m P Q) (h2 : ModX m Q S) : ModX m P S :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma modX_mono {R : Type*} [CommRing R] {m n : ℕ} (hmn : m ≤ n) {P Q : Polynomial R}
    (h : ModX n P Q) : ModX m P Q :=
  fun k hk => h k (lt_of_lt_of_le hk hmn)

private lemma modX_add {R : Type*} [CommRing R] {m : ℕ} {P1 P2 Q1 Q2 : Polynomial R}
    (h1 : ModX m P1 Q1) (h2 : ModX m P2 Q2) : ModX m (P1 + P2) (Q1 + Q2) := by
  intro k hk
  rw [coeff_add, coeff_add, h1 k hk, h2 k hk]

private lemma modX_sub {R : Type*} [CommRing R] {m : ℕ} {P1 P2 Q1 Q2 : Polynomial R}
    (h1 : ModX m P1 Q1) (h2 : ModX m P2 Q2) : ModX m (P1 - P2) (Q1 - Q2) := by
  intro k hk
  rw [coeff_sub, coeff_sub, h1 k hk, h2 k hk]

private lemma modX_mul {R : Type*} [CommRing R] {m : ℕ} {P1 P2 Q1 Q2 : Polynomial R}
    (h1 : ModX m P1 Q1) (h2 : ModX m P2 Q2) : ModX m (P1 * P2) (Q1 * Q2) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma modX_pow {R : Type*} [CommRing R] {m : ℕ} {P Q : Polynomial R}
    (h : ModX m P Q) (n : ℕ) : ModX m (P ^ n) (Q ^ n) := by
  induction n with
  | zero => exact modX_refl m 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact modX_mul ih h

private lemma modX_derivative {R : Type*} [CommRing R] {m : ℕ} {P Q : Polynomial R}
    (h : ModX (m + 1) P Q) : ModX m (derivative P) (derivative Q) := by
  intro k hk
  rw [coeff_derivative, coeff_derivative, h (k + 1) (by omega)]

private noncomputable def polyInvCoeff {R : Type*} [CommRing R] (D : Polynomial R) : ℕ → R
  | 0 => 1
  | k + 1 => - ∑ j ∈ (Finset.range (k + 1)).attach, D.coeff (k + 1 - j.1) * polyInvCoeff D j.1
decreasing_by
  exact Finset.mem_range.mp j.2

private lemma polyInvCoeff_zero {R : Type*} [CommRing R] (D : Polynomial R) :
    polyInvCoeff D 0 = 1 := by simp [polyInvCoeff]

private lemma polyInvCoeff_succ {R : Type*} [CommRing R] (D : Polynomial R) (k : ℕ) :
    polyInvCoeff D (k + 1) = - ∑ j ∈ Finset.range (k + 1), D.coeff (k + 1 - j) * polyInvCoeff D j := by
  rw [polyInvCoeff]
  congr 1
  exact Finset.sum_attach (Finset.range (k + 1)) (fun j => D.coeff (k + 1 - j) * polyInvCoeff D j)

private noncomputable def polyInvMod {R : Type*} [CommRing R] (D : Polynomial R) (m : ℕ) :
    Polynomial R :=
  ∑ j ∈ Finset.range m, C (polyInvCoeff D j) * X ^ j

private lemma coeff_polyInvMod {R : Type*} [CommRing R] (D : Polynomial R) (m k : ℕ) :
    (polyInvMod D m).coeff k = if k < m then polyInvCoeff D k else 0 := by
  unfold polyInvMod
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range m,
      (C (polyInvCoeff D j) * X ^ j).coeff k = if j = k then polyInvCoeff D k else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range m) k]
  simp [Finset.mem_range]

private lemma mul_polyInvMod {R : Type*} [CommRing R] (D : Polynomial R) (hD0 : D.coeff 0 = 1)
    (m : ℕ) : ModX m (D * polyInvMod D m) 1 := by
  intro k hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D.coeff i * (polyInvMod D m).coeff j)]
  cases k with
  | zero => simp [hD0, coeff_polyInvMod, hk, polyInvCoeff_zero]
  | succ k =>
    rw [coeff_one, if_neg (Nat.succ_ne_zero k), Finset.sum_range_succ']
    simp only [Nat.sub_zero, hD0, one_mul, coeff_polyInvMod, hk, ↓reduceIte, polyInvCoeff_succ]
    have hsum : ∑ i ∈ Finset.range (k + 1),
        D.coeff (i + 1) * (if k + 1 - (i + 1) < m then polyInvCoeff D (k + 1 - (i + 1)) else 0) =
        ∑ j ∈ Finset.range (k + 1), D.coeff (k + 1 - j) * polyInvCoeff D j := by
      rw [← Finset.sum_range_reflect (fun j => D.coeff (k + 1 - j) * polyInvCoeff D j) (k + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      rw [show k + 1 - (i + 1) = k + 1 - 1 - i by omega, if_pos (by omega),
        show k + 1 - (k + 1 - 1 - i) = i + 1 by omega]
    rw [hsum, add_neg_cancel]

private lemma pow_p_modX_one {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (P : Polynomial R) (hP0 : P.coeff 0 = 1) : ModX p (P ^ p) 1 := by
  have hsplit : P = 1 + X * P.divX := by
    have h := Polynomial.X_mul_divX_add P
    rw [hP0, map_one] at h
    linear_combination h.symm
  have hpow : P ^ p = 1 + X ^ p * P.divX ^ p := by
    conv_lhs => rw [hsplit]
    rw [add_pow_char, one_pow, mul_pow]
  intro k hk
  rw [hpow, coeff_add, coeff_X_pow_mul']
  simp [show ¬ p ≤ k by omega]

private lemma modX_of_sq_modX {R : Type*} [CommRing R] {m : ℕ} (h2 : IsUnit (2 : R))
    {U V : Polynomial R} (hU0 : U.coeff 0 = 1) (hV0 : V.coeff 0 = 1)
    (hsq : ModX m (U ^ 2) (V ^ 2)) : ModX m U V := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [hU0, hV0]
    | succ k =>
      have hcoef := hsq (k + 1) hk
      rw [sq, sq, coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => U.coeff i * U.coeff j),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => V.coeff i * V.coeff j),
        Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ'] at hcoef
      have hmid : ∑ x ∈ Finset.range k, U.coeff (x + 1) * U.coeff (k + 1 - (x + 1)) =
          ∑ x ∈ Finset.range k, V.coeff (x + 1) * V.coeff (k + 1 - (x + 1)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxk : x < k := Finset.mem_range.mp hx
        rw [ih (x + 1) (by omega) (by omega), ih (k + 1 - (x + 1)) (by omega) (by omega)]
      simp only [Nat.sub_self, Nat.sub_zero, hU0, hV0, one_mul, mul_one, hmid] at hcoef
      apply h2.mul_left_cancel
      linear_combination hcoef

/-! ### Part 3: Degree-5 CM & Second-Kind Eigendifferential Identities over `Quad5 (ZMod p)` -/

/-- Integer form of the degree-5 CM identity in `(Quad5 ℤ)[X]`:
$W^2 Q = 100 D^4 + 40 N^2 D^2 + (2 + \sqrt{5}) N^4$. -/
private lemma cm_identity_int :
    let QZ : Polynomial (Quad5 ℤ) := 4 - 8 * X ^ 2 + C ⟨2, 1⟩ * X ^ 4
    let NZ : Polynomial (Quad5 ℤ) := 20 * X + C ⟨-10, -10⟩ * X ^ 3 + C ⟨5, 2⟩ * X ^ 5
    let DZ : Polynomial (Quad5 ℤ) := 4 + C ⟨-10, -2⟩ * X ^ 2 + C ⟨5, 2⟩ * X ^ 4
    let WZ : Polynomial (Quad5 ℤ) := derivative NZ * DZ - NZ * derivative DZ
    WZ ^ 2 * QZ = 100 * DZ ^ 4 + 40 * NZ ^ 2 * DZ ^ 2 + C ⟨2, 1⟩ * NZ ^ 4 := by
  intro QZ NZ DZ WZ
  let sZ : Quad5 ℤ := ⟨0, 1⟩
  have hC : ∀ a b : ℤ, (C (⟨a, b⟩ : Quad5 ℤ)) = (a : Polynomial (Quad5 ℤ)) + (b : Polynomial (Quad5 ℤ)) * C sZ := by
    intro a b
    have : (⟨a, b⟩ : Quad5 ℤ) = (a : Quad5 ℤ) + (b : Quad5 ℤ) * sZ := by ext <;> simp [sZ]
    rw [this, map_add, map_mul, map_intCast, map_intCast]
  set S : Polynomial (Quad5 ℤ) := C sZ
  set Y : Polynomial (Quad5 ℤ) := X ^ 2
  have hsZ2 : S ^ 2 = 5 := by
    dsimp only [S]
    rw [← map_pow]
    have : sZ ^ 2 = 5 := by ext <;> simp [sZ, sq]
    rw [this, map_ofNat]
  have hQZ' : QZ = 4 - 8 * Y + (2 + S) * Y ^ 2 := by
    dsimp only [QZ, S, Y]; rw [hC 2 1]; push_cast; ring
  have hNZ' : NZ = X * (20 + (-10 - 10 * S) * Y + (5 + 2 * S) * Y ^ 2) := by
    dsimp only [NZ, S, Y]; rw [hC (-10) (-10), hC 5 2]; push_cast; ring
  have hDZ' : DZ = 4 + (-10 - 2 * S) * Y + (5 + 2 * S) * Y ^ 2 := by
    dsimp only [DZ, S, Y]; rw [hC (-10) (-2), hC 5 2]; push_cast; ring
  have hDNZ : derivative NZ = 20 + (-30 - 30 * S) * Y + (25 + 10 * S) * Y ^ 2 := by
    dsimp only [NZ]
    rw [hC (-10) (-10), hC 5 2]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_pow,
      derivative_ofNat, derivative_intCast, zero_mul, zero_add, mul_one]
    push_cast; dsimp only [S, Y]
    simp only [derivative_C, map_ofNat]; ring
  have hDDZ : derivative DZ = X * ((-20 - 4 * S) + (20 + 8 * S) * Y) := by
    dsimp only [DZ]
    rw [hC (-10) (-2), hC 5 2]
    simp only [derivative_add, derivative_ofNat, derivative_mul, derivative_pow,
      derivative_X, derivative_intCast, zero_add, zero_mul, mul_one]
    push_cast; dsimp only [S, Y]
    simp only [derivative_C, map_ofNat]; ring
  have hWZ : WZ = 80 + (80 - 80 * S) * Y + (40 * S) * Y ^ 2 +
      (-60 - 20 * S) * Y ^ 3 + (45 + 20 * S) * Y ^ 4 := by
    dsimp only [WZ]
    rw [hDNZ, hDDZ, hNZ', hDZ']
    have hX2 : X * X = Y := by dsimp only [Y]; ring
    have hstep : ∀ {R : Type} [CommRing R] (s y : R), s ^ 2 = 5 →
        (20 + (-30 - 30 * s) * y + (25 + 10 * s) * y ^ 2) * (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) -
        y * (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) * ((-20 - 4 * s) + (20 + 8 * s) * y) =
        80 + (80 - 80 * s) * y + (40 * s) * y ^ 2 + (-60 - 20 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4 := by
      intro R _ s y hs
      linear_combination (20 * y ^ 2 + 8 * y ^ 3 + 4 * y ^ 4) * hs
    rw [show X * (20 + (-10 - 10 * S) * Y + (5 + 2 * S) * Y ^ 2) *
        (X * (-20 - 4 * S + (20 + 8 * S) * Y)) =
        (X * X) * (20 + (-10 - 10 * S) * Y + (5 + 2 * S) * Y ^ 2) *
        (-20 - 4 * S + (20 + 8 * S) * Y) by ring, hX2]
    exact hstep S Y hsZ2
  have hmain : ∀ {R : Type} [CommRing R] (s y : R), s ^ 2 = 5 →
      (80 + (80 - 80 * s) * y + (40 * s) * y ^ 2 + (-60 - 20 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4) ^ 2 *
        (4 - 8 * y + (2 + s) * y ^ 2) =
      100 * (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 +
        40 * y * (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 *
          (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 +
        (2 + s) * y ^ 2 * (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 := by
    intro R _ s y hs
    have hN2 : (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 =
        400 + (-400 - 400 * s) * y + (800 + 280 * s) * y ^ 2 +
          (-300 - 140 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4 := by
      linear_combination (100 * y ^ 2 - 40 * y ^ 3 + 4 * y ^ 4) * hs
    have hD2 : (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 =
        16 + (-80 - 16 * s) * y + (160 + 56 * s) * y ^ 2 +
          (-140 - 60 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4 := by
      linear_combination (4 * y ^ 2 - 8 * y ^ 3 + 4 * y ^ 4) * hs
    have hW2 : (80 + (80 - 80 * s) * y + (40 * s) * y ^ 2 +
        (-60 - 20 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4) ^ 2 =
        6400 + (12800 - 12800 * s) * y + (38400 - 6400 * s) * y ^ 2 +
          (-41600 + 3200 * s) * y ^ 3 + (21600 + 9600 * s) * y ^ 4 +
          (-16800 - 8800 * s) * y ^ 5 + (13600 + 6000 * s) * y ^ 6 +
          (-9400 - 4200 * s) * y ^ 7 + (4025 + 1800 * s) * y ^ 8 := by
      linear_combination (6400 * y ^ 2 - 6400 * y ^ 3 + 4800 * y ^ 4 - 4800 * y ^ 5 +
        2000 * y ^ 6 - 800 * y ^ 7 + 400 * y ^ 8) * hs
    have hN4 : (400 + (-400 - 400 * s) * y + (800 + 280 * s) * y ^ 2 +
        (-300 - 140 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4) ^ 2 =
        160000 + (-320000 - 320000 * s) * y + (1600000 + 544000 * s) * y ^ 2 +
          (-2000000 - 976000 * s) * y ^ 3 + (1868000 + 816000 * s) * y ^ 4 +
          (-988000 - 444000 * s) * y ^ 5 + (316000 + 141200 * s) * y ^ 6 +
          (-55000 - 24600 * s) * y ^ 7 + (4025 + 1800 * s) * y ^ 8 := by
      linear_combination (160000 * y ^ 2 - 224000 * y ^ 3 + 190400 * y ^ 4 - 94400 * y ^ 5 +
        30800 * y ^ 6 - 5600 * y ^ 7 + 400 * y ^ 8) * hs
    rw [show (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 =
        ((4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2) ^ 2 by ring,
      show (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 =
        ((20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2) ^ 2 by ring,
      hW2, hN2, hD2, hN4]
    linear_combination (-25600 * y ^ 2 + 230400 * y ^ 3 + 19200 * y ^ 4 + 38400 * y ^ 5 -
      72000 * y ^ 6 + 70400 * y ^ 7 - 15200 * y ^ 8 + 4400 * y ^ 9) * hs
  rw [hWZ, hQZ', hDZ', hNZ', hC 2 1]
  have hX2 : X ^ 2 = Y := rfl
  have hX4 : X ^ 4 = Y ^ 2 := by dsimp only [Y]; ring
  rw [mul_pow, mul_pow, hX2, hX4]
  push_cast
  linear_combination hmain S Y hsZ2

/-- Integer form of the degree-10 second-kind eigendifferential identity in `(Quad5 ℤ)[X]`:
$-2 N_Z^2 + 2 (5 X^2 + 2 a_Z) D_Z^2 = 2 (U_Z' D_Z - U_Z D_Z') Q_Z + U_Z D_Z Q_Z'$,
where $a_Z = 10 - 6\sqrt{5} = 5\alpha$ and $U_Z = (20 - 12\sqrt{5}) X + 4\sqrt{5} X^3 = 5 U$. -/
private lemma eigendiff_identity_int :
    let QZ : Polynomial (Quad5 ℤ) := 4 - 8 * X ^ 2 + C ⟨2, 1⟩ * X ^ 4
    let NZ : Polynomial (Quad5 ℤ) := 20 * X + C ⟨-10, -10⟩ * X ^ 3 + C ⟨5, 2⟩ * X ^ 5
    let DZ : Polynomial (Quad5 ℤ) := 4 + C ⟨-10, -2⟩ * X ^ 2 + C ⟨5, 2⟩ * X ^ 4
    let aZ : Quad5 ℤ := ⟨10, -6⟩
    let UZ : Polynomial (Quad5 ℤ) := C ⟨20, -12⟩ * X + C ⟨0, 4⟩ * X ^ 3;
    -2 * NZ ^ 2 + 2 * (5 * X ^ 2 + 2 * C aZ) * DZ ^ 2 =
      2 * (derivative UZ * DZ - UZ * derivative DZ) * QZ + UZ * DZ * derivative QZ := by
  intro QZ NZ DZ aZ UZ
  let sZ : Quad5 ℤ := ⟨0, 1⟩
  have hC : ∀ a b : ℤ, (C (⟨a, b⟩ : Quad5 ℤ)) = (a : Polynomial (Quad5 ℤ)) + (b : Polynomial (Quad5 ℤ)) * C sZ := by
    intro a b
    have : (⟨a, b⟩ : Quad5 ℤ) = (a : Quad5 ℤ) + (b : Quad5 ℤ) * sZ := by ext <;> simp [sZ]
    rw [this, map_add, map_mul, map_intCast, map_intCast]
  set S : Polynomial (Quad5 ℤ) := C sZ
  set Y : Polynomial (Quad5 ℤ) := X ^ 2
  have hsZ2 : S ^ 2 = 5 := by
    dsimp only [S]
    rw [← map_pow]
    have : sZ ^ 2 = 5 := by ext <;> simp [sZ, sq]
    rw [this, map_ofNat]
  have hQZ' : QZ = 4 - 8 * Y + (2 + S) * Y ^ 2 := by
    dsimp only [QZ, S, Y]; rw [hC 2 1]; push_cast; ring
  have hDQZ : derivative QZ = X * (-16 + (8 + 4 * S) * Y) := by
    dsimp only [QZ]; rw [hC 2 1]
    simp only [derivative_add, derivative_sub, derivative_ofNat, derivative_mul,
      derivative_pow, derivative_X, derivative_intCast, zero_sub, zero_mul, zero_add, mul_one]
    push_cast; dsimp only [S, Y]; simp only [derivative_C, map_ofNat]; ring
  have hNZ' : NZ = X * (20 + (-10 - 10 * S) * Y + (5 + 2 * S) * Y ^ 2) := by
    dsimp only [NZ, S, Y]; rw [hC (-10) (-10), hC 5 2]; push_cast; ring
  have hDZ' : DZ = 4 + (-10 - 2 * S) * Y + (5 + 2 * S) * Y ^ 2 := by
    dsimp only [DZ, S, Y]; rw [hC (-10) (-2), hC 5 2]; push_cast; ring
  have hDDZ : derivative DZ = X * ((-20 - 4 * S) + (20 + 8 * S) * Y) := by
    dsimp only [DZ]; rw [hC (-10) (-2), hC 5 2]
    simp only [derivative_add, derivative_ofNat, derivative_mul, derivative_pow,
      derivative_X, derivative_intCast, zero_add, zero_mul, mul_one]
    push_cast; dsimp only [S, Y]; simp only [derivative_C, map_ofNat]; ring
  have haZ' : C aZ = 10 - 6 * S := by
    dsimp only [aZ, S]; rw [hC 10 (-6)]; push_cast; ring
  have hUZ' : UZ = X * ((20 - 12 * S) + 4 * S * Y) := by
    dsimp only [UZ, S, Y]; rw [hC 20 (-12), hC 0 4]; push_cast; ring
  have hDUZ : derivative UZ = (20 - 12 * S) + 12 * S * Y := by
    dsimp only [UZ]; rw [hC 20 (-12), hC 0 4]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_pow,
      derivative_intCast, zero_mul, zero_add, mul_one]
    push_cast; dsimp only [S, Y]; simp only [derivative_C, map_ofNat]; ring
  rw [hDQZ, hDDZ, hDUZ, hQZ', hNZ', hDZ', haZ', hUZ']
  have hX2 : X ^ 2 = Y := rfl
  have hXX : X * X = Y := by dsimp only [Y]; ring
  rw [mul_pow, hX2]
  have hrew1 : X * ((20 - 12 * S) + 4 * S * Y) * (X * (-20 - 4 * S + (20 + 8 * S) * Y)) =
      Y * ((20 - 12 * S) + 4 * S * Y) * (-20 - 4 * S + (20 + 8 * S) * Y) := by
    rw [← hXX]; ring
  have hrew2 : X * ((20 - 12 * S) + 4 * S * Y) * (4 + (-10 - 2 * S) * Y + (5 + 2 * S) * Y ^ 2) *
      (X * (-16 + (8 + 4 * S) * Y)) =
      Y * ((20 - 12 * S) + 4 * S * Y) * (4 + (-10 - 2 * S) * Y + (5 + 2 * S) * Y ^ 2) *
        (-16 + (8 + 4 * S) * Y) := by
    rw [← hXX]; ring
  rw [hrew1, hrew2]
  linear_combination (576 * Y - 1408 * Y ^ 2 - 96 * Y ^ 2 * S + 1120 * Y ^ 3 +
    144 * Y ^ 3 * S - 120 * Y ^ 4 - 96 * Y ^ 4 * S - 40 * Y ^ 5 - 16 * Y ^ 5 * S) * hsZ2

/-- Mapped CM and eigendifferential identities over `Quad5 (ZMod p)` for $p \neq 2, 5$. -/
private lemma cm_and_eigendiff_identities (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let inv4 : ZMod p := (4 : ZMod p)⁻¹
    let inv2 : ZMod p := (2 : ZMod p)⁻¹
    let inv5 : ZMod p := (5 : ZMod p)⁻¹
    let inv20 : ZMod p := (20 : ZMod p)⁻¹
    let A : Quad5 (ZMod p) := ⟨2 * inv4, inv4⟩
    let Q : Polynomial (Quad5 (ZMod p)) := 1 - 2 * X ^ 2 + C A * X ^ 4
    let c1 : Quad5 (ZMod p) := ⟨-inv2, -inv2⟩
    let c2 : Quad5 (ZMod p) := ⟨5 * inv20, 2 * inv20⟩
    let d1 : Quad5 (ZMod p) := ⟨-5 * inv2, -inv2⟩
    let d2 : Quad5 (ZMod p) := ⟨5 * inv4, 2 * inv4⟩
    let N : Polynomial (Quad5 (ZMod p)) := X + C c1 * X ^ 3 + C c2 * X ^ 5
    let D : Polynomial (Quad5 (ZMod p)) := 1 + C d1 * X ^ 2 + C d2 * X ^ 4
    let W : Polynomial (Quad5 (ZMod p)) := derivative N * D - N * derivative D
    let alpha : Quad5 (ZMod p) := ⟨2, -6 * inv5⟩
    let U : Polynomial (Quad5 (ZMod p)) := C ⟨4, -12 * inv5⟩ * X + C ⟨0, 4 * inv5⟩ * X ^ 3
    W ^ 2 * Q = D ^ 4 + 10 * N ^ 2 * D ^ 2 + C (25 * A) * N ^ 4 ∧
    -5 * N ^ 2 + (X ^ 2 + C (2 * alpha)) * D ^ 2 =
      (derivative U * D - U * derivative D) * Q + C (Quad5.toQuad (ZMod p) inv2) * U * D * derivative Q := by
  intro inv4 inv2 inv5 inv20 A Q c1 c2 d1 d2 N D W alpha U
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have h20ne : (20 : ZMod p) ≠ 0 := by
    rw [show (20 : ZMod p) = 4 * 5 by norm_num]; exact mul_ne_zero h4ne h5ne
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  have h4inv : (4 : ZMod p) * inv4 = 1 := mul_inv_cancel₀ h4ne
  have h5inv : (5 : ZMod p) * inv5 = 1 := mul_inv_cancel₀ h5ne
  have h20inv : (20 : ZMod p) * inv20 = 1 := mul_inv_cancel₀ h20ne
  let fZ : Quad5 ℤ →+* Quad5 (ZMod p) :=
    { toFun := fun z => ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp }
  let QZ : Polynomial (Quad5 ℤ) := 4 - 8 * X ^ 2 + C ⟨2, 1⟩ * X ^ 4
  let NZ : Polynomial (Quad5 ℤ) := 20 * X + C ⟨-10, -10⟩ * X ^ 3 + C ⟨5, 2⟩ * X ^ 5
  let DZ : Polynomial (Quad5 ℤ) := 4 + C ⟨-10, -2⟩ * X ^ 2 + C ⟨5, 2⟩ * X ^ 4
  let WZ : Polynomial (Quad5 ℤ) := derivative NZ * DZ - NZ * derivative DZ
  let aZ : Quad5 ℤ := ⟨10, -6⟩
  let UZ : Polynomial (Quad5 ℤ) := C ⟨20, -12⟩ * X + C ⟨0, 4⟩ * X ^ 3
  have h4A : fZ ⟨2, 1⟩ = 4 * A := by
    ext
    · simp only [A, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
      linear_combination -2 * h4inv
    · simp only [A, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_one]
      exact h4inv.symm
  have hmap_Q : QZ.map fZ = 4 * Q := by
    simp only [QZ, Q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, map_C, h4A, map_mul, map_ofNat]
    ring
  have hmap_N : NZ.map fZ = 20 * N := by
    simp only [NZ, N, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, map_C]
    have h1 : fZ ⟨-10, -10⟩ = 20 * c1 := by
      ext <;> simp only [c1, fZ, Quad5.mul_re, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im,
        zero_mul, add_zero, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg,
        Int.cast_ofNat] <;> linear_combination 10 * h2inv
    have h2 : fZ ⟨5, 2⟩ = 20 * c2 := by
      ext
      · simp only [c2, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination -5 * h20inv
      · simp only [c2, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination -2 * h20inv
    rw [h1, h2, map_mul, map_mul, map_ofNat]; ring
  have hmap_D : DZ.map fZ = 4 * D := by
    simp only [DZ, D, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, map_C]
    have h1 : fZ ⟨-10, -2⟩ = 4 * d1 := by
      ext
      · simp only [d1, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg, Int.cast_ofNat]
        linear_combination 10 * h2inv
      · simp only [d1, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg, Int.cast_ofNat]
        linear_combination 2 * h2inv
    have h2 : fZ ⟨5, 2⟩ = 4 * d2 := by
      ext
      · simp only [d2, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination -5 * h4inv
      · simp only [d2, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination -2 * h4inv
    rw [h1, h2, map_mul, map_mul, map_ofNat]; ring
  have hmap_W : WZ.map fZ = 80 * W := by
    have hDN : (derivative NZ).map fZ = 20 * derivative N := by
      rw [← derivative_map, hmap_N, derivative_mul, derivative_ofNat, zero_mul, zero_add]
    have hDD : (derivative DZ).map fZ = 4 * derivative D := by
      rw [← derivative_map, hmap_D, derivative_mul, derivative_ofNat, zero_mul, zero_add]
    simp only [WZ, W, Polynomial.map_sub, Polynomial.map_mul, hDN, hDD, hmap_N, hmap_D]; ring
  have hmap_aZ : fZ aZ = 5 * alpha := by
    ext
    · simp [aZ, alpha, fZ]; norm_num
    · simp only [aZ, alpha, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg, Int.cast_ofNat]
      linear_combination 6 * h5inv
  have hmap_U : UZ.map fZ = 5 * U := by
    simp only [UZ, U, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_C]
    have h1 : fZ ⟨20, -12⟩ = 5 * ⟨4, -12 * inv5⟩ := by
      ext
      · simp [fZ]; norm_num
      · simp only [fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg, Int.cast_ofNat]
        linear_combination 12 * h5inv
    have h2 : fZ ⟨0, 4⟩ = 5 * ⟨0, 4 * inv5⟩ := by
      ext
      · simp [fZ]
      · simp only [fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination -4 * h5inv
    rw [h1, h2, map_mul, map_mul, map_ofNat]; ring
  have h2u : IsUnit (2 : Quad5 (ZMod p)) :=
    isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv2, by ext <;> simp [h2inv]⟩
  have h4u : IsUnit (4 : Quad5 (ZMod p)) :=
    isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv4, by ext <;> simp [h4inv]⟩
  have h5u : IsUnit (5 : Quad5 (ZMod p)) :=
    isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv5, by ext <;> simp [h5inv]⟩
  have h20u : IsUnit (20 : Quad5 (ZMod p)) :=
    isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv20, by ext <;> simp [h20inv]⟩
  constructor
  · have hm1 : (WZ ^ 2 * QZ).map fZ = (100 * DZ ^ 4 + 40 * NZ ^ 2 * DZ ^ 2 + C (⟨2, 1⟩ : Quad5 ℤ) * NZ ^ 4).map fZ :=
      congrArg (Polynomial.map fZ) cm_identity_int
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
      map_C, hmap_W, hmap_Q, hmap_D, hmap_N, h4A] at hm1
    have h25600_u : IsUnit (25600 : Polynomial (Quad5 (ZMod p))) := by
      have hC : IsUnit (C ((20 : Quad5 (ZMod p)) ^ 2 * 4 ^ 3)) :=
        ((h20u.pow 2).mul (h4u.pow 3)).map C
      convert hC using 1; simp only [map_mul, map_pow, map_ofNat]; norm_num
    apply h25600_u.mul_left_cancel
    rw [show C (25 * A) = 25 * C A by rw [map_mul, map_ofNat]]
    rw [map_mul, map_ofNat] at hm1
    linear_combination hm1
  · have hm2 : (-2 * NZ ^ 2 + 2 * (5 * X ^ 2 + 2 * C aZ) * DZ ^ 2).map fZ =
        (2 * (derivative UZ * DZ - UZ * derivative DZ) * QZ + UZ * DZ * derivative QZ).map fZ :=
      congrArg (Polynomial.map fZ) eigendiff_identity_int
    have hDU : (derivative UZ).map fZ = 5 * derivative U := by
      rw [← derivative_map, hmap_U, derivative_mul, derivative_ofNat, zero_mul, zero_add]
    have hDD : (derivative DZ).map fZ = 4 * derivative D := by
      rw [← derivative_map, hmap_D, derivative_mul, derivative_ofNat, zero_mul, zero_add]
    have hDQ : (derivative QZ).map fZ = 4 * derivative Q := by
      rw [← derivative_map, hmap_Q, derivative_mul, derivative_ofNat, zero_mul, zero_add]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_X, map_C,
      hmap_N, hmap_D, hmap_Q, hmap_U, hmap_aZ, hDU, hDD, hDQ] at hm2
    have h160_u : IsUnit (160 : Polynomial (Quad5 (ZMod p))) := by
      have hC : IsUnit (C ((2 : Quad5 (ZMod p)) * 4 ^ 2 * 5)) :=
        ((h2u.mul (h4u.pow 2)).mul h5u).map C
      convert hC using 1; simp only [map_mul, map_pow, map_ofNat]; norm_num
    apply h160_u.mul_left_cancel
    have h2invC : (2 : Polynomial (Quad5 (ZMod p))) * C (Quad5.toQuad (ZMod p) inv2) = 1 := by
      have h1 : (2 : Quad5 (ZMod p)) * Quad5.toQuad (ZMod p) inv2 = 1 := by ext <;> simp [h2inv]
      rw [← map_ofNat C 2, ← map_mul, h1, map_one]
    have h2aC : C (2 * alpha) = 2 * C alpha := by rw [map_mul, map_ofNat]
    have h5aC : C (5 * alpha) = 5 * C alpha := by rw [map_mul, map_ofNat]
    rw [h5aC] at hm2
    rw [h2aC]
    linear_combination hm2 - 80 * U * D * derivative Q * h2invC

/-- Even coefficients of powers of $Q_5(X) = 1 + 10 X^2 + 25 A X^4$ are $(-5)^k$ times
those of $Q(X) = 1 - 2 X^2 + A X^4$. -/
private lemma coeff_scaled_quartic_pow (p : ℕ) (A : Quad5 (ZMod p)) :
    let Q : Polynomial (Quad5 (ZMod p)) := 1 - 2 * X ^ 2 + C A * X ^ 4
    let Q5 : Polynomial (Quad5 (ZMod p)) := 1 + 10 * X ^ 2 + C (25 * A) * X ^ 4
    ∀ n k : ℕ, (Q5 ^ n).coeff (2 * k) =
      Quad5.toQuad (ZMod p) ((-5 : ZMod p) ^ k) * (Q ^ n).coeff (2 * k) := by
  intro Q Q5 n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [coeff_one, show 2 * (k + 1) ≠ 0 by omega]
  | succ n ih =>
    intro k
    rw [pow_succ, pow_succ]
    have hQ5_rew : Q5 = 1 + C (10 : Quad5 (ZMod p)) * X ^ 2 + C (25 * A) * X ^ 4 := by
      unfold Q5; simp [map_ofNat]
    have hQ_rew : Q = 1 + C (-2 : Quad5 (ZMod p)) * X ^ 2 + C A * X ^ 4 := by
      unfold Q; simp [map_neg, map_ofNat]; ring
    nth_rw 2 [hQ5_rew]
    nth_rw 2 [hQ_rew]
    simp only [mul_add, mul_one, coeff_add]
    have hcm : ∀ (P : Polynomial (Quad5 (ZMod p))) (c : Quad5 (ZMod p)) (r m : ℕ),
        (P * (C c * X ^ r)).coeff m = if r ≤ m then c * P.coeff (m - r) else 0 := by
      intro P c r m
      rw [show P * (C c * X ^ r) = C c * (X ^ r * P) by ring, coeff_C_mul, coeff_X_pow_mul']
      split_ifs <;> ring
    rw [hcm, hcm, hcm, hcm, ih k]
    rcases k with _ | _ | k
    · simp
    · simp only [show 2 ≤ 2 * 1 by omega, show ¬ (4 ≤ 2 * 1) by omega, ↓reduceIte,
        show 2 * 1 - 2 = 2 * 0 by omega, ih 0, pow_zero, add_zero, map_one, one_mul]
      have h10 : (10 : Quad5 (ZMod p)) = Quad5.toQuad (ZMod p) (-5) * (-2) := by
        ext
        · simp; ring
        · simp
      rw [h10]; ring
    · simp only [show 2 ≤ 2 * (k + 2) by omega, show 4 ≤ 2 * (k + 2) by omega, ↓reduceIte,
        show 2 * (k + 2) - 2 = 2 * (k + 1) by omega, show 2 * (k + 2) - 4 = 2 * k by omega,
        ih (k + 1), ih k]
      have h10 : (10 : Quad5 (ZMod p)) = Quad5.toQuad (ZMod p) (-5) * (-2) := by
        ext
        · simp; ring
        · simp
      have h25 : (25 : Quad5 (ZMod p)) * A = (Quad5.toQuad (ZMod p) (-5)) ^ 2 * A := by
        have h52 : (Quad5.toQuad (ZMod p) (-5)) ^ 2 = 25 := by
          ext
          · simp [sq]; ring
          · simp [sq]
        rw [h52]
      rw [h10, h25]
      simp only [map_pow, map_mul, pow_succ]
      ring

/-- **Eigendifferential Cartier Vanishing Theorem:**
For every prime $p \neq 2, 5$ with $(-5 : \mathbb{F}_p)^{p/2} = 1$,
setting $A = (2+\sqrt{5})/4$, $Q = 1 - 2X^2 + A X^4$, and $\alpha = 2 - \frac{6}{5}\sqrt{5}$ in `Quad5 (ZMod p)`:
$$(Q^{p/2}).\mathrm{coeff}(p - 3) + \alpha \cdot (Q^{p/2}).\mathrm{coeff}(p - 1) = 0.$$ -/
theorem eigendiff_cartier_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hleg : (-5 : ZMod p) ^ (p / 2) = 1) :
    let inv4 : ZMod p := (4 : ZMod p)⁻¹
    let inv5 : ZMod p := (5 : ZMod p)⁻¹
    let A : Quad5 (ZMod p) := ⟨2 * inv4, inv4⟩
    let Q : Polynomial (Quad5 (ZMod p)) := 1 - 2 * X ^ 2 + C A * X ^ 4
    let alpha : Quad5 (ZMod p) := ⟨2, -6 * inv5⟩
    (Q ^ (p / 2)).coeff (p - 3) + alpha * (Q ^ (p / 2)).coeff (p - 1) = 0 := by
  intro inv4 inv5 A Q alpha
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  have h3le : 3 ≤ p := by have := hp.two_le; omega
  have : CharP (Quad5 (ZMod p)) p := Quad5.charP_quad5 p
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  set inv2 : ZMod p := (2 : ZMod p)⁻¹
  set inv20 : ZMod p := (20 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  have h2unit : IsUnit (2 : Quad5 (ZMod p)) :=
    isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv2, by ext <;> simp [h2inv]⟩
  let c1 : Quad5 (ZMod p) := ⟨-inv2, -inv2⟩
  let c2 : Quad5 (ZMod p) := ⟨5 * inv20, 2 * inv20⟩
  let d1 : Quad5 (ZMod p) := ⟨-5 * inv2, -inv2⟩
  let d2 : Quad5 (ZMod p) := ⟨5 * inv4, 2 * inv4⟩
  let N : Polynomial (Quad5 (ZMod p)) := X + C c1 * X ^ 3 + C c2 * X ^ 5
  let D : Polynomial (Quad5 (ZMod p)) := 1 + C d1 * X ^ 2 + C d2 * X ^ 4
  let W : Polynomial (Quad5 (ZMod p)) := derivative N * D - N * derivative D
  let Q5 : Polynomial (Quad5 (ZMod p)) := 1 + 10 * X ^ 2 + C (25 * A) * X ^ 4
  let U : Polynomial (Quad5 (ZMod p)) := C ⟨4, -12 * inv5⟩ * X + C ⟨0, 4 * inv5⟩ * X ^ 3
  obtain ⟨hCM, hEig⟩ := cm_and_eigendiff_identities p hp2 hp5
  -- Construct invD and g = N * invD modulo X^(p+1)
  have hD0 : D.coeff 0 = 1 := by simp [D, coeff_X_pow]
  set invD := polyInvMod D (p + 1)
  have hDinv : ModX (p + 1) (D * invD) 1 := mul_polyInvMod D hD0 (p + 1)
  set g := N * invD
  have hDg : ModX (p + 1) (D * g) N := by
    have h1 : D * g = (D * invD) * N := by simp only [g]; ring
    rw [h1]; simpa [one_mul] using modX_mul hDinv (modX_refl (p + 1) N)
  have hDg_deriv : ModX p (D * derivative g + derivative D * g) (derivative N) := by
    have h1 := modX_derivative hDg; rwa [derivative_mul, add_comm] at h1
  have hW_mod : ModX p (D ^ 2 * derivative g) W := by
    have h1 := modX_mul (modX_refl p D) hDg_deriv
    have h2 := modX_mul (modX_refl p (derivative D)) (modX_mono (by omega) hDg)
    intro k hk
    have hsub : D ^ 2 * derivative g = D * (D * derivative g + derivative D * g) - derivative D * (D * g) := by ring
    have hsubW : W = D * derivative N - derivative D * N := by simp only [W]; ring
    rw [hsub, hsubW, coeff_sub, coeff_sub, h1 k hk, h2 k hk]
  have hQ5_comp : D ^ 4 * Q5.comp g = D ^ 4 + 10 * (D * g) ^ 2 * D ^ 2 + C (25 * A) * (D * g) ^ 4 := by
    simp only [Q5, add_comp, one_comp, mul_comp, ofNat_comp, pow_comp, X_comp, C_comp]; ring
  have hD4_eq : ModX p (D ^ 4 * ((derivative g) ^ 2 * Q)) (D ^ 4 * Q5.comp g) := by
    have hL : ModX p (D ^ 4 * ((derivative g) ^ 2 * Q)) (W ^ 2 * Q) := by
      rw [show D ^ 4 * ((derivative g) ^ 2 * Q) = (D ^ 2 * derivative g) ^ 2 * Q by ring]
      exact modX_mul (modX_pow hW_mod 2) (modX_refl p Q)
    have hR : ModX p (D ^ 4 * Q5.comp g) (D ^ 4 + 10 * N ^ 2 * D ^ 2 + C (25 * A) * N ^ 4) := by
      rw [hQ5_comp]
      have hDg_p := modX_mono (show p ≤ p + 1 by omega) hDg
      exact modX_add
        (modX_add (modX_refl p (D ^ 4))
          (modX_mul (modX_mul (modX_refl p 10) (modX_pow hDg_p 2)) (modX_refl p (D ^ 2))))
        (modX_mul (modX_refl p (C (25 * A))) (modX_pow hDg_p 4))
    rw [← hCM] at hR
    exact modX_trans hL (modX_symm hR)
  have hinv_p : ModX p (invD * D) 1 := by
    rw [mul_comm]; exact modX_mono (by omega) hDinv
  have hODE_mod : ModX p ((derivative g) ^ 2 * Q) (Q5.comp g) := by
    have hinv4 : ModX p (invD ^ 4 * D ^ 4) 1 := by
      rw [← mul_pow]; simpa [one_pow] using modX_pow hinv_p 4
    have hmul := modX_mul (modX_refl p (invD ^ 4)) hD4_eq
    have hL : ModX p (invD ^ 4 * (D ^ 4 * ((derivative g) ^ 2 * Q))) ((derivative g) ^ 2 * Q) := by
      rw [← mul_assoc]; simpa [one_mul] using modX_mul hinv4 (modX_refl p _)
    have hR : ModX p (invD ^ 4 * (D ^ 4 * Q5.comp g)) (Q5.comp g) := by
      rw [← mul_assoc]; simpa [one_mul] using modX_mul hinv4 (modX_refl p _)
    exact modX_trans (modX_symm hL) (modX_trans hmul hR)
  have hg0 : g.coeff 0 = 0 := by
    have h1 := hDg 0 (by omega)
    rw [coeff_mul] at h1
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hD0, one_mul] at h1
    have hN0 : N.coeff 0 = 0 := by simp [N, coeff_X_pow]
    rw [h1, hN0]
  have hg1 : g.coeff 1 = 1 := by
    have h1 := hDg 1 (by omega)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D.coeff i * g.coeff j)] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hD0, one_mul, hg0, mul_zero, add_zero] at h1
    have hN1 : N.coeff 1 = 1 := by simp [N, coeff_X_pow]
    rw [h1, hN1]
  have hQ0 : Q.coeff 0 = 1 := by simp [Q, coeff_X_pow]
  have hQ5g0 : (Q5.comp g).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero, hg0]; simp [Q5]
  have hQp : ModX p (Q ^ p) 1 := pow_p_modX_one p Q hQ0
  have hQ5gp : ModX p ((Q5.comp g) ^ p) 1 := pow_p_modX_one p (Q5.comp g) hQ5g0
  have hCartier_poly : ModX p (derivative g * (Q5.comp g) ^ h) (Q ^ h) := by
    have hsq_mod : ModX p ((derivative g * (Q5.comp g) ^ h) ^ 2) ((Q ^ h) ^ 2) := by
      have hL1 : ModX p ((derivative g * (Q5.comp g) ^ h) ^ 2 * Q) 1 := by
        rw [show (derivative g * (Q5.comp g) ^ h) ^ 2 * Q =
          ((derivative g) ^ 2 * Q) * (Q5.comp g) ^ (2 * h) by rw [mul_pow, ← pow_mul, mul_comm h 2]; ring]
        have h1 := modX_mul hODE_mod (modX_refl p ((Q5.comp g) ^ (2 * h)))
        rw [show Q5.comp g * (Q5.comp g) ^ (2 * h) = (Q5.comp g) ^ p by rw [← pow_succ', h2h]] at h1
        exact modX_trans h1 hQ5gp
      have hR1 : ModX p ((Q ^ h) ^ 2 * Q) 1 := by
        rw [show (Q ^ h) ^ 2 * Q = Q ^ p by rw [← pow_mul, mul_comm h 2, ← pow_succ, h2h]]; exact hQp
      have hmul := modX_mul (modX_trans hL1 (modX_symm hR1)) (modX_refl p (Q ^ (2 * h)))
      have hQinv : ModX p (Q * Q ^ (2 * h)) 1 := by rw [← pow_succ', h2h]; exact hQp
      have hL2 : ModX p ((derivative g * (Q5.comp g) ^ h) ^ 2 * Q * Q ^ (2 * h))
          ((derivative g * (Q5.comp g) ^ h) ^ 2) := by
        rw [mul_assoc]; simpa [mul_one] using modX_mul (modX_refl p _) hQinv
      have hR2 : ModX p ((Q ^ h) ^ 2 * Q * Q ^ (2 * h)) ((Q ^ h) ^ 2) := by
        rw [mul_assoc]; simpa [mul_one] using modX_mul (modX_refl p _) hQinv
      exact modX_trans (modX_symm hL2) (modX_trans hmul hR2)
    apply modX_of_sq_modX h2unit _ _ hsq_mod
    · rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_derivative]
      simp only [Nat.cast_zero, zero_add, mul_one, hg1, one_mul]
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hQ5g0, one_pow]
    · rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hQ0, one_pow]
  -- Step 1: Multiply hEig by invD^2 * Q^h mod X^p and identify RHS with derivative (U * invD * Q^(h+1))!
  have hDinv_d : ModX p (D * derivative invD + derivative D * invD) 0 := by
    have h1 := modX_derivative hDinv
    rw [derivative_mul, derivative_one, add_comm] at h1
    exact h1
  have hinv2_D2 : ModX p (invD ^ 2 * D ^ 2) 1 := by
    rw [← mul_pow]; simpa [one_pow] using modX_pow hinv_p 2
  have hinv2_N2 : ModX p (invD ^ 2 * N ^ 2) (g ^ 2) := by
    have : invD ^ 2 * N ^ 2 = g ^ 2 := by simp only [g]; ring
    rw [this]; exact modX_refl p _
  have hL_eig : ModX p (invD ^ 2 * (-5 * N ^ 2 + (X ^ 2 + C (2 * alpha)) * D ^ 2) * Q ^ h)
      ((-5 * g ^ 2 + (X ^ 2 + C (2 * alpha))) * Q ^ h) := by
    refine modX_mul ?_ (modX_refl p _)
    rw [show invD ^ 2 * (-5 * N ^ 2 + (X ^ 2 + C (2 * alpha)) * D ^ 2) =
      -5 * (invD ^ 2 * N ^ 2) + (X ^ 2 + C (2 * alpha)) * (invD ^ 2 * D ^ 2) by ring]
    exact modX_add
      (modX_mul (modX_refl p (-5)) hinv2_N2)
      (by simpa [mul_one] using modX_mul (modX_refl p (X ^ 2 + C (2 * alpha))) hinv2_D2)
  have hR_eig : ModX p (invD ^ 2 * ((derivative U * D - U * derivative D) * Q +
        C (Quad5.toQuad (ZMod p) inv2) * U * D * derivative Q) * Q ^ h)
      (derivative (U * invD * Q ^ (h + 1))) := by
    have hderiv_exact : derivative (U * invD * Q ^ (h + 1)) =
        (derivative U * invD + U * derivative invD) * Q ^ (h + 1) +
        C (Quad5.toQuad (ZMod p) inv2) * U * invD * derivative Q * Q ^ h := by
      have hh1 : ((h + 1 : ℕ) : Quad5 (ZMod p)) = Quad5.toQuad (ZMod p) inv2 := by
        have h1 : (2 : ZMod p) * ((h + 1 : ℕ) : ZMod p) = 1 := by
          have hnat : 2 * (h + 1) = p + 1 := by omega
          have hq := congrArg (Nat.cast : ℕ → ZMod p) hnat
          push_cast at hq
          rw [ZMod.natCast_self, zero_add] at hq
          simpa using hq
        have h2 : ((h + 1 : ℕ) : ZMod p) = inv2 := by
          apply mul_left_cancel₀ h2ne; rw [h1, h2inv]
        have h2' : (h : ZMod p) + 1 = inv2 := by simpa using h2
        ext <;> simp [h2']
      rw [derivative_mul, derivative_mul, derivative_pow, Nat.add_sub_cancel, hh1]
      ring
    rw [hderiv_exact]
    -- Show invD^2 * (U' D - U D') ≡ U' invD + U invD' (mod X^p)!
    have hquot : ModX p (invD ^ 2 * (derivative U * D - U * derivative D))
        (derivative U * invD + U * derivative invD) := by
      have h1 : ModX p (invD ^ 2 * (derivative U * D)) (derivative U * invD) := by
        rw [show invD ^ 2 * (derivative U * D) = (invD * D) * (derivative U * invD) by ring]
        simpa [one_mul] using modX_mul hinv_p (modX_refl p _)
      have h2 : ModX p (invD ^ 2 * (U * derivative D)) (-(U * derivative invD)) := by
        have hstep := modX_mul (modX_refl p invD) hDinv_d
        rw [mul_zero] at hstep
        have hstep2 : ModX p (invD * (D * derivative invD)) (derivative invD) := by
          rw [← mul_assoc]; simpa [one_mul] using modX_mul hinv_p (modX_refl p _)
        have hinvD' : ModX p (invD ^ 2 * derivative D) (-(derivative invD)) := by
          intro k hk
          have hs := hstep k hk
          have hs2 := hstep2 k hk
          rw [mul_add, coeff_add, coeff_zero] at hs
          rw [show invD ^ 2 * derivative D = invD * (derivative D * invD) by ring, coeff_neg]
          linear_combination hs - hs2
        rw [show invD ^ 2 * (U * derivative D) = U * (invD ^ 2 * derivative D) by ring,
          show -(U * derivative invD) = U * -(derivative invD) by ring]
        exact modX_mul (modX_refl p U) hinvD'
      rw [mul_sub]
      simpa [sub_neg_eq_add] using modX_sub h1 h2
    have hpart1 : ModX p (invD ^ 2 * ((derivative U * D - U * derivative D) * Q) * Q ^ h)
        ((derivative U * invD + U * derivative invD) * Q ^ (h + 1)) := by
      rw [pow_succ' Q h, show invD ^ 2 * ((derivative U * D - U * derivative D) * Q) * Q ^ h =
        (invD ^ 2 * (derivative U * D - U * derivative D)) * (Q * Q ^ h) by ring]
      exact modX_mul hquot (modX_refl p _)
    have hpart2 : ModX p (invD ^ 2 * (C (Quad5.toQuad (ZMod p) inv2) * U * D * derivative Q) * Q ^ h)
        (C (Quad5.toQuad (ZMod p) inv2) * U * invD * derivative Q * Q ^ h) := by
      rw [show invD ^ 2 * (C (Quad5.toQuad (ZMod p) inv2) * U * D * derivative Q) * Q ^ h =
        (invD * D) * (C (Quad5.toQuad (ZMod p) inv2) * U * invD * derivative Q * Q ^ h) by ring]
      simpa [one_mul] using modX_mul hinv_p (modX_refl p _)
    rw [mul_add, add_mul]
    exact modX_add hpart1 hpart2
  have hcomb : ModX p ((-5 * g ^ 2 + (X ^ 2 + C (2 * alpha))) * Q ^ h)
      (derivative (U * invD * Q ^ (h + 1))) := by
    have hmid : invD ^ 2 * (-5 * N ^ 2 + (X ^ 2 + C (2 * alpha)) * D ^ 2) * Q ^ h =
        invD ^ 2 * ((derivative U * D - U * derivative D) * Q +
          C (Quad5.toQuad (ZMod p) inv2) * U * D * derivative Q) * Q ^ h := by
      rw [hEig]
    rw [hmid] at hL_eig
    exact modX_trans (modX_symm hL_eig) hR_eig
  -- Extract coeff (p - 1) from hcomb!
  have hzero_deriv : (derivative (U * invD * Q ^ (h + 1))).coeff (p - 1) = 0 := by
    rw [coeff_derivative,
      show ((p - 1 : ℕ) : Quad5 (ZMod p)) + 1 = (p : Quad5 (ZMod p)) by
        exact_mod_cast congrArg (Nat.cast : ℕ → Quad5 (ZMod p)) (show p - 1 + 1 = p by omega),
      CharP.cast_eq_zero (Quad5 (ZMod p)) p, mul_zero]
  have hc_eq : ((-5 * g ^ 2 + (X ^ 2 + C (2 * alpha))) * Q ^ h).coeff (p - 1) = 0 := by
    rw [hcomb (p - 1) (by omega), hzero_deriv]
  -- Step 2: Evaluate (g^2 * Q^h).coeff (p - 1) = (Q5^h).coeff (p - 3) using hCartier_poly!
  have hg2_Qh : (g ^ 2 * Q ^ h).coeff (p - 1) = (Q5 ^ h).coeff (p - 3) := by
    have h1 := modX_mul (modX_refl p (g ^ 2)) hCartier_poly (p - 1) (by omega)
    rw [← h1]
    have hdegQ5 : (Q5 ^ h).natDegree ≤ 4 * h := by
      refine le_trans natDegree_pow_le ?_
      have hdeg1 : Q5.natDegree ≤ 4 := by unfold Q5; compute_degree!
      calc h * Q5.natDegree ≤ h * 4 := Nat.mul_le_mul_left h hdeg1
        _ = 4 * h := mul_comm h 4
    have hQ5_expand : (Q5.comp g) ^ h =
        ∑ j ∈ Finset.range (4 * h + 1), C ((Q5 ^ h).coeff j) * g ^ j := by
      rw [← pow_comp]
      conv_lhs => rw [(Q5 ^ h).as_sum_range' (4 * h + 1) (by omega)]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    rw [show g ^ 2 * (derivative g * (Q5.comp g) ^ h) =
      (g ^ 2 * derivative g) * (Q5.comp g) ^ h by ring, hQ5_expand, Finset.mul_sum, finsetSum_coeff]
    have hS : g = X * g.divX := by
      have h := Polynomial.X_mul_divX_add g
      rw [hg0, map_zero, add_zero] at h; exact h.symm
    have hS0 : g.divX.coeff 0 = 1 := by
      have h1 := congrArg (fun P => P.coeff 1) hS
      rw [coeff_X_mul] at h1; rw [← h1, hg1]
    have hterm : ∀ j ∈ Finset.range (4 * h + 1),
        ((g ^ 2 * derivative g) * (C ((Q5 ^ h).coeff j) * g ^ j)).coeff (p - 1) =
          if j = p - 3 then (Q5 ^ h).coeff (p - 3) else 0 := by
      intro j _
      rw [show (g ^ 2 * derivative g) * (C ((Q5 ^ h).coeff j) * g ^ j) =
        C ((Q5 ^ h).coeff j) * (g ^ (j + 2) * derivative g) by ring, coeff_C_mul]
      by_cases hjp : j = p - 3
      · subst hjp
        simp only [↓reduceIte, show p - 3 + 2 = p - 1 by omega]
        have hgp : (g ^ (p - 1) * derivative g).coeff (p - 1) = 1 := by
          rw [hS, mul_pow, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
            coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
            coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hS0,
            one_pow, one_mul, derivative_mul, derivative_X, one_mul, coeff_add]
          simp [hS0]
        rw [hgp, mul_one]
      · simp only [hjp, ↓reduceIte]
        by_cases hlt : j + 2 < p - 1
        · have hj3_ne : ((j + 3 : ℕ) : ZMod p) ≠ 0 := by
            intro h0
            have hdvd := (ZMod.natCast_eq_zero_iff (j + 3) p).mp h0
            exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
          have hj3_unit : IsUnit ((j + 3 : ℕ) : Quad5 (ZMod p)) :=
            isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) ((j + 3 : ℕ) : ZMod p)⁻¹, by
              ext
              · rw [Quad5.mul_re, Quad5.natCast_re, Quad5.natCast_im, Quad5.toQuad_re,
                  Quad5.toQuad_im, Quad5.one_re, mul_zero, add_zero, mul_inv_cancel₀ hj3_ne]
              · simp⟩
          have hderiv : derivative (g ^ (j + 3)) = C ((j + 3 : ℕ) : Quad5 (ZMod p)) * (g ^ (j + 2) * derivative g) := by
            rw [derivative_pow]; simp; ring
          have hzero : (derivative (g ^ (j + 3))).coeff (p - 1) = 0 := by
            rw [coeff_derivative,
              show ((p - 1 : ℕ) : Quad5 (ZMod p)) + 1 = (p : Quad5 (ZMod p)) by
                exact_mod_cast congrArg (Nat.cast : ℕ → Quad5 (ZMod p)) (show p - 1 + 1 = p by omega),
              CharP.cast_eq_zero (Quad5 (ZMod p)) p, mul_zero]
          rw [hderiv, coeff_C_mul] at hzero
          have hgj : (g ^ (j + 2) * derivative g).coeff (p - 1) = 0 := by
            apply hj3_unit.mul_left_cancel; rw [mul_zero]; exact hzero
          rw [hgj, mul_zero]
        · have hgt : p - 1 < j + 2 := by omega
          rw [hS, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (4 * h + 1)) (p - 3)]
    simp [show p - 3 < 4 * h + 1 by omega]
  -- Step 3: (-5) * (Q5^h).coeff (p - 3) = (-5)^h * (Q^h).coeff (p - 3) = (Q^h).coeff (p - 3)!
  have hscaled : (-5 : Quad5 (ZMod p)) * (Q5 ^ h).coeff (p - 3) = (Q ^ h).coeff (p - 3) := by
    have hsc := coeff_scaled_quartic_pow p A h (h - 1)
    rw [show 2 * (h - 1) = p - 3 by omega] at hsc
    rw [hsc, show (-5 : Quad5 (ZMod p)) = Quad5.toQuad (ZMod p) (-5) by ext <;> simp,
      ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h), hleg,
      map_one, one_mul]
  -- Expand hc_eq:
  rw [add_mul, add_mul, show -5 * g ^ 2 * Q ^ h = C (-5 : Quad5 (ZMod p)) * (g ^ 2 * Q ^ h) by
    rw [map_neg, map_ofNat]; ring,
    coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show p - 1 - 2 = p - 3 by omega, hg2_Qh, hscaled] at hc_eq
  apply h2unit.mul_left_cancel
  rw [mul_zero]
  linear_combination hc_eq

/-! ### Part 4: Trinomial Polynomial $T_h(X)$, Elementary Derivative Identity, and Master Reduction -/

/-- The trinomial Cartier polynomial $T_h(X) = \sum_{k=0}^{\lfloor h/2 \rfloor}
\binom{h}{2k}\binom{2k}{k}(-2)^{h-2k} X^k \in \mathbb{F}_p[X]$. -/
noncomputable def trinomPoly (p : ℕ) : Polynomial (ZMod p) :=
  let h := p / 2
  ∑ k ∈ Finset.range (h / 2 + 1),
    C ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) * (-2 : ZMod p) ^ (h - 2 * k)) * X ^ k

lemma coeff_trinomPoly (p k : ℕ) :
    (trinomPoly p).coeff k =
      if 2 * k ≤ p / 2 then
        ((p / 2).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) *
          (-2 : ZMod p) ^ (p / 2 - 2 * k)
      else 0 := by
  unfold trinomPoly
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range ((p / 2) / 2 + 1),
      (C (((p / 2).choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) *
        (-2 : ZMod p) ^ (p / 2 - 2 * j)) * X ^ j).coeff k =
      if j = k then
        ((p / 2).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) *
          (-2 : ZMod p) ^ (p / 2 - 2 * k)
      else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range ((p / 2) / 2 + 1)) k]
  by_cases hk : 2 * k ≤ p / 2
  · simp [hk, show k < (p / 2) / 2 + 1 by omega]
  · simp [hk, show ¬ (k < (p / 2) / 2 + 1) by omega]

/-- Second trinomial polynomial $M_2(X) = [z^{2h-2}] (1 - 2z^2 + X z^4)^h \in \mathbb{F}_p[X]$. -/
noncomputable def trinomPoly2 (p : ℕ) : Polynomial (ZMod p) :=
  let h := p / 2
  ∑ k ∈ Finset.range ((h - 1) / 2 + 1),
    C ((h.choose (2 * k + 1) : ZMod p) * ((2 * k + 1).choose k : ZMod p) *
      (-2 : ZMod p) ^ (h - 1 - 2 * k)) * X ^ k

lemma coeff_trinomPoly2 (p k : ℕ) :
    (trinomPoly2 p).coeff k =
      if 2 * k + 1 ≤ p / 2 then
        ((p / 2).choose (2 * k + 1) : ZMod p) * ((2 * k + 1).choose k : ZMod p) *
          (-2 : ZMod p) ^ (p / 2 - 1 - 2 * k)
      else 0 := by
  unfold trinomPoly2
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range ((p / 2 - 1) / 2 + 1),
      (C (((p / 2).choose (2 * j + 1) : ZMod p) * ((2 * j + 1).choose j : ZMod p) *
        (-2 : ZMod p) ^ (p / 2 - 1 - 2 * j)) * X ^ j).coeff k =
      if j = k then
        ((p / 2).choose (2 * k + 1) : ZMod p) * ((2 * k + 1).choose k : ZMod p) *
          (-2 : ZMod p) ^ (p / 2 - 1 - 2 * k)
      else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range ((p / 2 - 1) / 2 + 1)) k]
  by_cases hk : 2 * k + 1 ≤ p / 2
  · simp [hk, show k < (p / 2 - 1) / 2 + 1 by omega]
  · by_cases hlt : k < (p / 2 - 1) / 2 + 1
    · have hp0 : p / 2 = 0 := by omega
      have hk0 : k = 0 := by omega
      simp [hp0, hk0]
    · simp [hk, hlt]

/-- Trinomial expansion for both `[z^(2h)]` and `[z^(2h-2)]` of `(1 - 2z^2 + A z^4)^h` in `Quad5 (ZMod p)`. -/
lemma cartier_coeffs_eq_eval_trinom (p : ℕ) (hp : 3 ≤ p) (A : Quad5 (ZMod p)) :
    let h := p / 2
    let Q : Polynomial (Quad5 (ZMod p)) := 1 - 2 * X ^ 2 + C A * X ^ 4
    (Q ^ h).coeff (2 * h) = (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) A ∧
    (Q ^ h).coeff (2 * h - 2) = (trinomPoly2 p).eval₂ (Quad5.toQuad (ZMod p)) A := by
  intro h Q
  have hh1 : 1 ≤ h := by omega
  have hrew : Q = (1 + C A * X ^ 4) + (-2 * X ^ 2) := by simp only [Q]; ring
  have hpow_exp : ∀ d : ℕ, (Q ^ h).coeff (2 * d) =
      ∑ j ∈ Finset.range (h + 1),
        (((1 + C A * X ^ 4) ^ j * (-2 * X ^ 2) ^ (h - j) *
          (h.choose j : Polynomial (Quad5 (ZMod p)))).coeff (2 * d)) := by
    intro d
    rw [hrew, add_pow, finsetSum_coeff]
  have hterm_gen : ∀ (d j : ℕ), j ≤ h →
      ((1 + C A * X ^ 4) ^ j * (-2 * X ^ 2) ^ (h - j) *
        (h.choose j : Polynomial (Quad5 (ZMod p)))).coeff (2 * d) =
      if h - j ≤ d ∧ (d - (h - j)) % 2 = 0 ∧ (d - (h - j)) / 2 ≤ j then
        Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) *
          (j.choose ((d - (h - j)) / 2) : ZMod p) * (-2 : ZMod p) ^ (h - j)) *
          A ^ ((d - (h - j)) / 2)
      else 0 := by
    intro d j hjh
    have h1 : (1 + C A * X ^ 4) ^ j * (-2 * X ^ 2) ^ (h - j) *
        (h.choose j : Polynomial (Quad5 (ZMod p))) =
        C (Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (-2 : ZMod p) ^ (h - j))) *
          (X ^ (2 * (h - j)) * (1 + C A * X ^ 4) ^ j) := by
      have hneg2 : (-2 : Polynomial (Quad5 (ZMod p))) = C (Quad5.toQuad (ZMod p) (-2)) := by
        rw [map_neg, map_ofNat, map_neg, map_ofNat]
      have hch : (h.choose j : Polynomial (Quad5 (ZMod p))) =
          C (Quad5.toQuad (ZMod p) (h.choose j : ZMod p)) := by
        rw [map_natCast, map_natCast]
      rw [hneg2, hch, mul_pow, ← pow_mul, map_mul, map_pow, map_mul, map_pow]; ring
    rw [h1, coeff_C_mul, coeff_X_pow_mul']
    by_cases hle : 2 * (h - j) ≤ 2 * d
    · rw [if_pos hle]
      rw [add_comm 1 (C A * X ^ 4), add_pow, finsetSum_coeff]
      have hbin : ∀ i ∈ Finset.range (j + 1),
          ((C A * X ^ 4) ^ i * (1 : Polynomial (Quad5 (ZMod p))) ^ (j - i) *
            (j.choose i : Polynomial (Quad5 (ZMod p)))).coeff (2 * d - 2 * (h - j)) =
          if 4 * i = 2 * d - 2 * (h - j) then
            Quad5.toQuad (ZMod p) (j.choose i : ZMod p) * A ^ i
          else 0 := by
        intro i _
        rw [one_pow, mul_one, mul_pow, ← pow_mul, ← map_pow,
          show (j.choose i : Polynomial (Quad5 (ZMod p))) = C (Quad5.toQuad (ZMod p) (j.choose i : ZMod p)) by
            rw [map_natCast, map_natCast],
          show C (A ^ i) * X ^ (4 * i) * C (Quad5.toQuad (ZMod p) (j.choose i : ZMod p)) =
            C (Quad5.toQuad (ZMod p) (j.choose i : ZMod p) * A ^ i) * X ^ (4 * i) by rw [map_mul]; ring,
          coeff_C_mul, coeff_X_pow]
        by_cases heq : 4 * i = 2 * d - 2 * (h - j)
        · rw [if_pos heq.symm, if_pos heq, mul_one]
        · rw [if_neg (Ne.symm heq), if_neg heq, mul_zero]
      rw [Finset.sum_congr rfl hbin]
      by_cases hcond : h - j ≤ d ∧ (d - (h - j)) % 2 = 0 ∧ (d - (h - j)) / 2 ≤ j
      · rw [if_pos hcond]
        set k := (d - (h - j)) / 2
        have hk_mem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single k]
        · rw [if_pos (by omega), ← mul_assoc, ← map_mul]; ring_nf
        · intro i _ hine
          rw [if_neg (by omega)]
        · intro hk_not; exact absurd hk_mem hk_not
      · rw [if_neg hcond]
        have hzero : ∑ i ∈ Finset.range (j + 1),
            (if 4 * i = 2 * d - 2 * (h - j) then Quad5.toQuad (ZMod p) (j.choose i : ZMod p) * A ^ i else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [if_neg (by omega)]
        rw [hzero, mul_zero]
    · rw [if_neg hle, mul_zero, if_neg (by omega)]
  constructor
  · -- d = h: condition reduces to j even (j = 2k) and k ≤ h / 2!
    rw [hpow_exp h]
    have h1 : ∑ j ∈ Finset.range (h + 1),
        (((1 + C A * X ^ 4) ^ j * (-2 * X ^ 2) ^ (h - j) *
          (h.choose j : Polynomial (Quad5 (ZMod p)))).coeff (2 * h)) =
        ∑ j ∈ Finset.range (h + 1),
          if j % 2 = 0 then
            Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (j.choose (j / 2) : ZMod p) *
              (-2 : ZMod p) ^ (h - j)) * A ^ (j / 2)
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hterm_gen h j hjh]
      have hsub : h - (h - j) = j := by omega
      rw [hsub]
      by_cases hev : j % 2 = 0
      · rw [if_pos ⟨by omega, hev, by omega⟩, if_pos hev]
      · rw [if_neg (by tauto), if_neg hev]
    rw [h1, ← Finset.sum_filter]
    unfold trinomPoly
    rw [eval₂_finsetSum]
    symm
    refine Finset.sum_nbij' (fun k => 2 * k) (fun j => j / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_range] at hk
      exact ⟨by omega, by omega⟩
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]; omega
    · intro k _; omega
    · intro j hj
      rw [Finset.mem_filter] at hj; omega
    · intro k _
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
      rw [show (2 * k) / 2 = k by omega]
  · -- d = h - 1: condition reduces to j odd (j = 2k + 1) with 2k + 1 ≤ h!
    rw [show 2 * h - 2 = 2 * (h - 1) by omega, hpow_exp (h - 1)]
    have h1 : ∑ j ∈ Finset.range (h + 1),
        (((1 + C A * X ^ 4) ^ j * (-2 * X ^ 2) ^ (h - j) *
          (h.choose j : Polynomial (Quad5 (ZMod p)))).coeff (2 * (h - 1))) =
        ∑ j ∈ Finset.range (h + 1),
          if j % 2 = 1 then
            Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (j.choose ((j - 1) / 2) : ZMod p) *
              (-2 : ZMod p) ^ (h - j)) * A ^ ((j - 1) / 2)
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hterm_gen (h - 1) j hjh]
      by_cases hodd_j : j % 2 = 1
      · have hj1 : 1 ≤ j := by omega
        have hsub : h - 1 - (h - j) = j - 1 := by omega
        rw [if_pos ⟨by omega, by rw [hsub]; omega, by rw [hsub]; omega⟩, if_pos hodd_j, hsub]
      · rw [if_neg (by
            intro ⟨h1, h2, _⟩
            have hj1 : 1 ≤ j := by omega
            have hsub : h - 1 - (h - j) = j - 1 := by omega
            rw [hsub] at h2
            omega),
          if_neg hodd_j]
    rw [h1, ← Finset.sum_filter]
    unfold trinomPoly2
    rw [eval₂_finsetSum]
    symm
    refine Finset.sum_nbij' (fun k => 2 * k + 1) (fun j => (j - 1) / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_range] at hk
      exact ⟨by omega, by omega⟩
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]; omega
    · intro k _; omega
    · intro j hj
      rw [Finset.mem_filter] at hj; omega
    · intro k _
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
      rw [show (2 * k + 1 - 1) / 2 = k by omega, show h - (2 * k + 1) = h - 1 - 2 * k by omega]

/-- Elementary term-by-term derivative identity in $\mathbb{F}_p[X]$:
$$T_h(X) - M_2(X) = 4 (1 - X) T_h'(X).$$ -/
lemma trinomPoly_sub_trinomPoly2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    trinomPoly p - trinomPoly2 p = 4 * (1 - X) * derivative (trinomPoly p) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hp2le : 2 ≤ p := hp.two_le
  set h := p / 2 with hh
  have h2h : 2 * h + 1 = p := by omega
  have h2h_z : (2 : ZMod p) * (h : ZMod p) = -1 := by
    have hq := congrArg (Nat.cast : ℕ → ZMod p) h2h
    push_cast at hq; rw [ZMod.natCast_self] at hq; linear_combination hq
  ext k
  have hrhs : (4 * (1 - X) * derivative (trinomPoly p)).coeff k =
      4 * ((k + 1 : ℕ) : ZMod p) * (trinomPoly p).coeff (k + 1) -
        4 * (k : ZMod p) * (trinomPoly p).coeff k := by
    rw [show 4 * (1 - X) * derivative (trinomPoly p) =
      C (4 : ZMod p) * derivative (trinomPoly p) - C (4 : ZMod p) * (X * derivative (trinomPoly p)) by
        rw [map_ofNat]; ring,
      coeff_sub, coeff_C_mul, coeff_C_mul, coeff_derivative]
    cases k with
    | zero => simp
    | succ k => simp [coeff_derivative]; ring
  rw [coeff_sub, hrhs, coeff_trinomPoly, coeff_trinomPoly, coeff_trinomPoly2]
  simp only [← hh]
  by_cases hk : 2 * k ≤ h
  · -- k + 1 < p since 2*k ≤ h = (p-1)/2!
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega) hdvd
    -- Multiply by 4*(k+1) (or 2*(k+1)) and use exact ℕ binomial identities!
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2ne h2ne) hk1_ne)
    -- Step 1: 2*(k+1) * M2[k] = -(h - 2k) * M0[k] in ZMod p (holds even if 2k = h!)
    have hM2_rel : (2 : ZMod p) * ((k + 1 : ℕ) : ZMod p) *
        (if 2 * k + 1 ≤ h then
          (h.choose (2 * k + 1) : ZMod p) * ((2 * k + 1).choose k : ZMod p) *
            (-2 : ZMod p) ^ (h - 1 - 2 * k)
        else 0) =
        -((h - 2 * k : ℕ) : ZMod p) *
          ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) * (-2 : ZMod p) ^ (h - 2 * k)) := by
      by_cases hk1 : 2 * k + 1 ≤ h
      · simp only [hk1, ↓reduceIte]
        have hnat : (k + 1) * (h.choose (2 * k + 1) * (2 * k + 1).choose k) =
            (h - 2 * k) * (h.choose (2 * k) * (2 * k).choose k) := by
          have ha := Nat.choose_mul_factorial_mul_factorial hk1
          have hb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
          have hc := Nat.choose_mul_factorial_mul_factorial hk
          have hd := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
          rw [show 2 * k + 1 - k = k + 1 by omega] at hb
          rw [show 2 * k - k = k by omega] at hd
          have hfac1 : (h - 2 * k).factorial = (h - 2 * k) * (h - (2 * k + 1)).factorial := by
            rw [show h - (2 * k + 1) = (h - 2 * k) - 1 by omega]
            exact (Nat.mul_factorial_pred (by omega)).symm
          have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
          have hL : h.choose (2 * k + 1) * (2 * k + 1).choose k * (k.factorial * (k + 1).factorial * (h - (2 * k + 1)).factorial) = h.factorial := by
            have h1 : h.choose (2 * k + 1) * ((2 * k + 1).choose k * k.factorial * (k + 1).factorial) * (h - (2 * k + 1)).factorial = h.factorial := by
              rw [hb]; exact ha
            linarith
          have hR : h.choose (2 * k) * (2 * k).choose k * (k.factorial * k.factorial * (h - 2 * k).factorial) = h.factorial := by
            have h1 : h.choose (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) * (h - 2 * k).factorial = h.factorial := by
              rw [hd]; exact hc
            linarith
          rw [hfac2] at hL; rw [hfac1] at hR
          have heq : (k + 1) * (h.choose (2 * k + 1) * (2 * k + 1).choose k) *
                (k.factorial * k.factorial * (h - (2 * k + 1)).factorial) =
              (h - 2 * k) * (h.choose (2 * k) * (2 * k).choose k) *
                (k.factorial * k.factorial * (h - (2 * k + 1)).factorial) := by
            calc _ = h.choose (2 * k + 1) * (2 * k + 1).choose k * (k.factorial * ((k + 1) * k.factorial) * (h - (2 * k + 1)).factorial) := by ring
              _ = h.factorial := hL
              _ = h.choose (2 * k) * (2 * k).choose k * (k.factorial * k.factorial * ((h - 2 * k) * (h - (2 * k + 1)).factorial)) := hR.symm
              _ = _ := by ring
          exact Nat.eq_of_mul_eq_mul_right (by positivity) heq
        have hq := congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hq
        have hpow : (-2 : ZMod p) ^ (h - 2 * k) = (-2 : ZMod p) ^ (h - 1 - 2 * k) * (-2) := by
          rw [show h - 2 * k = (h - 1 - 2 * k) + 1 by omega, pow_succ]
        rw [hpow]
        calc (2 : ZMod p) * ((k + 1 : ℕ) : ZMod p) *
              ((h.choose (2 * k + 1) : ZMod p) * ((2 * k + 1).choose k : ZMod p) * (-2 : ZMod p) ^ (h - 1 - 2 * k))
            = 2 * (((k : ZMod p) + 1) * ((h.choose (2 * k + 1) : ZMod p) * ((2 * k + 1).choose k : ZMod p))) *
              (-2 : ZMod p) ^ (h - 1 - 2 * k) := by push_cast; ring
          _ = 2 * (((h - 2 * k : ℕ) : ZMod p) * ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p))) *
              (-2 : ZMod p) ^ (h - 1 - 2 * k) := by rw [hq]
          _ = _ := by ring
      · have h0 : h - 2 * k = 0 := by omega
        simp [hk1, h0]
    -- Step 2: 4*(k+1)^2 * M0[k+1] = (h - 2k)*(h - 2k - 1) * M0[k] in ZMod p (holds even if 2*(k+1) > h!)
    have hM0_step : (4 : ZMod p) * ((k + 1 : ℕ) : ZMod p) ^ 2 *
        (if 2 * (k + 1) ≤ h then
          (h.choose (2 * (k + 1)) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) *
            (-2 : ZMod p) ^ (h - 2 * (k + 1))
        else 0) =
        ((h - 2 * k : ℕ) : ZMod p) * ((h - 2 * k - 1 : ℕ) : ZMod p) *
          ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) * (-2 : ZMod p) ^ (h - 2 * k)) := by
      by_cases hk2 : 2 * (k + 1) ≤ h
      · simp only [hk2, ↓reduceIte]
        have hnat : (k + 1) ^ 2 * (h.choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1)) =
            (h - 2 * k) * (h - 2 * k - 1) * (h.choose (2 * k) * (2 * k).choose k) := by
          have ha := Nat.choose_mul_factorial_mul_factorial hk2
          have hb := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
          have hc := Nat.choose_mul_factorial_mul_factorial hk
          have hd := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
          rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at hb
          rw [show 2 * k - k = k by omega] at hd
          have hL : h.choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
              ((k + 1).factorial * (k + 1).factorial * (h - 2 * (k + 1)).factorial) = h.factorial := by
            have h1 : h.choose (2 * (k + 1)) * ((2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial) *
                (h - 2 * (k + 1)).factorial = h.factorial := by rw [hb]; exact ha
            linarith
          have hR : h.choose (2 * k) * (2 * k).choose k *
              (k.factorial * k.factorial * (h - 2 * k).factorial) = h.factorial := by
            have h1 : h.choose (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) * (h - 2 * k).factorial = h.factorial := by
              rw [hd]; exact hc
            linarith
          have hfac1 : (h - 2 * k).factorial = (h - 2 * k) * (h - 2 * k - 1) * (h - 2 * (k + 1)).factorial := by
            have e1 : h - 2 * k = (h - 2 * (k + 1)) + 2 := by omega
            have e2 : h - 2 * k - 1 = (h - 2 * (k + 1)) + 1 := by omega
            rw [e2, e1, Nat.factorial_succ ((h - 2 * (k + 1)) + 1), Nat.factorial_succ (h - 2 * (k + 1))]
            ring
          rw [Nat.factorial_succ k] at hL; rw [hfac1] at hR
          have heq : (k + 1) ^ 2 * (h.choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1)) *
                (k.factorial * k.factorial * (h - 2 * (k + 1)).factorial) =
              (h - 2 * k) * (h - 2 * k - 1) * (h.choose (2 * k) * (2 * k).choose k) *
                (k.factorial * k.factorial * (h - 2 * (k + 1)).factorial) := by
            calc _ = h.choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
                  (((k + 1) * k.factorial) * ((k + 1) * k.factorial) * (h - 2 * (k + 1)).factorial) := by ring
              _ = h.factorial := hL
              _ = h.choose (2 * k) * (2 * k).choose k *
                  (k.factorial * k.factorial * ((h - 2 * k) * (h - 2 * k - 1) * (h - 2 * (k + 1)).factorial)) := hR.symm
              _ = _ := by ring
          exact Nat.eq_of_mul_eq_mul_right (by positivity) heq
        have hq := congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hq
        have hpow : (-2 : ZMod p) ^ (h - 2 * k) = (-2 : ZMod p) ^ (h - 2 * (k + 1)) * 4 := by
          rw [show h - 2 * k = (h - 2 * (k + 1)) + 2 by omega, pow_add]; norm_num
        rw [hpow]
        calc (4 : ZMod p) * ((k + 1 : ℕ) : ZMod p) ^ 2 *
              ((h.choose (2 * (k + 1)) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) *
                (-2 : ZMod p) ^ (h - 2 * (k + 1)))
            = (((k : ZMod p) + 1) ^ 2 *
                ((h.choose (2 * (k + 1)) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p))) *
              (-2 : ZMod p) ^ (h - 2 * (k + 1)) * 4 := by push_cast; ring
          _ = (((h - 2 * k : ℕ) : ZMod p) * ((h - 2 * k - 1 : ℕ) : ZMod p) *
                ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p))) *
              (-2 : ZMod p) ^ (h - 2 * (k + 1)) * 4 := by rw [hq]
          _ = _ := by ring
      · have h0 : h - 2 * k = 0 ∨ h - 2 * k - 1 = 0 := by omega
        rcases h0 with h0 | h0 <;> simp [hk2, h0]
    -- Combine hM2_rel and hM0_step using 2*h = -1 in ZMod p!
    simp only [hk, ↓reduceIte]
    have hsub1 : ((h - 2 * k : ℕ) : ZMod p) = (h : ZMod p) - 2 * (k : ZMod p) := by
      have : (h - 2 * k) + 2 * k = h := by omega
      have hq := congrArg (Nat.cast : ℕ → ZMod p) this; push_cast at hq; linear_combination hq
    have hsub2 : ((h - 2 * k : ℕ) : ZMod p) * ((h - 2 * k - 1 : ℕ) : ZMod p) =
        ((h : ZMod p) - 2 * (k : ZMod p)) * ((h : ZMod p) - 2 * (k : ZMod p) - 1) := by
      by_cases h0 : h - 2 * k = 0
      · rw [h0, Nat.cast_zero, zero_mul]
        have : (h : ZMod p) - 2 * (k : ZMod p) = 0 := by rw [← hsub1, h0, Nat.cast_zero]
        rw [this, zero_mul]
      · have : (h - 2 * k - 1) + 1 = h - 2 * k := by omega
        have hq := congrArg (Nat.cast : ℕ → ZMod p) this; push_cast at hq
        rw [hsub1] at hq ⊢
        have hlin : ((h - 2 * k - 1 : ℕ) : ZMod p) = (h : ZMod p) - 2 * (k : ZMod p) - 1 := by
          linear_combination hq
        rw [hlin]
    rw [hsub1] at hM2_rel
    rw [hsub2] at hM0_step
    set M0 := (h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) * (-2 : ZMod p) ^ (h - 2 * k)
    push_cast at hM2_rel hM0_step ⊢
    linear_combination -2 * hM2_rel - 4 * hM0_step -
      M0 * (2 * (h : ZMod p) - 8 * (k : ZMod p) - 4) * h2h_z
  · -- 2 * k > h: every coefficient vanishes!
    have hk1 : ¬ (2 * (k + 1) ≤ h) := by omega
    have hk2 : ¬ (2 * k + 1 ≤ h) := by omega
    simp only [hk, hk1, hk2, ↓reduceIte, mul_zero, sub_self]

/-- Mod-$p$ version of `CPoly (p / 2)`:
`CPolyModP p = ∑ m, C (π(termCN p h m) * 4^m) * X^m ∈ (ZMod p)[X]`. -/
noncomputable def CPolyModP (p : ℕ) : Polynomial (ZMod p) :=
  let h := p / 2
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  ∑ m ∈ Finset.range (h / 2 + 1), C (π (termCN p h m) * (4 : ZMod p) ^ m) * X ^ m

lemma coeff_CPolyModP (p m : ℕ) :
    let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
    (CPolyModP p).coeff m = π (termCN p (p / 2) m) * (4 : ZMod p) ^ m := by
  intro π
  unfold CPolyModP
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range ((p / 2) / 2 + 1),
      (C (π (termCN p (p / 2) j) * (4 : ZMod p) ^ j) * X ^ j).coeff m =
      if j = m then π (termCN p (p / 2) m) * (4 : ZMod p) ^ m else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm, Ne.symm hjm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range ((p / 2) / 2 + 1)) m]
  by_cases hm : m < (p / 2) / 2 + 1
  · simp [hm]
  · simp only [Finset.mem_range, hm, ↓reduceIte]
    simp [termCN, show ¬ (2 * m ≤ p / 2) by omega]

/-- Mod-$p$ reduction of `cPoly_mul_comp_one_sub`:
$T_h(X) \cdot T_h(1 - X) = C_h^{\mathrm{mod}\; p}(X (1 - X))$ in $\mathbb{F}_p[X]$. -/
lemma trinomPoly_mul_comp_one_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    trinomPoly p * (trinomPoly p).comp (1 - X) = (CPolyModP p).comp (X * (1 - X)) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  -- Multiply cPoly_mul_comp_one_sub h by D^2 where D = 2^h * 4^(h/2) * (h!)^3 (which is a unit mod p!),
  -- clear denominators into ℤ[X], and map ℤ[X] → (ZMod p)[X]!
  let D_nat : ℕ := 2 ^ h * 4 ^ (h / 2) * (h.factorial) ^ 3
  have hD_ne : (D_nat : ZMod p) ≠ 0 := by
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hfne : (h.factorial : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff h.factorial p).mp h0
      exact prime_not_dvd_factorial_of_lt hp (by omega) hdvd
    simp only [D_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2ne) ?_) (pow_ne_zero _ hfne)
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact pow_ne_zero _ (mul_ne_zero h2ne h2ne)
  -- Construct integer polynomials cInt and CInt such that cInt.map ℚ = D_nat * cPoly h and CInt.map ℚ = D_nat^2 * CPoly h!
  have hcInt_ex : ∃ cInt : Polynomial ℤ,
      cInt.map (Int.castRingHom ℚ) = C (D_nat : ℚ) * cPoly h ∧
      cInt.map (Int.castRingHom (ZMod p)) = C (D_nat : ZMod p) * trinomPoly p := by
    let cInt : Polynomial ℤ := ∑ j ∈ Finset.range (h / 2 + 1),
      C ((-1 : ℤ) ^ j * ((2 * (h - j)).factorial : ℤ) * (4 ^ (h / 2) : ℤ) *
        ((h.factorial / (h - j).factorial : ℕ) : ℤ) *
        ((h.factorial / j.factorial : ℕ) : ℤ) *
        ((h.factorial / (h - 2 * j).factorial : ℕ) : ℤ)) * X ^ j
    refine ⟨cInt, ?_, ?_⟩
    · ext j
      simp only [cInt, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C,
        Polynomial.map_X, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_cPoly]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        Int.cast_ofNat]
      have hterm : ∀ k ∈ Finset.range (h / 2 + 1),
          (-1 : ℚ) ^ k * ((2 * (h - k)).factorial : ℚ) * (4 : ℚ) ^ (h / 2) *
            ((h.factorial / (h - k).factorial : ℕ) : ℚ) *
            ((h.factorial / k.factorial : ℕ) : ℚ) *
            ((h.factorial / (h - 2 * k).factorial : ℕ) : ℚ) * (if j = k then 1 else 0) =
          if k = j then
            (-1 : ℚ) ^ j * ((2 * (h - j)).factorial : ℚ) * (4 : ℚ) ^ (h / 2) *
              ((h.factorial / (h - j).factorial : ℕ) : ℚ) *
              ((h.factorial / j.factorial : ℕ) : ℚ) *
              ((h.factorial / (h - 2 * j).factorial : ℕ) : ℚ)
          else 0 := by
        intro k _
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Ne.symm hkj, hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (h / 2 + 1)) j]
      by_cases hj : 2 * j ≤ h
      · simp only [Finset.mem_range, show j < h / 2 + 1 by omega, ↓reduceIte, cCoeff, hj, D_nat]
        have hd1 : (h - j).factorial ∣ h.factorial := Nat.factorial_dvd_factorial (by omega)
        have hd2 : j.factorial ∣ h.factorial := Nat.factorial_dvd_factorial (by omega)
        have hd3 : (h - 2 * j).factorial ∣ h.factorial := Nat.factorial_dvd_factorial (by omega)
        have hq1 : ((h.factorial / (h - j).factorial : ℕ) : ℚ) * ((h - j).factorial : ℚ) = (h.factorial : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hd1
        have hq2 : ((h.factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ) = (h.factorial : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hd2
        have hq3 : ((h.factorial / (h - 2 * j).factorial : ℕ) : ℚ) * ((h - 2 * j).factorial : ℚ) = (h.factorial : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hd3
        have hf1 : ((h - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((h - 2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2p : (2 : ℚ) ^ h ≠ 0 := pow_ne_zero _ (by norm_num)
        have hprod : ((h.factorial / (h - j).factorial : ℕ) : ℚ) * ((h.factorial / j.factorial : ℕ) : ℚ) *
            ((h.factorial / (h - 2 * j).factorial : ℕ) : ℚ) *
            (((h - j).factorial : ℚ) * (j.factorial : ℚ) * ((h - 2 * j).factorial : ℚ)) =
            (h.factorial : ℚ) ^ 3 := by
          calc _ = (((h.factorial / (h - j).factorial : ℕ) : ℚ) * ((h - j).factorial : ℚ)) *
                (((h.factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ)) *
                (((h.factorial / (h - 2 * j).factorial : ℕ) : ℚ) * ((h - 2 * j).factorial : ℚ)) := by ring
            _ = (h.factorial : ℚ) ^ 3 := by rw [hq1, hq2, hq3]; ring
        have hden : (2 : ℚ) ^ h * ((h - j).factorial : ℚ) * (j.factorial : ℚ) * ((h - 2 * j).factorial : ℚ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero h2p hf1) hf2) hf3
        rw [mul_div_assoc', eq_div_iff hden]
        push_cast
        linear_combination (-1 : ℚ) ^ j * ((2 * (h - j)).factorial : ℚ) * (2 : ℚ) ^ h * (4 : ℚ) ^ (h / 2) * hprod
      · simp [Finset.mem_range, show ¬ (j < h / 2 + 1) by omega, cCoeff, hj]
    · ext j
      simp only [cInt, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C,
        Polynomial.map_X, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_trinomPoly]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        Int.cast_ofNat]
      have hterm : ∀ k ∈ Finset.range (h / 2 + 1),
          (-1 : ZMod p) ^ k * ((2 * (h - k)).factorial : ZMod p) * (4 : ZMod p) ^ (h / 2) *
            ((h.factorial / (h - k).factorial : ℕ) : ZMod p) *
            ((h.factorial / k.factorial : ℕ) : ZMod p) *
            ((h.factorial / (h - 2 * k).factorial : ℕ) : ZMod p) * (if j = k then 1 else 0) =
          if k = j then
            (-1 : ZMod p) ^ j * ((2 * (h - j)).factorial : ZMod p) * (4 : ZMod p) ^ (h / 2) *
              ((h.factorial / (h - j).factorial : ℕ) : ZMod p) *
              ((h.factorial / j.factorial : ℕ) : ZMod p) *
              ((h.factorial / (h - 2 * j).factorial : ℕ) : ZMod p)
          else 0 := by
        intro k _
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Ne.symm hkj, hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (h / 2 + 1)) j]
      by_cases hj : 2 * j ≤ h
      · have hj' : 2 * j ≤ p / 2 := hj
        simp only [Finset.mem_range, show j < h / 2 + 1 by omega, ↓reduceIte, hj', D_nat]
        have hf1 : ((h - j).factorial : ZMod p) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial_of_lt hp (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        have hf2 : (j.factorial : ZMod p) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial_of_lt hp (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        have hf3 : ((h - 2 * j).factorial : ZMod p) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial_of_lt hp (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hf1 hf2) hf3)
        have hq1 : ((h.factorial / (h - j).factorial : ℕ) : ZMod p) * ((h - j).factorial : ZMod p) = (h.factorial : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
        have hq2 : ((h.factorial / j.factorial : ℕ) : ZMod p) * (j.factorial : ZMod p) = (h.factorial : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
        have hq3 : ((h.factorial / (h - 2 * j).factorial : ℕ) : ZMod p) * ((h - 2 * j).factorial : ZMod p) = (h.factorial : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
        have hcm := cCoeff_mod_p (p := p) hp2 hj
        dsimp only at hcm
        push_cast
        calc (-1 : ZMod p) ^ j * ((2 * (h - j)).factorial : ZMod p) * (4 : ZMod p) ^ (h / 2) *
              ((h.factorial / (h - j).factorial : ℕ) : ZMod p) *
              ((h.factorial / j.factorial : ℕ) : ZMod p) *
              ((h.factorial / (h - 2 * j).factorial : ℕ) : ZMod p) *
              (((h - j).factorial : ZMod p) * (j.factorial : ZMod p) * ((h - 2 * j).factorial : ZMod p))
            = (-1 : ZMod p) ^ j * ((2 * (h - j)).factorial : ZMod p) * (4 : ZMod p) ^ (h / 2) *
              (((h.factorial / (h - j).factorial : ℕ) : ZMod p) * ((h - j).factorial : ZMod p)) *
              (((h.factorial / j.factorial : ℕ) : ZMod p) * (j.factorial : ZMod p)) *
              (((h.factorial / (h - 2 * j).factorial : ℕ) : ZMod p) * ((h - 2 * j).factorial : ZMod p)) := by ring
          _ = ((-1 : ZMod p) ^ j * ((2 * (h - j)).factorial : ZMod p)) * (4 : ZMod p) ^ (h / 2) * (h.factorial : ZMod p) ^ 3 := by
              rw [hq1, hq2, hq3]; ring
          _ = (((2 : ZMod p) ^ h * ((h - j).factorial : ZMod p) * (j.factorial : ZMod p) * ((h - 2 * j).factorial : ZMod p)) *
              ((h.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) * (-2 : ZMod p) ^ (h - 2 * j))) *
              (4 : ZMod p) ^ (h / 2) * (h.factorial : ZMod p) ^ 3 := by rw [← hcm]
          _ = _ := by change _ = (((2 : ZMod p) ^ h * (4 : ZMod p) ^ (h / 2) * (h.factorial : ZMod p) ^ 3) *
              ((h.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) * (-2 : ZMod p) ^ (h - 2 * j))) *
              (((h - j).factorial : ZMod p) * (j.factorial : ZMod p) * ((h - 2 * j).factorial : ZMod p)); ring
      · have hj' : ¬ (2 * j ≤ p / 2) := hj
        simp [Finset.mem_range, show ¬ (j < h / 2 + 1) by omega, hj']
  have hCInt_ex : ∃ CInt : Polynomial ℤ,
      CInt.map (Int.castRingHom ℚ) = C ((D_nat : ℚ) ^ 2) * CPoly h ∧
      CInt.map (Int.castRingHom (ZMod p)) = C ((D_nat : ZMod p) ^ 2) * CPolyModP p := by
    let CInt : Polynomial ℤ := ∑ m ∈ Finset.range (h / 2 + 1),
      C (((2 ^ h : ℕ) : ℤ) * ((4 ^ (2 * (h / 2) - m) : ℕ) : ℤ) * (((h.factorial) ^ 6 : ℕ) : ℤ) *
        (((2 * h - 2 * m).choose (h - m) : ℕ) : ℤ) *
        (((2 * h - 2 * m).choose (2 * m) : ℕ) : ℤ) *
        (((2 * m).choose m : ℕ) : ℤ)) * X ^ m
    refine ⟨CInt, ?_, ?_⟩
    · ext m
      simp only [CInt, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C,
        Polynomial.map_X, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_CPoly]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hterm : ∀ k ∈ Finset.range (h / 2 + 1),
          ((2 ^ h : ℕ) : ℚ) * ((4 ^ (2 * (h / 2) - k) : ℕ) : ℚ) * ((h.factorial ^ 6 : ℕ) : ℚ) *
            ((2 * h - 2 * k).choose (h - k) : ℚ) * ((2 * h - 2 * k).choose (2 * k) : ℚ) *
            ((2 * k).choose k : ℚ) * (if m = k then 1 else 0) =
          if k = m then
            ((2 ^ h : ℕ) : ℚ) * ((4 ^ (2 * (h / 2) - m) : ℕ) : ℚ) * ((h.factorial ^ 6 : ℕ) : ℚ) *
              ((2 * h - 2 * m).choose (h - m) : ℚ) * ((2 * h - 2 * m).choose (2 * m) : ℚ) *
              ((2 * m).choose m : ℚ)
          else 0 := by
        intro k _
        by_cases hkm : k = m
        · subst hkm; simp
        · simp [Ne.symm hkm, hkm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (h / 2 + 1)) m]
      by_cases hm : 2 * m ≤ h
      · simp only [Finset.mem_range, show m < h / 2 + 1 by omega, ↓reduceIte, CCoeff, hm, D_nat]
        have h2p : (2 : ℚ) ^ h ≠ 0 := pow_ne_zero _ (by norm_num)
        have h4p : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
        push_cast
        have he1 : (4 : ℚ) ^ (2 * (h / 2) - m) * (4 : ℚ) ^ m = ((4 : ℚ) ^ (h / 2)) ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm 2]
        rw [mul_div_assoc', eq_div_iff (mul_ne_zero h2p h4p)]
        calc (2 : ℚ) ^ h * (4 : ℚ) ^ (2 * (h / 2) - m) * (h.factorial : ℚ) ^ 6 *
              ((2 * h - 2 * m).choose (h - m) : ℚ) * ((2 * h - 2 * m).choose (2 * m) : ℚ) *
              ((2 * m).choose m : ℚ) * ((2 : ℚ) ^ h * (4 : ℚ) ^ m)
            = ((2 : ℚ) ^ h) ^ 2 * ((4 : ℚ) ^ (2 * (h / 2) - m) * (4 : ℚ) ^ m) * (h.factorial : ℚ) ^ 6 *
              (((2 * h - 2 * m).choose (h - m) : ℚ) * ((2 * h - 2 * m).choose (2 * m) : ℚ) *
                ((2 * m).choose m : ℚ)) := by ring
          _ = _ := by rw [he1]; ring
      · simp [Finset.mem_range, show ¬ (m < h / 2 + 1) by omega, CCoeff, hm]
    · ext m
      simp only [CInt, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C,
        Polynomial.map_X, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_CPolyModP]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hterm : ∀ k ∈ Finset.range (h / 2 + 1),
          ((2 ^ h : ℕ) : ZMod p) * ((4 ^ (2 * (h / 2) - k) : ℕ) : ZMod p) * ((h.factorial ^ 6 : ℕ) : ZMod p) *
            ((2 * h - 2 * k).choose (h - k) : ZMod p) * ((2 * h - 2 * k).choose (2 * k) : ZMod p) *
            ((2 * k).choose k : ZMod p) * (if m = k then 1 else 0) =
          if k = m then
            ((2 ^ h : ℕ) : ZMod p) * ((4 ^ (2 * (h / 2) - m) : ℕ) : ZMod p) * ((h.factorial ^ 6 : ℕ) : ZMod p) *
              ((2 * h - 2 * m).choose (h - m) : ZMod p) * ((2 * h - 2 * m).choose (2 * m) : ZMod p) *
              ((2 * m).choose m : ZMod p)
          else 0 := by
        intro k _
        by_cases hkm : k = m
        · subst hkm; simp
        · simp [Ne.symm hkm, hkm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (h / 2 + 1)) m]
      by_cases hm : 2 * m ≤ h
      · have hm' : 2 * m ≤ p / 2 := hm
        simp only [Finset.mem_range, show m < h / 2 + 1 by omega, ↓reduceIte, termCN, hm', D_nat]
        set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
        have h2inv_p : (2 : ZMod p) * π (2 : ZMod (p ^ 2))⁻¹ = 1 := by
          have := congrArg π (two_mul_inv_zmod_sq hp hp2)
          simpa [map_ofNat] using this
        have h16inv_p : (16 : ZMod p) * π (16 : ZMod (p ^ 2))⁻¹ = 1 := by
          have hu2 : IsUnit (2 : ZMod (p ^ 2)) := isUnit_iff_exists_inv.mpr ⟨_, two_mul_inv_zmod_sq hp hp2⟩
          have hu16 : IsUnit (16 : ZMod (p ^ 2)) := by
            rw [show (16 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 4 by norm_num]; exact hu2.pow 4
          have := congrArg π (ZMod.mul_inv_of_unit _ hu16)
          simpa [map_ofNat] using this
        have h4inv_p : (4 : ZMod p) * (π (16 : ZMod (p ^ 2))⁻¹ * (4 : ZMod p)) = 1 := by
          linear_combination h16inv_p
        push_cast
        have h2c : (2 : ZMod p) ^ h * (π (2 : ZMod (p ^ 2))⁻¹) ^ h = 1 := by
          rw [← mul_pow, h2inv_p, one_pow]
        have h4c : (4 : ZMod p) ^ m * ((π (16 : ZMod (p ^ 2))⁻¹) ^ m * (4 : ZMod p) ^ m) = 1 := by
          rw [← mul_pow, ← mul_pow, h4inv_p, one_pow]
        have he1 : ((4 : ZMod p) ^ (h / 2)) ^ 2 = (4 : ZMod p) ^ (2 * (h / 2) - m) * (4 : ZMod p) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm 2]
        have hcast_term : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
            (((2 * (p / 2) - 2 * m).choose (p / 2 - m) : ZMod (p ^ 2)) *
              ((2 * (p / 2) - 2 * m).choose (2 * m) : ZMod (p ^ 2)) *
              ((2 * m).choose m : ZMod (p ^ 2)) *
              (2 : ZMod (p ^ 2))⁻¹ ^ (p / 2) * (16 : ZMod (p ^ 2))⁻¹ ^ m) =
            ((2 * h - 2 * m).choose (h - m) : ZMod p) *
              ((2 * h - 2 * m).choose (2 * m) : ZMod p) *
              ((2 * m).choose m : ZMod p) *
              (π (2 : ZMod (p ^ 2))⁻¹) ^ h * (π (16 : ZMod (p ^ 2))⁻¹) ^ m := by
          simp [π, h]
        rw [hcast_term]
        calc (2 : ZMod p) ^ h * (4 : ZMod p) ^ (2 * (h / 2) - m) * (h.factorial : ZMod p) ^ 6 *
              ((2 * h - 2 * m).choose (h - m) : ZMod p) * ((2 * h - 2 * m).choose (2 * m) : ZMod p) *
              ((2 * m).choose m : ZMod p)
            = (2 : ZMod p) ^ h * (4 : ZMod p) ^ (2 * (h / 2) - m) * (h.factorial : ZMod p) ^ 6 *
              ((2 * h - 2 * m).choose (h - m) : ZMod p) * ((2 * h - 2 * m).choose (2 * m) : ZMod p) *
              ((2 * m).choose m : ZMod p) *
              ((2 : ZMod p) ^ h * (π (2 : ZMod (p ^ 2))⁻¹) ^ h) *
              ((4 : ZMod p) ^ m * ((π (16 : ZMod (p ^ 2))⁻¹) ^ m * (4 : ZMod p) ^ m)) := by
              rw [h2c, h4c, mul_one, mul_one]
          _ = ((2 : ZMod p) ^ h) ^ 2 * ((4 : ZMod p) ^ (2 * (h / 2) - m) * (4 : ZMod p) ^ m) *
              (h.factorial : ZMod p) ^ 6 *
              (((2 * h - 2 * m).choose (h - m) : ZMod p) * ((2 * h - 2 * m).choose (2 * m) : ZMod p) *
                ((2 * m).choose m : ZMod p) * (π (2 : ZMod (p ^ 2))⁻¹) ^ h *
                (π (16 : ZMod (p ^ 2))⁻¹) ^ m * (4 : ZMod p) ^ m) := by ring
          _ = _ := by rw [← he1]; ring
      · have hm' : ¬ (2 * m ≤ p / 2) := hm
        simp [Finset.mem_range, show ¬ (m < h / 2 + 1) by omega, termCN, hm']
  obtain ⟨cInt, hcQ, hcP⟩ := hcInt_ex
  obtain ⟨CInt, hCQ, hCP⟩ := hCInt_ex
  -- Prove cInt * cInt.comp (1 - X) = CInt.comp (X * (1 - X)) in ℤ[X] via injectivity into ℚ[X]!
  have hZ : cInt * cInt.comp (1 - X) = CInt.comp (X * (1 - X)) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_comp, hcQ, hCQ]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      mul_comp, pow_comp, C_comp, map_pow]
    have hmain := cPoly_mul_comp_one_sub h
    calc C (D_nat : ℚ) * cPoly h * (C (D_nat : ℚ) * (cPoly h).comp (1 - X))
        = C (D_nat : ℚ) ^ 2 * (cPoly h * (cPoly h).comp (1 - X)) := by ring
      _ = C (D_nat : ℚ) ^ 2 * (CPoly h).comp (X * (1 - X)) := by rw [hmain]
  -- Map hZ to (ZMod p)[X] and cancel C (D_nat : ZMod p) ^ 2!
  have hP := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hZ
  rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_comp, hcP, hCP] at hP
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    mul_comp, pow_comp, C_comp, map_pow] at hP
  have hP' : C ((D_nat : ZMod p) ^ 2) * (trinomPoly p * (trinomPoly p).comp (1 - X)) =
      C ((D_nat : ZMod p) ^ 2) * (CPolyModP p).comp (X * (1 - X)) := by
    rw [map_pow]
    linear_combination hP
  have hCne : C ((D_nat : ZMod p) ^ 2) ≠ 0 := by
    rw [ne_eq, C_eq_zero]; exact pow_ne_zero 2 hD_ne
  exact mul_left_cancel₀ hCne hP'

/-- **Key Derivative Ratio Modulo $p$:**
For every prime $p \neq 2, 5$ with $(-5 : \mathbb{F}_p)^{p/2} = 1$,
$$5 \cdot \pi\bigl(C_h(-1/4) + 4 \cdot (-1/4) C_h'(-1/4)\bigr) = 2 \cdot \pi\bigl(C_h(-1/4)\bigr)
  \quad \text{in } \mathbb{F}_p.$$ -/
theorem deriv_ratio_mod_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hleg : (-5 : ZMod p) ^ (p / 2) = 1) :
    let h := p / 2
    let u0 : ZMod (p ^ 2) := -((2 : ZMod (p ^ 2))⁻¹ ^ 2)
    let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
    5 * π (polyC p h u0 + 4 * polyCDeriv p h u0) = 2 * π (polyC p h u0) := by
  intro h u0 π
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h3le : 3 ≤ p := by have := hp.two_le; omega
  have h2h : 2 * h + 1 = p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  set inv2 : ZMod p := (2 : ZMod p)⁻¹
  set inv4 : ZMod p := (4 : ZMod p)⁻¹
  set inv5 : ZMod p := (5 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  have h4inv : (4 : ZMod p) * inv4 = 1 := mul_inv_cancel₀ h4ne
  have h5inv : (5 : ZMod p) * inv5 = 1 := mul_inv_cancel₀ h5ne
  set A : Quad5 (ZMod p) := ⟨2 * inv4, inv4⟩
  set alpha : Quad5 (ZMod p) := ⟨2, -6 * inv5⟩
  -- Step 1: From eigendiff_cartier_zero and trinomPoly_sub_trinomPoly2, get T_h'(A) = (-3/5 * √5) * T_h(A)!
  have heig := eigendiff_cartier_zero p hp2 hp5 hleg
  have hcart := cartier_coeffs_eq_eval_trinom p h3le A
  dsimp only at heig hcart
  rw [show p - 1 = 2 * h by omega, show p - 3 = 2 * h - 2 by omega] at heig
  rw [hcart.1, hcart.2] at heig
  have hdiff := congrArg (Polynomial.eval₂ (Quad5.toQuad (ZMod p)) A) (trinomPoly_sub_trinomPoly2 (p := p) hp2)
  simp only [eval₂_sub, eval₂_mul, eval₂_ofNat, eval₂_one, eval₂_X] at hdiff
  -- (1 + alpha) * T_h(A) = 4 * (1 - A) * T_h'(A)
  have hrel1 : (1 + alpha) * (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) A =
      4 * (1 - A) * (derivative (trinomPoly p)).eval₂ (Quad5.toQuad (ZMod p)) A := by
    linear_combination heig + hdiff
  set lam : Quad5 (ZMod p) := ⟨0, -3 * inv5⟩
  have h4_1mA : 4 * (1 - A) * lam = 1 + alpha := by
    ext
    · dsimp only [A, alpha, lam, inv4, inv5]; simp; field_simp; ring
    · dsimp only [A, alpha, lam, inv4, inv5]; simp; field_simp; ring
  have h4_1mA_unit : IsUnit (4 * (1 - A)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨-2, -1⟩, ?_⟩
    ext
    · dsimp only [A, inv4]; simp; field_simp; ring
    · dsimp only [A, inv4]; simp; field_simp; ring
  have hTA' : (derivative (trinomPoly p)).eval₂ (Quad5.toQuad (ZMod p)) A =
      lam * (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) A := by
    apply h4_1mA_unit.mul_left_cancel
    rw [← mul_assoc, h4_1mA, hrel1]
  -- Apply Galois conjugation √5 ↦ -√5 to get T_h'(1 - A) = (-lam) * T_h(1 - A)!
  have hconjA : Quad5.conj (ZMod p) A = 1 - A := by
    ext
    · dsimp only [A, inv4]; simp; field_simp; ring
    · dsimp only [A]; simp
  have hconj_eval : ∀ P : Polynomial (ZMod p),
      Quad5.conj (ZMod p) (P.eval₂ (Quad5.toQuad (ZMod p)) A) =
        P.eval₂ (Quad5.toQuad (ZMod p)) (1 - A) := by
    intro P
    rw [Polynomial.hom_eval₂, ← hconjA]
    congr 1; ext r <;> simp
  have hT1mA' : (derivative (trinomPoly p)).eval₂ (Quad5.toQuad (ZMod p)) (1 - A) =
      (-lam) * (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) (1 - A) := by
    have hc := congrArg (Quad5.conj (ZMod p)) hTA'
    rw [map_mul, hconj_eval, hconj_eval] at hc
    have hcl : Quad5.conj (ZMod p) lam = -lam := by ext <;> simp [lam]
    rwa [hcl] at hc
  -- Step 2: Differentiate trinomPoly_mul_comp_one_sub and evaluate at A!
  have hprod := trinomPoly_mul_comp_one_sub (p := p) hp2
  have hd_prod := congrArg derivative hprod
  rw [derivative_mul, derivative_comp, derivative_comp, derivative_sub, derivative_one,
    derivative_X, show derivative (X * (1 - X) : Polynomial (ZMod p)) = 1 - 2 * X by
      rw [derivative_mul, derivative_sub, derivative_one, derivative_X]; ring] at hd_prod
  have hev_prod := congrArg (Polynomial.eval₂ (Quad5.toQuad (ZMod p)) A) hprod
  have hev_dprod := congrArg (Polynomial.eval₂ (Quad5.toQuad (ZMod p)) A) hd_prod
  have heval_comp : ∀ (P Q : Polynomial (ZMod p)),
      (P.comp Q).eval₂ (Quad5.toQuad (ZMod p)) A =
        P.eval₂ (Quad5.toQuad (ZMod p)) (Q.eval₂ (Quad5.toQuad (ZMod p)) A) := by
    intro P Q
    rw [eval₂_comp]
  simp only [eval₂_add, eval₂_mul, heval_comp, eval₂_sub, eval₂_neg, eval₂_one, eval₂_X,
    eval₂_ofNat, zero_sub, neg_one_mul] at hev_prod hev_dprod
  -- Compute A * (1 - A) = toQuad (-inv4^2) and 1 - 2*A = ⟨0, -inv2⟩!
  have hA1mA : A * (1 - A) = Quad5.toQuad (ZMod p) (-(inv4 ^ 2)) := by
    ext
    · dsimp only [A, inv4]; simp; field_simp; ring
    · dsimp only [A, inv4]; simp; field_simp; ring
  have h1m2A : 1 - 2 * A = ⟨0, -inv2⟩ := by
    ext
    · dsimp only [A, inv4]; simp; field_simp; ring
    · dsimp only [A, inv2, inv4]; simp; field_simp; ring
  have hu0_mod : π u0 = -inv4 := by
    simp only [u0, map_neg, map_pow]
    have h2p : π (2 : ZMod (p ^ 2))⁻¹ = inv2 := by
      apply mul_left_cancel₀ h2ne
      have h := congrArg π (two_mul_inv_zmod_sq hp hp2)
      rw [map_mul, map_ofNat, map_one] at h
      rw [h, h2inv]
    rw [h2p]
    dsimp only [inv2, inv4]; field_simp; ring
  have hC_eval_eq : (CPolyModP p).eval (-(inv4 ^ 2)) = π (polyC p h u0) := by
    unfold CPolyModP polyC
    rw [eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, hu0_mod]
    have h4i : (4 : ZMod p) * (-(inv4 ^ 2)) = -inv4 := by
      linear_combination -inv4 * h4inv
    rw [mul_assoc, ← mul_pow, h4i]
  have hC'_eval_eq : (-(inv4 ^ 2)) * (derivative (CPolyModP p)).eval (-(inv4 ^ 2)) =
      π (polyCDeriv p h u0) := by
    have h4i : (4 : ZMod p) * (-(inv4 ^ 2)) = -inv4 := by linear_combination -inv4 * h4inv
    unfold CPolyModP polyCDeriv
    rw [derivative_sum, eval_finsetSum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_mul,
      map_natCast, map_pow, hu0_mod]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [show -(inv4 ^ 2) * (π (termCN p h (m + 1)) * (4 : ZMod p) ^ (m + 1) * ((m + 1 : ℕ) : ZMod p) *
        (-(inv4 ^ 2)) ^ m) =
        ((m + 1 : ℕ) : ZMod p) * π (termCN p h (m + 1)) *
          ((4 : ZMod p) * (-(inv4 ^ 2))) ^ (m + 1) by rw [pow_succ, mul_pow]; ring, h4i]
  -- Plug hTA', hT1mA', hev_prod, hA1mA, h1m2A into hev_dprod!
  rw [hTA', hT1mA', hA1mA, h1m2A] at hev_dprod
  rw [hA1mA] at hev_prod
  have hL_d : lam * (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) A *
        (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) (1 - A) +
      (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) A *
        -(-lam * (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) (1 - A)) =
      2 * lam * ((CPolyModP p).eval₂ (Quad5.toQuad (ZMod p)) (Quad5.toQuad (ZMod p) (-(inv4 ^ 2)))) := by
    rw [← hev_prod]; ring
  rw [hL_d] at hev_dprod
  have hev_toQuad : ∀ (P : Polynomial (ZMod p)) (x : ZMod p),
      P.eval₂ (Quad5.toQuad (ZMod p)) (Quad5.toQuad (ZMod p) x) =
        Quad5.toQuad (ZMod p) (P.eval x) := by
    intro P x
    rw [show P.eval x = P.eval₂ (RingHom.id (ZMod p)) x from rfl,
      Polynomial.hom_eval₂, RingHom.comp_id]
  rw [hev_toQuad, hev_toQuad] at hev_dprod
  -- Extract `.im` component of hev_dprod!
  have him := congrArg Quad5.im hev_dprod
  dsimp only [lam] at him
  simp at him
  have hmul_im : 20 * π (polyCDeriv p h u0) = -3 * π (polyC p h u0) := by
    rw [← hC'_eval_eq, ← hC_eval_eq]
    have h16 : (16 : ZMod p) * inv4 ^ 2 = 1 := by
      calc (16 : ZMod p) * inv4 ^ 2 = ((4 : ZMod p) * inv4) ^ 2 := by ring
        _ = 1 := by rw [h4inv, one_pow]
    linear_combination 40 * inv4 ^ 2 * him + 20 * inv4 ^ 2 * (derivative (CPolyModP p)).eval (-(inv4 ^ 2)) * h2inv -
      3 * (CPolyModP p).eval (-(inv4 ^ 2)) * (5 * inv5 * h16 + h5inv)
  rw [map_add, map_mul, map_ofNat]
  linear_combination hmul_im

/-- **Unified Master Reduction Theorem (for both Conjecture 1 and Conjecture 2):**
For any prime $p \neq 2, 5$ with $(-5 : \mathbb{F}_p)^{p/2} = 1$ and any target
$T \in \mathbb{Z}/p^2\mathbb{Z}$ with $T \not\equiv 0 \pmod p$:
if (a) $4^h \left(\frac{2}{p}\right) C_h(-1/4) = T$ and
(b) $C_N(-1/4) = \left(\frac{2}{p}\right) C_h(-1/4) \cdot T$ in $\mathbb{Z}/p^2\mathbb{Z}$,
then $\sum_{k=0}^{p-1} a(k) = T$ in $\mathbb{Z}/p^2\mathbb{Z}$. -/
theorem master_reduction_of_Ch_CN {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hleg : (-5 : ZMod p) ^ (p / 2) = 1) (T : ZMod (p ^ 2))
    (hT_ne : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) T ≠ 0)
    (hF3 : polyF3 p (-((2 : ZMod (p ^ 2))⁻¹ ^ 2)) = T)
    (hCN : polyC p ((p ^ 2 - 1) / 2) (-((2 : ZMod (p ^ 2))⁻¹ ^ 2)) =
      leg2 p * polyC p (p / 2) (-((2 : ZMod (p ^ 2))⁻¹ ^ 2)) * T) :
    (∑ k ∈ Finset.range p, (a179524 k : ZMod (p ^ 2))) = T := by
  have hp : p.Prime := Fact.out
  set h := p / 2
  set u0 : ZMod (p ^ 2) := -((2 : ZMod (p ^ 2))⁻¹ ^ 2)
  set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  have hu2 := polyC_N_neg_inv4_eq (p := p) hp2
  dsimp only at hu2
  rw [hF3, hCN, sub_self] at hu2
  -- Show leg2 p is a unit and (polyC p h u0 + 4 * polyCDeriv p h u0) is a unit in ZMod (p^2)!
  have hu_leg : IsUnit (leg2 p) := isUnit_iff_exists_inv.mpr ⟨leg2 p, by rw [← sq, leg2_sq hp2]⟩
  have hCh_ne : π (polyC p h u0) ≠ 0 := by
    intro h0
    have hT0 : π T = 0 := by
      rw [← hF3, polyF3_eq, map_mul, map_mul, h0, mul_zero]
    exact hT_ne hT0
  have hfac_ne : π (polyC p h u0 + 4 * polyCDeriv p h u0) ≠ 0 := by
    intro h0
    have hr := deriv_ratio_mod_p (p := p) hp2 hp5 hleg
    dsimp only at hr
    rw [h0, mul_zero] at hr
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    exact (mul_ne_zero h2ne hCh_ne) hr.symm
  -- Any element x ∈ ZMod (p^2) with π x ≠ 0 is a unit!
  have isUnit_of_pi_ne_zero : ∀ x : ZMod (p ^ 2), π x ≠ 0 → IsUnit x := by
    intro x hx
    have hcop : Nat.Coprime x.val (p ^ 2) := by
      refine (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) x.val p).mpr ?_
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      apply hx
      have : π (x.val : ZMod (p ^ 2)) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
      rwa [ZMod.natCast_zmod_val] at this
    exact (ZMod.isUnit_iff_coprime x.val (p ^ 2)).mpr hcop |> fun hu => by
      rwa [ZMod.natCast_zmod_val] at hu
  have hu_fac : IsUnit (polyC p h u0 + 4 * polyCDeriv p h u0) :=
    isUnit_of_pi_ne_zero _ hfac_ne
  have hF2_eq : polyF2 p u0 = T := by
    have hprod_zero : (leg2 p * (polyC p h u0 + 4 * polyCDeriv p h u0)) * (polyF2 p u0 - T) = 0 :=
      hu2.symm
    have hzero : polyF2 p u0 - T = 0 := (hu_leg.mul hu_fac).mul_left_cancel (by rw [mul_zero]; exact hprod_zero)
    exact sub_eq_zero.mp hzero
  have hu1 := polyF1_add_polyF2_eq_two_polyF3 (p := p) hp2 u0
  rw [polyF1_eval_neg_inv4 hp hp2, hF2_eq, hF3] at hu1
  linear_combination hu1

end Oeis179524Split

