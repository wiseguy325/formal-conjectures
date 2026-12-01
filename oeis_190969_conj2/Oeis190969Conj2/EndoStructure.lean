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

public import Oeis190969Conj2.EndoPart1

@[expose] public section

namespace Oeis190969Conj2

open Polynomial Finset Oeis190969Conj2.K7

/-! ### Part C3: 2-torsion involution $\tau$, equivariance on `pt`, and reciprocal polynomials -/

noncomputable def aC (c : K7) : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) (C c)

noncomputable def aX : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) X

private lemma aX_ne_zero : aX ≠ 0 := by
  intro h0
  have h1 : (X : Polynomial K7) = 0 := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  exact X_ne_zero h1

private lemma aC_ne_zero {c : K7} (hc : c ≠ 0) : aC c ≠ 0 := by
  intro h0
  have h1 : C c = (0 : Polynomial K7) := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  exact hc (Polynomial.C_eq_zero.mp h1)

/-- Scaled reciprocal polynomial $\mathrm{revSu}(d, P)(X) = \sum_{k=0}^d P_{d-k} (\sqrt{u})^k X^k$. -/
noncomputable def revSu (d : ℕ) (P : Polynomial K7) : Polynomial K7 :=
  ∑ k ∈ Finset.range (d + 1), C (P.coeff (d - k) * suK7 ^ k) * X ^ k

lemma coeff_revSu (d : ℕ) (P : Polynomial K7) (j : ℕ) :
    (revSu d P).coeff j = if j ≤ d then P.coeff (d - j) * suK7 ^ j else 0 := by
  unfold revSu
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (C (P.coeff (d - k) * suK7 ^ k) * X ^ k).coeff j =
        if k = j then P.coeff (d - j) * suK7 ^ j else 0 := by
    intro k _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (d + 1)) j]
  simp [Finset.mem_range]

lemma natDegree_revSu_le (d : ℕ) (P : Polynomial K7) : (revSu d P).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_revSu, if_neg (by omega)]

/-- Ring homomorphism `Polynomial K7 →+* RatFunc K7` sending $X \mapsto 1 / (\sqrt{u} X)$. -/
noncomputable def evalTauPoly : Polynomial K7 →+* RatFunc K7 :=
  Polynomial.eval₂RingHom (algebraMap K7 (RatFunc K7)) ((aC suK7 * aX)⁻¹)

private lemma algebraMap_K7_RatFunc_eq_aC (c : K7) :
    algebraMap K7 (RatFunc K7) c = aC c := by
  simp only [aC, IsScalarTower.algebraMap_apply K7 (Polynomial K7) (RatFunc K7),
    Polynomial.algebraMap_eq]

private lemma evalTauPoly_C (c : K7) : evalTauPoly (C c) = aC c := by
  change Polynomial.eval₂ (algebraMap K7 (RatFunc K7)) ((aC suK7 * aX)⁻¹) (C c) = aC c
  rw [Polynomial.eval₂_C, algebraMap_K7_RatFunc_eq_aC]

private lemma evalTauPoly_X : evalTauPoly X = (aC suK7 * aX)⁻¹ := by
  change Polynomial.eval₂ (algebraMap K7 (RatFunc K7)) ((aC suK7 * aX)⁻¹) X = (aC suK7 * aX)⁻¹
  rw [Polynomial.eval₂_X]

private lemma poly_alg_ne_zero_of_eval_zero_c2 {D : Polynomial K7} (hD : D.eval 0 ≠ 0) :
    algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := by
  intro h0
  have hD0 : D = 0 := RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm)
  rw [hD0, Polynomial.eval_zero] at hD
  exact hD rfl

lemma mul_evalTauPoly_eq_revSu (d : ℕ) (P : Polynomial K7) (hdeg : P.natDegree ≤ d) :
    (aC suK7 * aX) ^ d * evalTauPoly P = algebraMap (Polynomial K7) (RatFunc K7) (revSu d P) := by
  have hP : P = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hP]
  simp only [revSu, map_sum, map_mul, map_pow, evalTauPoly_C, evalTauPoly_X, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : d + 1 - 1 - k = d - k := by omega
  rw [hsub]
  have hne : aC suK7 * aX ≠ 0 := mul_ne_zero (aC_ne_zero suK7_ne_zero) aX_ne_zero
  simp only [aC, aX]
  have hsplit : (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
      algebraMap (Polynomial K7) (RatFunc K7) X) ^ d =
      (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
        algebraMap (Polynomial K7) (RatFunc K7) X) ^ k *
      (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
        algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkd]
  rw [hsplit, inv_pow]
  have hcancel : (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
      algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) *
      ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
        algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero (d - k) hne)
  calc (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) X) ^ k *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C (P.coeff (d - k))) *
          ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
            algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k))⁻¹)
      = algebraMap (Polynomial K7) (RatFunc K7) (C (P.coeff (d - k))) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7)) ^ k *
        (algebraMap (Polynomial K7) (RatFunc K7) X) ^ k *
        ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k) *
          ((algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
            algebraMap (Polynomial K7) (RatFunc K7) X) ^ (d - k))⁻¹) := by ring
    _ = algebraMap (Polynomial K7) (RatFunc K7) (C (P.coeff (d - k))) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7)) ^ k *
        (algebraMap (Polynomial K7) (RatFunc K7) X) ^ k := by rw [hcancel, mul_one]

lemma evalTauPoly_injective : Function.Injective evalTauPoly := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  have hrev := mul_evalTauPoly_eq_revSu P.natDegree P (le_refl _)
  rw [hP, mul_zero] at hrev
  have hrev0 : revSu P.natDegree P = 0 :=
    RatFunc.algebraMap_injective K7 (hrev.symm.trans (map_zero _).symm)
  have hc0 := congrArg (fun Q : Polynomial K7 => Q.coeff 0) hrev0
  rw [coeff_revSu, if_pos (Nat.zero_le _), Nat.sub_zero, pow_zero, mul_one,
    Polynomial.coeff_zero] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hPne hc0

/-- Rational-function involution $\tau : K_7(X) \to K_7(X)$ sending $X \mapsto 1 / (\sqrt{u} X)$. -/
noncomputable def tauRat : RatFunc K7 →+* RatFunc K7 :=
  IsFractionRing.lift evalTauPoly_injective

lemma tauRat_algebraMap (P : Polynomial K7) :
    tauRat (algebraMap (Polynomial K7) (RatFunc K7) P) = evalTauPoly P :=
  IsFractionRing.lift_algebraMap evalTauPoly_injective P

lemma tauRat_aC (c : K7) : tauRat (aC c) = aC c := by
  simp only [aC, tauRat_algebraMap, evalTauPoly_C]

lemma tauRat_aX : tauRat aX = (aC suK7 * aX)⁻¹ := by
  simp only [aX, tauRat_algebraMap, evalTauPoly_X]

lemma tauRat_F_rat : tauRat F_rat = F_rat * ((aC suK7 * aX ^ 2)⁻¹) ^ 2 := by
  have hF : F_rat = (1 - aX ^ 2) * (1 - aC uK7 * aX ^ 2) := by
    simp [F_rat, F_poly, aX, aC]
  have hsu2 : aC suK7 ^ 2 = aC uK7 := by
    simp only [aC, ← map_pow, suK7_sq]
  have hsu_ne : aC suK7 ≠ 0 := aC_ne_zero suK7_ne_zero
  have hX_ne : aX ≠ 0 := aX_ne_zero
  rw [hF, map_mul, map_sub, map_sub, map_one, map_mul, map_pow, tauRat_aX, tauRat_aC]
  field_simp [hsu_ne, hX_ne]
  rw [hsu2]; ring

/-- Ring homomorphism $\tau : \mathrm{QuadF} \to \mathrm{QuadF}$ sending
$X \mapsto 1/(\sqrt{u} X)$ and $y \mapsto -y/(\sqrt{u} X^2)$. -/
noncomputable def tauQuadF : QuadF →+* QuadF where
  toFun q := ⟨tauRat q.c0, tauRat q.c1 * (-(aC suK7 * aX ^ 2)⁻¹)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp [map_add]
    · simp [map_add]; ring
  map_mul' a b := by
    ext
    · simp only [QuadF.mul_c0, map_add, map_mul, tauRat_F_rat]; ring
    · simp only [QuadF.mul_c1, map_add, map_mul]; ring

@[simp] lemma tauQuadF_c0 (q : QuadF) : (tauQuadF q).c0 = tauRat q.c0 := rfl

@[simp] lemma tauQuadF_c1 (q : QuadF) :
    (tauQuadF q).c1 = tauRat q.c1 * (-(aC suK7 * aX ^ 2)⁻¹) := rfl

lemma tauQuadF_ofRat (r : RatFunc K7) :
    tauQuadF (QuadF.ofRat r) = QuadF.ofRat (tauRat r) := by
  ext <;> simp

lemma tauQuadF_uQuadF : tauQuadF uQuadF = uQuadF := by
  simp only [uQuadF, tauQuadF_ofRat]
  exact congrArg QuadF.ofRat (tauRat_aC uK7)

noncomputable def suQuadF : QuadF := QuadF.ofRat (aC suK7)

lemma suQuadF_sq : suQuadF ^ 2 = uQuadF := by
  ext
  · rw [sq, QuadF.mul_c0]
    simp only [suQuadF, uQuadF, aC, QuadF.ofRat_c0, QuadF.ofRat_c1, mul_zero, add_zero]
    rw [← map_mul, ← map_mul, ← sq, suK7_sq]
  · simp [suQuadF, uQuadF, sq]

lemma suQuadF_ne_zero : suQuadF ≠ 0 := by
  intro h0
  exact aC_ne_zero suK7_ne_zero (congrArg QuadF.c0 h0)

/-- The 2-torsion translation $\sigma(X, Y) = (1/(\sqrt{u} X), -Y/(\sqrt{u} X^2))$ in `QuadF`. -/
noncomputable def sigmaQuadF (P : QuadF × QuadF) : QuadF × QuadF :=
  ((suQuadF * P.1)⁻¹, -P.2 / (suQuadF * P.1 ^ 2))

/-- Rational Euler addition on `QuadF × QuadF`. -/
noncomputable def eulerAddQuadF (P Q : QuadF × QuadF) : QuadF × QuadF :=
  let D : QuadF := 1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2
  ((P.1 * Q.2 + Q.1 * P.2) / D,
   (P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
     P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
       2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) / D ^ 2)

lemma eulerAddQuadF_comm (P Q : QuadF × QuadF) : eulerAddQuadF P Q = eulerAddQuadF Q P := by
  apply Prod.ext <;> simp only [eulerAddQuadF] <;> congr 1 <;> ring

lemma addPt_qX (P Q : Pt) : (addPt P Q).qX = (eulerAddQuadF (P.qX, P.qY) (Q.qX, Q.qY)).1 := rfl

lemma addPt_qY (P Q : Pt) : (addPt P Q).qY = (eulerAddQuadF (P.qX, P.qY) (Q.qX, Q.qY)).2 := rfl

lemma tauQuadF_eulerAddQuadF (P Q : QuadF × QuadF) :
    (tauQuadF (eulerAddQuadF P Q).1, tauQuadF (eulerAddQuadF P Q).2) =
      eulerAddQuadF (tauQuadF P.1, tauQuadF P.2) (tauQuadF Q.1, tauQuadF Q.2) := by
  apply Prod.ext
  · simp only [eulerAddQuadF, map_div₀, map_add, map_sub, map_mul, map_pow, map_one,
      tauQuadF_uQuadF]
  · simp only [eulerAddQuadF, map_div₀, map_add, map_sub, map_mul, map_pow, map_one,
      map_ofNat, tauQuadF_uQuadF]

lemma tauQuadF_onePt :
    (tauQuadF onePt.qX, tauQuadF onePt.qY) = sigmaQuadF (onePt.qX, onePt.qY) := by
  have hsuX : suQuadF * onePt.qX = QuadF.ofRat (aC suK7 * aX) := by
    ext <;> simp [suQuadF, onePt, aX]
  have hsuX2 : suQuadF * onePt.qX ^ 2 = QuadF.ofRat (aC suK7 * aX ^ 2) := by
    ext <;> simp [suQuadF, onePt, aX, sq]
  apply Prod.ext
  · dsimp only [sigmaQuadF]
    rw [hsuX, QuadF.inv_ofRat]
    change tauQuadF (QuadF.ofRat aX) = _
    rw [tauQuadF_ofRat, tauRat_aX]
  · dsimp only [sigmaQuadF]
    rw [hsuX2, div_eq_mul_inv, QuadF.inv_ofRat]
    ext
    · simp only [onePt, tauQuadF_c0, QuadF.mul_c0, QuadF.neg_c0, QuadF.y_c0,
        QuadF.ofRat_c0, QuadF.ofRat_c1, map_zero, zero_mul, mul_zero, add_zero, neg_zero]
    · simp only [onePt, tauQuadF_c1, QuadF.mul_c1, QuadF.neg_c0, QuadF.neg_c1, QuadF.y_c0,
        QuadF.y_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, map_one, one_mul, zero_mul, neg_zero,
        zero_add, neg_one_mul]

lemma tauQuadF_phiPt :
    (tauQuadF phiPt.qX, tauQuadF phiPt.qY) = (phiPt.qX, phiPt.qY) := by
  have hsu_ne : aC suK7 ≠ 0 := aC_ne_zero suK7_ne_zero
  have hX_ne : aX ≠ 0 := aX_ne_zero
  have hD_ne : 1 + aC suK7 * aX ^ 2 ≠ 0 := by
    have : 1 + aC suK7 * aX ^ 2 = algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) := by
      simp [aC, aX]
    rw [this]; exact poly_alg_ne_zero_of_eval_zero_c2 (by simp)
  have hD_tau : 1 + aC suK7 * (aC suK7 * aX)⁻¹ ^ 2 =
      (1 + aC suK7 * aX ^ 2) / (aC suK7 * aX ^ 2) := by
    field_simp [hsu_ne, hX_ne]; ring
  have htauX : tauRat (algebraMap (Polynomial K7) (RatFunc K7) (C (-piK7) * X) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2)) =
      algebraMap (Polynomial K7) (RatFunc K7) (C (-piK7) * X) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) := by
    simp only [map_div₀, map_mul, map_add, map_one, map_pow,
      show algebraMap (Polynomial K7) (RatFunc K7) (C (-piK7)) = aC (-piK7) from rfl,
      show algebraMap (Polynomial K7) (RatFunc K7) (C suK7) = aC suK7 from rfl,
      show algebraMap (Polynomial K7) (RatFunc K7) X = aX from rfl,
      tauRat_aC, tauRat_aX, hD_tau]
    field_simp [hsu_ne, hX_ne, hD_ne]
  have htauY : tauRat (algebraMap (Polynomial K7) (RatFunc K7) (1 - C suK7 * X ^ 2) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) ^ 2) *
      (-(aC suK7 * aX ^ 2)⁻¹) =
      algebraMap (Polynomial K7) (RatFunc K7) (1 - C suK7 * X ^ 2) /
      algebraMap (Polynomial K7) (RatFunc K7) (1 + C suK7 * X ^ 2) ^ 2 := by
    simp only [map_div₀, map_sub, map_add, map_mul, map_one, map_pow,
      show algebraMap (Polynomial K7) (RatFunc K7) (C suK7) = aC suK7 from rfl,
      show algebraMap (Polynomial K7) (RatFunc K7) X = aX from rfl,
      tauRat_aC, tauRat_aX, hD_tau]
    field_simp [hsu_ne, hX_ne, hD_ne]
    ring
  apply Prod.ext
  · simp only [phiPt, tauQuadF_ofRat, htauX]
  · ext
    · simp only [phiPt, tauQuadF_c0, QuadF.mul_c0, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0,
        QuadF.y_c1, mul_zero, zero_mul, add_zero, map_zero]
    · simp only [phiPt, tauQuadF_c1, QuadF.mul_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0,
        QuadF.y_c1, mul_one, zero_mul, add_zero]
      exact htauY

lemma sigmaQuadF_neg (P : QuadF × QuadF) :
    sigmaQuadF (-P.1, P.2) = (-(sigmaQuadF P).1, (sigmaQuadF P).2) := by
  apply Prod.ext <;> simp [sigmaQuadF, mul_neg]

/-- Algebraic identity: $\sigma(P) + \sigma(Q) = P + Q$ in `QuadF` (no curve equation needed!). -/
lemma eulerAddQuadF_sigma_both (P Q : QuadF × QuadF)
    (hP : P.1 ≠ 0) (hQ : Q.1 ≠ 0) (_hD : 1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2 ≠ 0) :
    eulerAddQuadF (sigmaQuadF P) (sigmaQuadF Q) = eulerAddQuadF P Q := by
  have hsu : suQuadF ≠ 0 := suQuadF_ne_zero
  have hu : uQuadF ≠ 0 := by rw [← suQuadF_sq]; exact pow_ne_zero 2 hsu
  have hsu2 : suQuadF ^ 2 = uQuadF := suQuadF_sq
  have h1 : 1 - uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * (suQuadF * Q.1)⁻¹ ^ 2 =
      -(1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) / (uQuadF * P.1 ^ 2 * Q.1 ^ 2) := by
    field_simp [hsu, hu, hP, hQ]; rw [← hsu2]; ring
  apply Prod.ext
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    field_simp [hsu, hu, hP, hQ, _hD]
    rw [← hsu2]; ring
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    field_simp [hsu, hu, hP, hQ, _hD]
    rw [← hsu2]; ring

/-- Algebraic identity: $\sigma(P) + Q = \sigma(P + Q)$ in `QuadF` for points on the Jacobi quartic! -/
lemma eulerAddQuadF_sigma_left (P Q : QuadF × QuadF)
    (hcP : P.2 ^ 2 = (1 - P.1 ^ 2) * (1 - uQuadF * P.1 ^ 2))
    (hcQ : Q.2 ^ 2 = (1 - Q.1 ^ 2) * (1 - uQuadF * Q.1 ^ 2))
    (hP : P.1 ≠ 0) (hPQ : P.1 ^ 2 ≠ Q.1 ^ 2)
    (hD : 1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2 ≠ 0)
    (hX3 : P.1 * Q.2 + Q.1 * P.2 ≠ 0) :
    eulerAddQuadF (sigmaQuadF P) Q = sigmaQuadF (eulerAddQuadF P Q) := by
  have hsu : suQuadF ≠ 0 := suQuadF_ne_zero
  have hsu2 : suQuadF ^ 2 = uQuadF := suQuadF_sq
  have hPQ_sub : P.1 ^ 2 - Q.1 ^ 2 ≠ 0 := sub_ne_zero.mpr hPQ
  have h1 : 1 - uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * Q.1 ^ 2 = (P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2 := by
    field_simp [hsu, hP]; rw [← hsu2]; ring
  have hcross : (P.1 * Q.2 - Q.1 * P.2) * (P.1 * Q.2 + Q.1 * P.2) =
      (P.1 ^ 2 - Q.1 ^ 2) * (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) := by
    calc (P.1 * Q.2 - Q.1 * P.2) * (P.1 * Q.2 + Q.1 * P.2)
        = P.1 ^ 2 * Q.2 ^ 2 - Q.1 ^ 2 * P.2 ^ 2 := by ring
      _ = P.1 ^ 2 * ((1 - Q.1 ^ 2) * (1 - uQuadF * Q.1 ^ 2)) -
            Q.1 ^ 2 * ((1 - P.1 ^ 2) * (1 - uQuadF * P.1 ^ 2)) := by rw [hcP, hcQ]
      _ = (P.1 ^ 2 - Q.1 ^ 2) * (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) := by ring
  apply Prod.ext
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    have hL : ((suQuadF * P.1)⁻¹ * Q.2 + Q.1 * (-P.2 / (suQuadF * P.1 ^ 2))) /
        ((P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2) =
        (P.1 * Q.2 - Q.1 * P.2) / (suQuadF * (P.1 ^ 2 - Q.1 ^ 2)) := by
      field_simp [hsu, hP, hPQ_sub]; ring
    have hR : (suQuadF * ((P.1 * Q.2 + Q.1 * P.2) / (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2)))⁻¹ =
        (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) / (suQuadF * (P.1 * Q.2 + Q.1 * P.2)) := by
      field_simp [hsu, hD, hX3]
    rw [hL, hR, div_eq_div_iff (mul_ne_zero hsu hPQ_sub) (mul_ne_zero hsu hX3)]
    linear_combination suQuadF * hcross
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    have hY_poly :
        (-(P.2 * Q.2 * (P.1 ^ 2 + Q.1 ^ 2) +
            P.1 * Q.1 * ((1 + uQuadF) * (P.1 ^ 2 + Q.1 ^ 2) - 2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2)))) *
          (P.1 * Q.2 + Q.1 * P.2) ^ 2 =
        -(P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) * (P.1 ^ 2 - Q.1 ^ 2) ^ 2 := by
      set A1 := P.1 ^ 2 + Q.1 ^ 2
      set B1 := (1 + uQuadF) * A1 - 2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2)
      set A2 := 1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2
      set B2 := (1 + uQuadF) * A2 - 2 * uQuadF * A1
      have hL0 : (-(P.2 * Q.2 * A1 + P.1 * Q.1 * B1)) * (P.1 * Q.2 + Q.1 * P.2) ^ 2 =
          (-P.1 * Q.1 * (2 * P.2 ^ 2 * Q.2 ^ 2 * A1 + B1 * (P.1 ^ 2 * Q.2 ^ 2 + Q.1 ^ 2 * P.2 ^ 2))) +
          (-(A1 * (P.1 ^ 2 * Q.2 ^ 2 + Q.1 ^ 2 * P.2 ^ 2) + 2 * P.1 ^ 2 * Q.1 ^ 2 * B1)) * (P.2 * Q.2) := by
        ring
      have hR0 : -(P.2 * Q.2 * A2 - P.1 * Q.1 * B2) * (P.1 ^ 2 - Q.1 ^ 2) ^ 2 =
          (P.1 * Q.1 * B2 * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) +
          (-A2 * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) * (P.2 * Q.2) := by
        ring
      rw [hL0, hR0, hcP, hcQ]
      simp only [A1, B1, A2, B2]; ring
    have hL : (-P.2 / (suQuadF * P.1 ^ 2) * Q.2 * (1 + uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * Q.1 ^ 2) -
        (suQuadF * P.1)⁻¹ * Q.1 *
          ((1 + uQuadF) * (1 + uQuadF * (suQuadF * P.1)⁻¹ ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * ((suQuadF * P.1)⁻¹ ^ 2 + Q.1 ^ 2))) /
        ((P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2) ^ 2 =
        (-(P.2 * Q.2 * (P.1 ^ 2 + Q.1 ^ 2) +
            P.1 * Q.1 * ((1 + uQuadF) * (P.1 ^ 2 + Q.1 ^ 2) - 2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2)))) /
          (suQuadF * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) := by
      field_simp [hsu, hP, hPQ_sub]; rw [← hsu2]; ring
    have hR : -((P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) / (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2) ^ 2) /
        (suQuadF * ((P.1 * Q.2 + Q.1 * P.2) / (1 - uQuadF * P.1 ^ 2 * Q.1 ^ 2)) ^ 2) =
        -(P.2 * Q.2 * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * ((1 + uQuadF) * (1 + uQuadF * P.1 ^ 2 * Q.1 ^ 2) -
            2 * uQuadF * (P.1 ^ 2 + Q.1 ^ 2))) /
          (suQuadF * (P.1 * Q.2 + Q.1 * P.2) ^ 2) := by
      field_simp [hsu, hD, hX3]
    rw [hL, hR, div_eq_div_iff (mul_ne_zero hsu (pow_ne_zero 2 hPQ_sub))
      (mul_ne_zero hsu (pow_ne_zero 2 hX3))]
    linear_combination suQuadF * hY_poly

/-- Helper: `1 - u * P.qX^2 * Q.qX^2 ≠ 0` for any two `Pt`s (since its PS has constantCoeff 1!). -/
lemma Pt.qD_ne_zero (P Q : Pt) : 1 - uQuadF * P.qX ^ 2 * Q.qX ^ 2 ≠ 0 := by
  intro h0
  have hps : MatchesQuadF (1 - uQuadF * P.qX ^ 2 * Q.qX ^ 2)
      (1 - PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2) :=
    MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul (MatchesQuadF_mul MatchesQuadF_uQuadF (MatchesQuadF_pow P.hX_match 2))
        (MatchesQuadF_pow Q.hX_match 2))
  rw [h0] at hps
  have h1 : (1 - PowerSeries.C uK7 * P.X ^ 2 * Q.X ^ 2 : PowerSeries K7) = 0 :=
    MatchesPS_unique_ps (MatchesQuadF_pure hps rfl) MatchesPS_zero
  have hcc := congrArg PowerSeries.constantCoeff h1
  simp [P.hX0] at hcc

lemma Pt.qX_ne_zero_of_Lu_ne_zero {P : Pt} (h : PowerSeries.subst P.X Lu ≠ 0) : P.qX ≠ 0 := by
  intro h0
  have h1 : P.X = 0 := MatchesPS_unique_ps (MatchesQuadF_pure (h0 ▸ P.hX_match) rfl) MatchesPS_zero
  rw [h1, PowerSeries.subst_zero_of_constantCoeff_zero constantCoeff_Lu] at h
  exact h rfl

lemma Pt.qX_sq_ne_of_Lu_ne {P Q : Pt}
    (hpos : PowerSeries.subst P.X Lu ≠ PowerSeries.subst Q.X Lu)
    (hneg : PowerSeries.subst P.X Lu ≠ -PowerSeries.subst Q.X Lu) :
    P.qX ^ 2 ≠ Q.qX ^ 2 := by
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · have hX : P.X = Q.X := by
      have hm := P.hX_match
      rw [heq] at hm
      -- MatchesQuadF gives PS uniqueness too!
      have hd := MatchesQuadF_sub hm Q.hX_match
      rw [sub_self] at hd
      exact sub_eq_zero.mp (MatchesPS_unique_ps (MatchesQuadF_pure hd rfl) MatchesPS_zero)
    exact hpos (by rw [hX])
  · have hX : P.X = -Q.X := by
      have hm := P.hX_match
      rw [heq] at hm
      have hd := MatchesQuadF_sub hm (MatchesQuadF_neg Q.hX_match)
      rw [sub_self] at hd
      exact sub_eq_zero.mp (MatchesPS_unique_ps (MatchesQuadF_pure hd rfl) MatchesPS_zero)
    exact hneg (by rw [hX, subst_neg_Lu Q.hX0])

private lemma Lu_ne_zero : Lu ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) h0
  simp [Lu, Acoeff_zero] at h1

private lemma C_mul_Lu_ne_zero {c : K7} (hc : c ≠ 0) : PowerSeries.C c * Lu ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) h0
  simp [PowerSeries.coeff_C_mul, Lu, Acoeff_zero] at h1
  exact hc h1

/-- $\tau$ fixes every multiple $b \cdot P_{-\pi}$ for all $b \in \mathbb{Z}$. -/
lemma tauQuadF_zsmulPt_phiPt (b : ℤ) :
    (tauQuadF (zsmulPt b phiPt).qX, tauQuadF (zsmulPt b phiPt).qY) =
      ((zsmulPt b phiPt).qX, (zsmulPt b phiPt).qY) := by
  have hnat : ∀ n : ℕ,
      (tauQuadF (nsmulPt n phiPt).qX, tauQuadF (nsmulPt n phiPt).qY) =
        ((nsmulPt n phiPt).qX, (nsmulPt n phiPt).qY) := by
    intro n
    induction n with
    | zero => ext <;> simp [nsmulPt, zeroPt]
    | succ n ih =>
      change (tauQuadF (addPt (nsmulPt n phiPt) phiPt).qX,
        tauQuadF (addPt (nsmulPt n phiPt) phiPt).qY) =
        ((addPt (nsmulPt n phiPt) phiPt).qX, (addPt (nsmulPt n phiPt) phiPt).qY)
      rw [addPt_qX, addPt_qY, tauQuadF_eulerAddQuadF, ih, tauQuadF_phiPt]
  cases b with
  | ofNat n => exact hnat n
  | negSucc n =>
    change (tauQuadF (-(nsmulPt (n + 1) phiPt).qX), tauQuadF (nsmulPt (n + 1) phiPt).qY) =
      (-(nsmulPt (n + 1) phiPt).qX, (nsmulPt (n + 1) phiPt).qY)
    have h := hnat (n + 1)
    apply Prod.ext
    · dsimp only; rw [map_neg]; exact congrArg (fun p => -p.1) h
    · dsimp only; exact congrArg Prod.snd h

/-- $\tau$ sends $a \cdot P_1$ to $a \cdot P_1$ (if $a$ even) or $\sigma(a \cdot P_1)$ (if $a$ odd). -/
lemma tauQuadF_zsmulPt_onePt (a : ℤ) :
    (tauQuadF (zsmulPt a onePt).qX, tauQuadF (zsmulPt a onePt).qY) =
      if a % 2 = 0 then ((zsmulPt a onePt).qX, (zsmulPt a onePt).qY)
      else sigmaQuadF ((zsmulPt a onePt).qX, (zsmulPt a onePt).qY) := by
  have hone_ne : onePt.qX ≠ 0 :=
    Pt.qX_ne_zero_of_Lu_ne_zero (by rw [subst_Lu_onePt]; exact Lu_ne_zero)
  have hnat : ∀ n : ℕ,
      (tauQuadF (nsmulPt n onePt).qX, tauQuadF (nsmulPt n onePt).qY) =
        if n % 2 = 0 then ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
        else sigmaQuadF ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY) := by
    intro n
    induction n with
    | zero => ext <;> simp [nsmulPt, zeroPt]
    | succ n ih =>
      change (tauQuadF (addPt (nsmulPt n onePt) onePt).qX,
        tauQuadF (addPt (nsmulPt n onePt) onePt).qY) =
        if (n + 1) % 2 = 0 then ((addPt (nsmulPt n onePt) onePt).qX, (addPt (nsmulPt n onePt) onePt).qY)
        else sigmaQuadF ((addPt (nsmulPt n onePt) onePt).qX, (addPt (nsmulPt n onePt) onePt).qY)
      rw [addPt_qX, addPt_qY, tauQuadF_eulerAddQuadF, ih, tauQuadF_onePt]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        rw [if_pos hn, if_neg hn1]
        have hPQ : onePt.qX ^ 2 ≠ (nsmulPt n onePt).qX ^ 2 := by
          apply Pt.qX_sq_ne_of_Lu_ne
          · rw [subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
            intro heq
            have h0 : PowerSeries.C ((1 : K7) - (n : K7)) * Lu = 0 := by
              rw [map_sub, map_one]; linear_combination heq
            have hne : (1 : K7) - (n : K7) ≠ 0 := by
              intro h1
              have h2 : (1 : ℕ) = n := Nat.cast_injective (sub_eq_zero.mp h1)
              omega
            exact C_mul_Lu_ne_zero hne h0
          · rw [subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
            intro heq
            have h0 : PowerSeries.C (((n + 1 : ℕ) : K7)) * Lu = 0 := by
              rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; linear_combination heq
            exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h0
        have hX3 : onePt.qX * (nsmulPt n onePt).qY + (nsmulPt n onePt).qX * onePt.qY ≠ 0 := by
          have hadd_ne : (addPt onePt (nsmulPt n onePt)).qX ≠ 0 := by
            apply Pt.qX_ne_zero_of_Lu_ne_zero
            rw [subst_Lu_addPt, subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
            have heq : Lu + PowerSeries.C (n : K7) * Lu = PowerSeries.C ((n + 1 : ℕ) : K7) * Lu := by
              rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
            rw [heq]
            exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
          intro h0
          apply hadd_ne
          change (onePt.qX * (nsmulPt n onePt).qY + (nsmulPt n onePt).qX * onePt.qY) / _ = 0
          rw [h0, zero_div]
        rw [eulerAddQuadF_comm,
          eulerAddQuadF_sigma_left (onePt.qX, onePt.qY) ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
            onePt.qcurve (nsmulPt n onePt).qcurve hone_ne hPQ (Pt.qD_ne_zero onePt (nsmulPt n onePt)) hX3,
          eulerAddQuadF_comm]
      · have hn1 : (n + 1) % 2 = 0 := by omega
        rw [if_neg hn, if_pos hn1]
        have hn_ne : (nsmulPt n onePt).qX ≠ 0 := by
          apply Pt.qX_ne_zero_of_Lu_ne_zero
          rw [subst_Lu_nsmulPt, subst_Lu_onePt]
          exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        exact eulerAddQuadF_sigma_both ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
          (onePt.qX, onePt.qY) hn_ne hone_ne (Pt.qD_ne_zero (nsmulPt n onePt) onePt)
  cases a with
  | ofNat n =>
    have hmod : (Int.ofNat n % 2 = 0) ↔ (n % 2 = 0) := by
      change (n : ℤ) % 2 = 0 ↔ n % 2 = 0; omega
    simpa only [zsmulPt, hmod] using hnat n
  | negSucc n =>
    have hmod : ((Int.negSucc n) % 2 = 0) ↔ ((n + 1) % 2 = 0) := by
      rw [Int.negSucc_eq]; omega
    have h := hnat (n + 1)
    change (tauQuadF (-(nsmulPt (n + 1) onePt).qX), tauQuadF (nsmulPt (n + 1) onePt).qY) =
      if Int.negSucc n % 2 = 0 then (-(nsmulPt (n + 1) onePt).qX, (nsmulPt (n + 1) onePt).qY)
      else sigmaQuadF (-(nsmulPt (n + 1) onePt).qX, (nsmulPt (n + 1) onePt).qY)
    simp only [hmod]
    by_cases hn : (n + 1) % 2 = 0
    · rw [if_pos hn] at h ⊢
      apply Prod.ext
      · dsimp only; rw [map_neg]; exact congrArg (fun p => -p.1) h
      · dsimp only; exact congrArg Prod.snd h
    · rw [if_neg hn] at h ⊢
      rw [sigmaQuadF_neg ((nsmulPt (n + 1) onePt).qX, (nsmulPt (n + 1) onePt).qY)]
      apply Prod.ext
      · dsimp only; rw [map_neg]; exact congrArg (fun p => -p.1) h
      · dsimp only; exact congrArg Prod.snd h

private lemma int_sub_mul_piK7_ne_zero {a b : ℤ} (ha : a % 2 ≠ 0) :
    (a : K7) - (b : K7) * piK7 ≠ 0 := by
  intro h0
  have him := congrArg QuadNeg7.im h0
  simp only [QuadNeg7.sub_im, QuadNeg7.intCast_im, QuadNeg7.mul_im, QuadNeg7.intCast_re,
    QuadNeg7.zero_im, piK7, zero_mul, add_zero, zero_sub, neg_eq_zero] at him
  have hb0 : b = 0 := by
    have : (b : ℚ) = 0 := by linarith
    exact Int.cast_eq_zero.mp this
  subst hb0
  have hre := congrArg QuadNeg7.re h0
  simp only [Int.cast_zero, zero_mul, sub_zero, QuadNeg7.intCast_re, QuadNeg7.zero_re] at hre
  have ha0 : a = 0 := Int.cast_eq_zero.mp hre
  omega

/-- For odd $a$ and even $b$, the rational $X$-coordinate $r = X(\mathrm{pt}(a, b)) \in K_7(X)$
satisfies $\tau(r) = 1 / (\sqrt{u} \cdot r)$. -/
lemma tauRat_pt_of_odd_even {a b : ℤ} (ha : a % 2 ≠ 0) (hb : b % 2 = 0) :
    tauRat (pt a b).qX.c0 = (aC suK7 * (pt a b).qX.c0)⁻¹ := by
  set P := zsmulPt a onePt
  set Q := zsmulPt b phiPt
  have htauP := tauQuadF_zsmulPt_onePt a
  rw [if_neg ha] at htauP
  have htauQ := tauQuadF_zsmulPt_phiPt b
  have hP_ne : P.qX ≠ 0 := by
    apply Pt.qX_ne_zero_of_Lu_ne_zero
    rw [subst_Lu_zsmulPt, subst_Lu_onePt]
    exact C_mul_Lu_ne_zero (Int.cast_ne_zero.mpr (by omega))
  have hPQ : P.qX ^ 2 ≠ Q.qX ^ 2 := by
    apply Pt.qX_sq_ne_of_Lu_ne
    · rw [subst_Lu_zsmulPt, subst_Lu_onePt, subst_Lu_zsmulPt, subst_Lu_phiPt]
      intro heq
      have h0 : PowerSeries.C ((a : K7) - (-b : ℤ) * piK7) * Lu = 0 := by
        simp only [Int.cast_neg, neg_mul, sub_neg_eq_add, map_add, map_mul, map_neg] at heq ⊢
        linear_combination heq
      exact C_mul_Lu_ne_zero (int_sub_mul_piK7_ne_zero ha) h0
    · rw [subst_Lu_zsmulPt, subst_Lu_onePt, subst_Lu_zsmulPt, subst_Lu_phiPt]
      intro heq
      have h0 : PowerSeries.C ((a : K7) - (b : K7) * piK7) * Lu = 0 := by
        simp only [map_sub, map_mul, map_neg] at heq ⊢
        linear_combination heq
      exact C_mul_Lu_ne_zero (int_sub_mul_piK7_ne_zero ha) h0
  have hX3 : P.qX * Q.qY + Q.qX * P.qY ≠ 0 := by
    have hpt_ne : (pt a b).qX ≠ 0 := by
      apply Pt.qX_ne_zero_of_Lu_ne_zero
      rw [subst_Lu_pt]
      exact C_mul_Lu_ne_zero (int_sub_mul_piK7_ne_zero ha)
    intro h0
    apply hpt_ne
    change (P.qX * Q.qY + Q.qX * P.qY) / _ = 0
    rw [h0, zero_div]
  have htau_pt : (tauQuadF (pt a b).qX, tauQuadF (pt a b).qY) =
      sigmaQuadF ((pt a b).qX, (pt a b).qY) := by
    change (tauQuadF (addPt P Q).qX, tauQuadF (addPt P Q).qY) =
      sigmaQuadF ((addPt P Q).qX, (addPt P Q).qY)
    rw [addPt_qX, addPt_qY, tauQuadF_eulerAddQuadF, htauP, htauQ]
    exact eulerAddQuadF_sigma_left (P.qX, P.qY) (Q.qX, Q.qY) P.qcurve Q.qcurve
      hP_ne hPQ (Pt.qD_ne_zero P Q) hX3
  have hXeq : tauQuadF (pt a b).qX = (suQuadF * (pt a b).qX)⁻¹ :=
    congrArg Prod.fst htau_pt
  have hc1 : (pt a b).qX.c1 = 0 := pt_qX_c1_eq_zero_of_odd_add (by omega)
  have hqX : (pt a b).qX = QuadF.ofRat (pt a b).qX.c0 := by ext <;> simp [hc1]
  rw [hqX, tauQuadF_ofRat, suQuadF, ← map_mul, QuadF.inv_ofRat] at hXeq
  exact congrArg QuadF.c0 hXeq

/-- Helper: sign-flip automorphism `f(x) ↦ f(-x)` on `PowerSeries K7`. -/
noncomputable def negX_ps (f : PowerSeries K7) : PowerSeries K7 :=
  PowerSeries.mk fun n => (-1 : K7) ^ n * PowerSeries.coeff n f

private lemma negX_ps_mul (f g : PowerSeries K7) :
    negX_ps (f * g) = negX_ps f * negX_ps g := by
  apply PowerSeries.ext
  intro n
  simp only [negX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  rw [← hsum, pow_add]; ring

private lemma negX_ps_of_odd {f : PowerSeries K7} (hf : isOddPS f) : negX_ps f = -f := by
  apply PowerSeries.ext
  intro n
  simp only [negX_ps, PowerSeries.coeff_mk, map_neg]
  by_cases hn : n % 2 = 0
  · rw [hf n hn, mul_zero, neg_zero]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_one_mul]

private lemma negX_ps_poly (Q : Polynomial K7) :
    negX_ps (Q : PowerSeries K7) = ((Q.comp (-X) : Polynomial K7) : PowerSeries K7) := by
  apply PowerSeries.ext
  intro n
  simp only [negX_ps, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  induction Q using Polynomial.induction_on' with
  | add P R ihP ihR =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, mul_add, ihP, ihR]
  | monomial k c =>
    rw [Polynomial.monomial_comp]
    have hpow : (-X : Polynomial K7) ^ k = C ((-1 : K7) ^ k) * X ^ k := by
      rw [show (-X : Polynomial K7) = C (-1 : K7) * X by simp, mul_pow, ← map_pow]
    rw [hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_monomial, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hkn : n = k
    · subst hkn; simp [mul_comm]
    · simp [hkn, Ne.symm hkn]

/-- **Structural theorem for the $\bar{\varpi}$-isogeny rational function $X_{\bar{\varpi}} = N / D$:**
for an odd prime $p = x^2 + 7 y^2$, $a = x + y$, $b = 2y$, the coprime fraction $N / D$
satisfies $\deg N = p$, $\deg D \le p - 1$, $D(0) \neq 0$, $D \cdot g = N$,
$N_p = \pm (\sqrt{u})^h D_0$, and $D_j = (D_0 / N_p) (\sqrt{u})^j N_{p - j}$ for all $j \le p$. -/
lemma pt_wbar_poly_structure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) :
    let h := p / 2
    let a := x + y
    let b := 2 * y
    let r := (pt a b).qX.c0
    let N := r.num
    let D := r.denom
    D.eval 0 ≠ 0 ∧
    (D : PowerSeries K7) * (pt a b).X = (N : PowerSeries K7) ∧
    N.natDegree = p ∧
    D.natDegree ≤ p - 1 ∧
    (N.coeff p = suK7 ^ h * D.coeff 0 ∨ N.coeff p = -(suK7 ^ h * D.coeff 0)) ∧
    ∀ j ≤ p, D.coeff j = (D.coeff 0 / N.coeff p) * suK7 ^ j * N.coeff (p - j) := by
  intro h a b r N D
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have ha_odd : a % 2 ≠ 0 := by
    have hsq : a ^ 2 = (p : ℤ) + 2 * (x * y - 3 * y ^ 2) := by
      simp only [a]; linear_combination hxy
    intro hev
    have h2dvd : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero hev
    obtain ⟨k, hk⟩ := h2dvd
    have hp_ev : (p : ℤ) % 2 = 0 := by
      have : (p : ℤ) = 2 * (2 * k ^ 2 - (x * y - 3 * y ^ 2)) := by
        rw [hk] at hsq; linear_combination -hsq
      omega
    omega
  have hb_even : b % 2 = 0 := by simp only [b]; omega
  have hab_odd : (a + b) % 2 ≠ 0 := by omega
  have hc1 : (pt a b).qX.c1 = 0 := pt_qX_c1_eq_zero_of_odd_add hab_odd
  have hr_match : MatchesPS r (pt a b).X := MatchesQuadF_pure (pt a b).hX_match hc1
  obtain ⟨hD0, hDg⟩ := MatchesPS_num_denom hr_match
  have hcop : IsCoprime N D := r.isCoprime_num_denom
  have hD_ne : D ≠ 0 := r.denom_ne_zero
  -- Step 1: max (deg N) (deg D) = p via rfHeight_pt_exact!
  have hmax_deg : max N.natDegree D.natDegree = p := by
    have hsq_eq : (pt a b).sqRat = algebraMap (Polynomial K7) (RatFunc K7) (N ^ 2) /
        algebraMap (Polynomial K7) (RatFunc K7) (D ^ 2) := by
      have h1 : (pt a b).sqRat = r ^ 2 := by
        simp only [Pt.sqRat, r, sq, QuadF.mul_c0, hc1, mul_zero, add_zero]
      rw [h1, ← RatFunc.num_div_denom r, div_pow, map_pow, map_pow]
    have hcop2 : IsCoprime (N ^ 2) (D ^ 2) := (hcop.pow_left).pow_right
    have hh1 : rfHeight (pt a b).sqRat = max (N ^ 2).natDegree (D ^ 2).natDegree := by
      rw [hsq_eq, rfHeight_div_of_isCoprime (pow_ne_zero 2 hD_ne) hcop2]
    have hdegN2 : (N ^ 2).natDegree = 2 * N.natDegree := Polynomial.natDegree_pow N 2
    have hdegD2 : (D ^ 2).natDegree = 2 * D.natDegree := Polynomial.natDegree_pow D 2
    have hnorm : a ^ 2 - a * b + 2 * b ^ 2 = (p : ℤ) := by
      simp only [a, b]; linear_combination hxy
    have hh2 := rfHeight_pt_exact a b
    rw [hnorm, hh1, hdegN2, hdegD2] at hh2
    omega
  -- Step 2: D is even and N is odd => D.natDegree ≠ p => deg N = p, deg D ≤ p - 1!
  have hND_par : D.comp (-X) = D ∧ N.comp (-X) = -N := by
    have hflip := congrArg negX_ps hDg
    rw [negX_ps_mul, negX_ps_of_odd (pt a b).hX_odd, negX_ps_poly, negX_ps_poly] at hflip
    have hcross_ps : ((D.comp (-X) * (-N) : Polynomial K7) : PowerSeries K7) =
        ((N.comp (-X) * D : Polynomial K7) : PowerSeries K7) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_neg]
      calc (D.comp (-X) : PowerSeries K7) * -(N : PowerSeries K7)
          = (D.comp (-X) : PowerSeries K7) * -((D : PowerSeries K7) * (pt a b).X) := by rw [← hDg]
        _ = ((D.comp (-X) : PowerSeries K7) * -(pt a b).X) * (D : PowerSeries K7) := by ring
        _ = (N.comp (-X) : PowerSeries K7) * (D : PowerSeries K7) := by rw [hflip]
    have hcross : D.comp (-X) * (-N) = N.comp (-X) * D := Polynomial.coe_injective K7 hcross_ps
    have hD_dvd_Dm : D ∣ D.comp (-X) := by
      have hdvd : D ∣ (-N) * D.comp (-X) := ⟨N.comp (-X), by linear_combination hcross⟩
      exact (hcop.symm.neg_right).dvd_of_dvd_mul_left hdvd
    have hDm_deg : (D.comp (-X)).natDegree = D.natDegree := by
      have h1 : (D.comp (-X)).natDegree ≤ D.natDegree := by
        simpa using Polynomial.natDegree_comp_le (p := D) (q := -X)
      have h2 : D.natDegree ≤ (D.comp (-X)).natDegree := by
        have hcomp : (D.comp (-X)).comp (-X) = D := by
          rw [Polynomial.comp_assoc]; simp
        conv_lhs => rw [← hcomp]
        simpa using Polynomial.natDegree_comp_le (p := D.comp (-X)) (q := -X)
      omega
    obtain ⟨Q, hQ⟩ := hD_dvd_Dm
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ
      have := congrArg (Polynomial.eval 0) hQ
      simp [Polynomial.eval_comp] at this
      exact hD0 this
    have hQ_deg : Q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [hDm_deg, Polynomial.natDegree_mul hD_ne hQ_ne] at hdeg
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg] at hQ
    have hQ0 : Q.coeff 0 = 1 := by
      have hev := congrArg (Polynomial.eval 0) hQ
      simp only [Polynomial.eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C] at hev
      exact mul_left_cancel₀ hD0 (by linear_combination -hev)
    rw [hQ0, map_one, mul_one] at hQ
    refine ⟨hQ, ?_⟩
    have hN_eq : D * (N.comp (-X) + N) = 0 := by
      rw [hQ] at hcross; linear_combination -hcross
    have hN_sum : N.comp (-X) + N = 0 := (mul_eq_zero.mp hN_eq).resolve_left hD_ne
    exact eq_neg_of_add_eq_zero_left hN_sum
  have hD_odd_zero : ∀ k, k % 2 = 1 → D.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun Q : Polynomial K7 => Q.coeff k) hND_par.1
    have hc : (D.comp (-X)).coeff k = (-1 : K7) ^ k * D.coeff k := by
      have hps := congrArg (PowerSeries.coeff k) (negX_ps_poly D)
      simpa [negX_ps] using hps.symm
    rw [hc, Odd.neg_one_pow (Nat.odd_iff.mpr hk), neg_one_mul] at h
    have h2 : (2 : K7) * D.coeff k = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_K7
  have hD_deg_ne_p : D.natDegree ≠ p := by
    intro hDp
    have hlc : D.coeff p ≠ 0 := by rw [← hDp]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    exact hlc (hD_odd_zero p hodd_p)
  have hN_deg : N.natDegree = p := by omega
  have hD_deg : D.natDegree ≤ p - 1 := by omega
  -- Step 3: Reciprocal identity via tauRat_pt_of_odd_even!
  have htau := tauRat_pt_of_odd_even ha_odd hb_even
  have haD_ne : algebraMap (Polynomial K7) (RatFunc K7) D ≠ 0 := poly_alg_ne_zero_of_eval_zero_c2 hD0
  have hN_ne : N ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hN_deg; exact hp.ne_zero hN_deg.symm
  have haN_ne : algebraMap (Polynomial K7) (RatFunc K7) N ≠ 0 := by
    intro h0; exact hN_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hsuX_ne : (aC suK7 * aX) ^ p ≠ 0 :=
    pow_ne_zero p (mul_ne_zero (aC_ne_zero suK7_ne_zero) aX_ne_zero)
  have hrevD_ne : revSu p D ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q : Polynomial K7 => Q.coeff p) h0
    rw [coeff_revSu, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero] at hc
    exact mul_ne_zero hD0 (pow_ne_zero p suK7_ne_zero) hc
  have harevD_ne : algebraMap (Polynomial K7) (RatFunc K7) (revSu p D) ≠ 0 := by
    intro h0; exact hrevD_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hcross_rev : C suK7 * N * revSu p N = D * revSu p D := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul]
    have hr_nd : r = algebraMap (Polynomial K7) (RatFunc K7) N /
        algebraMap (Polynomial K7) (RatFunc K7) D := (RatFunc.num_div_denom r).symm
    change tauRat r = (aC suK7 * r)⁻¹ at htau
    rw [hr_nd, map_div₀, tauRat_algebraMap, tauRat_algebraMap] at htau
    have htau_rev : evalTauPoly N / evalTauPoly D =
        algebraMap (Polynomial K7) (RatFunc K7) (revSu p N) /
        algebraMap (Polynomial K7) (RatFunc K7) (revSu p D) := by
      rw [← mul_evalTauPoly_eq_revSu p N (le_of_eq hN_deg),
          ← mul_evalTauPoly_eq_revSu p D (by omega)]
      rw [mul_div_mul_left _ _ hsuX_ne]
    rw [htau_rev, mul_div_assoc', inv_div] at htau
    have hsuN_ne : aC suK7 * algebraMap (Polynomial K7) (RatFunc K7) N ≠ 0 :=
      mul_ne_zero (aC_ne_zero suK7_ne_zero) haN_ne
    have h1 := (div_eq_div_iff harevD_ne hsuN_ne).mp htau
    change algebraMap (Polynomial K7) (RatFunc K7) (revSu p N) *
        (algebraMap (Polynomial K7) (RatFunc K7) (C suK7) *
          algebraMap (Polynomial K7) (RatFunc K7) N) =
      algebraMap (Polynomial K7) (RatFunc K7) D *
        algebraMap (Polynomial K7) (RatFunc K7) (revSu p D) at h1
    linear_combination h1
  have hN_dvd_revD : N ∣ revSu p D := by
    have hdvd : N ∣ D * revSu p D := ⟨C suK7 * revSu p N, by linear_combination -hcross_rev⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨Q, hQ⟩ := hN_dvd_revD
  have hrevD_deg : (revSu p D).natDegree = p := by
    apply le_antisymm (natDegree_revSu_le p D)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_revSu, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    exact mul_ne_zero hD0 (pow_ne_zero p suK7_ne_zero)
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hrevD_ne hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hrevD_deg, Polynomial.natDegree_mul hN_ne hQ_ne, hN_deg] at hd
    omega
  set lam : K7 := Q.coeff 0
  have hQ_C : Q = C lam := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  rw [hQ_C, mul_comm] at hQ
  have hrevN_eq : C suK7 * revSu p N = C lam * D := by
    apply mul_left_cancel₀ hN_ne
    calc N * (C suK7 * revSu p N) = C suK7 * N * revSu p N := by ring
      _ = D * revSu p D := hcross_rev
      _ = D * (C lam * N) := by rw [hQ]
      _ = N * (C lam * D) := by ring
  have hrel_p : D.coeff 0 * suK7 ^ p = lam * N.coeff p := by
    have hc := congrArg (fun P : Polynomial K7 => P.coeff p) hQ
    rw [coeff_revSu, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_C_mul] at hc
    exact hc
  have hrel_0 : suK7 * N.coeff p = lam * D.coeff 0 := by
    have hc := congrArg (fun P : Polynomial K7 => P.coeff 0) hrevN_eq
    rw [Polynomial.coeff_C_mul, coeff_revSu, if_pos (Nat.zero_le p), Nat.sub_zero, pow_zero,
      mul_one, Polynomial.coeff_C_mul] at hc
    exact hc
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hNp_ne : N.coeff p ≠ 0 := by rw [← hN_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hN_ne
  have hNp_sq : (N.coeff p) ^ 2 = (suK7 ^ h * D.coeff 0) ^ 2 := by
    have hlam_eq : suK7 * (N.coeff p) ^ 2 = suK7 ^ p * (D.coeff 0) ^ 2 := by
      calc suK7 * (N.coeff p) ^ 2 = (suK7 * N.coeff p) * N.coeff p := by ring
        _ = (lam * D.coeff 0) * N.coeff p := by rw [hrel_0]
        _ = (lam * N.coeff p) * D.coeff 0 := by ring
        _ = (D.coeff 0 * suK7 ^ p) * D.coeff 0 := by rw [← hrel_p]
        _ = suK7 ^ p * (D.coeff 0) ^ 2 := by ring
    have hp_pow : suK7 ^ p = suK7 * (suK7 ^ h) ^ 2 := by
      rw [← h2h, pow_add, pow_one, mul_comm 2 h, pow_mul, mul_comm]
    rw [hp_pow] at hlam_eq
    apply mul_left_cancel₀ suK7_ne_zero
    linear_combination hlam_eq
  have hNp_sign : N.coeff p = suK7 ^ h * D.coeff 0 ∨ N.coeff p = -(suK7 ^ h * D.coeff 0) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hNp_sq
  have hDj : ∀ j ≤ p, D.coeff j = (D.coeff 0 / N.coeff p) * suK7 ^ j * N.coeff (p - j) := by
    intro j hj
    have hc := congrArg (fun P : Polynomial K7 => P.coeff j) hrevN_eq
    rw [Polynomial.coeff_C_mul, coeff_revSu, if_pos hj, Polynomial.coeff_C_mul] at hc
    have hlam : lam = suK7 * N.coeff p / D.coeff 0 := by
      rw [eq_div_iff hD0_c]; exact hrel_0.symm
    rw [hlam] at hc
    have hsuNp : suK7 * N.coeff p ≠ 0 := mul_ne_zero suK7_ne_zero hNp_ne
    apply mul_left_cancel₀ hsuNp
    field_simp [hD0_c, hNp_ne] at hc ⊢
    linear_combination -hc
  exact ⟨hD0, hDg, hN_deg, hD_deg, hNp_sign, hDj⟩

end Oeis190969Conj2
