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

public import Oeis179524Split.CurveEA

/-!
# Galois-Twisted Formal Group Climax for Conjectures 1 and 2 of OEIS A179524

This module finishes the proofs of both split-prime supercongruences for OEIS A179524:
- **Part 1:** The Galois involution $\sigma = \mathrm{conj}_i \circ \mathrm{conj}_{\sqrt{5}}$
  on $K = \mathbb{Q}(\sqrt{5}, i)$ (which fixes $i\sqrt{5}$ and swaps $A \leftrightarrow \bar{A}$),
  the twisted split place `P.twist`, and the product identities linking `aCoeff`, `bCoeff` to
  `polyC p n (-1/4)` in `ZMod (p ^ 2)`.
- **Part 2:** The $2$-torsion involution $\tau$ on $E_A$ and $E'_B$ over `QuadSA`, `HasTau`
  tracking the Klein $4$-group action on `Pt C`, and exact polynomial reciprocity for
  `pt1 x y` and `pt2 a b` (giving exact leading-ratio norms under $\sigma$ with zero sign ambiguity).
- **Part 3:** Unified formal-group climax over any `P : SplitPlace p`: primitive scaling of
  $(N, D)$ via `K_factor_p`, mod-$\mathfrak{P}$ and mod-$\mathfrak{P}^2$ coefficient vanishing of
  $g(z)$ and $g(z)^d$, and simultaneous $[z^p]$ and $[z^{p^2}]$ extractions.
- **Part 4:** Multiplying `P` and `P.twist` and feeding into `master_reduction_of_Ch_CN` to prove
  both `conjecture1_proof` ($p \equiv 1, 9 \pmod{20}$) and `conjecture2_proof` ($p \equiv 3, 7 \pmod{20}$).
-/

@[expose] public section

namespace Oeis179524Split

open Polynomial Finset

/-! ### Part 1: Galois Twist $\sigma$ ($\sqrt{5} \mapsto -\sqrt{5}, i \mapsto -i$) and `SplitPlace.twist` -/

/-- Ring automorphism $\sigma = \mathrm{conj}_i \circ \mathrm{conj}_{\sqrt{5}}$ on `OK`. -/
def sigma5iOK : OK →+* OK := conjIOK.comp conj5OK

/-- Ring automorphism $\sigma = \mathrm{conj}_i \circ \mathrm{conj}_{\sqrt{5}}$ on `K`. -/
noncomputable def sigma5iK : K →+* K := conjIK.comp conj5K

lemma sigma5iK_toK (a : OK) : sigma5iK (OK.toK a) = OK.toK (sigma5iOK a) := by
  ext <;> simp [sigma5iK, sigma5iOK, conjIK, conj5K, conjIOK, conj5OK, QuadI.conj, Quad5.conj, OK.toK]

lemma sigma5iOK_invol (a : OK) : sigma5iOK (sigma5iOK a) = a := by
  ext <;> simp [sigma5iOK, conjIOK, conj5OK, QuadI.conj, Quad5.conj]

lemma sigma5iK_invol (z : K) : sigma5iK (sigma5iK z) = z := by
  ext <;> simp [sigma5iK, conjIK, conj5K, QuadI.conj, Quad5.conj]

lemma sigma5iK_AK : sigma5iK AK = AbarK := by
  simp [sigma5iK, conj5K_AK, conjIK_AbarK]

lemma sigma5iK_AbarK : sigma5iK AbarK = AK := by
  simp [sigma5iK, conj5K_AbarK, conjIK_AK]

lemma sigma5iK_iK : sigma5iK iK = -iK := by
  simp [sigma5iK, conj5K_iK, conjIK_iK]

lemma sigma5iK_s5K : sigma5iK s5K = -s5K := by
  simp [sigma5iK, conj5K_s5K, conjIK_s5K]

lemma sigma5iK_ratToK (q : ℚ) : sigma5iK (ratToK q) = ratToK q := by
  ext <;> simp [sigma5iK, conjIK, conj5K, QuadI.conj, Quad5.conj, ratToK, QuadI.toQuadI, Quad5.toQuad]

lemma sigma5iOK_wbarOK (x y : ℤ) : sigma5iOK (wbarOK x y) = wbarOK x y := by
  ext <;> simp [sigma5iOK, conjIOK, conj5OK, QuadI.conj, Quad5.conj, wbarOK]

lemma sigma5iOK_wconjOK (x y : ℤ) : sigma5iOK (wconjOK x y) = wconjOK x y := by
  ext <;> simp [sigma5iOK, conjIOK, conj5OK, QuadI.conj, Quad5.conj, wconjOK]

/-- Twisting a `SplitPlace p` by $\sigma$ keeps `F1`, `R2`, `proj`, `wbarOK`, and `wconjOK` fixed
while swapping $A \leftrightarrow \bar{A}$. -/
abbrev SplitPlace.twist {p : ℕ} [Fact p.Prime] (P : SplitPlace p) : SplitPlace p where
  F1 := P.F1
  R2 := P.R2
  ev1 := P.ev1.comp sigma5iOK
  ev2 := P.ev2.comp sigma5iOK
  proj := P.proj
  proj_ev2 := fun a => P.proj_ev2 (sigma5iOK a)
  proj_eq_zero_iff := P.proj_eq_zero_iff
  isUnit_of_proj_ne_zero := P.isUnit_of_proj_ne_zero
  p_sq_zero := P.p_sq_zero
  p_mul_cancel := P.p_mul_cancel
  u0 := sigma5iOK P.u0
  ev1_u0_ne := by simpa [sigma5iOK_invol] using P.ev1_u0_ne
  dvd_mul_u0 := fun a ha => by
    obtain ⟨b, hb⟩ := P.dvd_mul_u0 (sigma5iOK a) ha
    refine ⟨sigma5iOK b, ?_⟩
    have h := congrArg sigma5iOK hb
    simpa [map_mul, map_natCast, sigma5iOK_invol] using h
  evM_bound := fun a ha => by
    have ha' : sigma5iOK a ≠ 0 := fun h0 => ha (by rw [← sigma5iOK_invol a, h0, map_zero])
    obtain ⟨M, hM⟩ := P.evM_bound (sigma5iOK a) ha'
    refine ⟨M, fun e b u hu heq => ?_⟩
    have h := congrArg sigma5iOK heq
    simp only [map_mul, map_pow, map_natCast] at h
    exact hM e (sigma5iOK b) (sigma5iOK u) hu h

lemma isPInt_twist_of_sigma5iK {p : ℕ} [Fact p.Prime] (P : SplitPlace p) {z : K}
    (hz : isPInt P (sigma5iK z)) : isPInt P.twist z := by
  rcases hz with ⟨a, b, hb, hdiv⟩
  refine ⟨sigma5iOK a, sigma5iOK b, ?_, ?_⟩
  · change P.ev1 (sigma5iOK (sigma5iOK b)) ≠ 0
    rwa [sigma5iOK_invol]
  · have h := congrArg sigma5iK hdiv
    rw [sigma5iK_invol, map_div₀, sigma5iK_toK, sigma5iK_toK] at h
    exact h

lemma isPInt_sigma5iK_of_twist {p : ℕ} [Fact p.Prime] (P : SplitPlace p) {z : K}
    (hz : isPInt P.twist z) : isPInt P (sigma5iK z) := by
  rcases hz with ⟨a, b, hb, rfl⟩
  refine ⟨sigma5iOK a, sigma5iOK b, hb, ?_⟩
  rw [map_div₀, sigma5iK_toK, sigma5iK_toK]

lemma toR2_twist {p : ℕ} [Fact p.Prime] (P : SplitPlace p) {z : K}
    (hz : isPInt P.twist z) (hz' : isPInt P (sigma5iK z)) :
    toR2 P.twist z hz = toR2 P (sigma5iK z) hz' := by
  rcases hz with ⟨a, b, hb, rfl⟩
  have h1 := toR2_eq_of_eq P.twist ⟨a, b, hb, rfl⟩ hb rfl
  have h2 := toR2_eq_of_eq P hz' (a := sigma5iOK a) (b := sigma5iOK b) hb
    (by rw [map_div₀, sigma5iK_toK, sigma5iK_toK])
  have hu : IsUnit (P.ev2 (sigma5iOK b)) := P.isUnit_of_proj_ne_zero _ (by rwa [P.proj_ev2])
  apply hu.mul_right_cancel
  exact h1.trans h2.symm

lemma sigma5iK_aCoeff (n : ℕ) : sigma5iK (aCoeff n) = (cPoly n).eval₂ ratToK AbarK := by
  unfold aCoeff
  rw [Polynomial.hom_eval₂, sigma5iK_AK]
  have hcomp : sigma5iK.comp ratToK = ratToK := RingHom.ext sigma5iK_ratToK
  rw [hcomp]

lemma aCoeff_mul_sigma5iK (n : ℕ) :
    aCoeff n * sigma5iK (aCoeff n) = ratToK ((CPoly n).eval (-1 / 16)) := by
  rw [sigma5iK_aCoeff, AbarK_eq]
  unfold aCoeff
  have hcomp1 : (cPoly n).eval₂ ratToK (1 - AK) = ((cPoly n).comp (1 - X)).eval₂ ratToK AK := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
  rw [hcomp1, ← Polynomial.eval₂_mul, cPoly_mul_comp_one_sub n, Polynomial.eval₂_comp,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_X, ← AbarK_eq, AK_mul_AbarK,
    show (CPoly n).eval (-1 / 16) = (CPoly n).eval₂ (RingHom.id ℚ) (-1 / 16) from rfl,
    Polynomial.hom_eval₂, RingHom.comp_id]

lemma bCoeff_eq_mul_sigma5iK (n : ℕ) :
    bCoeff n = (-2 : K) ^ n * sigma5iK (aCoeff n) := by
  rw [sigma5iK_aCoeff]; rfl

lemma bCoeff_mul_sigma5iK (n : ℕ) :
    bCoeff n * sigma5iK (bCoeff n) = (4 : K) ^ n * ratToK ((CPoly n).eval (-1 / 16)) := by
  rw [bCoeff_eq_mul_sigma5iK, map_mul, map_pow, map_neg, map_ofNat, sigma5iK_invol]
  calc (-2 : K) ^ n * sigma5iK (aCoeff n) * ((-2 : K) ^ n * aCoeff n)
      = ((-2 : K) ^ 2) ^ n * (aCoeff n * sigma5iK (aCoeff n)) := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
    _ = (4 : K) ^ n * ratToK ((CPoly n).eval (-1 / 16)) := by rw [aCoeff_mul_sigma5iK]; norm_num

lemma toR2_ratToK_div_pow2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (P : SplitPlace p)
    (embed : ZMod (p ^ 2) →+* P.R2)
    (hembed : ∀ z : ℤ, P.ev2 (z : OK) = embed (z : ZMod (p ^ 2)))
    (a : ℤ) (k : ℕ) (h : isPInt P (ratToK ((a : ℚ) / (2 : ℚ) ^ k))) :
    toR2 P (ratToK ((a : ℚ) / (2 : ℚ) ^ k)) h =
      embed ((a : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2))⁻¹) ^ k) := by
  have hp : p.Prime := Fact.out
  have h2ne_F1 : P.ev1 ((2 : OK) ^ k) ≠ 0 := by
    rw [map_pow, map_ofNat]
    apply pow_ne_zero
    intro h0
    have hpF1 : (p : P.F1) = 0 := by
      have := (P.proj_eq_zero_iff (p : P.R2)).mpr ⟨1, by ring⟩
      simpa using this
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mpr (by
        intro hd; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))).symm
    obtain ⟨s, t, hst⟩ := hcop
    have h1 := congrArg (Int.cast : ℤ → P.F1) hst
    push_cast at h1
    have h2F1 : (2 : P.F1) = 0 := by simpa using h0
    rw [h2F1, hpF1, mul_zero, mul_zero, add_zero] at h1
    exact one_ne_zero h1.symm
  have heq : ratToK ((a : ℚ) / (2 : ℚ) ^ k) = OK.toK (a : OK) / OK.toK ((2 : OK) ^ k) := by
    rw [map_div₀, map_intCast, map_pow, map_ofNat, map_intCast, map_pow, map_ofNat]
  have hmul := toR2_eq_of_eq P h h2ne_F1 heq
  have hu : IsUnit (P.ev2 ((2 : OK) ^ k)) := P.isUnit_of_proj_ne_zero _ (by rwa [P.proj_ev2])
  apply hu.mul_right_cancel
  rw [hmul, hembed a]
  have h2pow : P.ev2 ((2 : OK) ^ k) = embed ((2 : ZMod (p ^ 2)) ^ k) := by
    rw [map_pow, map_ofNat, map_pow, map_ofNat]
  rw [h2pow, ← map_mul]
  congr 1
  rw [mul_assoc, ← mul_pow, mul_comm ((2 : ZMod (p ^ 2))⁻¹), two_mul_inv_zmod_sq hp hp2, one_pow, mul_one]

lemma toR2_CPoly_eval {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (P : SplitPlace p)
    (embed : ZMod (p ^ 2) →+* P.R2)
    (hembed : ∀ z : ℤ, P.ev2 (z : OK) = embed (z : ZMod (p ^ 2)))
    (n : ℕ) (h : isPInt P (ratToK ((CPoly n).eval (-1 / 16)))) :
    toR2 P (ratToK ((CPoly n).eval (-1 / 16))) h =
      embed (polyC p n (-((2 : ZMod (p ^ 2))⁻¹ ^ 2))) := by
  have hp : p.Prime := Fact.out
  have h2inv := two_mul_inv_zmod_sq hp hp2
  have h16inv : (16 : ZMod (p ^ 2))⁻¹ = ((2 : ZMod (p ^ 2))⁻¹) ^ 4 := by
    have h16 : (16 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 4 := by norm_num
    have hu2 : IsUnit (2 : ZMod (p ^ 2)) := isUnit_iff_exists_inv.mpr ⟨_, h2inv⟩
    have hu16 : IsUnit (16 : ZMod (p ^ 2)) := by rw [h16]; exact hu2.pow 4
    apply hu16.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hu16, h16, ← mul_pow, h2inv, one_pow]
  have heval : ratToK ((CPoly n).eval (-1 / 16)) =
      ∑ m ∈ Finset.range (n / 2 + 1), ratToK (CCoeff n m * (-1 / 16 : ℚ) ^ m) := by
    unfold CPoly
    rw [Polynomial.eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hterm_eq : ∀ m ∈ Finset.range (n / 2 + 1),
      CCoeff n m * (-1 / 16 : ℚ) ^ m =
        ((((2 * n - 2 * m).choose (n - m) * (2 * n - 2 * m).choose (2 * m) *
          (2 * m).choose m : ℕ) : ℤ) * (-1 : ℤ) ^ m : ℤ) / (2 : ℚ) ^ (n + 6 * m) := by
    intro m hm
    have h2m : 2 * m ≤ n := by simp only [Finset.mem_range] at hm; omega
    simp only [CCoeff, h2m, ↓reduceIte]
    push_cast
    rw [show (-1 / 16 : ℚ) = (-1 : ℚ) / (2 : ℚ) ^ 4 by norm_num, div_pow,
      show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, ← pow_mul,
      pow_add (2 : ℚ) n (6 * m)]
    have : (2 : ℚ) ^ (6 * m) = (2 : ℚ) ^ (2 * m) * (2 : ℚ) ^ (4 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hterm_pint : ∀ m : ℕ,
      isPInt P (ratToK (CCoeff n m * (-1 / 16 : ℚ) ^ m)) := by
    intro m
    by_cases h2m : 2 * m ≤ n
    · have hm : m ∈ Finset.range (n / 2 + 1) := by simp only [Finset.mem_range]; omega
      rw [hterm_eq m hm]
      exact isPInt_of_isHalfOK P hp2 ⟨n + 6 * m, _, by
        rw [map_div₀, map_intCast, map_pow, map_ofNat, map_intCast]⟩
    · simp only [CCoeff, h2m, ↓reduceIte, zero_mul, map_zero]
      exact isPInt_zero P
  rw [toR2_proof_irrel P heval h (isPInt_sum P _ _ (fun m _ => hterm_pint m)),
    toR2_sum P _ _ hterm_pint]
  unfold polyC
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h2m : 2 * m ≤ n := by simp only [Finset.mem_range] at hm; omega
  have hpi' : isPInt P (ratToK (((((2 * n - 2 * m).choose (n - m) * (2 * n - 2 * m).choose (2 * m) *
      (2 * m).choose m : ℕ) : ℤ) * (-1 : ℤ) ^ m : ℤ) / (2 : ℚ) ^ (n + 6 * m))) := by
    rw [← hterm_eq m hm]; exact hterm_pint m
  rw [toR2_proof_irrel P (congrArg ratToK (hterm_eq m hm)) _ hpi',
    toR2_ratToK_div_pow2 hp2 P embed hembed _ (n + 6 * m) hpi']
  congr 1
  simp only [termCN, h2m, ↓reduceIte, h16inv, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Nat.cast_mul]
  rw [show -((2 : ZMod (p ^ 2))⁻¹ ^ 2) = (-1 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ ^ 2 by ring,
    mul_pow, ← pow_mul, ← pow_mul, pow_add _ n (6 * m)]
  have : ((2 : ZMod (p ^ 2))⁻¹) ^ (6 * m) =
      ((2 : ZMod (p ^ 2))⁻¹) ^ (4 * m) * ((2 : ZMod (p ^ 2))⁻¹) ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

/-! ### Part 2: 2-Torsion Involution $\tau$ over `QuadSA` and Polynomial Reciprocity -/

/-- Canonical embedding `Polynomial K →+* Polynomial QuadSA`. -/
noncomputable def ofKPoly : Polynomial K →+* Polynomial QuadSA :=
  Polynomial.mapRingHom QuadSA.ofK

lemma ofKPoly_apply (P : Polynomial K) : ofKPoly P = P.map QuadSA.ofK := rfl

lemma ofKPoly_injective : Function.Injective ofKPoly :=
  Polynomial.map_injective QuadSA.ofK QuadSA.ofK_injective

/-- Canonical embedding `RatFunc K →+* RatFunc QuadSA`. -/
noncomputable def ofKRat : RatFunc K →+* RatFunc QuadSA :=
  IsFractionRing.lift (g := (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)).comp ofKPoly)
    (fun _ _ hab => ofKPoly_injective (RatFunc.algebraMap_injective QuadSA hab))

lemma ofKRat_algebraMap (P : Polynomial K) :
    ofKRat (algebraMap (Polynomial K) (RatFunc K) P) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly P) :=
  IsFractionRing.lift_algebraMap _ P

/-- Weighted reversal polynomial:
`sRevPoly s d P = ∑_{k=0}^{d} (ofK (P.coeff (d - k)) * s^k) X^k`,
satisfying `(C s * X)^d * P(1 / (s * X)) = sRevPoly s d P` whenever `P.natDegree ≤ d`. -/
noncomputable def sRevPoly (s : QuadSA) (d : ℕ) (P : Polynomial K) : Polynomial QuadSA :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (QuadSA.ofK (P.coeff (d - k)) * s ^ k) * X ^ k

lemma coeff_sRevPoly (s : QuadSA) (d : ℕ) (P : Polynomial K) (k : ℕ) :
    (sRevPoly s d P).coeff k = if k ≤ d then QuadSA.ofK (P.coeff (d - k)) * s ^ k else 0 := by
  unfold sRevPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (Polynomial.C (QuadSA.ofK (P.coeff (d - j)) * s ^ j) * X ^ j).coeff k =
        if j = k then QuadSA.ofK (P.coeff (d - k)) * s ^ k else 0 := by
    intro j _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

lemma natDegree_sRevPoly_le (s : QuadSA) (d : ℕ) (P : Polynomial K) :
    (sRevPoly s d P).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_sRevPoly, if_neg (by omega)]

/-- Evaluation of `P : Polynomial K` at `1 / (s * X)` in `RatFunc QuadSA`. -/
noncomputable def evalInv (s : QuadSA) : Polynomial K →+* RatFunc QuadSA :=
  Polynomial.eval₂RingHom
    ((algebraMap (Polynomial QuadSA) (RatFunc QuadSA)).comp (Polynomial.C.comp QuadSA.ofK))
    ((algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C s * X))⁻¹)

lemma evalInv_apply (s : QuadSA) (P : Polynomial K) :
    evalInv s P = P.eval₂
      ((algebraMap (Polynomial QuadSA) (RatFunc QuadSA)).comp (Polynomial.C.comp QuadSA.ofK))
      ((algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C s * X))⁻¹) := rfl

lemma evalInv_eq_sRevPoly {s : QuadSA} (hs : s ≠ 0) {d : ℕ} {P : Polynomial K}
    (hdeg : P.natDegree ≤ d) :
    evalInv s P =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (sRevPoly s d P) /
        algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C s * X) ^ d) := by
  set t : RatFunc QuadSA := algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C s * X)
  have ht_ne : t ≠ 0 := by
    intro h0
    have hpoly : Polynomial.C s * (X : Polynomial QuadSA) = 0 :=
      RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have hc := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) hpoly
    simp at hc
    exact hs hc
  rw [eq_div_iff (by rw [map_pow]; exact pow_ne_zero d ht_ne)]
  have hP_sum : P = ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff j) * X ^ j := by
    apply Polynomial.ext; intro k
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (Polynomial.C (P.coeff j) * X ^ j).coeff k = if j = k then P.coeff k else 0 := by
      intro j _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hkd
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  conv_lhs => rw [hP_sum]
  rw [map_sum, Finset.sum_mul]
  unfold sRevPoly
  rw [map_sum]
  rw [← Finset.sum_range_reflect (fun k =>
    algebraMap (Polynomial QuadSA) (RatFunc QuadSA)
      (Polynomial.C (QuadSA.ofK (P.coeff (d - k)) * s ^ k) * X ^ k)) (d + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  have hsub2 : d - (d - j) = j := by omega
  rw [hsub, hsub2, evalInv_apply, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, RingHom.comp_apply, RingHom.comp_apply,
    map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)) (Polynomial.C s * X) d]
  have hpow : t⁻¹ ^ j * t ^ d = t ^ (d - j) := by
    rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_ne_zero j ht_ne), ← pow_add, Nat.sub_add_cancel hjd]
  change algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (P.coeff j))) *
      t⁻¹ ^ j * t ^ d = _
  rw [mul_assoc, hpow]
  simp only [t, map_mul, map_pow]; ring

lemma evalInv_injective {s : QuadSA} (hs : s ≠ 0) : Function.Injective (evalInv s) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  rw [evalInv_eq_sRevPoly hs (le_refl P.natDegree)] at hP
  have htd_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C s * X) ^ P.natDegree) ≠ 0 := by
    rw [map_pow]
    apply pow_ne_zero
    intro h0
    have hpoly : Polynomial.C s * (X : Polynomial QuadSA) = 0 :=
      RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have hc := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) hpoly
    simp at hc; exact hs hc
  have hsrev0 : sRevPoly s P.natDegree P = 0 :=
    RatFunc.algebraMap_injective QuadSA ((div_eq_zero_iff.mp hP).resolve_right htd_ne |>.trans (map_zero _).symm)
  have hc0 := congrArg (fun Q : Polynomial QuadSA => Q.coeff 0) hsrev0
  rw [coeff_sRevPoly, if_pos (Nat.zero_le _), Nat.sub_zero, pow_zero, mul_one, Polynomial.coeff_zero] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hne (QuadSA.ofK_injective (hc0.trans (map_zero _).symm))

/-- Rational-function pullback `tauRat s hs : RatFunc K →+* RatFunc QuadSA` sending $X \mapsto 1/(s X)$. -/
noncomputable def tauRat (s : QuadSA) (hs : s ≠ 0) : RatFunc K →+* RatFunc QuadSA :=
  IsFractionRing.lift (evalInv_injective hs)

lemma tauRat_algebraMap {s : QuadSA} (hs : s ≠ 0) (P : Polynomial K) :
    tauRat s hs (algebraMap (Polynomial K) (RatFunc K) P) = evalInv s P :=
  IsFractionRing.lift_algebraMap (evalInv_injective hs) P

/-- Scalar-extended quadratic function ring `QuadFSA C` = `(RatFunc QuadSA)[y]/(y^2 - F(X))`. -/
@[ext]
structure QuadFSA (C : SrcCurve) where
  c0 : RatFunc QuadSA
  c1 : RatFunc QuadSA

namespace QuadFSA

variable {C : SrcCurve}

noncomputable def FratSA (C : SrcCurve) : RatFunc QuadSA :=
  ofKRat (QuadF.Frat C)

noncomputable instance : Zero (QuadFSA C) := ⟨⟨0, 0⟩⟩
noncomputable instance : One (QuadFSA C) := ⟨⟨1, 0⟩⟩
noncomputable instance : Add (QuadFSA C) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
noncomputable instance : Neg (QuadFSA C) := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
noncomputable instance : Sub (QuadFSA C) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
noncomputable instance : Mul (QuadFSA C) :=
  ⟨fun a b => ⟨a.c0 * b.c0 + FratSA C * a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩⟩
noncomputable instance : NatCast (QuadFSA C) := ⟨fun n => ⟨n, 0⟩⟩
noncomputable instance : IntCast (QuadFSA C) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_c0 : (0 : QuadFSA C).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : QuadFSA C).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : QuadFSA C).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : QuadFSA C).c1 = 0 := rfl
@[simp] lemma add_c0 (a b : QuadFSA C) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : QuadFSA C) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma neg_c0 (a : QuadFSA C) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : QuadFSA C) : (-a).c1 = -a.c1 := rfl
@[simp] lemma sub_c0 (a b : QuadFSA C) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : QuadFSA C) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma mul_c0 (a b : QuadFSA C) : (a * b).c0 = a.c0 * b.c0 + FratSA C * a.c1 * b.c1 := rfl
@[simp] lemma mul_c1 (a b : QuadFSA C) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : QuadFSA C).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : QuadFSA C).c1 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : QuadFSA C).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : QuadFSA C).c1 = 0 := rfl

noncomputable instance : CommRing (QuadFSA C) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

@[simp] lemma ofNat_c0 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadFSA C).c0 = OfNat.ofNat n := rfl
@[simp] lemma ofNat_c1 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadFSA C).c1 = 0 := rfl

lemma sq_c0 (a : QuadFSA C) : (a ^ 2).c0 = a.c0 ^ 2 + FratSA C * a.c1 ^ 2 := by
  rw [sq, mul_c0, sq, sq]; ring

lemma sq_c1 (a : QuadFSA C) : (a ^ 2).c1 = 2 * a.c0 * a.c1 := by
  rw [sq, mul_c1]; ring

noncomputable def ofRat (C : SrcCurve) : RatFunc QuadSA →+* QuadFSA C where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma ofRat_c0 (r : RatFunc QuadSA) : (ofRat C r).c0 = r := rfl
@[simp] lemma ofRat_c1 (r : RatFunc QuadSA) : (ofRat C r).c1 = 0 := rfl

noncomputable def y (C : SrcCurve) : QuadFSA C := ⟨0, 1⟩
@[simp] lemma y_c0 : (y C).c0 = 0 := rfl
@[simp] lemma y_c1 : (y C).c1 = 1 := rfl
lemma y_sq : (y C) ^ 2 = ofRat C (FratSA C) := by ext <;> simp [sq]

/-- Scalar-extension embedding `embedQuadF C : QuadF C →+* QuadFSA C`. -/
noncomputable def embedQuadF (C : SrcCurve) : QuadF C →+* QuadFSA C where
  toFun q := ⟨ofKRat q.c0, ofKRat q.c1⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [FratSA]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma embedQuadF_injective (C : SrcCurve) : Function.Injective (embedQuadF C) := by
  intro a b h
  have h0 := ofKRat.injective (congrArg QuadFSA.c0 h)
  have h1 := ofKRat.injective (congrArg QuadFSA.c1 h)
  ext <;> assumption

/-- Helper: `1 + b*X^2 + c*X^4` is not a square in `RatFunc QuadSA` when `c ≠ 0` and `b^2 ≠ 4c`. -/
private lemma quad_poly_not_square_SA (b c : QuadSA) (hc : c ≠ 0) (hdisc : b ^ 2 - 4 * c ≠ 0)
    (r : RatFunc QuadSA) :
    r ^ 2 ≠ algebraMap (Polynomial QuadSA) (RatFunc QuadSA)
      (1 + Polynomial.C b * X ^ 2 + Polynomial.C c * X ^ 4) := by
  set F : Polynomial QuadSA := 1 + Polynomial.C b * X ^ 2 + Polynomial.C c * X ^ 4
  intro hr
  have hnum_den : r = algebraMap (Polynomial QuadSA) (RatFunc QuadSA) r.num /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) r.denom := (RatFunc.num_div_denom r).symm
  have hD_ne : r.denom ≠ 0 := r.denom_ne_zero
  have haD : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) r.denom ≠ 0 := fun h0 =>
    hD_ne (RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm))
  have hpoly : r.num ^ 2 = F * r.denom ^ 2 := by
    apply RatFunc.algebraMap_injective QuadSA
    rw [map_pow, map_mul, map_pow]
    rw [hnum_den, div_pow, div_eq_iff (pow_ne_zero 2 haD)] at hr
    exact hr
  have hcop : IsCoprime r.num r.denom := r.isCoprime_num_denom
  have hD_dvd : r.denom ∣ r.num ^ 2 := ⟨F * r.denom, by rw [hpoly]; ring⟩
  have hD_unit : IsUnit r.denom := hcop.symm.pow_right.isUnit_of_dvd' dvd_rfl hD_dvd
  have hD_deg : r.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hD_unit
  set d0 : QuadSA := r.denom.coeff 0
  have hd0_ne : d0 ≠ 0 := by
    intro h0
    apply hD_ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero hD_deg]
    change Polynomial.C d0 = 0
    rw [h0, map_zero]
  set P : Polynomial QuadSA := Polynomial.C d0⁻¹ * r.num
  have hP2 : P ^ 2 = F := by
    have hD_eq : r.denom = Polynomial.C d0 := Polynomial.eq_C_of_natDegree_eq_zero hD_deg
    have h1 : P ^ 2 = Polynomial.C (d0⁻¹ ^ 2) * r.num ^ 2 := by simp only [P, mul_pow, map_pow]
    rw [h1, hpoly, hD_eq, ← map_pow, mul_comm F, ← mul_assoc, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ hd0_ne, one_pow, map_one, one_mul]
  have hF_deg : F.natDegree = 4 := by
    have hle : F.natDegree ≤ 4 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    apply le_antisymm hle
    apply Polynomial.le_natDegree_of_ne_zero
    simpa [F, Polynomial.coeff_one] using hc
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hP2; rw [← hP2] at hF_deg; simp at hF_deg
  have hP_deg : P.natDegree = 2 := by
    have hd := congrArg Polynomial.natDegree hP2
    rw [Polynomial.natDegree_pow' (by simp [hP_ne]), hF_deg] at hd; omega
  set p0 := P.coeff 0; set p1 := P.coeff 1; set p2 := P.coeff 2
  have hP_eq : P = Polynomial.C p0 + Polynomial.C p1 * X + Polynomial.C p2 * X ^ 2 := by
    apply Polynomial.ext; intro k
    match k with
    | 0 => simp [p0]
    | 1 => simp [p1]
    | 2 => simp [p2]
    | k + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [hP_eq] at hP2
  have hP2_exp : Polynomial.C (p0 ^ 2) + Polynomial.C (2 * p0 * p1) * X +
      Polynomial.C (p1 ^ 2 + 2 * p0 * p2) * X ^ 2 +
      Polynomial.C (2 * p1 * p2) * X ^ 3 + Polynomial.C (p2 ^ 2) * X ^ 4 = F := by
    rw [← hP2]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hc0 : p0 ^ 2 = 1 := by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 0) hP2_exp
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one, ↓reduceIte,
      Nat.reduceEqDiff, mul_zero, add_zero] at this
    exact this
  have hc1 : 2 * p0 * p1 = 0 := by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) hP2_exp
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one, ↓reduceIte,
      Nat.reduceEqDiff, mul_zero, mul_one, add_zero, zero_add] at this
    exact this
  have hc2 : p1 ^ 2 + 2 * p0 * p2 = b := by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 2) hP2_exp
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one, ↓reduceIte,
      Nat.reduceEqDiff, mul_zero, mul_one, add_zero, zero_add] at this
    exact this
  have hc4 : p2 ^ 2 = c := by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 4) hP2_exp
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one, ↓reduceIte,
      Nat.reduceEqDiff, mul_zero, mul_one, add_zero, zero_add] at this
    exact this
  have h2ne : (2 : QuadSA) ≠ 0 := by intro h; have := congrArg QuadSA.re h; exact two_ne_zero_K this
  have hp0_ne : p0 ≠ 0 := by intro h; rw [h] at hc0; simp at hc0
  have hp1 : p1 = 0 := (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero h2ne hp0_ne)
  rw [hp1, zero_pow (by norm_num), zero_add] at hc2
  apply hdisc
  calc b ^ 2 - 4 * c = (2 * p0 * p2) ^ 2 - 4 * p2 ^ 2 := by rw [← hc2, ← hc4]
    _ = 4 * (p0 ^ 2 - 1) * p2 ^ 2 := by ring
    _ = 0 := by rw [hc0, sub_self, mul_zero, zero_mul]

/-- `Field` instance on `QuadFSA C` whenever `FratSA C` is not a square in `RatFunc QuadSA`. -/
@[instance_reducible]
noncomputable def fieldOfNotSq {C : SrcCurve} (hnsq : ∀ r : RatFunc QuadSA, r ^ 2 ≠ FratSA C) :
    Field (QuadFSA C) where
  inv a := ⟨a.c0 / (a.c0 ^ 2 - FratSA C * a.c1 ^ 2), -a.c1 / (a.c0 ^ 2 - FratSA C * a.c1 ^ 2)⟩
  mul_inv_cancel a ha := by
    have hn : a.c0 ^ 2 - FratSA C * a.c1 ^ 2 ≠ 0 := by
      intro h0
      by_cases hc1 : a.c1 = 0
      · rw [hc1, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at h0
        exact ha (QuadFSA.ext (sq_eq_zero_iff.mp h0) hc1)
      · apply hnsq (a.c0 / a.c1)
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hc1)]
        linear_combination h0
    apply QuadFSA.ext
    · change a.c0 * (a.c0 / (a.c0 ^ 2 - FratSA C * a.c1 ^ 2)) +
        FratSA C * a.c1 * (-a.c1 / (a.c0 ^ 2 - FratSA C * a.c1 ^ 2)) = 1
      field_simp [hn]; ring
    · change a.c0 * (-a.c1 / (a.c0 ^ 2 - FratSA C * a.c1 ^ 2)) +
        a.c1 * (a.c0 / (a.c0 ^ 2 - FratSA C * a.c1 ^ 2)) = 0
      field_simp [hn]; ring
  inv_zero := by apply QuadFSA.ext <;> simp
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadFSA.c0 h; simp at this⟩
  qsmul := _
  nnqsmul := _

lemma FratSA_srcA_not_sq (r : RatFunc QuadSA) : r ^ 2 ≠ FratSA srcA := by
  have hF : FratSA srcA = algebraMap (Polynomial QuadSA) (RatFunc QuadSA)
      (1 + Polynomial.C (-2 : QuadSA) * X ^ 2 + Polynomial.C (QuadSA.ofK AK) * X ^ 4) := by
    simp only [FratSA, QuadF.Frat, srcA, Q_A_poly, ofKRat_algebraMap, ofKPoly_apply]
    congr 1
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_neg, map_ofNat]
    ring
  rw [hF]
  refine quad_poly_not_square_SA (-2) (QuadSA.ofK AK) ?_ ?_ r
  · intro h0; have := congrArg (fun z : K => z.re.re) (QuadSA.ofK_injective (h0.trans (map_zero _).symm))
    simp [AK] at this
  · intro h0
    have hK : (-2 : K) ^ 2 - 4 * AK = 0 := QuadSA.ofK_injective (by
      simpa only [map_sub, map_pow, map_neg, map_mul, map_ofNat, map_zero] using h0)
    have hK' : (-2 : K) ^ 2 - 4 * AK = mkK 2 (-1) 0 0 := by
      ext <;> (simp [AK, mkK, sq]; try norm_num)
    rw [hK'] at hK
    have hre := congrArg (fun z : K => z.re.im) hK
    simp [mkK] at hre

lemma FratSA_srcB_not_sq (r : RatFunc QuadSA) : r ^ 2 ≠ FratSA srcB := by
  have hF : FratSA srcB = algebraMap (Polynomial QuadSA) (RatFunc QuadSA)
      (1 + Polynomial.C (4 : QuadSA) * X ^ 2 + Polynomial.C (QuadSA.ofK (4 * AbarK)) * X ^ 4) := by
    simp only [FratSA, QuadF.Frat, srcB, Q_B_poly, ofKRat_algebraMap, ofKPoly_apply]
    congr 1
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
  rw [hF]
  refine quad_poly_not_square_SA 4 (QuadSA.ofK (4 * AbarK)) ?_ ?_ r
  · intro h0; have := congrArg (fun z : K => z.re.re) (QuadSA.ofK_injective (h0.trans (map_zero _).symm))
    simp [AbarK] at this
  · intro h0
    have hK : (4 : K) ^ 2 - 4 * (4 * AbarK) = 0 := QuadSA.ofK_injective (by
      simpa only [map_sub, map_pow, map_mul, map_ofNat, map_zero] using h0)
    have hK' : (4 : K) ^ 2 - 4 * (4 * AbarK) = mkK 8 4 0 0 := by
      ext <;> simp [AbarK, mkK, sq] <;> norm_num
    rw [hK'] at hK
    have hre := congrArg (fun z : K => z.re.re) hK
    simp [mkK] at hre

noncomputable instance instFieldSrcA : Field (QuadFSA srcA) := fieldOfNotSq FratSA_srcA_not_sq
noncomputable instance instFieldSrcB : Field (QuadFSA srcB) := fieldOfNotSq FratSA_srcB_not_sq

/-- Pullback homomorphism `tauQuadF : QuadF C →+* QuadFSA C` given $s \neq 0$ with
`tauRat s hs (Frat C) = FratSA C * ((s * X^2)⁻¹)^2`. -/
noncomputable def tauQuadF (C : SrcCurve) (s : QuadSA) (hs : s ≠ 0)
    (hFrat : tauRat s hs (QuadF.Frat C) =
      FratSA C * (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C s * X ^ 2))⁻¹ ^ 2) :
    QuadF C →+* QuadFSA C where
  toFun q := ⟨tauRat s hs q.c0,
    tauRat s hs q.c1 * (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C s * X ^ 2))⁻¹⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_mul]
  map_mul' a b := by
    ext
    · simp only [QuadF.mul_c0, QuadFSA.mul_c0, map_add, map_mul, hFrat]; ring
    · simp only [QuadF.mul_c1, QuadFSA.mul_c1, map_add, map_mul]; ring

lemma tauRat_Frat_srcA :
    tauRat QuadSA.sA QuadSA.sA_ne_zero (QuadF.Frat srcA) =
      FratSA srcA * (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA * X ^ 2))⁻¹ ^ 2 := by
  have hsA := QuadSA.sA_ne_zero
  have hsrcA : srcA.Fpoly = Q_A_poly := rfl
  rw [QuadF.Frat, hsrcA, tauRat_algebraMap, evalInv_eq_sRevPoly hsA (d := 4) (by
    simp only [Q_A_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      rw [show (2 : Polynomial K) * X ^ 2 = Polynomial.C (2 : K) * X ^ 2 by rw [map_ofNat]]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))]
  have hsrev : sRevPoly QuadSA.sA 4 Q_A_poly = Polynomial.C (QuadSA.ofK AK) * ofKPoly Q_A_poly := by
    apply Polynomial.ext; intro k
    rw [coeff_sRevPoly, Polynomial.coeff_C_mul]
    simp only [ofKPoly_apply, Polynomial.coeff_map, Q_A_poly,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    have h2X : ∀ m, ((2 : Polynomial K) * X ^ 2).coeff m = if m = 2 then 2 else 0 := fun m => by
      rw [show (2 : Polynomial K) * X ^ 2 = Polynomial.C (2 : K) * X ^ 2 by rw [map_ofNat],
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp
    rw [h2X, h2X]
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp [QuadSA.sA_sq]; ring
    | 3 => simp
    | 4 =>
      have hs4 : QuadSA.sA ^ 4 = QuadSA.ofK AK ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, QuadSA.sA_sq]
      simp [hs4]; ring
    | k + 5 => simp
  rw [hsrev, FratSA, QuadF.Frat, hsrcA, ofKRat_algebraMap]
  have hsX2_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA * X ^ 2) ≠ 0 := by
    intro h0
    have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 2) h; simp at this; exact hsA this
  have hpow4 : ((Polynomial.C QuadSA.sA * X) ^ 4 : Polynomial QuadSA) =
      Polynomial.C (QuadSA.ofK AK) * (Polynomial.C QuadSA.sA * X ^ 2) ^ 2 := by
    have : Polynomial.C QuadSA.sA ^ 2 = Polynomial.C (QuadSA.ofK AK) := by rw [← map_pow, QuadSA.sA_sq]
    calc (Polynomial.C QuadSA.sA * X) ^ 4 = Polynomial.C QuadSA.sA ^ 2 * (Polynomial.C QuadSA.sA * X ^ 2) ^ 2 := by ring
      _ = Polynomial.C (QuadSA.ofK AK) * (Polynomial.C QuadSA.sA * X ^ 2) ^ 2 := by rw [this]
  rw [hpow4, map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
    map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
    map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)), inv_pow]
  have hAK_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK AK)) ≠ 0 := by
    intro h0
    have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 0) h
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
    have hre := congrArg (fun z : K => z.re.re) (QuadSA.ofK_injective (this.trans (map_zero _).symm))
    simp [AK] at hre
  field_simp [hAK_ne, hsX2_ne]

lemma tauRat_Frat_srcB :
    tauRat QuadSA.sB QuadSA.sB_ne_zero (QuadF.Frat srcB) =
      FratSA srcB * (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB * X ^ 2))⁻¹ ^ 2 := by
  have hsB := QuadSA.sB_ne_zero
  have hsrcB : srcB.Fpoly = Q_B_poly := rfl
  rw [QuadF.Frat, hsrcB, tauRat_algebraMap, evalInv_eq_sRevPoly hsB (d := 4) (by
    simp only [Q_B_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      rw [show (4 : Polynomial K) * X ^ 2 = Polynomial.C (4 : K) * X ^ 2 by rw [map_ofNat]]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))]
  have hsrev : sRevPoly QuadSA.sB 4 Q_B_poly = Polynomial.C (QuadSA.ofK (4 * AbarK)) * ofKPoly Q_B_poly := by
    apply Polynomial.ext; intro k
    rw [coeff_sRevPoly, Polynomial.coeff_C_mul]
    simp only [ofKPoly_apply, Polynomial.coeff_map, Q_B_poly,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h4X : ∀ m, ((4 : Polynomial K) * X ^ 2).coeff m = if m = 2 then 4 else 0 := fun m => by
      rw [show (4 : Polynomial K) * X ^ 2 = Polynomial.C (4 : K) * X ^ 2 by rw [map_ofNat],
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp
    rw [h4X, h4X]
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp [QuadSA.sB_sq]; ring
    | 3 => simp
    | 4 =>
      have hs4 : QuadSA.sB ^ 4 = QuadSA.ofK (4 * AbarK) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, QuadSA.sB_sq]
      simp [hs4]; ring
    | k + 5 => simp
  rw [hsrev, FratSA, QuadF.Frat, hsrcB, ofKRat_algebraMap]
  have hsX2_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB * X ^ 2) ≠ 0 := by
    intro h0
    have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 2) h; simp at this; exact hsB this
  have hpow4 : ((Polynomial.C QuadSA.sB * X) ^ 4 : Polynomial QuadSA) =
      Polynomial.C (QuadSA.ofK (4 * AbarK)) * (Polynomial.C QuadSA.sB * X ^ 2) ^ 2 := by
    have : Polynomial.C QuadSA.sB ^ 2 = Polynomial.C (QuadSA.ofK (4 * AbarK)) := by
      rw [← map_pow, QuadSA.sB_sq]
    calc (Polynomial.C QuadSA.sB * X) ^ 4 = Polynomial.C QuadSA.sB ^ 2 * (Polynomial.C QuadSA.sB * X ^ 2) ^ 2 := by ring
      _ = Polynomial.C (QuadSA.ofK (4 * AbarK)) * (Polynomial.C QuadSA.sB * X ^ 2) ^ 2 := by rw [this]
  rw [hpow4, map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
    map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
    map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)), inv_pow]
  have hB_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (4 * AbarK))) ≠ 0 := by
    intro h0
    have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 0) h
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
    have hre := congrArg (fun z : K => z.re.re) (QuadSA.ofK_injective (this.trans (map_zero _).symm))
    simp [AbarK] at hre
  field_simp [hB_ne, hsX2_ne]

end QuadFSA

/-- The constant $s_A \in \mathrm{QuadFSA}\;C$. -/
noncomputable def sAQuadFSA (C : SrcCurve) : QuadFSA C :=
  QuadFSA.ofRat C (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA))

lemma sAQuadFSA_sq (C : SrcCurve) :
    sAQuadFSA C ^ 2 = QuadFSA.embedQuadF C (AQuadF C) := by
  ext
  · simp only [sAQuadFSA, AQuadF, QuadFSA.embedQuadF, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, sq, QuadFSA.mul_c0, QuadFSA.ofRat_c0, QuadFSA.ofRat_c1, mul_zero, add_zero,
      QuadF.ofRat_c0, ofKRat_algebraMap, ofKPoly_apply, Polynomial.map_C]
    rw [← map_mul, ← map_mul, ← sq, QuadSA.sA_sq]
  · simp [sAQuadFSA, AQuadF, QuadFSA.embedQuadF, sq]

lemma sAQuadFSA_ne_zero (C : SrcCurve) : sAQuadFSA C ≠ 0 := by
  intro h0
  have hc := congrArg QuadFSA.c0 h0
  simp only [sAQuadFSA, QuadFSA.ofRat_c0, QuadFSA.zero_c0] at hc
  have hp := RatFunc.algebraMap_injective QuadSA (hc.trans (map_zero _).symm)
  have h := congrArg (fun Q : Polynomial QuadSA => Q.coeff 0) hp
  simp at h
  exact QuadSA.sA_ne_zero h

/-- The $2$-torsion translation type of $\tau(P) = -P + T$ for $T \in E_A[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$:
- `(false, false)` ($T = 0$): $(-X, Y)$
- `(false, true)` ($T = T_1$): $(+X, -Y)$
- `(true, false)` ($T = T_+$): $(1/(s_A X), Y/(s_A X^2))$
- `(true, true)` ($T = T_-$): $(-1/(s_A X), -Y/(s_A X^2))$ -/
def HasTau {C : SrcCurve} (τ : QuadF C →+* QuadFSA C) (P : Pt C) (inv sgn : Bool) : Prop :=
  let Xe := QuadFSA.embedQuadF C P.qX
  let Ye := QuadFSA.embedQuadF C P.qY
  let Xt := τ P.qX
  let Yt := τ P.qY
  let ε : QuadFSA C := if sgn then -1 else 1
  if inv then
    Xt * (sAQuadFSA C * Xe) = ε ∧ Yt * (sAQuadFSA C * Xe ^ 2) = ε * Ye
  else
    Xt = -ε * Xe ∧ Yt = ε * Ye

lemma HasTau_zeroPt {C : SrcCurve} (τ : QuadF C →+* QuadFSA C) :
    HasTau τ (zeroPt C) false false := by
  simp [HasTau, zeroPt]

lemma HasTau_negPt {C : SrcCurve} {τ : QuadF C →+* QuadFSA C} {P : Pt C} {inv sgn : Bool}
    (h : HasTau τ P inv sgn) : HasTau τ (negPt P) inv sgn := by
  unfold HasTau at h ⊢
  cases inv
  · rcases h with ⟨hX, hY⟩
    simp only [Bool.false_eq_true, ↓reduceIte, negPt, map_neg] at hX hY ⊢
    exact ⟨by linear_combination -hX, hY⟩
  · rcases h with ⟨hX, hY⟩
    simp only [↓reduceIte, negPt, map_neg] at hX hY ⊢
    exact ⟨by linear_combination hX, by linear_combination hY⟩

/-- Core algebraic identity for `HasTau` under `addPt` on $E_A$, using the sign-flip and symmetry
reduction down to 3 base cases (`(F,F)+(F,F)`, `(T,F)+(T,F)`, `(F,F)+(T,F)`). -/
lemma HasTau_addPt {C : SrcCurve} (hnsq : ∀ r : RatFunc QuadSA, r ^ 2 ≠ QuadFSA.FratSA C)
    {τ : QuadF C →+* QuadFSA C}
    (hτA : τ (AQuadF C) = QuadFSA.embedQuadF C (AQuadF C))
    {P Q : Pt C} {inv1 sgn1 inv2 sgn2 : Bool}
    (hP : HasTau τ P inv1 sgn1) (hQ : HasTau τ Q inv2 sgn2) :
    HasTau τ (addPt P Q) (xor inv1 inv2) (xor sgn1 sgn2) := by
  let : Field (QuadFSA C) := QuadFSA.fieldOfNotSq hnsq
  set X1 := QuadFSA.embedQuadF C P.qX
  set Y1 := QuadFSA.embedQuadF C P.qY
  set X2 := QuadFSA.embedQuadF C Q.qX
  set Y2 := QuadFSA.embedQuadF C Q.qY
  set X1t := τ P.qX
  set Y1t := τ P.qY
  set X2t := τ Q.qX
  set Y2t := τ Q.qY
  set sA := sAQuadFSA C
  set A := QuadFSA.embedQuadF C (AQuadF C)
  have hsA_sq : sA ^ 2 = A := sAQuadFSA_sq C
  have hsA_ne : sA ≠ 0 := sAQuadFSA_ne_zero C
  have hc1 : Y1 ^ 2 = 1 - 2 * X1 ^ 2 + A * X1 ^ 4 := by
    have := congrArg (QuadFSA.embedQuadF C) P.qcurve
    simpa only [X1, Y1, A, map_pow, map_add, map_sub, map_one, map_mul, map_ofNat] using this
  have hc2 : Y2 ^ 2 = 1 - 2 * X2 ^ 2 + A * X2 ^ 4 := by
    have := congrArg (QuadFSA.embedQuadF C) Q.qcurve
    simpa only [X2, Y2, A, map_pow, map_add, map_sub, map_one, map_mul, map_ofNat] using this
  set D := 1 - A * X1 ^ 2 * X2 ^ 2
  set Ap := 1 + A * X1 ^ 2 * X2 ^ 2
  have hD_ne : D ≠ 0 := by
    intro h0
    have hq0 : (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2 : QuadF C) = 0 :=
      QuadFSA.embedQuadF_injective C (by simpa [D, A, X1, X2] using h0)
    have hm : MatchesQuadF (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2)
        (1 - PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2) :=
      MatchesQuadF_sub MatchesQuadF_one
        (MatchesQuadF_mul (MatchesQuadF_mul (MatchesQuadF_AQuadF C) (MatchesQuadF_pow P.hX_match 2))
          (MatchesQuadF_pow Q.hX_match 2))
    rw [hq0] at hm
    have hps0 : (1 - PowerSeries.C AK * P.X ^ 2 * Q.X ^ 2 : PowerSeries K) = 0 :=
      MatchesPS_unique_ps (MatchesQuadF_pure hm rfl) MatchesPS_zero
    have hc := congrArg PowerSeries.constantCoeff hps0
    simp [P.hX0] at hc
  set Dt := 1 - A * X1t ^ 2 * X2t ^ 2
  set Apt := 1 + A * X1t ^ 2 * X2t ^ 2
  have hDt_ne : Dt ≠ 0 := by
    have hqne : (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2 : QuadF C) ≠ 0 := fun h0 =>
      hD_ne (by simpa [D, A, X1, X2] using congrArg (QuadFSA.embedQuadF C) h0)
    have := τ.injective.ne hqne
    simpa [Dt, X1t, X2t, hτA] using this
  have hX3 : QuadFSA.embedQuadF C (addPt P Q).qX = (X1 * Y2 + X2 * Y1) / D := by
    change QuadFSA.embedQuadF C ((P.qX * Q.qY + Q.qX * P.qY) / (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2)) = _
    simp [X1, Y1, X2, Y2, A, D]
  have hY3 : QuadFSA.embedQuadF C (addPt P Q).qY =
      (Y1 * Y2 * Ap - X1 * X2 * (2 * Ap - 2 * A * (X1 ^ 2 + X2 ^ 2))) / D ^ 2 := by
    change QuadFSA.embedQuadF C ((P.qY * Q.qY * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
      P.qX * Q.qX * (2 * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) - 2 * AQuadF C * (P.qX ^ 2 + Q.qX ^ 2))) /
      (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) ^ 2) = _
    simp [X1, Y1, X2, Y2, A, D, Ap, map_ofNat]
  have hX3t : τ (addPt P Q).qX = (X1t * Y2t + X2t * Y1t) / Dt := by
    change τ ((P.qX * Q.qY + Q.qX * P.qY) / (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2)) = _
    simp [X1t, Y1t, X2t, Y2t, hτA, Dt]
  have hY3t : τ (addPt P Q).qY =
      (Y1t * Y2t * Apt - X1t * X2t * (2 * Apt - 2 * A * (X1t ^ 2 + X2t ^ 2))) / Dt ^ 2 := by
    change τ ((P.qY * Q.qY * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) -
      P.qX * Q.qX * (2 * (1 + AQuadF C * P.qX ^ 2 * Q.qX ^ 2) - 2 * AQuadF C * (P.qX ^ 2 + Q.qX ^ 2))) /
      (1 - AQuadF C * P.qX ^ 2 * Q.qX ^ 2) ^ 2) = _
    simp [X1t, Y1t, X2t, Y2t, hτA, Dt, Apt, map_ofNat]
  set e1 : QuadFSA C := if sgn1 then -1 else 1
  set e2 : QuadFSA C := if sgn2 then -1 else 1
  have he1_sq : e1 ^ 2 = 1 := by cases sgn1 <;> simp [e1]
  have he2_sq : e2 ^ 2 = 1 := by cases sgn2 <;> simp [e2]
  have he12 : (if xor sgn1 sgn2 then (-1 : QuadFSA C) else 1) = e1 * e2 := by
    cases sgn1 <;> cases sgn2 <;> simp [e1, e2]
  -- Helper for (inv1 = false, inv2 = true) and symmetric case!
  have hmix : ∀ {u1 v1 u2 v2 u1t v1t u2t v2t ε1 ε2 : QuadFSA C}
      (hu1_sq : v1 ^ 2 = 1 - 2 * u1 ^ 2 + A * u1 ^ 4)
      (hu2_sq : v2 ^ 2 = 1 - 2 * u2 ^ 2 + A * u2 ^ 4)
      (hD0 : 1 - A * u1 ^ 2 * u2 ^ 2 ≠ 0)
      (hDt0 : 1 - A * u1t ^ 2 * u2t ^ 2 ≠ 0)
      (hε1 : ε1 ^ 2 = 1) (hε2 : ε2 ^ 2 = 1)
      (h1X : u1t = -ε1 * u1) (h1Y : v1t = ε1 * v1)
      (h2X : u2t * (sA * u2) = ε2) (h2Y : v2t * (sA * u2 ^ 2) = ε2 * v2),
      let d := 1 - A * u1 ^ 2 * u2 ^ 2
      let ap := 1 + A * u1 ^ 2 * u2 ^ 2
      let dt := 1 - A * u1t ^ 2 * u2t ^ 2
      let apt := 1 + A * u1t ^ 2 * u2t ^ 2
      let x3 := (u1 * v2 + u2 * v1) / d
      let y3 := (v1 * v2 * ap - u1 * u2 * (2 * ap - 2 * A * (u1 ^ 2 + u2 ^ 2))) / d ^ 2
      let x3t := (u1t * v2t + u2t * v1t) / dt
      let y3t := (v1t * v2t * apt - u1t * u2t * (2 * apt - 2 * A * (u1t ^ 2 + u2t ^ 2))) / dt ^ 2
      x3t * (sA * x3) = ε1 * ε2 ∧ y3t * (sA * x3 ^ 2) = ε1 * ε2 * y3 := by
    intro u1 v1 u2 v2 u1t v1t u2t v2t ε1 ε2 hu1_sq hu2_sq hD0 hDt0 hε1 hε2 h1X h1Y h2X h2Y
      d ap dt apt x3 y3 x3t y3t
    have hu2_ne : u2 ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at h2X
      have : (0 : QuadFSA C) = 1 := by rw [← hε2, ← h2X]; simp
      exact zero_ne_one this
    have hu2t_eq : u2t = ε2 / (sA * u2) := by
      rw [eq_div_iff (mul_ne_zero hsA_ne hu2_ne)]; exact h2X
    have hv2t_eq : v2t = ε2 * v2 / (sA * u2 ^ 2) := by
      rw [eq_div_iff (mul_ne_zero hsA_ne (pow_ne_zero 2 hu2_ne))]; exact h2Y
    have hdiff_ne : u2 ^ 2 - u1 ^ 2 ≠ 0 := by
      intro h0
      apply hDt0
      rw [h1X, hu2t_eq]
      have h1 : (1 - A * (-ε1 * u1) ^ 2 * (ε2 / (sA * u2)) ^ 2) * u2 ^ 2 =
          u2 ^ 2 - u1 ^ 2 := by
        have hA2 : A * (ε2 / (sA * u2)) ^ 2 = 1 / u2 ^ 2 := by
          rw [div_pow, mul_pow, hsA_sq, hε2]
          have hAne : A ≠ 0 := by rw [← hsA_sq]; exact pow_ne_zero 2 hsA_ne
          field_simp [hAne, hu2_ne]
        calc (1 - A * (-ε1 * u1) ^ 2 * (ε2 / (sA * u2)) ^ 2) * u2 ^ 2
            = (1 - (ε1 ^ 2 * u1 ^ 2) * (A * (ε2 / (sA * u2)) ^ 2)) * u2 ^ 2 := by ring
          _ = (1 - u1 ^ 2 * (1 / u2 ^ 2)) * u2 ^ 2 := by rw [hε1, one_mul, hA2]
          _ = u2 ^ 2 - u1 ^ 2 := by field_simp [hu2_ne]
      exact (mul_eq_zero.mp (h1.trans h0)).resolve_right (pow_ne_zero 2 hu2_ne)
    have hdt_val : dt = (u2 ^ 2 - u1 ^ 2) / u2 ^ 2 := by
      change 1 - A * u1t ^ 2 * u2t ^ 2 = _
      rw [h1X, hu2t_eq, div_pow, mul_pow (-ε1) u1 2, mul_pow sA u2 2, hsA_sq, hε2]
      have hAne : A ≠ 0 := by rw [← hsA_sq]; exact pow_ne_zero 2 hsA_ne
      field_simp [hAne, hu2_ne]
      linear_combination -u1 ^ 2 * hε1
    have hapt_val : apt = (u2 ^ 2 + u1 ^ 2) / u2 ^ 2 := by
      change 1 + A * u1t ^ 2 * u2t ^ 2 = _
      rw [h1X, hu2t_eq, div_pow, mul_pow (-ε1) u1 2, mul_pow sA u2 2, hsA_sq, hε2]
      have hAne : A ≠ 0 := by rw [← hsA_sq]; exact pow_ne_zero 2 hsA_ne
      field_simp [hAne, hu2_ne]
      linear_combination u1 ^ 2 * hε1
    have hnum_sq : (u2 * v1 - u1 * v2) * (u1 * v2 + u2 * v1) = (u2 ^ 2 - u1 ^ 2) * d := by
      calc (u2 * v1 - u1 * v2) * (u1 * v2 + u2 * v1)
          = u2 ^ 2 * v1 ^ 2 - u1 ^ 2 * v2 ^ 2 := by ring
        _ = u2 ^ 2 * (1 - 2 * u1 ^ 2 + A * u1 ^ 4) - u1 ^ 2 * (1 - 2 * u2 ^ 2 + A * u2 ^ 4) := by
            rw [hu1_sq, hu2_sq]
        _ = (u2 ^ 2 - u1 ^ 2) * (1 - A * u1 ^ 2 * u2 ^ 2) := by ring
    constructor
    · -- x3t * (sA * x3) = ε1 * ε2
      have hx3t_val : x3t = ε1 * ε2 * (u2 * v1 - u1 * v2) / (sA * (u2 ^ 2 - u1 ^ 2)) := by
        dsimp only [x3t]
        rw [h1X, h1Y, hu2t_eq, hv2t_eq, hdt_val]
        field_simp [hsA_ne, hu2_ne, hdiff_ne]; ring
      rw [hx3t_val]
      dsimp only [x3]
      calc ε1 * ε2 * (u2 * v1 - u1 * v2) / (sA * (u2 ^ 2 - u1 ^ 2)) * (sA * ((u1 * v2 + u2 * v1) / d))
          = ε1 * ε2 * ((u2 * v1 - u1 * v2) * (u1 * v2 + u2 * v1)) / ((u2 ^ 2 - u1 ^ 2) * d) := by
            field_simp [hsA_ne, hdiff_ne, hD0]
        _ = ε1 * ε2 * ((u2 ^ 2 - u1 ^ 2) * d) / ((u2 ^ 2 - u1 ^ 2) * d) := by rw [hnum_sq]
        _ = ε1 * ε2 := mul_div_cancel_right₀ _ (mul_ne_zero hdiff_ne hD0)
    · -- y3t * (sA * x3 ^ 2) = ε1 * ε2 * y3
      have hy3t_num :
          (v1t * v2t * apt - u1t * u2t * (2 * apt - 2 * A * (u1t ^ 2 + u2t ^ 2))) * (sA * u2 ^ 4) =
          ε1 * ε2 * (v1 * v2 * (u2 ^ 2 + u1 ^ 2) +
            u1 * u2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1))) := by
        rw [h1X, h1Y, hu2t_eq, hv2t_eq, hapt_val]
        have hAne : A ≠ 0 := by rw [← hsA_sq]; exact pow_ne_zero 2 hsA_ne
        have h1 : A * ((-ε1 * u1) ^ 2 + (ε2 / (sA * u2)) ^ 2) * u2 ^ 2 = A * u1 ^ 2 * u2 ^ 2 + 1 := by
          rw [div_pow, mul_pow sA u2 2, hsA_sq, hε2]
          field_simp [hAne, hu2_ne]
          linear_combination A * u1 ^ 2 * u2 ^ 2 * hε1
        have h2 : (2 * ((u2 ^ 2 + u1 ^ 2) / u2 ^ 2) - 2 * A * ((-ε1 * u1) ^ 2 + (ε2 / (sA * u2)) ^ 2)) * u2 ^ 2 =
            2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1) := by
          have : 2 * A * ((-ε1 * u1) ^ 2 + (ε2 / (sA * u2)) ^ 2) * u2 ^ 2 =
              2 * (A * ((-ε1 * u1) ^ 2 + (ε2 / (sA * u2)) ^ 2) * u2 ^ 2) := by ring
          rw [sub_mul, this, h1]; field_simp [hu2_ne]
        calc (ε1 * v1 * (ε2 * v2 / (sA * u2 ^ 2)) * ((u2 ^ 2 + u1 ^ 2) / u2 ^ 2) -
              -ε1 * u1 * (ε2 / (sA * u2)) *
                (2 * ((u2 ^ 2 + u1 ^ 2) / u2 ^ 2) - 2 * A * ((-ε1 * u1) ^ 2 + (ε2 / (sA * u2)) ^ 2))) *
              (sA * u2 ^ 4)
            = ε1 * ε2 * v1 * v2 * (u2 ^ 2 + u1 ^ 2) +
              ε1 * ε2 * u1 * u2 *
                ((2 * ((u2 ^ 2 + u1 ^ 2) / u2 ^ 2) -
                  2 * A * ((-ε1 * u1) ^ 2 + (ε2 / (sA * u2)) ^ 2)) * u2 ^ 2) := by
                field_simp [hsA_ne, hu2_ne]; ring
          _ = _ := by rw [h2]; ring
      have hy3t_val : y3t = ε1 * ε2 * (v1 * v2 * (u2 ^ 2 + u1 ^ 2) +
          u1 * u2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1))) /
          (sA * (u2 ^ 2 - u1 ^ 2) ^ 2) := by
        dsimp only [y3t]
        rw [hdt_val, div_pow, div_div_eq_mul_div, eq_div_iff (mul_ne_zero hsA_ne (pow_ne_zero 2 hdiff_ne))]
        field_simp [hsA_ne, hu2_ne, hdiff_ne]
        linear_combination hy3t_num
      have hkey : (v1 * v2 * (u2 ^ 2 + u1 ^ 2) +
            u1 * u2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1))) *
            (u1 * v2 + u2 * v1) ^ 2 =
          (v1 * v2 * ap - u1 * u2 * (2 * ap - 2 * A * (u1 ^ 2 + u2 ^ 2))) * (u2 ^ 2 - u1 ^ 2) ^ 2 := by
        have hL : (v1 * v2 * (u2 ^ 2 + u1 ^ 2) +
              u1 * u2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1))) *
              (u1 * v2 + u2 * v1) ^ 2 =
            ((u2 ^ 2 + u1 ^ 2) * (u1 ^ 2 * v2 ^ 2 + u2 ^ 2 * v1 ^ 2) +
              2 * u1 ^ 2 * u2 ^ 2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1))) * (v1 * v2) +
            (2 * u1 * u2 * (u2 ^ 2 + u1 ^ 2) * v1 ^ 2 * v2 ^ 2 +
              u1 * u2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1)) *
                (u1 ^ 2 * v2 ^ 2 + u2 ^ 2 * v1 ^ 2)) := by ring
        rw [hL, hu1_sq, hu2_sq]
        dsimp only [ap]; ring
      rw [hy3t_val]
      dsimp only [x3, y3]
      calc ε1 * ε2 * (v1 * v2 * (u2 ^ 2 + u1 ^ 2) +
              u1 * u2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1))) /
              (sA * (u2 ^ 2 - u1 ^ 2) ^ 2) * (sA * ((u1 * v2 + u2 * v1) / d) ^ 2)
          = ε1 * ε2 * ((v1 * v2 * (u2 ^ 2 + u1 ^ 2) +
              u1 * u2 * (2 * (u2 ^ 2 + u1 ^ 2) - 2 * (A * u1 ^ 2 * u2 ^ 2 + 1))) *
              (u1 * v2 + u2 * v1) ^ 2) / ((u2 ^ 2 - u1 ^ 2) ^ 2 * d ^ 2) := by
            field_simp [hsA_ne, hdiff_ne, hD0]
        _ = ε1 * ε2 * ((v1 * v2 * ap - u1 * u2 * (2 * ap - 2 * A * (u1 ^ 2 + u2 ^ 2))) *
              (u2 ^ 2 - u1 ^ 2) ^ 2) / ((u2 ^ 2 - u1 ^ 2) ^ 2 * d ^ 2) := by rw [hkey]
        _ = ε1 * ε2 * ((v1 * v2 * ap - u1 * u2 * (2 * ap - 2 * A * (u1 ^ 2 + u2 ^ 2))) / d ^ 2) := by
            field_simp [hdiff_ne, hD0]
  -- Now dispatch the 4 combinations of (inv1, inv2)!
  unfold HasTau at hP hQ ⊢
  change (if inv1 then _ else _) at hP
  change (if inv2 then _ else _) at hQ
  cases inv1 <;> cases inv2
  · -- (false, false) -> (false, xor sgn1 sgn2)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at hP hQ ⊢
    rcases hP with ⟨h1X, h1Y⟩
    rcases hQ with ⟨h2X, h2Y⟩
    change X1t = -e1 * X1 at h1X; change Y1t = e1 * Y1 at h1Y
    change X2t = -e2 * X2 at h2X; change Y2t = e2 * Y2 at h2Y
    rw [he12, hX3, hY3, hX3t, hY3t]
    have hDt_eq : Dt = D := by
      calc Dt = 1 - A * (-e1 * X1) ^ 2 * (-e2 * X2) ^ 2 := by rw [show Dt = 1 - A * X1t ^ 2 * X2t ^ 2 from rfl, h1X, h2X]
        _ = 1 - A * (e1 ^ 2 * X1 ^ 2) * (e2 ^ 2 * X2 ^ 2) := by ring
        _ = D := by rw [he1_sq, he2_sq]; change _ = 1 - A * X1 ^ 2 * X2 ^ 2; ring
    have hApt_eq : Apt = Ap := by
      calc Apt = 1 + A * (-e1 * X1) ^ 2 * (-e2 * X2) ^ 2 := by rw [show Apt = 1 + A * X1t ^ 2 * X2t ^ 2 from rfl, h1X, h2X]
        _ = 1 + A * (e1 ^ 2 * X1 ^ 2) * (e2 ^ 2 * X2 ^ 2) := by ring
        _ = Ap := by rw [he1_sq, he2_sq]; change _ = 1 + A * X1 ^ 2 * X2 ^ 2; ring
    rw [hDt_eq, hApt_eq, h1X, h1Y, h2X, h2Y]
    constructor
    · ring
    · have hsum_sq : (-e1 * X1) ^ 2 + (-e2 * X2) ^ 2 = X1 ^ 2 + X2 ^ 2 := by
        calc (-e1 * X1) ^ 2 + (-e2 * X2) ^ 2 = e1 ^ 2 * X1 ^ 2 + e2 ^ 2 * X2 ^ 2 := by ring
          _ = X1 ^ 2 + X2 ^ 2 := by rw [he1_sq, he2_sq]; ring
      rw [hsum_sq]; ring
  · -- (false, true) -> (true, xor sgn1 sgn2)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hP hQ ⊢
    rcases hP with ⟨h1X, h1Y⟩
    rcases hQ with ⟨h2X, h2Y⟩
    rw [he12, hX3, hY3, hX3t, hY3t]
    exact hmix hc1 hc2 hD_ne hDt_ne he1_sq he2_sq h1X h1Y h2X h2Y
  · -- (true, false) -> (true, xor sgn1 sgn2) (by symmetry!)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_xor, Bool.not_false] at hP hQ ⊢
    rcases hP with ⟨h1X, h1Y⟩
    rcases hQ with ⟨h2X, h2Y⟩
    rw [he12, hX3, hY3, hX3t, hY3t]
    have hsym := hmix hc2 hc1
      (by convert hD_ne using 1; ring) (by convert hDt_ne using 1; ring)
      he2_sq he1_sq h2X h2Y h1X h1Y
    rcases hsym with ⟨hX, hY⟩
    constructor
    · convert hX using 1 <;> [ring; ring]
    · convert hY using 1 <;> [ring; ring]
  · -- (true, true) -> (false, xor sgn1 sgn2)
    simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true] at hP hQ ⊢
    rcases hP with ⟨h1X, h1Y⟩
    rcases hQ with ⟨h2X, h2Y⟩
    change X1t * (sA * X1) = e1 at h1X; change Y1t * (sA * X1 ^ 2) = e1 * Y1 at h1Y
    change X2t * (sA * X2) = e2 at h2X; change Y2t * (sA * X2 ^ 2) = e2 * Y2 at h2Y
    have hX1_ne : X1 ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at h1X
      have : (0 : QuadFSA C) = 1 := by rw [← he1_sq, ← h1X]; simp
      exact zero_ne_one this
    have hX2_ne : X2 ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at h2X
      have : (0 : QuadFSA C) = 1 := by rw [← he2_sq, ← h2X]; simp
      exact zero_ne_one this
    have hAne : A ≠ 0 := by rw [← hsA_sq]; exact pow_ne_zero 2 hsA_ne
    have h1X' : X1t = e1 / (sA * X1) := by rw [eq_div_iff (mul_ne_zero hsA_ne hX1_ne)]; exact h1X
    have h1Y' : Y1t = e1 * Y1 / (sA * X1 ^ 2) := by
      rw [eq_div_iff (mul_ne_zero hsA_ne (pow_ne_zero 2 hX1_ne))]; exact h1Y
    have h2X' : X2t = e2 / (sA * X2) := by rw [eq_div_iff (mul_ne_zero hsA_ne hX2_ne)]; exact h2X
    have h2Y' : Y2t = e2 * Y2 / (sA * X2 ^ 2) := by
      rw [eq_div_iff (mul_ne_zero hsA_ne (pow_ne_zero 2 hX2_ne))]; exact h2Y
    have hDt_eq : Dt = -D / (A * X1 ^ 2 * X2 ^ 2) := by
      change 1 - A * X1t ^ 2 * X2t ^ 2 = _
      rw [h1X', h2X', div_pow, div_pow, mul_pow, mul_pow, hsA_sq, he1_sq, he2_sq]
      dsimp only [D]
      field_simp [hAne, hX1_ne, hX2_ne]; ring
    have hApt_eq : Apt = Ap / (A * X1 ^ 2 * X2 ^ 2) := by
      change 1 + A * X1t ^ 2 * X2t ^ 2 = _
      rw [h1X', h2X', div_pow, div_pow, mul_pow, mul_pow, hsA_sq, he1_sq, he2_sq]
      dsimp only [Ap]
      field_simp [hAne, hX1_ne, hX2_ne]; ring
    rw [he12, hX3, hY3, hX3t, hY3t, hDt_eq, hApt_eq, h1X', h1Y', h2X', h2Y']
    constructor
    · field_simp [hsA_ne, hAne, hX1_ne, hX2_ne, hD_ne]
      rw [← hsA_sq]; ring
    · have hsum_t : (e1 / (sA * X1)) ^ 2 + (e2 / (sA * X2)) ^ 2 =
          (X1 ^ 2 + X2 ^ 2) / (A * X1 ^ 2 * X2 ^ 2) := by
        rw [div_pow, div_pow, mul_pow, mul_pow, hsA_sq, he1_sq, he2_sq]
        field_simp [hAne, hX1_ne, hX2_ne]; ring
      rw [hsum_t]
      field_simp [hsA_ne, hAne, hX1_ne, hX2_ne, hD_ne]
      rw [← hsA_sq]; ring

lemma HasTau_nsmulPt {C : SrcCurve} (hnsq : ∀ r : RatFunc QuadSA, r ^ 2 ≠ QuadFSA.FratSA C)
    {τ : QuadF C →+* QuadFSA C}
    (hτA : τ (AQuadF C) = QuadFSA.embedQuadF C (AQuadF C))
    {P : Pt C} {inv sgn : Bool} (hP : HasTau τ P inv sgn) (n : ℕ) :
    HasTau τ (nsmulPt n P) (inv && decide (n % 2 = 1)) (sgn && decide (n % 2 = 1)) := by
  induction n with
  | zero => simpa [nsmulPt] using HasTau_zeroPt τ
  | succ n ih =>
    have hinv : (inv && decide ((n + 1) % 2 = 1)) = xor (inv && decide (n % 2 = 1)) inv := by
      cases inv <;> by_cases hodd : n % 2 = 1 <;>
        simp [hodd, show (n + 1) % 2 = 1 ↔ ¬ n % 2 = 1 by omega]
    have hsgn : (sgn && decide ((n + 1) % 2 = 1)) = xor (sgn && decide (n % 2 = 1)) sgn := by
      cases sgn <;> by_cases hodd : n % 2 = 1 <;>
        simp [hodd, show (n + 1) % 2 = 1 ↔ ¬ n % 2 = 1 by omega]
    rw [hinv, hsgn]
    exact HasTau_addPt hnsq hτA ih hP

lemma HasTau_zsmulPt {C : SrcCurve} (hnsq : ∀ r : RatFunc QuadSA, r ^ 2 ≠ QuadFSA.FratSA C)
    {τ : QuadF C →+* QuadFSA C}
    (hτA : τ (AQuadF C) = QuadFSA.embedQuadF C (AQuadF C))
    {P : Pt C} {inv sgn : Bool} (hP : HasTau τ P inv sgn) (m : ℤ) :
    HasTau τ (zsmulPt m P) (inv && decide (m % 2 = 1)) (sgn && decide (m % 2 = 1)) := by
  cases m with
  | ofNat n =>
    have hm : ((n : ℤ) % 2 = 1) ↔ (n % 2 = 1) := by omega
    simpa [zsmulPt, hm] using HasTau_nsmulPt hnsq hτA hP n
  | negSucc n =>
    have hm : (Int.negSucc n % 2 = 1) ↔ ((n + 1) % 2 = 1) := by omega
    simpa [zsmulPt, hm] using HasTau_negPt (HasTau_nsmulPt hnsq hτA hP (n + 1))

/-- The two explicit `tauQuadF` homomorphisms on `srcA` and `srcB`. -/
noncomputable def tauA : QuadF srcA →+* QuadFSA srcA :=
  QuadFSA.tauQuadF srcA QuadSA.sA QuadSA.sA_ne_zero QuadFSA.tauRat_Frat_srcA

noncomputable def tauB : QuadF srcB →+* QuadFSA srcB :=
  QuadFSA.tauQuadF srcB QuadSA.sB QuadSA.sB_ne_zero QuadFSA.tauRat_Frat_srcB

lemma tauA_AQuadF : tauA (AQuadF srcA) = QuadFSA.embedQuadF srcA (AQuadF srcA) := by
  ext
  · change tauRat QuadSA.sA QuadSA.sA_ne_zero (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C AK)) =
      ofKRat (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C AK))
    rw [tauRat_algebraMap, evalInv_apply, Polynomial.eval₂_C, RingHom.comp_apply,
      RingHom.comp_apply, ofKRat_algebraMap, ofKPoly_apply, Polynomial.map_C]
  · change tauRat QuadSA.sA QuadSA.sA_ne_zero 0 * _ = ofKRat 0
    rw [map_zero, map_zero, zero_mul]

lemma tauB_AQuadF : tauB (AQuadF srcB) = QuadFSA.embedQuadF srcB (AQuadF srcB) := by
  ext
  · change tauRat QuadSA.sB QuadSA.sB_ne_zero (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C AK)) =
      ofKRat (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C AK))
    rw [tauRat_algebraMap, evalInv_apply, Polynomial.eval₂_C, RingHom.comp_apply,
      RingHom.comp_apply, ofKRat_algebraMap, ofKPoly_apply, Polynomial.map_C]
  · change tauRat QuadSA.sB QuadSA.sB_ne_zero 0 * _ = ofKRat 0
    rw [map_zero, map_zero, zero_mul]

lemma HasTau_onePt : HasTau tauA onePt true false := by
  have hsX_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA * X) ≠ 0 := by
    intro h0
    have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) h; simp at this; exact QuadSA.sA_ne_zero this
  have hsX2_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA * X ^ 2) ≠ 0 := by
    intro h0
    have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 2) h; simp at this; exact QuadSA.sA_ne_zero this
  simp only [HasTau, Bool.false_eq_true, ↓reduceIte, one_mul]
  constructor
  · ext
    · simp only [tauA, QuadFSA.tauQuadF, onePt, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.mul_c0, QuadFSA.mul_c1, QuadFSA.ofRat_c0,
        QuadFSA.ofRat_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, tauRat_algebraMap, evalInv_apply,
        Polynomial.eval₂_X, ofKRat_algebraMap, ofKPoly_apply, Polynomial.map_X, map_zero,
        mul_zero, zero_mul, add_zero, QuadFSA.one_c0]
      rw [← map_mul, inv_mul_cancel₀ hsX_ne]
    · simp [tauA, QuadFSA.tauQuadF, onePt, sAQuadFSA, QuadFSA.embedQuadF]
  · ext
    · simp [tauA, QuadFSA.tauQuadF, onePt, sAQuadFSA, QuadFSA.embedQuadF, sq]
    · simp only [tauA, QuadFSA.tauQuadF, onePt, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, sq, QuadFSA.mul_c0, QuadFSA.mul_c1, QuadFSA.ofRat_c0,
        QuadFSA.ofRat_c1, QuadF.y_c0, QuadF.y_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, map_zero, map_one,
        one_mul, mul_zero, zero_mul, add_zero, zero_add, ofKRat_algebraMap, ofKPoly_apply,
        Polynomial.map_X]
      rw [← map_mul, ← map_mul, ← sq, inv_mul_cancel₀ hsX2_ne]

private lemma ofK_eq_ofK_mul {a b c : K} (h : a = b * c) :
    QuadSA.ofK a = QuadSA.ofK b * QuadSA.ofK c := by rw [← map_mul, h]

private lemma ofK_mul_eq_mul {a b c d : K} (h : a * b = c * d) :
    QuadSA.ofK a * QuadSA.ofK b = QuadSA.ofK c * QuadSA.ofK d := by rw [← map_mul, ← map_mul, h]

lemma HasTau_phi5Pt : HasTau tauA phi5Pt true true := by
  have hsA := QuadSA.sA_ne_zero
  have hN5_deg : N5_poly.natDegree ≤ 5 := by
    simp only [N5_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hD5_deg : D5_poly.natDegree ≤ 4 := by
    simp only [D5_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hW5_deg : W5_poly.natDegree ≤ 8 := by
    simp only [W5_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hs4 : QuadSA.sA ^ 4 = QuadSA.ofK (AK ^ 2) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, QuadSA.sA_sq, map_pow]
  have hs6 : QuadSA.sA ^ 6 = QuadSA.ofK (AK ^ 3) := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, QuadSA.sA_sq, map_pow]
  have hs8 : QuadSA.sA ^ 8 = QuadSA.ofK (AK ^ 4) := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, QuadSA.sA_sq, map_pow]
  have hN5_c : ∀ k, N5_poly.coeff k =
      if k = 1 then mkK 0 0 0 1 else if k = 3 then mkK 0 0 (-5 / 2) (-1 / 2)
      else if k = 5 then mkK 0 0 (1 / 2) (1 / 4) else 0 := fun k => by
    simp only [N5_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    split_ifs <;> (try omega) <;> ring
  have hD5_c : ∀ k, D5_poly.coeff k =
      if k = 0 then 1 else if k = 2 then mkK (-5 / 2) (-1 / 2) 0 0
      else if k = 4 then mkK (5 / 4) (1 / 2) 0 0 else 0 := fun k => by
    simp only [D5_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> (try omega) <;> ring
  have hW5_c : ∀ k, W5_poly.coeff k =
      if k = 0 then 1 else if k = 2 then mkK 1 (-1) 0 0
      else if k = 4 then mkK 0 (1 / 2) 0 0 else if k = 6 then mkK (-3 / 4) (-1 / 4) 0 0
      else if k = 8 then mkK (9 / 16) (1 / 4) 0 0 else 0 := fun k => by
    simp only [W5_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> (try omega) <;> ring
  -- Exact polynomial reversal identities for phi5!
  have hrevN : sRevPoly QuadSA.sA 5 N5_poly = Polynomial.C (QuadSA.ofK (iK * AK)) * ofKPoly D5_poly := by
    apply Polynomial.ext; intro k
    rw [coeff_sRevPoly, Polynomial.coeff_C_mul, ofKPoly_apply, Polynomial.coeff_map, hN5_c, hD5_c]
    match k with
    | 0 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.reduceEqDiff, map_one]
      congr 1; ext <;> simp [mkK, iK, iOK, OK.toK, AK]
    | 1 => simp only [show (1 : ℕ) ≤ 5 by decide, ↓reduceIte, show (5 : ℕ) - 1 = 4 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 2 =>
      simp only [show (2 : ℕ) ≤ 5 by decide, ↓reduceIte, show (5 : ℕ) - 2 = 3 by rfl, Nat.reduceEqDiff, QuadSA.sA_sq]
      apply ofK_mul_eq_mul; ext <;> simp [mkK, iK, iOK, OK.toK, AK] <;> norm_num
    | 3 => simp only [show (3 : ℕ) ≤ 5 by decide, ↓reduceIte, show (5 : ℕ) - 3 = 2 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 4 =>
      simp only [show (4 : ℕ) ≤ 5 by decide, ↓reduceIte, show (5 : ℕ) - 4 = 1 by rfl, Nat.reduceEqDiff, hs4]
      apply ofK_mul_eq_mul; ext <;> simp [mkK, iK, iOK, OK.toK, AK, sq] <;> norm_num
    | 5 => simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | k + 6 =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero, mul_zero]
  have hrevD : X * sRevPoly QuadSA.sA 4 D5_poly = Polynomial.C (QuadSA.ofK (-(iK * AK))) * ofKPoly N5_poly := by
    apply Polynomial.ext; intro k
    rw [Polynomial.coeff_C_mul, ofKPoly_apply, Polynomial.coeff_map, hN5_c]
    match k with
    | 0 =>
      rw [Polynomial.coeff_X_mul_zero]
      simp only [Nat.reduceEqDiff, ↓reduceIte, map_zero, mul_zero]
    | 1 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD5_c]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.reduceEqDiff]
      apply ofK_eq_ofK_mul; ext <;> (simp [mkK, iK, iOK, OK.toK, AK]; try norm_num)
    | 2 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD5_c]
      simp only [show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 1 = 3 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 3 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD5_c]
      simp only [show (2 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 2 = 2 by rfl, Nat.reduceEqDiff, QuadSA.sA_sq]
      apply ofK_mul_eq_mul; ext <;> simp [mkK, iK, iOK, OK.toK, AK] <;> norm_num
    | 4 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD5_c]
      simp only [show (3 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 3 = 1 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 5 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD5_c]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.reduceEqDiff, hs4, map_one, one_mul]
      apply ofK_eq_ofK_mul; ext <;> simp [mkK, iK, iOK, OK.toK, AK, sq]
    | k + 6 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero, mul_zero]
  have hrevW : sRevPoly QuadSA.sA 8 W5_poly = Polynomial.C (QuadSA.ofK (AK ^ 2)) * ofKPoly W5_poly := by
    apply Polynomial.ext; intro k
    rw [coeff_sRevPoly, Polynomial.coeff_C_mul, ofKPoly_apply, Polynomial.coeff_map, hW5_c, hW5_c]
    match k with
    | 0 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.reduceEqDiff, map_one]
      congr 1; ext <;> simp [mkK, AK, sq] <;> norm_num
    | 1 => simp only [show (1 : ℕ) ≤ 8 by decide, ↓reduceIte, show (8 : ℕ) - 1 = 7 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 2 =>
      simp only [show (2 : ℕ) ≤ 8 by decide, ↓reduceIte, show (8 : ℕ) - 2 = 6 by rfl, Nat.reduceEqDiff, QuadSA.sA_sq]
      apply ofK_mul_eq_mul; ext <;> simp [mkK, AK, sq] <;> norm_num
    | 3 => simp only [show (3 : ℕ) ≤ 8 by decide, ↓reduceIte, show (8 : ℕ) - 3 = 5 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 4 =>
      simp only [show (4 : ℕ) ≤ 8 by decide, ↓reduceIte, show (8 : ℕ) - 4 = 4 by rfl, Nat.reduceEqDiff, hs4]
      apply ofK_mul_eq_mul; ext <;> simp [mkK, AK, sq] <;> norm_num
    | 5 => simp only [show (5 : ℕ) ≤ 8 by decide, ↓reduceIte, show (8 : ℕ) - 5 = 3 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 6 =>
      simp only [show (6 : ℕ) ≤ 8 by decide, ↓reduceIte, show (8 : ℕ) - 6 = 2 by rfl, Nat.reduceEqDiff, hs6]
      apply ofK_mul_eq_mul; ext <;> simp [mkK, AK, pow_succ] <;> norm_num
    | 7 => simp only [show (7 : ℕ) ≤ 8 by decide, ↓reduceIte, show (8 : ℕ) - 7 = 1 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 8 =>
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.reduceEqDiff, hs8, map_one, one_mul]
      apply ofK_eq_ofK_mul; ext <;> simp [mkK, AK, pow_succ] <;> norm_num
    | k + 9 =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), map_zero, mul_zero]
  -- Non-vanishing of denominators in RatFunc QuadSA
  have hne_poly : ∀ P : Polynomial QuadSA, P ≠ 0 → algebraMap (Polynomial QuadSA) (RatFunc QuadSA) P ≠ 0 :=
    fun P hP h0 => hP (RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm))
  have hD5_ne : ofKPoly D5_poly ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0
    simp [ofKPoly_apply, D5_poly] at this
  have hN5_ne : ofKPoly N5_poly ≠ 0 := fun h0 => by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) h0
    rw [ofKPoly_apply, Polynomial.coeff_map, hN5_c] at this
    simp only [↓reduceIte] at this
    have h := congrArg (fun z : K => z.im.im) (QuadSA.ofK_injective (this.trans (map_zero _).symm))
    simp [mkK] at h
  have hiAK_ne : QuadSA.ofK (iK * AK) ≠ 0 := fun h0 => by
    have h := congrArg (fun z : K => z.im.re) (QuadSA.ofK_injective (h0.trans (map_zero _).symm))
    simp [iK, iOK, OK.toK, AK] at h
  have hsX_ne : Polynomial.C QuadSA.sA * (X : Polynomial QuadSA) ≠ 0 := fun h0 => by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) h0; simp at this; exact hsA this
  have hX_ne : (X : Polynomial QuadSA) ≠ 0 := Polynomial.X_ne_zero
  have htauN : tauRat QuadSA.sA hsA (algebraMap (Polynomial K) (RatFunc K) N5_poly) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (iK * AK)) * ofKPoly D5_poly) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sA * X) ^ 5) := by
    rw [tauRat_algebraMap, evalInv_eq_sRevPoly hsA hN5_deg, hrevN]
  have htauD : tauRat QuadSA.sA hsA (algebraMap (Polynomial K) (RatFunc K) D5_poly) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (-(iK * AK))) * ofKPoly N5_poly) /
      (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) X *
       algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sA * X) ^ 4)) := by
    rw [tauRat_algebraMap, evalInv_eq_sRevPoly hsA hD5_deg]
    have h := congrArg (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)) hrevD
    rw [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)) X] at h
    rw [div_eq_div_iff (hne_poly _ (pow_ne_zero 4 hsX_ne)) (mul_ne_zero (hne_poly _ hX_ne) (hne_poly _ (pow_ne_zero 4 hsX_ne)))]
    linear_combination (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sA * X) ^ 4)) * h
  have htauW : tauRat QuadSA.sA hsA (algebraMap (Polynomial K) (RatFunc K) W5_poly) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (AK ^ 2)) * ofKPoly W5_poly) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sA * X) ^ 8) := by
    rw [tauRat_algebraMap, evalInv_eq_sRevPoly hsA hW5_deg, hrevW]
  have hneg_iAK : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (-(iK * AK)))) =
      -algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (iK * AK))) := by
    rw [map_neg, map_neg, map_neg]
  have hqX_c0 : phi5Pt.qX.c0 =
      algebraMap (Polynomial K) (RatFunc K) N5_poly / algebraMap (Polynomial K) (RatFunc K) D5_poly := rfl
  have hqX_c1 : phi5Pt.qX.c1 = 0 := rfl
  have hqY_c0 : phi5Pt.qY.c0 = 0 := by
    change (QuadF.ofRat srcA _ * QuadF.y srcA).c0 = 0
    rw [QuadF.mul_c0, QuadF.ofRat_c1, QuadF.y_c0, mul_zero, mul_zero, zero_mul, add_zero]
  have hqY_c1 : phi5Pt.qY.c1 =
      algebraMap (Polynomial K) (RatFunc K) W5_poly / algebraMap (Polynomial K) (RatFunc K) D5_poly ^ 2 := by
    change (QuadF.ofRat srcA _ * QuadF.y srcA).c1 = _
    rw [QuadF.mul_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0, QuadF.y_c1, mul_one, zero_mul, add_zero]
  simp only [HasTau, ↓reduceIte]
  constructor
  · ext
    · simp only [tauA, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.mul_c0, QuadFSA.mul_c1, QuadFSA.ofRat_c0,
        QuadFSA.ofRat_c1, QuadFSA.neg_c0, QuadFSA.one_c0, hqX_c0, hqX_c1, map_zero,
        mul_zero, zero_mul, add_zero]
      rw [map_div₀, map_div₀, htauN, htauD, ofKRat_algebraMap, ofKRat_algebraMap]
      simp only [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
        map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)), hneg_iAK]
      have ha1 := hne_poly _ hD5_ne
      have ha2 := hne_poly _ hN5_ne
      have ha3 := hne_poly _ (Polynomial.C_ne_zero.mpr hiAK_ne)
      have ha4 := hne_poly _ (Polynomial.C_ne_zero.mpr hsA)
      have ha5 := hne_poly _ hX_ne
      field_simp [ha1, ha2, ha3, ha4, ha5]
    · simp only [tauA, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.mul_c0, QuadFSA.mul_c1, QuadFSA.ofRat_c0,
        QuadFSA.ofRat_c1, QuadFSA.neg_c1, QuadFSA.one_c1, hqX_c1, map_zero, mul_zero, zero_mul,
        add_zero, neg_zero]
  · ext
    · simp only [tauA, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.sq_c0, QuadFSA.sq_c1, QuadFSA.mul_c0,
        QuadFSA.mul_c1, QuadFSA.ofRat_c0, QuadFSA.ofRat_c1, QuadFSA.neg_c0, QuadFSA.neg_c1,
        QuadFSA.one_c0, QuadFSA.one_c1, hqX_c1, hqY_c0, map_zero, mul_zero, zero_mul,
        add_zero, neg_zero]
    · simp only [tauA, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.sq_c0, QuadFSA.sq_c1, QuadFSA.mul_c0,
        QuadFSA.mul_c1, QuadFSA.ofRat_c0, QuadFSA.ofRat_c1, QuadFSA.neg_c1,
        hqX_c0, hqX_c1, hqY_c0, hqY_c1, map_zero, mul_zero,
        zero_mul, add_zero, zero_add, neg_one_mul, zero_pow (by norm_num : 2 ≠ 0)]
      rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, htauW, htauD]
      simp only [ofKRat_algebraMap]
      simp only [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
        map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)), hneg_iAK]
      have hAK2 : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (AK ^ 2))) =
          -(algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (iK * AK)))) ^ 2 := by
        rw [← map_pow, ← map_pow, ← map_pow, ← map_neg, ← map_neg, ← map_neg, mul_pow, iK_sq, neg_one_mul, neg_neg]
      rw [hAK2]
      have ha1 := hne_poly _ hD5_ne
      have ha2 := hne_poly _ hN5_ne
      have ha3 := hne_poly _ (Polynomial.C_ne_zero.mpr hiAK_ne)
      have ha4 := hne_poly _ (Polynomial.C_ne_zero.mpr hsA)
      have ha5 := hne_poly _ hX_ne
      field_simp [ha1, ha2, ha3, ha4, ha5]

lemma HasTau_psiBarPt : HasTau tauB psiBarPt false true := by
  have hsB := QuadSA.sB_ne_zero
  have hne_poly : ∀ P : Polynomial QuadSA, P ≠ 0 → algebraMap (Polynomial QuadSA) (RatFunc QuadSA) P ≠ 0 :=
    fun P hP h0 => hP (RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm))
  have hsX2_ne : Polynomial.C QuadSA.sB * (X ^ 2 : Polynomial QuadSA) ≠ 0 := fun h0 => by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 2) h0; simp at this; exact hsB this
  have hQB_ne : ofKPoly Q_B_poly ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [ofKPoly_apply, Q_B_poly] at this
  have htauQB : tauRat QuadSA.sB hsB (algebraMap (Polynomial K) (RatFunc K) Q_B_poly) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly Q_B_poly) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sB * X ^ 2) ^ 2) := by
    have h := QuadFSA.tauRat_Frat_srcB
    have hsrcB : srcB.Fpoly = Q_B_poly := rfl
    simp only [QuadF.Frat, QuadFSA.FratSA, hsrcB, ofKRat_algebraMap, inv_pow, ← map_pow] at h
    rw [h, div_eq_mul_inv]
  have htauM : tauRat QuadSA.sB hsB (algebraMap (Polynomial K) (RatFunc K) Mpsi_poly) =
      -(algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly Mpsi_poly)) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sB * X ^ 2) ^ 2) := by
    rw [tauRat_algebraMap, evalInv_eq_sRevPoly hsB (d := 4) (by
      simp only [Mpsi_poly]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))]
    have hMpsi_c : ∀ k, Mpsi_poly.coeff k =
        if k = 0 then 1 else if k = 4 then -(4 * AbarK) else 0 := fun k => by
      simp only [Mpsi_poly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      split_ifs <;> (try omega) <;> ring
    have hsrev : sRevPoly QuadSA.sB 4 Mpsi_poly =
        -Polynomial.C (QuadSA.ofK (4 * AbarK)) * ofKPoly Mpsi_poly := by
      apply Polynomial.ext; intro k
      rw [coeff_sRevPoly, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, ofKPoly_apply,
        Polynomial.coeff_map, hMpsi_c, hMpsi_c]
      match k with
      | 0 => simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.reduceEqDiff, map_neg, map_one]
      | 1 => simp only [show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 1 = 3 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero, neg_zero]
      | 2 => simp only [show (2 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 2 = 2 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero, neg_zero]
      | 3 => simp only [show (3 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 3 = 1 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero, neg_zero]
      | 4 =>
        have hs4 : QuadSA.sB ^ 4 = QuadSA.ofK (4 * AbarK) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, QuadSA.sB_sq]
        simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.reduceEqDiff, map_one, one_mul, map_neg, hs4]
        ring
      | k + 5 => rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero, mul_zero, neg_zero]
    rw [hsrev]
    have hpow4 : ((Polynomial.C QuadSA.sB * X) ^ 4 : Polynomial QuadSA) =
        Polynomial.C (QuadSA.ofK (4 * AbarK)) * (Polynomial.C QuadSA.sB * X ^ 2) ^ 2 := by
      have : Polynomial.C QuadSA.sB ^ 2 = Polynomial.C (QuadSA.ofK (4 * AbarK)) := by
        rw [← map_pow, QuadSA.sB_sq]
      calc (Polynomial.C QuadSA.sB * X) ^ 4 = Polynomial.C QuadSA.sB ^ 2 * (Polynomial.C QuadSA.sB * X ^ 2) ^ 2 := by ring
        _ = Polynomial.C (QuadSA.ofK (4 * AbarK)) * (Polynomial.C QuadSA.sB * X ^ 2) ^ 2 := by rw [this]
    have hB_ne : Polynomial.C (QuadSA.ofK (4 * AbarK)) ≠ (0 : Polynomial QuadSA) := fun h0 => by
      have hc := congrArg (fun Q : Polynomial QuadSA => Q.coeff 0) h0
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
      have hre := congrArg (fun z : K => z.re.re) (QuadSA.ofK_injective (hc.trans (map_zero _).symm))
      simp [AbarK] at hre
    rw [hpow4]
    simp only [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
      map_neg (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)), neg_mul]
    rw [show -((algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (4 * AbarK)))) *
        (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly Mpsi_poly))) =
        (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (4 * AbarK)))) *
        (-(algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly Mpsi_poly))) by ring]
    exact mul_div_mul_left _ _ (hne_poly _ hB_ne)
  have htau2X : tauRat QuadSA.sB hsB (algebraMap (Polynomial K) (RatFunc K) (-2 * X)) =
      -2 / algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB * X) := by
    rw [tauRat_algebraMap, evalInv_apply]
    simp [div_eq_mul_inv]
  have hqX_c0 : psiBarPt.qX.c0 = 0 := by
    change (QuadF.ofRat srcB _ * QuadF.y srcB).c0 = 0
    rw [QuadF.mul_c0, QuadF.ofRat_c1, QuadF.y_c0, mul_zero, mul_zero, zero_mul, add_zero]
  have hqX_c1 : psiBarPt.qX.c1 =
      algebraMap (Polynomial K) (RatFunc K) (-2 * X) / algebraMap (Polynomial K) (RatFunc K) Q_B_poly := by
    change (QuadF.ofRat srcB _ * QuadF.y srcB).c1 = _
    rw [QuadF.mul_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0, QuadF.y_c1, mul_one, zero_mul, add_zero]
  have hqY_c0 : psiBarPt.qY.c0 =
      algebraMap (Polynomial K) (RatFunc K) Mpsi_poly / algebraMap (Polynomial K) (RatFunc K) Q_B_poly := rfl
  have hqY_c1 : psiBarPt.qY.c1 = 0 := rfl
  simp only [HasTau, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul, neg_one_mul]
  constructor
  · ext
    · change tauRat QuadSA.sB hsB psiBarPt.qX.c0 = ofKRat psiBarPt.qX.c0
      rw [hqX_c0, map_zero, map_zero]
    · change tauRat QuadSA.sB hsB psiBarPt.qX.c1 *
          (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB * X ^ 2))⁻¹ =
        ofKRat psiBarPt.qX.c1
      rw [hqX_c1, map_div₀, map_div₀, htau2X, htauQB, ofKRat_algebraMap, ofKRat_algebraMap,
        ofKPoly_apply (-2 * X), Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_X]
      simp only [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
        map_neg (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
        map_ofNat (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
        map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA))]
      have ha1 := hne_poly _ hQB_ne
      have ha2 := hne_poly _ (Polynomial.C_ne_zero.mpr hsB)
      have ha3 := hne_poly _ Polynomial.X_ne_zero
      field_simp [ha1, ha2, ha3]
  · ext
    · change tauRat QuadSA.sB hsB psiBarPt.qY.c0 = -(ofKRat psiBarPt.qY.c0)
      rw [hqY_c0, map_div₀, map_div₀, htauM, htauQB, ofKRat_algebraMap, ofKRat_algebraMap]
      have ha1 := hne_poly _ hQB_ne
      have ha2 := hne_poly _ (pow_ne_zero 2 hsX2_ne)
      field_simp [ha1, ha2]
    · change tauRat QuadSA.sB hsB psiBarPt.qY.c1 * _ = -(ofKRat psiBarPt.qY.c1)
      rw [hqY_c1, map_zero, map_zero, zero_mul, neg_zero]

lemma HasTau_phi3Pt : HasTau tauB phi3Pt true false := by
  have hsA := QuadSA.sA_ne_zero
  have hsB := QuadSA.sB_ne_zero
  have hN3_deg : N3_poly.natDegree ≤ 3 := by
    simp only [N3_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hD3_deg : D3_poly.natDegree ≤ 2 := by
    simp only [D3_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hM3_deg : M3_poly.natDegree ≤ 4 := by
    simp only [M3_poly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hsB4 : QuadSA.sB ^ 4 = QuadSA.ofK ((4 * AbarK) ^ 2) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, QuadSA.sB_sq, map_pow]
  set lam3 : K := (1 - iK) * (4 * AbarK)
  set mu3 : K := mkK (1 / 2) 0 (1 / 2) 0
  have hN3_c : ∀ k, N3_poly.coeff k =
      if k = 1 then mkK 1 0 0 1 else if k = 3 then mkK 2 (-1) (-2) 1 else 0 := fun k => by
    simp only [N3_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    split_ifs <;> (try omega) <;> ring
  have hD3_c : ∀ k, D3_poly.coeff k =
      if k = 0 then 1 else if k = 2 then mkK (1 / 2) (-1 / 2) (1 / 2) (1 / 2) else 0 := fun k => by
    simp only [D3_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> (try omega) <;> ring
  have hM3_c : ∀ k, M3_poly.coeff k =
      if k = 0 then 1 else if k = 2 then mkK 3 (-1) 1 (-1)
      else if k = 4 then mkK 2 (-1) 0 0 else 0 := fun k => by
    simp only [M3_poly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> (try omega) <;> ring
  have hrevN : sRevPoly QuadSA.sB 3 N3_poly = Polynomial.C (QuadSA.ofK lam3) * ofKPoly D3_poly := by
    apply Polynomial.ext; intro k
    rw [coeff_sRevPoly, Polynomial.coeff_C_mul, ofKPoly_apply, Polynomial.coeff_map, hN3_c, hD3_c]
    match k with
    | 0 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.reduceEqDiff, map_one]
      congr 1; ext <;> simp [lam3, mkK, iK, iOK, OK.toK, AbarK] <;> norm_num
    | 1 => simp only [show (1 : ℕ) ≤ 3 by decide, ↓reduceIte, show (3 : ℕ) - 1 = 2 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 2 =>
      simp only [show (2 : ℕ) ≤ 3 by decide, ↓reduceIte, show (3 : ℕ) - 2 = 1 by rfl, Nat.reduceEqDiff, QuadSA.sB_sq]
      apply ofK_mul_eq_mul; ext <;> simp [lam3, mkK, iK, iOK, OK.toK, AbarK] <;> norm_num
    | 3 => simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | k + 4 =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero, mul_zero]
  have hrevD : X * sRevPoly QuadSA.sB 2 D3_poly = Polynomial.C (QuadSA.ofK mu3) * ofKPoly N3_poly := by
    apply Polynomial.ext; intro k
    rw [Polynomial.coeff_C_mul, ofKPoly_apply, Polynomial.coeff_map, hN3_c]
    match k with
    | 0 =>
      rw [Polynomial.coeff_X_mul_zero]
      simp only [Nat.reduceEqDiff, ↓reduceIte, map_zero, mul_zero]
    | 1 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD3_c]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.reduceEqDiff]
      apply ofK_eq_ofK_mul; ext <;> (simp [mu3, mkK]; try norm_num)
    | 2 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD3_c]
      simp only [show (1 : ℕ) ≤ 2 by decide, ↓reduceIte, show (2 : ℕ) - 1 = 1 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 3 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, hD3_c]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.reduceEqDiff, QuadSA.sB_sq, map_one, one_mul]
      apply ofK_eq_ofK_mul; ext <;> simp [mu3, mkK, AbarK] <;> norm_num
    | k + 4 =>
      rw [Polynomial.coeff_X_mul, coeff_sRevPoly, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), map_zero, mul_zero]
  have hrevM : sRevPoly QuadSA.sB 4 M3_poly = Polynomial.C (QuadSA.ofK (4 * AbarK)) * ofKPoly M3_poly := by
    apply Polynomial.ext; intro k
    rw [coeff_sRevPoly, Polynomial.coeff_C_mul, ofKPoly_apply, Polynomial.coeff_map, hM3_c, hM3_c]
    match k with
    | 0 =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.reduceEqDiff, map_one]
      congr 1; ext <;> simp [mkK, AbarK] <;> norm_num
    | 1 => simp only [show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 1 = 3 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 2 =>
      simp only [show (2 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 2 = 2 by rfl, Nat.reduceEqDiff, QuadSA.sB_sq]
      apply ofK_mul_eq_mul; ext <;> simp [mkK, AbarK] <;> norm_num
    | 3 => simp only [show (3 : ℕ) ≤ 4 by decide, ↓reduceIte, show (4 : ℕ) - 3 = 1 by rfl, Nat.reduceEqDiff, map_zero, zero_mul, mul_zero]
    | 4 =>
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.reduceEqDiff, hsB4, map_one, one_mul]
      apply ofK_eq_ofK_mul; ext <;> simp [mkK, AbarK, sq] <;> norm_num
    | k + 5 =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero, mul_zero]
  have hne_poly : ∀ P : Polynomial QuadSA, P ≠ 0 → algebraMap (Polynomial QuadSA) (RatFunc QuadSA) P ≠ 0 :=
    fun P hP h0 => hP (RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm))
  have hD3_ne : ofKPoly D3_poly ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [ofKPoly_apply, D3_poly] at this
  have hN3_ne : ofKPoly N3_poly ≠ 0 := fun h0 => by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) h0
    rw [ofKPoly_apply, Polynomial.coeff_map, hN3_c] at this
    simp only [↓reduceIte] at this
    have h := congrArg (fun z : K => z.re.re) (QuadSA.ofK_injective (this.trans (map_zero _).symm))
    simp [mkK] at h
  have hmu3_ne : QuadSA.ofK mu3 ≠ 0 := fun h0 => by
    have h := congrArg (fun z : K => z.re.re) (QuadSA.ofK_injective (h0.trans (map_zero _).symm))
    simp [mu3, mkK] at h
  have hsBX_ne : Polynomial.C QuadSA.sB * (X : Polynomial QuadSA) ≠ 0 := fun h0 => by
    have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) h0; simp at this; exact hsB this
  -- Key QuadSA constant identities:
  have hconst1 : QuadSA.ofK lam3 * QuadSA.sA = QuadSA.sB * QuadSA.ofK mu3 := by
    have h2ne : (2 : QuadSA) ≠ 0 := fun h => two_ne_zero_K (congrArg QuadSA.re h)
    unfold QuadSA.sB
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h2ne hsA)]
    calc QuadSA.ofK lam3 * QuadSA.sA * (2 * QuadSA.sA)
        = QuadSA.ofK (2 * lam3) * QuadSA.sA ^ 2 := by rw [map_mul QuadSA.ofK 2 lam3, map_ofNat]; ring
      _ = QuadSA.ofK (2 * lam3 * AK) := by rw [QuadSA.sA_sq, ← map_mul]
      _ = QuadSA.ofK (iK * mu3) := by
          congr 1; ext <;> simp [lam3, mu3, mkK, iK, iOK, OK.toK, AK, AbarK] <;> norm_num
      _ = QuadSA.ofK iK * QuadSA.ofK mu3 := map_mul _ _ _
  have hconst2 : QuadSA.ofK (4 * AbarK) * QuadSA.sA = QuadSA.sB * QuadSA.ofK mu3 ^ 2 := by
    have h2ne : (2 : QuadSA) ≠ 0 := fun h => two_ne_zero_K (congrArg QuadSA.re h)
    unfold QuadSA.sB
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h2ne hsA)]
    calc QuadSA.ofK (4 * AbarK) * QuadSA.sA * (2 * QuadSA.sA)
        = QuadSA.ofK (8 * AbarK) * QuadSA.sA ^ 2 := by
            rw [map_mul QuadSA.ofK 4 AbarK, map_ofNat, map_mul QuadSA.ofK 8 AbarK, map_ofNat]; ring
      _ = QuadSA.ofK (8 * AbarK * AK) := by rw [QuadSA.sA_sq, ← map_mul]
      _ = QuadSA.ofK (iK * mu3 ^ 2) := by
          congr 1; ext <;> simp [mu3, mkK, iK, iOK, OK.toK, AK, AbarK, sq] <;> norm_num
      _ = QuadSA.ofK iK * QuadSA.ofK mu3 ^ 2 := by rw [map_mul, map_pow]
  have htauN : tauRat QuadSA.sB hsB (algebraMap (Polynomial K) (RatFunc K) N3_poly) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK lam3) * ofKPoly D3_poly) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sB * X) ^ 3) := by
    rw [tauRat_algebraMap, evalInv_eq_sRevPoly hsB hN3_deg, hrevN]
  have htauD : tauRat QuadSA.sB hsB (algebraMap (Polynomial K) (RatFunc K) D3_poly) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK mu3) * ofKPoly N3_poly) /
      (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) X *
       algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sB * X) ^ 2)) := by
    rw [tauRat_algebraMap, evalInv_eq_sRevPoly hsB hD3_deg]
    have h := congrArg (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)) hrevD
    rw [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)) X] at h
    rw [div_eq_div_iff (hne_poly _ (pow_ne_zero 2 hsBX_ne))
      (mul_ne_zero (hne_poly _ Polynomial.X_ne_zero) (hne_poly _ (pow_ne_zero 2 hsBX_ne)))]
    linear_combination (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sB * X) ^ 2)) * h
  have htauM : tauRat QuadSA.sB hsB (algebraMap (Polynomial K) (RatFunc K) M3_poly) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (4 * AbarK)) * ofKPoly M3_poly) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C QuadSA.sB * X) ^ 4) := by
    rw [tauRat_algebraMap, evalInv_eq_sRevPoly hsB hM3_deg, hrevM]
  have hc1_r : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK lam3)) *
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB) *
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK mu3)) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hconst1]
  have hc2_r : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (4 * AbarK))) *
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB) *
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK mu3)) ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hconst2]
  have ha_sA : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) ≠ 0 :=
    hne_poly _ (Polynomial.C_ne_zero.mpr hsA)
  have hlam3_eq : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK lam3)) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB) *
        algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK mu3)) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) := by
    rw [eq_div_iff ha_sA]; exact hc1_r
  have h4A_eq : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK (4 * AbarK))) =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sB) *
        algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C (QuadSA.ofK mu3)) ^ 2 /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) := by
    rw [eq_div_iff ha_sA]; exact hc2_r
  have hqX_c0 : phi3Pt.qX.c0 =
      algebraMap (Polynomial K) (RatFunc K) N3_poly / algebraMap (Polynomial K) (RatFunc K) D3_poly := rfl
  have hqX_c1 : phi3Pt.qX.c1 = 0 := rfl
  have hqY_c0 : phi3Pt.qY.c0 = 0 := by
    change (QuadF.ofRat srcB _ * QuadF.y srcB).c0 = 0
    rw [QuadF.mul_c0, QuadF.ofRat_c1, QuadF.y_c0, mul_zero, mul_zero, zero_mul, add_zero]
  have hqY_c1 : phi3Pt.qY.c1 =
      algebraMap (Polynomial K) (RatFunc K) M3_poly / algebraMap (Polynomial K) (RatFunc K) D3_poly ^ 2 := by
    change (QuadF.ofRat srcB _ * QuadF.y srcB).c1 = _
    rw [QuadF.mul_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, QuadF.y_c0, QuadF.y_c1, mul_one, zero_mul, add_zero]
  simp only [HasTau, Bool.false_eq_true, ↓reduceIte, one_mul]
  constructor
  · ext
    · simp only [tauB, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.mul_c0, QuadFSA.mul_c1, QuadFSA.ofRat_c0,
        QuadFSA.ofRat_c1, QuadFSA.one_c0, hqX_c0, hqX_c1, map_zero, mul_zero, zero_mul, add_zero]
      rw [map_div₀, map_div₀, htauN, htauD, ofKRat_algebraMap, ofKRat_algebraMap]
      simp only [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
        map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)), hlam3_eq]
      have ha1 := hne_poly _ hD3_ne
      have ha2 := hne_poly _ hN3_ne
      have ha3 := hne_poly _ (Polynomial.C_ne_zero.mpr hmu3_ne)
      have ha4 := hne_poly _ (Polynomial.C_ne_zero.mpr hsB)
      have ha5 := hne_poly _ Polynomial.X_ne_zero
      field_simp [ha1, ha2, ha3, ha4, ha5, ha_sA]
    · simp only [tauB, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.mul_c0, QuadFSA.mul_c1, QuadFSA.ofRat_c0,
        QuadFSA.ofRat_c1, QuadFSA.one_c1, hqX_c1, map_zero, mul_zero, zero_mul, add_zero]
  · ext
    · simp only [tauB, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.sq_c0, QuadFSA.sq_c1, QuadFSA.mul_c0,
        QuadFSA.mul_c1, QuadFSA.ofRat_c0, QuadFSA.ofRat_c1, hqX_c1, hqY_c0, map_zero,
        mul_zero, zero_mul, add_zero]
    · simp only [tauB, QuadFSA.tauQuadF, sAQuadFSA, QuadFSA.embedQuadF, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, QuadFSA.sq_c0, QuadFSA.sq_c1, QuadFSA.mul_c0,
        QuadFSA.mul_c1, QuadFSA.ofRat_c0, QuadFSA.ofRat_c1, hqX_c0, hqX_c1, hqY_c0, hqY_c1,
        map_zero, mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
      rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, htauM, htauD]
      simp only [ofKRat_algebraMap]
      simp only [map_mul (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)),
        map_pow (algebraMap (Polynomial QuadSA) (RatFunc QuadSA)), h4A_eq]
      have ha1 := hne_poly _ hD3_ne
      have ha2 := hne_poly _ hN3_ne
      have ha3 := hne_poly _ (Polynomial.C_ne_zero.mpr hmu3_ne)
      have ha4 := hne_poly _ (Polynomial.C_ne_zero.mpr hsB)
      have ha5 := hne_poly _ Polynomial.X_ne_zero
      field_simp [ha1, ha2, ha3, ha4, ha5, ha_sA]

/-- Generic polynomial reciprocity extracted from `HasTau τ P true sgn` when `P.par = false`
and `rfHeight P.sqRat = 2 * p` (`p` odd prime). -/
lemma poly_reciprocity_of_hasTau {C : SrcCurve} {s : QuadSA} (hs : s ≠ 0) {Src : K}
    (hs_sq : s ^ 2 = QuadSA.ofK Src)
    {hFrat : tauRat s hs (QuadF.Frat C) =
      QuadFSA.FratSA C * (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C s * X ^ 2))⁻¹ ^ 2}
    {P : Pt C} (hpar : P.par = false)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hht : rfHeight P.sqRat = 2 * p)
    {sgn : Bool} (htau : HasTau (QuadFSA.tauQuadF C s hs hFrat) P true sgn) :
    let r := P.qX.c0
    let N := r.num
    let D := r.denom
    D.eval 0 ≠ 0 ∧
    (D : PowerSeries K) * P.X = (N : PowerSeries K) ∧
    N.natDegree = p ∧
    D.natDegree ≤ p - 1 ∧
    (∀ k, k % 2 = 0 → N.coeff k = 0) ∧
    (∀ k, k % 2 = 1 → D.coeff k = 0) ∧
    (∀ k, 2 * k ≤ p → D.coeff (2 * k) = Src ^ k * (D.coeff 0 / N.coeff p) * N.coeff (p - 2 * k)) ∧
    QuadSA.ofK ((N.coeff p / D.coeff 0) ^ 2) = (if sgn then -1 else 1) * (s ^ p / QuadSA.sA) := by
  intro r N D
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hc1_zero : P.qX.c1 = 0 := by
    have h := P.hpar; rw [hpar] at h; exact h.1
  have hr_match : MatchesPS r P.X := MatchesQuadF_pure P.hX_match hc1_zero
  have hD_ne : D ≠ 0 := r.denom_ne_zero
  have hcop : IsCoprime N D := r.isCoprime_num_denom
  -- Extract D(0) ≠ 0 and D * P.X = N from MatchesPS r P.X!
  rcases hr_match with ⟨N0, D0, hD0_ev, hr_eq, hD0_ps⟩
  have hD0_ne : D0 ≠ 0 := fun h0 => by rw [h0] at hD0_ev; simp at hD0_ev
  have haD : algebraMap (Polynomial K) (RatFunc K) D ≠ 0 := fun h0 =>
    hD_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have haD0 : algebraMap (Polynomial K) (RatFunc K) D0 ≠ 0 := fun h0 =>
    hD0_ne (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
  have hcross : N * D0 = N0 * D := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, ← div_eq_div_iff haD haD0, RatFunc.num_div_denom, hr_eq]
  have hD_dvd_D0 : D ∣ D0 := (hcop.symm).dvd_of_dvd_mul_left ⟨N0, by rw [hcross, mul_comm]⟩
  obtain ⟨Q0, hQ0⟩ := hD_dvd_D0
  have hD0_nz : D.eval 0 ≠ 0 := by
    intro h0; apply hD0_ev; rw [hQ0, Polynomial.eval_mul, h0, zero_mul]
  have hQ0_ne : Q0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hQ0; exact hD0_ne hQ0
  have hN0_eq : N0 = N * Q0 := by
    apply mul_left_cancel₀ hD_ne
    calc D * N0 = N0 * D := mul_comm _ _
      _ = N * D0 := hcross.symm
      _ = N * (D * Q0) := by rw [hQ0]
      _ = D * (N * Q0) := by ring
  have hDg : (D : PowerSeries K) * P.X = (N : PowerSeries K) := by
    have hmul : (Q0 : PowerSeries K) * ((D : PowerSeries K) * P.X - (N : PowerSeries K)) = 0 := by
      calc (Q0 : PowerSeries K) * ((D : PowerSeries K) * P.X - (N : PowerSeries K))
          = ((D * Q0 : Polynomial K) : PowerSeries K) * P.X - ((N * Q0 : Polynomial K) : PowerSeries K) := by
            simp only [Polynomial.coe_mul]; ring
        _ = (D0 : PowerSeries K) * P.X - (N0 : PowerSeries K) := by rw [← hQ0, ← hN0_eq]
        _ = 0 := by rw [hD0_ps, sub_self]
    have hQ0_ps_ne : (Q0 : PowerSeries K) ≠ 0 := fun h0 => hQ0_ne (by
      apply Polynomial.ext; intro n
      have := congrArg (PowerSeries.coeff n) h0
      simpa only [Polynomial.coeff_coe, map_zero, Polynomial.coeff_zero] using this)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hQ0_ps_ne)
  -- Height gives max(deg N, deg D) = p!
  have hsq_eq : P.sqRat = algebraMap (Polynomial K) (RatFunc K) (N ^ 2) /
      algebraMap (Polynomial K) (RatFunc K) (D ^ 2) := by
    have hqX : P.qX = QuadF.ofRat C r := by ext <;> simp [r, hc1_zero]
    unfold Pt.sqRat
    rw [hqX, ← map_pow, QuadF.ofRat_c0, ← RatFunc.num_div_denom r, div_pow, map_pow, map_pow]
  have hmax_deg : max N.natDegree D.natDegree = p := by
    rw [hsq_eq, rfHeight_div_of_isCoprime (pow_ne_zero 2 hD_ne) hcop.pow] at hht
    have hN_pow : (N ^ 2).natDegree = 2 * N.natDegree := by
      by_cases hN0 : N = 0
      · simp [hN0]
      · rw [Polynomial.natDegree_pow' (by simp [hN0])]
    have hD_pow : (D ^ 2).natDegree = 2 * D.natDegree := by
      rw [Polynomial.natDegree_pow' (by simp [hD_ne])]
    rw [hN_pow, hD_pow] at hht
    omega
  -- Parity: P.X is odd => D(-X) = D (even) and N(-X) = -N (odd)!
  have hneg_comp : ∀ Q : Polynomial K, ∀ n, (Q.comp (-X)).coeff n = (-1 : K) ^ n * Q.coeff n := by
    intro Q n
    induction Q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [Polynomial.add_comp, ih1, ih2, mul_add]
    | monomial m a =>
      simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul, Polynomial.coeff_monomial]
      have hnegX : (-X : Polynomial K) ^ m = Polynomial.C ((-1 : K) ^ m) * X ^ m := by
        rw [neg_eq_neg_one_mul, mul_pow, ← map_one Polynomial.C, ← map_neg Polynomial.C, ← map_pow Polynomial.C]
      rw [hnegX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hmn : m = n
      · subst hmn; simp [mul_comm]
      · simp [hmn, Ne.symm hmn]
  have hneg_ps : ((D.comp (-X) : Polynomial K) : PowerSeries K) * (-P.X) =
      ((N.comp (-X) : Polynomial K) : PowerSeries K) := by
    apply PowerSeries.ext; intro n
    have h1 := congrArg (PowerSeries.coeff n) hDg
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h1
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, hneg_comp N n, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, hneg_comp D ab.1, map_neg]
    by_cases hodd2 : ab.2 % 2 = 0
    · rw [P.hX_odd ab.2 hodd2]; ring
    · have h2 : (-1 : K) ^ ab.2 = -1 := by
        have : ab.2 = 2 * (ab.2 / 2) + 1 := by omega
        rw [this, pow_add, pow_mul]; norm_num
      have h12 : (-1 : K) ^ n = (-1 : K) ^ ab.1 * (-1 : K) ^ ab.2 := by rw [← pow_add, hsum]
      rw [h12, h2]; ring
  have hcross_neg : N.comp (-X) * D = -(N * D.comp (-X)) := by
    apply Polynomial.ext; intro n
    have hps : ((N.comp (-X) * D : Polynomial K) : PowerSeries K) =
        ((-(N * D.comp (-X)) : Polynomial K) : PowerSeries K) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_neg]
      calc ((N.comp (-X) : Polynomial K) : PowerSeries K) * (D : PowerSeries K)
          = ((D.comp (-X) : Polynomial K) : PowerSeries K) * (-P.X) * (D : PowerSeries K) := by rw [← hneg_ps]
        _ = -(((D : PowerSeries K) * P.X) * ((D.comp (-X) : Polynomial K) : PowerSeries K)) := by ring
        _ = -((N : PowerSeries K) * ((D.comp (-X) : Polynomial K) : PowerSeries K)) := by rw [hDg]
    have := congrArg (PowerSeries.coeff n) hps
    simpa only [Polynomial.coeff_coe] using this
  have hD_even_poly : D.comp (-X) = D := by
    have hD_dvd : D ∣ D.comp (-X) := by
      have hd : D ∣ N * D.comp (-X) := ⟨-(N.comp (-X)), by rw [mul_neg, mul_comm D, hcross_neg, neg_neg]⟩
      exact hcop.symm.dvd_of_dvd_mul_left hd
    obtain ⟨U, hU⟩ := hD_dvd
    have hdeg_comp : (D.comp (-X)).natDegree = D.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    have hU_ne : U ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hU
      have := congrArg (Polynomial.eval 0) hU; simp [Polynomial.eval_comp] at this; exact hD0_nz this
    have hU_deg : U.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hU
      rw [hdeg_comp, Polynomial.natDegree_mul hD_ne hU_ne] at hd; omega
    have hU_eq : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
    have hU0 : U.coeff 0 = 1 := by
      have hev := congrArg (Polynomial.eval 0) hU
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero,
        Polynomial.eval_mul, hU_eq, Polynomial.eval_C] at hev
      exact mul_left_cancel₀ hD0_nz (by linear_combination -hev)
    rw [hU, hU_eq, hU0, map_one, mul_one]
  have hN_odd_poly : N.comp (-X) = -N := by
    rw [hD_even_poly] at hcross_neg
    apply mul_right_cancel₀ hD_ne
    linear_combination hcross_neg
  have hD_even : ∀ k, k % 2 = 1 → D.coeff k = 0 := by
    intro k hk
    have hc := congrArg (fun Q : Polynomial K => Q.coeff k) hD_even_poly
    rw [hneg_comp] at hc
    have hneg1 : (-1 : K) ^ k = -1 := by
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this, pow_add, pow_mul]; norm_num
    rw [hneg1, neg_one_mul] at hc
    have h2 : (2 : K) * D.coeff k = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_K
  have hN_odd : ∀ k, k % 2 = 0 → N.coeff k = 0 := by
    intro k hk
    have hc := congrArg (fun Q : Polynomial K => Q.coeff k) hN_odd_poly
    rw [hneg_comp, Polynomial.coeff_neg] at hc
    have hpos1 : (-1 : K) ^ k = 1 := by
      have : k = 2 * (k / 2) := by omega
      rw [this, pow_mul]; norm_num
    rw [hpos1, one_mul] at hc
    have h2 : (2 : K) * N.coeff k = 0 := by linear_combination hc
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_K
  have hD_deg : D.natDegree ≤ p - 1 := by
    have hle : D.natDegree ≤ p := by omega
    by_cases heq : D.natDegree = p
    · exfalso
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
      rw [Polynomial.leadingCoeff, heq] at hlc
      exact hlc (hD_even p hodd_p)
    · omega
  have hN_deg : N.natDegree = p := by omega
  have hN_ne : N ≠ 0 := fun h0 => by rw [h0] at hN_deg; simp at hN_deg; exact hp.ne_zero hN_deg.symm
  -- Now extract reciprocity from htau!
  have hX_tau : tauRat s hs r *
      (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) * ofKRat r) =
      (if sgn then -1 else 1) := by
    have hx := congrArg QuadFSA.c0 htau.1
    change tauRat s hs r * (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) * ofKRat r +
        QuadFSA.FratSA C * 0 * ofKRat P.qX.c1) +
      QuadFSA.FratSA C * (tauRat s hs P.qX.c1 *
        (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C s * X ^ 2))⁻¹) *
        (algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C QuadSA.sA) * ofKRat P.qX.c1 +
          0 * ofKRat r) =
      (if sgn then (-1 : QuadFSA C) else 1).c0 at hx
    rw [hc1_zero, map_zero] at hx
    simp only [mul_zero, zero_mul, add_zero] at hx
    cases sgn <;> simpa using hx
  -- Express tauRat s hs r = sRevPoly s p N / sRevPoly s p D!
  have hr_div : r = algebraMap (Polynomial K) (RatFunc K) N / algebraMap (Polynomial K) (RatFunc K) D :=
    (RatFunc.num_div_denom r).symm
  have htau_r : tauRat s hs r =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (sRevPoly s p N) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (sRevPoly s p D) := by
    rw [hr_div, map_div₀, tauRat_algebraMap, tauRat_algebraMap,
      evalInv_eq_sRevPoly hs (le_of_eq hN_deg), evalInv_eq_sRevPoly hs (by omega : D.natDegree ≤ p)]
    have htd_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) ((Polynomial.C s * X) ^ p) ≠ 0 := by
      rw [map_pow]; apply pow_ne_zero; intro h0
      have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
      have := congrArg (fun Q : Polynomial QuadSA => Q.coeff 1) h; simp at this; exact hs this
    have hrevD_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (sRevPoly s p D) ≠ 0 := by
      intro h0
      have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
      have hc := congrArg (fun Q : Polynomial QuadSA => Q.coeff p) h
      rw [coeff_sRevPoly, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero] at hc
      have := (mul_eq_zero.mp hc).resolve_right (pow_ne_zero p hs)
      exact hD0_nz (QuadSA.ofK_injective (this.trans (map_zero _).symm))
    field_simp [htd_ne, hrevD_ne]
  have hofK_r : ofKRat r =
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly N) /
      algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly D) := by
    rw [hr_div, map_div₀, ofKRat_algebraMap, ofKRat_algebraMap]
  set εSA : QuadSA := if sgn then -1 else 1
  have hcross_SA : sRevPoly s p N * (Polynomial.C QuadSA.sA * ofKPoly N) =
      Polynomial.C εSA * sRevPoly s p D * ofKPoly D := by
    apply RatFunc.algebraMap_injective QuadSA
    rw [htau_r, hofK_r] at hX_tau
    have hrevD_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (sRevPoly s p D) ≠ 0 := by
      intro h0
      have h := RatFunc.algebraMap_injective QuadSA (h0.trans (map_zero _).symm)
      have hc := congrArg (fun Q : Polynomial QuadSA => Q.coeff p) h
      rw [coeff_sRevPoly, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero] at hc
      exact hD0_nz (QuadSA.ofK_injective (((mul_eq_zero.mp hc).resolve_right (pow_ne_zero p hs)).trans (map_zero _).symm))
    have hofD_ne : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (ofKPoly D) ≠ 0 := fun h0 =>
      hD_ne (ofKPoly_injective (RatFunc.algebraMap_injective QuadSA (by simpa only [map_zero] using h0)))
    have hε : algebraMap (Polynomial QuadSA) (RatFunc QuadSA) (Polynomial.C εSA) =
        (if sgn then (-1 : RatFunc QuadSA) else 1) := by cases sgn <;> simp [εSA]
    simp only [map_mul, hε]
    field_simp [hrevD_ne, hofD_ne] at hX_tau
    linear_combination hX_tau
  have hcop_SA : IsCoprime (ofKPoly N) (ofKPoly D) := hcop.map ofKPoly
  have hN_dvd : ofKPoly N ∣ sRevPoly s p D := by
    have hd : ofKPoly N ∣ Polynomial.C εSA * sRevPoly s p D * ofKPoly D :=
      ⟨sRevPoly s p N * Polynomial.C QuadSA.sA, by linear_combination -hcross_SA⟩
    have hd1 : ofKPoly N ∣ Polynomial.C εSA * sRevPoly s p D :=
      hcop_SA.dvd_of_dvd_mul_right hd
    obtain ⟨U, hU⟩ := hd1
    have hε_sq : εSA * εSA = 1 := by cases sgn <;> simp [εSA]
    refine ⟨Polynomial.C εSA * U, ?_⟩
    calc sRevPoly s p D = Polynomial.C (εSA * εSA) * sRevPoly s p D := by rw [hε_sq, map_one, one_mul]
      _ = Polynomial.C εSA * (Polynomial.C εSA * sRevPoly s p D) := by rw [map_mul, mul_assoc]
      _ = Polynomial.C εSA * (ofKPoly N * U) := by rw [hU]
      _ = ofKPoly N * (Polynomial.C εSA * U) := by ring
  obtain ⟨Q, hQ⟩ := hN_dvd
  have hrevD_deg : (sRevPoly s p D).natDegree = p := by
    apply le_antisymm (natDegree_sRevPoly_le s p D)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_sRevPoly, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    exact mul_ne_zero (fun h0 => hD0_nz (QuadSA.ofK_injective (h0.trans (map_zero _).symm))) (pow_ne_zero p hs)
  have hofN_deg : (ofKPoly N).natDegree = p := by
    rw [ofKPoly_apply, Polynomial.natDegree_map_eq_of_injective QuadSA.ofK_injective, hN_deg]
  have hofN_ne : ofKPoly N ≠ 0 := fun h0 => hN_ne (ofKPoly_injective (h0.trans (map_zero _).symm))
  have hQ_ne : Q ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hQ; rw [hQ] at hrevD_deg; simp at hrevD_deg; exact hp.ne_zero hrevD_deg.symm
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hrevD_deg, Polynomial.natDegree_mul hofN_ne hQ_ne, hofN_deg] at hd; omega
  set lam : QuadSA := Q.coeff 0
  have hQ_C : Q = Polynomial.C lam := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  rw [hQ_C, mul_comm] at hQ
  have hrevN_eq : sRevPoly s p N = Polynomial.C (εSA * lam / QuadSA.sA) * ofKPoly D := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr QuadSA.sA_ne_zero)
    apply mul_right_cancel₀ hofN_ne
    calc Polynomial.C QuadSA.sA * sRevPoly s p N * ofKPoly N
        = sRevPoly s p N * (Polynomial.C QuadSA.sA * ofKPoly N) := by ring
      _ = Polynomial.C εSA * sRevPoly s p D * ofKPoly D := hcross_SA
      _ = Polynomial.C εSA * (Polynomial.C lam * ofKPoly N) * ofKPoly D := by rw [hQ]
      _ = Polynomial.C QuadSA.sA * (Polynomial.C (εSA * lam / QuadSA.sA) * ofKPoly D) * ofKPoly N := by
          have : Polynomial.C QuadSA.sA * Polynomial.C (εSA * lam / QuadSA.sA) =
              Polynomial.C εSA * Polynomial.C lam := by
            rw [← map_mul, ← map_mul, mul_div_cancel₀ _ QuadSA.sA_ne_zero]
          linear_combination (ofKPoly D * ofKPoly N) * this.symm
  -- Read coeff p of hQ and coeff 0 of hrevN_eq!
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hNp_ne : N.coeff p ≠ 0 := by rw [← hN_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hN_ne
  have hlam_eq : QuadSA.ofK (D.coeff 0) * s ^ p = lam * QuadSA.ofK (N.coeff p) := by
    have hc := congrArg (fun P : Polynomial QuadSA => P.coeff p) hQ
    rw [coeff_sRevPoly, if_pos (le_refl p), Nat.sub_self, Polynomial.coeff_C_mul] at hc
    simpa [ofKPoly] using hc
  have hratio_eq : QuadSA.ofK (N.coeff p) = (εSA * lam / QuadSA.sA) * QuadSA.ofK (D.coeff 0) := by
    have hc := congrArg (fun P : Polynomial QuadSA => P.coeff 0) hrevN_eq
    rw [coeff_sRevPoly, if_pos (Nat.zero_le p), Nat.sub_zero, pow_zero, mul_one, Polynomial.coeff_C_mul] at hc
    simpa [ofKPoly] using hc
  have hmu_eq : εSA * lam / QuadSA.sA = QuadSA.ofK (N.coeff p / D.coeff 0) := by
    have hD0_SA : QuadSA.ofK (D.coeff 0) ≠ 0 := fun h0 => hD0_c (QuadSA.ofK_injective (h0.trans (map_zero _).symm))
    rw [map_div₀, eq_div_iff hD0_SA]; exact hratio_eq.symm
  have hrec : ∀ k, 2 * k ≤ p →
      D.coeff (2 * k) = Src ^ k * (D.coeff 0 / N.coeff p) * N.coeff (p - 2 * k) := by
    intro k hk
    have hc := congrArg (fun P : Polynomial QuadSA => P.coeff (2 * k)) hrevN_eq
    rw [coeff_sRevPoly, if_pos hk, hmu_eq, Polynomial.coeff_C_mul, pow_mul, hs_sq] at hc
    simp only [ofKPoly_apply, Polynomial.coeff_map, ← map_pow, ← map_mul] at hc
    have hK := QuadSA.ofK_injective hc
    field_simp [hD0_c, hNp_ne] at hK ⊢
    linear_combination -hK
  have hsq_ratio : QuadSA.ofK ((N.coeff p / D.coeff 0) ^ 2) = εSA * (s ^ p / QuadSA.sA) := by
    have hD0_SA : QuadSA.ofK (D.coeff 0) ≠ 0 := fun h0 => hD0_c (QuadSA.ofK_injective (h0.trans (map_zero _).symm))
    have hNp_SA : QuadSA.ofK (N.coeff p) ≠ 0 := fun h0 => hNp_ne (QuadSA.ofK_injective (h0.trans (map_zero _).symm))
    have hlam_val : lam = QuadSA.ofK (D.coeff 0) * s ^ p / QuadSA.ofK (N.coeff p) := by
      rw [eq_div_iff hNp_SA]; exact hlam_eq.symm
    rw [map_pow, map_div₀]
    have h1 : QuadSA.ofK (N.coeff p) / QuadSA.ofK (D.coeff 0) =
        εSA * (QuadSA.ofK (D.coeff 0) * s ^ p / QuadSA.ofK (N.coeff p)) / QuadSA.sA := by
      rw [← hlam_val, hmu_eq, map_div₀]
    field_simp [hD0_SA, hNp_SA, QuadSA.sA_ne_zero] at h1 ⊢
    linear_combination h1
  exact ⟨hD0_nz, hDg, hN_deg, hD_deg, hN_odd, hD_even, hrec, hsq_ratio⟩

/-- Helper: `AK` and `4 * AbarK` and their inverses are `isHalfOK` (hence `P`-units at all odd primes). -/
lemma isHalfOK_AK_inv : isHalfOK AK⁻¹ := by
  have h : AK⁻¹ = -16 * AbarK := by
    apply mul_left_cancel₀ (show (AK : K) ≠ 0 from fun h0 => by
      have := congrArg (fun z : K => z.re.re) h0; simp [AK] at this)
    rw [mul_inv_cancel₀ (show (AK : K) ≠ 0 from fun h0 => by
      have := congrArg (fun z : K => z.re.re) h0; simp [AK] at this)]
    ext <;> simp [AK, AbarK] <;> norm_num
  rw [h]; exact isHalfOK_mul (isHalfOK_neg (isHalfOK_natCast 16)) isHalfOK_AbarK

lemma isHalfOK_four_AbarK_inv : isHalfOK (4 * AbarK)⁻¹ := by
  have h : (4 * AbarK)⁻¹ = -4 * AK := by
    have hne : (4 * AbarK : K) ≠ 0 := fun h0 => by
      have := congrArg (fun z : K => z.re.re) h0; simp [AbarK] at this
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    ext <;> simp [AK, AbarK] <;> norm_num
  rw [h]; exact isHalfOK_mul (isHalfOK_neg (isHalfOK_natCast 4)) isHalfOK_AK

/-- Conjecture 1 polynomial structure and exact leading-ratio $\sigma$-norm! -/
theorem pt1_poly_structure {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 1)
    (x y : ℤ) (hxy : (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    let P := pt1 x y
    let r := P.qX.c0
    let N := r.num
    let D := r.denom
    let ratio := N.coeff p / D.coeff 0
    D.eval 0 ≠ 0 ∧
    (D : PowerSeries K) * P.X = (N : PowerSeries K) ∧
    N.natDegree = p ∧
    D.natDegree ≤ p - 1 ∧
    isHalfOK ratio ∧
    isHalfOK ratio⁻¹ ∧
    (∀ j, 1 ≤ j → j ≤ p → ∃ u : K, isHalfOK u ∧ D.coeff j = u * N.coeff (p - j)) ∧
    ratio * sigma5iK ratio = (-1 : K) ^ ((p - 1) / 4) * ((4 : K)⁻¹) ^ (p / 2) := by
  intro P r N D ratio
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := by omega
  have hxy_odd : (x + y) % 2 = 1 := by
    have hx2 : (x ^ 2) % 2 = x % 2 := by
      rcases Int.emod_two_eq_zero_or_one x with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
    have hy2 : (y ^ 2) % 2 = y % 2 := by
      rcases Int.emod_two_eq_zero_or_one y with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
    have hmod : (x ^ 2 + 5 * y ^ 2) % 2 = 1 := by rw [← hxy]; omega
    rw [Int.add_emod, Int.mul_emod, hx2, hy2] at hmod
    omega
  have hpar : P.par = false := by
    simp only [P, pt1_par]; exact decide_eq_false (by omega)
  have hht : rfHeight P.sqRat = 2 * p := by
    have h := rfHeight_pt1_exact x y
    rw [← hxy] at h; exact_mod_cast h
  have htau : HasTau tauA P true (decide (y % 2 = 1)) := by
    have h1 := HasTau_zsmulPt QuadFSA.FratSA_srcA_not_sq tauA_AQuadF HasTau_onePt x
    have h2 := HasTau_zsmulPt QuadFSA.FratSA_srcA_not_sq tauA_AQuadF HasTau_phi5Pt y
    have h12 := HasTau_addPt QuadFSA.FratSA_srcA_not_sq tauA_AQuadF h1 h2
    have hinv : xor (true && decide (x % 2 = 1)) (true && decide (y % 2 = 1)) = true := by
      rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
        rcases Int.emod_two_eq_zero_or_one y with hy | hy
      · exfalso; omega
      · simp [hx, hy]
      · simp [hx, hy]
      · exfalso; omega
    have hsgn : xor (false && decide (x % 2 = 1)) (true && decide (y % 2 = 1)) = decide (y % 2 = 1) := by
      simp
    rw [hinv, hsgn] at h12
    exact h12
  obtain ⟨hD0, hDg, hN_deg, hD_deg, hN_odd, hD_even, hrec, hsq_ratio⟩ :=
    poly_reciprocity_of_hasTau QuadSA.sA_ne_zero QuadSA.sA_sq hpar hp2 hht htau
  -- Compute sA^p / sA = ofK (AK^(2m)) = ofK ((AK^m)^2) where m = (p - 1)/4!
  set m := (p - 1) / 4
  have hp_eq : p = 4 * m + 1 := by omega
  have hh_eq : p / 2 = 2 * m := by omega
  have hs_ratio : QuadSA.sA ^ p / QuadSA.sA = QuadSA.ofK ((AK ^ m) ^ 2) := by
    rw [hp_eq, pow_succ, mul_div_cancel_right₀ _ QuadSA.sA_ne_zero,
      show 4 * m = 2 * (2 * m) by omega, pow_mul, QuadSA.sA_sq, ← map_pow, ← pow_mul, mul_comm m 2]
  rw [hs_ratio] at hsq_ratio
  have hratio_sq : ratio ^ 2 = (if decide (y % 2 = 1) then (-1 : K) else 1) * (AK ^ m) ^ 2 := by
    apply QuadSA.ofK_injective
    rw [hsq_ratio, map_mul]
    cases decide (y % 2 = 1) <;> simp
  have hratio_cases :
      (ratio = AK ^ m ∨ ratio = -(AK ^ m)) ∨
      (ratio = iK * AK ^ m ∨ ratio = -(iK * AK ^ m)) := by
    by_cases hy : decide (y % 2 = 1) = true
    · right
      rw [hy, if_pos rfl] at hratio_sq
      have hsq : ratio ^ 2 = (iK * AK ^ m) ^ 2 := by rw [mul_pow, iK_sq]; exact hratio_sq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · left
      rw [if_neg hy, one_mul] at hratio_sq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hratio_sq
  have hAK_m : isHalfOK (AK ^ m) := isHalfOK_pow isHalfOK_AK m
  have hAK_mi : isHalfOK ((AK ^ m)⁻¹) := by rw [← inv_pow]; exact isHalfOK_pow isHalfOK_AK_inv m
  have hiK_h : isHalfOK iK := isHalfOK_of_OK iOK
  have hiK_inv : iK⁻¹ = -iK := by
    apply mul_left_cancel₀ (show (iK : K) ≠ 0 from fun h0 => by
      have := congrArg (fun z : K => z.im.re) h0; simp [iK, iOK, OK.toK] at this)
    rw [mul_inv_cancel₀ (show (iK : K) ≠ 0 from fun h0 => by
      have := congrArg (fun z : K => z.im.re) h0; simp [iK, iOK, OK.toK] at this),
      mul_neg, ← sq, iK_sq, neg_neg]
  have hratio_half : isHalfOK ratio := by
    rcases hratio_cases with (h | h) | (h | h) <;> rw [h]
    · exact hAK_m
    · exact isHalfOK_neg hAK_m
    · exact isHalfOK_mul hiK_h hAK_m
    · exact isHalfOK_neg (isHalfOK_mul hiK_h hAK_m)
  have hratio_inv_half : isHalfOK ratio⁻¹ := by
    rcases hratio_cases with (h | h) | (h | h) <;> rw [h]
    · exact hAK_mi
    · rw [inv_neg]; exact isHalfOK_neg hAK_mi
    · rw [mul_inv, hiK_inv]; exact isHalfOK_mul (isHalfOK_neg hiK_h) hAK_mi
    · rw [inv_neg, mul_inv, hiK_inv]; exact isHalfOK_neg (isHalfOK_mul (isHalfOK_neg hiK_h) hAK_mi)
  have hrec' : ∀ j, 1 ≤ j → j ≤ p → ∃ u : K, isHalfOK u ∧ D.coeff j = u * N.coeff (p - j) := by
    intro j hj1 hjp
    by_cases hev : j % 2 = 0
    · set k := j / 2
      have hjk : j = 2 * k := by omega
      refine ⟨AK ^ k * ratio⁻¹, isHalfOK_mul (isHalfOK_pow isHalfOK_AK k) hratio_inv_half, ?_⟩
      rw [hjk, hrec k (by omega)]
      simp only [ratio, inv_div]; ring
    · refine ⟨0, isHalfOK_zero, ?_⟩
      rw [hD_even j (by omega), zero_mul]
  have hnorm : ratio * sigma5iK ratio = (-1 : K) ^ m * ((4 : K)⁻¹) ^ (p / 2) := by
    have hAA : AK * AbarK = -((4 : K)⁻¹ ^ 2) := by
      rw [AK_mul_AbarK, show (-1 / 16 : ℚ) = -((4 : ℚ)⁻¹ ^ 2) by norm_num,
        map_neg, map_pow, map_inv₀, map_ofNat]
    have hprod_m : AK ^ m * sigma5iK (AK ^ m) = (-1 : K) ^ m * ((4 : K)⁻¹) ^ (2 * m) := by
      rw [map_pow, sigma5iK_AK, ← mul_pow, hAA, show -((4 : K)⁻¹ ^ 2) = (-1 : K) * (4 : K)⁻¹ ^ 2 by ring,
        mul_pow, ← pow_mul, mul_comm 2 m]
    rw [hh_eq]
    rcases hratio_cases with (h | h) | (h | h) <;> rw [h]
    · exact hprod_m
    · rw [map_neg, neg_mul_neg]; exact hprod_m
    · rw [map_mul, sigma5iK_iK]
      calc iK * AK ^ m * (-iK * sigma5iK (AK ^ m)) = -(iK ^ 2) * (AK ^ m * sigma5iK (AK ^ m)) := by ring
        _ = (-1 : K) ^ m * ((4 : K)⁻¹) ^ (2 * m) := by rw [iK_sq, hprod_m]; ring
    · rw [map_neg, neg_mul_neg, map_mul, sigma5iK_iK]
      calc iK * AK ^ m * (-iK * sigma5iK (AK ^ m)) = -(iK ^ 2) * (AK ^ m * sigma5iK (AK ^ m)) := by ring
        _ = (-1 : K) ^ m * ((4 : K)⁻¹) ^ (2 * m) := by rw [iK_sq, hprod_m]; ring
  exact ⟨hD0, hDg, hN_deg, hD_deg, hratio_half, hratio_inv_half, hrec', hnorm⟩

/-- Conjecture 2 polynomial structure and exact leading-ratio $\sigma$-norm! -/
theorem pt2_poly_structure {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    (x y : ℤ) (hxy : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    let a : ℤ := (y - x) / 2
    let b : ℤ := y
    let P := pt2 a b
    let r := P.qX.c0
    let N := r.num
    let D := r.denom
    let ratio := N.coeff p / D.coeff 0
    2 * a = y - x ∧
    D.eval 0 ≠ 0 ∧
    (D : PowerSeries K) * P.X = (N : PowerSeries K) ∧
    N.natDegree = p ∧
    D.natDegree ≤ p - 1 ∧
    isHalfOK ratio ∧
    isHalfOK ratio⁻¹ ∧
    (∀ j, 1 ≤ j → j ≤ p → ∃ u : K, isHalfOK u ∧ D.coeff j = u * N.coeff (p - j)) ∧
    ratio * sigma5iK ratio = 2 * (-1 : K) ^ ((p + 1) / 4) := by
  intro a b P r N D ratio
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := by omega
  -- Show x and y are BOTH odd!
  have hx_sq_mod : (x ^ 2) % 2 = x % 2 := by
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  have hy_sq_mod : (y ^ 2) % 2 = y % 2 := by
    rcases Int.emod_two_eq_zero_or_one y with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  have hxy_even : (x + y) % 2 = 0 := by
    have hmod : (x ^ 2 + 5 * y ^ 2) % 2 = 0 := by rw [← hxy]; omega
    rw [Int.add_emod, Int.mul_emod, hx_sq_mod, hy_sq_mod] at hmod
    omega
  have hy_odd : y % 2 = 1 := by
    by_contra hne
    have hy2 : y % 2 = 0 := by omega
    have hx2 : x % 2 = 0 := by omega
    obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
    have h4 : (2 : ℤ) ∣ (p : ℤ) := ⟨x' ^ 2 + 5 * y' ^ 2, by linarith⟩
    have : 2 ∣ p := Int.natCast_dvd_natCast.mp h4
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this).symm
  have hx_odd : x % 2 = 1 := by omega
  have h2a : 2 * a = y - x := by dsimp only [a]; omega
  have hpar : P.par = false := by
    simp only [P, pt2_par, b]; exact decide_eq_false (by omega)
  have hht : rfHeight P.sqRat = 2 * p := by
    have h := rfHeight_pt2_exact a b
    have hquad : 2 * (2 * a ^ 2 - 2 * a * b + 3 * b ^ 2) = x ^ 2 + 5 * y ^ 2 := by
      dsimp only [b]; linear_combination (2 * a - y - x) * h2a
    rw [hquad, ← hxy] at h
    exact_mod_cast h
  have htau : HasTau tauB P true (decide (a % 2 = 1)) := by
    have h1 := HasTau_zsmulPt QuadFSA.FratSA_srcB_not_sq tauB_AQuadF HasTau_psiBarPt a
    have h2 := HasTau_zsmulPt QuadFSA.FratSA_srcB_not_sq tauB_AQuadF HasTau_phi3Pt b
    have h12 := HasTau_addPt QuadFSA.FratSA_srcB_not_sq tauB_AQuadF h1 h2
    have hinv : xor (false && decide (a % 2 = 1)) (true && decide (b % 2 = 1)) = true := by
      simp [b, hy_odd]
    have hsgn : xor (true && decide (a % 2 = 1)) (false && decide (b % 2 = 1)) = decide (a % 2 = 1) := by
      simp
    rw [hinv, hsgn] at h12
    exact h12
  obtain ⟨hD0, hDg, hN_deg, hD_deg, hN_odd, hD_even, hrec, hsq_ratio⟩ :=
    poly_reciprocity_of_hasTau QuadSA.sB_ne_zero QuadSA.sB_sq hpar hp2 hht htau
  -- Compute sB^p / sA = ofK (((1 - iK) * (4 * AbarK)^m)^2) where m = (p + 1)/4!
  set m := (p + 1) / 4
  set B : K := 4 * AbarK
  have hm_pos : 1 ≤ m := by omega
  have hp_eq : p = 4 * m - 1 := by omega
  have hs_ratio : QuadSA.sB ^ p / QuadSA.sA = QuadSA.ofK (((1 - iK) * B ^ m) ^ 2) := by
    have h2ne : (2 : QuadSA) ≠ 0 := fun h => two_ne_zero_K (congrArg QuadSA.re h)
    have hpm1 : p - 1 = 2 * (2 * m - 1) := by omega
    have hsBp : QuadSA.sB ^ p = QuadSA.sB ^ (p - 1) * QuadSA.sB := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsBp, hpm1, pow_mul, QuadSA.sB_sq, ← map_pow, mul_div_assoc]
    have hsBsA : QuadSA.sB / QuadSA.sA = QuadSA.ofK (-2 * iK * B) := by
      unfold QuadSA.sB
      rw [div_div, div_eq_iff (mul_ne_zero (mul_ne_zero h2ne QuadSA.sA_ne_zero) QuadSA.sA_ne_zero)]
      calc QuadSA.ofK iK = QuadSA.ofK (2 * (-2 * iK * B) * AK) := by
            congr 1; ext <;> simp [B, iK, iOK, OK.toK, AK, AbarK] <;> norm_num
        _ = QuadSA.ofK (-2 * iK * B) * (2 * QuadSA.ofK AK) := by rw [map_mul, map_mul, map_ofNat]; ring
        _ = QuadSA.ofK (-2 * iK * B) * (2 * QuadSA.sA * QuadSA.sA) := by rw [← QuadSA.sA_sq, sq]; ring
    rw [hsBsA, ← map_mul]
    congr 1
    have h1mi : (1 - iK) ^ 2 = -2 * iK := by linear_combination iK_sq
    rw [show (4 : K) * AbarK = B from rfl, mul_pow (1 - iK), h1mi, ← pow_mul,
      show m * 2 = (2 * m - 1) + 1 by omega, pow_succ]
    ring
  rw [hs_ratio] at hsq_ratio
  have hratio_sq : ratio ^ 2 = (if decide (a % 2 = 1) then (-1 : K) else 1) * ((1 - iK) * B ^ m) ^ 2 := by
    apply QuadSA.ofK_injective
    rw [hsq_ratio, map_mul]
    cases decide (a % 2 = 1) <;> simp
  have hratio_cases :
      (ratio = (1 - iK) * B ^ m ∨ ratio = -((1 - iK) * B ^ m)) ∨
      (ratio = (1 + iK) * B ^ m ∨ ratio = -((1 + iK) * B ^ m)) := by
    by_cases ha : decide (a % 2 = 1) = true
    · right
      rw [ha, if_pos rfl] at hratio_sq
      have hsq : ratio ^ 2 = ((1 + iK) * B ^ m) ^ 2 := by
        rw [hratio_sq, mul_pow, mul_pow]
        linear_combination -2 * (B ^ m) ^ 2 * iK_sq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · left
      rw [if_neg ha, one_mul] at hratio_sq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hratio_sq
  have hB_h : isHalfOK B := isHalfOK_mul (isHalfOK_natCast 4) isHalfOK_AbarK
  have hB_m : isHalfOK (B ^ m) := isHalfOK_pow hB_h m
  have hB_mi : isHalfOK ((B ^ m)⁻¹) := by rw [← inv_pow]; exact isHalfOK_pow isHalfOK_four_AbarK_inv m
  have h1mi_h : isHalfOK (1 - iK) := isHalfOK_sub isHalfOK_one (isHalfOK_of_OK iOK)
  have h1pi_h : isHalfOK (1 + iK) := isHalfOK_add isHalfOK_one (isHalfOK_of_OK iOK)
  have h1mi_inv : (1 - iK)⁻¹ = (1 + iK) / 2 := by
    have hne : (1 - iK : K) ≠ 0 := fun h0 => by
      have := congrArg (fun z : K => z.re.re) h0; simp [iK, iOK, OK.toK] at this
    apply mul_left_cancel₀ hne; rw [mul_inv_cancel₀ hne]
    have hprod : (1 - iK) * (1 + iK) = 2 := by linear_combination -iK_sq
    rw [mul_div_assoc', hprod, div_self two_ne_zero_K]
  have h1pi_inv : (1 + iK)⁻¹ = (1 - iK) / 2 := by
    have hne : (1 + iK : K) ≠ 0 := fun h0 => by
      have := congrArg (fun z : K => z.re.re) h0; simp [iK, iOK, OK.toK] at this
    apply mul_left_cancel₀ hne; rw [mul_inv_cancel₀ hne]
    have hprod : (1 + iK) * (1 - iK) = 2 := by linear_combination -iK_sq
    rw [mul_div_assoc', hprod, div_self two_ne_zero_K]
  have h1mi_invh : isHalfOK (1 - iK)⁻¹ := by
    rw [h1mi_inv]; exact ⟨1, 1 + iOK, by simp [iK]⟩
  have h1pi_invh : isHalfOK (1 + iK)⁻¹ := by
    rw [h1pi_inv]; exact ⟨1, 1 - iOK, by simp [iK]⟩
  have hratio_half : isHalfOK ratio := by
    rcases hratio_cases with (h | h) | (h | h) <;> rw [h]
    · exact isHalfOK_mul h1mi_h hB_m
    · exact isHalfOK_neg (isHalfOK_mul h1mi_h hB_m)
    · exact isHalfOK_mul h1pi_h hB_m
    · exact isHalfOK_neg (isHalfOK_mul h1pi_h hB_m)
  have hratio_inv_half : isHalfOK ratio⁻¹ := by
    rcases hratio_cases with (h | h) | (h | h) <;> rw [h]
    · rw [mul_inv]; exact isHalfOK_mul h1mi_invh hB_mi
    · rw [inv_neg, mul_inv]; exact isHalfOK_neg (isHalfOK_mul h1mi_invh hB_mi)
    · rw [mul_inv]; exact isHalfOK_mul h1pi_invh hB_mi
    · rw [inv_neg, mul_inv]; exact isHalfOK_neg (isHalfOK_mul h1pi_invh hB_mi)
  have hrec' : ∀ j, 1 ≤ j → j ≤ p → ∃ u : K, isHalfOK u ∧ D.coeff j = u * N.coeff (p - j) := by
    intro j hj1 hjp
    by_cases hev : j % 2 = 0
    · set k := j / 2
      have hjk : j = 2 * k := by omega
      refine ⟨B ^ k * ratio⁻¹, isHalfOK_mul (isHalfOK_pow hB_h k) hratio_inv_half, ?_⟩
      rw [hjk, hrec k (by omega)]
      simp only [ratio, inv_div]; ring
    · refine ⟨0, isHalfOK_zero, ?_⟩
      rw [hD_even j (by omega), zero_mul]
  have hnorm : ratio * sigma5iK ratio = 2 * (-1 : K) ^ m := by
    have hBB : B * sigma5iK B = -1 := by
      simp only [B, map_mul, map_ofNat, sigma5iK_AbarK]
      calc 4 * AbarK * (4 * AK) = 16 * (AK * AbarK) := by ring
        _ = -1 := by
            rw [AK_mul_AbarK, ← map_ofNat ratToK 16, ← map_mul]
            rw [show (16 : ℚ) * (-1 / 16) = -1 by norm_num, map_neg, map_one]
    have hprod_m : B ^ m * sigma5iK (B ^ m) = (-1 : K) ^ m := by
      rw [map_pow, ← mul_pow, hBB]
    have h1m : (1 - iK) * sigma5iK (1 - iK) = 2 := by
      rw [map_sub, map_one, sigma5iK_iK]; linear_combination -iK_sq
    have h1p : (1 + iK) * sigma5iK (1 + iK) = 2 := by
      rw [map_add, map_one, sigma5iK_iK]; linear_combination -iK_sq
    rcases hratio_cases with (h | h) | (h | h) <;> rw [h]
    · rw [map_mul]
      calc (1 - iK) * B ^ m * (sigma5iK (1 - iK) * sigma5iK (B ^ m))
          = ((1 - iK) * sigma5iK (1 - iK)) * (B ^ m * sigma5iK (B ^ m)) := by ring
        _ = 2 * (-1 : K) ^ m := by rw [h1m, hprod_m]
    · rw [map_neg, neg_mul_neg, map_mul]
      calc (1 - iK) * B ^ m * (sigma5iK (1 - iK) * sigma5iK (B ^ m))
          = ((1 - iK) * sigma5iK (1 - iK)) * (B ^ m * sigma5iK (B ^ m)) := by ring
        _ = 2 * (-1 : K) ^ m := by rw [h1m, hprod_m]
    · rw [map_mul]
      calc (1 + iK) * B ^ m * (sigma5iK (1 + iK) * sigma5iK (B ^ m))
          = ((1 + iK) * sigma5iK (1 + iK)) * (B ^ m * sigma5iK (B ^ m)) := by ring
        _ = 2 * (-1 : K) ^ m := by rw [h1p, hprod_m]
    · rw [map_neg, neg_mul_neg, map_mul]
      calc (1 + iK) * B ^ m * (sigma5iK (1 + iK) * sigma5iK (B ^ m))
          = ((1 + iK) * sigma5iK (1 + iK)) * (B ^ m * sigma5iK (B ^ m)) := by ring
        _ = 2 * (-1 : K) ^ m := by rw [h1p, hprod_m]
  exact ⟨h2a, hD0, hDg, hN_deg, hD_deg, hratio_half, hratio_inv_half, hrec', hnorm⟩

/-! ### Part 3: Unified Formal Group Climax over Any `SplitPlace p` -/

private lemma coeff_pow_diag_one {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (d : ℕ) :
    PowerSeries.coeff d (g ^ d) = (PowerSeries.coeff 1 g) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', PowerSeries.coeff_mul, pow_succ', Finset.sum_eq_single (1, d)]
    · rw [ih]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      rcases lt_trichotomy ab.1 1 with hlt | heq | hgt
      · have ha0 : ab.1 = 0 := by omega
        rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_mul]
      · exfalso; apply hne; ext <;> dsimp <;> omega
      · rw [coeff_pow_eq_zero_of_lt hg0 (by omega), mul_zero]
    · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr (by omega))

private lemma toR2_eq_zero_of_isPInt_div_p_sq {p : ℕ} [Fact p.Prime] (P : SplitPlace p)
    {z : K} (hz : isPInt P z) (hdiv : isPInt P (z / (p : K) ^ 2)) :
    toR2 P z hz = 0 := by
  have hp : p.Prime := Fact.out
  have hpK : (p : K) ≠ 0 := fun h0 => by
    have := congrArg (fun x : K => x.re.re) h0
    simp only [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re, Nat.cast_eq_zero] at this
    exact hp.ne_zero this
  have hmul : z = (p : K) ^ 2 * (z / (p : K) ^ 2) := by field_simp [hpK]
  have hp2_int : isPInt P ((p : K) ^ 2) := isPInt_pow P (isPInt_natCast P p) 2
  rw [toR2_proof_irrel P hmul hz (isPInt_mul P hp2_int hdiv), toR2_mul P hp2_int hdiv,
    toR2_pow P (isPInt_natCast P p) 2 hp2_int, toR2_natCast P p, P.p_sq_zero, zero_mul]

/-- **Unified Formal Group Climax Theorem** (works identically for Conjecture 1 and Conjecture 2,
and for ALL odd primes $p \ge 3$ including $p = 3$!). -/
theorem formal_group_climax {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (P : SplitPlace p)
    (x y : ℤ) (hwbar_zero : P.ev1 (wbarOK x y) = 0)
    (m_src : ℕ) (hnorm : (m_src : ℤ) * (p : ℤ) = x ^ 2 + 5 * y ^ 2)
    (L_src L_src' : PowerSeries K) (srcCoeff : ℕ → K)
    (hL_deriv : PowerSeries.derivative (R := K) L_src = L_src')
    (hL_half : isHalfOKPS L_src')
    (hL_coeff : ∀ k, PowerSeries.coeff (2 * k + 1) L_src = srcCoeff k / ((2 * k + 1 : ℕ) : K))
    (hsrc_half : ∀ k, isHalfOK (srcCoeff k))
    (hsrc0 : srcCoeff 0 = 1)
    (g : PowerSeries K) (hg0 : PowerSeries.constantCoeff g = 0) (hg_half : isHalfOKPS g)
    (hlog : PowerSeries.subst g LA = PowerSeries.C (OK.toK (wbarOK x y)) * L_src)
    (N D : Polynomial K) (hD0 : D.eval 0 ≠ 0)
    (hDg : (D : PowerSeries K) * g = (N : PowerSeries K))
    (hN_deg : N.natDegree = p) (hD_deg : D.natDegree ≤ p - 1)
    (hratio_half : isHalfOK (N.coeff p / D.coeff 0))
    (hrec : ∀ j, 1 ≤ j → j ≤ p → ∃ u : K, isHalfOK u ∧ D.coeff j = u * N.coeff (p - j)) :
    let ratio := N.coeff p / D.coeff 0
    let h := p / 2
    let Nidx := (p ^ 2 - 1) / 2
    P.ev2 (wconjOK x y) * toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half) =
      (m_src : P.R2) * toR2 P (srcCoeff h) (isPInt_of_isHalfOK P hp2 (hsrc_half h)) ∧
    (m_src : P.R2) * toR2 P (srcCoeff Nidx) (isPInt_of_isHalfOK P hp2 (hsrc_half Nidx)) =
      P.ev2 (wconjOK x y) *
        toR2 P (aCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h)) *
        (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half)) ^ p := by
  classical
  intro ratio h Nidx
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2h : 2 * h + 1 = p := by omega
  have h2N : 2 * Nidx + 1 = p ^ 2 := by
    have hp2_odd : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hodd_p]
    have : 1 ≤ p ^ 2 := by nlinarith
    omega
  have hpK : (p : K) ≠ 0 := fun h0 => by
    have := congrArg (fun z : K => z.re.re) h0
    simp only [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re, Nat.cast_eq_zero] at this
    exact hp.ne_zero this
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hsub_g : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
  have hpint_g : ∀ n, isPInt P (PowerSeries.coeff n g) :=
    fun n => isPInt_of_isHalfOK P hp2 (hg_half n)
  have hpint_LA' : ∀ n, isPInt P (PowerSeries.coeff n LA') :=
    fun n => isPInt_of_isHalfOK P hp2 (isHalfOKPS_LA' n)
  have hpint_L' : ∀ n, isPInt P (PowerSeries.coeff n L_src') :=
    fun n => isPInt_of_isHalfOK P hp2 (hL_half n)
  have hpint_ratio : isPInt P ratio := isPInt_of_isHalfOK P hp2 hratio_half
  -- Helper: any positive integer `k` with `¬ (p ∣ k)` has `(k : P.F1) ≠ 0` and `isPInt P (k : K)⁻¹`!
  have hnat_ne_F1 : ∀ k : ℕ, ¬ (p ∣ k) → ((k : OK) |> P.ev1) ≠ 0 := by
    intro k hk h0
    have hpF1 : (p : P.F1) = 0 := by
      have := (P.proj_eq_zero_iff (p : P.R2)).mpr ⟨1, by ring⟩
      simpa using this
    have hcop : IsCoprime (k : ℤ) (p : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mpr hk).symm
    obtain ⟨s, t, hst⟩ := hcop
    have h1 := congrArg (Int.cast : ℤ → P.F1) hst
    push_cast at h1
    have hkF1 : (k : P.F1) = 0 := by simpa using h0
    rw [hkF1, hpF1, mul_zero, mul_zero, add_zero] at h1
    exact one_ne_zero h1.symm
  have hnat_inv_pint : ∀ k : ℕ, ¬ (p ∣ k) → isPInt P (((k : K))⁻¹) := by
    intro k hk
    exact ⟨1, (k : OK), hnat_ne_F1 k hk, by simp [one_div]⟩
  -- Step 1: `isPInt P (coeff k g / p)` for all `k < p`!
  have hg_lt_div_p : ∀ k < p, isPInt P (PowerSeries.coeff k g / (p : K)) := by
    have hdiff : PowerSeries.subst g LA' * PowerSeries.derivative (R := K) g =
        PowerSeries.C (OK.toK (wbarOK x y)) * L_src' := by
      have hd := congrArg (PowerSeries.derivative (R := K)) hlog
      rw [PowerSeries.derivative_subst hsub_g, derivative_LA, ps_deriv_mul,
        PowerSeries.derivative_C, zero_mul, zero_add, hL_deriv] at hd
      exact hd
    have hpint_subst : ∀ n, isPInt P (PowerSeries.coeff n (PowerSeries.subst g LA')) := by
      intro n
      rw [PowerSeries.coeff_subst' hsub_g]
      have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d LA' • PowerSeries.coeff n (g ^ d) =
          ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d LA' * PowerSeries.coeff n (g ^ d) := by
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
        · refine Finset.sum_congr rfl fun d _ => rfl
        · intro d hd
          simp only [Function.mem_support, ne_eq] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          by_contra hge; push Not at hge
          apply hd; rw [coeff_pow_eq_zero_of_lt hg0 (by omega), smul_zero]
      rw [hfin]
      exact isPInt_sum P _ _ fun d _ =>
        isPInt_mul P (hpint_LA' d) (isPInt_of_isHalfOK P hp2 (isHalfOKPS_pow hg_half d n))
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkp
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_div]
        exact isPInt_zero P
      | succ m =>
        rw [← isPInt_div_p_iff P (hpint_g (m + 1))]
        have hc := congrArg (PowerSeries.coeff m) hdiff
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul] at hc
        have hterm_all : ∀ ab : ℕ × ℕ,
            isPInt P (PowerSeries.coeff ab.1 (PowerSeries.subst g LA') *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K) g)) := fun ab => by
          rw [PowerSeries.coeff_derivative]
          exact isPInt_mul P (hpint_subst ab.1)
            (isPInt_mul P (hpint_g (ab.2 + 1)) (isPInt_add P (isPInt_natCast P ab.2) (isPInt_one P)))
        have hLHS_p : isPInt P (∑ ab ∈ Finset.antidiagonal m,
            PowerSeries.coeff ab.1 (PowerSeries.subst g LA') *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K) g)) :=
          isPInt_sum P _ _ (fun ab _ => hterm_all ab)
        have hRHS_p : isPInt P (OK.toK (wbarOK x y) * PowerSeries.coeff m L_src') :=
          isPInt_mul P (isPInt_of_OK P (wbarOK x y)) (hpint_L' m)
        have hRHS_f1 : toF1 P _ hRHS_p = 0 := by
          unfold toF1
          rw [toR2_mul P (isPInt_of_OK P (wbarOK x y)) (hpint_L' m), toR2_of_OK P, map_mul,
            P.proj_ev2, hwbar_zero, zero_mul]
        have hLHS_f1 : toF1 P _ hLHS_p = 0 := by
          unfold toF1
          rw [toR2_proof_irrel P hc hLHS_p hRHS_p]; exact hRHS_f1
        unfold toF1 at hLHS_f1
        rw [toR2_sum P _ _ hterm_all hLHS_p, map_sum] at hLHS_f1
        rw [Finset.sum_eq_single (0, m)] at hLHS_f1
        · have h0_subst : PowerSeries.coeff 0 (PowerSeries.subst g LA') = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, ps_constantCoeff_subst_zero hg0,
              constantCoeff_LA']
          have hterm_eq : PowerSeries.coeff 0 (PowerSeries.subst g LA') *
              PowerSeries.coeff m (PowerSeries.derivative (R := K) g) =
              PowerSeries.coeff (m + 1) g * ((m + 1 : ℕ) : K) := by
            rw [h0_subst, one_mul, PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one]
          have hterm_p := isPInt_mul P (hpint_g (m + 1)) (isPInt_natCast P (m + 1))
          have h1 : P.proj (toR2 P _ hterm_p) = 0 := by
            rw [toR2_proof_irrel P hterm_eq.symm hterm_p (hterm_all (0, m))]; exact hLHS_f1
          rw [toR2_mul P (hpint_g (m + 1)) (isPInt_natCast P (m + 1)), toR2_natCast P (m + 1),
            map_mul, map_natCast] at h1
          have hm1_ne : ((m + 1 : ℕ) : P.F1) ≠ 0 := by
            have := hnat_ne_F1 (m + 1) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hkp)
            simpa using this
          exact (mul_eq_zero.mp h1).resolve_right hm1_ne
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          have hab2_lt : ab.2 + 1 < m + 1 := by
            by_contra hge; apply hne; ext <;> dsimp <;> omega
          have hdiv := (isPInt_div_p_iff P (hpint_g (ab.2 + 1))).mpr (ih (ab.2 + 1) hab2_lt (by omega))
          have hprod_eq : PowerSeries.coeff ab.1 (PowerSeries.subst g LA') *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K) g) =
              PowerSeries.coeff ab.1 (PowerSeries.subst g LA') *
                (PowerSeries.coeff (ab.2 + 1) g * ((ab.2 + 1 : ℕ) : K)) := by
            rw [PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one]
          have hp2' := isPInt_mul P (hpint_g (ab.2 + 1)) (isPInt_natCast P (ab.2 + 1))
          have hp12 := isPInt_mul P (hpint_subst ab.1) hp2'
          rw [toR2_proof_irrel P hprod_eq (hterm_all ab) hp12,
            toR2_mul P (hpint_subst ab.1) hp2',
            toR2_mul P (hpint_g (ab.2 + 1)) (isPInt_natCast P (ab.2 + 1)),
            map_mul, map_mul]
          unfold toF1 at hdiv
          rw [hdiv, zero_mul, mul_zero]
        · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr (zero_add m))
  -- Step 2: Primitive scaling of `(N, D)` via `K_factor_p P`!
  let coeffPair : Fin (2 * (p + 1)) → K := fun i =>
    if hlt : i.val < p + 1 then N.coeff i.val else D.coeff (i.val - (p + 1))
  let nzIdx : Finset (Fin (2 * (p + 1))) := Finset.univ.filter (fun i => coeffPair i ≠ 0)
  have hmem_nz : ∀ i ∈ nzIdx, coeffPair i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hnz_nonempty : nzIdx.Nonempty := ⟨⟨p + 1, by omega⟩, by simp [nzIdx, coeffPair, hD0_c]⟩
  let valOf : (i : Fin (2 * (p + 1))) → coeffPair i ≠ 0 → ℤ := fun i hi =>
    (K_factor_p P (coeffPair i) hi).choose
  let valSet : Finset ℤ := nzIdx.attach.image (fun i => valOf i.1 (hmem_nz i.1 i.2))
  have hval_nonempty : valSet.Nonempty := hnz_nonempty.attach.image _
  let e : ℤ := valSet.min' hval_nonempty
  set N1 : Polynomial K := Polynomial.C ((p : K) ^ (-e)) * N
  set D1 : Polynomial K := Polynomial.C ((p : K) ^ (-e)) * D
  have hN1_pint : ∀ k, isPInt P (N1.coeff k) := by
    intro k
    rw [Polynomial.coeff_C_mul]
    by_cases hkp : k < p + 1
    · by_cases h0 : N.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero P
      · let idx : Fin (2 * (p + 1)) := ⟨k, by omega⟩
        have hcp : coeffPair idx = N.coeff k := by dsimp only [coeffPair, idx]; rw [dif_pos hkp]
        have hmem : idx ∈ nzIdx := by simp [nzIdx, hcp, h0]
        have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
        have he_le : e ≤ valOf idx hhi :=
          Finset.min'_le valSet _ (Finset.mem_image.mpr ⟨⟨idx, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        obtain ⟨u, hu, _, hfac⟩ := (K_factor_p P (coeffPair idx) hhi).choose_spec
        have hdiff : 0 ≤ valOf idx hhi - e := by omega
        lift (valOf idx hhi - e) to ℕ using hdiff with m hm
        have hmul : (p : K) ^ (-e) * N.coeff k = (p : K) ^ m * u := by
          rw [← hcp, hfac, ← mul_assoc, ← zpow_add₀ hpK]
          have hexp : -e + valOf idx hhi = (m : ℤ) := by omega
          rw [hexp, zpow_natCast]
        rw [hmul]; exact isPInt_mul P (isPInt_pow P (isPInt_natCast P p) m) hu
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact isPInt_zero P
  have hD1_pint : ∀ k, isPInt P (D1.coeff k) := by
    intro k
    rw [Polynomial.coeff_C_mul]
    by_cases hkp : k < p + 1
    · by_cases h0 : D.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero P
      · let idx : Fin (2 * (p + 1)) := ⟨p + 1 + k, by omega⟩
        have hcp : coeffPair idx = D.coeff k := by
          dsimp only [coeffPair, idx]; rw [dif_neg (by omega), Nat.add_sub_cancel_left]
        have hmem : idx ∈ nzIdx := by simp [nzIdx, hcp, h0]
        have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
        have he_le : e ≤ valOf idx hhi :=
          Finset.min'_le valSet _ (Finset.mem_image.mpr ⟨⟨idx, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        obtain ⟨u, hu, _, hfac⟩ := (K_factor_p P (coeffPair idx) hhi).choose_spec
        have hdiff : 0 ≤ valOf idx hhi - e := by omega
        lift (valOf idx hhi - e) to ℕ using hdiff with m hm
        have hmul : (p : K) ^ (-e) * D.coeff k = (p : K) ^ m * u := by
          rw [← hcp, hfac, ← mul_assoc, ← zpow_add₀ hpK]
          have hexp : -e + valOf idx hhi = (m : ℤ) := by omega
          rw [hexp, zpow_natCast]
        rw [hmul]; exact isPInt_mul P (isPInt_pow P (isPInt_natCast P p) m) hu
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact isPInt_zero P
  have hprim : (∃ k ≤ p, toF1 P (N1.coeff k) (hN1_pint k) ≠ 0) ∨
      (∃ k ≤ p, toF1 P (D1.coeff k) (hD1_pint k) ≠ 0) := by
    have he_mem : e ∈ valSet := Finset.min'_mem valSet hval_nonempty
    obtain ⟨⟨idx, hmem⟩, _, hveq⟩ := Finset.mem_image.mp he_mem
    have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
    obtain ⟨u, hu, hu_ne, hfac⟩ := (K_factor_p P (coeffPair idx) hhi).choose_spec
    have heq_u : (p : K) ^ (-e) * coeffPair idx = u := by
      rw [hfac, ← mul_assoc, ← zpow_add₀ hpK]
      have h0 : -e + valOf idx hhi = 0 := by change valOf idx hhi = e at hveq; omega
      rw [h0, zpow_zero, one_mul]
    by_cases hlt : idx.val < p + 1
    · left
      refine ⟨idx.val, by omega, ?_⟩
      have hcp : coeffPair idx = N.coeff idx.val := by dsimp only [coeffPair]; rw [dif_pos hlt]
      have h1 : N1.coeff idx.val = u := by rw [Polynomial.coeff_C_mul, ← hcp, heq_u]
      unfold toF1 at hu_ne ⊢
      rwa [toR2_proof_irrel P h1 (hN1_pint idx.val) hu]
    · right
      refine ⟨idx.val - (p + 1), by omega, ?_⟩
      have hcp : coeffPair idx = D.coeff (idx.val - (p + 1)) := by dsimp only [coeffPair]; rw [dif_neg hlt]
      have h1 : D1.coeff (idx.val - (p + 1)) = u := by rw [Polynomial.coeff_C_mul, ← hcp, heq_u]
      unfold toF1 at hu_ne ⊢
      rwa [toR2_proof_irrel P h1 (hD1_pint _) hu]
  -- Step 3: D1 * g = N1 => N1_k ≡ 0 (mod P) for k < p, D1_j ≡ 0 (mod P) for 1 ≤ j ≤ p => D1_0 is a unit!
  have hD1g : (D1 : PowerSeries K) * g = (N1 : PowerSeries K) := by
    simp only [D1, N1, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hDg]
  have hN1_lt_zero : ∀ k < p, toF1 P (N1.coeff k) (hN1_pint k) = 0 := by
    intro k hkp
    rw [isPInt_div_p_iff P (hN1_pint k)]
    have hc := congrArg (PowerSeries.coeff k) hD1g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc
    rw [← hc, Finset.sum_div]
    apply isPInt_sum P
    intro ab hab
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [Polynomial.coeff_coe, mul_div_assoc]
    exact isPInt_mul P (hD1_pint ab.1) (hg_lt_div_p ab.2 (by omega))
  have hD1_gt_zero : ∀ j, 1 ≤ j → j ≤ p → toF1 P (D1.coeff j) (hD1_pint j) = 0 := by
    intro j hj1 hjp
    rw [isPInt_div_p_iff P (hD1_pint j)]
    obtain ⟨u, hu_half, hDj_eq⟩ := hrec j hj1 hjp
    have hN1_div : isPInt P (N1.coeff (p - j) / (p : K)) :=
      (isPInt_div_p_iff P (hN1_pint (p - j))).mp (hN1_lt_zero (p - j) (by omega))
    have hD1j : D1.coeff j / (p : K) = u * (N1.coeff (p - j) / (p : K)) := by
      simp only [D1, N1, Polynomial.coeff_C_mul, hDj_eq]; ring
    rw [hD1j]
    exact isPInt_mul P (isPInt_of_isHalfOK P hp2 hu_half) hN1_div
  have hD1_0_unit : toF1 P (D1.coeff 0) (hD1_pint 0) ≠ 0 := by
    intro h0
    have hD1_0_div : isPInt P (D1.coeff 0 / (p : K)) := (isPInt_div_p_iff P (hD1_pint 0)).mp h0
    have hN1_p_zero : toF1 P (N1.coeff p) (hN1_pint p) = 0 := by
      rw [isPInt_div_p_iff P (hN1_pint p)]
      have heq : N1.coeff p / (p : K) = ratio * (D1.coeff 0 / (p : K)) := by
        simp only [N1, D1, Polynomial.coeff_C_mul, ratio]
        field_simp [hD0_c, hpK]
      rw [heq]; exact isPInt_mul P hpint_ratio hD1_0_div
    rcases hprim with ⟨k, hkp, hne⟩ | ⟨k, hkp, hne⟩
    · by_cases hkeq : k = p
      · subst hkeq; exact hne hN1_p_zero
      · exact hne (hN1_lt_zero k (by omega))
    · by_cases hk0 : k = 0
      · subst hk0; exact hne h0
      · exact hne (hD1_gt_zero k (by omega) hkp)
  -- Step 4: Normalize by unit D1_0 => D2_0 = 1, N2_p = ratio, D2_i ≡ 0 (mod P) for i ≥ 1!
  set N2 : Polynomial K := Polynomial.C (D1.coeff 0)⁻¹ * N1
  set D2 : Polynomial K := Polynomial.C (D1.coeff 0)⁻¹ * D1
  have hD1_0_ne : D1.coeff 0 ≠ 0 := by
    simp only [D1, Polynomial.coeff_C_mul]; exact mul_ne_zero (zpow_ne_zero (-e) hpK) hD0_c
  have hD1_0_inv_pint : isPInt P (D1.coeff 0)⁻¹ := isPInt_inv_of_toF1_ne_zero P (hD1_pint 0) hD1_0_unit
  have hD2_0 : D2.coeff 0 = 1 := by simp [D2, inv_mul_cancel₀ hD1_0_ne]
  have hN2_p : N2.coeff p = ratio := by
    simp only [N2, N1, D1, Polynomial.coeff_C_mul, ratio]
    have hpe : (p : K) ^ (-e) ≠ 0 := zpow_ne_zero (-e) hpK
    field_simp [hpe, hD0_c]
  have hD2_deg : D2.natDegree ≤ p - 1 := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) hD_deg)
  have hN2_deg : N2.natDegree ≤ p := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hN_deg))
  have hD2_div_p : ∀ i, 1 ≤ i → isPInt P (D2.coeff i / (p : K)) := by
    intro i hi1
    by_cases hip : i ≤ p
    · have hD1i_div := (isPInt_div_p_iff P (hD1_pint i)).mp (hD1_gt_zero i hi1 hip)
      have heq : D2.coeff i / (p : K) = (D1.coeff 0)⁻¹ * (D1.coeff i / (p : K)) := by
        simp only [D2, Polynomial.coeff_C_mul]; ring
      rw [heq]; exact isPInt_mul P hD1_0_inv_pint hD1i_div
    · have h0 : D2.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_div]; exact isPInt_zero P
  have hD2g : (D2 : PowerSeries K) * g = (N2 : PowerSeries K) := by
    simp only [D2, N2, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hD1g]
  -- Step 5: `g_p ≡ ratio (mod P^2)`, `g_n ≡ 0 (mod P)` for ALL `n ≠ p`, and `g_n ≡ 0 (mod P^2)` for ALL `n ≥ 2p`!
  have hgp_eq : toR2 P (PowerSeries.coeff p g) (hpint_g p) = toR2 P ratio hpint_ratio := by
    have hc := congrArg (PowerSeries.coeff p) hD2g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, hN2_p] at hc
    have hdiff_sq : isPInt P ((ratio - PowerSeries.coeff p g) / (p : K) ^ 2) := by
      rw [← hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (D2 : PowerSeries K) * PowerSeries.coeff j g),
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, Polynomial.coeff_coe, hD2_0, one_mul, add_sub_cancel_right, Finset.sum_div]
      apply isPInt_sum P
      intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      rw [sq, mul_div_mul_comm]
      exact isPInt_mul P (hD2_div_p (i + 1) (by omega)) (hg_lt_div_p (p - (i + 1)) (by omega))
    have h0 := toR2_eq_zero_of_isPInt_div_p_sq P (isPInt_sub P hpint_ratio (hpint_g p)) hdiff_sq
    rw [toR2_sub P hpint_ratio (hpint_g p)] at h0
    exact (sub_eq_zero.mp h0).symm
  have hg_ne_p_div_p : ∀ n, n ≠ p → isPInt P (PowerSeries.coeff n g / (p : K)) := by
    intro n hne
    by_cases hlt : n < p
    · exact hg_lt_div_p n hlt
    · have hgt : p < n := by omega
      have hc := congrArg (PowerSeries.coeff n) hD2g
      rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : N2.natDegree < n),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (D2 : PowerSeries K) * PowerSeries.coeff j g),
        Finset.sum_range_succ'] at hc
      simp only [Nat.sub_zero, Polynomial.coeff_coe, hD2_0, one_mul] at hc
      have hgn : PowerSeries.coeff n g =
          -(∑ i ∈ Finset.range n, D2.coeff (i + 1) * PowerSeries.coeff (n - (i + 1)) g) :=
        eq_neg_of_add_eq_zero_right hc
      rw [hgn, neg_div, Finset.sum_div]
      exact isPInt_neg P (isPInt_sum P _ _ fun i _ => by
        rw [mul_div_right_comm]
        exact isPInt_mul P (hD2_div_p (i + 1) (by omega)) (hpint_g _))
  have hg_ge_2p_div_p_sq : ∀ n, 2 * p ≤ n → isPInt P (PowerSeries.coeff n g / (p : K) ^ 2) := by
    intro n hge
    have hc := congrArg (PowerSeries.coeff n) hD2g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : N2.natDegree < n),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (D2 : PowerSeries K) * PowerSeries.coeff j g),
      Finset.sum_range_succ'] at hc
    simp only [Nat.sub_zero, Polynomial.coeff_coe, hD2_0, one_mul] at hc
    have hgn : PowerSeries.coeff n g =
        -(∑ i ∈ Finset.range n, D2.coeff (i + 1) * PowerSeries.coeff (n - (i + 1)) g) :=
      eq_neg_of_add_eq_zero_right hc
    rw [hgn, neg_div, Finset.sum_div]
    refine isPInt_neg P (isPInt_sum P _ _ fun i _ => ?_)
    by_cases hi : i + 1 ≤ p - 1
    · rw [sq, mul_div_mul_comm]
      exact isPInt_mul P (hD2_div_p (i + 1) (by omega)) (hg_ne_p_div_p (n - (i + 1)) (by omega))
    · have h0 : D2.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_mul, zero_div]; exact isPInt_zero P
  -- Step 6: Three tiny inductive lemmas on `coeff n (g ^ d)`!
  -- Lemma A: `n ≠ d * p → p ∣ coeff n (g ^ d)`.
  have hpow_div_p : ∀ (d n : ℕ), n ≠ d * p → isPInt P (PowerSeries.coeff n (g ^ d) / (p : K)) := by
    intro d
    induction d with
    | zero =>
      intro n hn
      simp only [zero_mul] at hn
      rw [pow_zero, PowerSeries.coeff_one, if_neg hn, zero_div]
      exact isPInt_zero P
    | succ d ih =>
      intro n hn
      rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
      apply isPInt_sum P
      intro ab hab
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha : ab.1 = p
      · have hb : ab.2 ≠ d * p := by intro h; apply hn; rw [← hsum, ha, h]; ring
        rw [mul_div_assoc]
        exact isPInt_mul P (hpint_g ab.1) (ih ab.2 hb)
      · rw [mul_div_right_comm]
        exact isPInt_mul P (hg_ne_p_div_p ab.1 ha)
          (isPInt_of_isHalfOK P hp2 (isHalfOKPS_pow hg_half d ab.2))
  -- Lemma B: `n + p ≤ d * p → p^2 ∣ coeff n (g ^ d)`.
  have hpow_div_p_sq_lt : ∀ (d n : ℕ), n + p ≤ d * p →
      isPInt P (PowerSeries.coeff n (g ^ d) / (p : K) ^ 2) := by
    intro d
    induction d with
    | zero => intro n hn; omega
    | succ d ih =>
      intro n hn
      have hnd : n ≤ d * p := by
        have : (d + 1) * p = d * p + p := by ring
        omega
      rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
      apply isPInt_sum P
      intro ab hab
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : ab.1 = 0
      · rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_mul, zero_div]
        exact isPInt_zero P
      · by_cases hap : ab.1 = p
        · rw [mul_div_assoc]
          exact isPInt_mul P (hpint_g ab.1) (ih ab.2 (by omega))
        · rw [sq, mul_div_mul_comm]
          exact isPInt_mul P (hg_ne_p_div_p ab.1 hap) (hpow_div_p d ab.2 (by omega))
  -- Lemma D: `1 ≤ d → (d + 1) * p ≤ n → p^2 ∣ coeff n (g ^ d)`.
  have hpow_div_p_sq_gt : ∀ (d : ℕ), 1 ≤ d → ∀ n, (d + 1) * p ≤ n →
      isPInt P (PowerSeries.coeff n (g ^ d) / (p : K) ^ 2) := by
    intro d
    induction d with
    | zero => omega
    | succ d ih =>
      intro _ n hn
      cases d with
      | zero =>
        rw [pow_one]; exact hg_ge_2p_div_p_sq n (by simpa using hn)
      | succ d' =>
        rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
        apply isPInt_sum P
        intro ab hab
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases hap : ab.1 = p
        · rw [mul_div_assoc]
          have : (d' + 1 + 1) * p ≤ ab.2 := by
            have h1 : (d' + 1 + 1 + 1) * p = (d' + 1 + 1) * p + p := by ring
            omega
          exact isPInt_mul P (hpint_g ab.1) (ih (by omega) ab.2 this)
        · by_cases hbp : ab.2 = (d' + 1) * p
          · rw [mul_div_right_comm]
            have : 2 * p ≤ ab.1 := by
              have h1 : (d' + 1 + 1 + 1) * p = (d' + 1) * p + 2 * p := by ring
              omega
            exact isPInt_mul P (hg_ge_2p_div_p_sq ab.1 this)
              (isPInt_of_isHalfOK P hp2 (isHalfOKPS_pow hg_half (d' + 1) ab.2))
          · rw [sq, mul_div_mul_comm]
            exact isPInt_mul P (hg_ne_p_div_p ab.1 hap) (hpow_div_p (d' + 1) ab.2 hbp)
  -- Lemma C: `coeff (d * p) (g ^ d) ≡ (coeff p g) ^ d (mod p^2)`!
  have hpow_diag_p : ∀ d : ℕ,
      isPInt P ((PowerSeries.coeff (d * p) (g ^ d) - (PowerSeries.coeff p g) ^ d) / (p : K) ^ 2) := by
    intro d
    induction d with
    | zero => simp [isPInt_zero P]
    | succ d ih =>
      rw [pow_succ', PowerSeries.coeff_mul, pow_succ']
      have hmem : (p, d * p) ∈ Finset.antidiagonal ((d + 1) * p) :=
        Finset.mem_antidiagonal.mpr (by ring)
      rw [← Finset.add_sum_erase _ _ hmem]
      have hsplit : (PowerSeries.coeff p g * PowerSeries.coeff (d * p) (g ^ d) +
            ∑ ab ∈ (Finset.antidiagonal ((d + 1) * p)).erase (p, d * p),
              PowerSeries.coeff ab.1 g * PowerSeries.coeff ab.2 (g ^ d) -
            PowerSeries.coeff p g * PowerSeries.coeff p g ^ d) / (p : K) ^ 2 =
          PowerSeries.coeff p g * ((PowerSeries.coeff (d * p) (g ^ d) - PowerSeries.coeff p g ^ d) / (p : K) ^ 2) +
          ∑ ab ∈ (Finset.antidiagonal ((d + 1) * p)).erase (p, d * p),
            (PowerSeries.coeff ab.1 g * PowerSeries.coeff ab.2 (g ^ d)) / (p : K) ^ 2 := by
        rw [← Finset.sum_div]; ring
      rw [hsplit]
      apply isPInt_add P (isPInt_mul P (hpint_g p) ih)
      apply isPInt_sum P
      intro ab hab
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
      have hne := Finset.ne_of_mem_erase hab
      have ha_ne : ab.1 ≠ p := by
        intro ha; apply hne; ext <;> dsimp
        · exact ha
        · have : (d + 1) * p = p + d * p := by ring
          omega
      have hb_ne : ab.2 ≠ d * p := by
        intro hb; apply hne; ext <;> dsimp
        · have : (d + 1) * p = p + d * p := by ring
          omega
        · exact hb
      rw [sq, mul_div_mul_comm]
      exact isPInt_mul P (hg_ne_p_div_p ab.1 ha_ne) (hpow_div_p d ab.2 hb_ne)
  -- Common helpers for `[z^p]` and `[z^{p^2}]`:
  have hg1 : PowerSeries.coeff 1 g = OK.toK (wbarOK x y) := by
    have hc1 := congrArg (PowerSeries.coeff 1) hlog
    rw [PowerSeries.coeff_subst' hsub_g, PowerSeries.coeff_C_mul] at hc1
    have hL1 : PowerSeries.coeff 1 L_src = 1 := by
      have := hL_coeff 0; simpa [hsrc0] using this
    have hLA1 : PowerSeries.coeff 1 LA = 1 := by simp [LA, aCoeff_zero]
    have hfin1 : ∑ᶠ d : ℕ, PowerSeries.coeff d LA • PowerSeries.coeff 1 (g ^ d) =
        PowerSeries.coeff 1 g := by
      rw [finsum_eq_single _ 1]
      · simp [hLA1]
      · intro d hd
        cases d with
        | zero => simp [LA]
        | succ d => rw [coeff_pow_eq_zero_of_lt hg0 (by omega), smul_zero]
    rw [hfin1, hL1, mul_one] at hc1
    exact hc1
  have hwbar_div_p : isPInt P (OK.toK (wbarOK x y) / (p : K)) :=
    (isPInt_div_p_iff P (isPInt_of_OK P (wbarOK x y))).mp (by
      unfold toF1; rw [toR2_of_OK P, P.proj_ev2, hwbar_zero])
  have hwc_wb : OK.toK (wconjOK x y) * OK.toK (wbarOK x y) = (m_src : K) * (p : K) := by
    rw [← map_mul, mul_comm, wbarOK_mul_wconjOK, ← hnorm, map_intCast, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast]
  have hmul_wconj : PowerSeries.C (OK.toK (wconjOK x y)) * PowerSeries.subst g LA =
      PowerSeries.C ((m_src : K) * (p : K)) * L_src := by
    rw [hlog, ← mul_assoc, ← map_mul, hwc_wb]
  -- Step 7: Extract `[z^p]` mod `P^2`!
  have hclimax_p : P.ev2 (wconjOK x y) * toR2 P ratio hpint_ratio =
      (m_src : P.R2) * toR2 P (srcCoeff h) (isPInt_of_isHalfOK P hp2 (hsrc_half h)) := by
    have hcp := congrArg (PowerSeries.coeff p) hmul_wconj
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub_g] at hcp
    have hRHS_p : (m_src : K) * (p : K) * PowerSeries.coeff p L_src = (m_src : K) * srcCoeff h := by
      have hLp := hL_coeff h
      rw [h2h] at hLp
      rw [hLp]; field_simp [hpK]
    rw [hRHS_p] at hcp
    have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d LA • PowerSeries.coeff p (g ^ d) =
        ∑ d ∈ Finset.range (p + 1), PowerSeries.coeff d LA * PowerSeries.coeff p (g ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (p + 1))]
      · refine Finset.sum_congr rfl fun d _ => rfl
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        apply hd; rw [coeff_pow_eq_zero_of_lt hg0 (by omega), smul_zero]
    rw [hfin, Finset.mul_sum] at hcp
    have hmid : ∀ d ∈ (Finset.range (p + 1)).erase 1,
        isPInt P ((OK.toK (wconjOK x y) * (PowerSeries.coeff d LA * PowerSeries.coeff p (g ^ d))) / (p : K) ^ 2) := by
      intro d hd
      have hdp : d ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hd))
      have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd
      cases d with
      | zero => simp [LA, isPInt_zero P]
      | succ d =>
        by_cases hdeq : d + 1 = p
        · rw [hdeq, coeff_pow_diag_one hg0 p, hg1]
          have hLAp : PowerSeries.coeff p LA = aCoeff h / (p : K) := by
            simp only [LA, PowerSeries.coeff_mk, if_pos hodd_p]; rfl
          rw [hLAp]
          have hsimp : (OK.toK (wconjOK x y) * (aCoeff h / (p : K) * OK.toK (wbarOK x y) ^ p)) / (p : K) ^ 2 =
              (m_src : K) * aCoeff h * (OK.toK (wbarOK x y) / (p : K)) ^ 2 * OK.toK (wbarOK x y) ^ (p - 3) := by
            have hp_split : p = 1 + 2 + (p - 3) := by omega
            have hpow : OK.toK (wbarOK x y) ^ p =
                OK.toK (wbarOK x y) * OK.toK (wbarOK x y) ^ 2 * OK.toK (wbarOK x y) ^ (p - 3) := by
              conv_lhs => rw [hp_split, pow_add, pow_add, pow_one]
            rw [hpow, div_pow]
            calc (OK.toK (wconjOK x y) * (aCoeff h / (p : K) *
                    (OK.toK (wbarOK x y) * OK.toK (wbarOK x y) ^ 2 * OK.toK (wbarOK x y) ^ (p - 3)))) / (p : K) ^ 2
                = ((OK.toK (wconjOK x y) * OK.toK (wbarOK x y)) / (p : K)) * aCoeff h *
                    (OK.toK (wbarOK x y) ^ 2 / (p : K) ^ 2) * OK.toK (wbarOK x y) ^ (p - 3) := by ring
              _ = _ := by rw [hwc_wb, mul_div_cancel_right₀ _ hpK]
          rw [hsimp]
          exact isPInt_mul P (isPInt_mul P (isPInt_mul P (isPInt_natCast P m_src)
            (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h))) (isPInt_pow P hwbar_div_p 2))
            (isPInt_pow P (isPInt_of_OK P (wbarOK x y)) (p - 3))
        · have hd_lt : d + 1 < p := by omega
          have hd_ge2 : 2 ≤ d + 1 := by omega
          have hLAd_pint : isPInt P (PowerSeries.coeff (d + 1) LA) := by
            simp only [LA, PowerSeries.coeff_mk]
            split_ifs
            · rw [div_eq_mul_inv]
              exact isPInt_mul P (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff _))
                (hnat_inv_pint (d + 1) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos d) hd_lt))
            · exact isPInt_zero P
          have hgp_sq : isPInt P (PowerSeries.coeff p (g ^ (d + 1)) / (p : K) ^ 2) :=
            hpow_div_p_sq_lt (d + 1) p (by
              have : 2 * p ≤ (d + 1) * p := Nat.mul_le_mul_right p hd_ge2
              omega)
          have hrearr : (OK.toK (wconjOK x y) * (PowerSeries.coeff (d + 1) LA * PowerSeries.coeff p (g ^ (d + 1)))) / (p : K) ^ 2 =
              (OK.toK (wconjOK x y) * PowerSeries.coeff (d + 1) LA) *
                (PowerSeries.coeff p (g ^ (d + 1)) / (p : K) ^ 2) := by ring
          rw [hrearr]
          exact isPInt_mul P (isPInt_mul P (isPInt_of_OK P (wconjOK x y)) hLAd_pint) hgp_sq
    have hRHS_pint := isPInt_mul P (isPInt_natCast P m_src) (isPInt_of_isHalfOK P hp2 (hsrc_half h))
    have hwc_gp_pint := isPInt_mul P (isPInt_of_OK P (wconjOK x y)) (hpint_g p)
    have hdiff_sq : isPInt P (((m_src : K) * srcCoeff h - OK.toK (wconjOK x y) * PowerSeries.coeff p g) / (p : K) ^ 2) := by
      have h1mem : 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have hterm1 : OK.toK (wconjOK x y) * (PowerSeries.coeff 1 LA * PowerSeries.coeff p (g ^ 1)) =
          OK.toK (wconjOK x y) * PowerSeries.coeff p g := by simp [LA, aCoeff_zero]
      have hsub : (m_src : K) * srcCoeff h - OK.toK (wconjOK x y) * PowerSeries.coeff p g =
          ∑ d ∈ (Finset.range (p + 1)).erase 1,
            OK.toK (wconjOK x y) * (PowerSeries.coeff d LA * PowerSeries.coeff p (g ^ d)) := by
        rw [← hcp, ← Finset.add_sum_erase _ _ h1mem, hterm1, add_sub_cancel_left]
      rw [hsub, Finset.sum_div]
      exact isPInt_sum P _ _ hmid
    have h0 := toR2_eq_zero_of_isPInt_div_p_sq P (isPInt_sub P hRHS_pint hwc_gp_pint) hdiff_sq
    rw [toR2_sub P hRHS_pint hwc_gp_pint,
      toR2_mul P (isPInt_natCast P m_src) (isPInt_of_isHalfOK P hp2 (hsrc_half h)),
      toR2_natCast P m_src,
      toR2_mul P (isPInt_of_OK P (wconjOK x y)) (hpint_g p),
      toR2_of_OK P, hgp_eq] at h0
    exact (sub_eq_zero.mp h0).symm
  -- Step 8: Extract `[z^{p^2}]` mod `P^2`!
  have hclimax_p2 : (m_src : P.R2) * toR2 P (srcCoeff Nidx) (isPInt_of_isHalfOK P hp2 (hsrc_half Nidx)) =
      P.ev2 (wconjOK x y) *
        toR2 P (aCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h)) *
        (toR2 P ratio hpint_ratio) ^ p := by
    have hmul_p2 : PowerSeries.C ((p : K) * OK.toK (wconjOK x y)) * PowerSeries.subst g LA =
        PowerSeries.C ((m_src : K) * (p : K) ^ 2) * L_src := by
      calc PowerSeries.C ((p : K) * OK.toK (wconjOK x y)) * PowerSeries.subst g LA
          = PowerSeries.C (p : K) * (PowerSeries.C (OK.toK (wconjOK x y)) * PowerSeries.subst g LA) := by
            rw [map_mul, mul_assoc]
        _ = PowerSeries.C (p : K) * (PowerSeries.C ((m_src : K) * (p : K)) * L_src) := by rw [hmul_wconj]
        _ = PowerSeries.C ((m_src : K) * (p : K) ^ 2) * L_src := by rw [← mul_assoc, ← map_mul]; congr 2; ring
    have hcp2 := congrArg (PowerSeries.coeff (p ^ 2)) hmul_p2
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub_g] at hcp2
    have hRHS_p2 : (m_src : K) * (p : K) ^ 2 * PowerSeries.coeff (p ^ 2) L_src = (m_src : K) * srcCoeff Nidx := by
      have hLN := hL_coeff Nidx
      rw [h2N, Nat.cast_pow] at hLN
      rw [hLN]; field_simp [hpK]
    rw [hRHS_p2] at hcp2
    have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d LA • PowerSeries.coeff (p ^ 2) (g ^ d) =
        ∑ d ∈ Finset.range (p ^ 2 + 1), PowerSeries.coeff d LA * PowerSeries.coeff (p ^ 2) (g ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (p ^ 2 + 1))]
      · refine Finset.sum_congr rfl fun d _ => rfl
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        apply hd; rw [coeff_pow_eq_zero_of_lt hg0 (by omega), smul_zero]
    rw [hfin, Finset.mul_sum] at hcp2
    -- Every term d ≠ p in range (p^2 + 1) vanishes mod P^2!
    have hmid2 : ∀ d ∈ (Finset.range (p ^ 2 + 1)).erase p,
        isPInt P (((p : K) * OK.toK (wconjOK x y) *
          (PowerSeries.coeff d LA * PowerSeries.coeff (p ^ 2) (g ^ d))) / (p : K) ^ 2) := by
      intro d hd
      have hdp2 : d ≤ p ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hd))
      have hdp : d ≠ p := Finset.ne_of_mem_erase hd
      cases d with
      | zero => simp [LA, isPInt_zero P]
      | succ d =>
        by_cases hdeq : d + 1 = p ^ 2
        · -- d = p^2: (p * wconj) * (a_N / p^2) * wbar^(p^2) = m_src * a_N * wbar^(p^2 - 1)!
          rw [hdeq, coeff_pow_diag_one hg0 (p ^ 2), hg1]
          have hp2_odd : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hodd_p]
          have hLAN : PowerSeries.coeff (p ^ 2) LA = aCoeff Nidx / ((p : K) ^ 2) := by
            simp only [LA, PowerSeries.coeff_mk, if_pos hp2_odd, Nat.cast_pow]
            congr 2; omega
          rw [hLAN]
          have hp2_ge3 : 3 ≤ p ^ 2 := by nlinarith
          have hsimp : ((p : K) * OK.toK (wconjOK x y) * (aCoeff Nidx / (p : K) ^ 2 * OK.toK (wbarOK x y) ^ (p ^ 2))) / (p : K) ^ 2 =
              (m_src : K) * aCoeff Nidx * (OK.toK (wbarOK x y) / (p : K)) ^ 2 * OK.toK (wbarOK x y) ^ (p ^ 2 - 3) := by
            have hp_split : p ^ 2 = 1 + 2 + (p ^ 2 - 3) := by omega
            have hpow : OK.toK (wbarOK x y) ^ (p ^ 2) =
                OK.toK (wbarOK x y) * OK.toK (wbarOK x y) ^ 2 * OK.toK (wbarOK x y) ^ (p ^ 2 - 3) := by
              conv_lhs => rw [hp_split, pow_add, pow_add, pow_one]
            rw [hpow, div_pow]
            calc ((p : K) * OK.toK (wconjOK x y) * (aCoeff Nidx / (p : K) ^ 2 *
                    (OK.toK (wbarOK x y) * OK.toK (wbarOK x y) ^ 2 * OK.toK (wbarOK x y) ^ (p ^ 2 - 3)))) / (p : K) ^ 2
                = ((OK.toK (wconjOK x y) * OK.toK (wbarOK x y)) / (p : K)) * aCoeff Nidx *
                    (OK.toK (wbarOK x y) ^ 2 / (p : K) ^ 2) * OK.toK (wbarOK x y) ^ (p ^ 2 - 3) := by
                  field_simp [hpK]
              _ = _ := by rw [hwc_wb, mul_div_cancel_right₀ _ hpK]
          rw [hsimp]
          exact isPInt_mul P (isPInt_mul P (isPInt_mul P (isPInt_natCast P m_src)
            (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff Nidx))) (isPInt_pow P hwbar_div_p 2))
            (isPInt_pow P (isPInt_of_OK P (wbarOK x y)) (p ^ 2 - 3))
        · -- 1 ≤ d + 1 < p^2 and d + 1 ≠ p: p * coeff (d+1) LA is isPInt, AND coeff (p^2) (g^(d+1)) / p^2 is isPInt!
          have hd_lt : d + 1 < p ^ 2 := by omega
          have hp_LAd : isPInt P ((p : K) * PowerSeries.coeff (d + 1) LA) := by
            simp only [LA, PowerSeries.coeff_mk]
            split_ifs
            · by_cases hdvd : p ∣ (d + 1)
              · obtain ⟨k, hk⟩ := hdvd
                have hk_pos : 0 < k := by
                  by_contra h0; push Not at h0
                  have : k = 0 := by omega
                  rw [this, mul_zero] at hk; omega
                have hk_lt : k < p := by
                  by_contra hge; push Not at hge
                  have : p * p ≤ p * k := Nat.mul_le_mul_left p hge
                  rw [← sq] at this; omega
                have hsimp : (p : K) * (aCoeff ((d + 1) / 2) / ((d + 1 : ℕ) : K)) =
                    aCoeff ((d + 1) / 2) * ((k : K))⁻¹ := by
                  rw [hk, Nat.cast_mul]; field_simp [hpK]
                rw [hsimp]
                exact isPInt_mul P (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff _))
                  (hnat_inv_pint k (Nat.not_dvd_of_pos_of_lt hk_pos hk_lt))
              · rw [mul_div_assoc', div_eq_mul_inv]
                exact isPInt_mul P (isPInt_mul P (isPInt_natCast P p)
                  (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff _))) (hnat_inv_pint (d + 1) hdvd)
            · rw [mul_zero]; exact isPInt_zero P
          have hgp2_sq : isPInt P (PowerSeries.coeff (p ^ 2) (g ^ (d + 1)) / (p : K) ^ 2) := by
            by_cases hlt : d + 1 < p
            · exact hpow_div_p_sq_gt (d + 1) (by omega) (p ^ 2) (by
                have h1 : (d + 1 + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                rwa [← sq] at h1)
            · have hgt : p + 1 ≤ d + 1 := by omega
              exact hpow_div_p_sq_lt (d + 1) (p ^ 2) (by
                have h1 : (p + 1) * p ≤ (d + 1) * p := Nat.mul_le_mul_right p hgt
                have h2 : p ^ 2 + p = (p + 1) * p := by ring
                omega)
          have hrearr : ((p : K) * OK.toK (wconjOK x y) *
              (PowerSeries.coeff (d + 1) LA * PowerSeries.coeff (p ^ 2) (g ^ (d + 1)))) / (p : K) ^ 2 =
              (OK.toK (wconjOK x y) * ((p : K) * PowerSeries.coeff (d + 1) LA)) *
                (PowerSeries.coeff (p ^ 2) (g ^ (d + 1)) / (p : K) ^ 2) := by ring
          rw [hrearr]
          exact isPInt_mul P (isPInt_mul P (isPInt_of_OK P (wconjOK x y)) hp_LAd) hgp2_sq
    -- Term d = p equals wconj * aCoeff h * coeff (p^2) (g ^ p)!
    have hpmem : p ∈ Finset.range (p ^ 2 + 1) := Finset.mem_range.mpr (by nlinarith)
    have hterm_p : (p : K) * OK.toK (wconjOK x y) *
        (PowerSeries.coeff p LA * PowerSeries.coeff (p ^ 2) (g ^ p)) =
        OK.toK (wconjOK x y) * aCoeff h * PowerSeries.coeff (p ^ 2) (g ^ p) := by
      have hLAp : PowerSeries.coeff p LA = aCoeff h / (p : K) := by
        simp only [LA, PowerSeries.coeff_mk, if_pos hodd_p]; rfl
      rw [hLAp]; field_simp [hpK]
    have hRHS_pint := isPInt_mul P (isPInt_natCast P m_src) (isPInt_of_isHalfOK P hp2 (hsrc_half Nidx))
    have hgp2_pint : isPInt P (PowerSeries.coeff (p ^ 2) (g ^ p)) :=
      isPInt_of_isHalfOK P hp2 (isHalfOKPS_pow hg_half p (p ^ 2))
    have hmain_pint : isPInt P (OK.toK (wconjOK x y) * aCoeff h * PowerSeries.coeff (p ^ 2) (g ^ p)) :=
      isPInt_mul P (isPInt_mul P (isPInt_of_OK P (wconjOK x y))
        (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h))) hgp2_pint
    have hdiff_sq : isPInt P (((m_src : K) * srcCoeff Nidx -
        OK.toK (wconjOK x y) * aCoeff h * PowerSeries.coeff (p ^ 2) (g ^ p)) / (p : K) ^ 2) := by
      have hsub : (m_src : K) * srcCoeff Nidx -
          OK.toK (wconjOK x y) * aCoeff h * PowerSeries.coeff (p ^ 2) (g ^ p) =
          ∑ d ∈ (Finset.range (p ^ 2 + 1)).erase p,
            (p : K) * OK.toK (wconjOK x y) *
              (PowerSeries.coeff d LA * PowerSeries.coeff (p ^ 2) (g ^ d)) := by
        rw [← hcp2, ← Finset.add_sum_erase _ _ hpmem, hterm_p, add_sub_cancel_left]
      rw [hsub, Finset.sum_div]
      exact isPInt_sum P _ _ hmid2
    have h0 := toR2_eq_zero_of_isPInt_div_p_sq P (isPInt_sub P hRHS_pint hmain_pint) hdiff_sq
    rw [toR2_sub P hRHS_pint hmain_pint,
      toR2_mul P (isPInt_natCast P m_src) (isPInt_of_isHalfOK P hp2 (hsrc_half Nidx)),
      toR2_natCast P m_src,
      toR2_mul P (isPInt_mul P (isPInt_of_OK P (wconjOK x y)) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h))) hgp2_pint,
      toR2_mul P (isPInt_of_OK P (wconjOK x y)) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h)),
      toR2_of_OK P] at h0
    have hgp_pow : toR2 P (PowerSeries.coeff (p ^ 2) (g ^ p)) hgp2_pint =
        (toR2 P ratio hpint_ratio) ^ p := by
      have hdiag := hpow_diag_p p
      rw [← sq] at hdiag
      have hsub_p := isPInt_sub P hgp2_pint (isPInt_pow P (hpint_g p) p)
      have hz := toR2_eq_zero_of_isPInt_div_p_sq P hsub_p hdiag
      rw [toR2_sub P hgp2_pint (isPInt_pow P (hpint_g p) p),
        toR2_pow P (hpint_g p) p, hgp_eq] at hz
      exact sub_eq_zero.mp hz
    rw [hgp_pow] at h0
    exact sub_eq_zero.mp h0
  exact ⟨hclimax_p, hclimax_p2⟩

/-! ### Part 4: Galois-Twist Product & Final Proofs of Conjecture 1 and Conjecture 2 -/

private lemma euler_two_pow_pm1_pow_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((2 : ZMod (p ^ 2)) ^ (p - 1)) ^ p = 1 := by
  have hp : p.Prime := Fact.out
  have h2u : IsUnit (2 : ZMod (p ^ 2)) :=
    isUnit_iff_exists_inv.mpr ⟨_, two_mul_inv_zmod_sq hp hp2⟩
  have htot : Nat.totient (p ^ 2) = (p - 1) * p := by
    rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    simp [mul_comm]
  rw [← pow_mul, ← htot]
  have hunit : (h2u.unit : ZMod (p ^ 2)) ^ Nat.totient (p ^ 2) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  rw [← h2u.unit_spec]
  exact hunit

private lemma neg_one_pow_div4_eq_leg2_mod4_1 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ((-1 : ZMod (p ^ 2)) ^ ((p - 1) / 4)) = leg2 p := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 ≠ 0 := by omega
  unfold leg2
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have hmod8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases hmod8 with h1 | h5
  · have hev : ((p - 1) / 4) % 2 = 0 := by omega
    rw [show (p - 1) / 4 = 2 * (((p - 1) / 4) / 2) by omega, pow_mul]
    simp [hp_odd, h1]
  · have hodd : ((p - 1) / 4) % 2 = 1 := by omega
    rw [show (p - 1) / 4 = 2 * (((p - 1) / 4) / 2) + 1 by omega, pow_add, pow_mul]
    simp [hp_odd, h5]

private lemma neg_one_pow_div4_eq_leg2_mod4_3 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ((-1 : ZMod (p ^ 2)) ^ ((p + 1) / 4)) = leg2 p := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 ≠ 0 := by omega
  unfold leg2
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have hmod8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h3 | h7
  · have hodd : ((p + 1) / 4) % 2 = 1 := by omega
    rw [show (p + 1) / 4 = 2 * (((p + 1) / 4) / 2) + 1 by omega, pow_add, pow_mul]
    simp [hp_odd, h3]
  · have hev : ((p + 1) / 4) % 2 = 0 := by omega
    rw [show (p + 1) / 4 = 2 * (((p + 1) / 4) / 2) by omega, pow_mul]
    simp [hp_odd, h7]

/-- **Conjecture 1 Core Proof ($p \equiv 1, 9 \pmod{20}$, $p = x^2 + 5y^2$):**
$\sum_{k=0}^{p-1} a(k) = 4 x^2 - 2 p$ in `ZMod (p ^ 2)`. -/
theorem conjecture1_zmod_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp4 : p % 4 = 1) (hs5 : ∃ r : ZMod p, r ^ 2 = 5) (hi : ∃ r : ZMod p, r ^ 2 = -1)
    (hleg : (-5 : ZMod p) ^ (p / 2) = 1)
    (x y : ℤ) (hxy : (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    (∑ k ∈ Finset.range p, (a179524 k : ZMod (p ^ 2))) =
      (4 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := by omega
  set h := p / 2
  set Nidx := (p ^ 2 - 1) / 2
  set u0 : ZMod (p ^ 2) := -((2 : ZMod (p ^ 2))⁻¹ ^ 2)
  set T : ZMod (p ^ 2) := (4 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2))
  -- Construct SplitPlace P with R2 ≃+* ZMod (p^2)!
  obtain ⟨P, eR, hwbar0, _hwconj_ne, heR_int, heR_wconj_sq'⟩ :=
    exists_splitPlace_case1 hp2 hp5 hs5 hi x y hxy
  have heR_wconj_sq : eR (P.ev2 (wconjOK x y)) ^ 2 = T := heR_wconj_sq'
  have hembed : ∀ z : ℤ, P.ev2 (z : OK) = eR.symm.toRingHom (z : ZMod (p ^ 2)) := by
    intro z; rw [← heR_int z]; simp
  -- Extract polynomial structure for `pt1 x y`!
  obtain ⟨hD0, hDg, hN_deg, hD_deg, hratio_half, _hratio_inv_half, hrec, hratio_norm⟩ :=
    pt1_poly_structure hp2 hp4 x y hxy
  set pt := pt1 x y
  set N := pt.qX.c0.num
  set D := pt.qX.c0.denom
  set ratio := N.coeff p / D.coeff 0
  have hlog : PowerSeries.subst pt.X LA = PowerSeries.C (OK.toK (wbarOK x y)) * LA := by
    have h1 := subst_LA_pt1 x y
    have hwb : (x : K) + (y : K) * is5K = OK.toK (wbarOK x y) := by
      ext <;> simp [is5K, is5OK, OK.toK, wbarOK]
    rwa [hwb] at h1
  have hLA_coeff : ∀ k, PowerSeries.coeff (2 * k + 1) LA = aCoeff k / ((2 * k + 1 : ℕ) : K) := by
    intro k; simp only [LA, PowerSeries.coeff_mk, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte]
    congr 2; omega
  -- Apply unified formal_group_climax to BOTH `P` and `P.twist`!
  have hP := formal_group_climax hp2 P x y hwbar0 1 (by simpa using hxy) LA LA' aCoeff
    derivative_LA isHalfOKPS_LA' hLA_coeff isHalfOK_aCoeff aCoeff_zero
    pt.X pt.hX0 pt.hX_half hlog N D hD0 hDg hN_deg hD_deg hratio_half hrec
  have hwbar0_tw : P.twist.ev1 (wbarOK x y) = 0 := by
    change P.ev1 (sigma5iOK (wbarOK x y)) = 0
    rw [sigma5iOK_wbarOK]; exact hwbar0
  have hPt := formal_group_climax hp2 P.twist x y hwbar0_tw 1 (by simpa using hxy) LA LA' aCoeff
    derivative_LA isHalfOKPS_LA' hLA_coeff isHalfOK_aCoeff aCoeff_zero
    pt.X pt.hX0 pt.hX_half hlog N D hD0 hDg hN_deg hD_deg hratio_half hrec
  have hwconj_tw : P.twist.ev2 (wconjOK x y) = P.ev2 (wconjOK x y) := by
    change P.ev2 (sigma5iOK (wconjOK x y)) = _; rw [sigma5iOK_wconjOK]
  -- Evaluate ratio * sigma5iK ratio in ZMod (p^2)!
  have hratio_prod : eR (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half) *
      toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) =
      leg2 p * ((4 : ZMod (p ^ 2))⁻¹) ^ h := by
    have hpi_r : isPInt P ratio := isPInt_of_isHalfOK P hp2 hratio_half
    have hs_int : isPInt P (sigma5iK ratio) := isPInt_sigma5iK_of_twist P (isPInt_of_isHalfOK P.twist hp2 hratio_half)
    rw [toR2_twist P _ hs_int, ← toR2_mul P hpi_r hs_int (isPInt_mul P hpi_r hs_int)]
    have hnorm_q : (-1 : K) ^ ((p - 1) / 4) * ((4 : K)⁻¹) ^ h =
        ratToK ((((-1 : ℤ) ^ ((p - 1) / 4) : ℤ) : ℚ) / (2 : ℚ) ^ (2 * h)) := by
      rw [map_div₀, map_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one, map_pow, map_ofNat,
        pow_mul, show (2 : K) ^ 2 = 4 by norm_num, div_eq_mul_inv, inv_pow]
    have hpi_q : isPInt P (ratToK ((((-1 : ℤ) ^ ((p - 1) / 4) : ℤ) : ℚ) / (2 : ℚ) ^ (2 * h))) := by
      rw [← hnorm_q, ← hratio_norm]; exact isPInt_mul P hpi_r hs_int
    rw [toR2_proof_irrel P (hratio_norm.trans hnorm_q) _ hpi_q,
      toR2_ratToK_div_pow2 hp2 P eR.symm.toRingHom hembed _ (2 * h) hpi_q]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply,
      Int.cast_pow, Int.cast_neg, Int.cast_one, neg_one_pow_div4_eq_leg2_mod4_1 hp4]
    congr 1
    rw [pow_mul]
    congr 1
    have h4u : IsUnit (4 : ZMod (p ^ 2)) := by
      rw [show (4 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 2 by norm_num]
      exact (isUnit_iff_exists_inv.mpr ⟨_, two_mul_inv_zmod_sq hp hp2⟩).pow 2
    apply h4u.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ h4u, show (4 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 2 by norm_num,
      ← mul_pow, two_mul_inv_zmod_sq hp hp2, one_pow]
  -- Evaluate aCoeff n * aCoeff n (twisted) = polyC p n u0!
  have ha_prod : ∀ n, eR (toR2 P (aCoeff n) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff n)) *
      toR2 P.twist (aCoeff n) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff n))) =
      polyC p n u0 := by
    intro n
    have hpi_a : isPInt P (aCoeff n) := isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff n)
    have hs_int : isPInt P (sigma5iK (aCoeff n)) :=
      isPInt_sigma5iK_of_twist P (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff n))
    rw [toR2_twist P _ hs_int, ← toR2_mul P hpi_a hs_int (isPInt_mul P hpi_a hs_int)]
    have hpi_c : isPInt P (ratToK ((CPoly n).eval (-1 / 16))) := by
      rw [← aCoeff_mul_sigma5iK n]; exact isPInt_mul P hpi_a hs_int
    rw [toR2_proof_irrel P (aCoeff_mul_sigma5iK n) _ hpi_c,
      toR2_CPoly_eval hp2 P eR.symm.toRingHom hembed n hpi_c]
    simp [u0]
  have h4inv_4 : (4 : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹ = 1 := by
    have h4u : IsUnit (4 : ZMod (p ^ 2)) := by
      rw [show (4 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 2 by norm_num]
      exact (isUnit_iff_exists_inv.mpr ⟨_, two_mul_inv_zmod_sq hp hp2⟩).pow 2
    exact ZMod.mul_inv_of_unit _ h4u
  -- Multiply the `[z^p]` equations of `P` and `P.twist` => `polyF3 p u0 = T`!
  have hF3 : polyF3 p u0 = T := by
    have hm1 := congrArg eR (congrArg₂ (· * ·) hP.1 hPt.1)
    rw [hwconj_tw] at hm1
    simp only [map_mul, Nat.cast_one, one_mul] at hm1
    have hL : eR (P.ev2 (wconjOK x y)) * eR (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half)) *
        (eR (P.ev2 (wconjOK x y)) * eR (toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half))) =
        T * (leg2 p * ((4 : ZMod (p ^ 2))⁻¹) ^ h) := by
      rw [← heR_wconj_sq, ← hratio_prod, map_mul]; ring
    have hR' : eR (toR2 P (aCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h))) *
        eR (toR2 P.twist (aCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff h))) =
        polyC p h u0 := by rw [← map_mul, ha_prod h]
    rw [hL, hR'] at hm1
    rw [polyF3_eq, ← hm1]
    calc (4 : ZMod (p ^ 2)) ^ h * leg2 p * (T * (leg2 p * ((4 : ZMod (p ^ 2))⁻¹) ^ h))
        = T * ((4 : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹) ^ h * (leg2 p) ^ 2 := by rw [mul_pow]; ring
      _ = T := by rw [h4inv_4, one_pow, leg2_sq hp2, mul_one, mul_one]
  -- Multiply the `[z^{p^2}]` equations of `P` and `P.twist` => `polyC p Nidx u0 = leg2 p * polyC p h u0 * T`!
  have hCN : polyC p Nidx u0 = leg2 p * polyC p h u0 * T := by
    have hm2 := congrArg eR (congrArg₂ (· * ·) hP.2 hPt.2)
    rw [hwconj_tw] at hm2
    simp only [map_mul, Nat.cast_one, one_mul, map_pow] at hm2
    have hL : eR (toR2 P (aCoeff Nidx) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff Nidx))) *
        eR (toR2 P.twist (aCoeff Nidx) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff Nidx))) =
        polyC p Nidx u0 := by rw [← map_mul, ha_prod Nidx]
    have hR' : eR (P.ev2 (wconjOK x y)) * eR (toR2 P (aCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h))) *
          eR (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half)) ^ p *
        (eR (P.ev2 (wconjOK x y)) * eR (toR2 P.twist (aCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff h))) *
          eR (toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) ^ p) =
        T * polyC p h u0 * (leg2 p * ((4 : ZMod (p ^ 2))⁻¹) ^ h) ^ p := by
      rw [← heR_wconj_sq, ← ha_prod h, ← hratio_prod, map_mul, map_mul, mul_pow]; ring
    rw [hL, hR'] at hm2
    -- Simplify `(leg2 p * (4⁻¹)^h)^p = leg2 p` via Euler's theorem `(2^(p-1))^p = 1`!
    have hleg_p : (leg2 p) ^ p = leg2 p := by
      conv_lhs => arg 2; rw [show p = 2 * h + 1 by omega]
      rw [pow_succ (leg2 p) (2 * h), pow_mul (leg2 p) 2 h, leg2_sq hp2, one_pow, one_mul]
    have h4h_p : (((4 : ZMod (p ^ 2))⁻¹) ^ h) ^ p = 1 := by
      have h4_eq : (4 : ZMod (p ^ 2)) ^ h = (2 : ZMod (p ^ 2)) ^ (p - 1) := by
        rw [show (4 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 2 by norm_num, ← pow_mul,
          show 2 * h = p - 1 by omega]
      have h4h_u : IsUnit (((4 : ZMod (p ^ 2)) ^ h) ^ p) := by
        rw [h4_eq, euler_two_pow_pm1_pow_p hp2]; exact isUnit_one
      apply h4h_u.mul_left_cancel
      rw [← mul_pow, ← mul_pow, h4inv_4, one_pow, one_pow, h4_eq, euler_two_pow_pm1_pow_p hp2, mul_one]
    rw [mul_pow, hleg_p, h4h_p, mul_one] at hm2
    rw [hm2]; ring
  -- Verify `π T ≠ 0` (since `π T = 4 * x^2 ≠ 0 mod p`!)
  have hT_ne : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) T ≠ 0 := by
    intro h0
    have hT_eq : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) T =
        4 * (x : ZMod p) ^ 2 := by
      simp only [T, map_sub, map_mul, map_pow, map_ofNat, map_intCast, Int.cast_natCast,
        map_natCast, ZMod.natCast_self, mul_zero, sub_zero]
    rw [hT_eq] at h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)))
    have h4ne : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
    have hx0 : (x : ZMod p) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left h4ne)
    have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
    have hp5y : (p : ℤ) ∣ 5 * y ^ 2 := by
      have : 5 * y ^ 2 = (p : ℤ) - x ^ 2 := by linarith
      rw [this]; exact dvd_sub dvd_rfl (dvd_pow hpx (by norm_num : 2 ≠ 0))
    have hpy : (p : ℤ) ∣ y := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hp5y with h5 | hy2
      · exfalso; exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (Int.natCast_dvd_natCast.mp h5))
      · exact hpZ.dvd_of_dvd_pow hy2
    have hp2_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      conv_rhs => rw [hxy]
      exact dvd_add (pow_dvd_pow_of_dvd hpx 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) 5)
    have hle := Int.le_of_dvd (by exact_mod_cast hp.pos) hp2_dvd
    have : 2 ≤ p := hp.two_le
    nlinarith
  exact master_reduction_of_Ch_CN hp2 hp5 hleg T hT_ne hF3 hCN

/-- **Conjecture 2 Core Proof ($p \equiv 3, 7 \pmod{20}$, $2p = x^2 + 5y^2$):**
$\sum_{k=0}^{p-1} a(k) = 2 x^2 - 2 p$ in `ZMod (p ^ 2)`. -/
theorem conjecture2_zmod_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp4 : p % 4 = 3) (his5 : ∃ r : ZMod p, r ^ 2 = -5) (hnsq : ∀ r : ZMod p, r ^ 2 ≠ -1)
    (hleg : (-5 : ZMod p) ^ (p / 2) = 1)
    (x y : ℤ) (hxy : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    (∑ k ∈ Finset.range p, (a179524 k : ZMod (p ^ 2))) =
      (2 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := by omega
  set h := p / 2
  set Nidx := (p ^ 2 - 1) / 2
  set u0 : ZMod (p ^ 2) := -((2 : ZMod (p ^ 2))⁻¹ ^ 2)
  set T : ZMod (p ^ 2) := (2 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2))
  -- Construct SplitPlace P with R2 ≃+* QuadI (ZMod (p^2))!
  obtain ⟨P, eR, hwbar0, _hwconj_ne, heR_int, heR_wconj_sq'⟩ :=
    exists_splitPlace_case2 hp2 hp5 his5 hnsq x y hxy
  have heR_wconj_sq : eR (P.ev2 (wconjOK x y)) ^ 2 = QuadI.toQuadI (ZMod (p ^ 2)) (2 * T) := heR_wconj_sq'
  let embed : ZMod (p ^ 2) →+* P.R2 := eR.symm.toRingHom.comp (QuadI.toQuadI (ZMod (p ^ 2)))
  have hembed : ∀ z : ℤ, P.ev2 (z : OK) = embed (z : ZMod (p ^ 2)) := by
    intro z; simp only [embed, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      ← heR_int z, RingEquiv.symm_apply_apply]
  -- Extract polynomial structure for `pt2 a b`!
  obtain ⟨h2a, hD0, hDg, hN_deg, hD_deg, hratio_half, _hratio_inv_half, hrec, hratio_norm⟩ :=
    pt2_poly_structure hp2 hp4 x y hxy
  set a : ℤ := (y - x) / 2
  set b : ℤ := y
  set pt := pt2 a b
  set N := pt.qX.c0.num
  set D := pt.qX.c0.denom
  set ratio := N.coeff p / D.coeff 0
  have hlog : PowerSeries.subst pt.X LA = PowerSeries.C (OK.toK (wbarOK x y)) * LB := by
    have h1 := subst_LA_pt2 a b
    have hwb : (((b - 2 * a : ℤ) : K) + (b : K) * is5K) = OK.toK (wbarOK x y) := by
      have hba : b - 2 * a = x := by dsimp only [a, b]; linarith
      rw [hba]
      ext <;> simp [b, is5K, is5OK, OK.toK, wbarOK]
    rwa [hwb] at h1
  have hLB_coeff : ∀ k, PowerSeries.coeff (2 * k + 1) LB = bCoeff k / ((2 * k + 1 : ℕ) : K) := by
    intro k; simp only [LB, PowerSeries.coeff_mk, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte]
    congr 2; omega
  -- Apply unified formal_group_climax to BOTH `P` and `P.twist`!
  have hP := formal_group_climax hp2 P x y hwbar0 2 (by exact_mod_cast hxy) LB LB' bCoeff
    derivative_LB isHalfOKPS_LB' hLB_coeff isHalfOK_bCoeff bCoeff_zero
    pt.X pt.hX0 pt.hX_half hlog N D hD0 hDg hN_deg hD_deg hratio_half hrec
  have hwbar0_tw : P.twist.ev1 (wbarOK x y) = 0 := by
    change P.ev1 (sigma5iOK (wbarOK x y)) = 0
    rw [sigma5iOK_wbarOK]; exact hwbar0
  have hPt := formal_group_climax hp2 P.twist x y hwbar0_tw 2 (by exact_mod_cast hxy) LB LB' bCoeff
    derivative_LB isHalfOKPS_LB' hLB_coeff isHalfOK_bCoeff bCoeff_zero
    pt.X pt.hX0 pt.hX_half hlog N D hD0 hDg hN_deg hD_deg hratio_half hrec
  have hwconj_tw : P.twist.ev2 (wconjOK x y) = P.ev2 (wconjOK x y) := by
    change P.ev2 (sigma5iOK (wconjOK x y)) = _; rw [sigma5iOK_wconjOK]
  -- Evaluate `ratio * sigma5iK ratio = 2 * leg2 p` in `QuadI (ZMod (p^2))`!
  have hratio_prod : eR (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half) *
      toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) =
      QuadI.toQuadI (ZMod (p ^ 2)) (2 * leg2 p) := by
    have hpi_r : isPInt P ratio := isPInt_of_isHalfOK P hp2 hratio_half
    have hs_int : isPInt P (sigma5iK ratio) := isPInt_sigma5iK_of_twist P (isPInt_of_isHalfOK P.twist hp2 hratio_half)
    rw [toR2_twist P _ hs_int, ← toR2_mul P hpi_r hs_int (isPInt_mul P hpi_r hs_int)]
    have hnorm_z : 2 * (-1 : K) ^ ((p + 1) / 4) = OK.toK ((2 * (-1 : ℤ) ^ ((p + 1) / 4) : ℤ) : OK) := by
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        map_mul, map_pow, map_neg, map_one, map_ofNat]
    have hpi_z : isPInt P (OK.toK ((2 * (-1 : ℤ) ^ ((p + 1) / 4) : ℤ) : OK)) := isPInt_of_OK P _
    rw [toR2_proof_irrel P (hratio_norm.trans hnorm_z) _ hpi_z, toR2_of_OK P, heR_int]
    congr 1
    push_cast
    rw [neg_one_pow_div4_eq_leg2_mod4_3 hp4]
  -- Evaluate `aCoeff n * aCoeff n (twisted)` and `bCoeff n * bCoeff n (twisted)`!
  have ha_prod : ∀ n, eR (toR2 P (aCoeff n) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff n)) *
      toR2 P.twist (aCoeff n) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff n))) =
      QuadI.toQuadI (ZMod (p ^ 2)) (polyC p n u0) := by
    intro n
    have hpi_a : isPInt P (aCoeff n) := isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff n)
    have hs_int : isPInt P (sigma5iK (aCoeff n)) :=
      isPInt_sigma5iK_of_twist P (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff n))
    rw [toR2_twist P _ hs_int, ← toR2_mul P hpi_a hs_int (isPInt_mul P hpi_a hs_int)]
    have hpi_c : isPInt P (ratToK ((CPoly n).eval (-1 / 16))) := by
      rw [← aCoeff_mul_sigma5iK n]; exact isPInt_mul P hpi_a hs_int
    rw [toR2_proof_irrel P (aCoeff_mul_sigma5iK n) _ hpi_c,
      toR2_CPoly_eval hp2 P embed hembed n hpi_c]
    simp [embed, u0]
  have hb_prod : ∀ n, eR (toR2 P (bCoeff n) (isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff n)) *
      toR2 P.twist (bCoeff n) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff n))) =
      QuadI.toQuadI (ZMod (p ^ 2)) ((4 : ZMod (p ^ 2)) ^ n * polyC p n u0) := by
    intro n
    have hpi_b : isPInt P (bCoeff n) := isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff n)
    have hs_int : isPInt P (sigma5iK (bCoeff n)) :=
      isPInt_sigma5iK_of_twist P (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff n))
    rw [toR2_twist P _ hs_int, ← toR2_mul P hpi_b hs_int (isPInt_mul P hpi_b hs_int)]
    have hpi_4_base : isPInt P (4 : K) := by rw [← Nat.cast_ofNat]; exact isPInt_natCast P 4
    have hpi_4 : isPInt P ((4 : K) ^ n) := isPInt_pow P hpi_4_base n
    have hto_4 : toR2 P (4 : K) hpi_4_base = (4 : P.R2) := by
      rw [toR2_proof_irrel P (show (4 : K) = ((4 : ℕ) : K) by simp) hpi_4_base (isPInt_natCast P 4),
        toR2_natCast P 4, Nat.cast_ofNat]
    have hpi_c : isPInt P (ratToK ((CPoly n).eval (-1 / 16))) := by
      rw [← aCoeff_mul_sigma5iK n]
      exact isPInt_mul P (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff n))
        (isPInt_sigma5iK_of_twist P (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff n)))
    rw [toR2_proof_irrel P (bCoeff_mul_sigma5iK n) _ (isPInt_mul P hpi_4 hpi_c),
      toR2_mul P hpi_4 hpi_c, toR2_pow P hpi_4_base n hpi_4, hto_4,
      toR2_CPoly_eval hp2 P embed hembed n hpi_c, map_mul, map_pow, map_ofNat]
    simp only [embed, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply, map_mul, map_pow, map_ofNat, u0]
  have h2u : IsUnit (2 : ZMod (p ^ 2)) := isUnit_iff_exists_inv.mpr ⟨_, two_mul_inv_zmod_sq hp hp2⟩
  have h4u : IsUnit (4 : ZMod (p ^ 2)) := by
    rw [show (4 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 2 by norm_num]; exact h2u.pow 2
  -- Multiply the `[z^p]` equations of `P` and `P.twist` => `polyF3 p u0 = T`!
  have hF3 : polyF3 p u0 = T := by
    have hL : eR (P.ev2 (wconjOK x y) * toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half) *
        (P.ev2 (wconjOK x y) * toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half))) =
        QuadI.toQuadI (ZMod (p ^ 2)) (2 * T * (2 * leg2 p)) := by
      have hrearr : P.ev2 (wconjOK x y) * toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half) *
          (P.ev2 (wconjOK x y) * toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) =
          P.ev2 (wconjOK x y) ^ 2 *
          (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half) *
            toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) := by ring
      rw [hrearr, map_mul, map_pow, heR_wconj_sq, hratio_prod, ← map_mul]
    have hR' : eR (((2 : ℕ) : P.R2) * toR2 P (bCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff h)) *
        (((2 : ℕ) : P.R2) * toR2 P.twist (bCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff h)))) =
        QuadI.toQuadI (ZMod (p ^ 2)) (4 * ((4 : ZMod (p ^ 2)) ^ h * polyC p h u0)) := by
      have : ((2 : ℕ) : P.R2) * toR2 P (bCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff h)) *
          (((2 : ℕ) : P.R2) * toR2 P.twist (bCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff h))) =
          4 * (toR2 P (bCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff h)) *
            toR2 P.twist (bCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff h))) := by
        rw [Nat.cast_ofNat]; ring
      rw [this, map_mul, map_ofNat, hb_prod h, ← map_ofNat (QuadI.toQuadI (ZMod (p ^ 2))) 4, ← map_mul]
    have hm1 := congrArg eR (congrArg₂ (· * ·) hP.1 hPt.1)
    rw [hwconj_tw] at hm1
    have heq_re := congrArg QuadI.re (hL.symm.trans (hm1.trans hR'))
    simp only [QuadI.toQuadI_re] at heq_re
    -- `4 * (leg2 p * T) = 4 * (4^h * polyC p h u0)` => cancel 4, multiply by `leg2 p`!
    have hcancel : leg2 p * T = (4 : ZMod (p ^ 2)) ^ h * polyC p h u0 := by
      apply h4u.mul_left_cancel
      linear_combination heq_re
    rw [polyF3_eq]
    calc (4 : ZMod (p ^ 2)) ^ h * leg2 p * polyC p h u0
        = leg2 p * ((4 : ZMod (p ^ 2)) ^ h * polyC p h u0) := by ring
      _ = leg2 p * (leg2 p * T) := by rw [← hcancel]
      _ = (leg2 p) ^ 2 * T := by ring
      _ = T := by rw [leg2_sq hp2, one_mul]
  -- Multiply the `[z^{p^2}]` equations of `P` and `P.twist` => `polyC p Nidx u0 = leg2 p * polyC p h u0 * T`!
  have hCN : polyC p Nidx u0 = leg2 p * polyC p h u0 * T := by
    have hL : eR (((2 : ℕ) : P.R2) * toR2 P (bCoeff Nidx) (isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff Nidx)) *
        (((2 : ℕ) : P.R2) * toR2 P.twist (bCoeff Nidx) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff Nidx)))) =
        QuadI.toQuadI (ZMod (p ^ 2)) (4 * ((4 : ZMod (p ^ 2)) ^ Nidx * polyC p Nidx u0)) := by
      have : ((2 : ℕ) : P.R2) * toR2 P (bCoeff Nidx) (isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff Nidx)) *
          (((2 : ℕ) : P.R2) * toR2 P.twist (bCoeff Nidx) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff Nidx))) =
          4 * (toR2 P (bCoeff Nidx) (isPInt_of_isHalfOK P hp2 (isHalfOK_bCoeff Nidx)) *
            toR2 P.twist (bCoeff Nidx) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_bCoeff Nidx))) := by
        rw [Nat.cast_ofNat]; ring
      rw [this, map_mul, map_ofNat, hb_prod Nidx, ← map_ofNat (QuadI.toQuadI (ZMod (p ^ 2))) 4, ← map_mul]
    have hR' : eR (P.ev2 (wconjOK x y) * toR2 P (aCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h)) *
          (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half)) ^ p *
        (P.ev2 (wconjOK x y) * toR2 P.twist (aCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff h)) *
          (toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) ^ p)) =
        QuadI.toQuadI (ZMod (p ^ 2)) (2 * T * polyC p h u0 * (2 * leg2 p) ^ p) := by
      have hrearr : P.ev2 (wconjOK x y) * toR2 P (aCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h)) *
            (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half)) ^ p *
          (P.ev2 (wconjOK x y) * toR2 P.twist (aCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff h)) *
            (toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) ^ p) =
          P.ev2 (wconjOK x y) ^ 2 *
          (toR2 P (aCoeff h) (isPInt_of_isHalfOK P hp2 (isHalfOK_aCoeff h)) *
            toR2 P.twist (aCoeff h) (isPInt_of_isHalfOK P.twist hp2 (isHalfOK_aCoeff h))) *
          (toR2 P ratio (isPInt_of_isHalfOK P hp2 hratio_half) *
            toR2 P.twist ratio (isPInt_of_isHalfOK P.twist hp2 hratio_half)) ^ p := by rw [mul_pow]; ring
      rw [hrearr, map_mul, map_mul, map_pow, map_pow, heR_wconj_sq, ha_prod h, hratio_prod,
        ← map_pow, ← map_mul, ← map_mul]
    have hm2 := congrArg eR (congrArg₂ (· * ·) hP.2 hPt.2)
    rw [hwconj_tw] at hm2
    have heq_re := congrArg QuadI.re (hL.symm.trans (hm2.trans hR'))
    simp only [QuadI.toQuadI_re] at heq_re
    -- Simplify powers of 2 using `(2^(p-1))^p = 1`:
    -- LHS: `4 * 4^Nidx = 2^(2 + 2*Nidx) = 2^(p^2 + 1) = 2^(p + 1) * (2^(p-1))^p = 2^(p + 1)`!
    -- RHS: `2 * 2^p = 2^(p + 1)`!
    have h2pow_L : (4 : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2)) ^ Nidx = (2 : ZMod (p ^ 2)) ^ (p + 1) := by
      rw [show (4 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 2 by norm_num, ← pow_mul, ← pow_add]
      have hexp : 2 + 2 * Nidx = (p + 1) + (p - 1) * p := by
        have h2N : 2 * Nidx + 1 = p ^ 2 := by
          have hp2_odd : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hodd_p]
          have : 1 ≤ p ^ 2 := one_le_pow₀ hp.one_le
          omega
        have hmul : (p - 1) * p + p = p ^ 2 := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos, sq]
        omega
      rw [hexp, pow_add, pow_mul, euler_two_pow_pm1_pow_p hp2, mul_one]
    have hleg_p : (leg2 p) ^ p = leg2 p := by
      conv_lhs => arg 2; rw [show p = 2 * h + 1 by omega]
      rw [pow_succ (leg2 p) (2 * h), pow_mul (leg2 p) 2 h, leg2_sq hp2, one_pow, one_mul]
    rw [← mul_assoc, h2pow_L, mul_pow, hleg_p] at heq_re
    have hu_2p1 : IsUnit ((2 : ZMod (p ^ 2)) ^ (p + 1)) := h2u.pow (p + 1)
    apply hu_2p1.mul_left_cancel
    calc (2 : ZMod (p ^ 2)) ^ (p + 1) * polyC p Nidx u0
        = 2 * T * polyC p h u0 * ((2 : ZMod (p ^ 2)) ^ p * leg2 p) := heq_re
      _ = (2 : ZMod (p ^ 2)) ^ (p + 1) * (leg2 p * polyC p h u0 * T) := by
          rw [pow_succ' (2 : ZMod (p ^ 2)) p]; ring
  -- Verify `π T ≠ 0` (since `π T = 2 * x^2 ≠ 0 mod p`!)
  have hT_ne : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) T ≠ 0 := by
    intro h0
    have hT_eq : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) T =
        2 * (x : ZMod p) ^ 2 := by
      simp only [T, map_sub, map_mul, map_pow, map_ofNat, map_intCast, Int.cast_natCast,
        map_natCast, ZMod.natCast_self, mul_zero, sub_zero]
    rw [hT_eq] at h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)))
    have hx0 : (x : ZMod p) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left h2ne)
    have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
    have hp5y : (p : ℤ) ∣ 5 * y ^ 2 := by
      have : 5 * y ^ 2 = 2 * (p : ℤ) - x ^ 2 := by linarith
      rw [this]; exact dvd_sub (dvd_mul_left (p : ℤ) 2) (dvd_pow hpx (by norm_num : 2 ≠ 0))
    have hpy : (p : ℤ) ∣ y := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hp5y with h5 | hy2
      · exfalso; exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (Int.natCast_dvd_natCast.mp h5))
      · exact hpZ.dvd_of_dvd_pow hy2
    have hp2_dvd : (p : ℤ) ^ 2 ∣ 2 * (p : ℤ) := by
      rw [hxy]
      exact dvd_add (pow_dvd_pow_of_dvd hpx 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) 5)
    have hp_dvd2 : (p : ℤ) ∣ 2 := by
      rw [sq] at hp2_dvd
      exact (mul_dvd_mul_iff_right (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).mp hp2_dvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp hp_dvd2))
  exact master_reduction_of_Ch_CN hp2 hp5 hleg T hT_ne hF3 hCN

end Oeis179524Split
