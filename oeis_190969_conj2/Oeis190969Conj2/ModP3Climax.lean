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

public import Oeis190969Conj2.ClausenModP3
public import Oeis190969Conj2.EndoStructure

@[expose] public section

/-!
# Proof of OEIS A190969 `conjecture_2` (Modulo $p^3$ Supercongruence for Split Primes)

For $a(0) = 0$, $a(1) = 1$, $a(n+2) = 5 a(n+1) - 8 a(n)$ and every odd prime
$p \equiv 1, 2, 4 \pmod 7$, we prove Zhi-Wei Sun's modulo $p^3$ supercongruence:
$$\sum_{k=0}^{p-1} \frac{a(4k) \binom{2k}{k}^3}{(-4096)^k} \equiv 0 \pmod{p^3}.$$

The proof combines:
1. Exact Clausen-Legendre expansion modulo $p^3$ (`sMod_cube_eq_clausen_plus_corr`),
2. Exact modulo $\mathfrak{p}^3$ expansion of the CM endomorphism $[\bar{\varpi}] = N / D$
   on the Jacobi quartic $Y^2 = 1 - 2 t_\alpha X^2 + X^4$ (`split_prime_legendre_sq_mod_p3`),
3. Identical cancellation of the two $p^2$ correction terms via the $\mathbb{F}_p[t]$
   polynomial identity `two_mul_sum_legendre_sq_eq_corr_mod_p`,
4. Galois conjugation symmetry at $(x, y, r_3)$ vs $(x, -y, -r_3)$ in $\mathbb{Z}/p^3\mathbb{Z}$.
-/

namespace Oeis190969Conj2

open Polynomial Finset Oeis190969Conj2.K7

private def piBarO7 : O7 := ⟨1, -1⟩

private lemma suK7_mul_piBar_sq : suK7 * O7.toK7 (piBarO7 ^ 2) = 1 := by
  have h1 : piBarO7 ^ 2 = ⟨-1, -1⟩ := by
    ext <;> simp [sq, piBarO7]
  rw [h1]
  ext <;> simp [suK7, O7.toK7] <;> norm_num

private lemma isPInt_suK7_zpow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0) (k : ℤ) :
    isPInt x y (suK7 ^ k) := by
  have hsu : isPInt x y suK7 := isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod isHalfO7_suK7
  have hsu_inv : suK7⁻¹ = O7.toK7 (piBarO7 ^ 2) := by
    apply mul_left_cancel₀ suK7_ne_zero
    rw [mul_inv_cancel₀ suK7_ne_zero, suK7_mul_piBar_sq]
  cases k with
  | ofNat n =>
    change isPInt x y (suK7 ^ (n : ℤ))
    rw [zpow_natCast]
    exact isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod hsu n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hsu_inv]
    exact isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (piBarO7 ^ 2)) (n + 1)

private lemma isPInt_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → K7) (hf : ∀ i ∈ s, isPInt x y (f i)) :
    isPInt x y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero x y p hxy
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma toZMod2_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → K7)
    (hf : ∀ i, isPInt x y (f i)) (hsum : isPInt x y (∑ i ∈ s, f i)) :
    toZMod2 p hp2 r2 hr2 x y (∑ i ∈ s, f i) hsum =
      ∑ i ∈ s, toZMod2 p hp2 r2 hr2 x y (f i) (hf i) := by
  classical
  revert hsum
  induction s using Finset.induction_on with
  | empty =>
    intro hsum
    have h0 : toZMod2 p hp2 r2 hr2 x y (O7.toK7 0) (isPInt_of_O7 x y p hxy 0) = 0 := by
      rw [toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod 0]; simp
    simp only [Finset.sum_empty] at hsum ⊢
    convert h0 using 1
    simp
  | insert a s ha ih =>
    intro hsum
    have hrest : isPInt x y (∑ i ∈ s, f i) :=
      isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod s f (fun i _ => hf i)
    have hadd : isPInt x y (f a + ∑ i ∈ s, f i) :=
      isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod (hf a) hrest
    have h1 : toZMod2 p hp2 r2 hr2 x y (∑ i ∈ insert a s, f i) hsum =
        toZMod2 p hp2 r2 hr2 x y (f a + ∑ i ∈ s, f i) hadd := by
      congr 1; exact Finset.sum_insert ha
    rw [h1, toZMod2_add p hp2 r2 hr2 x y hxy hwbar_mod (hf a) hrest hadd,
      ih hrest, Finset.sum_insert ha]

private lemma toZMod2_congr (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (r2 : ZMod (p ^ 2)) (hr2 : r2 ^ 2 = -7) (x y : ℤ)
    {z1 z2 : K7} (h1 : isPInt x y z1) (h2 : isPInt x y z2) (heq : z1 = z2) :
    toZMod2 p hp2 r2 hr2 x y z1 h1 = toZMod2 p hp2 r2 hr2 x y z2 h2 := by
  subst heq; rfl

private lemma wbar_toK7_ne_zero (p : ℕ) [Fact p.Prime] (x y : ℤ)
    (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ)) : O7.toK7 (wbar x y) ≠ 0 := by
  intro h0
  have h1 := O7.toK7_injective (h0.trans (map_zero O7.toK7).symm)
  have hn := wbar_norm p x y hxy
  rw [h1, (O7.norm_eq_zero_iff 0).mpr rfl] at hn
  exact (Fact.out : p.Prime).ne_zero hn.symm

private lemma coeff_pow_diag {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (d : ℕ) :
    PowerSeries.coeff d (g ^ d) = (PowerSeries.coeff 1 g) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', PowerSeries.coeff_mul, pow_succ']
    rw [Finset.sum_eq_single (1, d)]
    · rw [ih]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      rcases lt_trichotomy ab.1 1 with hlt | heq | hgt
      · have ha0 : ab.1 = 0 := by omega
        rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_mul]
      · exfalso; apply hne; ext <;> dsimp <;> omega
      · have hbd : ab.2 < d := by omega
        rw [coeff_pow_eq_zero_of_lt hg0 d ab.2 hbd, mul_zero]
    · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr (by omega))

private lemma Acoeff_eq_suK7_mul_leg (m : ℕ) :
    (2 : K7) ^ m * Acoeff m =
      ((-1 : K7) ^ m * suK7 ^ m) * (intLegendre m).eval₂ (Int.castRingHom K7) tAlphaK7 := by
  have hmap := congrArg (Polynomial.eval₂ (QuadNeg7.toQuad ℚ) (-tAlphaK7)) (map_intLegendre m)
  rw [Polynomial.eval₂_map, Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_C] at hmap
  have hcomp_hom : (QuadNeg7.toQuad ℚ).comp (Int.castRingHom ℚ) = Int.castRingHom K7 :=
    RingHom.ext fun z => by ext <;> simp
  rw [hcomp_hom] at hmap
  have h2pow : QuadNeg7.toQuad ℚ ((2 : ℚ) ^ m) = (2 : K7) ^ m := by
    rw [map_pow, map_ofNat]
  rw [h2pow] at hmap
  have hneg := congrArg (Polynomial.eval₂ (Int.castRingHom K7) tAlphaK7) (intLegendre_comp_neg m)
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X, Polynomial.smul_eq_C_mul,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hneg
  simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_neg, Int.cast_one] at hneg
  rw [hneg] at hmap
  unfold Acoeff
  linear_combination suK7 ^ m * hmap.symm

/-- **Step 2 (Exact modulo $p^3$ formal-group evaluation of $P_h(t_\alpha)^2$):**
For every prime $p \ge 5$ with $x^2 + 7y^2 = p$, $r_3^2 = -7$ in $\mathbb{Z}/p^3\mathbb{Z}$,
and $\bar{\varpi} = x - y r_3 \equiv 0 \pmod p$:
$$\phi_{r_3}(P_h(t_\alpha)^2)
  = \mathrm{evalO7\_3}(\varpi)^2
    - 2 p^2 \sum_{m=0}^{h-1} P_m(\phi_{r_3}(t_\alpha))^2 \cdot ((2m+1)^2)^{-1}$$
in $\mathbb{Z}/p^3\mathbb{Z}$. -/
lemma split_prime_legendre_sq_mod_p3 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p (by omega) r3 hr3 (wbar x y)) = 0) :
    let h := p / 2
    let inv2 : ZMod (p ^ 3) := (2 : ZMod (p ^ 3))⁻¹
    let inv2Q : QuadNeg7 (ZMod (p ^ 3)) := QuadNeg7.toQuad (ZMod (p ^ 3)) inv2
    let tAlpha : QuadNeg7 (ZMod (p ^ 3)) := ⟨15 * inv2 ^ 4, 3 * inv2 ^ 4⟩
    let Ph : QuadNeg7 (ZMod (p ^ 3)) := legEval inv2Q h tAlpha
    phiR3 p r3 hr3 (Ph ^ 2) =
      (evalO7_3 p (by omega) r3 hr3 (wconj x y)) ^ 2 -
        2 * (p : ZMod (p ^ 3)) ^ 2 *
          ∑ m ∈ Finset.range h,
            (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
              (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹ := by
  classical
  intro h inv2 inv2Q tAlpha Ph
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have hw_ne : O7.toK7 (wbar x y) ≠ 0 := wbar_toK7_ne_zero p x y hxy
  -- Project r3 to ZMod (p^2) so all existing isPInt_* lemmas apply directly!
  set r2 : ZMod (p ^ 2) := ZMod.castHom (pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2)) r3
  have hr2 : r2 ^ 2 = -7 := by rw [← map_pow, hr3, map_neg, map_ofNat]
  have hwbar_mod2 : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (evalO7 p hp2 r2 hr2 (wbar x y)) = 0 := by
    rw [← castP3_evalO7_3_eq_castP2 p hp2 r3 hr3 (wbar x y)]
    exact hwbar_mod
  -- Set up the [wbar]-endomorphism g = P.X = N / D on E!
  set a : ℤ := x + y
  set b : ℤ := 2 * y
  set P := pt a b
  set g := P.X
  set r := P.qX.c0
  set N := r.num
  set D := r.denom
  obtain ⟨hD0, hDg, hN_deg, hD_deg, hNp_sign, hDj⟩ := pt_wbar_poly_structure p hp2 x y hxy
  change D.eval 0 ≠ 0 at hD0
  change (D : PowerSeries K7) * g = (N : PowerSeries K7) at hDg
  change N.natDegree = p at hN_deg
  change D.natDegree ≤ p - 1 at hD_deg
  change N.coeff p = suK7 ^ h * D.coeff 0 ∨ N.coeff p = -(suK7 ^ h * D.coeff 0) at hNp_sign
  change ∀ j ≤ p, D.coeff j = (D.coeff 0 / N.coeff p) * suK7 ^ j * N.coeff (p - j) at hDj
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hpint_g : ∀ n, isPInt x y (PowerSeries.coeff n g) :=
    fun n => isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (P.hX_half n)
  have hpint_LuD : ∀ n, isPInt x y (PowerSeries.coeff n LuDeriv) :=
    fun n => isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7PS_LuDeriv n)
  have hwb_eq : (a : K7) - (b : K7) * piK7 = O7.toK7 (wbar x y) := by
    ext <;> simp [a, b, piK7, O7.toK7, wbar] <;> ring
  have hLu_g : PowerSeries.subst g Lu = PowerSeries.C (O7.toK7 (wbar x y)) * Lu := by
    rw [← hwb_eq]; exact subst_Lu_pt a b
  have hsub_g : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero P.hX0
  -- Substep A: g_k / wbar is isPInt for all k < p!
  have hg_mod_p : ∀ k < p, isPInt x y (PowerSeries.coeff k g / O7.toK7 (wbar x y)) := by
    have hdiff : PowerSeries.subst g LuDeriv * PowerSeries.derivative (R := K7) g =
        PowerSeries.C (O7.toK7 (wbar x y)) * LuDeriv := by
      have hd := congrArg (PowerSeries.derivative (R := K7)) hLu_g
      rw [PowerSeries.derivative_subst hsub_g, derivative_Lu, ps_deriv_mul,
        PowerSeries.derivative_C, zero_mul, zero_add, derivative_Lu] at hd
      exact hd
    have hpint_subst_LuD : ∀ n, isPInt x y (PowerSeries.coeff n (PowerSeries.subst g LuDeriv)) := by
      intro n
      rw [PowerSeries.coeff_subst' hsub_g]
      have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d LuDeriv • PowerSeries.coeff n (g ^ d) =
          ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d LuDeriv * PowerSeries.coeff n (g ^ d) := by
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
        · refine Finset.sum_congr rfl fun d _ => rfl
        · intro d hd
          simp only [Function.mem_support, ne_eq] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          by_contra hge; push Not at hge
          apply hd
          rw [coeff_pow_eq_zero_of_lt P.hX0 d n (by omega), smul_zero]
      rw [hfin]
      exact isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2 _ _ (fun d _ =>
        isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_LuD d)
          (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7PS_pow P.hX_half d n)))
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkp
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, P.hX0, zero_div]
        exact isPInt_zero x y p hxy
      | succ m =>
        rw [← cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_g (m + 1))]
        have hc := congrArg (PowerSeries.coeff m) hdiff
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul] at hc
        have hterm_all : ∀ ab : ℕ × ℕ,
            isPInt x y (PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K7) g)) := fun ab => by
          rw [PowerSeries.coeff_derivative]
          exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_subst_LuD ab.1)
            (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_g (ab.2 + 1))
              (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2
                (isHalfO7_add (isHalfO7_natCast _) isHalfO7_one)))
        have hLHS_pint : isPInt x y (∑ ab ∈ Finset.antidiagonal m,
            PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K7) g)) :=
          isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2 _ _ (fun ab _ => hterm_all ab)
        have hRHS_pint : isPInt x y (O7.toK7 (wbar x y) * PowerSeries.coeff m LuDeriv) :=
          isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (wbar x y)) (hpint_LuD m)
        have htz : toZMod2 p hp2 r2 hr2 x y _ hLHS_pint = toZMod2 p hp2 r2 hr2 x y _ hRHS_pint :=
          toZMod2_congr p hp2 r2 hr2 x y hLHS_pint hRHS_pint hc
        have hRHS_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
            (toZMod2 p hp2 r2 hr2 x y _ hRHS_pint) = 0 := by
          rw [toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (wbar x y)) (hpint_LuD m),
            toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod2, map_mul, hwbar_mod2, zero_mul]
        have hLHS_mod : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
            (toZMod2 p hp2 r2 hr2 x y _ hLHS_pint) = 0 := by
          rw [htz, hRHS_mod]
        rw [toZMod2_sum p hp2 r2 hr2 x y hxy hwbar_mod2 _ _ hterm_all hLHS_pint, map_sum] at hLHS_mod
        rw [Finset.sum_eq_single (0, m)] at hLHS_mod
        · have h0_subst : PowerSeries.coeff 0 (PowerSeries.subst g LuDeriv) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, ps_constantCoeff_subst_zero P.hX0,
              constantCoeff_LuDeriv]
          have hterm_eq : PowerSeries.coeff 0 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff m (PowerSeries.derivative (R := K7) g) =
              PowerSeries.coeff (m + 1) g * O7.toK7 ((m + 1 : ℕ) : O7) := by
            rw [h0_subst, one_mul, PowerSeries.coeff_derivative, map_natCast, Nat.cast_add, Nat.cast_one]
          have hterm_pint : isPInt x y (PowerSeries.coeff (m + 1) g * O7.toK7 ((m + 1 : ℕ) : O7)) :=
            isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_g (m + 1)) (isPInt_of_O7 x y p hxy _)
          have hcast_term : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
              (toZMod2 p hp2 r2 hr2 x y (PowerSeries.coeff (m + 1) g * O7.toK7 ((m + 1 : ℕ) : O7))
                hterm_pint) = 0 := by
            have htz0 := toZMod2_congr p hp2 r2 hr2 x y hterm_pint (hterm_all (0, m)) hterm_eq.symm
            rw [htz0]; exact hLHS_mod
          rw [toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_g (m + 1)) (isPInt_of_O7 x y p hxy _),
            toZMod2_of_O7 p hp2 r2 hr2 x y hxy hwbar_mod2, map_natCast, map_mul, map_natCast] at hcast_term
          have hm1_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
            intro h0
            exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hkp ((ZMod.natCast_eq_zero_iff (m + 1) p).mp h0)
          exact (mul_eq_zero.mp hcast_term).resolve_right hm1_ne
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          have hab2_lt : ab.2 + 1 < m + 1 := by
            by_contra hge
            apply hne; ext <;> dsimp <;> omega
          have hdiv := ih (ab.2 + 1) hab2_lt (by omega)
          rw [← cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_g (ab.2 + 1))] at hdiv
          have hprod_eq : PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
              PowerSeries.coeff ab.2 (PowerSeries.derivative (R := K7) g) =
              PowerSeries.coeff ab.1 (PowerSeries.subst g LuDeriv) *
                (PowerSeries.coeff (ab.2 + 1) g * O7.toK7 ((ab.2 + 1 : ℕ) : O7)) := by
            rw [PowerSeries.coeff_derivative, map_natCast, Nat.cast_add, Nat.cast_one]
          have hp1 := hpint_subst_LuD ab.1
          have hp2' := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_g (ab.2 + 1))
            (isPInt_of_O7 x y p hxy ((ab.2 + 1 : ℕ) : O7))
          have hp12 := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hp1 hp2'
          have htz_eq := toZMod2_congr p hp2 r2 hr2 x y (hterm_all ab) hp12 hprod_eq
          rw [htz_eq, toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hp1 hp2',
            toZMod2_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hpint_g (ab.2 + 1)) (isPInt_of_O7 x y p hxy _),
            map_mul, map_mul, hdiv, zero_mul, mul_zero]
        · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr (zero_add m))
  -- Substep B: Primitive scaling to normalized (N2, D2) with D2_0 = 1, N2_p = ± suK7^h!
  let coeffPair : Fin (2 * (p + 1)) → K7 := fun i =>
    if hlt : i.val < p + 1 then N.coeff i.val else D.coeff (i.val - (p + 1))
  let nzIdx : Finset (Fin (2 * (p + 1))) :=
    Finset.univ.filter (fun i => coeffPair i ≠ 0)
  have hmem_nz : ∀ i ∈ nzIdx, coeffPair i ≠ 0 := by
    intro i hi; simp [nzIdx] at hi; exact hi
  have hnz_nonempty : nzIdx.Nonempty := ⟨⟨p + 1, by omega⟩, by simp [nzIdx, coeffPair, hD0_c]⟩
  let valOf : (i : Fin (2 * (p + 1))) → coeffPair i ≠ 0 → ℤ := fun i hi =>
    (K7_factor_wbar p x y hxy (coeffPair i) hi).choose
  let valSet : Finset ℤ := nzIdx.attach.image (fun i => valOf i.1 (hmem_nz i.1 i.2))
  have hval_nonempty : valSet.Nonempty := hnz_nonempty.attach.image _
  let e : ℤ := valSet.min' hval_nonempty
  set N1 : Polynomial K7 := C (O7.toK7 (wbar x y) ^ (-e)) * N
  set D1 : Polynomial K7 := C (O7.toK7 (wbar x y) ^ (-e)) * D
  have hN1_pint : ∀ k, isPInt x y (N1.coeff k) := by
    intro k
    rw [Polynomial.coeff_C_mul]
    by_cases hkp : k < p + 1
    · by_cases h0 : N.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero x y p hxy
      · let idx : Fin (2 * (p + 1)) := ⟨k, by omega⟩
        have hcp : coeffPair idx = N.coeff k := by dsimp only [coeffPair, idx]; rw [dif_pos hkp]
        have hmem : idx ∈ nzIdx := by
          simp only [nzIdx, Finset.mem_filter, Finset.mem_univ, true_and, hcp]; exact h0
        have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
        have he_le : e ≤ valOf idx hhi :=
          Finset.min'_le valSet _ (Finset.mem_image.mpr ⟨⟨idx, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        obtain ⟨a0, b0, _, hb0, hfac⟩ := (K7_factor_wbar p x y hxy (coeffPair idx) hhi).choose_spec
        have hdiff : 0 ≤ valOf idx hhi - e := by omega
        lift (valOf idx hhi - e) to ℕ using hdiff with m hm
        have hmul_eq : O7.toK7 (wbar x y) ^ (-e) * N.coeff k =
            O7.toK7 (wbar x y ^ m * a0) / O7.toK7 b0 := by
          rw [← hcp, hfac, ← mul_assoc, ← zpow_add₀ hw_ne]
          have hexp : -e + valOf idx hhi = (m : ℤ) := by omega
          rw [hexp, zpow_natCast, map_mul, map_pow, mul_div_assoc']
        exact ⟨wbar x y ^ m * a0, b0, hb0, hmul_eq⟩
    · have h0 : N.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero]; exact isPInt_zero x y p hxy
  have hD1_pint : ∀ k, isPInt x y (D1.coeff k) := by
    intro k
    rw [Polynomial.coeff_C_mul]
    by_cases hkp : k < p + 1
    · by_cases h0 : D.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero x y p hxy
      · let idx : Fin (2 * (p + 1)) := ⟨p + 1 + k, by omega⟩
        have hcp : coeffPair idx = D.coeff k := by
          dsimp only [coeffPair, idx]; rw [dif_neg (by omega), Nat.add_sub_cancel_left]
        have hmem : idx ∈ nzIdx := by
          simp only [nzIdx, Finset.mem_filter, Finset.mem_univ, true_and, hcp]; exact h0
        have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
        have he_le : e ≤ valOf idx hhi :=
          Finset.min'_le valSet _ (Finset.mem_image.mpr ⟨⟨idx, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        obtain ⟨a0, b0, _, hb0, hfac⟩ := (K7_factor_wbar p x y hxy (coeffPair idx) hhi).choose_spec
        have hdiff : 0 ≤ valOf idx hhi - e := by omega
        lift (valOf idx hhi - e) to ℕ using hdiff with m hm
        have hmul_eq : O7.toK7 (wbar x y) ^ (-e) * D.coeff k =
            O7.toK7 (wbar x y ^ m * a0) / O7.toK7 b0 := by
          rw [← hcp, hfac, ← mul_assoc, ← zpow_add₀ hw_ne]
          have hexp : -e + valOf idx hhi = (m : ℤ) := by omega
          rw [hexp, zpow_natCast, map_mul, map_pow, mul_div_assoc']
        exact ⟨wbar x y ^ m * a0, b0, hb0, hmul_eq⟩
    · have h0 : D.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero]; exact isPInt_zero x y p hxy
  have hprim : (∃ k ≤ p, ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (N1.coeff k) (hN1_pint k)) ≠ 0) ∨
    (∃ k ≤ p, ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (D1.coeff k) (hD1_pint k)) ≠ 0) := by
    have he_mem : e ∈ valSet := Finset.min'_mem valSet hval_nonempty
    obtain ⟨⟨idx, hmem⟩, _, hveq⟩ := Finset.mem_image.mp he_mem
    have hhi : coeffPair idx ≠ 0 := hmem_nz idx hmem
    obtain ⟨a0, b0, ha0, hb0, hfac⟩ := (K7_factor_wbar p x y hxy (coeffPair idx) hhi).choose_spec
    have heq_unit : O7.toK7 (wbar x y) ^ (-e) * coeffPair idx = O7.toK7 a0 / O7.toK7 b0 := by
      rw [hfac, ← mul_assoc, ← zpow_add₀ hw_ne]
      have h0 : -e + valOf idx hhi = 0 := by change valOf idx hhi = e at hveq; omega
      rw [h0, zpow_zero, one_mul]
    have hcast_ne : ∀ (hpi : isPInt x y (O7.toK7 (wbar x y) ^ (-e) * coeffPair idx)),
        ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
          (toZMod2 p hp2 r2 hr2 x y _ hpi) ≠ 0 := by
      intro hpi h0
      rw [toZMod2_eq_of_eq p hp2 r2 hr2 x y hxy hwbar_mod2 hpi a0 b0 hb0 heq_unit, map_mul] at h0
      have hu_b0 : IsUnit (evalO7 p hp2 r2 hr2 b0) :=
        (isUnit_zmod_sq_iff p _).mpr
          (mt (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod2 b0).mp hb0)
      have hbi : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
          ((evalO7 p hp2 r2 hr2 b0)⁻¹) ≠ 0 := by
        intro hb0i
        have h1 := congrArg (ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p))
          (ZMod.mul_inv_of_unit _ hu_b0)
        rw [map_mul, hb0i, mul_zero, map_one] at h1
        exact zero_ne_one h1
      have ha0_mod := (mul_eq_zero.mp h0).resolve_right hbi
      exact ha0 ((evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod2 a0).mp ha0_mod)
    by_cases hlt : idx.val < p + 1
    · left
      refine ⟨idx.val, by omega, ?_⟩
      have hcp : coeffPair idx = N.coeff idx.val := by dsimp only [coeffPair]; rw [dif_pos hlt]
      have h1 : N1.coeff idx.val = O7.toK7 (wbar x y) ^ (-e) * coeffPair idx := by
        rw [hcp, Polynomial.coeff_C_mul]
      have hpi' : isPInt x y (O7.toK7 (wbar x y) ^ (-e) * coeffPair idx) := h1 ▸ hN1_pint idx.val
      rw [toZMod2_congr p hp2 r2 hr2 x y (hN1_pint idx.val) hpi' h1]
      exact hcast_ne hpi'
    · right
      refine ⟨idx.val - (p + 1), by omega, ?_⟩
      have hcp : coeffPair idx = D.coeff (idx.val - (p + 1)) := by
        dsimp only [coeffPair]; rw [dif_neg hlt]
      have h1 : D1.coeff (idx.val - (p + 1)) = O7.toK7 (wbar x y) ^ (-e) * coeffPair idx := by
        rw [hcp, Polynomial.coeff_C_mul]
      have hpi' : isPInt x y (O7.toK7 (wbar x y) ^ (-e) * coeffPair idx) :=
        h1 ▸ hD1_pint (idx.val - (p + 1))
      rw [toZMod2_congr p hp2 r2 hr2 x y (hD1_pint (idx.val - (p + 1))) hpi' h1]
      exact hcast_ne hpi'
  have hD1g : (D1 : PowerSeries K7) * g = (N1 : PowerSeries K7) := by
    simp only [D1, N1, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hDg]
  have hN1_lt_mod : ∀ k < p, ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (N1.coeff k) (hN1_pint k)) = 0 := by
    intro k hkp
    rw [cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hN1_pint k)]
    have hc := congrArg (PowerSeries.coeff k) hD1g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc
    rw [← hc, Finset.sum_div]
    apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2
    intro ab hab
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [Polynomial.coeff_coe, mul_div_assoc]
    exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hD1_pint ab.1) (hg_mod_p ab.2 (by omega))
  have hD1_gt_mod : ∀ j, 1 ≤ j → j ≤ p →
      ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (toZMod2 p hp2 r2 hr2 x y (D1.coeff j) (hD1_pint j)) = 0 := by
    intro j hj1 hjp
    rw [cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hD1_pint j)]
    have h1 := hDj j hjp
    have hratio : D.coeff 0 / N.coeff p = suK7 ^ (-(h : ℤ)) ∨
        D.coeff 0 / N.coeff p = -(suK7 ^ (-(h : ℤ))) := by
      rcases hNp_sign with hpos | hneg
      · left; rw [hpos, zpow_neg, zpow_natCast]; field_simp [hD0_c, pow_ne_zero h suK7_ne_zero]
      · right; rw [hneg, zpow_neg, zpow_natCast, div_neg]; congr 1
        field_simp [hD0_c, pow_ne_zero h suK7_ne_zero]
    have hN1_div : isPInt x y (N1.coeff (p - j) / O7.toK7 (wbar x y)) :=
      (cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hN1_pint (p - j))).mp
        (hN1_lt_mod (p - j) (by omega))
    rcases hratio with hr | hr
    · have hD1j : D1.coeff j / O7.toK7 (wbar x y) =
          suK7 ^ ((j : ℤ) - (h : ℤ)) * (N1.coeff (p - j) / O7.toK7 (wbar x y)) := by
        simp only [D1, N1, Polynomial.coeff_C_mul, h1, hr, zpow_neg, zpow_sub₀ suK7_ne_zero,
          zpow_natCast, div_eq_mul_inv]; ring
      rw [hD1j]
      exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
        (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod2 _) hN1_div
    · have hD1j : D1.coeff j / O7.toK7 (wbar x y) =
          -(suK7 ^ ((j : ℤ) - (h : ℤ)) * (N1.coeff (p - j) / O7.toK7 (wbar x y))) := by
        simp only [D1, N1, Polynomial.coeff_C_mul, h1, hr, zpow_neg, zpow_sub₀ suK7_ne_zero,
          zpow_natCast, div_eq_mul_inv]; ring
      rw [hD1j]
      exact isPInt_neg (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
        (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod2 _) hN1_div)
  have hD1_0_unit : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
      (toZMod2 p hp2 r2 hr2 x y (D1.coeff 0) (hD1_pint 0)) ≠ 0 := by
    intro hD1_0_zero
    have hD1_0_div : isPInt x y (D1.coeff 0 / O7.toK7 (wbar x y)) :=
      (cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hD1_pint 0)).mp hD1_0_zero
    have hN1_p_zero : ZMod.castHom (dvd_pow_self p (show 2 ≠ 0 by decide)) (ZMod p)
        (toZMod2 p hp2 r2 hr2 x y (N1.coeff p) (hN1_pint p)) = 0 := by
      rw [cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hN1_pint p)]
      rcases hNp_sign with hpos | hneg
      · have heq : N1.coeff p / O7.toK7 (wbar x y) =
            suK7 ^ (h : ℤ) * (D1.coeff 0 / O7.toK7 (wbar x y)) := by
          simp only [N1, D1, Polynomial.coeff_C_mul, hpos, zpow_natCast]; ring
        rw [heq]
        exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
          (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod2 h) hD1_0_div
      · have heq : N1.coeff p / O7.toK7 (wbar x y) =
            -(suK7 ^ (h : ℤ) * (D1.coeff 0 / O7.toK7 (wbar x y))) := by
          simp only [N1, D1, Polynomial.coeff_C_mul, hneg, zpow_natCast]; ring
        rw [heq]
        exact isPInt_neg (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
          (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod2 h) hD1_0_div)
    rcases hprim with ⟨k, hkp, hne⟩ | ⟨k, hkp, hne⟩
    · by_cases hkeq : k = p
      · subst hkeq; exact hne hN1_p_zero
      · exact hne (hN1_lt_mod k (by omega))
    · by_cases hk0 : k = 0
      · subst hk0; exact hne hD1_0_zero
      · exact hne (hD1_gt_mod k (by omega) hkp)
  set N2 : Polynomial K7 := C (D1.coeff 0)⁻¹ * N1
  set D2 : Polynomial K7 := C (D1.coeff 0)⁻¹ * D1
  have hD1_0_ne : D1.coeff 0 ≠ 0 := by
    simp only [D1, Polynomial.coeff_C_mul]
    exact mul_ne_zero (zpow_ne_zero (-e) hw_ne) hD0_c
  have hD2_0 : D2.coeff 0 = 1 := by
    simp only [D2, Polynomial.coeff_C_mul, inv_mul_cancel₀ hD1_0_ne]
  have hD2_div_wbar : ∀ i, 1 ≤ i → isPInt x y (D2.coeff i / O7.toK7 (wbar x y)) := by
    intro i hi1
    by_cases hip : i ≤ p
    · have hD1i_div : isPInt x y (D1.coeff i / O7.toK7 (wbar x y)) :=
        (cast_toZMod2_eq_zero_iff p hp2 r2 hr2 x y hxy hwbar_mod2 (hD1_pint i)).mp
          (hD1_gt_mod i hi1 hip)
      have heq : D2.coeff i / O7.toK7 (wbar x y) = (D1.coeff i / O7.toK7 (wbar x y)) / D1.coeff 0 := by
        simp only [D2, Polynomial.coeff_C_mul]; ring
      rw [heq]
      exact isPInt_div_of_cast_ne_zero p hp2 r2 hr2 x y hxy hwbar_mod2 hD1i_div (hD1_pint 0) hD1_0_unit
    · have h0 : D.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hD20 : D2.coeff i = 0 := by simp only [D2, D1, Polynomial.coeff_C_mul, h0, mul_zero]
      rw [hD20, zero_div]; exact isPInt_zero x y p hxy
  have hN2_p : N2.coeff p = suK7 ^ h ∨ N2.coeff p = -(suK7 ^ h) := by
    have hwD : O7.toK7 (wbar x y) ^ (-e) * D.coeff 0 ≠ 0 :=
      mul_ne_zero (zpow_ne_zero (-e) hw_ne) hD0_c
    simp only [N2, N1, D1, Polynomial.coeff_C_mul]
    rcases hNp_sign with hpos | hneg
    · left
      rw [hpos]
      calc (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
            (O7.toK7 (wbar x y) ^ (-e) * (suK7 ^ h * D.coeff 0))
          = ((O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
              (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)) * suK7 ^ h := by ring
        _ = suK7 ^ h := by rw [inv_mul_cancel₀ hwD, one_mul]
    · right
      rw [hneg]
      calc (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
            (O7.toK7 (wbar x y) ^ (-e) * -(suK7 ^ h * D.coeff 0))
          = -(((O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)⁻¹ *
              (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)) * suK7 ^ h) := by ring
        _ = -(suK7 ^ h) := by rw [inv_mul_cancel₀ hwD, one_mul]
  have hN2p_ne : N2.coeff p ≠ 0 := by
    rcases hN2_p with hpos | hneg
    · rw [hpos]; exact pow_ne_zero h suK7_ne_zero
    · rw [hneg]; exact neg_ne_zero.mpr (pow_ne_zero h suK7_ne_zero)
  have hD2g : (D2 : PowerSeries K7) * g = (N2 : PowerSeries K7) := by
    simp only [D2, N2, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hD1g]
  have hD2_j : ∀ j ≤ p, D2.coeff j = (N2.coeff p)⁻¹ * suK7 ^ j * N2.coeff (p - j) := by
    intro j hjp
    have hNp_ne : N.coeff p ≠ 0 := by
      rcases hNp_sign with hpos | hneg
      · rw [hpos]; exact mul_ne_zero (pow_ne_zero h suK7_ne_zero) hD0_c
      · rw [hneg]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero h suK7_ne_zero) hD0_c)
    have hD2_0_eq : (D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0) = 1 := by
      rw [← hD2_0]
      change (D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0) =
        (C (D1.coeff 0)⁻¹ * (C (O7.toK7 (wbar x y) ^ (-e)) * D)).coeff 0
      simp only [Polynomial.coeff_C_mul]
    have hD2j_eq : D2.coeff j = (D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * D.coeff j) := by
      change (C (D1.coeff 0)⁻¹ * (C (O7.toK7 (wbar x y) ^ (-e)) * D)).coeff j = _
      simp only [Polynomial.coeff_C_mul]
    have hN2j_eq : N2.coeff (p - j) = (D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff (p - j)) := by
      change (C (D1.coeff 0)⁻¹ * (C (O7.toK7 (wbar x y) ^ (-e)) * N)).coeff (p - j) = _
      simp only [Polynomial.coeff_C_mul]
    have hN2p_eq : N2.coeff p = (D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p) := by
      change (C (D1.coeff 0)⁻¹ * (C (O7.toK7 (wbar x y) ^ (-e)) * N)).coeff p = _
      simp only [Polynomial.coeff_C_mul]
    rw [hD2j_eq, hN2j_eq, hN2p_eq, hDj j hjp]
    apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hD1_0_ne) (mul_ne_zero (zpow_ne_zero (-e) hw_ne) hNp_ne))
    have hcancel : ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p)) *
        ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p))⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero hD1_0_ne) (mul_ne_zero (zpow_ne_zero (-e) hw_ne) hNp_ne))
    calc (D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p) *
          ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) *
            (D.coeff 0 / N.coeff p * suK7 ^ j * N.coeff (p - j))))
        = ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * D.coeff 0)) *
          (N.coeff p * (N.coeff p)⁻¹) *
          (suK7 ^ j * ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff (p - j)))) := by
            rw [div_eq_mul_inv]; ring
      _ = 1 * 1 * (suK7 ^ j * ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff (p - j)))) := by
            rw [hD2_0_eq, mul_inv_cancel₀ hNp_ne]
      _ = ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p) *
            ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p))⁻¹) *
          (suK7 ^ j * ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff (p - j)))) := by
            rw [hcancel, one_mul]
      _ = (D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p) *
          (((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff p))⁻¹ * suK7 ^ j *
            ((D1.coeff 0)⁻¹ * (O7.toK7 (wbar x y) ^ (-e) * N.coeff (p - j)))) := by ring
  -- Substep C: Power-series divisibility helper for g^k!
  have hpow_div_wbar : ∀ k ≥ 1, ∀ m < p, isPInt x y (PowerSeries.coeff m (g ^ k) / O7.toK7 (wbar x y)) := by
    intro k hk m hm
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
      apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2
      intro ab hab
      have hsum := Finset.mem_antidiagonal.mp hab
      rw [mul_div_right_comm]
      exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
        (hg_mod_p ab.1 (by omega))
        (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7PS_pow P.hX_half k ab.2))
  have hpow_div_wbar_sq : ∀ d ≥ 2, ∀ m ≤ p,
      isPInt x y (PowerSeries.coeff m (g ^ d) / O7.toK7 (wbar x y) ^ 2) := by
    intro d hd m hm
    cases d with
    | zero => omega
    | succ d =>
      rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
      apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2
      intro ab hab
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : ab.1 = 0
      · rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, P.hX0, zero_mul, zero_div]
        exact isPInt_zero x y p hxy
      · by_cases hb0 : ab.2 = 0
        · rw [hb0, coeff_pow_eq_zero_of_lt P.hX0 d 0 (by omega), mul_zero, zero_div]
          exact isPInt_zero x y p hxy
        · have hsplit : (PowerSeries.coeff ab.1 g * PowerSeries.coeff ab.2 (g ^ d)) /
              O7.toK7 (wbar x y) ^ 2 =
              (PowerSeries.coeff ab.1 g / O7.toK7 (wbar x y)) *
              (PowerSeries.coeff ab.2 (g ^ d) / O7.toK7 (wbar x y)) := by
            rw [sq, mul_div_mul_comm]
          rw [hsplit]
          exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
            (hg_mod_p ab.1 (by omega)) (hpow_div_wbar d (by omega) ab.2 (by omega))
  have hpow_div_wbar_cube : ∀ d ≥ 3,
      isPInt x y (PowerSeries.coeff p (g ^ d) / O7.toK7 (wbar x y) ^ 3) := by
    intro d hd
    cases d with
    | zero => omega
    | succ d =>
      rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_div]
      apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2
      intro ab hab
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : ab.1 = 0
      · rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff, P.hX0, zero_mul, zero_div]
        exact isPInt_zero x y p hxy
      · by_cases hb0 : ab.2 = 0
        · rw [hb0, coeff_pow_eq_zero_of_lt P.hX0 d 0 (by omega), mul_zero, zero_div]
          exact isPInt_zero x y p hxy
        · have hsplit : (PowerSeries.coeff ab.1 g * PowerSeries.coeff ab.2 (g ^ d)) /
              O7.toK7 (wbar x y) ^ 3 =
              (PowerSeries.coeff ab.1 g / O7.toK7 (wbar x y)) *
              (PowerSeries.coeff ab.2 (g ^ d) / O7.toK7 (wbar x y) ^ 2) := by
            rw [show O7.toK7 (wbar x y) ^ 3 = O7.toK7 (wbar x y) * O7.toK7 (wbar x y) ^ 2 by ring,
              mul_div_mul_comm]
          rw [hsplit]
          exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
            (hg_mod_p ab.1 (by omega)) (hpow_div_wbar_sq d (by omega) ab.2 (by omega))
  have hLu_pint_lt : ∀ d < p, isPInt x y (PowerSeries.coeff d Lu) := by
    intro d hdp
    simp only [Lu, PowerSeries.coeff_mk]
    split_ifs with hodd_d
    · have hd0 : 0 < d := by omega
      have hndvd : ¬ wbar x y ∣ (d : O7) := by
        intro hdvd
        have h0 := (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod2 _).mpr hdvd
        rw [map_natCast, map_natCast] at h0
        exact Nat.not_dvd_of_pos_of_lt hd0 hdp ((ZMod.natCast_eq_zero_iff d p).mp h0)
      have hinv : isPInt x y (((d : K7))⁻¹) := ⟨1, (d : O7), hndvd, by simp [one_div]⟩
      rw [div_eq_mul_inv]
      exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
        (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_Acoeff _)) hinv
    · exact isPInt_zero x y p hxy
  -- Substep D: Step 2a & 2b — for 1 ≤ k < p, N2_k - g_k ∈ p^2 and g_k - wbar * Lu_k ∈ p^2!
  have hN2_sub_g_sq : ∀ k < p,
      isPInt x y ((N2.coeff k - PowerSeries.coeff k g) / O7.toK7 (wbar x y) ^ 2) := by
    intro k hkp
    have hc := congrArg (PowerSeries.coeff k) hD2g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc
    rw [← hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (D2 : PowerSeries K7) * PowerSeries.coeff j g),
      Finset.sum_range_succ']
    simp only [Nat.sub_zero, Polynomial.coeff_coe, hD2_0, one_mul, add_sub_cancel_right, Finset.sum_div]
    apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hsplit : (D2.coeff (i + 1) * PowerSeries.coeff (k - (i + 1)) g) / O7.toK7 (wbar x y) ^ 2 =
        (D2.coeff (i + 1) / O7.toK7 (wbar x y)) *
        (PowerSeries.coeff (k - (i + 1)) g / O7.toK7 (wbar x y)) := by
      rw [sq, mul_div_mul_comm]
    rw [hsplit]
    exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
      (hD2_div_wbar (i + 1) (by omega)) (hg_mod_p (k - (i + 1)) (by omega))
  have hg_sub_wbar_Lu_sq : ∀ k < p,
      isPInt x y ((PowerSeries.coeff k g - O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) /
        O7.toK7 (wbar x y) ^ 2) := by
    intro k hkp
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, P.hX0]
      simp [Lu, isPInt_zero x y p hxy]
    | succ k' =>
      have hc := congrArg (PowerSeries.coeff (k' + 1)) hLu_g
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub_g] at hc
      have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff (k' + 1) (g ^ d) =
          ∑ d ∈ Finset.range (k' + 2), PowerSeries.coeff d Lu * PowerSeries.coeff (k' + 1) (g ^ d) := by
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k' + 2))]
        · refine Finset.sum_congr rfl fun d _ => rfl
        · intro d hd
          simp only [Function.mem_support, ne_eq] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          by_contra hge; push Not at hge
          apply hd
          rw [coeff_pow_eq_zero_of_lt P.hX0 d (k' + 1) (by omega), smul_zero]
      rw [hfin] at hc
      have h1mem : 1 ∈ Finset.range (k' + 2) := Finset.mem_range.mpr (by omega)
      have hterm1 : PowerSeries.coeff 1 Lu * PowerSeries.coeff (k' + 1) (g ^ 1) =
          PowerSeries.coeff (k' + 1) g := by simp [Lu, Acoeff_zero]
      have hsub_eq : PowerSeries.coeff (k' + 1) g - O7.toK7 (wbar x y) * PowerSeries.coeff (k' + 1) Lu =
          -(∑ d ∈ (Finset.range (k' + 2)).erase 1,
            PowerSeries.coeff d Lu * PowerSeries.coeff (k' + 1) (g ^ d)) := by
        have hsp := Finset.add_sum_erase (Finset.range (k' + 2))
          (fun d => PowerSeries.coeff d Lu * PowerSeries.coeff (k' + 1) (g ^ d)) h1mem
        rw [hterm1] at hsp
        linear_combination hsp + hc
      rw [hsub_eq, neg_div, Finset.sum_div]
      apply isPInt_neg
      apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2
      intro d hd
      have hd_mem := Finset.mem_of_mem_erase hd
      have hd_ne1 := Finset.ne_of_mem_erase hd
      have hd_le : d ≤ k' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_mem)
      cases d with
      | zero => simp [Lu, isPInt_zero x y p hxy]
      | succ d' =>
        have hd_ge2 : 2 ≤ d' + 1 := by omega
        rw [mul_div_assoc]
        exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
          (hLu_pint_lt (d' + 1) (by omega))
          (hpow_div_wbar_sq (d' + 1) hd_ge2 (k' + 1) (by omega))
  -- Substep E: Step 2c — read [X^p] of D2 * g = N2 modulo wbar^3!
  have hsuh_pint : isPInt x y (suK7 ^ h) :=
    isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_pow isHalfO7_suK7 h)
  have hN2p_pint : isPInt x y (N2.coeff p) := by
    rcases hN2_p with hpos | hneg
    · rw [hpos]; exact hsuh_pint
    · rw [hneg]; exact isPInt_neg hsuh_pint
  have hN2p_inv_pint : isPInt x y (N2.coeff p)⁻¹ := by
    rcases hN2_p with hpos | hneg
    · rw [hpos, ← zpow_natCast, ← zpow_neg]
      exact isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod2 (-(h : ℤ))
    · rw [hneg, inv_neg, ← zpow_natCast, ← zpow_neg]
      exact isPInt_neg (isPInt_suK7_zpow p hp2 r2 hr2 x y hxy hwbar_mod2 (-(h : ℤ)))
  have hterm_Lu_pint : ∀ k, k < p →
      isPInt x y ((N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2) := by
    intro k hkp
    exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
      (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hN2p_inv_pint
        (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_pow isHalfO7_suK7 (p - k))))
      (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2
        (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (wbar x y))
          (hLu_pint_lt k hkp)) 2)
  have hsum_Lu_pint : isPInt x y (∑ k ∈ Finset.range p,
      (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2) :=
    isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2 _ _ (fun k hk => hterm_Lu_pint k (Finset.mem_range.mp hk))
  have hgp_mod3_raw :
      toZMod3 p hp2 r3 hr3 x y (PowerSeries.coeff p g) (hpint_g p) =
        toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint -
          toZMod3 p hp2 r3 hr3 x y
            (∑ k ∈ Finset.range p,
              (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2)
            hsum_Lu_pint := by
    have hc := congrArg (PowerSeries.coeff p) hD2g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc
    -- Rewrite [X^p](D2*g) = coeff p g + ∑ k ∈ range p, D2.coeff (p - k) * coeff k g
    have hanti : ∑ ab ∈ Finset.antidiagonal p,
        PowerSeries.coeff ab.1 (D2 : PowerSeries K7) * PowerSeries.coeff ab.2 g =
        PowerSeries.coeff p g + ∑ k ∈ Finset.range p, D2.coeff (p - k) * PowerSeries.coeff k g := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hswap : ∑ i ∈ Finset.range (p + 1),
          PowerSeries.coeff i (D2 : PowerSeries K7) * PowerSeries.coeff (p - i) g =
          ∑ k ∈ Finset.range (p + 1), D2.coeff (p - k) * PowerSeries.coeff k g := by
        refine Finset.sum_nbij' (fun i => p - i) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro i hi; simp only [Finset.mem_range] at hi; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro i hi
          have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Polynomial.coeff_coe, Nat.sub_sub_self hip]
      rw [hswap, Finset.sum_range_succ, Nat.sub_self, hD2_0, one_mul, add_comm]
    rw [hanti] at hc
    have hdiff_eq :
        N2.coeff p -
          (∑ k ∈ Finset.range p,
            (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2) -
          PowerSeries.coeff p g =
        ∑ k ∈ Finset.range p,
          (N2.coeff p)⁻¹ * suK7 ^ (p - k) *
            ((N2.coeff k - PowerSeries.coeff k g) * PowerSeries.coeff k g +
              (PowerSeries.coeff k g - O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) *
                (PowerSeries.coeff k g + O7.toK7 (wbar x y) * PowerSeries.coeff k Lu)) := by
      have hN2_sub : N2.coeff p - PowerSeries.coeff p g =
          ∑ k ∈ Finset.range p, D2.coeff (p - k) * PowerSeries.coeff k g := by
        linear_combination -hc
      have hrew : N2.coeff p -
          (∑ k ∈ Finset.range p,
            (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2) -
          PowerSeries.coeff p g =
          (N2.coeff p - PowerSeries.coeff p g) -
            ∑ k ∈ Finset.range p,
              (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2 := by
        ring
      rw [hrew, hN2_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkp : k < p := Finset.mem_range.mp hk
      rw [hD2_j (p - k) (by omega), Nat.sub_sub_self (by omega)]
      ring
    have hdiff_div_cube :
        isPInt x y ((N2.coeff p -
          (∑ k ∈ Finset.range p,
            (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2) -
          PowerSeries.coeff p g) / O7.toK7 (wbar x y) ^ 3) := by
      rw [hdiff_eq, Finset.sum_div]
      apply isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2
      intro k hk
      have hkp : k < p := Finset.mem_range.mp hk
      have hfac_pint : isPInt x y ((N2.coeff p)⁻¹ * suK7 ^ (p - k)) :=
        isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hN2p_inv_pint
          (isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_pow isHalfO7_suK7 (p - k)))
      have ht1 : isPInt x y (((N2.coeff k - PowerSeries.coeff k g) * PowerSeries.coeff k g) /
          O7.toK7 (wbar x y) ^ 3) := by
        have hsp : ((N2.coeff k - PowerSeries.coeff k g) * PowerSeries.coeff k g) /
            O7.toK7 (wbar x y) ^ 3 =
            ((N2.coeff k - PowerSeries.coeff k g) / O7.toK7 (wbar x y) ^ 2) *
            (PowerSeries.coeff k g / O7.toK7 (wbar x y)) := by
          rw [show O7.toK7 (wbar x y) ^ 3 = O7.toK7 (wbar x y) ^ 2 * O7.toK7 (wbar x y) by ring,
            mul_div_mul_comm]
        rw [hsp]
        exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hN2_sub_g_sq k hkp) (hg_mod_p k hkp)
      have ht2 : isPInt x y (((PowerSeries.coeff k g - O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) *
          (PowerSeries.coeff k g + O7.toK7 (wbar x y) * PowerSeries.coeff k Lu)) /
          O7.toK7 (wbar x y) ^ 3) := by
        have hsp : ((PowerSeries.coeff k g - O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) *
            (PowerSeries.coeff k g + O7.toK7 (wbar x y) * PowerSeries.coeff k Lu)) /
            O7.toK7 (wbar x y) ^ 3 =
            ((PowerSeries.coeff k g - O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) /
              O7.toK7 (wbar x y) ^ 2) *
            (PowerSeries.coeff k g / O7.toK7 (wbar x y) + PowerSeries.coeff k Lu) := by
          rw [show O7.toK7 (wbar x y) ^ 3 = O7.toK7 (wbar x y) ^ 2 * O7.toK7 (wbar x y) by ring,
            mul_div_mul_comm, add_div, mul_div_cancel_left₀ _ hw_ne]
        rw [hsp]
        exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (hg_sub_wbar_Lu_sq k hkp)
          (isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod2 (hg_mod_p k hkp) (hLu_pint_lt k hkp))
      rw [mul_div_assoc, add_div]
      exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hfac_pint
        (isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod2 ht1 ht2)
    have hsub1_pint := isPInt_sub p hp2 r2 hr2 x y hxy hwbar_mod2 hN2p_pint hsum_Lu_pint
    have hsub2_pint := isPInt_sub p hp2 r2 hr2 x y hxy hwbar_mod2 hsub1_pint (hpint_g p)
    have hzero := toZMod3_eq_zero_of_isPInt_div_wbar_cube p hp2 r3 hr3 x y hxy hwbar_mod
      hsub2_pint hdiff_div_cube
    rw [toZMod3_sub p hp2 r3 hr3 x y hxy hwbar_mod hsub1_pint (hpint_g p),
      toZMod3_sub p hp2 r3 hr3 x y hxy hwbar_mod hN2p_pint hsum_Lu_pint] at hzero
    exact (sub_eq_zero.mp hzero).symm
  -- Substep F: Step 2d — read [X^p] of wconj * subst g Lu = p * Lu modulo wbar^3!
  have hAh_pint : isPInt x y (Acoeff h) :=
    isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_Acoeff h)
  have hgp_wconj_mod3 :
      evalO7_3 p hp2 r3 hr3 (wconj x y) *
          toZMod3 p hp2 r3 hr3 x y (PowerSeries.coeff p g) (hpint_g p) =
        toZMod3 p hp2 r3 hr3 x y (Acoeff h) hAh_pint := by
    have hmul_wconj : PowerSeries.C (O7.toK7 (wconj x y)) * PowerSeries.subst g Lu =
        PowerSeries.C (p : K7) * Lu := by
      rw [hLu_g, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (wconj x y),
        wbar_mul_wconj p x y hxy, map_natCast]
    have hcp := congrArg (PowerSeries.coeff p) hmul_wconj
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub_g] at hcp
    have hRHS_p : (p : K7) * PowerSeries.coeff p Lu = Acoeff h := by
      simp only [Lu, PowerSeries.coeff_mk, if_pos hodd_p]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [hRHS_p] at hcp
    have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff p (g ^ d) =
        ∑ d ∈ Finset.range (p + 1), PowerSeries.coeff d Lu * PowerSeries.coeff p (g ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (p + 1))]
      · refine Finset.sum_congr rfl fun d _ => rfl
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        apply hd
        rw [coeff_pow_eq_zero_of_lt P.hX0 d p (by omega), smul_zero]
    rw [hfin, Finset.mul_sum] at hcp
    have hg1 : PowerSeries.coeff 1 g = O7.toK7 (wbar x y) := by
      have hc1' := congrArg (PowerSeries.coeff 1) hLu_g
      rw [PowerSeries.coeff_subst' hsub_g, PowerSeries.coeff_C_mul] at hc1'
      have hLu1 : PowerSeries.coeff 1 Lu = 1 := by simp [Lu, Acoeff_zero]
      have hfin1 : ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff 1 (g ^ d) =
          PowerSeries.coeff 1 g := by
        rw [finsum_eq_single _ 1]
        · simp [hLu1]
        · intro d hd
          cases d with
          | zero => simp [Lu]
          | succ d => rw [coeff_pow_eq_zero_of_lt P.hX0 (d + 1) 1 (by omega), smul_zero]
      rw [hfin1, hLu1, mul_one] at hc1'
      exact hc1'
    have hmid_div_cube : ∀ d ∈ Finset.range (p + 1), d ≠ 1 →
        isPInt x y ((O7.toK7 (wconj x y) * (PowerSeries.coeff d Lu * PowerSeries.coeff p (g ^ d))) /
          O7.toK7 (wbar x y) ^ 3) := by
      intro d hd hd1
      have hdp : d ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      cases d with
      | zero => simp [Lu, isPInt_zero x y p hxy]
      | succ d =>
        by_cases hdeq : d + 1 = p
        · rw [hdeq, coeff_pow_diag P.hX0 p, hg1]
          simp only [Lu, PowerSeries.coeff_mk, if_pos hodd_p]
          have hp_ne : (p : K7) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hwc_wb : O7.toK7 (wconj x y) * O7.toK7 (wbar x y) = (p : K7) := by
            rw [← map_mul, mul_comm, wbar_mul_wconj p x y hxy, map_natCast]
          have hsimp : (O7.toK7 (wconj x y) * (Acoeff h / (p : K7) * O7.toK7 (wbar x y) ^ p)) /
              O7.toK7 (wbar x y) ^ 3 = Acoeff h * O7.toK7 (wbar x y) ^ (p - 4) := by
            have hp4_eq : p = 1 + 3 + (p - 4) := by omega
            have hpow_p : O7.toK7 (wbar x y) ^ p =
                O7.toK7 (wbar x y) * O7.toK7 (wbar x y) ^ 3 * O7.toK7 (wbar x y) ^ (p - 4) := by
              conv_lhs => rw [hp4_eq, pow_add, pow_add, pow_one]
            rw [hpow_p]
            have h1 : O7.toK7 (wconj x y) * (Acoeff h / (p : K7) *
                (O7.toK7 (wbar x y) * O7.toK7 (wbar x y) ^ 3 * O7.toK7 (wbar x y) ^ (p - 4))) =
                (O7.toK7 (wconj x y) * O7.toK7 (wbar x y)) / (p : K7) *
                  (Acoeff h * O7.toK7 (wbar x y) ^ (p - 4)) * O7.toK7 (wbar x y) ^ 3 := by ring
            rw [h1, hwc_wb, div_self hp_ne, one_mul, mul_div_cancel_right₀ _ (pow_ne_zero 3 hw_ne)]
          rw [hsimp]
          exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hAh_pint
            (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (wbar x y)) (p - 4))
        · by_cases hodd_d : (d + 1) % 2 = 1
          · have hd_ge3 : 3 ≤ d + 1 := by omega
            have hrearr : (O7.toK7 (wconj x y) * (PowerSeries.coeff (d + 1) Lu * PowerSeries.coeff p (g ^ (d + 1)))) /
                O7.toK7 (wbar x y) ^ 3 =
                (O7.toK7 (wconj x y) * PowerSeries.coeff (d + 1) Lu) *
                  (PowerSeries.coeff p (g ^ (d + 1)) / O7.toK7 (wbar x y) ^ 3) := by ring
            rw [hrearr]
            exact isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2
              (isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (wconj x y))
                (hLu_pint_lt (d + 1) (by omega)))
              (hpow_div_wbar_cube (d + 1) hd_ge3)
          · have hLu0 : PowerSeries.coeff (d + 1) Lu = 0 := by
              simp [Lu, hodd_d]
            rw [hLu0, zero_mul, mul_zero, zero_div]
            exact isPInt_zero x y p hxy
    have hwc_gp_pint : isPInt x y (O7.toK7 (wconj x y) * PowerSeries.coeff p g) :=
      isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (wconj x y)) (hpint_g p)
    have hdiff_cube : isPInt x y ((Acoeff h - O7.toK7 (wconj x y) * PowerSeries.coeff p g) /
        O7.toK7 (wbar x y) ^ 3) := by
      have h1mem : 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have hterm1 : O7.toK7 (wconj x y) * (PowerSeries.coeff 1 Lu * PowerSeries.coeff p (g ^ 1)) =
          O7.toK7 (wconj x y) * PowerSeries.coeff p g := by simp [Lu, Acoeff_zero]
      have hsub_eq : Acoeff h - O7.toK7 (wconj x y) * PowerSeries.coeff p g =
          ∑ d ∈ (Finset.range (p + 1)).erase 1,
            O7.toK7 (wconj x y) * (PowerSeries.coeff d Lu * PowerSeries.coeff p (g ^ d)) := by
        rw [← hcp, ← Finset.add_sum_erase _ _ h1mem, hterm1, add_sub_cancel_left]
      rw [hsub_eq, Finset.sum_div]
      exact isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2 _ _ (fun d hd =>
        hmid_div_cube d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd))
    have hzero := toZMod3_eq_zero_of_isPInt_div_wbar_cube p hp2 r3 hr3 x y hxy hwbar_mod
      (isPInt_sub p hp2 r2 hr2 x y hxy hwbar_mod2 hAh_pint hwc_gp_pint) hdiff_cube
    rw [toZMod3_sub p hp2 r3 hr3 x y hxy hwbar_mod hAh_pint hwc_gp_pint,
      toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wconj x y)) (hpint_g p),
      toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod] at hzero
    exact (sub_eq_zero.mp hzero).symm
  -- Substep G: Transport Acoeff m (for all m ≤ h) and the inner sum to ZMod (p^3)!
  have h2_inv2 : (2 : ZMod (p ^ 3)) * inv2 = 1 := two_mul_inv_zmod3 p hp hp2
  have htA_pint : isPInt x y tAlphaK7 :=
    isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 isHalfO7_tAlphaK7
  have htA_zmod : toZMod3 p hp2 r3 hr3 x y tAlphaK7 htA_pint = phiR3 p r3 hr3 tAlpha := by
    have ht_eq : tAlphaK7 = O7.toK7 ⟨6, 3⟩ / O7.toK7 ((2 : O7) ^ 3) := by
      rw [eq_div_iff (by
        intro h0
        rw [map_pow, map_ofNat] at h0
        exact pow_ne_zero 3 two_ne_zero_K7 h0)]
      rw [map_pow, map_ofNat]
      have h8 : (2 : K7) ^ 3 = ⟨8, 0⟩ := by
        ext
        · simp [pow_succ]; norm_num
        · simp [pow_succ]
      rw [h8]
      ext <;> simp [tAlphaK7, O7.toK7] <;> norm_num
    have h23_not_dvd : ¬ wbar x y ∣ (2 : O7) ^ 3 := by
      have h2_nd : ¬ wbar x y ∣ (2 : O7) := by
        rintro ⟨c, hc⟩
        have hn := congrArg O7.norm hc
        rw [O7.norm_mul, wbar_norm p x y hxy] at hn
        have h2n : (2 : O7).norm = 4 := by
          have : (2 : O7) = ⟨2, 0⟩ := by
            rw [show (2 : O7) = (1 : O7) + 1 by norm_num]; ext <;> simp
          rw [this]; simp [O7.norm, O7.normZ]
        rw [h2n] at hn
        have hp2d : p ∣ 2 := (hp.dvd_mul.mp ⟨c.norm, by omega⟩).elim id id
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2d)
      intro hd
      have : wbar x y ∣ (2 : O7) * ((2 : O7) * (2 : O7)) := by
        rw [show (2 : O7) ^ 3 = (2 : O7) * ((2 : O7) * (2 : O7)) by ring] at hd
        exact hd
      exact (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod2 this).elim h2_nd
        (fun h => (wbar_dvd_mul p hp2 r2 hr2 x y hxy hwbar_mod2 h).elim h2_nd h2_nd)
    rw [toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod htA_pint ⟨6, 3⟩ ((2 : O7) ^ 3) h23_not_dvd ht_eq]
    have h2u : IsUnit ((2 : ZMod (p ^ 3)) ^ 3) :=
      (isUnit_iff_exists_inv.mpr ⟨inv2, h2_inv2⟩).pow 3
    have hinv8 : ((2 : ZMod (p ^ 3)) ^ 3)⁻¹ = inv2 ^ 3 := by
      have hmul : (2 : ZMod (p ^ 3)) ^ 3 * inv2 ^ 3 = 1 := by rw [← mul_pow, h2_inv2, one_pow]
      calc ((2 : ZMod (p ^ 3)) ^ 3)⁻¹
          = inv2 ^ 3 * ((2 : ZMod (p ^ 3)) ^ 3 * ((2 : ZMod (p ^ 3)) ^ 3)⁻¹) := by
              rw [← mul_assoc, mul_comm (inv2 ^ 3), hmul, one_mul]
        _ = inv2 ^ 3 := by rw [ZMod.mul_inv_of_unit _ h2u, mul_one]
    simp only [map_pow, map_ofNat, evalO7_3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Int.cast_ofNat, hinv8, phiR3, tAlpha]
    have : (2 : ZMod (p ^ 3))⁻¹ = inv2 := rfl
    rw [this]
    calc (6 + 3 * ((1 + r3) * inv2)) * inv2 ^ 3
        = (6 * (2 * inv2) + 3 * (1 + r3) * inv2) * inv2 ^ 3 := by rw [h2_inv2, mul_one]; ring
      _ = 15 * inv2 ^ 4 + 3 * inv2 ^ 4 * r3 := by ring
  have heval_poly3 : ∀ (Q : Polynomial ℤ),
      ∃ hQ : isPInt x y (Q.eval₂ (Int.castRingHom K7) tAlphaK7),
        toZMod3 p hp2 r3 hr3 x y (Q.eval₂ (Int.castRingHom K7) tAlphaK7) hQ =
          Q.eval₂ (Int.castRingHom (ZMod (p ^ 3))) (phiR3 p r3 hr3 tAlpha) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add Q1 Q2 ih1 ih2 =>
      obtain ⟨h1, he1⟩ := ih1
      obtain ⟨h2, he2⟩ := ih2
      refine ⟨by rw [Polynomial.eval₂_add]; exact isPInt_add p hp2 r2 hr2 x y hxy hwbar_mod2 h1 h2, ?_⟩
      simp only [Polynomial.eval₂_add]
      rw [toZMod3_add p hp2 r3 hr3 x y hxy hwbar_mod h1 h2, he1, he2]
    | monomial k c =>
      have hm_pint : isPInt x y (O7.toK7 (c : O7) * tAlphaK7 ^ k) :=
        isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (c : O7))
          (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 htA_pint k)
      have heval_eq : (Polynomial.monomial k c).eval₂ (Int.castRingHom K7) tAlphaK7 =
          O7.toK7 (c : O7) * tAlphaK7 ^ k := by simp [Polynomial.eval₂_monomial, map_intCast]
      have hm_pint' : isPInt x y ((Polynomial.monomial k c).eval₂ (Int.castRingHom K7) tAlphaK7) :=
        heval_eq.symm ▸ hm_pint
      refine ⟨hm_pint', ?_⟩
      rw [toZMod3_congr p hp2 r3 hr3 x y hm_pint' hm_pint heval_eq,
        toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (c : O7))
          (isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 htA_pint k),
        toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod, map_intCast,
        toZMod3_pow p hp2 r3 hr3 x y hxy hwbar_mod htA_pint k, htA_zmod]
      simp [Polynomial.eval₂_monomial]
  have hAcoeff_zmod3 : ∀ m : ℕ,
      let hAm := isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_Acoeff m)
      let hsum_su := isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_pow isHalfO7_suK7 m)
      toZMod3 p hp2 r3 hr3 x y (Acoeff m) hAm =
        (-1 : ZMod (p ^ 3)) ^ m * toZMod3 p hp2 r3 hr3 x y (suK7 ^ m) hsum_su *
          legEval inv2 m (phiR3 p r3 hr3 tAlpha) := by
    intro m hAm hsum_su
    obtain ⟨hzK_pint, hzK_mod⟩ := heval_poly3 (intLegendre m)
    have h2_pint : isPInt x y ((2 : K7) ^ m) :=
      isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_pow (isHalfO7_natCast 2) m)
    have hneg1_pint : isPInt x y ((-1 : K7) ^ m) :=
      isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_neg (isPInt_one x y p hxy)) m
    have hL_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 h2_pint hAm
    have hR1_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hneg1_pint hsum_su
    have hR_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hR1_pint hzK_pint
    have heq := toZMod3_congr p hp2 r3 hr3 x y hL_pint hR_pint (Acoeff_eq_suK7_mul_leg m)
    rw [toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod h2_pint hAm,
      toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hR1_pint hzK_pint,
      toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hneg1_pint hsum_su, hzK_mod] at heq
    have h2_val : toZMod3 p hp2 r3 hr3 x y ((2 : K7) ^ m) h2_pint = (2 : ZMod (p ^ 3)) ^ m := by
      have h2o : (2 : K7) ^ m = O7.toK7 ((2 : O7) ^ m) := by rw [map_pow, map_ofNat]
      rw [toZMod3_congr p hp2 r3 hr3 x y h2_pint (isPInt_of_O7 x y p hxy ((2 : O7) ^ m)) h2o,
        toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod, map_pow, map_ofNat]
    have hneg1_val : toZMod3 p hp2 r3 hr3 x y ((-1 : K7) ^ m) hneg1_pint = (-1 : ZMod (p ^ 3)) ^ m := by
      have h1o : (-1 : K7) ^ m = O7.toK7 ((-1 : O7) ^ m) := by rw [map_pow, map_neg, map_one]
      rw [toZMod3_congr p hp2 r3 hr3 x y hneg1_pint (isPInt_of_O7 x y p hxy ((-1 : O7) ^ m)) h1o,
        toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod, map_pow, map_neg, map_one]
    rw [h2_val, hneg1_val] at heq
    have h2m_inv : inv2 ^ m * (2 : ZMod (p ^ 3)) ^ m = 1 := by
      rw [← mul_pow, mul_comm, h2_inv2, one_pow]
    unfold legEval
    calc toZMod3 p hp2 r3 hr3 x y (Acoeff m) hAm
        = inv2 ^ m * ((2 : ZMod (p ^ 3)) ^ m * toZMod3 p hp2 r3 hr3 x y (Acoeff m) hAm) := by
            rw [← mul_assoc, h2m_inv, one_mul]
      _ = inv2 ^ m * ((-1 : ZMod (p ^ 3)) ^ m * toZMod3 p hp2 r3 hr3 x y (suK7 ^ m) hsum_su *
            (intLegendre m).eval₂ (Int.castRingHom (ZMod (p ^ 3))) (phiR3 p r3 hr3 tAlpha)) := by
            rw [heq]
      _ = (-1 : ZMod (p ^ 3)) ^ m * toZMod3 p hp2 r3 hr3 x y (suK7 ^ m) hsum_su *
            (inv2 ^ m * (intLegendre m).eval₂ (Int.castRingHom (ZMod (p ^ 3))) (phiR3 p r3 hr3 tAlpha)) := by
            ring
  -- Unit cancellation for suK7^h in ZMod (p^3)!
  set S : ZMod (p ^ 3) := toZMod3 p hp2 r3 hr3 x y (suK7 ^ h) hsuh_pint
  set Si : ZMod (p ^ 3) := (evalO7_3 p hp2 r3 hr3 (piBarO7 ^ 2)) ^ h
  have hSSi : S * Si = 1 := by
    have hpi_pint : isPInt x y (O7.toK7 (piBarO7 ^ 2) ^ h) :=
      isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (piBarO7 ^ 2)) h
    have hmul_one : suK7 ^ h * O7.toK7 (piBarO7 ^ 2) ^ h = O7.toK7 1 := by
      rw [← mul_pow, suK7_mul_piBar_sq, one_pow, map_one]
    have hm_pint := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hsuh_pint hpi_pint
    have h1 : toZMod3 p hp2 r3 hr3 x y _ hm_pint = 1 := by
      rw [toZMod3_congr p hp2 r3 hr3 x y hm_pint (isPInt_of_O7 x y p hxy 1) hmul_one,
        toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod, map_one]
    rw [toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hsuh_pint hpi_pint,
      toZMod3_pow p hp2 r3 hr3 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (piBarO7 ^ 2)) h,
      toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod] at h1
    exact h1
  -- Evaluate the Lu sum in hgp_mod3_raw in terms of Sigma!
  set Sigma : ZMod (p ^ 3) :=
    ∑ m ∈ Finset.range h,
      (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
        (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹
  have hsum_Lu_val :
      toZMod3 p hp2 r3 hr3 x y
        (∑ k ∈ Finset.range p,
          (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2)
        hsum_Lu_pint =
      toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint *
        ((evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 2 * Sigma) := by
    have hfn : ∀ k, isPInt x y (if hkp : k < p then
        (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2
        else 0) := fun k => by
      split_ifs with hkp
      · exact hterm_Lu_pint k hkp
      · exact isPInt_zero x y p hxy
    have hsum_eq' : (∑ k ∈ Finset.range p,
        (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2) =
        ∑ k ∈ Finset.range p, if hkp : k < p then
          (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2
          else 0 :=
      Finset.sum_congr rfl fun k hk => by rw [dif_pos (Finset.mem_range.mp hk)]
    have hsum_pint' := isPInt_sum p hp2 r2 hr2 x y hxy hwbar_mod2 (Finset.range p) _ (fun k _ => hfn k)
    rw [toZMod3_congr p hp2 r3 hr3 x y hsum_Lu_pint hsum_pint' hsum_eq',
      toZMod3_sum p hp2 r3 hr3 x y hxy hwbar_mod _ _ hfn hsum_pint']
    -- Keep only odd k = 2 * m + 1 (m ∈ range h)!
    have hodd_sum : ∑ k ∈ Finset.range p,
        toZMod3 p hp2 r3 hr3 x y (if hkp : k < p then
          (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2
          else 0) (hfn k) =
        ∑ m ∈ Finset.range h,
          toZMod3 p hp2 r3 hr3 x y (if hkp : 2 * m + 1 < p then
            (N2.coeff p)⁻¹ * suK7 ^ (p - (2 * m + 1)) *
              (O7.toK7 (wbar x y) * PowerSeries.coeff (2 * m + 1) Lu) ^ 2
            else 0) (hfn (2 * m + 1)) := by
      have hsub : (Finset.range h).image (fun m => 2 * m + 1) ⊆ Finset.range p := by
        intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have := Finset.mem_range.mp hm
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun m1 _ m2 _ heq => by omega)]
      · intro k hk hknot
        have hkp : k < p := Finset.mem_range.mp hk
        have heven : k % 2 ≠ 1 := by
          intro hodd_k
          apply hknot
          exact Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
        have hLu0 : PowerSeries.coeff k Lu = 0 := by simp [Lu, heven]
        have hz0 : (if hkp' : k < p then
            (N2.coeff p)⁻¹ * suK7 ^ (p - k) * (O7.toK7 (wbar x y) * PowerSeries.coeff k Lu) ^ 2
            else 0) = O7.toK7 0 := by
          rw [dif_pos hkp, hLu0, mul_zero, zero_pow (by decide), mul_zero, map_zero]
        rw [toZMod3_congr p hp2 r3 hr3 x y (hfn k) (isPInt_of_O7 x y p hxy 0) hz0,
          toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod, map_zero]
    rw [hodd_sum]
    dsimp only [Sigma]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmh : m < h := Finset.mem_range.mp hm
    rw [toZMod3_congr p hp2 r3 hr3 x y (hfn (2 * m + 1)) (hterm_Lu_pint (2 * m + 1) (by omega))
      (dif_pos (by omega))]
    have hodd_m : (2 * m + 1) % 2 = 1 := by omega
    have hdiv_m : (2 * m + 1) / 2 = m := by omega
    have hLu_m : PowerSeries.coeff (2 * m + 1) Lu = Acoeff m / ((2 * m + 1 : ℕ) : K7) := by
      simp [Lu, hodd_m, hdiv_m]
    -- Rewrite (N2.coeff p)⁻¹ * suK7^(2h - 2m) * (wbar * Acoeff m / (2m+1))^2!
    have hN2p_sq : (N2.coeff p)⁻¹ * suK7 ^ (2 * h) = N2.coeff p := by
      rcases hN2_p with hpos | hneg
      · rw [hpos, show 2 * h = h + h by omega, pow_add, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero h suK7_ne_zero), one_mul]
      · rw [hneg, inv_neg, show 2 * h = h + h by omega, pow_add, neg_mul, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero h suK7_ne_zero), one_mul]
    have hsu_m_pint : isPInt x y (suK7 ^ m) :=
      isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_pow isHalfO7_suK7 m)
    have hsu_sub_pint : isPInt x y (suK7 ^ (p - (2 * m + 1))) :=
      isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_pow isHalfO7_suK7 (p - (2 * m + 1)))
    have hAm_pint : isPInt x y (Acoeff m) :=
      isHalfO7_to_isPInt p hp2 r2 hr2 x y hxy hwbar_mod2 (isHalfO7_Acoeff m)
    have hndvd_m : ¬ wbar x y ∣ ((2 * m + 1 : ℕ) : O7) := by
      intro hdvd
      have h0 := (evalO7_cast_eq_zero_iff_wbar_dvd p hp2 r2 hr2 x y hxy hwbar_mod2 _).mpr hdvd
      rw [map_natCast, map_natCast] at h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    have hinv_m_pint : isPInt x y ((((2 * m + 1 : ℕ) : K7))⁻¹) :=
      ⟨1, ((2 * m + 1 : ℕ) : O7), hndvd_m, by rw [map_one, map_natCast, one_div]⟩
    have hinv_m_val : toZMod3 p hp2 r3 hr3 x y ((((2 * m + 1 : ℕ) : K7))⁻¹) hinv_m_pint =
        (((2 * m + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ := by
      rw [toZMod3_eq_of_eq p hp2 r3 hr3 x y hxy hwbar_mod hinv_m_pint 1 ((2 * m + 1 : ℕ) : O7) hndvd_m
        (by rw [map_one, map_natCast, one_div]), map_one, map_natCast, one_mul]
    -- Now expand in ZMod (p^3)!
    have hexpr : (N2.coeff p)⁻¹ * suK7 ^ (p - (2 * m + 1)) *
          (O7.toK7 (wbar x y) * PowerSeries.coeff (2 * m + 1) Lu) ^ 2 =
        ((N2.coeff p)⁻¹ * suK7 ^ (p - (2 * m + 1))) *
          ((O7.toK7 (wbar x y)) ^ 2 * ((Acoeff m) ^ 2 * ((((2 * m + 1 : ℕ) : K7))⁻¹) ^ 2)) := by
      rw [hLu_m, div_eq_mul_inv]; ring
    have hpA := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hN2p_inv_pint hsu_sub_pint
    have hpB1 := isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 (isPInt_of_O7 x y p hxy (wbar x y)) 2
    have hpB2 := isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 hAm_pint 2
    have hpB3 := isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 hinv_m_pint 2
    have hpB23 := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hpB2 hpB3
    have hpB := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hpB1 hpB23
    have hpAB := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hpA hpB
    rw [toZMod3_congr p hp2 r3 hr3 x y _ hpAB hexpr,
      toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hpA hpB hpAB,
      toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hN2p_inv_pint hsu_sub_pint hpA,
      toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hpB1 hpB23 hpB,
      toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hpB2 hpB3 hpB23,
      toZMod3_pow p hp2 r3 hr3 x y hxy hwbar_mod (isPInt_of_O7 x y p hxy (wbar x y)) 2 hpB1,
      toZMod3_of_O7 p hp2 r3 hr3 x y hxy hwbar_mod,
      toZMod3_pow p hp2 r3 hr3 x y hxy hwbar_mod hAm_pint 2 hpB2,
      toZMod3_pow p hp2 r3 hr3 x y hxy hwbar_mod hinv_m_pint 2 hpB3,
      hinv_m_val, hAcoeff_zmod3 m]
    -- Show toZMod3 ((N2.coeff p)⁻¹) * toZMod3 (suK7^(p - (2m+1))) * (toZMod3 (suK7^m))^2 = toZMod3 (N2.coeff p)!
    have hsu_collapse :
        toZMod3 p hp2 r3 hr3 x y (N2.coeff p)⁻¹ hN2p_inv_pint *
          toZMod3 p hp2 r3 hr3 x y (suK7 ^ (p - (2 * m + 1))) hsu_sub_pint *
          (toZMod3 p hp2 r3 hr3 x y (suK7 ^ m) hsu_m_pint) ^ 2 =
        toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint := by
      have hsq_m := isPInt_pow p hp2 r2 hr2 x y hxy hwbar_mod2 hsu_m_pint 2
      have hmul_k := isPInt_mul p hp2 r2 hr2 x y hxy hwbar_mod2 hpA hsq_m
      have heq_k : ((N2.coeff p)⁻¹ * suK7 ^ (p - (2 * m + 1))) * (suK7 ^ m) ^ 2 = N2.coeff p := by
        rw [← pow_mul, mul_assoc, ← pow_add, show p - (2 * m + 1) + m * 2 = 2 * h by omega, hN2p_sq]
      rw [← toZMod3_pow p hp2 r3 hr3 x y hxy hwbar_mod hsu_m_pint 2 hsq_m,
        ← toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hN2p_inv_pint hsu_sub_pint hpA,
        ← toZMod3_mul p hp2 r3 hr3 x y hxy hwbar_mod hpA hsq_m hmul_k]
      exact toZMod3_congr p hp2 r3 hr3 x y hmul_k hN2p_pint heq_k
    have hneg1_sq : ((-1 : ZMod (p ^ 3)) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
    have hinv_sq : ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 =
        ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹ := by
      have hm_ne : ((2 * m + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
      have hu1 : IsUnit ((2 * m + 1 : ℕ) : ZMod (p ^ 3)) := by
        rw [isUnit_zmod_cube_iff, map_natCast]; exact hm_ne
      have hi1 : ((2 * m + 1 : ℕ) : ZMod (p ^ 3)) * (((2 * m + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hu1
      have hi2 : (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
          ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (hu1.pow 2)
      have hmul : (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
          ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, hi1, one_pow]
      calc ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2
          = ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 *
            ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
              ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹) := by rw [hi2, mul_one]
        _ = ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) *
              ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2) *
            ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹ := by ring
        _ = ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹ := by rw [hmul, one_mul]
    rw [hinv_sq]
    calc toZMod3 p hp2 r3 hr3 x y (N2.coeff p)⁻¹ hN2p_inv_pint *
          toZMod3 p hp2 r3 hr3 x y (suK7 ^ (p - (2 * m + 1))) hsu_sub_pint *
          ((evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 2 *
            (((-1 : ZMod (p ^ 3)) ^ m * toZMod3 p hp2 r3 hr3 x y (suK7 ^ m) hsu_m_pint *
              legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
              ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹))
        = (toZMod3 p hp2 r3 hr3 x y (N2.coeff p)⁻¹ hN2p_inv_pint *
            toZMod3 p hp2 r3 hr3 x y (suK7 ^ (p - (2 * m + 1))) hsu_sub_pint *
            (toZMod3 p hp2 r3 hr3 x y (suK7 ^ m) hsu_m_pint) ^ 2) *
          (((-1 : ZMod (p ^ 3)) ^ m) ^ 2 * (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 2 *
            ((legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
              ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹)) := by ring
      _ = toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint *
          ((evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 2 *
            ((legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
              ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2))⁻¹)) := by
            rw [hsu_collapse, hneg1_sq, one_mul]
  -- Substep H: Combine hgp_mod3_raw, hsum_Lu_val, hgp_wconj_mod3, hAcoeff_zmod3 h, square & cancel S!
  have hN2p_sq_val : (toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint) ^ 2 = S ^ 2 := by
    rcases hN2_p with hpos | hneg
    · rw [toZMod3_congr p hp2 r3 hr3 x y hN2p_pint hsuh_pint hpos]
    · rw [toZMod3_congr p hp2 r3 hr3 x y hN2p_pint (isPInt_neg hsuh_pint) hneg,
        toZMod3_neg p hp2 r3 hr3 x y hxy hwbar_mod hsuh_pint, neg_sq]
  have hPh_phi : phiR3 p r3 hr3 Ph = legEval inv2 h (phiR3 p r3 hr3 tAlpha) := by
    dsimp only [Ph, legEval, inv2Q]
    rw [map_mul, map_pow]
    have hphi_toQuad : phiR3 p r3 hr3 (QuadNeg7.toQuad (ZMod (p ^ 3)) inv2) = inv2 := by
      simp [phiR3]
    rw [hphi_toQuad]
    congr 1
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun n => by simp [phiR3]
  have hrel : (-1 : ZMod (p ^ 3)) ^ h * S * phiR3 p r3 hr3 Ph =
      evalO7_3 p hp2 r3 hr3 (wconj x y) *
        (toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint *
          (1 - (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 2 * Sigma)) := by
    rw [hPh_phi, ← hAcoeff_zmod3 h, ← hgp_wconj_mod3, hgp_mod3_raw, hsum_Lu_val]
    ring
  have hwc_wb_3 : evalO7_3 p hp2 r3 hr3 (wconj x y) * evalO7_3 p hp2 r3 hr3 (wbar x y) =
      (p : ZMod (p ^ 3)) := by
    rw [← map_mul, mul_comm, wbar_mul_wconj p x y hxy, map_natCast]
  have hwb4 : (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 4 = 0 := by
    rw [show (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 4 =
        (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 3 * evalO7_3 p hp2 r3 hr3 (wbar x y) by ring,
      evalO7_3_wbar_cube_eq_zero p hp2 r3 hr3 x y hwbar_mod, zero_mul]
  have hneg1_h_sq : ((-1 : ZMod (p ^ 3)) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm h 2, pow_mul]; norm_num
  have hS_sq : S ^ 2 * (phiR3 p r3 hr3 Ph) ^ 2 =
      S ^ 2 * ((evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 - 2 * (p : ZMod (p ^ 3)) ^ 2 * Sigma) := by
    have hsq := congrArg (fun u => u ^ 2) hrel
    calc S ^ 2 * (phiR3 p r3 hr3 Ph) ^ 2
        = ((-1 : ZMod (p ^ 3)) ^ h) ^ 2 * S ^ 2 * (phiR3 p r3 hr3 Ph) ^ 2 := by
            rw [hneg1_h_sq, one_mul]
      _ = ((-1 : ZMod (p ^ 3)) ^ h * S * phiR3 p r3 hr3 Ph) ^ 2 := by ring
      _ = (evalO7_3 p hp2 r3 hr3 (wconj x y) *
            (toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint *
              (1 - (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 2 * Sigma))) ^ 2 := hsq
      _ = (toZMod3 p hp2 r3 hr3 x y (N2.coeff p) hN2p_pint) ^ 2 *
          ((evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 -
            2 * (evalO7_3 p hp2 r3 hr3 (wconj x y) * evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 2 * Sigma +
            (evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 * (evalO7_3 p hp2 r3 hr3 (wbar x y)) ^ 4 * Sigma ^ 2) := by
            ring
      _ = S ^ 2 * ((evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 - 2 * (p : ZMod (p ^ 3)) ^ 2 * Sigma) := by
            rw [hN2p_sq_val, hwc_wb_3, hwb4]; ring
  rw [map_pow]
  calc (phiR3 p r3 hr3 Ph) ^ 2
      = (S * Si) ^ 2 * (phiR3 p r3 hr3 Ph) ^ 2 := by rw [hSSi, one_pow, one_mul]
    _ = Si ^ 2 * (S ^ 2 * (phiR3 p r3 hr3 Ph) ^ 2) := by ring
    _ = Si ^ 2 * (S ^ 2 * ((evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 -
          2 * (p : ZMod (p ^ 3)) ^ 2 * Sigma)) := by rw [hS_sq]
    _ = (S * Si) ^ 2 * ((evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 -
          2 * (p : ZMod (p ^ 3)) ^ 2 * Sigma) := by ring
    _ = (evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 - 2 * (p : ZMod (p ^ 3)) ^ 2 * Sigma := by
          rw [hSSi, one_pow, one_mul]

/-- **Step 4a (Combined symmetric evaluation modulo $p^3$):**
In $\mathbb{Z}/p^3\mathbb{Z}$, multiplying $\phi_{r_3}(P_h^2 + p^2 \cdot \mathrm{Corr})$ by
$4 x^2$ yields $(4x^2)(4x^2 - 2p) - p^2$, independent of the sign of $(y, r_3)$! -/
lemma split_prime_total_sym_mod_p3 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (r3 : ZMod (p ^ 3)) (hr3 : r3 ^ 2 = -7) (x y : ℤ) (hxy : x ^ 2 + 7 * y ^ 2 = (p : ℤ))
    (hwbar_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p (by omega) r3 hr3 (wbar x y)) = 0) :
    let h := p / 2
    let inv2 : ZMod (p ^ 3) := (2 : ZMod (p ^ 3))⁻¹
    let inv2Q : QuadNeg7 (ZMod (p ^ 3)) := QuadNeg7.toQuad (ZMod (p ^ 3)) inv2
    let tAlpha : QuadNeg7 (ZMod (p ^ 3)) := ⟨15 * inv2 ^ 4, 3 * inv2 ^ 4⟩
    let zAlpha : QuadNeg7 (ZMod (p ^ 3)) := inv2Q ^ 6 * (1 - tAlpha ^ 2)
    let Ph : QuadNeg7 (ZMod (p ^ 3)) := legEval inv2Q h tAlpha
    let Corr : QuadNeg7 (ZMod (p ^ 3)) :=
      ∑ k ∈ Finset.range (h + 1),
        QuadNeg7.toQuad (ZMod (p ^ 3)) (((2 * k).choose k : ZMod (p ^ 3)) ^ 3 * H2odd3 p k) *
          zAlpha ^ k
    (4 * (x : ZMod (p ^ 3)) ^ 2) *
        phiR3 p r3 hr3 (Ph ^ 2 + QuadNeg7.toQuad (ZMod (p ^ 3)) ((p : ZMod (p ^ 3)) ^ 2) * Corr) =
      (4 * (x : ZMod (p ^ 3)) ^ 2) * (4 * (x : ZMod (p ^ 3)) ^ 2 - 2 * (p : ZMod (p ^ 3))) -
        (p : ZMod (p ^ 3)) ^ 2 := by
  intro h inv2 inv2Q tAlpha zAlpha Ph Corr
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hPh := split_prime_legendre_sq_mod_p3 p hp5 r3 hr3 x y hxy hwbar_mod
  change phiR3 p r3 hr3 (Ph ^ 2) =
    (evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 -
      2 * (p : ZMod (p ^ 3)) ^ 2 *
        ∑ m ∈ Finset.range h,
          (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
            (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹ at hPh
  set castP := ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
  have h2_3 : (2 : ZMod (p ^ 3)) * inv2 = 1 := two_mul_inv_zmod3 p hp hp2
  have h2ne_p : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have hcast_inv2 : castP inv2 = (2 : ZMod p)⁻¹ := by
    have hmul : (2 : ZMod p) * castP inv2 = 1 := by
      have h1 := congrArg castP h2_3
      rw [map_mul, map_ofNat, map_one] at h1
      exact h1
    exact mul_left_cancel₀ h2ne_p (by rw [hmul, mul_inv_cancel₀ h2ne_p])
  -- Prove p^2 * phiR3 Corr = 2 * p^2 * Sigma via Step 3 + p_sq_mul_eq_of_cast_p3!
  have hcancel_p2 :
      (p : ZMod (p ^ 3)) ^ 2 * phiR3 p r3 hr3 Corr =
        2 * (p : ZMod (p ^ 3)) ^ 2 *
          ∑ m ∈ Finset.range h,
            (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
              (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹ := by
    rw [show 2 * (p : ZMod (p ^ 3)) ^ 2 *
        (∑ m ∈ Finset.range h,
          (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
            (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹) =
        (p : ZMod (p ^ 3)) ^ 2 *
        (2 * ∑ m ∈ Finset.range h,
          (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
            (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹) by ring]
    apply p_sq_mul_eq_of_cast_p3
    have hcast_corr : castP (phiR3 p r3 hr3 Corr) =
        ∑ k ∈ Finset.range (h + 1),
          ((2 * k).choose k : ZMod p) ^ 3 *
            (((2 : ZMod p)⁻¹) ^ 6 * (1 - (castP (phiR3 p r3 hr3 tAlpha)) ^ 2)) ^ k * H2oddP p k := by
      dsimp only [Corr, zAlpha, inv2Q]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hphi_toQuad : ∀ c : ZMod (p ^ 3), phiR3 p r3 hr3 (QuadNeg7.toQuad (ZMod (p ^ 3)) c) = c :=
        fun c => by simp [phiR3]
      have hH : castP (H2odd3 p k) = H2oddP p k := castP3_H2odd3 p hp2 k hkh
      simp only [map_mul, map_pow, map_sub, map_one, hphi_toQuad, map_natCast, hcast_inv2, hH]
      ring
    have hcast_sigma :
        castP (2 * ∑ m ∈ Finset.range h,
            (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) ^ 2 *
              (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹) =
        2 * ∑ m ∈ Finset.range h,
            (legEval ((2 : ZMod p)⁻¹) m (castP (phiR3 p r3 hr3 tAlpha))) ^ 2 *
              (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
      rw [map_mul, map_ofNat, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmh : m < h := Finset.mem_range.mp hm
      have hm_ne : ((2 * m + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
      have hsq_ne : (((2 * m + 1 : ℕ) : ZMod p) ^ 2) ≠ 0 := pow_ne_zero 2 hm_ne
      have hu : IsUnit (((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2) := by
        rw [isUnit_zmod_cube_iff, map_pow, map_natCast]; exact hsq_ne
      have hinv_m : castP ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹) =
          (((2 * m + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
        have hmul : (((2 * m + 1 : ℕ) : ZMod p) ^ 2) *
            castP ((((2 * m + 1 : ℕ) : ZMod (p ^ 3)) ^ 2)⁻¹) = 1 := by
          have h1 := congrArg castP (ZMod.mul_inv_of_unit _ hu)
          rw [map_mul, map_pow, map_natCast, map_one] at h1
          exact h1
        exact mul_left_cancel₀ hsq_ne (by rw [hmul, mul_inv_cancel₀ hsq_ne])
      have hleg_m : castP (legEval inv2 m (phiR3 p r3 hr3 tAlpha)) =
          legEval ((2 : ZMod p)⁻¹) m (castP (phiR3 p r3 hr3 tAlpha)) := by
        unfold legEval
        rw [map_mul, map_pow, hcast_inv2, Polynomial.hom_eval₂]
        congr 2
        exact RingHom.ext fun n => by simp
      rw [map_mul, map_pow, hleg_m, hinv_m]
    rw [hcast_corr, hcast_sigma]
    exact (two_mul_sum_legendre_sq_eq_corr_mod_p p hp5 (castP (phiR3 p r3 hr3 tAlpha))).symm
  -- Therefore phiR3 (Ph^2 + p^2 * Corr) = (evalO7_3 (wconj x y))^2!
  have htotal :
      phiR3 p r3 hr3 (Ph ^ 2 + QuadNeg7.toQuad (ZMod (p ^ 3)) ((p : ZMod (p ^ 3)) ^ 2) * Corr) =
        (evalO7_3 p hp2 r3 hr3 (wconj x y)) ^ 2 := by
    rw [map_add, map_mul]
    have hphi_p2 : phiR3 p r3 hr3 (QuadNeg7.toQuad (ZMod (p ^ 3)) ((p : ZMod (p ^ 3)) ^ 2)) =
        (p : ZMod (p ^ 3)) ^ 2 := by
      change (p : ZMod (p ^ 3)) ^ 2 + 0 * r3 = (p : ZMod (p ^ 3)) ^ 2
      ring
    rw [hphi_p2, hPh, hcancel_p2]
    ring
  rw [htotal]
  -- 4-line pure algebra: (4x^2) * wc^2 = (4x^2) * (4x^2 - 2p) - p^2 in ZMod (p^3)!
  set wb := evalO7_3 p hp2 r3 hr3 (wbar x y)
  set wc := evalO7_3 p hp2 r3 hr3 (wconj x y)
  have hsum_w : wb + wc = 2 * (x : ZMod (p ^ 3)) := by
    dsimp only [wb, wc]
    rw [evalO7_3_wbar, evalO7_3_wconj]; ring
  have hprod_w : wb * wc = (p : ZMod (p ^ 3)) := by
    dsimp only [wb, wc]
    rw [← map_mul, wbar_mul_wconj p x y hxy, map_natCast]
  have hwb3 : wb ^ 3 = 0 := evalO7_3_wbar_cube_eq_zero p hp2 r3 hr3 x y hwbar_mod
  have hwb2_4x2 : wb ^ 2 * (4 * (x : ZMod (p ^ 3)) ^ 2) = (p : ZMod (p ^ 3)) ^ 2 := by
    have h1 : wb * (2 * (x : ZMod (p ^ 3))) = wb ^ 2 + (p : ZMod (p ^ 3)) := by
      rw [← hsum_w, ← hprod_w]; ring
    calc wb ^ 2 * (4 * (x : ZMod (p ^ 3)) ^ 2)
        = (wb * (2 * (x : ZMod (p ^ 3)))) ^ 2 := by ring
      _ = (wb ^ 2 + (p : ZMod (p ^ 3))) ^ 2 := by rw [h1]
      _ = wb * wb ^ 3 + 2 * wc * wb ^ 3 + (p : ZMod (p ^ 3)) ^ 2 := by rw [← hprod_w]; ring
      _ = (p : ZMod (p ^ 3)) ^ 2 := by rw [hwb3]; ring
  have hwc_sq : wc ^ 2 = 4 * (x : ZMod (p ^ 3)) ^ 2 - 2 * (p : ZMod (p ^ 3)) - wb ^ 2 := by
    linear_combination (wb + wc + 2 * (x : ZMod (p ^ 3))) * hsum_w - 2 * hprod_w
  calc 4 * (x : ZMod (p ^ 3)) ^ 2 * wc ^ 2
      = 4 * (x : ZMod (p ^ 3)) ^ 2 * (4 * (x : ZMod (p ^ 3)) ^ 2 - 2 * (p : ZMod (p ^ 3))) -
        wb ^ 2 * (4 * (x : ZMod (p ^ 3)) ^ 2) := by rw [hwc_sq]; ring
    _ = 4 * (x : ZMod (p ^ 3)) ^ 2 * (4 * (x : ZMod (p ^ 3)) ^ 2 - 2 * (p : ZMod (p ^ 3))) -
        (p : ZMod (p ^ 3)) ^ 2 := by rw [hwb2_4x2]

private lemma legendreSym_neg_seven_eq_one_of_mod_seven (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h7 : p % 7 ∈ ({1, 2, 4} : Finset ℕ)) : legendreSym p (-7) = 1 := by
  have hp : p.Prime := Fact.out
  have hp7 : p ≠ 7 := by
    intro h; subst h
    simp at h7
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity' hp2 (by decide : (7 : ℕ) ≠ 2)
  have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · have heven : Even (p / 2) := ⟨p / 4, by omega⟩
      simp [h1, heven.neg_one_pow]
    · have hodd2 : Odd (p / 2) := ⟨p / 4, by omega⟩
      simp [h3, hodd2.neg_one_pow]
  have h7div2 : (7 : ℕ) / 2 = 3 := rfl
  have hpow3 : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = (-1 : ℤ) ^ (p / 2) := by
    rw [h7div2, pow_mul]
    have : ((-1 : ℤ) ^ (p / 2)) ^ 3 = ((-1 : ℤ) ^ (p / 2)) ^ 2 * (-1 : ℤ) ^ (p / 2) := by ring
    rw [this, ← pow_mul, mul_comm (p / 2) 2, pow_mul]
    norm_num
  have hleg7p : legendreSym 7 p = 1 := by
    rw [legendreSym.mod 7 (p : ℤ), ← Int.natCast_emod]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h7
    rcases h7 with h1 | h2 | h4
    · rw [h1, legendreSym.eq_one_iff 7 (by
        intro h0; have hv := congrArg ZMod.val h0
        rw [Int.cast_natCast, ZMod.val_natCast, ZMod.val_zero] at hv; omega)]
      exact ⟨1, by simp⟩
    · rw [h2, legendreSym.eq_one_iff 7 (by
        intro h0; have hv := congrArg ZMod.val h0
        rw [Int.cast_natCast, ZMod.val_natCast, ZMod.val_zero] at hv; omega)]
      refine ⟨3, ?_⟩
      have h70 : (7 : ZMod 7) = 0 := by simpa using ZMod.natCast_self 7
      push_cast; linear_combination -h70
    · rw [h4, legendreSym.eq_one_iff 7 (by
        intro h0; have hv := congrArg ZMod.val h0
        rw [Int.cast_natCast, ZMod.val_natCast, ZMod.val_zero] at hv; omega)]
      exact ⟨2, by push_cast; ring⟩
  rw [hpow3, ← hneg1, hleg7p] at hqr
  calc legendreSym p (-7)
      = legendreSym p (-1 * 7) := by norm_num
    _ = legendreSym p (-1) * legendreSym p 7 := legendreSym.mul p (-1) 7
    _ = 1 := hqr.symm

/-- **Main Theorem (OEIS A190969 `conjecture_2`):**
For every odd prime $p \equiv 1, 2, 4 \pmod 7$,
$$\sum_{k=0}^{p-1} \frac{a(4k) \binom{2k}{k}^3}{(-4096)^k} \equiv 0 \pmod{p^3}.$$ -/
theorem sum_a190969_mod_cube (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h7 : p % 7 ∈ ({1, 2, 4} : Finset ℕ)) :
    sMod p 3 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : p ≠ 7 := by intro h; subst h; simp at h7
  have hp5 : 5 ≤ p := by
    have hge2 := hp.two_le
    have hp3 : p ≠ 3 := by intro h; subst h; simp at h7
    have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have hleg : legendreSym p (-7) = 1 := legendreSym_neg_seven_eq_one_of_mod_seven p hp2 h7
  obtain ⟨x, y0, hxy0⟩ := O7.exists_sq_add_seven_sq_eq_prime p hp2 hp7 hleg
  obtain ⟨r3, hr3⟩ := exists_sqrt_neg_seven_zmod_cube p hp2 hp7 hleg
  -- Choose y = ± y0 so that evalO7_3 r3 (wbar x y) ≡ 0 (mod p)!
  have hchoose : ∃ y : ℤ, x ^ 2 + 7 * y ^ 2 = (p : ℤ) ∧
      ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
        (evalO7_3 p hp2 r3 hr3 (wbar x y)) = 0 := by
    have hprod : evalO7_3 p hp2 r3 hr3 (wbar x y0) * evalO7_3 p hp2 r3 hr3 (wbar x (-y0)) =
        (p : ZMod (p ^ 3)) := by
      have hneg_w : wbar x (-y0) = wconj x y0 := by
        ext
        · simp [wbar, wconj]; ring
        · simp [wbar, wconj]
      rw [hneg_w, ← map_mul, wbar_mul_wconj p x y0 hxy0, map_natCast]
    have hprod_p := congrArg (ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)) hprod
    rw [map_mul, map_natCast, ZMod.natCast_self] at hprod_p
    rcases mul_eq_zero.mp hprod_p with h1 | h2
    · exact ⟨y0, hxy0, h1⟩
    · exact ⟨-y0, by simpa [neg_sq] using hxy0, h2⟩
  obtain ⟨y, hxy, hwbar_mod⟩ := hchoose
  -- Apply split_prime_total_sym_mod_p3 to BOTH (x, y, r3) and (x, -y, -r3)!
  set h := p / 2
  set inv2 : ZMod (p ^ 3) := (2 : ZMod (p ^ 3))⁻¹
  set inv2Q : QuadNeg7 (ZMod (p ^ 3)) := QuadNeg7.toQuad (ZMod (p ^ 3)) inv2
  set tAlpha : QuadNeg7 (ZMod (p ^ 3)) := ⟨15 * inv2 ^ 4, 3 * inv2 ^ 4⟩
  set zAlpha : QuadNeg7 (ZMod (p ^ 3)) := inv2Q ^ 6 * (1 - tAlpha ^ 2)
  set Ph : QuadNeg7 (ZMod (p ^ 3)) := legEval inv2Q h tAlpha
  set Corr : QuadNeg7 (ZMod (p ^ 3)) :=
    ∑ k ∈ Finset.range (h + 1),
      QuadNeg7.toQuad (ZMod (p ^ 3)) (((2 * k).choose k : ZMod (p ^ 3)) ^ 3 * H2odd3 p k) *
        zAlpha ^ k
  set Tot : QuadNeg7 (ZMod (p ^ 3)) :=
    Ph ^ 2 + QuadNeg7.toQuad (ZMod (p ^ 3)) ((p : ZMod (p ^ 3)) ^ 2) * Corr
  have hplus := split_prime_total_sym_mod_p3 p hp5 r3 hr3 x y hxy hwbar_mod
  dsimp only at hplus
  have hnr3 : (-r3) ^ 2 = -7 := by rw [neg_sq, hr3]
  have hxy_neg : x ^ 2 + 7 * (-y) ^ 2 = (p : ℤ) := by simpa [neg_sq] using hxy
  have hwbar_neg_mod : ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
      (evalO7_3 p hp2 (-r3) hnr3 (wbar x (-y))) = 0 := by
    have heq : evalO7_3 p hp2 (-r3) hnr3 (wbar x (-y)) = evalO7_3 p hp2 r3 hr3 (wbar x y) := by
      rw [evalO7_3_wbar, evalO7_3_wbar]; push_cast; ring
    rw [heq]; exact hwbar_mod
  have hminus := split_prime_total_sym_mod_p3 p hp5 (-r3) hnr3 x (-y) hxy_neg hwbar_neg_mod
  dsimp only at hminus
  -- Subtract: (4 * x^2) * (2 * r3) * Tot.im = 0 in ZMod (p^3)!
  have hdiff_zero : (4 * (x : ZMod (p ^ 3)) ^ 2) * (2 * r3) * Tot.im = 0 := by
    have hdiff :
        (4 * (x : ZMod (p ^ 3)) ^ 2) * phiR3 p r3 hr3 Tot -
          (4 * (x : ZMod (p ^ 3)) ^ 2) * phiR3 p (-r3) hnr3 Tot = 0 := by
      rw [hplus, hminus, sub_self]
    simp only [phiR3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hdiff
    linear_combination hdiff
  -- Show 4 * x^2 and 2 * r3 are units in ZMod (p^3)!
  have h2_unit : IsUnit (2 : ZMod (p ^ 3)) :=
    isUnit_iff_exists_inv.mpr ⟨inv2, two_mul_inv_zmod3 p hp hp2⟩
  have hr3_unit : IsUnit r3 := by
    rw [isUnit_zmod_cube_iff p r3]
    intro h0
    have hsq := congrArg (ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)) hr3
    rw [map_pow, h0, zero_pow (show 2 ≠ 0 by decide), map_neg, map_ofNat] at hsq
    have h7z : ((7 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.mp hsq.symm
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
      ((ZMod.natCast_eq_zero_iff 7 p).mp h7z))
  have hx_unit : IsUnit (x : ZMod (p ^ 3)) := by
    rw [isUnit_zmod_cube_iff p (x : ZMod (p ^ 3)), map_intCast]
    intro hx0
    have hpdvd_x : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
    have hpdvd_7y2 : (p : ℤ) ∣ 7 * y ^ 2 := by
      have : 7 * y ^ 2 = (p : ℤ) - x ^ 2 := by linarith
      rw [this]
      exact dvd_sub (dvd_refl _) (dvd_pow hpdvd_x (by decide))
    have hpy : (p : ℤ) ∣ y := by
      have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hprimeZ.dvd_or_dvd hpdvd_7y2 with h7d | hy2d
      · exfalso
        have h7nat : p ∣ 7 := Int.natCast_dvd_natCast.mp (by simpa using h7d)
        exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7nat)
      · exact hprimeZ.dvd_of_dvd_pow hy2d
    obtain ⟨a', ha'⟩ := hpdvd_x
    obtain ⟨b', hb'⟩ := hpy
    have hp2_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      refine ⟨a' ^ 2 + 7 * b' ^ 2, ?_⟩
      calc (p : ℤ) = x ^ 2 + 7 * y ^ 2 := hxy.symm
        _ = (p : ℤ) ^ 2 * (a' ^ 2 + 7 * b' ^ 2) := by rw [ha', hb']; ring
    have hp2_nat : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hp2_dvd)
    have hle := Nat.le_of_dvd hp.pos hp2_nat
    nlinarith [hp.two_le]
  have hcoeff_unit : IsUnit ((4 * (x : ZMod (p ^ 3)) ^ 2) * (2 * r3)) := by
    have h4u : IsUnit (4 : ZMod (p ^ 3)) := by
      have : (4 : ZMod (p ^ 3)) = (2 : ZMod (p ^ 3)) ^ 2 := by norm_num
      rw [this]; exact h2_unit.pow 2
    exact (h4u.mul (hx_unit.pow 2)).mul (h2_unit.mul hr3_unit)
  have hTot_im : Tot.im = 0 := by
    have hmul := hcoeff_unit.mul_left_cancel (hdiff_zero.trans (mul_zero _).symm)
    exact hmul
  have hred := sMod_cube_eq_clausen_plus_corr p hp2
  dsimp only at hred
  rw [hred, hTot_im, mul_zero]

end Oeis190969Conj2
