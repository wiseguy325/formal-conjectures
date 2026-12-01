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

public import Bala79727Conj3.JacobiQuarticBase

/-!
# Height Parallelogram Law and 2-Torsion Involution for Multiplication by $p$ on $E_B$

Proves `rfHeight_nsmulPt_exact` ($H([n](X)^2) = 2 n^2$), 2-torsion involution equivariance
$	au([p](X)) = 1/[p](X)$ for odd $p$, and `pt_p_poly_structure`.
-/

@[expose] public section

namespace Bala79727Conj3

open Polynomial Finset

/-! ### Part 5: Exact Jacobi Height Parallelogram Law `rfHeight (nsmulPt n onePt).sqRat = 2 * n^2` -/

/-- Height of a rational function $f = N/D \in K(X)$ (coprime) is $\max(\deg N, \deg D)$. -/
noncomputable def rfHeight {K : Type*} [Field K] (f : RatFunc K) : ℕ :=
  max f.num.natDegree f.denom.natDegree

lemma rfHeight_add_rfHeight_of_sum_mul {K : Type*} [Field K]
    (s1 s2 : RatFunc K) (D0 S0 P0 : Polynomial K) (hD0 : D0 ≠ 0)
    (hsum : s1 + s2 = algebraMap (Polynomial K) (RatFunc K) S0 /
      algebraMap (Polynomial K) (RatFunc K) D0)
    (hmul : s1 * s2 = algebraMap (Polynomial K) (RatFunc K) P0 /
      algebraMap (Polynomial K) (RatFunc K) D0)
    (hcop : ∀ q : Polynomial K, Irreducible q → q ∣ D0 → q ∣ S0 → q ∣ P0 → False) :
    rfHeight s1 + rfHeight s2 = max (max D0.natDegree S0.natDegree) P0.natDegree := by
  classical
  set n1 := s1.num
  set d1 := s1.denom
  set n2 := s2.num
  set d2 := s2.denom
  have hd1 : d1 ≠ 0 := s1.denom_ne_zero
  have hd2 : d2 ≠ 0 := s2.denom_ne_zero
  have hc1 : IsCoprime n1 d1 := s1.isCoprime_num_denom
  have hc2 : IsCoprime n2 d2 := s2.isCoprime_num_denom
  set E := d1 * d2
  set SE := n1 * d2 + n2 * d1
  set PE := n1 * n2
  have hE : E ≠ 0 := mul_ne_zero hd1 hd2
  have hcopE : ∀ q : Polynomial K, Irreducible q → q ∣ E → q ∣ SE → q ∣ PE → False := by
    intro q hq hqE hqSE hqPE
    have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
    have hq_both : q ∣ d1 ∧ q ∣ d2 := by
      rcases hqp.dvd_or_dvd hqE with h1 | h2
      · refine ⟨h1, ?_⟩
        have hq_nd : q ∣ n1 * d2 := by
          have : n1 * d2 = SE - n2 * d1 := by simp [SE]
          rw [this]; exact dvd_sub hqSE (dvd_mul_of_dvd_right h1 n2)
        rcases hqp.dvd_or_dvd hq_nd with hqn1 | hqd2
        · exact absurd (hc1.isUnit_of_dvd' hqn1 h1) hq.not_isUnit
        · exact hqd2
      · refine ⟨?_, h2⟩
        have hq_nd : q ∣ n2 * d1 := by
          have : n2 * d1 = SE - n1 * d2 := by simp [SE]
          rw [this]; exact dvd_sub hqSE (dvd_mul_of_dvd_right h2 n1)
        rcases hqp.dvd_or_dvd hq_nd with hqn2 | hqd1
        · exact absurd (hc2.isUnit_of_dvd' hqn2 h2) hq.not_isUnit
        · exact hqd1
    rcases hqp.dvd_or_dvd hqPE with hqn1 | hqn2
    · exact absurd (hc1.isUnit_of_dvd' hqn1 hq_both.1) hq.not_isUnit
    · exact absurd (hc2.isUnit_of_dvd' hqn2 hq_both.2) hq.not_isUnit
  have halg_inj : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    RatFunc.algebraMap_injective K
  have hE_alg : algebraMap (Polynomial K) (RatFunc K) E ≠ 0 := fun h0 =>
    hE (halg_inj (h0.trans (map_zero _).symm))
  have hD0_alg : algebraMap (Polynomial K) (RatFunc K) D0 ≠ 0 := fun h0 =>
    hD0 (halg_inj (h0.trans (map_zero _).symm))
  have hd1_alg : algebraMap (Polynomial K) (RatFunc K) d1 ≠ 0 := fun h0 =>
    hd1 (halg_inj (h0.trans (map_zero _).symm))
  have hd2_alg : algebraMap (Polynomial K) (RatFunc K) d2 ≠ 0 := fun h0 =>
    hd2 (halg_inj (h0.trans (map_zero _).symm))
  have hsum_poly : SE * D0 = S0 * E := by
    apply halg_inj
    have hs1 : s1 = algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1 :=
      (RatFunc.num_div_denom s1).symm
    have hs2 : s2 = algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2 :=
      (RatFunc.num_div_denom s2).symm
    rw [hs1, hs2] at hsum
    have hSE : algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1 +
        algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2 =
        algebraMap (Polynomial K) (RatFunc K) SE / algebraMap (Polynomial K) (RatFunc K) E := by
      simp only [SE, E, map_add, map_mul]; field_simp [hd1_alg, hd2_alg]
    rw [hSE, div_eq_div_iff hE_alg hD0_alg] at hsum
    simpa only [map_mul] using hsum
  have hmul_poly : PE * D0 = P0 * E := by
    apply halg_inj
    have hs1 : s1 = algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1 :=
      (RatFunc.num_div_denom s1).symm
    have hs2 : s2 = algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2 :=
      (RatFunc.num_div_denom s2).symm
    rw [hs1, hs2] at hmul
    have hPE : (algebraMap (Polynomial K) (RatFunc K) n1 / algebraMap (Polynomial K) (RatFunc K) d1) *
        (algebraMap (Polynomial K) (RatFunc K) n2 / algebraMap (Polynomial K) (RatFunc K) d2) =
        algebraMap (Polynomial K) (RatFunc K) PE / algebraMap (Polynomial K) (RatFunc K) E := by
      simp only [PE, E, map_mul]; field_simp [hd1_alg, hd2_alg]
    rw [hPE, div_eq_div_iff hE_alg hD0_alg] at hmul
    simpa only [map_mul] using hmul
  set g := EuclideanDomain.gcd D0 E
  have hg_ne : g ≠ 0 := fun h0 => hD0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨D0', hD0'⟩ := EuclideanDomain.gcd_dvd_left D0 E
  obtain ⟨E', hE'⟩ := EuclideanDomain.gcd_dvd_right D0 E
  have hD0'_ne : D0' ≠ 0 := by rintro rfl; simp at hD0'; exact hD0 hD0'
  have hE'_ne : E' ≠ 0 := by rintro rfl; simp at hE'; exact hE hE'
  have hcop' : IsCoprime D0' E' := by
    refine ⟨EuclideanDomain.gcdA D0 E, EuclideanDomain.gcdB D0 E, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA D0 E * D0' + EuclideanDomain.gcdB D0 E * E')
        = (g * D0') * EuclideanDomain.gcdA D0 E + (g * E') * EuclideanDomain.gcdB D0 E := by ring
      _ = D0 * EuclideanDomain.gcdA D0 E + E * EuclideanDomain.gcdB D0 E := by rw [← hD0', ← hE']
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab D0 E).symm
      _ = g * 1 := (mul_one g).symm
  have hS_cancel : SE * D0' = S0 * E' := by
    apply mul_left_cancel₀ hg_ne
    calc g * (SE * D0') = SE * (g * D0') := by ring
      _ = SE * D0 := by rw [← hD0']
      _ = S0 * E := hsum_poly
      _ = S0 * (g * E') := by rw [hE']
      _ = g * (S0 * E') := by ring
  have hP_cancel : PE * D0' = P0 * E' := by
    apply mul_left_cancel₀ hg_ne
    calc g * (PE * D0') = PE * (g * D0') := by ring
      _ = PE * D0 := by rw [← hD0']
      _ = P0 * E := hmul_poly
      _ = P0 * (g * E') := by rw [hE']
      _ = g * (P0 * E') := by ring
  have hD0'_unit : IsUnit D0' := by
    by_contra hnu
    obtain ⟨q, hq, hqD0'⟩ := WfDvdMonoid.exists_irreducible_factor hnu hD0'_ne
    have hqD0 : q ∣ D0 := hqD0'.trans ⟨g, by rw [hD0', mul_comm]⟩
    have hqS0 : q ∣ S0 := hqD0'.trans (hcop'.dvd_of_dvd_mul_right ⟨SE, by rw [← hS_cancel, mul_comm]⟩)
    have hqP0 : q ∣ P0 := hqD0'.trans (hcop'.dvd_of_dvd_mul_right ⟨PE, by rw [← hP_cancel, mul_comm]⟩)
    exact hcop q hq hqD0 hqS0 hqP0
  have hE'_unit : IsUnit E' := by
    by_contra hnu
    obtain ⟨q, hq, hqE'⟩ := WfDvdMonoid.exists_irreducible_factor hnu hE'_ne
    have hqE : q ∣ E := hqE'.trans ⟨g, by rw [hE', mul_comm]⟩
    have hqSE : q ∣ SE := hqE'.trans (hcop'.symm.dvd_of_dvd_mul_right ⟨S0, by rw [hS_cancel, mul_comm]⟩)
    have hqPE : q ∣ PE := hqE'.trans (hcop'.symm.dvd_of_dvd_mul_right ⟨P0, by rw [hP_cancel, mul_comm]⟩)
    exact hcopE q hq hqE hqSE hqPE
  have hdeg_unit : ∀ (u : Polynomial K), IsUnit u → ∀ (A : Polynomial K), (A * u).natDegree = A.natDegree := by
    intro u hu A
    obtain ⟨c, hc_unit, rfl⟩ := Polynomial.isUnit_iff.mp hu
    by_cases hA : A = 0
    · simp [hA]
    · rw [Polynomial.natDegree_mul hA (Polynomial.C_ne_zero.mpr hc_unit.ne_zero),
        Polynomial.natDegree_C, add_zero]
  have hdegD : D0.natDegree = E.natDegree := by
    calc D0.natDegree = (g * D0').natDegree := congrArg Polynomial.natDegree hD0'
      _ = g.natDegree := hdeg_unit D0' hD0'_unit g
      _ = (g * E').natDegree := (hdeg_unit E' hE'_unit g).symm
      _ = E.natDegree := (congrArg Polynomial.natDegree hE').symm
  have hdegS : S0.natDegree = SE.natDegree := by
    have h1 := congrArg Polynomial.natDegree hS_cancel
    rw [hdeg_unit D0' hD0'_unit SE, hdeg_unit E' hE'_unit S0] at h1; exact h1.symm
  have hdegP : P0.natDegree = PE.natDegree := by
    have h1 := congrArg Polynomial.natDegree hP_cancel
    rw [hdeg_unit D0' hD0'_unit PE, hdeg_unit E' hE'_unit P0] at h1; exact h1.symm
  rw [hdegD, hdegS, hdegP]
  unfold rfHeight
  change max n1.natDegree d1.natDegree + max n2.natDegree d2.natDegree =
    max (max E.natDegree SE.natDegree) PE.natDegree
  have hdeg_E : E.natDegree = d1.natDegree + d2.natDegree := Polynomial.natDegree_mul hd1 hd2
  have hdeg_PE_le : PE.natDegree ≤ n1.natDegree + n2.natDegree := Polynomial.natDegree_mul_le
  have hdeg_SE_le : SE.natDegree ≤ max (n1.natDegree + d2.natDegree) (n2.natDegree + d1.natDegree) :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le_max Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)
  apply le_antisymm
  · by_cases h1 : n1.natDegree ≤ d1.natDegree
    · by_cases h2 : n2.natDegree ≤ d2.natDegree
      · rw [max_eq_right h1, max_eq_right h2, ← hdeg_E]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      · push Not at h2
        have hn2_ne : n2 ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
        rw [max_eq_right h1, max_eq_left (le_of_lt h2)]
        have hlt : (n1 * d2).natDegree < (n2 * d1).natDegree := by
          rw [Polynomial.natDegree_mul hn2_ne hd1]
          exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        have hSE_eq : SE.natDegree = n2.natDegree + d1.natDegree := by
          rw [show SE = n1 * d2 + n2 * d1 from rfl, add_comm,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_mul hn2_ne hd1]
        have : d1.natDegree + n2.natDegree = SE.natDegree := by omega
        rw [this]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · push Not at h1
      have hn1_ne : n1 ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
      by_cases h2 : n2.natDegree ≤ d2.natDegree
      · rw [max_eq_left (le_of_lt h1), max_eq_right h2]
        have hlt : (n2 * d1).natDegree < (n1 * d2).natDegree := by
          rw [Polynomial.natDegree_mul hn1_ne hd2]
          exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        have hSE_eq : SE.natDegree = n1.natDegree + d2.natDegree := by
          rw [show SE = n1 * d2 + n2 * d1 from rfl,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_mul hn1_ne hd2]
        rw [← hSE_eq]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · push Not at h2
        have hn2_ne : n2 ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
        rw [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h2),
          ← Polynomial.natDegree_mul hn1_ne hn2_ne]
        exact le_max_right _ _
  · omega

lemma jacobi_sum_mul_sqRat (P Q : Pt) :
    let sP := P.sqRat
    let sQ := Q.sqRat
    let twoTR : RatFunc K7 := algebraMap (Polynomial K7) (RatFunc K7) (C (2 * tBK7))
    (addPt P Q).sqRat + (addPt P (negPt Q)).sqRat =
      2 * ((sP + sQ) * (1 + sP * sQ) - 2 * twoTR * sP * sQ) / (1 - sP * sQ) ^ 2 ∧
    (addPt P Q).sqRat * (addPt P (negPt Q)).sqRat =
      (sP - sQ) ^ 2 / (1 - sP * sQ) ^ 2 := by
  intro sP sQ twoTR
  set D : PowerSeries K7 := 1 - P.X ^ 2 * Q.X ^ 2
  have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D, P.hX0]
  set Di : PowerSeries K7 := psInvOfOne D hD0
  have hDDi : D * Di = 1 := mul_psInvOfOne D hD0
  have hD2_inv : D ^ 2 * Di ^ 2 = 1 := by rw [← mul_pow, hDDi, one_pow]
  have hD_match : MatchesPS (1 - sP * sQ) D :=
    MatchesPS_sub MatchesPS_one (MatchesPS_mul P.sqRat_matches Q.sqRat_matches)
  have hDi2_match : MatchesPS ((1 - sP * sQ) ^ 2)⁻¹ (Di ^ 2) :=
    MatchesPS_inv (MatchesPS_pow hD_match 2) hD2_inv
  have hXadd : (addPt P Q).X = (P.X * Q.Y + Q.X * P.Y) * Di := rfl
  have hXsub : (addPt P (negPt Q)).X = (P.X * Q.Y - Q.X * P.Y) * Di := by
    have hpsInv_eq : ∀ {D1 D2 : PowerSeries K7}
        (h1 : PowerSeries.constantCoeff D1 = 1) (h2 : PowerSeries.constantCoeff D2 = 1),
        D1 = D2 → psInvOfOne D1 h1 = psInvOfOne D2 h2 := by
      intro D1 D2 h1 h2 heq; subst heq; rfl
    have hDneg : (1 - P.X ^ 2 * (-Q.X) ^ 2 : PowerSeries K7) = D := by simp only [D, neg_sq]
    have hDi_eq : psInvOfOne (1 - P.X ^ 2 * (-Q.X) ^ 2) (by simp [P.hX0]) = Di := hpsInv_eq _ hD0 hDneg
    have hdef : (addPt P (negPt Q)).X =
        (P.X * Q.Y + (-Q.X) * P.Y) * psInvOfOne (1 - P.X ^ 2 * (-Q.X) ^ 2) (by simp [P.hX0]) := rfl
    rw [hdef, hDi_eq]; ring
  have hsum_ps : (addPt P Q).X ^ 2 + (addPt P (negPt Q)).X ^ 2 =
      (2 * ((P.X ^ 2 + Q.X ^ 2) * (1 + P.X ^ 2 * Q.X ^ 2) -
        2 * PowerSeries.C (2 * tBK7) * P.X ^ 2 * Q.X ^ 2)) * Di ^ 2 := by
    rw [hXadd, hXsub]
    calc ((P.X * Q.Y + Q.X * P.Y) * Di) ^ 2 + ((P.X * Q.Y - Q.X * P.Y) * Di) ^ 2
        = 2 * (P.X ^ 2 * Q.Y ^ 2 + Q.X ^ 2 * P.Y ^ 2) * Di ^ 2 := by ring
      _ = 2 * (P.X ^ 2 * (1 - PowerSeries.C (2 * tBK7) * Q.X ^ 2 + Q.X ^ 4) +
            Q.X ^ 2 * (1 - PowerSeries.C (2 * tBK7) * P.X ^ 2 + P.X ^ 4)) * Di ^ 2 := by
            rw [P.hcurve, Q.hcurve]
      _ = _ := by ring
  have hmul_ps : (addPt P Q).X ^ 2 * (addPt P (negPt Q)).X ^ 2 = (P.X ^ 2 - Q.X ^ 2) ^ 2 * Di ^ 2 := by
    rw [hXadd, hXsub]
    calc ((P.X * Q.Y + Q.X * P.Y) * Di) ^ 2 * ((P.X * Q.Y - Q.X * P.Y) * Di) ^ 2
        = (P.X ^ 2 * Q.Y ^ 2 - Q.X ^ 2 * P.Y ^ 2) ^ 2 * Di ^ 4 := by ring
      _ = (P.X ^ 2 * (1 - PowerSeries.C (2 * tBK7) * Q.X ^ 2 + Q.X ^ 4) -
            Q.X ^ 2 * (1 - PowerSeries.C (2 * tBK7) * P.X ^ 2 + P.X ^ 4)) ^ 2 * Di ^ 4 := by
            rw [P.hcurve, Q.hcurve]
      _ = (P.X ^ 2 - Q.X ^ 2) ^ 2 * (D * Di) ^ 2 * Di ^ 2 := by simp only [D]; ring
      _ = (P.X ^ 2 - Q.X ^ 2) ^ 2 * Di ^ 2 := by rw [hDDi, one_pow, mul_one]
  have h2_match : MatchesPS (2 : RatFunc K7) (2 : PowerSeries K7) := by
    rw [show (2 : RatFunc K7) = 1 + 1 by norm_num, show (2 : PowerSeries K7) = 1 + 1 by norm_num]
    exact MatchesPS_add MatchesPS_one MatchesPS_one
  constructor
  · apply MatchesPS_unique_rat (MatchesPS_add (addPt P Q).sqRat_matches (addPt P (negPt Q)).sqRat_matches)
    rw [hsum_ps, div_eq_mul_inv]
    exact MatchesPS_mul
      (MatchesPS_mul h2_match
        (MatchesPS_sub
          (MatchesPS_mul (MatchesPS_add P.sqRat_matches Q.sqRat_matches)
            (MatchesPS_add MatchesPS_one (MatchesPS_mul P.sqRat_matches Q.sqRat_matches)))
          (MatchesPS_mul (MatchesPS_mul (MatchesPS_mul h2_match (MatchesPS_C (2 * tBK7)))
            P.sqRat_matches) Q.sqRat_matches)))
      hDi2_match
  · apply MatchesPS_unique_rat (MatchesPS_mul (addPt P Q).sqRat_matches (addPt P (negPt Q)).sqRat_matches)
    rw [hmul_ps, div_eq_mul_inv]
    exact MatchesPS_mul (MatchesPS_pow (MatchesPS_sub P.sqRat_matches Q.sqRat_matches) 2) hDi2_match

private lemma jacobi_triple_coprime (A1 B1 A2 B2 : Polynomial K7)
    (hc1 : IsCoprime A1 B1) (hc2 : IsCoprime A2 B2) :
    let D0 := (B1 * B2 - A1 * A2) ^ 2
    let S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2) - 2 * C (2 * tBK7) * A1 * A2 * B1 * B2)
    let P0 := (A1 * B2 - A2 * B1) ^ 2
    ∀ q : Polynomial K7, Irreducible q → q ∣ D0 → q ∣ S0 → q ∣ P0 → False := by
  intro D0 S0 P0 q hq hqD hqS hqP
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have ht1 : q ∣ B1 * B2 - A1 * A2 := hqp.dvd_of_dvd_pow hqD
  have ht2 : q ∣ A1 * B2 - A2 * B1 := hqp.dvd_of_dvd_pow hqP
  have hq_not_B1 : ¬ q ∣ B1 := by
    intro hB1
    have hq_A1A2 : q ∣ A1 * A2 := by
      have : A1 * A2 = B1 * B2 - (B1 * B2 - A1 * A2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hB1 B2) ht1
    have hq_not_A1 : ¬ q ∣ A1 := fun hA1 => hq.not_isUnit (hc1.isUnit_of_dvd' hA1 hB1)
    have hq_A2 : q ∣ A2 := (hqp.dvd_or_dvd hq_A1A2).resolve_left hq_not_A1
    have hq_A1B2 : q ∣ A1 * B2 := by
      have : A1 * B2 = (A1 * B2 - A2 * B1) + A2 * B1 := by ring
      rw [this]; exact dvd_add ht2 (dvd_mul_of_dvd_right hB1 A2)
    have hq_B2 : q ∣ B2 := (hqp.dvd_or_dvd hq_A1B2).resolve_left hq_not_A1
    exact hq.not_isUnit (hc2.isUnit_of_dvd' hq_A2 hq_B2)
  have hq_not_B2 : ¬ q ∣ B2 := by
    intro hB2
    have hq_A1A2 : q ∣ A1 * A2 := by
      have : A1 * A2 = B1 * B2 - (B1 * B2 - A1 * A2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hB2 B1) ht1
    have hq_not_A2 : ¬ q ∣ A2 := fun hA2 => hq.not_isUnit (hc2.isUnit_of_dvd' hA2 hB2)
    have hq_A1 : q ∣ A1 := (hqp.dvd_or_dvd hq_A1A2).resolve_right hq_not_A2
    have hq_A2B1 : q ∣ A2 * B1 := by
      have : A2 * B1 = A1 * B2 - (A1 * B2 - A2 * B1) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hB2 A1) ht2
    have hq_B1 : q ∣ B1 := (hqp.dvd_or_dvd hq_A2B1).resolve_left hq_not_A2
    exact hq.not_isUnit (hc1.isUnit_of_dvd' hq_A1 hq_B1)
  have hq_not_A1 : ¬ q ∣ A1 := by
    intro hA1
    have hq_B1B2 : q ∣ B1 * B2 := by
      have : B1 * B2 = (B1 * B2 - A1 * A2) + A1 * A2 := by ring
      rw [this]; exact dvd_add ht1 (dvd_mul_of_dvd_left hA1 _)
    exact (hqp.dvd_or_dvd hq_B1B2).elim hq_not_B1 hq_not_B2
  have hq_not_A2 : ¬ q ∣ A2 := by
    intro hA2
    have hq_B1B2 : q ∣ B1 * B2 := by
      have : B1 * B2 = (B1 * B2 - A1 * A2) + A1 * A2 := by ring
      rw [this]; exact dvd_add ht1 (dvd_mul_of_dvd_right hA2 _)
    exact (hqp.dvd_or_dvd hq_B1B2).elim hq_not_B1 hq_not_B2
  have hB2_sq : q ∣ B2 ^ 2 - A2 ^ 2 := by
    have hid : A1 * (B2 ^ 2 - A2 ^ 2) = A2 * (B1 * B2 - A1 * A2) + B2 * (A1 * B2 - A2 * B1) := by ring
    have hd : q ∣ A1 * (B2 ^ 2 - A2 ^ 2) := by
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right ht1 A2) (dvd_mul_of_dvd_right ht2 B2)
    exact (hqp.dvd_or_dvd hd).resolve_left hq_not_A1
  have hlin : q ∣ 2 * B2 - C (2 * tBK7) * A2 := by
    have hid : (4 : Polynomial K7) * A1 * B1 * B2 * (2 * B2 - C (2 * tBK7) * A2) =
        S0 + 2 * (A1 * B2 + A2 * B1) * (B1 * B2 - A1 * A2) + 4 * B1 * B2 * (A1 * B2 - A2 * B1) := by
      simp only [S0]; ring
    have hd : q ∣ (4 : Polynomial K7) * A1 * B1 * B2 * (2 * B2 - C (2 * tBK7) * A2) := by
      rw [hid]; exact dvd_add (dvd_add hqS (dvd_mul_of_dvd_right ht1 _)) (dvd_mul_of_dvd_right ht2 _)
    have hq_not_4 : ¬ q ∣ (4 : Polynomial K7) := by
      have h4u : IsUnit (4 : Polynomial K7) := by
        rw [show (4 : Polynomial K7) = C (4 : K7) from (map_ofNat C 4).symm]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0; have := congrArg QuadNeg7.re h0; simp at this))
      exact fun h => hq.not_isUnit (isUnit_of_dvd_unit h h4u)
    exact (hqp.dvd_or_dvd hd).resolve_left
      (fun h => (hqp.dvd_or_dvd h).elim
        (fun h => (hqp.dvd_or_dvd h).elim
          (fun h => (hqp.dvd_or_dvd h).elim hq_not_4 hq_not_A1)
          hq_not_B1)
        hq_not_B2)
  have hdisc : 4 - (2 * tBK7) ^ 2 = (256 : K7) := by
    ext
    · simp [tBK7, sq]; norm_num
    · simp [tBK7, sq]
  have hfinal : q ∣ C (256 : K7) * A2 ^ 2 := by
    have hid : C (256 : K7) * A2 ^ 2 =
        (2 * B2 + C (2 * tBK7) * A2) * (2 * B2 - C (2 * tBK7) * A2) - 4 * (B2 ^ 2 - A2 ^ 2) := by
      rw [← hdisc, map_sub, map_pow, map_ofNat]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hlin _) (dvd_mul_of_dvd_right hB2_sq _)
  have h256_ne : (256 : K7) ≠ 0 := by intro h0; have := congrArg QuadNeg7.re h0; simp at this
  have hq_not_256 : ¬ q ∣ C (256 : K7) := fun hd =>
    hq.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h256_ne)))
  exact hq_not_A2 (hqp.dvd_of_dvd_pow ((hqp.dvd_or_dvd hfinal).resolve_left hq_not_256))

private lemma jacobi_triple_deg (A1 B1 A2 B2 : Polynomial K7) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    let D0 := (B1 * B2 - A1 * A2) ^ 2
    let S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2) - 2 * C (2 * tBK7) * A1 * A2 * B1 * B2)
    let P0 := (A1 * B2 - A2 * B1) ^ 2
    max (max D0.natDegree S0.natDegree) P0.natDegree =
      2 * max A1.natDegree B1.natDegree + 2 * max A2.natDegree B2.natDegree := by
  intro D0 S0 P0
  set d1 := max A1.natDegree B1.natDegree
  set d2 := max A2.natDegree B2.natDegree
  set M := 2 * d1 + 2 * d2
  have hA1_le : A1.natDegree ≤ d1 := le_max_left _ _
  have hB1_le : B1.natDegree ≤ d1 := le_max_right _ _
  have hA2_le : A2.natDegree ≤ d2 := le_max_left _ _
  have hB2_le : B2.natDegree ≤ d2 := le_max_right _ _
  have hcoeff_mul : ∀ (p q : Polynomial K7) (m n : ℕ),
      p.natDegree ≤ m → q.natDegree ≤ n → (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
    intro p q m n hp hq
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hlt : ab.1 > m ∨ ab.2 > n := by
        by_contra h; push Not at h; apply hne; ext <;> dsimp <;> omega
      rcases hlt with h1 | h2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
    · intro hm; exfalso; exact hm (Finset.mem_antidiagonal.mpr rfl)
  have hdeg_B1B2 : (B1 * B2).natDegree ≤ d1 + d2 := le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_A1A2 : (A1 * A2).natDegree ≤ d1 + d2 := le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_A1B2 : (A1 * B2).natDegree ≤ d1 + d2 := le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_A2B1 : (A2 * B1).natDegree ≤ d1 + d2 := le_trans Polynomial.natDegree_mul_le (by omega)
  have hdeg_D0_le : D0.natDegree ≤ M := by
    dsimp only [D0]
    have h1 : (B1 * B2 - A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_A1A2)
    calc ((B1 * B2 - A1 * A2) ^ 2).natDegree ≤ 2 * (B1 * B2 - A1 * A2).natDegree := Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  have hdeg_P0_le : P0.natDegree ≤ M := by
    dsimp only [P0]
    have h1 : (A1 * B2 - A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    calc ((A1 * B2 - A2 * B1) ^ 2).natDegree ≤ 2 * (A1 * B2 - A2 * B1).natDegree := Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  have hdeg_S0_le : S0.natDegree ≤ M := by
    dsimp only [S0]
    have h1 : (A1 * B2 + A2 * B1).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)
    have h2 : (B1 * B2 + A1 * A2).natDegree ≤ d1 + d2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_B1B2 hdeg_A1A2)
    have h3 : ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2)).natDegree ≤ M :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    have h4 : (2 * C (2 * tBK7) * A1 * A2 * B1 * B2).natDegree ≤ M := by
      have h4b : 2 * C (2 * tBK7) * A1 * A2 * B1 * B2 = C (4 * tBK7) * ((A1 * A2) * (B1 * B2)) := by
        have : (2 : Polynomial K7) * C (2 * tBK7) = C (4 * tBK7) := by
          rw [← map_ofNat C 2, ← map_mul]; congr 1; ring
        rw [← this]; ring
      rw [h4b]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_mul_le (by omega))
    have hS_rw : 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2) - 2 * C (2 * tBK7) * A1 * A2 * B1 * B2) =
        C (2 : K7) * ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2) - 2 * C (2 * tBK7) * A1 * A2 * B1 * B2) := by
      rw [map_ofNat]
    rw [hS_rw]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_sub_le _ _) (max_le h3 h4))
  apply le_antisymm
  · exact max_le (max_le hdeg_D0_le hdeg_S0_le) hdeg_P0_le
  · by_contra hlt; push Not at hlt
    have hDM : D0.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt)
    have hSM : S0.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt)
    have hPM : P0.coeff M = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (le_max_right _ _) hlt)
    set a1 := A1.coeff d1
    set b1 := B1.coeff d1
    set a2 := A2.coeff d2
    set b2 := B2.coeff d2
    have h1_nz : a1 ≠ 0 ∨ b1 ≠ 0 := by
      by_cases h : A1.natDegree ≤ B1.natDegree
      · right; dsimp only [b1]; rw [show d1 = B1.natDegree from max_eq_right h]; exact Polynomial.leadingCoeff_ne_zero.mpr hB1
      · push Not at h; left
        have hA1_ne : A1 ≠ 0 := by intro h0; rw [h0] at h; simp at h
        dsimp only [a1]; rw [show d1 = A1.natDegree from max_eq_left (le_of_lt h)]
        exact Polynomial.leadingCoeff_ne_zero.mpr hA1_ne
    have h2_nz : a2 ≠ 0 ∨ b2 ≠ 0 := by
      by_cases h : A2.natDegree ≤ B2.natDegree
      · right; dsimp only [b2]; rw [show d2 = B2.natDegree from max_eq_right h]; exact Polynomial.leadingCoeff_ne_zero.mpr hB2
      · push Not at h; left
        have hA2_ne : A2 ≠ 0 := by intro h0; rw [h0] at h; simp at h
        dsimp only [a2]; rw [show d2 = A2.natDegree from max_eq_left (le_of_lt h)]
        exact Polynomial.leadingCoeff_ne_zero.mpr hA2_ne
    have hM_split : M = (d1 + d2) + (d1 + d2) := by omega
    have hD_c : D0.coeff M = (b1 * b2 - a1 * a2) ^ 2 := by
      dsimp only [D0]
      rw [sq, hM_split, hcoeff_mul _ _ (d1 + d2) (d1 + d2)
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_A1A2))
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_B1B2 hdeg_A1A2)),
        Polynomial.coeff_sub, hcoeff_mul B1 B2 d1 d2 hB1_le hB2_le,
        hcoeff_mul A1 A2 d1 d2 hA1_le hA2_le]; ring
    have hP_c : P0.coeff M = (a1 * b2 - a2 * b1) ^ 2 := by
      dsimp only [P0]
      rw [sq, hM_split, hcoeff_mul _ _ (d1 + d2) (d1 + d2)
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1))
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_A1B2 hdeg_A2B1)),
        Polynomial.coeff_sub, hcoeff_mul A1 B2 d1 d2 hA1_le hB2_le,
        add_comm d1 d2, hcoeff_mul A2 B1 d2 d1 hA2_le hB1_le]; ring
    have hS_c : S0.coeff M = 2 * ((a1 * b2 + a2 * b1) * (b1 * b2 + a1 * a2) -
        2 * (2 * tBK7) * a1 * a2 * b1 * b2) := by
      dsimp only [S0]
      have h4a : 2 * C (2 * tBK7) * A1 * A2 * B1 * B2 = C (4 * tBK7) * ((A1 * A2) * (B1 * B2)) := by
        have : (2 : Polynomial K7) * C (2 * tBK7) = C (4 * tBK7) := by
          rw [← map_ofNat C 2, ← map_mul]; congr 1; ring
        rw [← this]; ring
      rw [h4a]
      have hS_rw : 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2) - C (4 * tBK7) * (A1 * A2 * (B1 * B2))) =
          C (2 : K7) * ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2) - C (4 * tBK7) * (A1 * A2 * (B1 * B2))) := by
        rw [map_ofNat]
      rw [hS_rw, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hM_split,
        hcoeff_mul _ _ (d1 + d2) (d1 + d2)
          (le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_A1B2 hdeg_A2B1))
          (le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg_B1B2 hdeg_A1A2)),
        hcoeff_mul (A1 * A2) (B1 * B2) (d1 + d2) (d1 + d2) hdeg_A1A2 hdeg_B1B2,
        Polynomial.coeff_add, Polynomial.coeff_add, hcoeff_mul A1 B2 d1 d2 hA1_le hB2_le,
        show d1 + d2 = d2 + d1 from add_comm d1 d2, hcoeff_mul A2 B1 d2 d1 hA2_le hB1_le,
        show d2 + d1 = d1 + d2 from add_comm d2 d1, hcoeff_mul B1 B2 d1 d2 hB1_le hB2_le,
        hcoeff_mul A1 A2 d1 d2 hA1_le hA2_le]; ring
    have ht1 : b1 * b2 = a1 * a2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (hD_c ▸ hDM))
    have ht2 : a1 * b2 = a2 * b1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (hP_c ▸ hPM))
    have htS : (a1 * b2 + a2 * b1) * (b1 * b2 + a1 * a2) = 2 * (2 * tBK7) * a1 * a2 * b1 * b2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hS_c ▸ hSM)).resolve_left two_ne_zero_K7)
    have hb1_ne : b1 ≠ 0 := by
      intro hb1
      have ha1 : a1 ≠ 0 := h1_nz.resolve_right (not_not.mpr hb1)
      rw [hb1, zero_mul] at ht1; rw [hb1, mul_zero] at ht2
      exact h2_nz.elim (fun h => h ((mul_eq_zero.mp ht1.symm).resolve_left ha1))
        (fun h => h ((mul_eq_zero.mp ht2).resolve_left ha1))
    have hb2_ne : b2 ≠ 0 := by
      intro hb2
      have ha2 : a2 ≠ 0 := h2_nz.resolve_right (not_not.mpr hb2)
      rw [hb2, mul_zero] at ht1 ht2
      exact h1_nz.elim (fun h => h ((mul_eq_zero.mp ht1.symm).resolve_right ha2))
        (fun h => h ((mul_eq_zero.mp ht2.symm).resolve_left ha2))
    have ha1_ne : a1 ≠ 0 := by
      intro ha1; rw [ha1, zero_mul] at ht1; exact mul_ne_zero hb1_ne hb2_ne ht1
    have ha2_ne : a2 ≠ 0 := by
      intro ha2; rw [ha2, mul_zero] at ht1; exact mul_ne_zero hb1_ne hb2_ne ht1
    have hb2_sq : b2 ^ 2 = a2 ^ 2 := by
      have h : a1 * (b2 ^ 2 - a2 ^ 2) = 0 := by linear_combination a2 * ht1 + b2 * ht2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha1_ne)
    have hlin : 2 * b2 = (2 * tBK7) * a2 := by
      have h : (2 * a1 * b1 * b2) * (2 * b2 - (2 * tBK7) * a2) = 0 := by
        linear_combination htS + (a1 * b2 + a2 * b1) * ht1 + 2 * b1 * b2 * ht2
      have hne : 2 * a1 * b1 * b2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero_K7 ha1_ne) hb1_ne) hb2_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)
    have hcontra : (4 - (2 * tBK7) ^ 2) * a2 ^ 2 = 0 := by
      linear_combination -4 * hb2_sq + (2 * b2 + (2 * tBK7) * a2) * hlin
    have h256 : 4 - (2 * tBK7) ^ 2 = (256 : K7) := by
      ext
      · simp [tBK7, sq]; norm_num
      · simp [tBK7, sq]
    rw [h256] at hcontra
    have h256_ne : (256 : K7) ≠ 0 := by intro h0; have := congrArg QuadNeg7.re h0; simp at this
    exact pow_ne_zero 2 ha2_ne ((mul_eq_zero.mp hcontra).resolve_left h256_ne)

lemma rfHeight_addPt_parallelogram (P Q : Pt) :
    rfHeight (addPt P Q).sqRat + rfHeight (addPt P (negPt Q)).sqRat =
      2 * rfHeight P.sqRat + 2 * rfHeight Q.sqRat := by
  set A1 := P.sqRat.num
  set B1 := P.sqRat.denom
  set A2 := Q.sqRat.num
  set B2 := Q.sqRat.denom
  have hB1 : B1 ≠ 0 := P.sqRat.denom_ne_zero
  have hB2 : B2 ≠ 0 := Q.sqRat.denom_ne_zero
  have hc1 : IsCoprime A1 B1 := P.sqRat.isCoprime_num_denom
  have hc2 : IsCoprime A2 B2 := Q.sqRat.isCoprime_num_denom
  have hB1_0 : B1.eval 0 ≠ 0 := (MatchesPS_num_denom P.sqRat_matches).1
  have hB2_0 : B2.eval 0 ≠ 0 := (MatchesPS_num_denom Q.sqRat_matches).1
  have hA1_0 : A1.eval 0 = 0 := by
    have hps := (MatchesPS_num_denom P.sqRat_matches).2
    have hcc := congrArg PowerSeries.constantCoeff hps
    have hccN : PowerSeries.constantCoeff (A1 : PowerSeries K7) = A1.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    rw [map_mul, map_pow, P.hX0, zero_pow (show 2 ≠ 0 by decide), mul_zero, hccN] at hcc
    exact hcc.symm
  have hA2_0 : A2.eval 0 = 0 := by
    have hps := (MatchesPS_num_denom Q.sqRat_matches).2
    have hcc := congrArg PowerSeries.constantCoeff hps
    have hccN : PowerSeries.constantCoeff (A2 : PowerSeries K7) = A2.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    rw [map_mul, map_pow, Q.hX0, zero_pow (show 2 ≠ 0 by decide), mul_zero, hccN] at hcc
    exact hcc.symm
  set D0 := (B1 * B2 - A1 * A2) ^ 2
  set S0 := 2 * ((A1 * B2 + A2 * B1) * (B1 * B2 + A1 * A2) - 2 * C (2 * tBK7) * A1 * A2 * B1 * B2)
  set P0 := (A1 * B2 - A2 * B1) ^ 2
  have hD0_ne : D0 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [D0, eval_pow, eval_sub, eval_mul, hA1_0, hA2_0, mul_zero, sub_zero, eval_zero] at hev
    exact pow_ne_zero 2 (mul_ne_zero hB1_0 hB2_0) hev
  obtain ⟨hsum, hmul⟩ := jacobi_sum_mul_sqRat P Q
  have haB1 : algebraMap (Polynomial K7) (RatFunc K7) B1 ≠ 0 := poly_alg_ne_zero_of_eval_zero hB1_0
  have haB2 : algebraMap (Polynomial K7) (RatFunc K7) B2 ≠ 0 := poly_alg_ne_zero_of_eval_zero hB2_0
  have haD0 : algebraMap (Polynomial K7) (RatFunc K7) D0 ≠ 0 := fun h0 =>
    hD0_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hsP_eq : P.sqRat = algebraMap (Polynomial K7) (RatFunc K7) A1 /
      algebraMap (Polynomial K7) (RatFunc K7) B1 := (RatFunc.num_div_denom P.sqRat).symm
  have hsQ_eq : Q.sqRat = algebraMap (Polynomial K7) (RatFunc K7) A2 /
      algebraMap (Polynomial K7) (RatFunc K7) B2 := (RatFunc.num_div_denom Q.sqRat).symm
  have hden_ne : (algebraMap (Polynomial K7) (RatFunc K7) B1 *
      algebraMap (Polynomial K7) (RatFunc K7) B2 -
      algebraMap (Polynomial K7) (RatFunc K7) A1 *
      algebraMap (Polynomial K7) (RatFunc K7) A2) ^ 2 ≠ 0 := by
    simpa only [D0, map_pow, map_sub, map_mul] using haD0
  have hsum' : (addPt P Q).sqRat + (addPt P (negPt Q)).sqRat =
      algebraMap (Polynomial K7) (RatFunc K7) S0 / algebraMap (Polynomial K7) (RatFunc K7) D0 := by
    rw [hsum, hsP_eq, hsQ_eq]
    simp only [S0, D0, map_mul, map_sub, map_add, map_pow, map_ofNat]
    field_simp [haB1, haB2, hden_ne]
  have hmul' : (addPt P Q).sqRat * (addPt P (negPt Q)).sqRat =
      algebraMap (Polynomial K7) (RatFunc K7) P0 / algebraMap (Polynomial K7) (RatFunc K7) D0 := by
    rw [hmul, hsP_eq, hsQ_eq]
    simp only [P0, D0, map_mul, map_sub, map_pow]
    field_simp [haB1, haB2, hden_ne]
  rw [rfHeight_add_rfHeight_of_sum_mul _ _ D0 S0 P0 hD0_ne hsum' hmul'
    (jacobi_triple_coprime A1 B1 A2 B2 hc1 hc2),
    jacobi_triple_deg A1 B1 A2 B2 hB1 hB2]
  rfl

lemma rfHeight_div_of_isCoprime {N D : Polynomial K7} (hD : D ≠ 0) (hcop : IsCoprime N D) :
    rfHeight (algebraMap (Polynomial K7) (RatFunc K7) N /
      algebraMap (Polynomial K7) (RatFunc K7) D) = max N.natDegree D.natDegree := by
  set r := algebraMap (Polynomial K7) (RatFunc K7) N / algebraMap (Polynomial K7) (RatFunc K7) D
  have hsum : r + 0 = algebraMap (Polynomial K7) (RatFunc K7) N /
      algebraMap (Polynomial K7) (RatFunc K7) D := by simp [r]
  have hmul : r * 0 = algebraMap (Polynomial K7) (RatFunc K7) 0 /
      algebraMap (Polynomial K7) (RatFunc K7) D := by simp
  have h0 : rfHeight (0 : RatFunc K7) = 0 := by simp [rfHeight]
  have hcop3 : ∀ q : Polynomial K7, Irreducible q → q ∣ D → q ∣ N → q ∣ 0 → False := fun q hq hqD hqN _ =>
    hq.not_isUnit (hcop.isUnit_of_dvd' hqN hqD)
  have h := rfHeight_add_rfHeight_of_sum_mul r 0 D N 0 hD hsum hmul hcop3
  simp only [h0, add_zero, Polynomial.natDegree_zero] at h
  omega

lemma rfHeight_zeroPt : rfHeight zeroPt.sqRat = 0 := by
  have h : zeroPt.sqRat = 0 := by simp [Pt.sqRat, zeroPt]
  rw [h]; simp [rfHeight]

lemma rfHeight_onePt : rfHeight onePt.sqRat = 2 := by
  have h : onePt.sqRat = algebraMap (Polynomial K7) (RatFunc K7) (X ^ 2) /
      algebraMap (Polynomial K7) (RatFunc K7) 1 := by simp [Pt.sqRat, onePt, sq]
  rw [h, rfHeight_div_of_isCoprime one_ne_zero isCoprime_one_right]; simp

/-- Exact height formula: $H([n](X)^2) = 2 n^2$ for all $n \in \mathbb{N}$. -/
lemma rfHeight_nsmulPt_exact (n : ℕ) : rfHeight (nsmulPt n onePt).sqRat = 2 * n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [nsmulPt] using rfHeight_zeroPt
    | succ m =>
      cases m with
      | zero =>
        have h1 : (nsmulPt 1 onePt).sqRat = onePt.sqRat :=
          pt_sqRat_eq_of_Lu_eq (by rw [subst_Lu_nsmulPt, subst_Lu_onePt]; simp)
        rw [h1, rfHeight_onePt]; norm_num
      | succ k =>
        have hpar := rfHeight_addPt_parallelogram (nsmulPt (k + 1) onePt) onePt
        have hsub : (addPt (nsmulPt (k + 1) onePt) (negPt onePt)).sqRat = (nsmulPt k onePt).sqRat := by
          apply pt_sqRat_eq_of_Lu_eq
          rw [subst_Lu_addPt, subst_Lu_negPt, subst_Lu_nsmulPt, subst_Lu_nsmulPt, subst_Lu_onePt]
          simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
        have hadd : addPt (nsmulPt (k + 1) onePt) onePt = nsmulPt (k + 2) onePt := rfl
        rw [hadd, hsub, rfHeight_onePt, ih (k + 1) (by omega), ih k (by omega)] at hpar
        nlinarith

/-! ### Part 6: 2-torsion involution $\tau(X, Y) = (1/X, -Y/X^2)$ and `pt_p_poly_structure` -/

noncomputable def aC (c : K7) : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) (C c)

noncomputable def aX : RatFunc K7 :=
  algebraMap (Polynomial K7) (RatFunc K7) X

private lemma aX_ne_zero : aX ≠ 0 := by
  intro h0
  exact X_ne_zero (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))

/-- Reciprocal polynomial $\mathrm{revPoly}(d, P)(X) = \sum_{k=0}^d P_{d-k} X^k$. -/
noncomputable def revPoly (d : ℕ) (P : Polynomial K7) : Polynomial K7 :=
  ∑ k ∈ Finset.range (d + 1), C (P.coeff (d - k)) * X ^ k

lemma coeff_revPoly (d : ℕ) (P : Polynomial K7) (j : ℕ) :
    (revPoly d P).coeff j = if j ≤ d then P.coeff (d - j) else 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (C (P.coeff (d - k)) * X ^ k).coeff j = if k = j then P.coeff (d - j) else 0 := by
    intro k _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (d + 1)) j]
  simp [Finset.mem_range]

lemma natDegree_revPoly_le (d : ℕ) (P : Polynomial K7) : (revPoly d P).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_revPoly, if_neg (by omega)]

/-- Ring homomorphism `Polynomial K7 →+* RatFunc K7` sending $X \mapsto 1 / X$. -/
noncomputable def evalTauPoly : Polynomial K7 →+* RatFunc K7 :=
  Polynomial.eval₂RingHom (algebraMap K7 (RatFunc K7)) (aX⁻¹)

private lemma algebraMap_K7_RatFunc_eq_aC (c : K7) :
    algebraMap K7 (RatFunc K7) c = aC c := by
  simp only [aC, IsScalarTower.algebraMap_apply K7 (Polynomial K7) (RatFunc K7),
    Polynomial.algebraMap_eq]

private lemma evalTauPoly_C (c : K7) : evalTauPoly (C c) = aC c := by
  change Polynomial.eval₂ (algebraMap K7 (RatFunc K7)) (aX⁻¹) (C c) = aC c
  rw [Polynomial.eval₂_C, algebraMap_K7_RatFunc_eq_aC]

private lemma evalTauPoly_X : evalTauPoly X = aX⁻¹ := by
  change Polynomial.eval₂ (algebraMap K7 (RatFunc K7)) (aX⁻¹) X = aX⁻¹
  rw [Polynomial.eval₂_X]

lemma mul_evalTauPoly_eq_revPoly (d : ℕ) (P : Polynomial K7) (hdeg : P.natDegree ≤ d) :
    aX ^ d * evalTauPoly P = algebraMap (Polynomial K7) (RatFunc K7) (revPoly d P) := by
  have hP : P = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hP]
  simp only [revPoly, map_sum, map_mul, map_pow, evalTauPoly_C, evalTauPoly_X, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 - 1 - k = d - k by omega]
  have hsplit : aX ^ d = aX ^ k * aX ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hkd]
  rw [hsplit, inv_pow]
  have hcancel : aX ^ (d - k) * (aX ^ (d - k))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero (d - k) aX_ne_zero)
  calc aX ^ k * aX ^ (d - k) * (aC (P.coeff (d - k)) * (aX ^ (d - k))⁻¹)
      = aC (P.coeff (d - k)) * aX ^ k * (aX ^ (d - k) * (aX ^ (d - k))⁻¹) := by ring
    _ = aC (P.coeff (d - k)) * aX ^ k := by rw [hcancel, mul_one]

lemma evalTauPoly_injective : Function.Injective evalTauPoly := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  have hrev := mul_evalTauPoly_eq_revPoly P.natDegree P (le_refl _)
  rw [hP, mul_zero] at hrev
  have hrev0 : revPoly P.natDegree P = 0 :=
    RatFunc.algebraMap_injective K7 (hrev.symm.trans (map_zero _).symm)
  have hc0 := congrArg (fun Q : Polynomial K7 => Q.coeff 0) hrev0
  rw [coeff_revPoly, if_pos (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_zero] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hPne hc0

/-- Rational-function involution $\tau : K_7(X) \to K_7(X)$ sending $X \mapsto 1 / X$. -/
noncomputable def tauRat : RatFunc K7 →+* RatFunc K7 :=
  IsFractionRing.lift evalTauPoly_injective

lemma tauRat_algebraMap (P : Polynomial K7) :
    tauRat (algebraMap (Polynomial K7) (RatFunc K7) P) = evalTauPoly P :=
  IsFractionRing.lift_algebraMap evalTauPoly_injective P

lemma tauRat_aC (c : K7) : tauRat (aC c) = aC c := by
  simp only [aC, tauRat_algebraMap, evalTauPoly_C]

lemma tauRat_aX : tauRat aX = aX⁻¹ := by
  simp only [aX, tauRat_algebraMap, evalTauPoly_X]

lemma tauRat_F_rat : tauRat F_rat = F_rat * ((aX ^ 2)⁻¹) ^ 2 := by
  have hF : F_rat = 1 - aC (2 * tBK7) * aX ^ 2 + aX ^ 4 := by
    simp [F_rat, F_poly, aX, aC]
  have hX_ne : aX ≠ 0 := aX_ne_zero
  rw [hF, map_add, map_sub, map_one, map_mul, map_pow, map_pow, tauRat_aX, tauRat_aC]
  field_simp [hX_ne]; ring

/-- Ring homomorphism $\tau : \mathrm{QuadF} \to \mathrm{QuadF}$ sending $X \mapsto 1/X$, $y \mapsto -y/X^2$. -/
noncomputable def tauQuadF : QuadF →+* QuadF where
  toFun q := ⟨tauRat q.c0, tauRat q.c1 * (-(aX ^ 2)⁻¹)⟩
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
@[simp] lemma tauQuadF_c1 (q : QuadF) : (tauQuadF q).c1 = tauRat q.c1 * (-(aX ^ 2)⁻¹) := rfl

lemma tauQuadF_ofRat (r : RatFunc K7) : tauQuadF (QuadF.ofRat r) = QuadF.ofRat (tauRat r) := by
  ext <;> simp

lemma tauQuadF_twoTBQuadF : tauQuadF twoTBQuadF = twoTBQuadF := by
  simp only [twoTBQuadF, tauQuadF_ofRat]
  exact congrArg QuadF.ofRat (tauRat_aC (2 * tBK7))

/-- The 2-torsion translation $\sigma(X, Y) = (1/X, -Y/X^2)$ in `QuadF`. -/
noncomputable def sigmaQuadF (P : QuadF × QuadF) : QuadF × QuadF :=
  (P.1⁻¹, -P.2 / P.1 ^ 2)

/-- Rational Euler addition on `QuadF × QuadF`. -/
noncomputable def eulerAddQuadF (P Q : QuadF × QuadF) : QuadF × QuadF :=
  let D : QuadF := 1 - P.1 ^ 2 * Q.1 ^ 2
  ((P.1 * Q.2 + Q.1 * P.2) / D,
   (P.2 * Q.2 * (1 + P.1 ^ 2 * Q.1 ^ 2) -
     P.1 * Q.1 * (twoTBQuadF * (1 + P.1 ^ 2 * Q.1 ^ 2) - 2 * (P.1 ^ 2 + Q.1 ^ 2))) / D ^ 2)

lemma eulerAddQuadF_comm (P Q : QuadF × QuadF) : eulerAddQuadF P Q = eulerAddQuadF Q P := by
  apply Prod.ext <;> simp only [eulerAddQuadF] <;> congr 1 <;> ring

lemma addPt_qX (P Q : Pt) : (addPt P Q).qX = (eulerAddQuadF (P.qX, P.qY) (Q.qX, Q.qY)).1 := rfl
lemma addPt_qY (P Q : Pt) : (addPt P Q).qY = (eulerAddQuadF (P.qX, P.qY) (Q.qX, Q.qY)).2 := rfl

lemma tauQuadF_eulerAddQuadF (P Q : QuadF × QuadF) :
    (tauQuadF (eulerAddQuadF P Q).1, tauQuadF (eulerAddQuadF P Q).2) =
      eulerAddQuadF (tauQuadF P.1, tauQuadF P.2) (tauQuadF Q.1, tauQuadF Q.2) := by
  apply Prod.ext
  · simp only [eulerAddQuadF, map_div₀, map_add, map_sub, map_mul, map_pow, map_one]
  · simp only [eulerAddQuadF, map_div₀, map_add, map_sub, map_mul, map_pow, map_one,
      map_ofNat, tauQuadF_twoTBQuadF]

lemma tauQuadF_onePt :
    (tauQuadF onePt.qX, tauQuadF onePt.qY) = sigmaQuadF (onePt.qX, onePt.qY) := by
  have hX2 : onePt.qX ^ 2 = QuadF.ofRat (aX ^ 2) := by ext <;> simp [onePt, aX, sq]
  apply Prod.ext
  · dsimp only [sigmaQuadF]
    change tauQuadF (QuadF.ofRat aX) = (QuadF.ofRat aX)⁻¹
    rw [tauQuadF_ofRat, tauRat_aX, QuadF.inv_ofRat]
  · dsimp only [sigmaQuadF]
    rw [hX2, div_eq_mul_inv, QuadF.inv_ofRat]
    ext
    · simp only [onePt, tauQuadF_c0, QuadF.mul_c0, QuadF.neg_c0, QuadF.y_c0,
        QuadF.ofRat_c0, QuadF.ofRat_c1, map_zero, zero_mul, mul_zero, add_zero, neg_zero]
    · simp only [onePt, tauQuadF_c1, QuadF.mul_c1, QuadF.neg_c0, QuadF.neg_c1, QuadF.y_c0,
        QuadF.y_c1, QuadF.ofRat_c0, QuadF.ofRat_c1, map_one, one_mul, zero_mul, neg_zero,
        zero_add, neg_one_mul]

lemma eulerAddQuadF_sigma_both (P Q : QuadF × QuadF)
    (hP : P.1 ≠ 0) (hQ : Q.1 ≠ 0) (hD : 1 - P.1 ^ 2 * Q.1 ^ 2 ≠ 0) :
    eulerAddQuadF (sigmaQuadF P) (sigmaQuadF Q) = eulerAddQuadF P Q := by
  have h1 : 1 - P.1⁻¹ ^ 2 * Q.1⁻¹ ^ 2 = -(1 - P.1 ^ 2 * Q.1 ^ 2) / (P.1 ^ 2 * Q.1 ^ 2) := by
    field_simp [hP, hQ]; ring
  apply Prod.ext
  · simp only [eulerAddQuadF, sigmaQuadF, h1]; field_simp [hP, hQ, hD]; ring
  · simp only [eulerAddQuadF, sigmaQuadF, h1]; field_simp [hP, hQ, hD]; ring

lemma eulerAddQuadF_sigma_left (P Q : QuadF × QuadF)
    (hcP : P.2 ^ 2 = 1 - twoTBQuadF * P.1 ^ 2 + P.1 ^ 4)
    (hcQ : Q.2 ^ 2 = 1 - twoTBQuadF * Q.1 ^ 2 + Q.1 ^ 4)
    (hP : P.1 ≠ 0) (hPQ : P.1 ^ 2 ≠ Q.1 ^ 2)
    (hD : 1 - P.1 ^ 2 * Q.1 ^ 2 ≠ 0)
    (hX3 : P.1 * Q.2 + Q.1 * P.2 ≠ 0) :
    eulerAddQuadF (sigmaQuadF P) Q = sigmaQuadF (eulerAddQuadF P Q) := by
  have hPQ_sub : P.1 ^ 2 - Q.1 ^ 2 ≠ 0 := sub_ne_zero.mpr hPQ
  have h1 : 1 - P.1⁻¹ ^ 2 * Q.1 ^ 2 = (P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2 := by
    field_simp [hP]
  have hcross : (P.1 * Q.2 - Q.1 * P.2) * (P.1 * Q.2 + Q.1 * P.2) =
      (P.1 ^ 2 - Q.1 ^ 2) * (1 - P.1 ^ 2 * Q.1 ^ 2) := by
    calc (P.1 * Q.2 - Q.1 * P.2) * (P.1 * Q.2 + Q.1 * P.2)
        = P.1 ^ 2 * Q.2 ^ 2 - Q.1 ^ 2 * P.2 ^ 2 := by ring
      _ = P.1 ^ 2 * (1 - twoTBQuadF * Q.1 ^ 2 + Q.1 ^ 4) -
            Q.1 ^ 2 * (1 - twoTBQuadF * P.1 ^ 2 + P.1 ^ 4) := by rw [hcP, hcQ]
      _ = (P.1 ^ 2 - Q.1 ^ 2) * (1 - P.1 ^ 2 * Q.1 ^ 2) := by ring
  apply Prod.ext
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    have hL : (P.1⁻¹ * Q.2 + Q.1 * (-P.2 / P.1 ^ 2)) / ((P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2) =
        (P.1 * Q.2 - Q.1 * P.2) / (P.1 ^ 2 - Q.1 ^ 2) := by
      field_simp [hP, hPQ_sub]; ring
    have hR : ((P.1 * Q.2 + Q.1 * P.2) / (1 - P.1 ^ 2 * Q.1 ^ 2))⁻¹ =
        (1 - P.1 ^ 2 * Q.1 ^ 2) / (P.1 * Q.2 + Q.1 * P.2) := by field_simp [hD, hX3]
    rw [hL, hR, div_eq_div_iff hPQ_sub hX3]
    linear_combination hcross
  · simp only [eulerAddQuadF, sigmaQuadF, h1]
    have hY_poly :
        (-(P.2 * Q.2 * (P.1 ^ 2 + Q.1 ^ 2) +
            P.1 * Q.1 * (twoTBQuadF * (P.1 ^ 2 + Q.1 ^ 2) - 2 * (1 + P.1 ^ 2 * Q.1 ^ 2)))) *
          (P.1 * Q.2 + Q.1 * P.2) ^ 2 =
        -(P.2 * Q.2 * (1 + P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * (twoTBQuadF * (1 + P.1 ^ 2 * Q.1 ^ 2) - 2 * (P.1 ^ 2 + Q.1 ^ 2))) *
          (P.1 ^ 2 - Q.1 ^ 2) ^ 2 := by
      set A1 := P.1 ^ 2 + Q.1 ^ 2
      set B1 := twoTBQuadF * A1 - 2 * (1 + P.1 ^ 2 * Q.1 ^ 2)
      set A2 := 1 + P.1 ^ 2 * Q.1 ^ 2
      set B2 := twoTBQuadF * A2 - 2 * A1
      have hL0 : (-(P.2 * Q.2 * A1 + P.1 * Q.1 * B1)) * (P.1 * Q.2 + Q.1 * P.2) ^ 2 =
          (-P.1 * Q.1 * (2 * P.2 ^ 2 * Q.2 ^ 2 * A1 + B1 * (P.1 ^ 2 * Q.2 ^ 2 + Q.1 ^ 2 * P.2 ^ 2))) +
          (-(A1 * (P.1 ^ 2 * Q.2 ^ 2 + Q.1 ^ 2 * P.2 ^ 2) + 2 * P.1 ^ 2 * Q.1 ^ 2 * B1)) * (P.2 * Q.2) := by
        ring
      have hR0 : -(P.2 * Q.2 * A2 - P.1 * Q.1 * B2) * (P.1 ^ 2 - Q.1 ^ 2) ^ 2 =
          (P.1 * Q.1 * B2 * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) +
          (-A2 * (P.1 ^ 2 - Q.1 ^ 2) ^ 2) * (P.2 * Q.2) := by ring
      rw [hL0, hR0, hcP, hcQ]
      simp only [A1, B1, A2, B2]; ring
    have hL : (-P.2 / P.1 ^ 2 * Q.2 * (1 + P.1⁻¹ ^ 2 * Q.1 ^ 2) -
        P.1⁻¹ * Q.1 * (twoTBQuadF * (1 + P.1⁻¹ ^ 2 * Q.1 ^ 2) - 2 * (P.1⁻¹ ^ 2 + Q.1 ^ 2))) /
        ((P.1 ^ 2 - Q.1 ^ 2) / P.1 ^ 2) ^ 2 =
        (-(P.2 * Q.2 * (P.1 ^ 2 + Q.1 ^ 2) +
            P.1 * Q.1 * (twoTBQuadF * (P.1 ^ 2 + Q.1 ^ 2) - 2 * (1 + P.1 ^ 2 * Q.1 ^ 2)))) /
          (P.1 ^ 2 - Q.1 ^ 2) ^ 2 := by
      field_simp [hP, hPQ_sub]; ring
    have hR : -((P.2 * Q.2 * (1 + P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * (twoTBQuadF * (1 + P.1 ^ 2 * Q.1 ^ 2) - 2 * (P.1 ^ 2 + Q.1 ^ 2))) /
          (1 - P.1 ^ 2 * Q.1 ^ 2) ^ 2) /
        ((P.1 * Q.2 + Q.1 * P.2) / (1 - P.1 ^ 2 * Q.1 ^ 2)) ^ 2 =
        -(P.2 * Q.2 * (1 + P.1 ^ 2 * Q.1 ^ 2) -
          P.1 * Q.1 * (twoTBQuadF * (1 + P.1 ^ 2 * Q.1 ^ 2) - 2 * (P.1 ^ 2 + Q.1 ^ 2))) /
          (P.1 * Q.2 + Q.1 * P.2) ^ 2 := by field_simp [hD, hX3]
    rw [hL, hR, div_eq_div_iff (pow_ne_zero 2 hPQ_sub) (pow_ne_zero 2 hX3)]
    exact hY_poly

lemma Pt.qD_ne_zero (P Q : Pt) : 1 - P.qX ^ 2 * Q.qX ^ 2 ≠ 0 := by
  intro h0
  have hps : MatchesQuadF (1 - P.qX ^ 2 * Q.qX ^ 2) (1 - P.X ^ 2 * Q.X ^ 2) :=
    MatchesQuadF_sub MatchesQuadF_one
      (MatchesQuadF_mul (MatchesQuadF_pow P.hX_match 2) (MatchesQuadF_pow Q.hX_match 2))
  rw [h0] at hps
  have h1 : (1 - P.X ^ 2 * Q.X ^ 2 : PowerSeries K7) = 0 :=
    MatchesPS_unique_ps (MatchesQuadF_pure hps rfl) MatchesPS_zero
  have hcc := congrArg PowerSeries.constantCoeff h1
  simp [P.hX0] at hcc

lemma Pt.qX_ne_zero_of_Lu_ne_zero {P : Pt} (h : PowerSeries.subst P.X Lu ≠ 0) : P.qX ≠ 0 := by
  intro h0
  have h1 : P.X = 0 := MatchesPS_unique_ps (MatchesQuadF_pure (h0 ▸ P.hX_match) rfl) MatchesPS_zero
  rw [h1, PowerSeries.subst_zero_of_constantCoeff_zero constantCoeff_Lu] at h; exact h rfl

lemma Pt.qX_sq_ne_of_Lu_ne {P Q : Pt}
    (hpos : PowerSeries.subst P.X Lu ≠ PowerSeries.subst Q.X Lu)
    (hneg : PowerSeries.subst P.X Lu ≠ -PowerSeries.subst Q.X Lu) :
    P.qX ^ 2 ≠ Q.qX ^ 2 := by
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · have hm := P.hX_match; rw [heq] at hm
    have hd := MatchesQuadF_sub hm Q.hX_match; rw [sub_self] at hd
    have hX : P.X = Q.X := sub_eq_zero.mp (MatchesPS_unique_ps (MatchesQuadF_pure hd rfl) MatchesPS_zero)
    exact hpos (by rw [hX])
  · have hm := P.hX_match; rw [heq] at hm
    have hd := MatchesQuadF_sub hm (MatchesQuadF_neg Q.hX_match); rw [sub_self] at hd
    have hX : P.X = -Q.X := sub_eq_zero.mp (MatchesPS_unique_ps (MatchesQuadF_pure hd rfl) MatchesPS_zero)
    exact hneg (by rw [hX, subst_neg_Lu Q.hX0])

private lemma Lu_ne_zero : Lu ≠ 0 := by
  intro h0; have h1 := congrArg (PowerSeries.coeff 1) h0; simp [Lu, Pcoeff_zero] at h1

private lemma C_mul_Lu_ne_zero {c : K7} (hc : c ≠ 0) : PowerSeries.C c * Lu ≠ 0 := by
  intro h0; have h1 := congrArg (PowerSeries.coeff 1) h0
  simp [PowerSeries.coeff_C_mul, Lu, Pcoeff_zero] at h1; exact hc h1

lemma tauQuadF_nsmulPt_onePt (n : ℕ) :
    (tauQuadF (nsmulPt n onePt).qX, tauQuadF (nsmulPt n onePt).qY) =
      if n % 2 = 0 then ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
      else sigmaQuadF ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY) := by
  have hone_ne : onePt.qX ≠ 0 :=
    Pt.qX_ne_zero_of_Lu_ne_zero (by rw [subst_Lu_onePt]; exact Lu_ne_zero)
  induction n with
  | zero => ext <;> simp [nsmulPt, zeroPt]
  | succ n ih =>
    change (tauQuadF (addPt (nsmulPt n onePt) onePt).qX,
      tauQuadF (addPt (nsmulPt n onePt) onePt).qY) =
      if (n + 1) % 2 = 0 then ((addPt (nsmulPt n onePt) onePt).qX, (addPt (nsmulPt n onePt) onePt).qY)
      else sigmaQuadF ((addPt (nsmulPt n onePt) onePt).qX, (addPt (nsmulPt n onePt) onePt).qY)
    rw [addPt_qX, addPt_qY, tauQuadF_eulerAddQuadF, ih, tauQuadF_onePt]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, if_neg (by omega)]
      have hPQ : onePt.qX ^ 2 ≠ (nsmulPt n onePt).qX ^ 2 := by
        apply Pt.qX_sq_ne_of_Lu_ne
        · rw [subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
          intro heq
          have h0 : PowerSeries.C ((1 : K7) - (n : K7)) * Lu = 0 := by
            rw [map_sub, map_one]; linear_combination heq
          have hne : (1 : K7) - (n : K7) ≠ 0 := fun h1 => by
            have : (1 : ℕ) = n := Nat.cast_injective (sub_eq_zero.mp h1); omega
          exact C_mul_Lu_ne_zero hne h0
        · rw [subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
          intro heq
          have h0 : PowerSeries.C ((n + 1 : ℕ) : K7) * Lu = 0 := by
            rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; linear_combination heq
          exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h0
      have hX3 : onePt.qX * (nsmulPt n onePt).qY + (nsmulPt n onePt).qX * onePt.qY ≠ 0 := by
        have hadd_ne : (addPt onePt (nsmulPt n onePt)).qX ≠ 0 := by
          apply Pt.qX_ne_zero_of_Lu_ne_zero
          rw [subst_Lu_addPt, subst_Lu_onePt, subst_Lu_nsmulPt, subst_Lu_onePt]
          have heq : Lu + PowerSeries.C (n : K7) * Lu = PowerSeries.C ((n + 1 : ℕ) : K7) * Lu := by
            rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
          rw [heq]; exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        intro h0; apply hadd_ne
        change (onePt.qX * (nsmulPt n onePt).qY + (nsmulPt n onePt).qX * onePt.qY) / _ = 0
        rw [h0, zero_div]
      rw [eulerAddQuadF_comm,
        eulerAddQuadF_sigma_left (onePt.qX, onePt.qY) ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
          onePt.qcurve (nsmulPt n onePt).qcurve hone_ne hPQ (Pt.qD_ne_zero onePt (nsmulPt n onePt)) hX3,
        eulerAddQuadF_comm]
    · rw [if_neg hn, if_pos (by omega)]
      have hn_ne : (nsmulPt n onePt).qX ≠ 0 := by
        apply Pt.qX_ne_zero_of_Lu_ne_zero
        rw [subst_Lu_nsmulPt, subst_Lu_onePt]
        exact C_mul_Lu_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      exact eulerAddQuadF_sigma_both ((nsmulPt n onePt).qX, (nsmulPt n onePt).qY)
        (onePt.qX, onePt.qY) hn_ne hone_ne (Pt.qD_ne_zero (nsmulPt n onePt) onePt)

lemma tauRat_nsmulPt_of_odd {n : ℕ} (hodd : n % 2 = 1) :
    tauRat (nsmulPt n onePt).qX.c0 = ((nsmulPt n onePt).qX.c0)⁻¹ := by
  have htau := tauQuadF_nsmulPt_onePt n
  rw [if_neg (by omega)] at htau
  have hXeq : tauQuadF (nsmulPt n onePt).qX = (nsmulPt n onePt).qX⁻¹ := congrArg Prod.fst htau
  have hc1 : (nsmulPt n onePt).qX.c1 = 0 := nsmulPt_qX_c1_eq_zero_of_odd hodd
  have hqX : (nsmulPt n onePt).qX = QuadF.ofRat (nsmulPt n onePt).qX.c0 := by ext <;> simp [hc1]
  rw [hqX, tauQuadF_ofRat, QuadF.inv_ofRat] at hXeq
  exact congrArg QuadF.c0 hXeq

private noncomputable def negX_ps (f : PowerSeries K7) : PowerSeries K7 :=
  PowerSeries.mk fun n => (-1 : K7) ^ n * PowerSeries.coeff n f

private lemma negX_ps_mul (f g : PowerSeries K7) :
    negX_ps (f * g) = negX_ps f * negX_ps g := by
  apply PowerSeries.ext; intro n
  simp only [negX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [← Finset.mem_antidiagonal.mp hab, pow_add]; ring

private lemma negX_ps_of_odd {f : PowerSeries K7} (hf : isOddPS f) : negX_ps f = -f := by
  apply PowerSeries.ext; intro n
  simp only [negX_ps, PowerSeries.coeff_mk, map_neg]
  by_cases hn : n % 2 = 0
  · rw [hf n hn, mul_zero, neg_zero]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_one_mul]

private lemma negX_ps_poly (Q : Polynomial K7) :
    negX_ps (Q : PowerSeries K7) = ((Q.comp (-X) : Polynomial K7) : PowerSeries K7) := by
  apply PowerSeries.ext; intro n
  simp only [negX_ps, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  induction Q using Polynomial.induction_on' with
  | add P R ihP ihR => simp only [Polynomial.add_comp, Polynomial.coeff_add, mul_add, ihP, ihR]
  | monomial k c =>
    rw [Polynomial.monomial_comp]
    have hpow : (-X : Polynomial K7) ^ k = C ((-1 : K7) ^ k) * X ^ k := by
      rw [show (-X : Polynomial K7) = C (-1 : K7) * X by simp, mul_pow, ← map_pow]
    rw [hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_monomial, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hkn : n = k
    · subst hkn; simp [mul_comm]
    · simp [hkn, Ne.symm hkn]

/-- **Main structural theorem for multiplication-by-$p$ on $E_B$:**
for every odd prime $p$, the coprime fraction $N / D = [p](X) \in K_7(X)$ satisfies
$D(0) \neq 0$, $D \cdot [p](X) = N$, $\deg N = p^2$, $\deg D \le p^2 - 1$,
$N_{p^2} = \pm D_0$, and $D_j = (D_0 / N_{p^2}) \cdot N_{p^2 - j}$ for all $j \le p^2$. -/
theorem pt_p_poly_structure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let P := nsmulPt p onePt
    let r := P.qX.c0
    let N := r.num
    let D := r.denom
    D.eval 0 ≠ 0 ∧
    (D : PowerSeries K7) * P.X = (N : PowerSeries K7) ∧
    N.natDegree = p ^ 2 ∧
    D.natDegree ≤ p ^ 2 - 1 ∧
    (N.coeff (p ^ 2) = D.coeff 0 ∨ N.coeff (p ^ 2) = -D.coeff 0) ∧
    ∀ j ≤ p ^ 2, D.coeff j = (D.coeff 0 / N.coeff (p ^ 2)) * N.coeff (p ^ 2 - j) := by
  intro P r N D
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hodd_p2 : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hodd_p]
  have hc1 : P.qX.c1 = 0 := nsmulPt_qX_c1_eq_zero_of_odd hodd_p
  have hr_match : MatchesPS r P.X := MatchesQuadF_pure P.hX_match hc1
  obtain ⟨hD0, hDg⟩ := MatchesPS_num_denom hr_match
  have hcop : IsCoprime N D := r.isCoprime_num_denom
  have hD_ne : D ≠ 0 := r.denom_ne_zero
  have hmax_deg : max N.natDegree D.natDegree = p ^ 2 := by
    have hsq_eq : P.sqRat = algebraMap (Polynomial K7) (RatFunc K7) (N ^ 2) /
        algebraMap (Polynomial K7) (RatFunc K7) (D ^ 2) := by
      have h1 : P.sqRat = r ^ 2 := by simp only [Pt.sqRat, r, sq, QuadF.mul_c0, hc1, mul_zero, add_zero]
      rw [h1, ← RatFunc.num_div_denom r, div_pow, map_pow, map_pow]
    have hcop2 : IsCoprime (N ^ 2) (D ^ 2) := (hcop.pow_left).pow_right
    have hh1 : rfHeight P.sqRat = max (N ^ 2).natDegree (D ^ 2).natDegree := by
      rw [hsq_eq, rfHeight_div_of_isCoprime (pow_ne_zero 2 hD_ne) hcop2]
    have hh2 := rfHeight_nsmulPt_exact p
    rw [hh1, Polynomial.natDegree_pow N 2, Polynomial.natDegree_pow D 2] at hh2
    omega
  have hND_par : D.comp (-X) = D ∧ N.comp (-X) = -N := by
    have hflip := congrArg negX_ps hDg
    rw [negX_ps_mul, negX_ps_of_odd P.hX_odd, negX_ps_poly, negX_ps_poly] at hflip
    have hcross_ps : ((D.comp (-X) * (-N) : Polynomial K7) : PowerSeries K7) =
        ((N.comp (-X) * D : Polynomial K7) : PowerSeries K7) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_neg]
      calc (D.comp (-X) : PowerSeries K7) * -(N : PowerSeries K7)
          = (D.comp (-X) : PowerSeries K7) * -((D : PowerSeries K7) * P.X) := by rw [← hDg]
        _ = ((D.comp (-X) : PowerSeries K7) * -P.X) * (D : PowerSeries K7) := by ring
        _ = (N.comp (-X) : PowerSeries K7) * (D : PowerSeries K7) := by rw [hflip]
    have hcross : D.comp (-X) * (-N) = N.comp (-X) * D := Polynomial.coe_injective K7 hcross_ps
    have hD_dvd_Dm : D ∣ D.comp (-X) :=
      (hcop.symm.neg_right).dvd_of_dvd_mul_left ⟨N.comp (-X), by linear_combination hcross⟩
    have hDm_deg : (D.comp (-X)).natDegree = D.natDegree := by
      have h1 : (D.comp (-X)).natDegree ≤ D.natDegree := by
        simpa using Polynomial.natDegree_comp_le (p := D) (q := -X)
      have h2 : D.natDegree ≤ (D.comp (-X)).natDegree := by
        have hcomp : (D.comp (-X)).comp (-X) = D := by rw [Polynomial.comp_assoc]; simp
        conv_lhs => rw [← hcomp]
        simpa using Polynomial.natDegree_comp_le (p := D.comp (-X)) (q := -X)
      omega
    obtain ⟨Q, hQ⟩ := hD_dvd_Dm
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ
      have := congrArg (Polynomial.eval 0) hQ; simp [Polynomial.eval_comp] at this; exact hD0 this
    have hQ_deg : Q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [hDm_deg, Polynomial.natDegree_mul hD_ne hQ_ne] at hdeg; omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg] at hQ
    have hQ0 : Q.coeff 0 = 1 := by
      have hev := congrArg (Polynomial.eval 0) hQ
      simp only [Polynomial.eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C] at hev
      exact mul_left_cancel₀ hD0 (by linear_combination -hev)
    rw [hQ0, map_one, mul_one] at hQ
    refine ⟨hQ, ?_⟩
    have hN_eq : D * (N.comp (-X) + N) = 0 := by rw [hQ] at hcross; linear_combination -hcross
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hN_eq).resolve_left hD_ne)
  have hD_odd_zero : ∀ k, k % 2 = 1 → D.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun Q : Polynomial K7 => Q.coeff k) hND_par.1
    have hc : (D.comp (-X)).coeff k = (-1 : K7) ^ k * D.coeff k := by
      have hps := congrArg (PowerSeries.coeff k) (negX_ps_poly D)
      simpa [negX_ps] using hps.symm
    rw [hc, Odd.neg_one_pow (Nat.odd_iff.mpr hk), neg_one_mul] at h
    exact (mul_eq_zero.mp (show (2 : K7) * D.coeff k = 0 by linear_combination -h)).resolve_left two_ne_zero_K7
  have hD_deg_ne : D.natDegree ≠ p ^ 2 := by
    intro hDp
    have hlc : D.coeff (p ^ 2) ≠ 0 := by rw [← hDp]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    exact hlc (hD_odd_zero (p ^ 2) hodd_p2)
  have hN_deg : N.natDegree = p ^ 2 := by omega
  have hD_deg : D.natDegree ≤ p ^ 2 - 1 := by omega
  have htau := tauRat_nsmulPt_of_odd hodd_p
  have hN_ne : N ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hN_deg; exact pow_ne_zero 2 hp.ne_zero hN_deg.symm
  have haN_ne : algebraMap (Polynomial K7) (RatFunc K7) N ≠ 0 := fun h0 =>
    hN_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have haX_ne : aX ^ (p ^ 2) ≠ 0 := pow_ne_zero (p ^ 2) aX_ne_zero
  have hrevD_ne : revPoly (p ^ 2) D ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q : Polynomial K7 => Q.coeff (p ^ 2)) h0
    rw [coeff_revPoly, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero] at hc
    exact hD0 hc
  have harevD_ne : algebraMap (Polynomial K7) (RatFunc K7) (revPoly (p ^ 2) D) ≠ 0 := fun h0 =>
    hrevD_ne (RatFunc.algebraMap_injective K7 (h0.trans (map_zero _).symm))
  have hcross_rev : N * revPoly (p ^ 2) N = D * revPoly (p ^ 2) D := by
    apply RatFunc.algebraMap_injective K7
    simp only [map_mul]
    have hr_nd : r = algebraMap (Polynomial K7) (RatFunc K7) N /
        algebraMap (Polynomial K7) (RatFunc K7) D := (RatFunc.num_div_denom r).symm
    change tauRat r = r⁻¹ at htau
    rw [hr_nd, map_div₀, tauRat_algebraMap, tauRat_algebraMap, inv_div] at htau
    have htau_rev : evalTauPoly N / evalTauPoly D =
        algebraMap (Polynomial K7) (RatFunc K7) (revPoly (p ^ 2) N) /
        algebraMap (Polynomial K7) (RatFunc K7) (revPoly (p ^ 2) D) := by
      rw [← mul_evalTauPoly_eq_revPoly (p ^ 2) N (le_of_eq hN_deg),
          ← mul_evalTauPoly_eq_revPoly (p ^ 2) D (by omega),
          mul_div_mul_left _ _ haX_ne]
    rw [htau_rev] at htau
    have h1 := (div_eq_div_iff harevD_ne haN_ne).mp htau
    linear_combination h1
  have hN_dvd_revD : N ∣ revPoly (p ^ 2) D :=
    hcop.dvd_of_dvd_mul_left ⟨revPoly (p ^ 2) N, by linear_combination -hcross_rev⟩
  obtain ⟨Q, hQ⟩ := hN_dvd_revD
  have hrevD_deg : (revPoly (p ^ 2) D).natDegree = p ^ 2 := by
    apply le_antisymm (natDegree_revPoly_le (p ^ 2) D)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_revPoly, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    exact hD0
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hrevD_ne hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hrevD_deg, Polynomial.natDegree_mul hN_ne hQ_ne, hN_deg] at hd; omega
  set lam : K7 := Q.coeff 0
  have hQ_C : Q = C lam := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  rw [hQ_C, mul_comm] at hQ
  have hrevN_eq : revPoly (p ^ 2) N = C lam * D := by
    apply mul_left_cancel₀ hN_ne
    calc N * revPoly (p ^ 2) N = D * revPoly (p ^ 2) D := hcross_rev
      _ = D * (C lam * N) := by rw [hQ]
      _ = N * (C lam * D) := by ring
  have hrel_p : D.coeff 0 = lam * N.coeff (p ^ 2) := by
    have hc := congrArg (fun P : Polynomial K7 => P.coeff (p ^ 2)) hQ
    rw [coeff_revPoly, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_C_mul] at hc; exact hc
  have hrel_0 : N.coeff (p ^ 2) = lam * D.coeff 0 := by
    have hc := congrArg (fun P : Polynomial K7 => P.coeff 0) hrevN_eq
    rw [coeff_revPoly, if_pos (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_C_mul] at hc; exact hc
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hNp_ne : N.coeff (p ^ 2) ≠ 0 := by rw [← hN_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hN_ne
  have hNp_sq : (N.coeff (p ^ 2)) ^ 2 = (D.coeff 0) ^ 2 := by
    calc (N.coeff (p ^ 2)) ^ 2 = (lam * D.coeff 0) * N.coeff (p ^ 2) := by rw [← hrel_0]; ring
      _ = (lam * N.coeff (p ^ 2)) * D.coeff 0 := by ring
      _ = (D.coeff 0) ^ 2 := by rw [← hrel_p]; ring
  have hNp_sign : N.coeff (p ^ 2) = D.coeff 0 ∨ N.coeff (p ^ 2) = -D.coeff 0 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hNp_sq
  have hDj : ∀ j ≤ p ^ 2, D.coeff j = (D.coeff 0 / N.coeff (p ^ 2)) * N.coeff (p ^ 2 - j) := by
    intro j hj
    have hc := congrArg (fun P : Polynomial K7 => P.coeff j) hrevN_eq
    rw [coeff_revPoly, if_pos hj, Polynomial.coeff_C_mul] at hc
    have hlam : lam = N.coeff (p ^ 2) / D.coeff 0 := by rw [eq_div_iff hD0_c]; exact hrel_0.symm
    rw [hlam] at hc
    apply mul_left_cancel₀ hNp_ne
    field_simp [hD0_c, hNp_ne] at hc ⊢
    linear_combination -hc
  exact ⟨hD0, hDg, hN_deg, hD_deg, hNp_sign, hDj⟩

end Bala79727Conj3
