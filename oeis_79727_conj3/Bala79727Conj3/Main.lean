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

public import Bala79727Conj3.ClausenModP4
public import Bala79727Conj3.JacobiQuarticEndo

/-!
# Proof of Peter Bala's Conjecture 3 for OEIS A079727

For every prime $p \in \text{A003625}$ (i.e. $p \equiv 3, 5, 6 \pmod 7$), we prove:
$$
  \sum_{k=0}^{(p^2 - 1)/2} \binom{2k}{k}^3 \equiv p^2 \pmod{p^4}.
$$

For $p = 3$ the congruence is checked directly ($351225 \equiv 9 \pmod{81}$).
For $p \ge 5$, we combine:
1. `balaA_half_sq_eq_legendre_sq_mod_p4` (`ClausenModP4.lean`):
   $4^{h_2} a(h_2) \equiv \operatorname{Re}((2^{h_2} P_{h_2}(3\sqrt{-7}))^2) \pmod{p^4}$
   where $h_2 = (p^2 - 1) / 2$.
2. The Jacobi quartic formal group argument (`JacobiQuarticBase.lean`, `JacobiQuarticEndo.lean`,
   and Schur's congruence mod $p$):
   for the multiplication-by-$p$ endomorphism $g(X) = [p](X) = N(X) / D(X)$ on
   $Y^2 = 1 - 2 t_B X^2 + X^4$ ($t_B = 3\sqrt{-7}$), we show $p \mid g_k$ for all $k < p^2$,
   deduce $g_{p^2} \equiv \pm 1 \pmod{p^2}$ from the reciprocal identity $D_j = \pm N_{p^2 - j}$,
   and read $[X^{p^2}](L(g) = p L)$ modulo $p^2$ to obtain $P_{h_2}(t_B) \equiv \pm p \pmod{p^3}$,
   hence $P_{h_2}(t_B)^2 \equiv p^2 \pmod{p^4}$.
-/

@[expose] public section

namespace Bala79727Conj3

open Polynomial Finset

/-! ### Part 1: $p$-adic integrality `isPInt` and reduction `toZModM` on $K_7$ -/

/-- An element $z \in K_7 = \mathbb{Q}(\sqrt{-7})$ is $p$-integral if $z = c / d$
with $c \in \mathbb{Z}[\sqrt{-7}]$ and $d \in \mathbb{N}$ not divisible by $p$. -/
def isPInt (p : ℕ) (z : K7) : Prop :=
  ∃ (d : ℕ) (c : Z7), ¬ p ∣ d ∧ z = Z7.toK7 c / (d : K7)

private lemma natCast_ne_zero_of_not_dvd {p d : ℕ} (hd : ¬ p ∣ d) : (d : K7) ≠ 0 := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero p)
  exact Nat.cast_ne_zero.mpr hd0

lemma isPInt_of_Z7 {p : ℕ} (hp : p.Prime) (c : Z7) : isPInt p (Z7.toK7 c) :=
  ⟨1, c, hp.not_dvd_one, by simp⟩

lemma isPInt_zero {p : ℕ} (hp : p.Prime) : isPInt p 0 := by
  simpa using isPInt_of_Z7 hp 0

lemma isPInt_one {p : ℕ} (hp : p.Prime) : isPInt p 1 := by
  simpa using isPInt_of_Z7 hp 1

lemma isPInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : isPInt p (n : K7) := by
  simpa using isPInt_of_Z7 hp (n : Z7)

lemma isPInt_inv_nat {p d : ℕ} (hd : ¬ p ∣ d) : isPInt p ((d : K7)⁻¹) :=
  ⟨d, 1, hd, by simp [one_div]⟩

lemma isPInt_neg {p : ℕ} {z : K7} (hz : isPInt p z) : isPInt p (-z) := by
  rcases hz with ⟨d, c, hd, rfl⟩
  exact ⟨d, -c, hd, by simp [neg_div]⟩

lemma isPInt_add {p : ℕ} (hp : p.Prime) {z1 z2 : K7} (h1 : isPInt p z1) (h2 : isPInt p z2) :
    isPInt p (z1 + z2) := by
  rcases h1 with ⟨d1, c1, hd1, rfl⟩
  rcases h2 with ⟨d2, c2, hd2, rfl⟩
  refine ⟨d1 * d2, (d2 : Z7) * c1 + (d1 : Z7) * c2, fun hdvd => (hp.dvd_mul.mp hdvd).elim hd1 hd2, ?_⟩
  have h1ne : (d1 : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd1
  have h2ne : (d2 : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd2
  simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
  field_simp [h1ne, h2ne]

lemma isPInt_sub {p : ℕ} (hp : p.Prime) {z1 z2 : K7} (h1 : isPInt p z1) (h2 : isPInt p z2) :
    isPInt p (z1 - z2) := by
  rw [sub_eq_add_neg]; exact isPInt_add hp h1 (isPInt_neg h2)

lemma isPInt_mul {p : ℕ} (hp : p.Prime) {z1 z2 : K7} (h1 : isPInt p z1) (h2 : isPInt p z2) :
    isPInt p (z1 * z2) := by
  rcases h1 with ⟨d1, c1, hd1, rfl⟩
  rcases h2 with ⟨d2, c2, hd2, rfl⟩
  refine ⟨d1 * d2, c1 * c2, fun hdvd => (hp.dvd_mul.mp hdvd).elim hd1 hd2, ?_⟩
  simp only [map_mul, Nat.cast_mul]; ring

lemma isPInt_pow {p : ℕ} (hp : p.Prime) {z : K7} (hz : isPInt p z) (n : ℕ) :
    isPInt p (z ^ n) := by
  induction n with
  | zero => simpa using isPInt_one hp
  | succ n ih => rw [pow_succ]; exact isPInt_mul hp ih hz

lemma isPInt_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → K7)
    (hf : ∀ i ∈ s, isPInt p (f i)) : isPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isPInt_of_isHalfZ7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {z : K7} (hz : isHalfZ7 z) :
    isPInt p z := by
  rcases hz with ⟨k, c, rfl⟩
  refine ⟨2 ^ k, c, ?_, by push_cast; rfl⟩
  intro hdvd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

/-- Reduction homomorphism `toZModM` from $p$-integral elements of $K_7$ to `QuadNeg7 (ZMod m)`
for any modulus $m$ coprime to all $d$ with $p \nmid d$ (in particular $m = p$ or $m = p^k$). -/
noncomputable def toZModM (p m : ℕ) (z : K7) (hz : isPInt p z) : QuadNeg7 (ZMod m) :=
  let d := hz.choose
  let c := hz.choose_spec.choose
  QuadNeg7.map (Int.castRingHom (ZMod m)) c * QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹)

private lemma toZModM_congr {p m : ℕ} {z1 z2 : K7} (h : z1 = z2)
    (h1 : isPInt p z1) (h2 : isPInt p z2) :
    toZModM p m z1 h1 = toZModM p m z2 h2 := by
  subst h; rfl

private lemma toZModM_eq_of_eq {p m : ℕ} [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) {z : K7} (hz : isPInt p z)
    (d : ℕ) (c : Z7) (hd : ¬ p ∣ d) (heq : z = Z7.toK7 c / (d : K7)) :
    toZModM p m z hz =
      QuadNeg7.map (Int.castRingHom (ZMod m)) c * QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹) := by
  unfold toZModM
  set d1 := hz.choose
  set c1 := hz.choose_spec.choose
  have hd1 : ¬ p ∣ d1 := hz.choose_spec.choose_spec.1
  have heq1 : z = Z7.toK7 c1 / (d1 : K7) := hz.choose_spec.choose_spec.2
  have h1ne : (d1 : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd1
  have hne : (d : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd
  have hcrossK : Z7.toK7 ((d : Z7) * c1) = Z7.toK7 ((d1 : Z7) * c) := by
    simp only [map_mul, map_natCast]
    have hdiv : Z7.toK7 c1 / (d1 : K7) = Z7.toK7 c / (d : K7) := heq1.symm.trans heq
    rw [div_eq_div_iff h1ne hne] at hdiv
    linear_combination hdiv
  have hcrossZ : (d : Z7) * c1 = (d1 : Z7) * c := Z7.toK7_injective hcrossK
  have hcrossM := congrArg (QuadNeg7.map (Int.castRingHom (ZMod m))) hcrossZ
  simp only [map_mul, map_natCast] at hcrossM
  have hu1 : IsUnit (d1 : ZMod m) := (ZMod.isUnit_iff_coprime d1 m).mpr (hm d1 hd1)
  have hu : IsUnit (d : ZMod m) := (ZMod.isUnit_iff_coprime d m).mpr (hm d hd)
  have hinv1 : QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu1, map_one]
  have hinv : QuadNeg7.toQuad (ZMod m) (d : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]
  have hq1 : (d1 : QuadNeg7 (ZMod m)) = QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) := by simp
  have hq : (d : QuadNeg7 (ZMod m)) = QuadNeg7.toQuad (ZMod m) (d : ZMod m) := by simp
  rw [hq, hq1] at hcrossM
  calc QuadNeg7.map (Int.castRingHom (ZMod m)) c1 * QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹)
      = (QuadNeg7.toQuad (ZMod m) (d : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹)) *
          (QuadNeg7.map (Int.castRingHom (ZMod m)) c1 * QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹)) := by
            rw [hinv, one_mul]
    _ = (QuadNeg7.toQuad (ZMod m) (d : ZMod m) * QuadNeg7.map (Int.castRingHom (ZMod m)) c1) *
          QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹) * QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹) := by ring
    _ = (QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) * QuadNeg7.map (Int.castRingHom (ZMod m)) c) *
          QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹) * QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹) := by
            rw [hcrossM]
    _ = QuadNeg7.map (Int.castRingHom (ZMod m)) c *
          (QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹)) *
          QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹) := by ring
    _ = QuadNeg7.map (Int.castRingHom (ZMod m)) c * QuadNeg7.toQuad (ZMod m) ((d : ZMod m)⁻¹) := by
          rw [hinv1, mul_one]

private lemma coprime_of_not_dvd_prime {p : ℕ} (hp : p.Prime) :
    ∀ d, ¬ p ∣ d → Nat.Coprime d p := fun _ hd => (hp.coprime_iff_not_dvd.mpr hd).symm

private lemma coprime_of_not_dvd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∀ d, ¬ p ∣ d → Nat.Coprime d (p ^ k) := fun _ hd => ((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right k

private lemma toZModM_of_Z7 {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) (c : Z7) (hz : isPInt p (Z7.toK7 c)) :
    toZModM p m (Z7.toK7 c) hz = QuadNeg7.map (Int.castRingHom (ZMod m)) c := by
  rw [toZModM_eq_of_eq hm hz 1 c hp.not_dvd_one (by simp)]
  simp

private lemma toZModM_zero {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) (hz : isPInt p 0) :
    toZModM p m 0 hz = 0 := by
  simpa using toZModM_of_Z7 hp hm 0 (by simpa using hz)

private lemma toZModM_one {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) (hz : isPInt p 1) :
    toZModM p m 1 hz = 1 := by
  simpa using toZModM_of_Z7 hp hm 1 (by simpa using hz)

private lemma toZModM_natCast {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) (n : ℕ) (hz : isPInt p (n : K7)) :
    toZModM p m (n : K7) hz = (n : QuadNeg7 (ZMod m)) := by
  simpa using toZModM_of_Z7 hp hm (n : Z7) (by simpa using hz)

private lemma toZModM_neg {p m : ℕ} [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) {z : K7} (hz : isPInt p z) (hn : isPInt p (-z)) :
    toZModM p m (-z) hn = -toZModM p m z hz := by
  rcases hz with ⟨d, c, hd, rfl⟩
  rw [toZModM_eq_of_eq hm hn d (-c) hd (by simp [neg_div]),
      toZModM_eq_of_eq hm ⟨d, c, hd, rfl⟩ d c hd rfl, map_neg, neg_mul]

private lemma toZModM_add {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) {z1 z2 : K7}
    (h1 : isPInt p z1) (h2 : isPInt p z2) (h12 : isPInt p (z1 + z2)) :
    toZModM p m (z1 + z2) h12 = toZModM p m z1 h1 + toZModM p m z2 h2 := by
  rcases h1 with ⟨d1, c1, hd1, rfl⟩
  rcases h2 with ⟨d2, c2, hd2, rfl⟩
  have h1ne : (d1 : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd1
  have h2ne : (d2 : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd2
  have heq : Z7.toK7 c1 / (d1 : K7) + Z7.toK7 c2 / (d2 : K7) =
      Z7.toK7 ((d2 : Z7) * c1 + (d1 : Z7) * c2) / ((d1 * d2 : ℕ) : K7) := by
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]; field_simp [h1ne, h2ne]
  rw [toZModM_eq_of_eq hm h12 (d1 * d2) _ (fun hdvd => (hp.dvd_mul.mp hdvd).elim hd1 hd2) heq,
      toZModM_eq_of_eq hm ⟨d1, c1, hd1, rfl⟩ d1 c1 hd1 rfl,
      toZModM_eq_of_eq hm ⟨d2, c2, hd2, rfl⟩ d2 c2 hd2 rfl]
  have hu1 : IsUnit (d1 : ZMod m) := (ZMod.isUnit_iff_coprime d1 m).mpr (hm d1 hd1)
  have hu2 : IsUnit (d2 : ZMod m) := (ZMod.isUnit_iff_coprime d2 m).mpr (hm d2 hd2)
  have hinv_mul : ((d1 * d2 : ℕ) : ZMod m)⁻¹ = (d1 : ZMod m)⁻¹ * (d2 : ZMod m)⁻¹ := by
    rw [Nat.cast_mul]
    have hu12 : IsUnit ((d1 : ZMod m) * (d2 : ZMod m)) := hu1.mul hu2
    apply hu12.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hu12]
    symm
    calc (d1 : ZMod m) * (d2 : ZMod m) * ((d1 : ZMod m)⁻¹ * (d2 : ZMod m)⁻¹)
        = ((d1 : ZMod m) * (d1 : ZMod m)⁻¹) * ((d2 : ZMod m) * (d2 : ZMod m)⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ hu1, ZMod.mul_inv_of_unit _ hu2, mul_one]
  have hq1 : (d1 : QuadNeg7 (ZMod m)) = QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) := by simp
  have hq2 : (d2 : QuadNeg7 (ZMod m)) = QuadNeg7.toQuad (ZMod m) (d2 : ZMod m) := by simp
  have hi1 : QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu1, map_one]
  have hi2 : QuadNeg7.toQuad (ZMod m) (d2 : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d2 : ZMod m)⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu2, map_one]
  rw [hinv_mul, map_add, map_mul, map_mul, map_natCast, map_natCast, map_mul, hq1, hq2]
  calc (QuadNeg7.toQuad (ZMod m) (d2 : ZMod m) * QuadNeg7.map (Int.castRingHom (ZMod m)) c1 +
        QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) * QuadNeg7.map (Int.castRingHom (ZMod m)) c2) *
        (QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹) * QuadNeg7.toQuad (ZMod m) ((d2 : ZMod m)⁻¹))
      = QuadNeg7.map (Int.castRingHom (ZMod m)) c1 * QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹) *
          (QuadNeg7.toQuad (ZMod m) (d2 : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d2 : ZMod m)⁻¹)) +
        QuadNeg7.map (Int.castRingHom (ZMod m)) c2 * QuadNeg7.toQuad (ZMod m) ((d2 : ZMod m)⁻¹) *
          (QuadNeg7.toQuad (ZMod m) (d1 : ZMod m) * QuadNeg7.toQuad (ZMod m) ((d1 : ZMod m)⁻¹)) := by ring
    _ = _ := by rw [hi1, hi2, mul_one, mul_one]

private lemma toZModM_sub {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) {z1 z2 : K7}
    (h1 : isPInt p z1) (h2 : isPInt p z2) (h12 : isPInt p (z1 - z2)) :
    toZModM p m (z1 - z2) h12 = toZModM p m z1 h1 - toZModM p m z2 h2 := by
  have h12' : isPInt p (z1 + -z2) := by rwa [← sub_eq_add_neg]
  have h := toZModM_add hp hm h1 (isPInt_neg h2) h12'
  rw [toZModM_neg hm h2 (isPInt_neg h2)] at h
  exact (toZModM_congr (sub_eq_add_neg z1 z2) h12 h12').trans (h.trans (sub_eq_add_neg _ _).symm)

private lemma toZModM_mul {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) {z1 z2 : K7}
    (h1 : isPInt p z1) (h2 : isPInt p z2) (h12 : isPInt p (z1 * z2)) :
    toZModM p m (z1 * z2) h12 = toZModM p m z1 h1 * toZModM p m z2 h2 := by
  rcases h1 with ⟨d1, c1, hd1, rfl⟩
  rcases h2 with ⟨d2, c2, hd2, rfl⟩
  have heq : (Z7.toK7 c1 / (d1 : K7)) * (Z7.toK7 c2 / (d2 : K7)) =
      Z7.toK7 (c1 * c2) / ((d1 * d2 : ℕ) : K7) := by
    simp only [map_mul, Nat.cast_mul]; ring
  rw [toZModM_eq_of_eq hm h12 (d1 * d2) _ (fun hdvd => (hp.dvd_mul.mp hdvd).elim hd1 hd2) heq,
      toZModM_eq_of_eq hm ⟨d1, c1, hd1, rfl⟩ d1 c1 hd1 rfl,
      toZModM_eq_of_eq hm ⟨d2, c2, hd2, rfl⟩ d2 c2 hd2 rfl]
  have hu1 : IsUnit (d1 : ZMod m) := (ZMod.isUnit_iff_coprime d1 m).mpr (hm d1 hd1)
  have hu2 : IsUnit (d2 : ZMod m) := (ZMod.isUnit_iff_coprime d2 m).mpr (hm d2 hd2)
  have hinv_mul : ((d1 * d2 : ℕ) : ZMod m)⁻¹ = (d1 : ZMod m)⁻¹ * (d2 : ZMod m)⁻¹ := by
    rw [Nat.cast_mul]
    have hu12 : IsUnit ((d1 : ZMod m) * (d2 : ZMod m)) := hu1.mul hu2
    apply hu12.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hu12]
    symm
    calc (d1 : ZMod m) * (d2 : ZMod m) * ((d1 : ZMod m)⁻¹ * (d2 : ZMod m)⁻¹)
        = ((d1 : ZMod m) * (d1 : ZMod m)⁻¹) * ((d2 : ZMod m) * (d2 : ZMod m)⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ hu1, ZMod.mul_inv_of_unit _ hu2, mul_one]
  rw [hinv_mul, map_mul, map_mul]; ring

private lemma toZModM_pow {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) {z : K7} (hz : isPInt p z) (n : ℕ)
    (hzn : isPInt p (z ^ n)) :
    toZModM p m (z ^ n) hzn = (toZModM p m z hz) ^ n := by
  revert hzn
  induction n with
  | zero => intro hzn; simpa using toZModM_one hp hm (by simpa using hzn)
  | succ n ih =>
    intro hzn
    have hzn' : isPInt p (z ^ n * z) := by rwa [← pow_succ]
    have h := toZModM_mul hp hm (isPInt_pow hp hz n) hz hzn'
    rw [ih (isPInt_pow hp hz n)] at h
    exact (toZModM_congr (pow_succ z n) hzn hzn').trans (h.trans (pow_succ _ n).symm)

private lemma toZModM_sum {p m : ℕ} (hp : p.Prime) [NeZero m]
    (hm : ∀ d, ¬ p ∣ d → Nat.Coprime d m) {ι : Type*} (s : Finset ι) (f : ι → K7)
    (hf : ∀ i ∈ s, isPInt p (f i)) (hs : isPInt p (∑ i ∈ s, f i)) :
    toZModM p m (∑ i ∈ s, f i) hs = ∑ i ∈ s.attach, toZModM p m (f i.1) (hf i.1 i.2) := by
  classical
  revert hf hs
  induction s using Finset.induction_on with
  | empty => intro _ hs; simpa using toZModM_zero hp hm (by simpa using hs)
  | insert a s ha ih =>
    intro hf hs
    have hfa : isPInt p (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, isPInt p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_s : isPInt p (∑ i ∈ s, f i) := isPInt_sum hp s f hfs
    have hsum_ins : isPInt p (f a + ∑ i ∈ s, f i) := by rwa [← Finset.sum_insert ha]
    have hstep := toZModM_add hp hm hfa hsum_s hsum_ins
    have heq_lhs : toZModM p m (∑ i ∈ insert a s, f i) hs =
        toZModM p m (f a + ∑ i ∈ s, f i) hsum_ins :=
      toZModM_congr (Finset.sum_insert ha) hs hsum_ins
    rw [heq_lhs, hstep, ih hfs hsum_s]
    have hmem_a : (⟨a, Finset.mem_insert_self a s⟩ : {x // x ∈ insert a s}) ∈ (insert a s).attach :=
      Finset.mem_attach _ _
    rw [← Finset.add_sum_erase _ _ hmem_a]
    congr 1
    refine Finset.sum_bij
      (fun x _ => (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : {y // y ∈ insert a s}))
      (fun x _ => Finset.mem_erase.mpr ⟨fun h0 => ha (by
        have hx : x.1 = a := congrArg Subtype.val h0
        rw [← hx]; exact x.2), Finset.mem_attach _ _⟩)
      (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun y hy => by
        have hy_ne : y ≠ ⟨a, Finset.mem_insert_self a s⟩ := Finset.ne_of_mem_erase hy
        have hys : y.1 ∈ s := (Finset.mem_insert.mp y.2).resolve_left (fun h => hy_ne (Subtype.ext h))
        exact ⟨⟨y.1, hys⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => toZModM_congr rfl _ _)

private lemma toZModP_eq_zero_iff {p : ℕ} [Fact p.Prime] {z : K7} (hz : isPInt p z) :
    toZModM p p z hz = 0 ↔ isPInt p (z / (p : K7)) := by
  have hp : p.Prime := Fact.out
  have hm := coprime_of_not_dvd_prime hp
  rcases hz with ⟨d, c, hd, rfl⟩
  rw [toZModM_eq_of_eq hm ⟨d, c, hd, rfl⟩ d c hd rfl]
  have hu : IsUnit (d : ZMod p) := (ZMod.isUnit_iff_coprime d p).mpr (hm d hd)
  have hqu : IsUnit (QuadNeg7.toQuad (ZMod p) ((d : ZMod p)⁻¹)) :=
    (QuadNeg7.toQuad (ZMod p)).isUnit_map (isUnit_iff_ne_zero.mpr (by
      intro h0
      have h1 := ZMod.mul_inv_of_unit (d : ZMod p) hu
      rw [h0, mul_zero] at h1; exact zero_ne_one h1))
  constructor
  · intro h0
    have hc0 : QuadNeg7.map (Int.castRingHom (ZMod p)) c = 0 := hqu.mul_left_eq_zero.mp h0
    have hre : (p : ℤ) ∣ c.re := (ZMod.intCast_zmod_eq_zero_iff_dvd c.re p).mp (congrArg QuadNeg7.re hc0)
    have him : (p : ℤ) ∣ c.im := (ZMod.intCast_zmod_eq_zero_iff_dvd c.im p).mp (congrArg QuadNeg7.im hc0)
    obtain ⟨a, ha⟩ := hre
    obtain ⟨b, hb⟩ := him
    refine ⟨d, ⟨a, b⟩, hd, ?_⟩
    have hpne : (p : K7) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdne : (d : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd
    have hc_eq : Z7.toK7 c = (p : K7) * Z7.toK7 ⟨a, b⟩ := by
      ext <;> simp [Z7.toK7, ha, hb]
    rw [hc_eq]; field_simp [hpne, hdne]
  · rintro ⟨d2, c2, hd2, hdiv⟩
    have hpne : (p : K7) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdne : (d : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd
    have hd2ne : (d2 : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd2
    have hcrossK : Z7.toK7 ((d2 : Z7) * c) = Z7.toK7 ((p : Z7) * (d : Z7) * c2) := by
      simp only [map_mul, map_natCast]
      rw [div_div, div_eq_div_iff (mul_ne_zero hdne hpne) hd2ne] at hdiv
      linear_combination hdiv
    have hcrossZ : (d2 : Z7) * c = (p : Z7) * (d : Z7) * c2 := Z7.toK7_injective hcrossK
    have hcrossM := congrArg (QuadNeg7.map (Int.castRingHom (ZMod p))) hcrossZ
    simp only [map_mul, map_natCast, show (p : QuadNeg7 (ZMod p)) = 0 from by
      ext <;> simp, zero_mul] at hcrossM
    have hu2 : IsUnit (QuadNeg7.toQuad (ZMod p) (d2 : ZMod p)) :=
      (QuadNeg7.toQuad (ZMod p)).isUnit_map ((ZMod.isUnit_iff_coprime d2 p).mpr (hm d2 hd2))
    have hq2 : (d2 : QuadNeg7 (ZMod p)) = QuadNeg7.toQuad (ZMod p) (d2 : ZMod p) := by simp
    rw [hq2] at hcrossM
    rw [hu2.mul_right_eq_zero.mp hcrossM, zero_mul]

private lemma toZModM_pow_eq_zero_of_div {p k : ℕ} [Fact p.Prime] {z : K7}
    (hz : isPInt p z) (hdiv : isPInt p (z / (p : K7) ^ k)) :
    toZModM p (p ^ k) z hz = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hm := coprime_of_not_dvd_prime_pow hp k
  have hpne : ((p : K7) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hmul : z = (p : K7) ^ k * (z / (p : K7) ^ k) := by field_simp [hpne]
  have hpk_pint : isPInt p ((p : K7) ^ k) := isPInt_pow hp (isPInt_natCast hp p) k
  have h1 := toZModM_mul hp hm hpk_pint hdiv (by rwa [← hmul])
  have heq : toZModM p (p ^ k) z hz = toZModM p (p ^ k) ((p : K7) ^ k * (z / (p : K7) ^ k)) (by rwa [← hmul]) :=
    toZModM_congr hmul hz _
  rw [heq, h1, toZModM_pow hp hm (isPInt_natCast hp p) k hpk_pint, toZModM_natCast hp hm p]
  have hpk0 : ((p : QuadNeg7 (ZMod (p ^ k))) ^ k) = 0 := by
    rw [← Nat.cast_pow]
    ext
    · rw [QuadNeg7.natCast_re, ZMod.natCast_self]; rfl
    · rw [QuadNeg7.natCast_im]; rfl
  rw [hpk0, zero_mul]

private lemma isPInt_inv_of_toZModP_ne_zero {p : ℕ} [Fact p.Prime]
    (hnsq : ¬ IsSquare (-7 : ZMod p)) {z : K7} (hz : isPInt p z)
    (hne : toZModM p p z hz ≠ 0) : isPInt p z⁻¹ := by
  have hp : p.Prime := Fact.out
  have hm := coprime_of_not_dvd_prime hp
  rcases hz with ⟨d, c, hd, rfl⟩
  rw [toZModM_eq_of_eq hm ⟨d, c, hd, rfl⟩ d c hd rfl] at hne
  have hc_mod_ne : QuadNeg7.map (Int.castRingHom (ZMod p)) c ≠ 0 := fun h0 =>
    hne (by rw [h0, zero_mul])
  have hc_ne : c ≠ 0 := fun h0 => hc_mod_ne (by rw [h0, map_zero])
  set N : ℤ := c.re ^ 2 + 7 * c.im ^ 2
  have hN_pos : 0 < N := by
    have hne_or : c.re ≠ 0 ∨ c.im ≠ 0 := by
      by_contra h; push Not at h; exact hc_ne (by ext <;> simp [h.1, h.2])
    rcases hne_or with h | h <;> nlinarith [sq_nonneg c.re, sq_nonneg c.im, mul_self_pos.mpr h]
  have hN_ndvd : ¬ p ∣ N.toNat := by
    intro hdvd
    have hNz : (N : ZMod p) = 0 := by
      rw [← Int.toNat_of_nonneg (le_of_lt hN_pos), Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    set cm : QuadNeg7 (ZMod p) := QuadNeg7.map (Int.castRingHom (ZMod p)) c
    have hmul0 : cm * QuadNeg7.conj (ZMod p) cm = 0 := by
      ext
      · simp only [QuadNeg7.mul_re, QuadNeg7.conj_re, QuadNeg7.conj_im, QuadNeg7.zero_re, cm,
          QuadNeg7.map_re, QuadNeg7.map_im, Int.coe_castRingHom]
        have hN' : ((c.re : ZMod p) ^ 2 + 7 * (c.im : ZMod p) ^ 2) = 0 := by
          simpa [N] using hNz
        linear_combination hN'
      · simp only [QuadNeg7.mul_im, QuadNeg7.conj_re, QuadNeg7.conj_im, QuadNeg7.zero_im]; ring
    rcases QuadNeg7.mul_eq_zero_of_not_isSquare p hnsq hmul0 with h1 | h2
    · exact hc_mod_ne h1
    · exact hc_mod_ne (by
        ext
        · simpa using congrArg QuadNeg7.re h2
        · exact neg_eq_zero.mp (by simpa using congrArg QuadNeg7.im h2))
  refine ⟨N.toNat, ⟨(d : ℤ) * c.re, -(d : ℤ) * c.im⟩, hN_ndvd, ?_⟩
  have hN_cast : ((N.toNat : ℕ) : ℚ) = (c.re : ℚ) ^ 2 + 7 * (c.im : ℚ) ^ 2 := by
    have : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg (le_of_lt hN_pos)
    have hq := congrArg (Int.cast : ℤ → ℚ) this
    push_cast [N] at hq; exact hq
  have hdne : (d : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hd
  have hNne : (N.toNat : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hN_ndvd
  have hcK_ne : Z7.toK7 c ≠ 0 := fun h0 => hc_ne (Z7.toK7_injective (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ (div_ne_zero hcK_ne hdne)
  rw [mul_inv_cancel₀ (div_ne_zero hcK_ne hdne)]
  have hnum : Z7.toK7 c * Z7.toK7 ⟨(d : ℤ) * c.re, -(d : ℤ) * c.im⟩ = (d : K7) * (N.toNat : K7) := by
    ext
    · simp only [QuadNeg7.mul_re, Z7.toK7_re, Z7.toK7_im, Int.cast_mul, Int.cast_neg,
        Int.cast_natCast, QuadNeg7.natCast_re, QuadNeg7.natCast_im, mul_zero, sub_zero, hN_cast]; ring
    · simp only [QuadNeg7.mul_im, Z7.toK7_re, Z7.toK7_im, Int.cast_mul, Int.cast_neg,
        Int.cast_natCast, QuadNeg7.natCast_re, QuadNeg7.natCast_im, mul_zero, zero_mul, add_zero]; ring
  symm
  calc Z7.toK7 c / (d : K7) * (Z7.toK7 ⟨(d : ℤ) * c.re, -(d : ℤ) * c.im⟩ / (N.toNat : K7))
      = (Z7.toK7 c * Z7.toK7 ⟨(d : ℤ) * c.re, -(d : ℤ) * c.im⟩) / ((d : K7) * (N.toNat : K7)) := by ring
    _ = ((d : K7) * (N.toNat : K7)) / ((d : K7) * (N.toNat : K7)) := by rw [hnum]
    _ = 1 := div_self (mul_ne_zero hdne hNne)

private lemma nat_factor_prime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ (e r : ℕ), ¬ p ∣ r ∧ n = p ^ e * r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by nlinarith [hp.two_le]
      have hm_lt : m < n := by nlinarith [hp.two_le]
      obtain ⟨e, r, hr, hmr⟩ := ih m hm_lt hm_pos
      refine ⟨e + 1, r, hr, ?_⟩
      rw [hm, hmr, pow_succ']; ring
    · exact ⟨0, n, hdvd, by simp⟩

/-- Exact $p$-adic factorization of any nonzero element of $K_7$. -/
private lemma K7_factor_p {p : ℕ} [Fact p.Prime] {z : K7} (hz : z ≠ 0) :
    ∃ (v : ℤ) (u : K7) (hu : isPInt p u), toZModM p p u hu ≠ 0 ∧ z = (p : K7) ^ v * u := by
  have hp : p.Prime := Fact.out
  have hm := coprime_of_not_dvd_prime hp
  set m : ℕ := z.re.den * z.im.den
  have hm_pos : 0 < m := Nat.mul_pos z.re.den_pos z.im.den_pos
  set c : Z7 := ⟨z.re.num * (z.im.den : ℤ), z.im.num * (z.re.den : ℤ)⟩
  have hz_eq : z = Z7.toK7 c / (m : K7) := by
    have hmne : (m : K7) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
    rw [eq_div_iff hmne]
    ext
    · simp only [QuadNeg7.mul_re, QuadNeg7.natCast_re, QuadNeg7.natCast_im, mul_zero, sub_zero,
        Z7.toK7_re, c, m, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_mul]
      have h1 : z.re * (z.re.den : ℚ) = (z.re.num : ℚ) := Rat.mul_den_eq_num z.re
      linear_combination (z.im.den : ℚ) * h1
    · simp only [QuadNeg7.mul_im, QuadNeg7.natCast_re, QuadNeg7.natCast_im, mul_zero, zero_add,
        Z7.toK7_im, c, m, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_mul]
      have h2 : z.im * (z.im.den : ℚ) = (z.im.num : ℚ) := Rat.mul_den_eq_num z.im
      linear_combination (z.re.den : ℚ) * h2
  have hc_ne : c ≠ 0 := fun h0 => hz (by rw [hz_eq, h0, map_zero, zero_div])
  set g : ℕ := Nat.gcd c.re.natAbs c.im.natAbs
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have ⟨h1, h2⟩ := Nat.gcd_eq_zero_iff.mp hg0
    exact hc_ne (by ext <;> simp [Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2])
  obtain ⟨e1, g', hg'_ndvd, hg_eq⟩ := nat_factor_prime hp g hg_pos
  obtain ⟨e2, m', hm'_ndvd, hm_eq⟩ := nat_factor_prime hp m hm_pos
  have hpe1_re : (p : ℤ) ^ e1 ∣ c.re := by
    have h1 : p ^ e1 ∣ c.re.natAbs := dvd_trans ⟨g', hg_eq⟩ (Nat.gcd_dvd_left _ _)
    exact_mod_cast Int.natCast_dvd.mpr h1
  have hpe1_im : (p : ℤ) ^ e1 ∣ c.im := by
    have h1 : p ^ e1 ∣ c.im.natAbs := dvd_trans ⟨g', hg_eq⟩ (Nat.gcd_dvd_right _ _)
    exact_mod_cast Int.natCast_dvd.mpr h1
  obtain ⟨a', ha'⟩ := hpe1_re
  obtain ⟨b', hb'⟩ := hpe1_im
  set c' : Z7 := ⟨a', b'⟩
  have hc_fac : c = (p : Z7) ^ e1 * c' := by
    rw [← Nat.cast_pow]
    ext
    · rw [QuadNeg7.mul_re, QuadNeg7.natCast_re, QuadNeg7.natCast_im, ha']
      simp [c']
    · rw [QuadNeg7.mul_im, QuadNeg7.natCast_re, QuadNeg7.natCast_im, hb']
      simp [c']
  set u : K7 := Z7.toK7 c' / (m' : K7)
  have hu : isPInt p u := ⟨m', c', hm'_ndvd, rfl⟩
  have hu_ne : toZModM p p u hu ≠ 0 := by
    rw [toZModM_eq_of_eq hm hu m' c' hm'_ndvd rfl]
    intro h0
    have hqu : IsUnit (QuadNeg7.toQuad (ZMod p) ((m' : ZMod p)⁻¹)) :=
      (QuadNeg7.toQuad (ZMod p)).isUnit_map (isUnit_iff_ne_zero.mpr (by
        intro h0'
        have hu1 := (ZMod.isUnit_iff_coprime m' p).mpr (hm m' hm'_ndvd)
        have h1 := ZMod.mul_inv_of_unit (m' : ZMod p) hu1
        rw [h0', mul_zero] at h1; exact zero_ne_one h1))
    have hc'0 : QuadNeg7.map (Int.castRingHom (ZMod p)) c' = 0 := hqu.mul_left_eq_zero.mp h0
    have hpa : (p : ℤ) ∣ a' := (ZMod.intCast_zmod_eq_zero_iff_dvd a' p).mp (congrArg QuadNeg7.re hc'0)
    have hpb : (p : ℤ) ∣ b' := (ZMod.intCast_zmod_eq_zero_iff_dvd b' p).mp (congrArg QuadNeg7.im hc'0)
    have hpa_n : p ∣ a'.natAbs := Int.natCast_dvd.mp hpa
    have hpb_n : p ∣ b'.natAbs := Int.natCast_dvd.mp hpb
    have hpe1_dvd_re : p ^ e1 * p ∣ c.re.natAbs := by
      rw [ha', Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact mul_dvd_mul_left _ hpa_n
    have hpe1_dvd_im : p ^ e1 * p ∣ c.im.natAbs := by
      rw [hb', Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact mul_dvd_mul_left _ hpb_n
    have hpe1_dvd_g : p ^ e1 * p ∣ p ^ e1 * g' := hg_eq ▸ Nat.dvd_gcd hpe1_dvd_re hpe1_dvd_im
    exact hg'_ndvd ((mul_dvd_mul_iff_left (pow_ne_zero e1 hp.ne_zero)).mp hpe1_dvd_g)
  refine ⟨(e1 : ℤ) - (e2 : ℤ), u, hu, hu_ne, ?_⟩
  have hpne : (p : K7) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hm'ne : (m' : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hm'_ndvd
  rw [hz_eq, hc_fac, hm_eq, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow,
    zpow_sub₀ hpne, zpow_natCast, zpow_natCast]
  simp only [u]; field_simp [hpne, hm'ne]

/-! ### Part 2: Schur's congruence mod $p$: $P_{qp + h}(3\sqrt{-7}) \equiv 0 \pmod p$ -/

private lemma poly_pow_prime_coeff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (P : Polynomial R) (m : ℕ) :
    (P ^ p).coeff m = if p ∣ m then (P.coeff (m / p)) ^ p else 0 := by
  have hp : p.Prime := Fact.out
  induction P using Polynomial.induction_on' with
  | add P1 P2 ih1 ih2 =>
    rw [add_pow_char, Polynomial.coeff_add, ih1, ih2]
    split_ifs
    · rw [Polynomial.coeff_add, add_pow_char]
    · simp
  | monomial n c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    by_cases hnm : n * p = m
    · subst hnm
      rw [if_pos rfl, if_pos (dvd_mul_left p n), Nat.mul_div_cancel n hp.pos,
        Polynomial.coeff_monomial, if_pos rfl]
    · rw [if_neg hnm]
      split_ifs with hdvd
      · have hne : n ≠ m / p := fun h => hnm (by rw [h, Nat.div_mul_cancel hdvd])
        rw [Polynomial.coeff_monomial, if_neg hne, zero_pow hp.ne_zero]
      · rfl

private lemma ps_pow_coeff_congr {R : Type*} [CommRing R] (m : ℕ) {f g : PowerSeries R}
    (hfg : ∀ j ≤ m, PowerSeries.coeff j f = PowerSeries.coeff j g) :
    ∀ k j, j ≤ m → PowerSeries.coeff j (f ^ k) = PowerSeries.coeff j (g ^ k) := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [ih ab.1 (by omega), hfg ab.2 (by omega)]

private lemma ps_pow_prime_coeff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (f ^ p) = if p ∣ m then (PowerSeries.coeff (m / p) f) ^ p else 0 := by
  set P : Polynomial R := f.trunc (m + 1)
  have hfg : ∀ j ≤ m, PowerSeries.coeff j f = PowerSeries.coeff j (P : PowerSeries R) := by
    intro j hj
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega)]
  rw [ps_pow_coeff_congr m hfg p m (le_refl m)]
  have hpow : ((P : PowerSeries R) ^ p) = ((P ^ p : Polynomial R) : PowerSeries R) := by
    rw [Polynomial.coe_pow]
  rw [hpow, Polynomial.coeff_coe, poly_pow_prime_coeff]
  split_ifs with hdvd
  · have hdiv_le : m / p ≤ m := Nat.div_le_self m p
    rw [← Polynomial.coeff_coe, ← hfg (m / p) hdiv_le]
  · rfl

/-- Schur's congruence at $t_B = 3\sqrt{-7}$: for every inert odd prime $p$ and all $q \in \mathbb{N}$,
$P_{qp + (p-1)/2}(t_B) \equiv 0 \pmod p$. -/
private lemma toZModP_Pcoeff_schur_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hleg : legendreSym p (-7) = -1) (q : ℕ) :
    toZModM p p (Pcoeff (q * p + p / 2))
      (isPInt_of_isHalfZ7 Fact.out hp2 (isHalfZ7_Pcoeff _)) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hm := coprime_of_not_dvd_prime hp
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  set R := QuadNeg7 (ZMod p)
  have : CharP R p := QuadNeg7.charP_quadNeg7 p
  have hpintP : ∀ n, isPInt p (Pcoeff n) := fun n => isPInt_of_isHalfZ7 hp hp2 (isHalfZ7_Pcoeff n)
  -- Step 1: P_h(t_B) ≡ 0 (mod p) from intLegendre_eval_3sqrtNeg7_eq_zero!
  have hPh_zero : toZModM p p (Pcoeff h) (hpintP h) = 0 := by
    have hZ : Z7.toK7 ((intLegendre h).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩) =
        ((2 : ℕ) : K7) ^ h * Pcoeff h := by simpa using intLegendre_eval_Z7_eq h
    have hL : toZModM p p (((2 : ℕ) : K7) ^ h * Pcoeff h)
        (isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp 2) h) (hpintP h)) = 0 := by
      have heq : toZModM p p (((2 : ℕ) : K7) ^ h * Pcoeff h)
          (isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp 2) h) (hpintP h)) =
          toZModM p p (Z7.toK7 ((intLegendre h).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩))
            (isPInt_of_Z7 hp _) := toZModM_congr hZ.symm _ _
      rw [heq, toZModM_of_Z7 hp hm]
      have hhom : (QuadNeg7.map (Int.castRingHom (ZMod p))).comp (QuadNeg7.toQuad ℤ) =
          (QuadNeg7.toQuad (ZMod p)).comp (Int.castRingHom (ZMod p)) := RingHom.ext_int _ _
      rw [Polynomial.hom_eval₂, hhom]
      have hY : QuadNeg7.map (Int.castRingHom (ZMod p)) (⟨0, 3⟩ : Z7) = (⟨0, 3⟩ : R) := by
        ext <;> simp
      rw [hY]
      exact intLegendre_eval_3sqrtNeg7_eq_zero p hp2 hleg
    rw [toZModM_mul hp hm (isPInt_pow hp (isPInt_natCast hp 2) h) (hpintP h),
      toZModM_pow hp hm (isPInt_natCast hp 2) h, toZModM_natCast hp hm 2] at hL
    simp only [Nat.cast_ofNat] at hL
    have hu2 : IsUnit ((2 : R) ^ h) := by
      have h2u : IsUnit (2 : ZMod p) :=
        (ZMod.isUnit_iff_coprime 2 p).mpr (hm 2 (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)))
      have hq2 : (2 : R) = QuadNeg7.toQuad (ZMod p) (2 : ZMod p) := (map_ofNat _ 2).symm
      rw [hq2]; exact ((QuadNeg7.toQuad (ZMod p)).isUnit_map h2u).pow h
    exact hu2.mul_right_eq_zero.mp hL
  -- Step 2: Project (1 - 2 t_B X + X^2) * F(X)^2 = 1 to PowerSeries R!
  set Fbar : PowerSeries R := PowerSeries.mk fun n => toZModM p p (Pcoeff n) (hpintP n)
  set Qpoly : Polynomial R := 1 - C (2 * (⟨0, 3⟩ : R)) * X + X ^ 2
  set Qbar : PowerSeries R := (Qpoly : PowerSeries R)
  have hQF2 : Qbar * Fbar ^ 2 = 1 := by
    have hgen := legendre_gen_sq tBK7
    set FK : PowerSeries K7 := PowerSeries.mk fun n => Pcoeff n
    set QK : PowerSeries K7 := 1 - PowerSeries.C (2 * tBK7) * PowerSeries.X + PowerSeries.X ^ 2
    have htB_pint : isPInt p (2 * tBK7) :=
      isPInt_of_isHalfZ7 hp hp2 (isHalfZ7_mul (isHalfZ7_natCast 2) isHalfZ7_tBK7)
    have hpint_QK : ∀ j, isPInt p (PowerSeries.coeff j QK) := by
      intro j
      rcases j with _ | _ | _ | j
      · simpa [QK] using isPInt_one hp
      · simpa [QK, PowerSeries.coeff_X_pow] using isPInt_neg htB_pint
      · simpa [QK, PowerSeries.coeff_X_pow] using isPInt_one hp
      · simpa [QK, PowerSeries.coeff_X_pow] using isPInt_zero hp
    have hQK_bar : ∀ j, toZModM p p (PowerSeries.coeff j QK) (hpint_QK j) = PowerSeries.coeff j Qbar := by
      intro j
      have hQbar_eq : Qbar = 1 - PowerSeries.C (2 * (⟨0, 3⟩ : R)) * PowerSeries.X + PowerSeries.X ^ 2 := by
        simp [Qbar, Qpoly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
          Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
      rw [hQbar_eq]
      have htB_mod : toZModM p p (2 * tBK7) htB_pint = 2 * (⟨0, 3⟩ : R) := by
        have h1 : 2 * tBK7 = Z7.toK7 ⟨0, 6⟩ := by
          ext
          · simp [Z7.toK7, tBK7]
          · simp [Z7.toK7, tBK7]; norm_num
        have h2 : toZModM p p (2 * tBK7) htB_pint = toZModM p p (Z7.toK7 ⟨0, 6⟩) (isPInt_of_Z7 hp _) :=
          toZModM_congr h1 _ _
        rw [h2, toZModM_of_Z7 hp hm,
          show (2 : R) = QuadNeg7.toQuad (ZMod p) 2 from (map_ofNat _ 2).symm]
        ext
        · simp [QuadNeg7.toQuad]
        · simp [QuadNeg7.toQuad]; norm_num
      rcases j with _ | _ | _ | j
      · have h0 : PowerSeries.coeff 0 QK = 1 := by simp [QK]
        have hbar0 : PowerSeries.coeff 0 (1 - PowerSeries.C (2 * (⟨0, 3⟩ : R)) * PowerSeries.X + PowerSeries.X ^ 2) = 1 := by simp
        rw [hbar0]; exact (toZModM_congr h0 (hpint_QK 0) (isPInt_one hp)).trans (toZModM_one hp hm _)
      · have h1 : PowerSeries.coeff 1 QK = -(2 * tBK7) := by simp [QK, PowerSeries.coeff_X_pow]
        have hbar1 : PowerSeries.coeff 1 (1 - PowerSeries.C (2 * (⟨0, 3⟩ : R)) * PowerSeries.X + PowerSeries.X ^ 2) = -(2 * (⟨0, 3⟩ : R)) := by
          simp [PowerSeries.coeff_X_pow]
        rw [hbar1, ← htB_mod, ← toZModM_neg hm htB_pint (isPInt_neg htB_pint)]
        exact toZModM_congr h1 _ _
      · have h2 : PowerSeries.coeff 2 QK = 1 := by simp [QK, PowerSeries.coeff_X_pow]
        have hbar2 : PowerSeries.coeff 2 (1 - PowerSeries.C (2 * (⟨0, 3⟩ : R)) * PowerSeries.X + PowerSeries.X ^ 2) = 1 := by
          simp [PowerSeries.coeff_X_pow]
        rw [hbar2]; exact (toZModM_congr h2 (hpint_QK 2) (isPInt_one hp)).trans (toZModM_one hp hm _)
      · have h3 : PowerSeries.coeff (j + 3) QK = 0 := by simp [QK, PowerSeries.coeff_X_pow]
        have hbar3 : PowerSeries.coeff (j + 3) (1 - PowerSeries.C (2 * (⟨0, 3⟩ : R)) * PowerSeries.X + PowerSeries.X ^ 2) = 0 := by
          simp [PowerSeries.coeff_X_pow]
        rw [hbar3]; exact (toZModM_congr h3 (hpint_QK (j + 3)) (isPInt_zero hp)).trans (toZModM_zero hp hm _)
    have hpint_FK : ∀ j, isPInt p (PowerSeries.coeff j FK) := fun j => by simp [FK, hpintP]
    have hpint_FK2 : ∀ j, isPInt p (PowerSeries.coeff j (FK ^ 2)) := fun j => by
      rw [sq, PowerSeries.coeff_mul]
      exact isPInt_sum hp _ _ (fun ab _ => isPInt_mul hp (hpint_FK ab.1) (hpint_FK ab.2))
    have hFK2_bar : ∀ j, toZModM p p (PowerSeries.coeff j (FK ^ 2)) (hpint_FK2 j) =
        PowerSeries.coeff j (Fbar ^ 2) := by
      intro j
      have hsq : PowerSeries.coeff j (FK ^ 2) =
          ∑ ab ∈ Finset.antidiagonal j, PowerSeries.coeff ab.1 FK * PowerSeries.coeff ab.2 FK := by
        rw [sq, PowerSeries.coeff_mul]
      have hsum_eq := toZModM_sum hp hm (Finset.antidiagonal j)
        (fun ab => PowerSeries.coeff ab.1 FK * PowerSeries.coeff ab.2 FK)
        (fun ab _ => isPInt_mul hp (hpint_FK ab.1) (hpint_FK ab.2)) (by rw [← hsq]; exact hpint_FK2 j)
      have hcast : toZModM p p (PowerSeries.coeff j (FK ^ 2)) (hpint_FK2 j) =
          toZModM p p (∑ ab ∈ Finset.antidiagonal j, PowerSeries.coeff ab.1 FK * PowerSeries.coeff ab.2 FK)
            (by rw [← hsq]; exact hpint_FK2 j) := toZModM_congr hsq _ _
      rw [hcast, hsum_eq, sq, PowerSeries.coeff_mul]
      rw [← Finset.sum_attach (Finset.antidiagonal j)]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [toZModM_mul hp hm (hpint_FK ab.1.1) (hpint_FK ab.1.2)]
      simp [FK, Fbar]
    apply PowerSeries.ext; intro n
    have hcoeff_gen := congrArg (PowerSeries.coeff n) hgen
    have hprod_eq : PowerSeries.coeff n (QK * FK ^ 2) =
        ∑ ab ∈ Finset.antidiagonal n, PowerSeries.coeff ab.1 QK * PowerSeries.coeff ab.2 (FK ^ 2) :=
      PowerSeries.coeff_mul _ _ _
    have hpint_prod : isPInt p (PowerSeries.coeff n (QK * FK ^ 2)) := by
      rw [hprod_eq]; exact isPInt_sum hp _ _ (fun ab _ => isPInt_mul hp (hpint_QK ab.1) (hpint_FK2 ab.2))
    have hsum_eq := toZModM_sum hp hm (Finset.antidiagonal n)
      (fun ab => PowerSeries.coeff ab.1 QK * PowerSeries.coeff ab.2 (FK ^ 2))
      (fun ab _ => isPInt_mul hp (hpint_QK ab.1) (hpint_FK2 ab.2)) (by rw [← hprod_eq]; exact hpint_prod)
    have hlhs : PowerSeries.coeff n (Qbar * Fbar ^ 2) =
        toZModM p p (PowerSeries.coeff n (QK * FK ^ 2)) hpint_prod := by
      have hcast : toZModM p p (PowerSeries.coeff n (QK * FK ^ 2)) hpint_prod =
          toZModM p p (∑ ab ∈ Finset.antidiagonal n, PowerSeries.coeff ab.1 QK * PowerSeries.coeff ab.2 (FK ^ 2))
            (by rw [← hprod_eq]; exact hpint_prod) := toZModM_congr hprod_eq _ _
      rw [hcast, hsum_eq, PowerSeries.coeff_mul, ← Finset.sum_attach (Finset.antidiagonal n)]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [toZModM_mul hp hm (hpint_QK ab.1.1) (hpint_FK2 ab.1.2), hQK_bar, hFK2_bar]
    rw [hlhs]
    have h1n : PowerSeries.coeff n (QK * FK ^ 2) = PowerSeries.coeff n (1 : PowerSeries K7) := hcoeff_gen
    cases n with
    | zero =>
      have h10 : PowerSeries.coeff 0 (QK * FK ^ 2) = 1 := by simpa using h1n
      rw [PowerSeries.coeff_one, if_pos rfl]
      exact (toZModM_congr h10 hpint_prod (isPInt_one hp)).trans (toZModM_one hp hm _)
    | succ m =>
      have h1m : PowerSeries.coeff (m + 1) (QK * FK ^ 2) = 0 := by simpa using h1n
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
      exact (toZModM_congr h1m hpint_prod (isPInt_zero hp)).trans (toZModM_zero hp hm _)
  -- Step 3: Fbar = Qbar ^ h * Fbar ^ p!
  have hF_fac : Fbar = Qbar ^ h * Fbar ^ p := by
    calc Fbar = Fbar * (Qbar * Fbar ^ 2) ^ h := by rw [hQF2, one_pow, mul_one]
      _ = Qbar ^ h * Fbar ^ (2 * h + 1) := by rw [mul_pow, ← pow_mul, pow_succ]; ring
      _ = Qbar ^ h * Fbar ^ p := by rw [h2h]
  -- Step 4: deg (Qpoly ^ h) ≤ 2 * h = p - 1 < p, so extract [X^(q*p + h)]!
  have hQdeg : (Qpoly ^ h).natDegree < p := by
    have h1 : Qpoly.natDegree ≤ 2 := by
      unfold Qpoly
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (Polynomial.natDegree_X_pow_le 2))
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le (by decide))
    have h2 := Polynomial.natDegree_pow_le (p := Qpoly) (n := h)
    have h3 : h * Qpoly.natDegree ≤ h * 2 := Nat.mul_le_mul_left h h1
    omega
  have hQ_coeff_zero : ∀ a ≥ p, PowerSeries.coeff a (Qbar ^ h) = 0 := by
    intro a ha
    have hpow : Qbar ^ h = ((Qpoly ^ h : Polynomial R) : PowerSeries R) := by
      simp only [Qbar, Polynomial.coe_pow]
    rw [hpow, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_split : ∀ m : ℕ, PowerSeries.coeff (m * p + h) Fbar =
      PowerSeries.coeff h (Qbar ^ h) * (PowerSeries.coeff m Fbar) ^ p := by
    intro m
    conv_lhs => rw [hF_fac, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (h, m * p)]
    · rw [ps_pow_prime_coeff (p := p), if_pos (dvd_mul_left p m), Nat.mul_div_cancel m hp.pos]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha : ab.1 ≥ p
      · rw [hQ_coeff_zero ab.1 ha, zero_mul]
      · rw [ps_pow_prime_coeff (p := p)]
        split_ifs with hdvd
        · exfalso
          obtain ⟨t, ht⟩ := hdvd
          have hmod1 : (ab.1 + p * t) % p = (m * p + h) % p := by rw [← ht, hsum]
          rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : ab.1 < p),
            Nat.mod_eq_of_lt (by omega : h < p)] at hmod1
          apply hne; ext <;> dsimp <;> omega
        · rw [mul_zero]
    · intro hmem; exfalso; exact hmem (Finset.mem_antidiagonal.mpr (by ring))
  have h0 := hcoeff_split 0
  have hF0 : PowerSeries.coeff 0 Fbar = 1 := by
    simp only [Fbar, PowerSeries.coeff_mk]
    exact (toZModM_congr Pcoeff_zero (hpintP 0) (isPInt_one hp)).trans (toZModM_one hp hm _)
  rw [zero_mul, zero_add, hF0, one_pow, mul_one] at h0
  have hQh_zero : PowerSeries.coeff h (Qbar ^ h) = 0 := by
    rw [← h0]; simpa [Fbar] using hPh_zero
  have hq := hcoeff_split q
  rw [hQh_zero, zero_mul] at hq
  simpa [Fbar] using hq

/-! ### Part 3: Supercongruence $P_{(p^2 - 1)/2}(3\sqrt{-7}) \equiv \pm p \pmod{p^3}$ and Climax -/

private lemma coeff_pow_div_p_pow {p : ℕ} [Fact p.Prime] {g : PowerSeries K7}
    (hg0 : PowerSeries.constantCoeff g = 0) (K : ℕ)
    (hg_div : ∀ k < K, isPInt p (PowerSeries.coeff k g / (p : K7))) :
    ∀ d ≥ 1, ∀ m, m < K + d - 1 → isPInt p (PowerSeries.coeff m (g ^ d) / (p : K7) ^ d) := by
  have hp : p.Prime := Fact.out
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    intro m hm
    cases d with
    | zero =>
      rw [zero_add, pow_one, pow_one]
      exact hg_div m (by omega)
    | succ d =>
      rw [pow_succ' g (d + 1), PowerSeries.coeff_mul, Finset.sum_div]
      apply isPInt_sum hp
      intro ab hab
      have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      cases ha : ab.1 with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_mul, zero_div]
        exact isPInt_zero hp
      | succ a =>
        by_cases hb : ab.2 < d + 1
        · rw [coeff_pow_eq_zero_of_lt hg0 (d + 1) ab.2 hb, mul_zero, zero_div]
          exact isPInt_zero hp
        · have hsplit : (PowerSeries.coeff (a + 1) g * PowerSeries.coeff ab.2 (g ^ (d + 1))) /
              (p : K7) ^ (d + 2) =
              (PowerSeries.coeff (a + 1) g / (p : K7)) *
              (PowerSeries.coeff ab.2 (g ^ (d + 1)) / (p : K7) ^ (d + 1)) := by
            rw [pow_succ' (p : K7) (d + 1), mul_div_mul_comm]
          rw [hsplit]
          exact isPInt_mul hp (hg_div (a + 1) (by omega)) (ih (by omega) ab.2 (by omega))

/-- For every prime $p \ge 5$ with $p \equiv 3, 5, 6 \pmod 7$,
$P_{(p^2 - 1)/2}(3\sqrt{-7})^2 \equiv p^2 \pmod{p^4}$ in `QuadNeg7 (ZMod (p ^ 4))`. -/
theorem legendre_half_sq_sq_mod_p4 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    let h2 := (p ^ 2 - 1) / 2
    let inv2 : ZMod (p ^ 4) := (2 : ZMod (p ^ 4))⁻¹
    let inv2Q : QuadNeg7 (ZMod (p ^ 4)) := QuadNeg7.toQuad (ZMod (p ^ 4)) inv2
    let tB : QuadNeg7 (ZMod (p ^ 4)) := ⟨0, 3⟩
    (inv2Q ^ h2 * (intLegendre h2).eval₂ (Int.castRingHom (QuadNeg7 (ZMod (p ^ 4)))) tB) ^ 2 =
      QuadNeg7.toQuad (ZMod (p ^ 4)) ((p : ZMod (p ^ 4)) ^ 2) := by
  intro h2 inv2 inv2Q tB
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hleg : legendreSym p (-7) = -1 := legendreSym_neg7_of_mod7 hp5 hp7
  have hnsq : ¬ IsSquare (-7 : ZMod p) := by simpa using (legendreSym.eq_neg_one_iff p).mp hleg
  have hm1 := coprime_of_not_dvd_prime hp
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have hm4 := coprime_of_not_dvd_prime_pow hp 4
  have hpne : (p : K7) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set P := nsmulPt p onePt
  set g : PowerSeries K7 := P.X
  have hsub_g : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero P.hX0
  have hLu_g : PowerSeries.subst g Lu = PowerSeries.C (p : K7) * Lu := by
    simpa [P, g, subst_Lu_onePt] using subst_Lu_nsmulPt p onePt
  have hpint_P : ∀ n, isPInt p (Pcoeff n) := fun n =>
    isPInt_of_isHalfZ7 hp hp2 (isHalfZ7_Pcoeff n)
  have hpint_LuDeriv : ∀ n, isPInt p (PowerSeries.coeff n LuDeriv) := fun n =>
    isPInt_of_isHalfZ7 hp hp2 (isHalfZ7PS_LuDeriv n)
  have hpint_g_pow : ∀ d n, isPInt p (PowerSeries.coeff n (g ^ d)) := fun d n =>
    isPInt_of_isHalfZ7 hp hp2 (isHalfZ7PS_pow P.hX_half d n)
  have hpint_subst_LuDeriv : ∀ n, isPInt p (PowerSeries.coeff n (PowerSeries.subst g LuDeriv)) := by
    intro n
    rw [PowerSeries.coeff_subst' hsub_g]
    have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d LuDeriv • PowerSeries.coeff n (g ^ d) =
        ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d LuDeriv * PowerSeries.coeff n (g ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun _ _ => rfl
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hd (by rw [coeff_pow_eq_zero_of_lt P.hX0 d n (by omega), smul_zero])
    rw [hfin]
    exact isPInt_sum hp _ _ (fun d _ => isPInt_mul hp (hpint_LuDeriv d) (hpint_g_pow d n))
  -- Step 1: Strong induction — for all k < p^2, p ∣ coeff k g!
  have hg_div_p : ∀ k < p ^ 2, isPInt p (PowerSeries.coeff k g / (p : K7)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkp2
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, P.hX0, zero_div]
        exact isPInt_zero hp
      | succ k' =>
        by_cases hpdvd : p ∣ k' + 1
        · -- Subcase 1b: p ∣ k' + 1! Write k' + 1 = m * p with 1 ≤ m < p.
          obtain ⟨m, hm_eq⟩ := hpdvd
          have hm_pos : 0 < m := by nlinarith
          have hm_lt : m < p := by nlinarith
          by_cases hm_ev : m % 2 = 0
          · have hk_ev : (k' + 1) % 2 = 0 := by rw [hm_eq, Nat.mul_mod, hm_ev]; simp
            rw [P.hX_odd (k' + 1) hk_ev, zero_div]; exact isPInt_zero hp
          · -- m = 2*q + 1 is odd! Read [X^(k'+1)](subst g Lu = p * Lu).
            have hq_eq : (k' + 1) / 2 = (m / 2) * p + p / 2 := by
              have h2m : m = 2 * (m / 2) + 1 := by omega
              have h2p : p = 2 * (p / 2) + 1 := by omega
              have hmul : k' + 1 = 2 * ((m / 2) * p + p / 2) + 1 := by nlinarith
              omega
            have hc := congrArg (PowerSeries.coeff (k' + 1)) hLu_g
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub_g] at hc
            have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff (k' + 1) (g ^ d) =
                ∑ d ∈ Finset.range (k' + 2), PowerSeries.coeff d Lu * PowerSeries.coeff (k' + 1) (g ^ d) := by
              rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k' + 2))]
              · refine Finset.sum_congr rfl fun _ _ => rfl
              · intro d hd
                simp only [Function.mem_support, ne_eq] at hd
                simp only [Finset.coe_range, Set.mem_Iio]
                by_contra hge; push Not at hge
                exact hd (by rw [coeff_pow_eq_zero_of_lt P.hX0 d (k' + 1) (by omega), smul_zero])
            rw [hfin] at hc
            have h1mem : 1 ∈ Finset.range (k' + 2) := Finset.mem_range.mpr (by omega)
            have hsp := Finset.add_sum_erase (Finset.range (k' + 2))
              (fun d => PowerSeries.coeff d Lu * PowerSeries.coeff (k' + 1) (g ^ d)) h1mem
            have hterm1 : PowerSeries.coeff 1 Lu * PowerSeries.coeff (k' + 1) (g ^ 1) =
                PowerSeries.coeff (k' + 1) g := by simp [Lu, Pcoeff_zero]
            rw [hterm1] at hsp
            have hgk_eq : PowerSeries.coeff (k' + 1) g =
                (p : K7) * PowerSeries.coeff (k' + 1) Lu -
                  ∑ d ∈ (Finset.range (k' + 2)).erase 1,
                    PowerSeries.coeff d Lu * PowerSeries.coeff (k' + 1) (g ^ d) := by
              linear_combination hsp + hc
            rw [hgk_eq, sub_div, Finset.sum_div]
            apply isPInt_sub hp
            · -- First term: (p * coeff (k'+1) Lu) / p = Pcoeff (q*p + h) / (m*p) = (Pcoeff / p) * m⁻¹
              have hk_odd : (k' + 1) % 2 = 1 := by rw [hm_eq, Nat.mul_mod, hodd]; omega
              have hLu_k : PowerSeries.coeff (k' + 1) Lu =
                  Pcoeff ((m / 2) * p + p / 2) / ((p * m : ℕ) : K7) := by
                simp only [Lu, PowerSeries.coeff_mk, if_pos hk_odd]
                rw [hq_eq, hm_eq]
              rw [hLu_k, Nat.cast_mul]
              have hrew : (p : K7) * (Pcoeff ((m / 2) * p + p / 2) / ((p : K7) * (m : K7))) / (p : K7) =
                  (Pcoeff ((m / 2) * p + p / 2) / (p : K7)) * (m : K7)⁻¹ := by
                have hmne : (m : K7) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
                field_simp [hpne, hmne]
              rw [hrew]
              exact isPInt_mul hp
                ((toZModP_eq_zero_iff (hpint_P _)).mp (toZModP_Pcoeff_schur_zero hp2 hleg (m / 2)))
                (isPInt_inv_nat (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt))
            · -- Second term: every d ∈ (range (k'+2)).erase 1 has p ∣ coeff d Lu * coeff (k'+1) (g^d)!
              apply isPInt_sum hp
              intro d hd
              have hd_mem := Finset.mem_of_mem_erase hd
              have hd_ne1 := Finset.ne_of_mem_erase hd
              have hd_le : d ≤ k' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_mem)
              by_cases hd_odd : d % 2 = 1
              · have hd_ge3 : 3 ≤ d := by omega
                have hpow_div : isPInt p (PowerSeries.coeff (k' + 1) (g ^ d) / (p : K7) ^ d) :=
                  coeff_pow_div_p_pow P.hX0 (k' + 1) (fun j hj => ih j hj (by omega)) d (by omega)
                    (k' + 1) (by omega)
                have hLu_d : PowerSeries.coeff d Lu = Pcoeff (d / 2) / (d : K7) := by
                  simp only [Lu, PowerSeries.coeff_mk, if_pos hd_odd]
                rw [hLu_d]
                by_cases hpd : p ∣ d
                · obtain ⟨s, hs⟩ := hpd
                  have hs_pos : 0 < s := by nlinarith
                  have hs_lt : s < p := by nlinarith
                  have hsne : (s : K7) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
                  have hrew : (Pcoeff (d / 2) / (d : K7) * PowerSeries.coeff (k' + 1) (g ^ d)) / (p : K7) =
                      Pcoeff (d / 2) * (s : K7)⁻¹ *
                        (PowerSeries.coeff (k' + 1) (g ^ d) / (p : K7) ^ d) * (p : K7) ^ (d - 2) := by
                    have hpsplit : (p : K7) ^ d = (p : K7) ^ 2 * (p : K7) ^ (d - 2) := by
                      rw [← pow_add, show 2 + (d - 2) = d by omega]
                    rw [hpsplit, hs, Nat.cast_mul]; field_simp [hpne, hsne]
                  rw [hrew]
                  exact isPInt_mul hp
                    (isPInt_mul hp (isPInt_mul hp (hpint_P _)
                      (isPInt_inv_nat (Nat.not_dvd_of_pos_of_lt hs_pos hs_lt))) hpow_div)
                    (isPInt_pow hp (isPInt_natCast hp p) (d - 2))
                · have hdne : (d : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hpd
                  have hrew : (Pcoeff (d / 2) / (d : K7) * PowerSeries.coeff (k' + 1) (g ^ d)) / (p : K7) =
                      Pcoeff (d / 2) * (d : K7)⁻¹ *
                        (PowerSeries.coeff (k' + 1) (g ^ d) / (p : K7) ^ d) * (p : K7) ^ (d - 1) := by
                    have hpsplit : (p : K7) ^ d = (p : K7) * (p : K7) ^ (d - 1) := by
                      rw [← pow_succ', show d - 1 + 1 = d by omega]
                    rw [hpsplit]; field_simp [hpne, hdne]
                  rw [hrew]
                  exact isPInt_mul hp
                    (isPInt_mul hp (isPInt_mul hp (hpint_P _) (isPInt_inv_nat hpd)) hpow_div)
                    (isPInt_pow hp (isPInt_natCast hp p) (d - 1))
              · have h0 : PowerSeries.coeff d Lu = 0 := by simp [Lu, hd_odd]
                rw [h0, zero_mul, zero_div]; exact isPInt_zero hp
        · -- Subcase 1a: ¬ p ∣ k' + 1! Differentiate subst g Lu = p * Lu and read [X^k']!
          have hd_eq := congrArg (PowerSeries.derivative (R := K7)) hLu_g
          rw [PowerSeries.derivative_subst hsub_g, derivative_Lu, ps_deriv_mul,
            PowerSeries.derivative_C, zero_mul, zero_add, derivative_Lu] at hd_eq
          have hc := congrArg (PowerSeries.coeff k') hd_eq
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => PowerSeries.coeff a (PowerSeries.subst g LuDeriv) *
                PowerSeries.coeff b (PowerSeries.derivative (R := K7) g)),
            Finset.sum_range_succ'] at hc
          have ha0 : PowerSeries.coeff 0 (PowerSeries.subst g LuDeriv) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, ps_constantCoeff_subst_zero P.hX0,
              constantCoeff_LuDeriv]
          simp only [Nat.sub_zero, ha0, one_mul, PowerSeries.coeff_derivative] at hc
          have hgk_eq : PowerSeries.coeff (k' + 1) g =
              (((k' + 1 : ℕ) : K7))⁻¹ *
                ((p : K7) * PowerSeries.coeff k' LuDeriv -
                  ∑ i ∈ Finset.range k',
                    PowerSeries.coeff (i + 1) (PowerSeries.subst g LuDeriv) *
                      (PowerSeries.coeff (k' - (i + 1) + 1) g * (((k' - (i + 1) : ℕ) : K7) + 1))) := by
            have hkne : ((k' + 1 : ℕ) : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hpdvd
            rw [eq_inv_mul_iff_mul_eq₀ hkne]
            push_cast; linear_combination hc
          rw [hgk_eq, mul_div_assoc]
          refine isPInt_mul hp (isPInt_inv_nat hpdvd) ?_
          rw [sub_div, Finset.sum_div]
          apply isPInt_sub hp
          · rw [mul_div_cancel_left₀ _ hpne]; exact hpint_LuDeriv k'
          · apply isPInt_sum hp
            intro i hi
            have hik : i < k' := Finset.mem_range.mp hi
            have hrew : PowerSeries.coeff (i + 1) (PowerSeries.subst g LuDeriv) *
                (PowerSeries.coeff (k' - (i + 1) + 1) g * (((k' - (i + 1) : ℕ) : K7) + 1)) / (p : K7) =
                PowerSeries.coeff (i + 1) (PowerSeries.subst g LuDeriv) *
                  (PowerSeries.coeff (k' - (i + 1) + 1) g / (p : K7)) *
                  ((k' - (i + 1) + 1 : ℕ) : K7) := by
              push_cast; ring
            rw [hrew]
            exact isPInt_mul hp
              (isPInt_mul hp (hpint_subst_LuDeriv (i + 1)) (ih (k' - (i + 1) + 1) (by omega) (by omega)))
              (isPInt_natCast hp _)
  -- Step 2: Primitive scaling of (N, D) from pt_p_poly_structure!
  obtain ⟨hD0, hDg, hN_deg, hD_deg, hNp_sign, hDj⟩ := pt_p_poly_structure p hp2
  set r := P.qX.c0
  set N := r.num
  set D := r.denom
  have hD0_c : D.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  -- Collect all nonzero coefficients of N and D (indices ≤ p^2) and scale by p^(-v_min)!
  classical
  set S : Finset K7 :=
    ((Finset.range (p ^ 2 + 1)).image N.coeff ∪ (Finset.range (p ^ 2 + 1)).image D.coeff).filter (· ≠ 0)
  have hD0_mem_S : D.coeff 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact ⟨Or.inr ⟨0, by omega, rfl⟩, hD0_c⟩
  have hSne : S.Nonempty := ⟨D.coeff 0, hD0_mem_S⟩
  let vfun : K7 → ℤ := fun z => if hz : z ≠ 0 then (K7_factor_p (p := p) hz).choose else 0
  obtain ⟨z0, hz0_mem, hz0_min⟩ := Finset.exists_min_image S vfun hSne
  set v0 : ℤ := vfun z0
  set scale : K7 := (p : K7) ^ (-v0)
  have hscale_ne : scale ≠ 0 := zpow_ne_zero (-v0) hpne
  have hscale_mem : ∀ z ∈ S, isPInt p (scale * z) := by
    intro z hz
    have hzne : z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hfac := (K7_factor_p (p := p) hzne).choose_spec
    set vz : ℤ := (K7_factor_p (p := p) hzne).choose
    have hvz_eq : vfun z = vz := dif_pos hzne
    have hv_le : v0 ≤ vz := by rw [← hvz_eq]; exact hz0_min z hz
    obtain ⟨u, hu, _, hzeq⟩ := hfac
    have hdiff_nn : 0 ≤ vz - v0 := sub_nonneg.mpr hv_le
    have hmul : scale * z = (p : K7) ^ (vz - v0).toNat * u := by
      rw [hzeq, ← mul_assoc]
      congr 1
      calc scale * (p : K7) ^ vz = (p : K7) ^ (-v0 + vz) := (zpow_add₀ hpne (-v0) vz).symm
        _ = (p : K7) ^ (vz - v0) := by congr 1; ring
        _ = (p : K7) ^ ((vz - v0).toNat : ℤ) := by rw [Int.toNat_of_nonneg hdiff_nn]
        _ = (p : K7) ^ (vz - v0).toNat := zpow_natCast _ _
    rw [hmul]
    exact isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) _) hu
  set N1 : Polynomial K7 := C scale * N
  set D1 : Polynomial K7 := C scale * D
  have hN1_pint : ∀ k, isPInt p (N1.coeff k) := by
    intro k
    change isPInt p ((C scale * N).coeff k)
    rw [Polynomial.coeff_C_mul]
    by_cases hk : k ≤ p ^ 2
    · by_cases h0 : N.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero hp
      · apply hscale_mem
        simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact ⟨Or.inl ⟨k, by omega, rfl⟩, h0⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact isPInt_zero hp
  have hD1_pint : ∀ k, isPInt p (D1.coeff k) := by
    intro k
    change isPInt p ((C scale * D).coeff k)
    rw [Polynomial.coeff_C_mul]
    by_cases hk : k ≤ p ^ 2
    · by_cases h0 : D.coeff k = 0
      · rw [h0, mul_zero]; exact isPInt_zero hp
      · apply hscale_mem
        simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact ⟨Or.inr ⟨k, by omega, rfl⟩, h0⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact isPInt_zero hp
  have hD1g : (D1 : PowerSeries K7) * g = (N1 : PowerSeries K7) := by
    simp only [D1, N1, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc]
    exact congrArg (PowerSeries.C scale * ·) hDg
  -- For every k < p^2, [X^k](D1 * g = N1) gives N1.coeff k ≡ 0 (mod p)!
  have hN1_lt_zero : ∀ k < p ^ 2, toZModM p p (N1.coeff k) (hN1_pint k) = 0 := by
    intro k hkp2
    rw [toZModP_eq_zero_iff]
    have hc := congrArg (PowerSeries.coeff k) hD1g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hc
    rw [← hc, Finset.sum_div]
    apply isPInt_sum hp
    intro ab hab
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    rw [Polynomial.coeff_coe, mul_div_assoc]
    exact isPInt_mul hp (hD1_pint ab.1) (hg_div_p ab.2 (by omega))
  -- Reciprocal relation transfers directly to (N1, D1)!
  set eps : K7 := D.coeff 0 / N.coeff (p ^ 2)
  have heps_pm : eps = 1 ∨ eps = -1 := by
    rcases hNp_sign with hpos | hneg
    · left; simp only [eps, hpos, div_self hD0_c]
    · right; simp only [eps, hneg, div_neg, div_self hD0_c]
  have heps_pint : isPInt p eps := by
    rcases heps_pm with h1 | h1 <;> rw [h1]
    · exact isPInt_one hp
    · exact isPInt_neg (isPInt_one hp)
  have hD1_rec : ∀ j ≤ p ^ 2, D1.coeff j = eps * N1.coeff (p ^ 2 - j) := by
    intro j hj
    change (C scale * D).coeff j = eps * (C scale * N).coeff (p ^ 2 - j)
    simp only [Polynomial.coeff_C_mul]
    rw [hDj j hj]
    simp only [eps]; ring
  have hN1_p2_eq : N1.coeff (p ^ 2) = eps * D1.coeff 0 := by
    have h0 := hD1_rec 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h0
    rcases heps_pm with h1 | h1
    · rw [h1] at h0 ⊢; linear_combination -h0
    · rw [h1] at h0 ⊢; linear_combination h0
  -- Deduce toZModM p p (D1.coeff 0) ≠ 0 (otherwise ALL coeffs of N1 and D1 are 0 mod p, contradicting z0)!
  have hD1_0_ne : toZModM p p (D1.coeff 0) (hD1_pint 0) ≠ 0 := by
    intro hD1_0_zero
    have hN1_p2_zero : toZModM p p (N1.coeff (p ^ 2)) (hN1_pint (p ^ 2)) = 0 := by
      have heq : toZModM p p (N1.coeff (p ^ 2)) (hN1_pint (p ^ 2)) =
          toZModM p p (eps * D1.coeff 0) (isPInt_mul hp heps_pint (hD1_pint 0)) :=
        toZModM_congr hN1_p2_eq _ _
      rw [heq, toZModM_mul hp hm1 heps_pint (hD1_pint 0), hD1_0_zero, mul_zero]
    have hN1_all_zero : ∀ k ≤ p ^ 2, toZModM p p (N1.coeff k) (hN1_pint k) = 0 := by
      intro k hk
      by_cases hlt : k < p ^ 2
      · exact hN1_lt_zero k hlt
      · have heqk : k = p ^ 2 := by omega
        subst heqk; exact hN1_p2_zero
    have hD1_all_zero : ∀ k ≤ p ^ 2, toZModM p p (D1.coeff k) (hD1_pint k) = 0 := by
      intro k hk
      have heq : toZModM p p (D1.coeff k) (hD1_pint k) =
          toZModM p p (eps * N1.coeff (p ^ 2 - k)) (isPInt_mul hp heps_pint (hN1_pint (p ^ 2 - k))) :=
        toZModM_congr (hD1_rec k hk) _ _
      rw [heq, toZModM_mul hp hm1 heps_pint (hN1_pint (p ^ 2 - k)), hN1_all_zero (p ^ 2 - k) (by omega),
        mul_zero]
    have hz0_ne : z0 ≠ 0 := (Finset.mem_filter.mp hz0_mem).2
    have hfac0 := (K7_factor_p (p := p) hz0_ne).choose_spec
    have hv0_eq : v0 = (K7_factor_p (p := p) hz0_ne).choose := dif_pos hz0_ne
    obtain ⟨u0, hu0, hu0_ne, hz0_eq⟩ := hfac0
    have hsz0 : scale * z0 = u0 := by
      rw [hz0_eq, ← mul_assoc, ← hv0_eq]
      calc scale * (p : K7) ^ v0 * u0 = (p : K7) ^ (-v0 + v0) * u0 := by rw [← zpow_add₀ hpne (-v0) v0]
        _ = u0 := by simp
    have hsz0_ne : toZModM p p (scale * z0) (hscale_mem z0 hz0_mem) ≠ 0 := by
      have heq : toZModM p p (scale * z0) (hscale_mem z0 hz0_mem) = toZModM p p u0 hu0 :=
        toZModM_congr hsz0 _ _
      rw [heq]; exact hu0_ne
    have hmemU := (Finset.mem_filter.mp hz0_mem).1
    rcases Finset.mem_union.mp hmemU with hNmem | hDmem
    · obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hNmem
      have hk_le : k ≤ p ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have heq : scale * z0 = N1.coeff k := by
        change scale * z0 = (C scale * N).coeff k
        rw [Polynomial.coeff_C_mul, hkz]
      apply hsz0_ne
      have hcast : toZModM p p (scale * z0) (hscale_mem z0 hz0_mem) =
          toZModM p p (N1.coeff k) (hN1_pint k) := toZModM_congr heq _ _
      rw [hcast]; exact hN1_all_zero k hk_le
    · obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hDmem
      have hk_le : k ≤ p ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have heq : scale * z0 = D1.coeff k := by
        change scale * z0 = (C scale * D).coeff k
        rw [Polynomial.coeff_C_mul, hkz]
      apply hsz0_ne
      have hcast : toZModM p p (scale * z0) (hscale_mem z0 hz0_mem) =
          toZModM p p (D1.coeff k) (hD1_pint k) := toZModM_congr heq _ _
      rw [hcast]; exact hD1_all_zero k hk_le
  -- Step 3: Normalize D2(0) = 1 using inertness (isPInt_inv_of_toZModP_ne_zero)!
  have hinv_D1_0 : isPInt p (D1.coeff 0)⁻¹ :=
    isPInt_inv_of_toZModP_ne_zero hnsq (hD1_pint 0) hD1_0_ne
  have hD1_0_neK : D1.coeff 0 ≠ 0 := by
    change (C scale * D).coeff 0 ≠ 0
    rw [Polynomial.coeff_C_mul]; exact mul_ne_zero hscale_ne hD0_c
  set N2 : Polynomial K7 := C (D1.coeff 0)⁻¹ * N1
  set D2 : Polynomial K7 := C (D1.coeff 0)⁻¹ * D1
  have hD2g : (D2 : PowerSeries K7) * g = (N2 : PowerSeries K7) := by
    simp only [D2, N2, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hD1g]
  have hD2_0 : D2.coeff 0 = 1 := by
    change (C (D1.coeff 0)⁻¹ * D1).coeff 0 = 1
    rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hD1_0_neK]
  have hN2_p2 : N2.coeff (p ^ 2) = eps := by
    change (C (D1.coeff 0)⁻¹ * N1).coeff (p ^ 2) = eps
    rw [Polynomial.coeff_C_mul, hN1_p2_eq, mul_comm eps (D1.coeff 0), ← mul_assoc,
      inv_mul_cancel₀ hD1_0_neK, one_mul]
  have hN2_div_p : ∀ k < p ^ 2, isPInt p (N2.coeff k / (p : K7)) := by
    intro k hkp2
    change isPInt p ((C (D1.coeff 0)⁻¹ * N1).coeff k / (p : K7))
    rw [Polynomial.coeff_C_mul, mul_div_assoc]
    exact isPInt_mul hp hinv_D1_0 ((toZModP_eq_zero_iff (hN1_pint k)).mp (hN1_lt_zero k hkp2))
  have hD2_div_p : ∀ j, 1 ≤ j → j ≤ p ^ 2 → isPInt p (D2.coeff j / (p : K7)) := by
    intro j hj1 hj2
    have heq : D2.coeff j = eps * N2.coeff (p ^ 2 - j) := by
      change (C (D1.coeff 0)⁻¹ * D1).coeff j = eps * (C (D1.coeff 0)⁻¹ * N1).coeff (p ^ 2 - j)
      simp only [Polynomial.coeff_C_mul]
      rw [hD1_rec j hj2]; ring
    rw [heq, mul_div_assoc]
    exact isPInt_mul hp heps_pint (hN2_div_p (p ^ 2 - j) (by omega))
  -- Read [X^(p^2)](D2 * g = N2) modulo p^2: coeff (p^2) g ≡ eps (mod p^2)!
  have hgp2_sub_eps : isPInt p ((PowerSeries.coeff (p ^ 2) g - eps) / (p : K7) ^ 2) := by
    have hc := congrArg (PowerSeries.coeff (p ^ 2)) hD2g
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, hN2_p2] at hc
    have hanti : ∑ ab ∈ Finset.antidiagonal (p ^ 2),
        PowerSeries.coeff ab.1 (D2 : PowerSeries K7) * PowerSeries.coeff ab.2 g =
        PowerSeries.coeff (p ^ 2) g +
          ∑ k ∈ Finset.range (p ^ 2), D2.coeff (p ^ 2 - k) * PowerSeries.coeff k g := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hswap : ∑ i ∈ Finset.range (p ^ 2 + 1),
          PowerSeries.coeff i (D2 : PowerSeries K7) * PowerSeries.coeff (p ^ 2 - i) g =
          ∑ k ∈ Finset.range (p ^ 2 + 1), D2.coeff (p ^ 2 - k) * PowerSeries.coeff k g := by
        refine Finset.sum_nbij' (fun i => p ^ 2 - i) (fun k => p ^ 2 - k) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro i hi; simp only [Finset.mem_range] at hi; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro i hi
          have hip : i ≤ p ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Polynomial.coeff_coe, Nat.sub_sub_self hip]
      rw [hswap, Finset.sum_range_succ, Nat.sub_self, hD2_0, one_mul, add_comm]
    rw [hanti] at hc
    have hdiff : PowerSeries.coeff (p ^ 2) g - eps =
        - ∑ k ∈ Finset.range (p ^ 2), D2.coeff (p ^ 2 - k) * PowerSeries.coeff k g := by
      linear_combination hc
    rw [hdiff, neg_div, Finset.sum_div]
    apply isPInt_neg
    apply isPInt_sum hp
    intro k hk
    have hkp2 : k < p ^ 2 := Finset.mem_range.mp hk
    have hsplit : (D2.coeff (p ^ 2 - k) * PowerSeries.coeff k g) / (p : K7) ^ 2 =
        (D2.coeff (p ^ 2 - k) / (p : K7)) * (PowerSeries.coeff k g / (p : K7)) := by
      calc (D2.coeff (p ^ 2 - k) * PowerSeries.coeff k g) / (p : K7) ^ 2
          = (D2.coeff (p ^ 2 - k) * PowerSeries.coeff k g) / ((p : K7) * (p : K7)) := by rw [sq (p : K7)]
        _ = (D2.coeff (p ^ 2 - k) / (p : K7)) * (PowerSeries.coeff k g / (p : K7)) :=
          (div_mul_div_comm _ _ _ _).symm
    rw [hsplit]
    exact isPInt_mul hp (hD2_div_p (p ^ 2 - k) (by omega) (by omega)) (hg_div_p k hkp2)
  -- Step 4: Read [X^(p^2)](subst g Lu = p * Lu) modulo p^2: Pcoeff h2 / p - coeff (p^2) g ≡ 0 (mod p^2)!
  have hPh2_sub_gp2 : isPInt p ((Pcoeff h2 / (p : K7) - PowerSeries.coeff (p ^ 2) g) / (p : K7) ^ 2) := by
    have hc := congrArg (PowerSeries.coeff (p ^ 2)) hLu_g
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub_g] at hc
    have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d Lu • PowerSeries.coeff (p ^ 2) (g ^ d) =
        ∑ d ∈ Finset.range (p ^ 2 + 1), PowerSeries.coeff d Lu * PowerSeries.coeff (p ^ 2) (g ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (p ^ 2 + 1))]
      · refine Finset.sum_congr rfl fun _ _ => rfl
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hd (by rw [coeff_pow_eq_zero_of_lt P.hX0 d (p ^ 2) (by omega), smul_zero])
    rw [hfin] at hc
    have h1mem : 1 ∈ Finset.range (p ^ 2 + 1) := Finset.mem_range.mpr (by nlinarith)
    have hsp := Finset.add_sum_erase (Finset.range (p ^ 2 + 1))
      (fun d => PowerSeries.coeff d Lu * PowerSeries.coeff (p ^ 2) (g ^ d)) h1mem
    have hterm1 : PowerSeries.coeff 1 Lu * PowerSeries.coeff (p ^ 2) (g ^ 1) =
        PowerSeries.coeff (p ^ 2) g := by simp [Lu, Pcoeff_zero]
    rw [hterm1] at hsp
    have hp2_odd : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hodd]
    have hp2_div2 : p ^ 2 / 2 = h2 := by
      have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      dsimp only [h2]; omega
    have hLu_p2 : (p : K7) * PowerSeries.coeff (p ^ 2) Lu = Pcoeff h2 / (p : K7) := by
      simp only [Lu, PowerSeries.coeff_mk, if_pos hp2_odd, hp2_div2, Nat.cast_pow]
      field_simp [hpne]
    have hdiff : Pcoeff h2 / (p : K7) - PowerSeries.coeff (p ^ 2) g =
        ∑ d ∈ (Finset.range (p ^ 2 + 1)).erase 1,
          PowerSeries.coeff d Lu * PowerSeries.coeff (p ^ 2) (g ^ d) := by
      rw [← hLu_p2]; linear_combination -hsp - hc
    rw [hdiff, Finset.sum_div]
    apply isPInt_sum hp
    intro d hd
    have hd_mem := Finset.mem_of_mem_erase hd
    have hd_ne1 := Finset.ne_of_mem_erase hd
    have hd_le : d ≤ p ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_mem)
    by_cases hd_odd : d % 2 = 1
    · have hd_ge3 : 3 ≤ d := by omega
      have hpow_div : isPInt p (PowerSeries.coeff (p ^ 2) (g ^ d) / (p : K7) ^ d) :=
        coeff_pow_div_p_pow P.hX0 (p ^ 2) hg_div_p d (by omega) (p ^ 2) (by omega)
      have hLu_d : PowerSeries.coeff d Lu = Pcoeff (d / 2) / (d : K7) := by
        simp only [Lu, PowerSeries.coeff_mk, if_pos hd_odd]
      rw [hLu_d]
      by_cases hd_eq : d = p ^ 2
      · -- d = p^2 ≥ 25, so p^2 - 4 ≥ 21!
        have hge4 : 4 ≤ d := by rw [hd_eq]; nlinarith
        have hrew : (Pcoeff (d / 2) / (d : K7) * PowerSeries.coeff (p ^ 2) (g ^ d)) / (p : K7) ^ 2 =
            Pcoeff (d / 2) * (PowerSeries.coeff (p ^ 2) (g ^ d) / (p : K7) ^ d) * (p : K7) ^ (d - 4) := by
          have hpsplit : (p : K7) ^ d = (p : K7) ^ 4 * (p : K7) ^ (d - 4) := by
            rw [← pow_add, show 4 + (d - 4) = d by omega]
          have hdcast : (d : K7) = (p : K7) ^ 2 := by rw [hd_eq, Nat.cast_pow]
          rw [hdcast, hpsplit]; field_simp [hpne]
        rw [hrew]
        exact isPInt_mul hp (isPInt_mul hp (hpint_P _) hpow_div) (isPInt_pow hp (isPInt_natCast hp p) (d - 4))
      · by_cases hpd : p ∣ d
        · -- d = s * p with 1 ≤ s < p, and d ≥ p ≥ 5 => d - 3 ≥ 2!
          obtain ⟨s, hs⟩ := hpd
          have hs_pos : 0 < s := by nlinarith
          have hs_lt : s < p := by
            have hd_lt : d < p ^ 2 := Nat.lt_of_le_of_ne hd_le hd_eq
            nlinarith
          have hsne : (s : K7) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
          have hrew : (Pcoeff (d / 2) / (d : K7) * PowerSeries.coeff (p ^ 2) (g ^ d)) / (p : K7) ^ 2 =
              Pcoeff (d / 2) * (s : K7)⁻¹ *
                (PowerSeries.coeff (p ^ 2) (g ^ d) / (p : K7) ^ d) * (p : K7) ^ (d - 3) := by
            have hpsplit : (p : K7) ^ d = (p : K7) ^ 3 * (p : K7) ^ (d - 3) := by
              rw [← pow_add, show 3 + (d - 3) = d by omega]
            rw [hpsplit, hs, Nat.cast_mul]; field_simp [hpne, hsne]
          rw [hrew]
          exact isPInt_mul hp
            (isPInt_mul hp (isPInt_mul hp (hpint_P _)
              (isPInt_inv_nat (Nat.not_dvd_of_pos_of_lt hs_pos hs_lt))) hpow_div)
            (isPInt_pow hp (isPInt_natCast hp p) (d - 3))
        · -- ¬ p ∣ d, and d ≥ 3 => d - 2 ≥ 1!
          have hdne : (d : K7) ≠ 0 := natCast_ne_zero_of_not_dvd hpd
          have hrew : (Pcoeff (d / 2) / (d : K7) * PowerSeries.coeff (p ^ 2) (g ^ d)) / (p : K7) ^ 2 =
              Pcoeff (d / 2) * (d : K7)⁻¹ *
                (PowerSeries.coeff (p ^ 2) (g ^ d) / (p : K7) ^ d) * (p : K7) ^ (d - 2) := by
            have hpsplit : (p : K7) ^ d = (p : K7) ^ 2 * (p : K7) ^ (d - 2) := by
              rw [← pow_add, show 2 + (d - 2) = d by omega]
            rw [hpsplit]; field_simp [hpne, hdne]
          rw [hrew]
          exact isPInt_mul hp
            (isPInt_mul hp (isPInt_mul hp (hpint_P _) (isPInt_inv_nat hpd)) hpow_div)
            (isPInt_pow hp (isPInt_natCast hp p) (d - 2))
    · have h0 : PowerSeries.coeff d Lu = 0 := by simp [Lu, hd_odd]
      rw [h0, zero_mul, zero_div]; exact isPInt_zero hp
  -- Step 5: Combine -> Pcoeff h2 ≡ p * eps (mod p^3) -> Pcoeff h2 ^ 2 ≡ p^2 (mod p^4)!
  set delta : K7 := Pcoeff h2 - (p : K7) * eps
  have hdelta_div3 : isPInt p (delta / (p : K7) ^ 3) := by
    have hsum := isPInt_add hp hPh2_sub_gp2 hgp2_sub_eps
    have heq : delta / (p : K7) ^ 3 =
        (Pcoeff h2 / (p : K7) - PowerSeries.coeff (p ^ 2) g) / (p : K7) ^ 2 +
        (PowerSeries.coeff (p ^ 2) g - eps) / (p : K7) ^ 2 := by
      simp only [delta]; field_simp [hpne]; ring
    rw [heq]; exact hsum
  have hsq_div4 : isPInt p ((Pcoeff h2 ^ 2 - (p : K7) ^ 2) / (p : K7) ^ 4) := by
    have heps2 : eps ^ 2 = 1 := by rcases heps_pm with h1 | h1 <;> rw [h1] <;> norm_num
    have hrew : (Pcoeff h2 ^ 2 - (p : K7) ^ 2) / (p : K7) ^ 4 =
        (delta / (p : K7) ^ 3) * (2 * eps + (p : K7) ^ 2 * (delta / (p : K7) ^ 3)) := by
      have hP : Pcoeff h2 = (p : K7) * eps + delta := by simp only [delta]; ring
      rw [hP]
      have hnum : ((p : K7) * eps + delta) ^ 2 - (p : K7) ^ 2 =
          2 * (p : K7) * eps * delta + delta ^ 2 := by linear_combination (p : K7) ^ 2 * heps2
      rw [hnum]; field_simp [hpne]
    rw [hrew]
    have h2_pint : isPInt p (2 : K7) := by simpa using isPInt_natCast hp 2
    exact isPInt_mul hp hdelta_div3
      (isPInt_add hp (isPInt_mul hp h2_pint heps_pint)
        (isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp p) 2) hdelta_div3))
  have hP2_mod4 : toZModM p (p ^ 4) (Pcoeff h2 ^ 2) (isPInt_pow hp (hpint_P h2) 2) =
      QuadNeg7.toQuad (ZMod (p ^ 4)) ((p : ZMod (p ^ 4)) ^ 2) := by
    have hsub0 := toZModM_pow_eq_zero_of_div (p := p) (k := 4)
      (isPInt_sub hp (isPInt_pow hp (hpint_P h2) 2) (isPInt_pow hp (isPInt_natCast hp p) 2)) hsq_div4
    rw [toZModM_sub hp hm4 (isPInt_pow hp (hpint_P h2) 2) (isPInt_pow hp (isPInt_natCast hp p) 2)] at hsub0
    have heq := sub_eq_zero.mp hsub0
    rw [heq, toZModM_pow hp hm4 (isPInt_natCast hp p) 2, toZModM_natCast hp hm4 p]
    simp only [map_pow, map_natCast]
  -- Step 6: Convert intLegendre h2 at tB = 2^h2 * toZModM(Pcoeff h2) and cancel inv2Q^h2!
  set z : QuadNeg7 (ZMod (p ^ 4)) :=
    (intLegendre h2).eval₂ (Int.castRingHom (QuadNeg7 (ZMod (p ^ 4)))) tB
  have hz_eq : z = (2 : QuadNeg7 (ZMod (p ^ 4))) ^ h2 * toZModM p (p ^ 4) (Pcoeff h2) (hpint_P h2) := by
    have hZ : Z7.toK7 ((intLegendre h2).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩) =
        ((2 : ℕ) : K7) ^ h2 * Pcoeff h2 := by simpa using intLegendre_eval_Z7_eq h2
    have hL : toZModM p (p ^ 4) (Z7.toK7 ((intLegendre h2).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩))
        (isPInt_of_Z7 hp _) = z := by
      rw [toZModM_of_Z7 hp hm4]
      have hhom : (QuadNeg7.map (Int.castRingHom (ZMod (p ^ 4)))).comp (QuadNeg7.toQuad ℤ) =
          Int.castRingHom (QuadNeg7 (ZMod (p ^ 4))) := RingHom.ext_int _ _
      rw [Polynomial.hom_eval₂, hhom]
      have htB : QuadNeg7.map (Int.castRingHom (ZMod (p ^ 4))) (⟨0, 3⟩ : Z7) = tB := by
        ext <;> simp [tB]
      rw [htB]
    rw [← hL]
    have hcast : toZModM p (p ^ 4) (Z7.toK7 ((intLegendre h2).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩))
        (isPInt_of_Z7 hp _) =
        toZModM p (p ^ 4) (((2 : ℕ) : K7) ^ h2 * Pcoeff h2)
          (isPInt_mul hp (isPInt_pow hp (isPInt_natCast hp 2) h2) (hpint_P h2)) :=
      toZModM_congr hZ _ _
    rw [hcast, toZModM_mul hp hm4 (isPInt_pow hp (isPInt_natCast hp 2) h2) (hpint_P h2),
      toZModM_pow hp hm4 (isPInt_natCast hp 2) h2, toZModM_natCast hp hm4 2]
    simp only [Nat.cast_ofNat]
  have h2inv : inv2Q * (2 : QuadNeg7 (ZMod (p ^ 4))) = 1 := by
    have h2z : (2 : ZMod (p ^ 4)) * inv2 = 1 := by
      simpa [inv2] using mul_inv_natCast_zmod_pow (p := p) (k := 4) (t := 2) hp (by omega) (by omega)
    have hq2 : (2 : QuadNeg7 (ZMod (p ^ 4))) = QuadNeg7.toQuad (ZMod (p ^ 4)) 2 := (map_ofNat _ 2).symm
    rw [hq2]; dsimp only [inv2Q]; rw [← map_mul, mul_comm, h2z, map_one]
  have hprod : inv2Q ^ h2 * z = toZModM p (p ^ 4) (Pcoeff h2) (hpint_P h2) := by
    rw [hz_eq, ← mul_assoc, ← mul_pow, h2inv, one_pow, one_mul]
  change (inv2Q ^ h2 * z) ^ 2 = QuadNeg7.toQuad (ZMod (p ^ 4)) ((p : ZMod (p ^ 4)) ^ 2)
  rw [hprod, ← toZModM_pow hp hm4 (hpint_P h2) 2 (isPInt_pow hp (hpint_P h2) 2), hP2_mod4]

/-- **Peter Bala's Conjecture 3 (2024) for OEIS A079727:**
For every prime $p \equiv 3, 5, 6 \pmod 7$,
$$\sum_{k=0}^{(p^2 - 1)/2} \binom{2k}{k}^3 \equiv p^2 \pmod{p^4}.$$ -/
theorem bala_conjecture3 (p : ℕ) (hp : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    balaA ((p ^ 2 - 1) / 2) ≡ p ^ 2 [MOD p ^ 4] := by
  by_cases hp3 : p = 3
  · subst hp3; decide
  · have hp5 : 5 ≤ p := by
      have := hp.two_le
      omega
    have : Fact p.Prime := ⟨hp⟩
    set h2 := (p ^ 2 - 1) / 2
    have h1 := balaA_half_sq_eq_legendre_sq_mod_p4 hp hp5 hp7
    have h2' := legendre_half_sq_sq_mod_p4 (p := p) hp5 hp7
    dsimp only at h1 h2'
    have hre := congrArg QuadNeg7.re (h1.trans h2')
    simp only [QuadNeg7.toQuad_re] at hre
    exact (ZMod.natCast_eq_natCast_iff (balaA h2) (p ^ 2) (p ^ 4)).mp (by simpa [Nat.cast_pow] using hre)

end Bala79727Conj3
