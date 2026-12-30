module

public import Solution.Combinatorics
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Solution.LocalLogDeriv
import Solution.LBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace LoopsUnboundedAux

open Complex Metric Filter
open scoped Topology

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h

private lemma log_twelve_le_four : Real.log 12 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  linarith

private lemma primeFactors_prod_primeFactors (d : ℕ) :
    (∏ p ∈ d.primeFactors, p).primeFactors = d.primeFactors := by
  have hne : ∏ p ∈ d.primeFactors, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  ext q
  simp only [Nat.mem_primeFactors, hne, ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, hdvd⟩
    have hfac : ∀ S : Finset ℕ, q ∣ ∏ p ∈ S, p → ∃ p ∈ S, q ∣ p := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; simp at h; exact (hq.ne_one h).elim
      | @insert p S hp ih =>
        intro h; rw [Finset.prod_insert hp] at h
        rcases hq.dvd_mul.mp h with h1 | h2
        · exact ⟨p, Finset.mem_insert_self _ _, h1⟩
        · rcases ih h2 with ⟨r, hr, hqr⟩; exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩
    rcases hfac d.primeFactors hdvd with ⟨p, hp, hqp⟩
    have hpeq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp)).mp hqp
    subst hpeq
    exact Nat.mem_primeFactors.mp hp
  · rintro ⟨hq, hdvd, hd0⟩
    exact ⟨hq, Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hd0⟩)⟩

/-- Every nontrivial quadratic character modulo an odd `P`-smooth `d` shares its exact
`L`-function with a nontrivial character modulo `rad d ∈ Q0.divisors`. -/
private lemma quad_char_eq_LFunction_rad {d : ℕ} [NeZero d] (hd : IsPSmooth d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ∃ (m : ℕ) (_ : m ∈ Q0.divisors) (_ : NeZero m) (χ₀ : DirichletCharacter ℂ m),
      χ₀ ≠ 1 ∧ ∀ s : ℂ, DirichletCharacter.LFunction χ s = DirichletCharacter.LFunction χ₀ s := by
  let r : ℕ := ∏ p ∈ d.primeFactors, p
  have hr_pos : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have : NeZero r := ⟨hr_pos.ne'⟩
  have hrd : r ∣ d := Nat.prod_primeFactors_dvd d
  have hr_pf : r.primeFactors = d.primeFactors := primeFactors_prod_primeFactors d
  have htot : Nat.totient d = (d / r) * Nat.totient r := by
    have h1 := Nat.totient_mul_prod_primeFactors d
    have h2 := Nat.totient_mul_prod_primeFactors r
    rw [hr_pf] at h2
    change Nat.totient d * r = d * ∏ p ∈ d.primeFactors, (p - 1) at h1
    change Nat.totient r * r = r * ∏ p ∈ d.primeFactors, (p - 1) at h2
    have h2' : Nat.totient r = ∏ p ∈ d.primeFactors, (p - 1) := by
      apply Nat.eq_of_mul_eq_mul_right hr_pos; linarith
    have h3 : (d / r) * r = d := Nat.div_mul_cancel hrd
    apply Nat.eq_of_mul_eq_mul_right hr_pos
    calc Nat.totient d * r = d * Nat.totient r := by rw [h1, h2']
      _ = (d / r * r) * Nat.totient r := by rw [h3]
      _ = d / r * Nat.totient r * r := by ring
  have hker_card : Nat.card (MonoidHom.ker (ZMod.unitsMap hrd)) = d / r := by
    let f := ZMod.unitsMap hrd
    have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hrd
    have hmul : Nat.card f.ker * Nat.card (ZMod r)ˣ = Nat.card (ZMod d)ˣ := by
      have h1 := Subgroup.card_mul_index f.ker
      have h2 : f.ker.index = Nat.card (ZMod r)ˣ := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
      rwa [h2] at h1
    rw [Nat.card_eq_fintype_card (α := (ZMod r)ˣ), Nat.card_eq_fintype_card (α := (ZMod d)ˣ),
      ZMod.card_units_eq_totient r, ZMod.card_units_eq_totient d, htot] at hmul
    have htr_pos : 0 < Nat.totient r := Nat.totient_pos.mpr hr_pos
    exact Nat.eq_of_mul_eq_mul_right htr_pos hmul
  have hker_odd : Odd (d / r) := by
    have hmul : r * (d / r) = d := Nat.mul_div_cancel' hrd
    have hodd : Odd (r * (d / r)) := by rw [hmul]; exact hd.odd
    exact (Nat.odd_mul.mp hodd).2
  have hft : χ.FactorsThrough r := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hrd]
    intro u hu
    rw [MonoidHom.mem_ker]
    let x : ℂˣ := χ.toUnitHom u
    have hx2 : x ^ 2 = 1 := by
      apply Units.ext
      have : ((χ ^ 2) (u : ZMod d)) = 1 := by rw [hχ2]; exact MulChar.one_apply u.isUnit
      rw [sq, MulChar.mul_apply] at this
      simpa [x, sq, MulChar.coe_toUnitHom] using this
    have hxk : x ^ (d / r) = 1 := by
      have hu_pow : (⟨u, hu⟩ : MonoidHom.ker (ZMod.unitsMap hrd)) ^
          Nat.card (MonoidHom.ker (ZMod.unitsMap hrd)) = 1 := pow_card_eq_one'
      have hu_pow' : u ^ (d / r) = 1 := by
        rw [← hker_card]
        exact congrArg Subtype.val hu_pow
      rw [show x ^ (d / r) = χ.toUnitHom (u ^ (d / r)) from (map_pow _ _ _).symm,
        hu_pow', map_one]
    rcases hker_odd with ⟨k, hk⟩
    rw [hk, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one] at hxk
    exact hxk
  rcases hft with ⟨hrd', χ₀, hχ_eq⟩
  have hχ₀_ne : χ₀ ≠ 1 := by
    intro h1; apply hχ; rw [hχ_eq, h1, map_one]
  refine ⟨r, Nat.mem_divisors.mpr ⟨hd.rad_dvd_Q0, Q0_pos.ne'⟩, inferInstance, χ₀, hχ₀_ne, fun s => ?_⟩
  rw [hχ_eq, DirichletCharacter.LFunction_changeLevel hrd' χ₀ (Or.inl hχ₀_ne)]
  have hprod : ∏ p ∈ d.primeFactors, (1 - χ₀ (p : ZMod r) * (p : ℂ) ^ (-s)) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    have hpr : p ∣ r := Finset.dvd_prod_of_mem id hp
    have hnu : ¬ IsUnit (p : ZMod r) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have hgcd : Nat.gcd p r = p := Nat.gcd_eq_left hpr
      have hp1 : p = 1 := hgcd.symm.trans hcop
      exact (Nat.prime_of_mem_primeFactors hp).ne_one hp1
    simp [χ₀.map_nonunit hnu]
  rw [hprod, mul_one]

private lemma exists_zero_free_box_single {m : ℕ} [NeZero m]
    {χ₀ : DirichletCharacter ℂ m} (hχ₀ : χ₀ ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ s : ℂ, 1 - c ≤ s.re → |s.im| ≤ 1 → DirichletCharacter.LFunction χ₀ s ≠ 0 := by
  by_contra hall
  push Not at hall
  have hseq : ∀ n : ℕ, ∃ s : ℂ,
      1 - 1 / ((n : ℝ) + 4) ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ 1 ∧
      DirichletCharacter.LFunction χ₀ s = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    rcases hall _ hpos hle with ⟨s, hs1, hs2, hs0⟩
    have hsre : s.re ≤ 1 := by
      by_contra hgt
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₀ (Or.inl hχ₀) (by linarith) hs0
    exact ⟨s, hs1, hsre, hs2, hs0⟩
  choose s hs_lo hs_hi hs_im hs_zero using hseq
  have hmem : ∀ n, s n ∈ closedBall (0 : ℂ) 2 := by
    intro n
    rw [mem_closedBall, dist_zero_right]
    have h1 : 0 ≤ (s n).re := by
      have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [hs_lo n]
    have h2 := Complex.norm_le_abs_re_add_abs_im (s n)
    rw [abs_of_nonneg h1] at h2
    linarith [hs_hi n, hs_im n]
  obtain ⟨s₀, _, φ, hφ, htend⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hmem
  have hre_tend : Tendsto (fun n => (s (φ n)).re) atTop (𝓝 s₀.re) :=
    (Complex.continuous_re.tendsto s₀).comp htend
  have hlo_tend : Tendsto (fun n => 1 - 1 / ((φ n : ℝ) + 4)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => ((φ n : ℝ) + 4)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1)
  have hs₀_re : 1 ≤ s₀.re :=
    le_of_tendsto_of_tendsto hlo_tend hre_tend (Eventually.of_forall fun n => hs_lo (φ n))
  have hcont : Continuous (DirichletCharacter.LFunction χ₀) :=
    (show Differentiable ℂ (DirichletCharacter.LFunction χ₀) from
      fun z => DirichletCharacter.differentiableAt_LFunction χ₀ z (Or.inr hχ₀)).continuous
  have hL_tend : Tendsto (fun n => DirichletCharacter.LFunction χ₀ (s (φ n))) atTop
      (𝓝 (DirichletCharacter.LFunction χ₀ s₀)) := (hcont.tendsto s₀).comp htend
  have hL_zero : DirichletCharacter.LFunction χ₀ s₀ = 0 :=
    tendsto_nhds_unique hL_tend (by simp [hs_zero])
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₀ (Or.inl hχ₀) hs₀_re hL_zero

private lemma finset_exists_min_pos {α : Type*} (S : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ a ∈ S, ∀ c₁ c₂, c₁ ≤ c₂ → P a c₂ → P a c₁)
    (hex : ∀ a ∈ S, ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ P a c) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ a ∈ S, P a c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1 / 4, by norm_num, le_rfl, by simp⟩
  | @insert a S _ ih =>
    rcases hex a (Finset.mem_insert_self _ _) with ⟨c₁, hc₁p, hc₁l, hPa⟩
    rcases ih (fun b hb => hmono b (Finset.mem_insert_of_mem hb))
      (fun b hb => hex b (Finset.mem_insert_of_mem hb)) with ⟨c₂, hc₂p, _, hPS⟩
    refine ⟨min c₁ c₂, lt_min hc₁p hc₂p, (min_le_left _ _).trans hc₁l, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact hmono b (Finset.mem_insert_self _ _) _ _ (min_le_left _ _) hPa
    · exact hmono b (Finset.mem_insert_of_mem hbS) _ _ (min_le_right _ _) (hPS b hbS)

private lemma exists_quad_zero_free_box :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧
      ∀ m ∈ Q0.divisors, ∀ (hm : NeZero m) (χ₀ : DirichletCharacter ℂ m), χ₀ ≠ 1 →
        ∀ s : ℂ, 1 - c₀ ≤ s.re → |s.im| ≤ 1 →
          @DirichletCharacter.LFunction m hm χ₀ s ≠ 0 := by
  classical
  apply finset_exists_min_pos Q0.divisors
  · intro m _ c₁ c₂ hle h hm χ₀ hχ₀ s hs him
    exact h hm χ₀ hχ₀ s (by linarith) him
  · intro m hm
    have hm0 : NeZero m := ⟨(Nat.pos_of_mem_divisors hm).ne'⟩
    have : Finite (DirichletCharacter ℂ m) := inferInstance
    let : Fintype (DirichletCharacter ℂ m) := Fintype.ofFinite _
    have h := finset_exists_min_pos (Finset.univ : Finset (DirichletCharacter ℂ m))
      (fun χ₀ c => χ₀ ≠ 1 → ∀ s : ℂ, 1 - c ≤ s.re → |s.im| ≤ 1 →
        DirichletCharacter.LFunction χ₀ s ≠ 0)
      (fun _ _ c₁ c₂ hle h hne s hs him => h hne s (by linarith) him)
      (fun χ₀ _ => by
        by_cases hne : χ₀ = 1
        · exact ⟨1 / 4, by norm_num, le_rfl, fun h => (h hne).elim⟩
        · rcases exists_zero_free_box_single hne with ⟨c, hcp, hcl, hP⟩
          exact ⟨c, hcp, hcl, fun _ => hP⟩)
    rcases h with ⟨c, hcp, hcl, hP⟩
    refine ⟨c, hcp, hcl, fun hm' χ₀ hχ₀ s hs him => ?_⟩
    have : hm' = hm0 := Subsingleton.elim _ _
    subst this
    exact hP χ₀ (Finset.mem_univ _) hχ₀ s hs him

/-- Uniform Siegel-zero-free classical zero-free region for all nontrivial Dirichlet
characters modulo any odd `P`-smooth integer `d`. -/
theorem exists_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
      ∀ (d : ℕ) [NeZero d], IsPSmooth d →
        ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 →
          ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 4)) ≤ s.re →
            DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨c₀, hc₀_pos, hc₀_le, hquad⟩ := exists_quad_zero_free_box
  obtain ⟨C₀, hC₀_ge, hzeta_ld⟩ := exists_zeta_logDeriv_bound
  let CP : ℝ := 9 * Real.log 29
  have hCP_nn : 0 ≤ CP := by positivity
  let a : ℝ := 3 * C₀ + CP + 1000
  have ha_ge : 1000 ≤ a := by dsimp [a]; linarith
  let K : ℝ := Real.exp a
  have hK_ge_sq : (a / 2) ^ 2 ≤ K := by
    have h1 : a / 2 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
    have h2 : K = (Real.exp (a / 2)) ^ 2 := by dsimp [K]; rw [← Real.exp_nat_mul]; ring_nf
    rw [h2]; exact pow_le_pow_left₀ (by linarith) h1 2
  have hK_ge_100 : 100 ≤ K := by nlinarith
  have hK_pos : 0 < K := by linarith
  have hlogK : Real.log (12 * K) ≤ a + 4 := by
    rw [Real.log_mul (by norm_num) hK_pos.ne', Real.log_exp]
    linarith [log_twelve_le_four]
  have hK_dom : 80 * (Real.log (12 * K) + 2) + 3 * C₀ + CP ≤ K / 2 := by
    have : 3 * C₀ + CP ≤ a := by dsimp [a]; linarith
    nlinarith
  let c : ℝ := min c₀ (1 / (10 * K))
  refine ⟨c, lt_min hc₀_pos (by positivity), (min_le_left _ _).trans hc₀_le, ?_⟩
  intro d _ hd χ hχ ρ hρ_re hρ_zero
  by_cases hρ1 : 1 ≤ ρ.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hρ1 hρ_zero
  push Not at hρ1
  let t : ℝ := ρ.im
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
  have harg_ge : (4 : ℝ) ≤ (d : ℝ) * (|t| + 4) := by nlinarith [abs_nonneg t]
  let L : ℝ := Real.log ((d : ℝ) * (|t| + 4))
  have hL1 : 1 ≤ L := one_le_log_four.trans (Real.log_le_log (by norm_num) harg_ge)
  have hL_pos : 0 < L := by linarith
  by_cases hq_small : χ ^ 2 = 1 ∧ |t| ≤ 1
  · rcases quad_char_eq_LFunction_rad hd hχ hq_small.1 with ⟨m, hm, hm0, χ₀, hχ₀, hLeq⟩
    rw [hLeq ρ] at hρ_zero
    have hc_div : c / L ≤ c₀ := by
      calc c / L ≤ c / 1 := div_le_div_of_nonneg_left
              (lt_min hc₀_pos (by positivity)).le zero_lt_one hL1
        _ = c := div_one c
        _ ≤ c₀ := min_le_left _ _
    exact hquad m hm hm0 χ₀ hχ₀ ρ (by linarith) hq_small.2 hρ_zero
  let η : ℝ := 1 / (K * L)
  have hKL_ge : 100 ≤ K * L := by nlinarith
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hKL_ge
  let δ : ℝ := 1 - ρ.re
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ 1 / (10 * K * L) := by
    have hcK : c ≤ 1 / (10 * K) := min_le_right _ _
    have : δ ≤ c / L := by dsimp [δ, L, t]; linarith
    calc δ ≤ c / L := this
      _ ≤ (1 / (10 * K)) / L := div_le_div_of_nonneg_right hcK hL_pos.le
      _ = 1 / (10 * K * L) := by ring
  let M : ℝ := (Real.log (12 * K) + 2) * L
  have hlog12K_pos : 0 < Real.log (12 * K) := Real.log_pos (by linarith)
  have hM_pos : 0 < M := by positivity
  have hexpM : 12 * K * L * ((d : ℝ) * (|t| + 4)) ≤ Real.exp M := by
    have h1 : 12 * K = Real.exp (Real.log (12 * K)) := (Real.exp_log (by linarith)).symm
    have h2 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have h3 : (d : ℝ) * (|t| + 4) = Real.exp L := (Real.exp_log (by linarith)).symm
    calc 12 * K * L * ((d : ℝ) * (|t| + 4))
        ≤ Real.exp (Real.log (12 * K)) * Real.exp L * Real.exp L := by
          rw [← h1, h3]; gcongr
      _ = Real.exp (Real.log (12 * K) + 2 * L) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (by dsimp [M]; nlinarith only [hL1, hlog12K_pos])
  -- Term 0: principal character at 1 + η
  let s0 : ℂ := ((1 + η : ℝ) : ℂ)
  have hT0 : -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s0 /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) s0).re ≤ K * L + C₀ := by
    have h1 := norm_logDeriv_LFunction_le_vonMangoldt (1 : DirichletCharacter ℂ d)
      (s := s0) (by simp [s0, hη_pos])
    have h2 := hzeta_ld η hη_pos (by linarith)
    have hre := Complex.abs_re_le_norm
      (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s0 /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) s0)
    have hinv : 1 / η = K * L := by dsimp [η]; field_simp
    simp only [s0, Complex.ofReal_re] at h1
    linarith [neg_le_abs ((deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s0 /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) s0).re)]
  -- Term 1: χ at 1 + η + t * I (with zero ρ)
  let s1 : ℂ := s0 + t * I
  have hs1_re : s1.re = 1 + η := by simp [s1, s0]
  have hT1 : -(deriv (DirichletCharacter.LFunction χ) s1 /
      DirichletCharacter.LFunction χ s1).re ≤ 16 * M - 1 / (η + δ) := by
    have hbd : ∀ z ∈ sphere s1 (1 / 2),
        ‖DirichletCharacter.LFunction χ z / DirichletCharacter.LFunction χ s1‖ ≤ Real.exp M := by
      intro z hz
      have hzn : ‖z - s1‖ = 1 / 2 := by simpa [mem_sphere, dist_eq_norm] using hz
      have hz_re : 1 / 2 ≤ z.re := by
        have := Complex.abs_re_le_norm (z - s1)
        rw [Complex.sub_re, hs1_re, hzn] at this
        linarith [neg_le_abs (z.re - (1 + η))]
      have hz_norm : ‖z‖ ≤ |t| + 4 := by
        have hs1n : ‖s1‖ ≤ 2 + |t| := by
          have := Complex.norm_le_abs_re_add_abs_im s1
          simp only [s1, s0, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, mul_one, zero_add] at this
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 + η)] at this
          linarith
        calc ‖z‖ = ‖(z - s1) + s1‖ := by ring_nf
          _ ≤ ‖z - s1‖ + ‖s1‖ := norm_add_le _ _
          _ ≤ |t| + 4 := by linarith
      rw [div_eq_mul_inv, norm_mul]
      have hL := norm_LFunction_le hχ hz_re
      have hinv := norm_inv_LFunction_le χ hη_pos (by linarith) hs1_re
      have hinv' : 2 / η = 2 * K * L := by dsimp [η]; rw [div_div_eq_mul_div, div_one]; ring
      rw [hinv'] at hinv
      calc _ ≤ (3 * (d : ℝ) * (|t| + 4)) * (2 * K * L) :=
            mul_le_mul (hL.trans (by gcongr)) hinv (norm_nonneg _) (by positivity)
        _ ≤ 12 * K * L * ((d : ℝ) * (|t| + 4)) := by
            have hnn : 0 ≤ K * L * ((d : ℝ) * (|t| + 4)) := by positivity
            linarith only [hnn]
        _ ≤ Real.exp M := hexpM
    have hloc := (neg_re_logDeriv_le (f := DirichletCharacter.LFunction χ)
      (c := s1) (R := 1 / 2) (R' := 1) (M := M) (by norm_num) (by norm_num) hM_pos
      (fun z _ => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by linarith))
      hbd
      (fun w _ hw0 => by
        by_contra hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by linarith) hw0)).2
    have hdiff : s1 - ρ = ((η + δ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s1, s0, δ, t]
      ring
    have hρ_mem : ρ ∈ closedBall s1 ((1 / 2 : ℝ) / 2) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdiff, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      have : 1 / (10 * K * L) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h1 := hloc ρ hρ_mem hρ_zero
    rw [hdiff, one_div ((η + δ : ℝ) : ℂ), ← Complex.ofReal_inv, Complex.ofReal_re, ← one_div] at h1
    linarith
  -- Term 2: χ^2 at 1 + η + 2 * t * I
  let s2 : ℂ := s0 + (2 * t : ℝ) * I
  have hs2_re : s2.re = 1 + η := by simp [s2, s0]
  have hs2_im : s2.im = 2 * t := by simp [s2, s0]
  have hT2 : -(deriv (DirichletCharacter.LFunction (χ ^ 2)) s2 /
      DirichletCharacter.LFunction (χ ^ 2) s2).re ≤ 16 * M + CP := by
    have hs2n : ‖s2‖ ≤ 2 + 2 * |t| := by
      have := Complex.norm_le_abs_re_add_abs_im s2
      rw [hs2_re, hs2_im, abs_of_nonneg (by linarith : 0 ≤ 1 + η), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      linarith
    by_cases hχ2 : χ ^ 2 = 1
    · have ht1 : 1 < |t| := by
        by_contra hle; exact hq_small ⟨hχ2, by linarith⟩
      have hbd : ∀ z ∈ sphere s2 (1 / 2),
          ‖riemannZeta z / riemannZeta s2‖ ≤ Real.exp M := by
        intro z hz
        have hzn : ‖z - s2‖ = 1 / 2 := by simpa [mem_sphere, dist_eq_norm] using hz
        have hz_re : 1 / 2 ≤ z.re := by
          have := Complex.abs_re_le_norm (z - s2)
          rw [Complex.sub_re, hs2_re, hzn] at this
          linarith [neg_le_abs (z.re - (1 + η))]
        have hz_im_ge : 1 ≤ |z.im| := by
          have h1 := Complex.abs_im_le_norm (z - s2)
          rw [Complex.sub_im, hs2_im, hzn] at h1
          have h2 : |2 * t| = 2 * |t| := by rw [abs_mul]; norm_num
          have h3 := abs_sub_abs_le_abs_sub (2 * t) z.im
          rw [abs_sub_comm] at h3
          linarith
        have hz_im_ne : z.im ≠ 0 := abs_pos.mp (by linarith)
        have hz1_ge : 1 ≤ ‖z - 1‖ := by
          have := Complex.abs_im_le_norm (z - 1)
          simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
          linarith
        have hz_norm : ‖z‖ ≤ 2 * |t| + 5 / 2 := by
          calc ‖z‖ = ‖(z - s2) + s2‖ := by ring_nf
            _ ≤ ‖z - s2‖ + ‖s2‖ := norm_add_le _ _
            _ ≤ 2 * |t| + 5 / 2 := by linarith
        have hZ : ‖riemannZeta z‖ ≤ 6 * (d : ℝ) * (|t| + 4) := by
          have h1 := norm_riemannZeta_le hz_re hz_im_ne
          have h2 : 1 / ‖z - 1‖ ≤ 1 := (div_le_one (by linarith only [hz1_ge])).mpr hz1_ge
          have h3 : ‖riemannZeta z‖ ≤ 6 * (|t| + 4) := by linarith only [h1, h2, hz_norm]
          have h4 : 0 ≤ |t| + 4 := by linarith only [ht1]
          nlinarith only [h3, hd1, h4]
        have hinv := norm_inv_riemannZeta_le hη_pos (by linarith) hs2_re
        rw [show 2 / η = 2 * K * L by dsimp [η]; rw [div_div_eq_mul_div, div_one]; ring] at hinv
        rw [div_eq_mul_inv, norm_mul]
        calc _ ≤ (6 * (d : ℝ) * (|t| + 4)) * (2 * K * L) :=
              mul_le_mul hZ hinv (norm_nonneg _) (by positivity)
          _ = 12 * K * L * ((d : ℝ) * (|t| + 4)) := by ring
          _ ≤ Real.exp M := hexpM
      have hloc := (neg_re_logDeriv_le (f := riemannZeta)
        (c := s2) (R := 1 / 2) (R' := 1) (M := M) (by norm_num) (by norm_num) hM_pos
        (fun z hz => by
          apply (differentiableAt_riemannZeta ?_).differentiableWithinAt
          intro hz1; subst hz1
          have hzn : ‖(1 : ℂ) - s2‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
          have him := Complex.abs_im_le_norm ((1 : ℂ) - s2)
          simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, hs2_im, abs_mul] at him
          norm_num at him; linarith)
        (riemannZeta_ne_zero_of_one_le_re (by linarith))
        hbd
        (fun w _ hw0 => by
          by_contra hge
          exact riemannZeta_ne_zero_of_one_le_re (by linarith) hw0)).1
      rw [hχ2]
      have hcmp := neg_re_logDeriv_triv_le_zeta (d := d) (s := s2) (by linarith)
      have hsumP : ∑ p ∈ d.primeFactors, Real.log p ≤ CP := by
        calc ∑ p ∈ d.primeFactors, Real.log p
            ≤ ∑ p ∈ basePrimes, Real.log p :=
              Finset.sum_le_sum_of_subset_of_nonneg hd.2 (fun p hp _ => by
                rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
                exact Real.log_nonneg (by exact_mod_cast (by have := basePrime_ge_three i; omega : 1 ≤ basePrime i)))
          _ ≤ ∑ _p ∈ basePrimes, Real.log 29 := Finset.sum_le_sum (fun p hp => by
                rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
                exact Real.log_le_log (by exact_mod_cast (basePrime_prime i).pos)
                  (by exact_mod_cast basePrime_le_29 i))
          _ = CP := by simp [CP, basePrimes_card]
      linarith
    · have hbd : ∀ z ∈ sphere s2 (1 / 2),
          ‖DirichletCharacter.LFunction (χ ^ 2) z /
            DirichletCharacter.LFunction (χ ^ 2) s2‖ ≤ Real.exp M := by
        intro z hz
        have hzn : ‖z - s2‖ = 1 / 2 := by simpa [mem_sphere, dist_eq_norm] using hz
        have hz_re : 1 / 2 ≤ z.re := by
          have := Complex.abs_re_le_norm (z - s2)
          rw [Complex.sub_re, hs2_re, hzn] at this
          linarith [neg_le_abs (z.re - (1 + η))]
        have hz_norm : ‖z‖ ≤ 2 * (|t| + 4) := by
          calc ‖z‖ = ‖(z - s2) + s2‖ := by ring_nf
            _ ≤ ‖z - s2‖ + ‖s2‖ := norm_add_le _ _
            _ ≤ 2 * (|t| + 4) := by linarith
        have hL := norm_LFunction_le hχ2 hz_re
        have hinv := norm_inv_LFunction_le (χ ^ 2) hη_pos (by linarith) hs2_re
        rw [show 2 / η = 2 * K * L by dsimp [η]; rw [div_div_eq_mul_div, div_one]; ring] at hinv
        rw [div_eq_mul_inv, norm_mul]
        calc _ ≤ (3 * (d : ℝ) * (2 * (|t| + 4))) * (2 * K * L) :=
              mul_le_mul (hL.trans (by gcongr)) hinv (norm_nonneg _) (by positivity)
          _ = 12 * K * L * ((d : ℝ) * (|t| + 4)) := by ring
          _ ≤ Real.exp M := hexpM
      have hloc := (neg_re_logDeriv_le (f := DirichletCharacter.LFunction (χ ^ 2))
        (c := s2) (R := 1 / 2) (R' := 1) (M := M) (by norm_num) (by norm_num) hM_pos
        (fun z _ => (DirichletCharacter.differentiableAt_LFunction (χ ^ 2) z
          (Or.inr hχ2)).differentiableWithinAt)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inl hχ2) (by linarith))
        hbd
        (fun w _ hw0 => by
          by_contra hge
          exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inl hχ2)
            (by linarith) hw0)).1
      linarith
  have h341 := three_four_one χ hη_pos t
  have hup : 4 / (η + δ) ≤ (7 / 2 : ℝ) * (K * L) := by
    have h1 : 4 / (η + δ) ≤ 3 * (K * L + C₀) + 80 * M + CP := by
      dsimp [s0, s1, s2] at hT0 hT1 hT2
      have h4 : 4 / (η + δ) = 4 * (1 / (η + δ)) := by ring
      linarith only [h341, hT0, hT1, hT2, h4]
    have h2 : 3 * C₀ + CP ≤ (3 * C₀ + CP) * L := by nlinarith only [hC₀_ge, hCP_nn, hL1]
    dsimp [M] at h1
    nlinarith only [h1, h2, hK_dom, hL_pos]
  have hηδ_le : η + δ ≤ 11 / (10 * K * L) := by
    have h10 : η = 10 / (10 * K * L) := by dsimp [η]; field_simp
    have h11 : 11 / (10 * K * L) = 10 / (10 * K * L) + 1 / (10 * K * L) := by ring
    linarith only [h10, h11, hδ_le]
  have hlo : (40 / 11 : ℝ) * (K * L) ≤ 4 / (η + δ) := by
    rw [le_div_iff₀ (by linarith)]
    calc (40 / 11 : ℝ) * (K * L) * (η + δ)
        ≤ (40 / 11 : ℝ) * (K * L) * (11 / (10 * K * L)) :=
          mul_le_mul_of_nonneg_left hηδ_le (by positivity)
      _ = 4 := by field_simp; ring
  linarith

/-- Uniform zero-freeness and `O(log²(d(|t|+5)))` bound on `L'/L(χ, s)` for nontrivial
`χ` modulo any odd `P`-smooth `d`. -/
theorem exists_logDeriv_bound :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 64 ∧ 1 ≤ C₁ ∧
      ∀ (d : ℕ) [NeZero d], IsPSmooth d →
        ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 →
          ∀ s : ℂ, 1 - c₁ / Real.log ((d : ℝ) * (|s.im| + 5)) ≤ s.re → s.re ≤ 2 →
            DirichletCharacter.LFunction χ s ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
              C₁ * (Real.log ((d : ℝ) * (|s.im| + 5))) ^ 2 := by
  obtain ⟨c, hc_pos, hc_le, hzf⟩ := exists_zero_free_region
  obtain ⟨C₀, hC₀_ge, hzeta_ld⟩ := exists_zeta_logDeriv_bound
  let c₁ : ℝ := c / 16
  let C₁ : ℝ := max 1 (max (16 / c + C₀) ((16 / c) * (Real.log (96 / c) + 2)))
  refine ⟨c₁, C₁, by positivity, by dsimp [c₁]; linarith, le_max_left _ _, ?_⟩
  intro d _ hd χ hχ s hs_lo hs_hi
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
  let L5 : ℝ := Real.log ((d : ℝ) * (|s.im| + 5))
  have harg5 : (5 : ℝ) ≤ (d : ℝ) * (|s.im| + 5) := by nlinarith [abs_nonneg s.im]
  have hL5_ge1 : 1 ≤ L5 := one_le_log_four.trans (Real.log_le_log (by norm_num) (by linarith))
  have hL5_pos : 0 < L5 := by linarith
  have hzf_near : ∀ z : ℂ, |z.im| ≤ |s.im| + 1 → 1 - c / L5 ≤ z.re →
      DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z hzim hzre
    apply hzf d hd χ hχ z
    have harg4 : (4 : ℝ) ≤ (d : ℝ) * (|z.im| + 4) := by nlinarith [abs_nonneg z.im]
    have hL4_pos : 0 < Real.log ((d : ℝ) * (|z.im| + 4)) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_four.trans (Real.log_le_log (by norm_num) harg4))
    have hL4_le : Real.log ((d : ℝ) * (|z.im| + 4)) ≤ L5 :=
      Real.log_le_log (by linarith) (by nlinarith)
    have : c / L5 ≤ c / Real.log ((d : ℝ) * (|z.im| + 4)) :=
      div_le_div_of_nonneg_left hc_pos.le hL4_pos hL4_le
    linarith
  refine ⟨hzf_near s (by linarith) (by
    have : c₁ / L5 ≤ c / L5 := div_le_div_of_nonneg_right (by dsimp [c₁]; linarith) hL5_pos.le
    linarith), ?_⟩
  by_cases hright : 1 + c / (16 * L5) ≤ s.re
  · let η : ℝ := s.re - 1
    have hη_ge : c / (16 * L5) ≤ η := by dsimp [η]; linarith
    have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_ge
    have h1 := norm_logDeriv_LFunction_le_vonMangoldt χ (s := s) (by linarith)
    have h2 := hzeta_ld η hη_pos (by dsimp [η]; linarith)
    rw [show 1 + η = s.re by dsimp [η]; ring] at h2
    have hinv : 1 / η ≤ (16 / c) * L5 := by
      calc 1 / η ≤ 1 / (c / (16 * L5)) := one_div_le_one_div_of_le (by positivity) hη_ge
        _ = (16 / c) * L5 := by field_simp
    have hC : 16 / c + C₀ ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ (16 / c) * L5 + C₀ := by linarith
      _ ≤ (16 / c + C₀) * L5 ^ 2 := by
          have h16c : 0 < 16 / c := by positivity
          have hL5sq : L5 ≤ L5 ^ 2 := by nlinarith only [hL5_ge1]
          nlinarith only [h16c, hC₀_ge, hL5_ge1, hL5sq]
      _ ≤ C₁ * L5 ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  · push Not at hright
    let η : ℝ := c / (16 * L5)
    let R : ℝ := c / (2 * L5)
    let cpt : ℂ := ((1 + η : ℝ) : ℂ) + s.im * I
    have hη_pos : 0 < η := by positivity
    have hR_pos : 0 < R := by positivity
    have hR_le : R ≤ 1 / 8 := by
      dsimp [R]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hη_le1 : η ≤ 1 := by
      dsimp [η]; rw [div_le_one (by positivity)]; nlinarith
    have hcpt_re : cpt.re = 1 + η := by simp [cpt]
    have hcpt_im : cpt.im = s.im := by simp [cpt]
    let M : ℝ := (Real.log (96 / c) + 2) * L5
    have hlog96 : 0 < Real.log (96 / c) := Real.log_pos (by rw [one_lt_div hc_pos]; linarith)
    have hM_pos : 0 < M := by positivity
    have hne : ∀ z ∈ ball cpt R, DirichletCharacter.LFunction χ z ≠ 0 := by
      intro z hz
      have hzn : ‖z - cpt‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      apply hzf_near z
      · have h1 := Complex.abs_im_le_norm (z - cpt)
        rw [Complex.sub_im, hcpt_im] at h1
        have h2 := abs_sub_abs_le_abs_sub z.im s.im
        linarith
      · have h1 := Complex.abs_re_le_norm (z - cpt)
        rw [Complex.sub_re, hcpt_re] at h1
        have hRc : R ≤ c / L5 := by
          dsimp [R]; exact div_le_div_of_nonneg_left hc_pos.le hL5_pos (by linarith)
        linarith [neg_le_abs (z.re - (1 + η))]
    have hbd : ∀ z ∈ ball cpt R,
        ‖DirichletCharacter.LFunction χ z / DirichletCharacter.LFunction χ cpt‖ ≤ Real.exp M := by
      intro z hz
      have hzn : ‖z - cpt‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      have hz_re : 1 / 2 ≤ z.re := by
        have h1 := Complex.abs_re_le_norm (z - cpt)
        rw [Complex.sub_re, hcpt_re] at h1
        linarith [neg_le_abs (z.re - (1 + η))]
      have hz_norm : ‖z‖ ≤ |s.im| + 5 := by
        have hcn : ‖cpt‖ ≤ 2 + |s.im| := by
          have := Complex.norm_le_abs_re_add_abs_im cpt
          rw [hcpt_re, hcpt_im, abs_of_nonneg (by linarith : 0 ≤ 1 + η)] at this
          linarith
        calc ‖z‖ = ‖(z - cpt) + cpt‖ := by ring_nf
          _ ≤ ‖z - cpt‖ + ‖cpt‖ := norm_add_le _ _
          _ ≤ |s.im| + 5 := by linarith
      have hL := norm_LFunction_le hχ hz_re
      have hinv := norm_inv_LFunction_le χ hη_pos hη_le1 hcpt_re
      rw [show 2 / η = 32 / c * L5 by dsimp [η]; field_simp; ring] at hinv
      rw [div_eq_mul_inv, norm_mul]
      have h1 : 96 / c = Real.exp (Real.log (96 / c)) := (Real.exp_log (by positivity)).symm
      have h2 : L5 ≤ Real.exp L5 := by linarith [Real.add_one_le_exp L5]
      have h3 : (d : ℝ) * (|s.im| + 5) = Real.exp L5 := (Real.exp_log (by linarith)).symm
      calc _ ≤ (3 * (d : ℝ) * (|s.im| + 5)) * (32 / c * L5) :=
            mul_le_mul (hL.trans (by gcongr)) hinv (norm_nonneg _) (by positivity)
        _ = (96 / c) * L5 * ((d : ℝ) * (|s.im| + 5)) := by ring
        _ ≤ Real.exp (Real.log (96 / c)) * Real.exp L5 * Real.exp L5 := by
            rw [← h1, h3]; gcongr
        _ = Real.exp (Real.log (96 / c) + 2 * L5) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp M := Real.exp_le_exp.mpr (by dsimp [M]; nlinarith only [hL5_ge1, hlog96])
    have hloc := (norm_logDeriv_le_of_ne_zero hR_pos hM_pos
      (fun z _ => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt)
      hne hbd).2
    have hs_mem : s ∈ closedBall cpt (R / 4) := by
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : s - cpt = ((s.re - (1 + η) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cpt]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have heq1 : c₁ / L5 = η := by dsimp [c₁, η]; ring
      have heq2 : R / 4 = 2 * η := by dsimp [R, η]; ring
      constructor <;> linarith
    have hC : (16 / c) * (Real.log (96 / c) + 2) ≤ C₁ :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ 8 * M / R := hloc s hs_mem
      _ = (16 / c) * (Real.log (96 / c) + 2) * L5 ^ 2 := by
          dsimp [M, R]; field_simp; ring
      _ ≤ C₁ * L5 ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)

end LoopsUnboundedAux
