module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace LoopsUnboundedAux

open Complex Metric Filter
open scoped Topology

/-- A nonvanishing holomorphic function on an open ball admits a holomorphic logarithm
vanishing at the center. -/
private lemma exists_holomorphic_log_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (hne : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c R) ∧ h c = 0 ∧
      (∀ z ∈ ball c R, Complex.exp (h z) = g z / g c) ∧
      (∀ z ∈ ball c R, deriv h z = deriv g z / g z) := by
  have hgd : DifferentiableOn ℂ (deriv g) (ball c R) :=
    hg.deriv isOpen_ball
  have hld : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c R) :=
    hgd.div hg hne
  obtain ⟨F, hF⟩ := hld.isExactOn_ball
  let h : ℂ → ℂ := fun z => F z - F c
  have hh_deriv : ∀ z ∈ ball c R, HasDerivAt h (deriv g z / g z) z :=
    fun z hz => (hF z hz).sub_const (F c)
  have hh_diff : DifferentiableOn ℂ h (ball c R) :=
    fun z hz => (hh_deriv z hz).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ ball c R, g z * Complex.exp (-h z) = g c := by
    let φ : ℂ → ℂ := fun z => g z * Complex.exp (-h z)
    have hφ_deriv : ∀ z ∈ ball c R, HasDerivAt φ 0 z := by
      intro z hz
      have h1 : HasDerivAt g (deriv g z) z :=
        (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h2 : HasDerivAt (fun w => Complex.exp (-h w))
          (Complex.exp (-h z) * -(deriv g z / g z)) z :=
        (hh_deriv z hz).neg.cexp
      have h3 := h1.mul h2
      have hgz : g z ≠ 0 := hne z hz
      convert h3 using 1
      field_simp [hgz]
      ring
    have hφ_diff : DifferentiableOn ℂ φ (ball c R) :=
      fun z hz => (hφ_deriv z hz).differentiableAt.differentiableWithinAt
    intro z hz
    have heq : φ z = φ c := by
      apply (convex_ball c R).is_const_of_fderivWithin_eq_zero hφ_diff
      · intro w hw
        have hw' := (hφ_deriv w hw).hasFDerivAt.fderiv
        rw [fderivWithin_of_isOpen isOpen_ball hw, hw']
        ext; simp
      · exact hz
      · exact mem_ball_self hR
    simpa [φ, h] using heq
  refine ⟨h, hh_diff, by simp [h], fun z hz => ?_, fun z hz => (hh_deriv z hz).deriv⟩
  have hc_ne : g c ≠ 0 := hne c (mem_ball_self hR)
  have hz' := hconst z hz
  rw [Complex.exp_neg] at hz'
  have hexp_ne : Complex.exp (h z) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hc_ne, hexp_ne] at hz' ⊢
  linear_combination -hz'

/-- Borel–Carathéodory + Cauchy estimate for `f'/f` of a nonvanishing holomorphic function
on `ball c R`, both at the center (`4 M / R`) and on `closedBall c (R / 4)` (`8 M / R`). -/
theorem norm_logDeriv_le_of_ne_zero {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hne : ∀ z ∈ ball c R, f z ≠ 0)
    (hbd : ∀ z ∈ ball c R, ‖f z / f c‖ ≤ Real.exp M) :
    ‖deriv f c / f c‖ ≤ 4 * M / R ∧
      ∀ z ∈ closedBall c (R / 4), ‖deriv f z / f z‖ ≤ 8 * M / R := by
  obtain ⟨h, hh_diff, hhc, hh_exp, hh_deriv⟩ := exists_holomorphic_log_ball hR hf hne
  let h0 : ℂ → ℂ := fun w => h (c + w)
  have hh0_diff : DifferentiableOn ℂ h0 (ball 0 R) := by
    intro w hw
    have hcw : c + w ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
    exact ((hh_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
      (differentiableAt_const c |>.add differentiableAt_id)).differentiableWithinAt
  have hh0_re : Set.MapsTo h0 (ball 0 R) {z : ℂ | z.re ≤ M} := by
    intro w hw
    have hcw : c + w ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
    change (h (c + w)).re ≤ M
    have h1 : Real.exp (h (c + w)).re = ‖f (c + w) / f c‖ := by
      rw [← Complex.norm_exp, hh_exp _ hcw]
    exact Real.exp_le_exp.mp (h1.le.trans (hbd _ hcw))
  have hh_half : ∀ z ∈ closedBall c (R / 2), ‖h z‖ ≤ 2 * M := by
    intro z hz
    have hzn : ‖z - c‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hw : z - c ∈ ball 0 R := by simp only [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hM hh0_diff hh0_re hR hw (by simp [h0, hhc])
    have heq : h0 (z - c) = h z := by simp [h0]
    rw [heq] at hbc
    have hden : R / 2 ≤ R - ‖z - c‖ := by linarith
    have hden_pos : 0 < R - ‖z - c‖ := by linarith
    refine hbc.trans ?_
    rw [div_le_iff₀ hden_pos]
    nlinarith
  constructor
  · rw [← hh_deriv c (mem_ball_self hR)]
    have hsub : closedBall c (R / 2) ⊆ ball c R := closedBall_subset_ball (by linarith)
    have hd : DiffContOnCl ℂ h (ball c (R / 2)) :=
      hh_diff.diffContOnCl_ball hsub
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < R / 2) hd
      (fun z hz => hh_half z (sphere_subset_closedBall hz))
    calc ‖deriv h c‖ ≤ 2 * M / (R / 2) := h1
      _ = 4 * M / R := by ring
  · intro z hz
    have hzn : ‖z - c‖ ≤ R / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hzb : z ∈ ball c R := by simp only [mem_ball, dist_eq_norm]; linarith
    rw [← hh_deriv z hzb]
    have hsub : closedBall z (R / 4) ⊆ closedBall c (R / 2) := by
      intro w hw
      have hwn : ‖w - z‖ ≤ R / 4 := by simpa [mem_closedBall, dist_eq_norm] using hw
      simp only [mem_closedBall, dist_eq_norm]
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ R / 2 := by linarith
    have hsubR : closedBall z (R / 4) ⊆ ball c R :=
      hsub.trans (closedBall_subset_ball (by linarith))
    have hd : DiffContOnCl ℂ h (ball z (R / 4)) :=
      hh_diff.diffContOnCl_ball hsubR
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < R / 4) hd
      (fun w hw => hh_half w (hsub (sphere_subset_closedBall hw)))
    calc ‖deriv h z‖ ≤ 2 * M / (R / 4) := h1
      _ = 8 * M / R := by ring

/-- Factor out a single zero `ρ` of a holomorphic function `f` on `ball c R'` with `f c ≠ 0`. -/
private lemma factor_out_zero {f : ℂ → ℂ} {c ρ : ℂ} {R' : ℝ} (hR' : 0 < R')
    (hf : DifferentiableOn ℂ f (ball c R')) (hfc : f c ≠ 0)
    (hρ : ρ ∈ ball c R') (hfρ : f ρ = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), 1 ≤ m ∧ DifferentiableOn ℂ g (ball c R') ∧
      g ρ ≠ 0 ∧ ∀ z : ℂ, f z = (z - ρ) ^ m * g z := by
  have han : AnalyticOnNhd ℂ f (ball c R') := hf.analyticOnNhd isOpen_ball
  have hnot_ev0 : ¬ (f =ᶠ[𝓝 ρ] 0) := by
    intro hev
    have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball c R').isPreconnected hρ hev
    exact hfc (heq (mem_ball_self hR'))
  obtain ⟨m, h, hh_an, hh_ne, hh_ev⟩ :=
    (han ρ hρ).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev0
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    have := hh_ev.self_of_nhds
    simp [hm0', hfρ] at this
    exact hh_ne this.symm
  let g : ℂ → ℂ := fun z => if z = ρ then h ρ else f z / (z - ρ) ^ m
  have hg_eq : ∀ z : ℂ, f z = (z - ρ) ^ m * g z := by
    intro z
    by_cases hz : z = ρ
    · subst hz; simp [g, hfρ, zero_pow (by omega : m ≠ 0)]
    · have hne : (z - ρ) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hz)
      simp [g, hz, mul_div_cancel₀ _ hne]
  have hg_diff : DifferentiableOn ℂ g (ball c R') := by
    intro z hz
    by_cases hzρ : z = ρ
    · subst hzρ
      have hev : g =ᶠ[𝓝 z] h := by
        filter_upwards [hh_ev] with w hw
        by_cases hwz : w = z
        · simp [g, hwz]
        · have hne : (w - z) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hwz)
          simp only [g, hwz, ↓reduceIte, hw, smul_eq_mul, mul_div_cancel_left₀ _ hne]
      exact (hh_an.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hne_ev : ∀ᶠ w in 𝓝 z, w ≠ ρ := isOpen_ne.mem_nhds hzρ
      have hev : g =ᶠ[𝓝 z] fun w => f w / (w - ρ) ^ m := by
        filter_upwards [hne_ev] with w hw
        simp [g, hw]
      have hd : DifferentiableAt ℂ (fun w => f w / (w - ρ) ^ m) z :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hz)).div
          ((differentiableAt_id.sub_const ρ).pow m)
          (pow_ne_zero m (sub_ne_zero.mpr hzρ))
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  exact ⟨m, g, hm_pos, hg_diff, by simp [g, hh_ne], hg_eq⟩

private lemma finite_zeros_closedBall {f : ℂ → ℂ} {c : ℂ} {r R' : ℝ}
    (hR' : 0 < R') (hr : r < R')
    (hf : DifferentiableOn ℂ f (ball c R')) (hfc : f c ≠ 0) :
    {z ∈ closedBall c r | f z = 0}.Finite := by
  have han : AnalyticOnNhd ℂ f (ball c R') := hf.analyticOnNhd isOpen_ball
  have hsub : closedBall c r ⊆ ball c R' := closedBall_subset_ball hr
  have hK : IsCompact {z ∈ closedBall c r | f z = 0} := by
    have hcont : ContinuousOn f (closedBall c r) := (hf.mono hsub).continuousOn
    exact (isCompact_closedBall c r).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      (fun z hz => hz.1)
  refine hK.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  have hzb : z ∈ ball c R' := hsub hz.1
  rcases (han z hzb).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball c R').isPreconnected hzb h0
    exact hfc (heq (mem_ball_self hR'))
  · rw [Filter.inf_principal_eq_bot]
    filter_upwards [hne] with w hw hwz
    exact hw hwz.2

private lemma neg_re_logDeriv_aux {c : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hM : 0 < M) (S : Finset ℂ) :
    ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball c R') →
      f c ≠ 0 →
      (∀ z ∈ sphere c R, ‖f z / f c‖ ≤ Real.exp M) →
      (∀ z ∈ closedBall c (R / 2), f z = 0 → z ∈ S) →
      (∀ ρ ∈ S, ρ ∈ closedBall c (R / 2) ∧ ρ.re < c.re) →
      -(deriv f c / f c).re ≤
        8 * M / R - ∑ ρ ∈ S, (if f ρ = 0 then (1 / (c - ρ)).re else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro f hf hfc hbd hzeros _
    simp only [Finset.sum_empty, sub_zero]
    have hsub : closedBall c R ⊆ ball c R' := closedBall_subset_ball hRR'
    have hd : DiffContOnCl ℂ (fun z => f z / f c) (ball c R) :=
      (hf.div_const (f c)).diffContOnCl_ball hsub
    have hmax : ∀ z ∈ ball c (R / 2), ‖f z / f c‖ ≤ Real.exp M := by
      intro z hz
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      · intro w hw
        rw [frontier_ball c hR.ne'] at hw
        exact hbd w hw
      · exact subset_closure (ball_subset_ball (by linarith) hz)
    have hne : ∀ z ∈ ball c (R / 2), f z ≠ 0 := by
      intro z hz hfz
      exact Finset.notMem_empty z (hzeros z (ball_subset_closedBall hz) hfz)
    have h1 := (norm_logDeriv_le_of_ne_zero (by linarith : 0 < R / 2) hM
      (hf.mono (ball_subset_ball (by linarith))) hne hmax).1
    have hre : -(deriv f c / f c).re ≤ ‖deriv f c / f c‖ := by
      have := Complex.abs_re_le_norm (deriv f c / f c)
      linarith [neg_le_abs (deriv f c / f c).re]
    calc -(deriv f c / f c).re ≤ ‖deriv f c / f c‖ := hre
      _ ≤ 4 * M / (R / 2) := h1
      _ = 8 * M / R := by ring
  | @insert ρ S hρS ih =>
    intro f hf hfc hbd hzeros hS
    have hρ_info := hS ρ (Finset.mem_insert_self ρ S)
    have hS' : ∀ σ ∈ S, σ ∈ closedBall c (R / 2) ∧ σ.re < c.re :=
      fun σ hσ => hS σ (Finset.mem_insert_of_mem hσ)
    rw [Finset.sum_insert hρS]
    by_cases hfρ : f ρ = 0
    · have hR' : 0 < R' := hR.trans hRR'
      have hρb : ρ ∈ ball c R' :=
        closedBall_subset_ball (by linarith) hρ_info.1
      obtain ⟨m, g, hm, hg, hgρ, hfg⟩ := factor_out_zero hR' hf hfc hρb hfρ
      have hcρ : c - ρ ≠ 0 := by
        intro h0; have : c = ρ := sub_eq_zero.mp h0; exact hfc (this ▸ hfρ)
      have hgc : g c ≠ 0 := by
        intro h0; apply hfc; rw [hfg c, h0, mul_zero]
      have hg_bd : ∀ z ∈ sphere c R, ‖g z / g c‖ ≤ Real.exp M := by
        intro z hz
        have hzn : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
        have hρn : ‖ρ - c‖ ≤ R / 2 := by
          simpa [mem_closedBall, dist_eq_norm] using hρ_info.1
        have hcρn : ‖c - ρ‖ ≤ R / 2 := by rwa [norm_sub_rev]
        have hzρn : R / 2 ≤ ‖z - ρ‖ := by
          have : ‖z - c‖ ≤ ‖z - ρ‖ + ‖ρ - c‖ := by
            calc ‖z - c‖ = ‖(z - ρ) + (ρ - c)‖ := by ring_nf
              _ ≤ ‖z - ρ‖ + ‖ρ - c‖ := norm_add_le _ _
          linarith
        have hzρ_ne : z - ρ ≠ 0 := norm_pos_iff.mp (by linarith)
        have hratio : g z / g c = (f z / f c) * ((c - ρ) / (z - ρ)) ^ m := by
          rw [hfg z, hfg c, div_pow]
          field_simp [hcρ, hzρ_ne, hgc]
        rw [hratio, norm_mul, norm_pow, norm_div (c - ρ) (z - ρ)]
        have hle1 : ‖c - ρ‖ / ‖z - ρ‖ ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith)
        have hpow1 : (‖c - ρ‖ / ‖z - ρ‖) ^ m ≤ 1 :=
          pow_le_one₀ (by positivity) hle1
        calc ‖f z / f c‖ * (‖c - ρ‖ / ‖z - ρ‖) ^ m
            ≤ ‖f z / f c‖ * 1 := mul_le_mul_of_nonneg_left hpow1 (norm_nonneg _)
          _ = ‖f z / f c‖ := mul_one _
          _ ≤ Real.exp M := hbd z hz
      have hg_zeros : ∀ z ∈ closedBall c (R / 2), g z = 0 → z ∈ S := by
        intro z hz hgz
        have hfz : f z = 0 := by rw [hfg z, hgz, mul_zero]
        rcases Finset.mem_insert.mp (hzeros z hz hfz) with rfl | h
        · exact (hgρ hgz).elim
        · exact h
      have hih := ih g hg hgc hg_bd hg_zeros hS'
      have hsum_eq : ∑ σ ∈ S, (if g σ = 0 then (1 / (c - σ)).re else 0) =
          ∑ σ ∈ S, (if f σ = 0 then (1 / (c - σ)).re else 0) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hσρ : σ - ρ ≠ 0 := sub_ne_zero.mpr (fun h => hρS (h ▸ hσ))
        have hiff : f σ = 0 ↔ g σ = 0 := by
          rw [hfg σ, mul_eq_zero]
          simp [pow_ne_zero m hσρ]
        simp [hiff]
      rw [hsum_eq] at hih
      have hdf : deriv f c = (m : ℂ) * (c - ρ) ^ (m - 1) * g c + (c - ρ) ^ m * deriv g c := by
        have h1 : HasDerivAt (fun z : ℂ => (z - ρ) ^ m) ((m : ℂ) * (c - ρ) ^ (m - 1) * 1) c :=
          ((hasDerivAt_id c).sub_const ρ).pow m
        have h2 : HasDerivAt g (deriv g c) c :=
          (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR'))).hasDerivAt
        have h3 := (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall hfg)
        simpa [mul_one] using h3.deriv
      have hld : deriv f c / f c = (m : ℂ) * (1 / (c - ρ)) + deriv g c / g c := by
        rw [hdf, hfg c]
        have hpow : (c - ρ) ^ m = (c - ρ) ^ (m - 1) * (c - ρ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
        have hpm : (c - ρ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hcρ
        rw [hpow]
        field_simp [hcρ, hpm, hgc]
      have hld_re : (deriv f c / f c).re = (m : ℝ) * (1 / (c - ρ)).re + (deriv g c / g c).re := by
        rw [hld, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
        ring
      have hpos_re : 0 ≤ (1 / (c - ρ)).re := by
        rw [one_div, Complex.inv_re, Complex.sub_re]
        exact div_nonneg (by linarith [hρ_info.2]) (Complex.normSq_nonneg _)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [ite_eq_left hfρ]
      nlinarith
    · rw [ite_eq_right hfρ, zero_add]
      refine ih f hf hfc hbd (fun z hz hfz => ?_) hS'
      rcases Finset.mem_insert.mp (hzeros z hz hfz) with rfl | h
      · exact (hfρ hfz).elim
      · exact h

/-- Local Landau bound on `-Re (f'(c) / f(c))` without and with a specified zero `ρ`
in `closedBall c (R / 2)`. -/
theorem neg_re_logDeriv_le {f : ℂ → ℂ} {c : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R')) (hfc : f c ≠ 0)
    (hbd : ∀ z ∈ sphere c R, ‖f z / f c‖ ≤ Real.exp M)
    (hre : ∀ ρ ∈ closedBall c (R / 2), f ρ = 0 → ρ.re < c.re) :
    -(deriv f c / f c).re ≤ 8 * M / R ∧
      ∀ ρ ∈ closedBall c (R / 2), f ρ = 0 →
        -(deriv f c / f c).re ≤ 8 * M / R - (1 / (c - ρ)).re := by
  classical
  have hfin := finite_zeros_closedBall (hR.trans hRR') (by linarith : R / 2 < R') hf hfc
  let S := hfin.toFinset
  have hmain := neg_re_logDeriv_aux hR hRR' hM S f hf hfc hbd
    (fun z hz hfz => hfin.mem_toFinset.mpr ⟨hz, hfz⟩)
    (fun ρ hρ => let h := hfin.mem_toFinset.mp hρ; ⟨h.1, hre ρ h.1 h.2⟩)
  have hterm_nn : ∀ ρ ∈ S, 0 ≤ (if f ρ = 0 then (1 / (c - ρ)).re else 0) := by
    intro ρ hρ
    have h := hfin.mem_toFinset.mp hρ
    rw [ite_eq_left h.2, one_div, Complex.inv_re, Complex.sub_re]
    exact div_nonneg (by linarith [hre ρ h.1 h.2]) (Complex.normSq_nonneg _)
  constructor
  · have := Finset.sum_nonneg hterm_nn
    linarith
  · intro ρ hρ hfρ
    have hmem : ρ ∈ S := hfin.mem_toFinset.mpr ⟨hρ, hfρ⟩
    have hle := Finset.single_le_sum hterm_nn hmem
    rw [ite_eq_left hfρ] at hle
    linarith

end LoopsUnboundedAux
