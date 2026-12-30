module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathoverflow352937

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {G : Type*} [Group G] [MulAction G M]

/-- An open interval of `ℝ`: an open, nonempty, order-connected subset. -/
def IsOpenInterval (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ I.OrdConnected

/-- The `G`-bundles `f⁻¹(I) → I` and `f⁻¹(J) → J` are isomorphic: a `G`-equivariant
diffeomorphism `Φ : f⁻¹(I) → f⁻¹(J)` (with inverse `Ψ`) covering a diffeomorphism `φ : I → J`
(with inverse `ψ`) of the base intervals. -/
def SlabIso (f : M → ℝ) (I J : Set ℝ) : Prop :=
  ∃ (Φ Ψ : M → M) (φ ψ : ℝ → ℝ),
    MapsTo Φ (f ⁻¹' I) (f ⁻¹' J) ∧ MapsTo Ψ (f ⁻¹' J) (f ⁻¹' I) ∧
    (∀ x ∈ f ⁻¹' I, Ψ (Φ x) = x) ∧ (∀ y ∈ f ⁻¹' J, Φ (Ψ y) = y) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ (f ⁻¹' I) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ (f ⁻¹' J) ∧
    (∀ g : G, ∀ x ∈ f ⁻¹' I, Φ (g • x) = g • Φ x) ∧
    MapsTo φ I J ∧ MapsTo ψ J I ∧ (∀ t ∈ I, ψ (φ t) = t) ∧ (∀ t ∈ J, φ (ψ t) = t) ∧
    ContDiffOn ℝ ∞ φ I ∧ ContDiffOn ℝ ∞ ψ J ∧
    (∀ x ∈ f ⁻¹' I, f (Φ x) = φ (f x))

/-! ### Section 1: Global smooth inverse and 1D/bump helpers -/

/-- A smooth bijection on a real Banach space with everywhere invertible Fréchet derivative has
a smooth inverse. -/
private theorem contDiff_inv_of_bijective {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {g gInv : X → X} (hg : ContDiff ℝ ∞ g) (hinj : Function.Injective g)
    (hright : ∀ y, g (gInv y) = y)
    (hderiv : ∀ x, ∃ L : X ≃L[ℝ] X, HasFDerivAt g (L : X →L[ℝ] X) x) :
    ContDiff ℝ ∞ gInv := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨L, hL⟩ := hderiv (gInv y)
  have hca : ContDiffAt ℝ ∞ g (gInv y) := hg.contDiffAt
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hca.toOpenPartialHomeomorph g hL hne
  have hsrc : gInv y ∈ e.source := hca.mem_toOpenPartialHomeomorph_source hL hne
  have htgt : g (gInv y) ∈ e.target := hca.image_mem_toOpenPartialHomeomorph_target hL hne
  have hsymm_eq : e.symm (g (gInv y)) = gInv y := e.left_inv hsrc
  have hinv : ContDiffAt ℝ ∞ e.symm (g (gInv y)) := by
    apply e.contDiffAt_symm htgt
    · rw [hsymm_eq]; exact hL
    · rw [hsymm_eq]; exact hca
  have hev : ∀ᶠ z in nhds (g (gInv y)), e (e.symm z) = z := e.eventually_right_inverse htgt
  rw [hright y] at hinv hev
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  exact hinj (by rw [hright z]; exact hz.symm)

/-- A continuous function `ℝ → ℝ` within bounded distance of the identity is surjective. -/
private theorem surjective_of_abs_sub_le {g : ℝ → ℝ} {B : ℝ} (hg : Continuous g)
    (hB : 0 ≤ B) (hbd : ∀ x, |g x - x| ≤ B) : Function.Surjective g := by
  intro y
  have hlo : g (y - B) ≤ y := by
    have h := (abs_le.mp (hbd (y - B))).2
    linarith
  have hhi : y ≤ g (y + B) := by
    have h := (abs_le.mp (hbd (y + B))).1
    linarith
  have hle : y - B ≤ y + B := by linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hg.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- Uniform positive bound on the first `K + 1` iterated Fréchet derivatives of a compactly
supported smooth function `ℝ → ℝ`. -/
private theorem exists_iteratedFDeriv_bound {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hcs : HasCompactSupport ρ) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ K, ∀ x : ℝ, ‖iteratedFDeriv ℝ j ρ x‖ ≤ C := by
  have hstep : ∀ j : ℕ, ∃ R : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R := by
    intro j
    have hbdd : BddAbove (range fun x : ℝ => ‖iteratedFDeriv ℝ j ρ x‖) :=
      (hρ.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
        ((hcs.iteratedFDeriv j).comp_left norm_zero)
    obtain ⟨R, hR⟩ := hbdd
    exact ⟨R, fun x => hR (mem_range_self x)⟩
  choose R hR using hstep
  let C : ℝ := max (((Finset.range (K + 1)).image R).max' (by simp)) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j hj x => ?_⟩
  refine (hR j x).trans (le_trans ?_ (le_max_left _ _))
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem R (Finset.mem_range.mpr (by omega)))

/-- Scaling a compactly supported smooth function by `|δ| ≤ ε / C` bounds its iterated Fréchet
derivatives up to order `K` by `ε`. -/
private theorem norm_iteratedFDeriv_smul_le {ρ : ℝ → ℝ} {C δ ε : ℝ} {K : ℕ}
    (hρ : ContDiff ℝ ∞ ρ) (hC : 0 < C)
    (hbd : ∀ j ≤ K, ∀ x : ℝ, ‖iteratedFDeriv ℝ j ρ x‖ ≤ C)
    (hδ : |δ| ≤ ε / C) :
    ∀ j ≤ K, ∀ x : ℝ, ‖iteratedFDeriv ℝ j (δ • ρ) x‖ ≤ ε := by
  intro j hj x
  rw [iteratedFDeriv_const_smul_apply (hρ.contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_eq_abs]
  calc |δ| * ‖iteratedFDeriv ℝ j ρ x‖
      ≤ (ε / C) * C :=
        mul_le_mul hδ (hbd j hj x) (norm_nonneg _) (le_trans (abs_nonneg δ) hδ)
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-! ### Section 2: Smooth diffeomorphism from any open interval to `ℝ` -/

private theorem exists_diffeo_interval_univ {I : Set ℝ} (hI : IsOpenInterval I) :
    ∃ h hInv : ℝ → ℝ,
      MapsTo hInv univ I ∧
      (∀ x ∈ I, hInv (h x) = x) ∧
      (∀ t : ℝ, h (hInv t) = t) ∧
      ContDiffOn ℝ ∞ h I ∧
      ContDiff ℝ ∞ hInv := by
  rcases hI with ⟨hopen, hne, hord⟩
  by_cases hbl : BddBelow I <;> by_cases hba : BddAbove I
  · let a := sInf I
    let b := sSup I
    have hIeq : I = Ioo a b := by
      ext x
      constructor
      · intro hx
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
        have hxm : x - r / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq]; norm_num; linarith [abs_of_pos (half_pos hr)])
        have hxp : x + r / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq]; norm_num; linarith [abs_of_pos (half_pos hr)])
        exact ⟨lt_of_le_of_lt (csInf_le hbl hxm) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hba hxp)⟩
      · rintro ⟨hax, hxb⟩
        obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hax
        obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hne hxb
        exact hord.out hu hv ⟨hux.le, hxv.le⟩
    obtain ⟨x₀, hx₀⟩ := hne
    rw [hIeq] at hx₀
    have hab : a < b := lt_trans hx₀.1 hx₀.2
    refine ⟨fun x => Real.log (x - a) - Real.log (b - x),
      fun t => (a + b * Real.exp t) / (1 + Real.exp t), ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      rw [hIeq, mem_Ioo]
      have he : 0 < Real.exp t := Real.exp_pos t
      have hd : 0 < 1 + Real.exp t := by linarith
      constructor
      · rw [lt_div_iff₀ hd]; nlinarith
      · rw [div_lt_iff₀ hd]; nlinarith
    · intro x hx
      rw [hIeq, mem_Ioo] at hx
      have h1 : 0 < x - a := by linarith
      have h2 : 0 < b - x := by linarith
      have hexp : Real.exp (Real.log (x - a) - Real.log (b - x)) = (x - a) / (b - x) := by
        rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
      dsimp only; rw [hexp]
      have hba' : b - a ≠ 0 := by linarith
      have h2' : b - x ≠ 0 := h2.ne'
      field_simp
      ring
    · intro t
      have he : 0 < Real.exp t := Real.exp_pos t
      have hd : 0 < 1 + Real.exp t := by linarith
      have hba' : 0 < b - a := by linarith
      have hs1 : (a + b * Real.exp t) / (1 + Real.exp t) - a =
          (b - a) * Real.exp t / (1 + Real.exp t) := by
        have := hd.ne'; field_simp; ring
      have hs2 : b - (a + b * Real.exp t) / (1 + Real.exp t) =
          (b - a) / (1 + Real.exp t) := by
        have := hd.ne'; field_simp; ring
      dsimp only; rw [hs1, hs2, ← Real.log_div (by positivity) (by positivity)]
      have hq : (b - a) * Real.exp t / (1 + Real.exp t) / ((b - a) / (1 + Real.exp t)) =
          Real.exp t := by
        have := hd.ne'; have := hba'.ne'; field_simp
      rw [hq, Real.log_exp]
    · intro x hx
      rw [hIeq, mem_Ioo] at hx
      have h1 : ContDiffAt ℝ ∞ (fun z => Real.log (z - a)) x :=
        (contDiffAt_id.sub contDiffAt_const).log (by dsimp only [id_eq]; linarith)
      have h2 : ContDiffAt ℝ ∞ (fun z => Real.log (b - z)) x :=
        (contDiffAt_const.sub contDiffAt_id).log (by dsimp only [id_eq]; linarith)
      exact (h1.sub h2).contDiffWithinAt
    · exact (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).div
        (contDiff_const.add Real.contDiff_exp) (fun t => by linarith [Real.exp_pos t])
  · let a := sInf I
    have hIeq : I = Ioi a := by
      ext x
      constructor
      · intro hx
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
        have hxm : x - r / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq]; norm_num; linarith [abs_of_pos (half_pos hr)])
        exact lt_of_le_of_lt (csInf_le hbl hxm) (by linarith)
      · intro hax
        obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hax
        obtain ⟨v, hv, hxv⟩ := not_bddAbove_iff.mp hba x
        exact hord.out hu hv ⟨hux.le, hxv.le⟩
    refine ⟨fun x => Real.log (x - a), fun t => a + Real.exp t, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _; rw [hIeq, mem_Ioi]; linarith [Real.exp_pos t]
    · intro x hx; rw [hIeq, mem_Ioi] at hx; dsimp only; rw [Real.exp_log (by linarith)]; ring
    · intro t; dsimp only; rw [add_sub_cancel_left, Real.log_exp]
    · intro x hx; rw [hIeq, mem_Ioi] at hx
      exact ((contDiffAt_id.sub contDiffAt_const).log
        (by dsimp only [id_eq]; linarith)).contDiffWithinAt
    · exact contDiff_const.add Real.contDiff_exp
  · let b := sSup I
    have hIeq : I = Iio b := by
      ext x
      constructor
      · intro hx
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
        have hxp : x + r / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq]; norm_num; linarith [abs_of_pos (half_pos hr)])
        exact lt_of_lt_of_le (by linarith) (le_csSup hba hxp)
      · intro hxb
        obtain ⟨u, hu, hux⟩ := not_bddBelow_iff.mp hbl x
        obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hne hxb
        exact hord.out hu hv ⟨hux.le, hxv.le⟩
    refine ⟨fun x => Real.log (b - x), fun t => b - Real.exp t, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _; rw [hIeq, mem_Iio]; linarith [Real.exp_pos t]
    · intro x hx; rw [hIeq, mem_Iio] at hx; dsimp only; rw [Real.exp_log (by linarith)]; ring
    · intro t; dsimp only; rw [sub_sub_cancel, Real.log_exp]
    · intro x hx; rw [hIeq, mem_Iio] at hx
      exact ((contDiffAt_const.sub contDiffAt_id).log
        (by dsimp only [id_eq]; linarith)).contDiffWithinAt
    · exact contDiff_const.sub Real.contDiff_exp
  · have hIeq : I = univ := by
      ext x
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      obtain ⟨u, hu, hux⟩ := not_bddBelow_iff.mp hbl x
      obtain ⟨v, hv, hxv⟩ := not_bddAbove_iff.mp hba x
      exact hord.out hu hv ⟨hux.le, hxv.le⟩
    exact ⟨id, id, fun t _ => by rw [hIeq]; trivial, fun _ _ => rfl, fun _ => rfl,
      contDiff_id.contDiffOn, contDiff_id⟩

/-! ### Section 3: Smooth back-and-forth between countable dense subsets of `ℝ` -/

private structure BFState (a b : ℕ → ℝ) (k : ℕ) where
  φ : ℝ → ℝ
  dom : Finset ℝ
  ran : Finset ℝ
  cont : Continuous φ
  bd : ∀ x, |φ x - x| ≤ 1 / 2 - (1 / 2 : ℝ) ^ (k + 1)
  dom_sub : ∀ x ∈ dom, x ∈ range a ∧ φ x ∈ ran
  ran_sub : ∀ y ∈ ran, y ∈ range b ∧ ∃ x ∈ dom, φ x = y
  cov_a : ∀ m, 2 * m < k → a m ∈ dom
  cov_b : ∀ m, 2 * m + 1 < k → b m ∈ ran

private theorem exists_bf_step {a b : ℕ → ℝ} (ha : Dense (range a)) (hb : Dense (range b))
    (k : ℕ) (s : BFState a b k) :
    ∃ (u : ℝ → ℝ) (s' : BFState a b (k + 1)),
      (∀ x, s'.φ x = s.φ x + u x) ∧
      ContDiff ℝ ∞ u ∧
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ (1 / 2 : ℝ) ^ (k + 2)) ∧
      (∀ x ∈ s.dom, u x = 0) ∧
      s.dom ⊆ s'.dom := by
  classical
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  have hpow_step : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 2) =
      1 / 2 - (1 / 2 : ℝ) ^ (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
  have hzero : ∀ (hca : ∀ m, 2 * m < k + 1 → a m ∈ s.dom)
      (hcb : ∀ m, 2 * m + 1 < k + 1 → b m ∈ s.ran),
      ∃ (u : ℝ → ℝ) (s' : BFState a b (k + 1)),
        (∀ x, s'.φ x = s.φ x + u x) ∧
        ContDiff ℝ ∞ u ∧
        (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ (1 / 2 : ℝ) ^ (k + 2)) ∧
        (∀ x ∈ s.dom, u x = 0) ∧
        s.dom ⊆ s'.dom := by
    intro hca hcb
    refine ⟨0, ⟨s.φ, s.dom, s.ran, s.cont, fun x => by linarith [s.bd x],
      s.dom_sub, s.ran_sub, hca, hcb⟩, fun x => by simp, contDiff_const, ?_,
      fun _ _ => rfl, Finset.Subset.rfl⟩
    intro j _ x
    have hz : iteratedFDeriv ℝ j (0 : ℝ → ℝ) x = 0 := by
      have h0 : (0 : ℝ → ℝ) = (0 : ℝ) • (fun _ : ℝ => (0 : ℝ)) := by ext; simp
      rw [h0, iteratedFDeriv_const_smul_apply contDiffAt_const, zero_smul]
    rw [hz, norm_zero]
    exact hpow_pos.le
  have hmk : ∀ (x₁ y₁ : ℝ) (u : ℝ → ℝ),
      x₁ ∈ range a → y₁ ∈ range b → ContDiff ℝ ∞ u →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ (1 / 2 : ℝ) ^ (k + 2)) →
      (∀ x ∈ s.dom, u x = 0) → s.φ x₁ + u x₁ = y₁ →
      (∀ m, 2 * m < k + 1 → a m ∈ insert x₁ s.dom) →
      (∀ m, 2 * m + 1 < k + 1 → b m ∈ insert y₁ s.ran) →
      ∃ (u' : ℝ → ℝ) (s' : BFState a b (k + 1)),
        (∀ x, s'.φ x = s.φ x + u' x) ∧
        ContDiff ℝ ∞ u' ∧
        (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j u' x‖ ≤ (1 / 2 : ℝ) ^ (k + 2)) ∧
        (∀ x ∈ s.dom, u' x = 0) ∧
        s.dom ⊆ s'.dom := by
    intro x₁ y₁ u hx₁ hy₁ hu hubd huvan hhit hca hcb
    refine ⟨u, ⟨fun x => s.φ x + u x, insert x₁ s.dom, insert y₁ s.ran,
      s.cont.add hu.continuous, ?_, ?_, ?_, hca, hcb⟩,
      fun _ => rfl, hu, hubd, huvan, Finset.subset_insert _ _⟩
    · intro x
      have hu0 : |u x| ≤ (1 / 2 : ℝ) ^ (k + 2) := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hubd 0 (Nat.zero_le _) x
      have htri : |s.φ x + u x - x| ≤ |s.φ x - x| + |u x| := by
        rw [show s.φ x + u x - x = (s.φ x - x) + u x by ring]
        exact abs_add_le _ _
      linarith [s.bd x]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hx₁, hhit ▸ Finset.mem_insert_self _ _⟩
      · obtain ⟨hxa, hxr⟩ := s.dom_sub x hx
        exact ⟨hxa, by rw [huvan x hx, add_zero]; exact Finset.mem_insert_of_mem hxr⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨hy₁, x₁, Finset.mem_insert_self _ _, hhit⟩
      · obtain ⟨hyb, x, hxd, hfx⟩ := s.ran_sub y hy
        exact ⟨hyb, x, Finset.mem_insert_of_mem hxd, by rw [huvan x hxd, add_zero, hfx]⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · by_cases hm : a m ∈ s.dom
    · refine hzero (fun i hi => ?_) (fun i hi => s.cov_b i (by omega))
      rcases eq_or_lt_of_le (show i ≤ m by omega) with rfl | hlt
      · exact hm
      · exact s.cov_a i (by omega)
    · obtain ⟨r, hr, hball⟩ :=
        Metric.isOpen_iff.mp s.dom.finite_toSet.isClosed.isOpen_compl (a m) hm
      let ρ : ContDiffBump (a m) := ⟨r / 2, r, by linarith, by linarith⟩
      obtain ⟨C, hC, hCbd⟩ :=
        exists_iteratedFDeriv_bound (ρ.contDiff (n := ⊤)) ρ.hasCompactSupport (2 * m + 1)
      let ε : ℝ := (1 / 2 : ℝ) ^ (2 * m + 2) / C
      have hε : 0 < ε := div_pos hpow_pos hC
      obtain ⟨y₁, hy₁b, hy₁B⟩ :=
        hb.inter_open_nonempty (Metric.ball (s.φ (a m)) ε) Metric.isOpen_ball
          (Metric.nonempty_ball.mpr hε)
      have hδ : |y₁ - s.φ (a m)| ≤ ε := by
        rw [Metric.mem_ball, Real.dist_eq] at hy₁b; exact hy₁b.le
      refine hmk (a m) y₁ ((y₁ - s.φ (a m)) • (ρ : ℝ → ℝ)) (mem_range_self m) hy₁B
        ((ρ.contDiff (n := ⊤)).const_smul (y₁ - s.φ (a m)))
        (norm_iteratedFDeriv_smul_le (ρ.contDiff (n := ⊤)) hC hCbd hδ) ?_ ?_ ?_ ?_
      · intro x hx
        have hle : r ≤ dist x (a m) := by
          by_contra hlt
          exact hball (Metric.mem_ball.mpr (lt_of_not_ge hlt)) hx
        simp only [Pi.smul_apply, smul_eq_mul, ρ.zero_of_le_dist hle, mul_zero]
      · have h1 : ρ (a m) = 1 :=
          ρ.one_of_mem_closedBall (Metric.mem_closedBall_self ρ.rIn_pos.le)
        simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one]; ring
      · intro i hi
        rcases eq_or_lt_of_le (show i ≤ m by omega) with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (s.cov_a i (by omega))
      · intro i hi; exact Finset.mem_insert_of_mem (s.cov_b i (by omega))
  · by_cases hm : b m ∈ s.ran
    · refine hzero (fun i hi => s.cov_a i (by omega)) (fun i hi => ?_)
      rcases eq_or_lt_of_le (show i ≤ m by omega) with rfl | hlt
      · exact hm
      · exact s.cov_b i (by omega)
    · have hsurj : Function.Surjective s.φ :=
        surjective_of_abs_sub_le s.cont (B := 1 / 2) (by norm_num) (fun x => by
          have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * m + 1 + 1) := by positivity
          linarith [s.bd x])
      obtain ⟨x₀, hx₀⟩ := hsurj (b m)
      have hx₀_not : x₀ ∉ (s.dom : Set ℝ) := fun hd => hm (hx₀ ▸ (s.dom_sub x₀ hd).2)
      obtain ⟨r, hr, hball⟩ :=
        Metric.isOpen_iff.mp s.dom.finite_toSet.isClosed.isOpen_compl x₀ hx₀_not
      let ρ : ContDiffBump x₀ := ⟨r / 2, r, by linarith, by linarith⟩
      obtain ⟨C, hC, hCbd⟩ :=
        exists_iteratedFDeriv_bound (ρ.contDiff (n := ⊤)) ρ.hasCompactSupport (2 * m + 1 + 1)
      let ε : ℝ := (1 / 2 : ℝ) ^ (2 * m + 1 + 2) / C
      have hε : 0 < ε := div_pos hpow_pos hC
      obtain ⟨η, hη, hηc⟩ :=
        Metric.continuousAt_iff.mp (s.cont.continuousAt (x := x₀)) ε hε
      let η' : ℝ := min η (r / 2)
      have hη' : 0 < η' := lt_min hη (by linarith)
      obtain ⟨x₁, hx₁b, hx₁A⟩ :=
        ha.inter_open_nonempty (Metric.ball x₀ η') Metric.isOpen_ball
          (Metric.nonempty_ball.mpr hη')
      have hx₁d : dist x₁ x₀ < η' := Metric.mem_ball.mp hx₁b
      have hδ : |b m - s.φ x₁| ≤ ε := by
        have hc := hηc (lt_of_lt_of_le hx₁d (min_le_left _ _))
        rw [hx₀, Real.dist_eq, abs_sub_comm] at hc
        exact hc.le
      refine hmk x₁ (b m) ((b m - s.φ x₁) • (ρ : ℝ → ℝ)) hx₁A (mem_range_self m)
        ((ρ.contDiff (n := ⊤)).const_smul (b m - s.φ x₁))
        (norm_iteratedFDeriv_smul_le (ρ.contDiff (n := ⊤)) hC hCbd hδ) ?_ ?_ ?_ ?_
      · intro x hx
        have hle : r ≤ dist x x₀ := by
          by_contra hlt
          exact hball (Metric.mem_ball.mpr (lt_of_not_ge hlt)) hx
        simp only [Pi.smul_apply, smul_eq_mul, ρ.zero_of_le_dist hle, mul_zero]
      · have h1 : ρ x₁ = 1 :=
          ρ.one_of_mem_closedBall (Metric.mem_closedBall.mpr
            (le_of_lt (lt_of_lt_of_le hx₁d (min_le_right _ _))))
        simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one]; ring
      · intro i hi; exact Finset.mem_insert_of_mem (s.cov_a i (by omega))
      · intro i hi
        rcases eq_or_lt_of_le (show i ≤ m by omega) with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (s.cov_b i (by omega))

/-- Any two countable dense subsets of `ℝ` are related by a smooth diffeomorphism of `ℝ`. -/
private theorem exists_smooth_diffeo_dense {A B : Set ℝ}
    (hAc : A.Countable) (hAd : Dense A) (hBc : B.Countable) (hBd : Dense B) :
    ∃ φ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
      φ '' A = B := by
  obtain ⟨a, rfl⟩ := hAc.exists_eq_range hAd.nonempty
  obtain ⟨b, rfl⟩ := hBc.exists_eq_range hBd.nonempty
  let stepU : ∀ k, BFState a b k → (ℝ → ℝ) :=
    fun k s => (exists_bf_step hAd hBd k s).choose
  let stepS : ∀ k, BFState a b k → BFState a b (k + 1) :=
    fun k s => (exists_bf_step hAd hBd k s).choose_spec.choose
  have hstep : ∀ k (s : BFState a b k),
      (∀ x, (stepS k s).φ x = s.φ x + stepU k s x) ∧
      ContDiff ℝ ∞ (stepU k s) ∧
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j (stepU k s) x‖ ≤ (1 / 2 : ℝ) ^ (k + 2)) ∧
      (∀ x ∈ s.dom, stepU k s x = 0) ∧
      s.dom ⊆ (stepS k s).dom :=
    fun k s => (exists_bf_step hAd hBd k s).choose_spec.choose_spec
  let s0 : BFState a b 0 :=
    ⟨id, ∅, ∅, continuous_id, fun x => by norm_num,
      fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by omega, fun _ h => by omega⟩
  let seq : ∀ k, BFState a b k := Nat.rec s0 stepS
  let u : ℕ → ℝ → ℝ := fun k => stepU k (seq k)
  have hseq_succ : ∀ k, seq (k + 1) = stepS k (seq k) := fun _ => rfl
  have hu_cd : ∀ k, ContDiff ℝ ∞ (u k) := fun k => (hstep k (seq k)).2.1
  have hu_bd : ∀ k j, j ≤ k + 1 → ∀ x, ‖iteratedFDeriv ℝ j (u k) x‖ ≤ (1 / 2 : ℝ) ^ (k + 2) :=
    fun k => (hstep k (seq k)).2.2.1
  have hu_van : ∀ k x, x ∈ (seq k).dom → u k x = 0 := fun k => (hstep k (seq k)).2.2.2.1
  have hdom_mono : ∀ k i, k ≤ i → (seq k).dom ⊆ (seq i).dom := by
    intro k i hki
    induction hki with
    | refl => exact Finset.Subset.rfl
    | @step j _ ih => exact ih.trans (hstep j (seq j)).2.2.2.2
  have hseq_φ : ∀ k x, (seq k).φ x = x + ∑ i ∈ Finset.range k, u i x := by
    intro k x
    induction k with
    | zero => simp [seq, s0]
    | succ k ih =>
      rw [hseq_succ, (hstep k (seq k)).1 x, ih, Finset.sum_range_succ, add_assoc]
  let wt : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 2)
  have hwt_eq : ∀ k, wt k = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
    dsimp [wt]; rw [pow_add]; ring
  have hwt_sum : Summable wt := by
    rw [show wt = fun k => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k from funext hwt_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hwt_tsum : ∑' k, wt k = 1 / 2 := by
    simp_rw [hwt_eq, tsum_mul_left,
      tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have htsum_half : ∀ v : ℕ → ℝ, (∀ k, ‖v k‖ ≤ wt k) → |∑' k, v k| ≤ 1 / 2 := by
    intro v hv
    have hvn : Summable (fun k => ‖v k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hv hwt_sum
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hvn).trans ((hvn.tsum_le_tsum hv hwt_sum).trans_eq hwt_tsum)
  let g : ℝ → ℝ := fun x => ∑' k, u k x
  let φ : ℝ → ℝ := fun x => x + g x
  have hg_cd : ContDiff ℝ ∞ g := by
    refine contDiff_tsum_of_eventually (N := (⊤ : ℕ∞)) (v := fun _ => wt) hu_cd
      (fun _ _ => hwt_sum) (fun j _ => ?_)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop j] with k hk x
    exact hu_bd k j (by omega) x
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_id.add hg_cd
  have hu0 : ∀ k x, ‖u k x‖ ≤ wt k := fun k x => by
    simpa only [norm_iteratedFDeriv_zero] using hu_bd k 0 (Nat.zero_le _) x
  have hu1 : ∀ k x, ‖deriv (u k) x‖ ≤ wt k := fun k x => by
    rw [norm_deriv_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
    exact hu_bd k 1 (by omega) x
  have hφ_bd : ∀ x, |φ x - x| ≤ 1 / 2 := fun x => by
    dsimp [φ, g]; rw [add_sub_cancel_left]
    exact htsum_half _ (fun k => hu0 k x)
  have hφ_deriv : ∀ x, 0 < deriv φ x := by
    intro x
    have hg_diff : DifferentiableAt ℝ g x := (hg_cd.differentiable (by simp)) x
    have hdg : deriv g x = ∑' k, deriv (u k) x :=
      deriv_tsum_apply hwt_sum (fun k => (hu_cd k).differentiable (by simp)) hu1
        (Summable.of_norm_bounded hwt_sum (fun k => hu0 k 0)) x
    have hdg_bd : |deriv g x| ≤ 1 / 2 := by
      rw [hdg]; exact htsum_half _ (fun k => hu1 k x)
    have hdφ : deriv φ x = 1 + deriv g x := by
      have h := (hasDerivAt_id x).add hg_diff.hasDerivAt
      exact h.deriv
    linarith [(abs_le.mp hdg_bd).1]
  have hφ_inj : Function.Injective φ := (strictMono_of_deriv_pos hφ_deriv).injective
  have hφ_surj : Function.Surjective φ :=
    surjective_of_abs_sub_le hφ_cd.continuous (by norm_num) hφ_bd
  let ψ : ℝ → ℝ := Function.surjInv hφ_surj
  have hright : ∀ y, φ (ψ y) = y := Function.surjInv_eq hφ_surj
  have hleft : ∀ x, ψ (φ x) = x := fun x => hφ_inj (hright (φ x))
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    refine contDiff_inv_of_bijective hφ_cd hφ_inj hright (fun x => ?_)
    have hne : deriv φ x ≠ 0 := (hφ_deriv x).ne'
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
      (deriv φ x • ContinuousLinearMap.id ℝ ℝ)
      ((deriv φ x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun t => by simp [smul_eq_mul, inv_mul_cancel_left₀ hne])
      (fun t => by simp [smul_eq_mul, mul_inv_cancel_left₀ hne])
    refine ⟨L, ?_⟩
    have hd : HasFDerivAt φ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ x)) x :=
      ((hφ_cd.differentiable (by simp)) x).hasDerivAt.hasFDerivAt
    convert hd using 1
    ext
    simp [L]
  have hφ_stab : ∀ k x, x ∈ (seq k).dom → φ x = (seq k).φ x := by
    intro k x hx
    rw [hseq_φ k x]
    dsimp [φ, g]
    congr 1
    exact (hasSum_sum_of_ne_finset_zero (s := Finset.range k) fun i hi =>
      hu_van i x (hdom_mono k i (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)) hx)).tsum_eq
  refine ⟨φ, ψ, hφ_cd, hψ_cd, hleft, hright, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨m, rfl⟩, rfl⟩
    have hd : a m ∈ (seq (2 * m + 1)).dom := (seq (2 * m + 1)).cov_a m (by omega)
    rw [hφ_stab (2 * m + 1) (a m) hd]
    exact ((seq (2 * m + 1)).ran_sub _ ((seq (2 * m + 1)).dom_sub _ hd).2).1
  · rintro ⟨m, rfl⟩
    have hr : b m ∈ (seq (2 * m + 2)).ran := (seq (2 * m + 2)).cov_b m (by omega)
    obtain ⟨-, x, hxd, hfx⟩ := (seq (2 * m + 2)).ran_sub _ hr
    exact ⟨x, ((seq (2 * m + 2)).dom_sub x hxd).1, by rw [hφ_stab _ _ hxd, hfx]⟩

/-! ### Section 4: Locally finite pairwise-disjoint vertical bump shifts -/

/-- A smooth fiber-preserving diffeomorphism of `ℝ × ℝ` supported inside a closed rectangle
`[x₀ - ε, x₀ + ε] × [min y₀ y₁ - 1, max y₀ y₁ + 1]` that sends `(x₀, y₀)` to `(x₀, y₁)`. -/
private theorem exists_vertical_shift (x₀ ε y₀ y₁ : ℝ) (hε : 0 < ε) :
    let R := Icc (x₀ - ε) (x₀ + ε) ×ˢ Icc (min y₀ y₁ - 1) (max y₀ y₁ + 1)
    ∃ G GInv : ℝ × ℝ → ℝ × ℝ,
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ GInv ∧
      (∀ p, GInv (G p) = p) ∧ (∀ p, G (GInv p) = p) ∧
      (∀ p, (G p).1 = p.1) ∧
      (∀ p, p ∉ R → G p = p) ∧ (∀ p, p ∉ R → GInv p = p) ∧
      G (x₀, y₀) = (x₀, y₁) := by
  intro R
  let lo : ℝ := min y₀ y₁ - 1
  let hi : ℝ := max y₀ y₁ + 1
  let mid : ℝ := (lo + hi) / 2
  let rad : ℝ := (hi - lo) / 2
  have hminmax : min y₀ y₁ ≤ max y₀ y₁ := (min_le_left _ _).trans (le_max_left _ _)
  have hrad : 1 ≤ rad := by dsimp [rad, lo, hi]; linarith
  let χ : ContDiffBump x₀ := ⟨ε / 2, ε, by linarith, by linarith⟩
  let β : ContDiffBump mid := ⟨rad - 1 / 2, rad, by linarith, by linarith⟩
  have hχ_cd : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff (n := ⊤)
  have hβ_cd : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff (n := ⊤)
  obtain ⟨C, -, hCbd⟩ := exists_iteratedFDeriv_bound hβ_cd β.hasCompactSupport 1
  have hβ'_bd : ∀ y, |deriv (β : ℝ → ℝ) y| ≤ C := fun y => by
    rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
    exact hCbd 1 le_rfl y
  let Δ : ℝ := y₁ - y₀
  let N : ℕ := ⌈2 * |Δ| * C⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hN_ge : 2 * |Δ| * C ≤ (N : ℝ) := by
    have h1 : 2 * |Δ| * C ≤ (⌈2 * |Δ| * C⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * |Δ| * C⌉₊ : ℝ) ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    exact h1.trans h2
  let s : ℝ := Δ / (N : ℝ)
  have hsC : |s| * C ≤ 1 / 2 := by
    dsimp [s]
    rw [abs_div, abs_of_pos hN_pos, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    linarith
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + s * χ p.1 * β p.2)
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_fst.prodMk (contDiff_snd.add
      ((contDiff_const.mul (hχ_cd.comp contDiff_fst)).mul (hβ_cd.comp contDiff_snd)))
  have hdy_pos : ∀ x y, 0 < 1 + s * χ x * deriv (β : ℝ → ℝ) y := by
    intro x y
    have habs : |s * χ x * deriv (β : ℝ → ℝ) y| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg χ.nonneg]
      have h1 : |s| * χ x ≤ |s| * 1 := mul_le_mul_of_nonneg_left χ.le_one (abs_nonneg s)
      rw [mul_one] at h1
      exact (mul_le_mul h1 (hβ'_bd y) (abs_nonneg _) (abs_nonneg s)).trans hsC
    linarith [(abs_le.mp habs).1]
  have hslice_inj : ∀ x, Function.Injective (fun y => y + s * χ x * β y) := by
    intro x
    refine (strictMono_of_deriv_pos fun y => ?_).injective
    have hd : HasDerivAt (fun t => t + s * χ x * β t)
        (1 + s * χ x * deriv (β : ℝ → ℝ) y) y :=
      (hasDerivAt_id y).add (((hβ_cd.differentiable (by simp)) y).hasDerivAt.const_mul (s * χ x))
    rw [hd.deriv]
    exact hdy_pos x y
  have hslice_surj : ∀ x, Function.Surjective (fun y => y + s * χ x * β y) := by
    intro x
    refine surjective_of_abs_sub_le (B := |s|)
      (continuous_id.add (continuous_const.mul β.continuous)) (abs_nonneg s) (fun y => ?_)
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg χ.nonneg, abs_of_nonneg β.nonneg]
    have h1 : |s| * χ x ≤ |s| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left χ.le_one (abs_nonneg s)
    simpa only [mul_one] using mul_le_mul h1 β.le_one β.nonneg (abs_nonneg s)
  have hg_inj : Function.Injective g := by
    rintro ⟨x₁, y₁'⟩ ⟨x₂, y₂'⟩ heq
    have hx : x₁ = x₂ := congrArg Prod.fst heq
    subst hx
    exact Prod.ext rfl (hslice_inj x₁ (congrArg Prod.snd heq))
  have hg_surj : Function.Surjective g := by
    rintro ⟨x, w⟩
    obtain ⟨y, hy⟩ := hslice_surj x w
    exact ⟨(x, y), Prod.ext rfl hy⟩
  let gInv : ℝ × ℝ → ℝ × ℝ := Function.surjInv hg_surj
  have hg_right : ∀ p, g (gInv p) = p := Function.surjInv_eq hg_surj
  have hg_left : ∀ p, gInv (g p) = p := fun p => hg_inj (hg_right (g p))
  have hgInv_cd : ContDiff ℝ ∞ gInv := by
    refine contDiff_inv_of_bijective hg_cd hg_inj hg_right (fun p => ?_)
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    let a : ℝ := s * deriv (χ : ℝ → ℝ) p.1 * β p.2
    let b : ℝ := 1 + s * χ p.1 * deriv (β : ℝ → ℝ) p.2
    have hb : b ≠ 0 := (hdy_pos p.1 p.2).ne'
    let L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := fst.prod (a • fst + b • snd)
    let L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := fst.prod (b⁻¹ • (snd - a • fst))
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse L₁ L₂
      (fun ⟨u, v⟩ => Prod.ext rfl (by
        simp only [L₁, L₂, fst, snd, ContinuousLinearMap.prod_apply,
          smul_apply, sub_apply,
          add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, add_sub_cancel_left,
          inv_mul_cancel_left₀ hb]))
      (fun ⟨u, w⟩ => Prod.ext rfl (by
        simp only [L₁, L₂, fst, snd, ContinuousLinearMap.prod_apply,
          smul_apply, sub_apply,
          add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, mul_inv_cancel_left₀ hb,
          add_sub_cancel]))
    refine ⟨L, ?_⟩
    have hχp := ((hχ_cd.differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hβp := ((hβ_cd.differentiable (by simp)) p.2).hasDerivAt.comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hgp := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add ((hχp.const_mul s).mul hβp))
    convert hgp using 1
    · rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      apply Prod.ext
      · rfl
      · change (L₁ (u, v)).2 = _
        simp only [L₁, fst, snd, a, b, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
          smul_eq_mul]
        ring
  have hg_out : ∀ p, p ∉ R → g p = p := by
    rintro ⟨x, y⟩ hp
    by_cases hx : x ∈ Icc (x₀ - ε) (x₀ + ε)
    · have hy : y ∉ Icc lo hi := fun h => hp ⟨hx, h⟩
      have hle : rad ≤ dist y mid := by
        rw [Real.dist_eq]
        dsimp [rad, mid]
        simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [g, β.zero_of_le_dist hle]
    · have hle : ε ≤ dist x x₀ := by
        rw [Real.dist_eq]
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [g, χ.zero_of_le_dist hle]
  have hgInv_out : ∀ p, p ∉ R → gInv p = p := fun p hp => by
    have h := hg_left p; rwa [hg_out p hp] at h
  have hiter_cd : ∀ (k : ℕ) {F : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ (F^[k]) := by
    intro k F hF
    induction k with
    | zero => exact contDiff_id
    | succ k ih => rw [Function.iterate_succ]; exact ih.comp hF
  have hiter_left : ∀ (k : ℕ) p, gInv^[k] (g^[k] p) = p := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hg_left, ih]
  have hiter_right : ∀ (k : ℕ) p, g^[k] (gInv^[k] p) = p := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hg_right, ih]
  have hiter_fst : ∀ (k : ℕ) p, (g^[k] p).1 = p.1 := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih => intro p; rw [Function.iterate_succ_apply, ih]
  have hiter_hit : ∀ k ≤ N, g^[k] (x₀, y₀) = (x₀, y₀ + (k : ℝ) * s) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hχ1 : χ x₀ = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k ≤ N)
      have ht_mem : y₀ + (k : ℝ) * s ∈ Icc (min y₀ y₁) (max y₀ y₁) := by
        have hks : (k : ℝ) * s = ((k : ℝ) / (N : ℝ)) * (y₁ - y₀) := by
          dsimp [s, Δ]; ring
        have h0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg hk0 hN_pos.le
        have h1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hkN
        rw [hks, mem_Icc]
        have := min_le_left y₀ y₁; have := min_le_right y₀ y₁
        have := le_max_left y₀ y₁; have := le_max_right y₀ y₁
        constructor <;> nlinarith
      have hβ1 : β (y₀ + (k : ℝ) * s) = 1 := by
        apply β.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [β, mid, rad, lo, hi]
        constructor <;> linarith [ht_mem.1, ht_mem.2]
      ext
      · rfl
      · dsimp [g]; rw [hχ1, hβ1]; push_cast; ring
  refine ⟨g^[N], gInv^[N], hiter_cd N hg_cd, hiter_cd N hgInv_cd,
    hiter_left N, hiter_right N, hiter_fst N,
    fun p hp => Function.IsFixedPt.iterate (hg_out p hp) N,
    fun p hp => Function.IsFixedPt.iterate (hgInv_out p hp) N, ?_⟩
  rw [hiter_hit N le_rfl]
  ext
  · rfl
  · dsimp [s, Δ]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring

private structure EpsState (r lo hi : ℕ → ℝ) (m : ℕ) where
  val : ℕ → ℝ
  pos : ∀ i < m, 0 < val i
  future : ∀ i < m, ∀ j, i < j → lo j ≤ hi i → val i < |r j - r i|
  disj : ∀ i < m, ∀ j < m, i ≠ j → lo i ≤ hi j → lo j ≤ hi i → val i + val j < |r i - r j|

private theorem exists_disjoint_radii {r lo hi : ℕ → ℝ} (hr : Function.Injective r)
    (hfin : ∀ C : ℝ, {j : ℕ | lo j ≤ C}.Finite) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧
      ∀ i j, i ≠ j → lo i ≤ hi j → lo j ≤ hi i → ε i + ε j < |r i - r j| := by
  classical
  have hstep_ex : ∀ m (s : EpsState r lo hi m),
      ∃ s' : EpsState r lo hi (m + 1), ∀ i < m, s'.val i = s.val i := by
    intro m s
    let S₁ : Finset ℕ := (Finset.range m).filter (fun i => lo m ≤ hi i)
    let S₂ : Finset ℕ := (hfin (hi m)).toFinset.filter (fun j => m < j)
    let B : Finset ℝ := insert 1
      (S₁.image (fun i => |r m - r i| - s.val i) ∪ S₂.image (fun j => |r j - r m|))
    have hBne : B.Nonempty := Finset.insert_nonempty _ _
    have hBpos : ∀ t ∈ B, 0 < t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact zero_lt_one
      · rcases Finset.mem_union.mp ht with ht | ht
        · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨him, hlo⟩ := Finset.mem_filter.mp hiS
          have him' : i < m := Finset.mem_range.mp him
          linarith [s.future i him' m him' hlo]
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨-, hmj⟩ := Finset.mem_filter.mp hj
          exact abs_pos.mpr (sub_ne_zero.mpr (fun h => by have := hr h; omega))
    let e : ℝ := B.min' hBne / 2
    have hmin_pos : 0 < B.min' hBne := hBpos _ (Finset.min'_mem B hBne)
    have he_pos : 0 < e := by dsimp [e]; linarith
    have he_lt : ∀ t ∈ B, e < t := fun t ht => by
      have := Finset.min'_le B t ht; dsimp [e]; linarith
    let v : ℕ → ℝ := fun i => if i = m then e else s.val i
    refine ⟨⟨v, ?_, ?_, ?_⟩, fun i him => by simp [v, show i ≠ m by omega]⟩
    · intro i him
      rcases eq_or_lt_of_le (by omega : i ≤ m) with rfl | hlt
      · simp [v, he_pos]
      · simp [v, show i ≠ m by omega, s.pos i hlt]
    · intro i him j hij hlo
      rcases eq_or_lt_of_le (by omega : i ≤ m) with rfl | hlt
      · simp only [v, ite_true]
        apply he_lt
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_))
        exact Finset.mem_filter.mpr ⟨(hfin (hi i)).mem_toFinset.mpr hlo, hij⟩
      · simp only [v, ite_eq_right (show i ≠ m by omega)]
        exact s.future i hlt j hij hlo
    · intro i hilt j hjlt hij h1 h2
      have hcase : ∀ a < m, lo m ≤ hi a → s.val a + e < |r a - r m| := by
        intro a ha hlo
        have hlt : e < |r m - r a| - s.val a := by
          apply he_lt
          refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_))
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hlo⟩
        rw [abs_sub_comm (r m) (r a)] at hlt
        linarith
      by_cases him : i = m
      · subst him
        have hjm : j < i := by omega
        simp only [v, ite_true, ite_eq_right (show j ≠ i by omega)]
        have := hcase j hjm h1
        rw [abs_sub_comm (r j) (r i)] at this
        linarith
      · by_cases hjm : j = m
        · subst hjm
          have him' : i < j := by omega
          simp only [v, ite_true, ite_eq_right him]
          exact hcase i him' h2
        · simp only [v, ite_eq_right him, ite_eq_right hjm]
          exact s.disj i (by omega) j (by omega) hij h1 h2
  let s0 : EpsState r lo hi 0 :=
    ⟨fun _ => 1, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  let seq : ∀ m, EpsState r lo hi m :=
    Nat.rec s0 (fun m s => (hstep_ex m s).choose)
  have hstab : ∀ i m, i < m → (seq m).val i = (seq (i + 1)).val i := by
    intro i m him
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (by omega : i ≤ m) with rfl | hlt
      · rfl
      · exact ((hstep_ex m (seq m)).choose_spec i hlt).trans (ih hlt)
  refine ⟨fun m => (seq (m + 1)).val m, fun m => (seq (m + 1)).pos m (by omega), ?_⟩
  intro i j hij h1 h2
  let K := max i j + 1
  dsimp only; rw [← hstab i K (by omega), ← hstab j K (by omega)]
  exact (seq K).disj i (by omega) j (by omega) hij h1 h2

/-- Given distinct `r m` and an injective `σ : ℕ → ℕ`, there is a smooth fiber-preserving
diffeomorphism of `ℝ × ℝ` sending `(r m, σ m)` to `(r m, m)` for every `m`. -/
private theorem exists_global_vertical_diffeo {r : ℕ → ℝ} {σ : ℕ → ℕ}
    (hr : Function.Injective r) (hσ : Function.Injective σ) :
    ∃ V VInv : ℝ × ℝ → ℝ × ℝ,
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ VInv ∧
      (∀ p, VInv (V p) = p) ∧ (∀ p, V (VInv p) = p) ∧
      (∀ p, (V p).1 = p.1) ∧
      (∀ m, V (r m, (σ m : ℝ)) = (r m, (m : ℝ))) := by
  classical
  let lo : ℕ → ℝ := fun m => min (σ m : ℝ) (m : ℝ) - 1
  let hi : ℕ → ℝ := fun m => max (σ m : ℝ) (m : ℝ) + 1
  have hfin : ∀ C : ℝ, {j : ℕ | lo j ≤ C}.Finite := by
    intro C
    refine ((Set.finite_Iic ⌈C + 1⌉₊).preimage hσ.injOn |>.union
      (Set.finite_Iic ⌈C + 1⌉₊)).subset fun j hj => ?_
    have hmin : min (σ j : ℝ) (j : ℝ) ≤ C + 1 := by dsimp [lo] at hj; linarith
    rcases min_cases (σ j : ℝ) (j : ℝ) with ⟨he, -⟩ | ⟨he, -⟩
    · left; exact Nat.cast_le.mp ((he ▸ hmin).trans (Nat.le_ceil _))
    · right; exact Nat.cast_le.mp ((he ▸ hmin).trans (Nat.le_ceil _))
  obtain ⟨ε, hε_pos, hε_disj⟩ := exists_disjoint_radii hr hfin
  let R : ℕ → Set (ℝ × ℝ) := fun m => Icc (r m - ε m) (r m + ε m) ×ˢ Icc (lo m) (hi m)
  have hR_closed : ∀ m, IsClosed (R m) := fun m => isClosed_Icc.prod isClosed_Icc
  have hR_disj : ∀ i j p, p ∈ R i → p ∈ R j → i = j := by
    intro i j ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    by_contra hij
    have hd := hε_disj i j hij (hy1.1.trans hy2.2) (hy2.1.trans hy1.2)
    have h1 : |r i - r j| ≤ ε i + ε j := by
      rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
    linarith
  have hR_lf : LocallyFinite R := by
    intro ⟨x, y⟩
    refine ⟨univ ×ˢ Iio (y + 1), (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, by simp⟩, ?_⟩
    refine (hfin (y + 1)).subset fun m hm => ?_
    obtain ⟨⟨_, z⟩, ⟨-, hz1⟩, ⟨-, hz2⟩⟩ := hm
    exact hz1.1.trans (le_of_lt hz2)
  choose Gm GInv hG_cd hGI_cd hG_left hG_right hG_fst hG_out hGI_out hG_hit using
    fun m => exists_vertical_shift (r m) (ε m) (σ m : ℝ) (m : ℝ) (hε_pos m)
  have hG_mem : ∀ m p, p ∈ R m → Gm m p ∈ R m := by
    intro m p hp
    by_contra hout
    have h : Gm m (Gm m p) = Gm m p := hG_out m _ hout
    have h' := congrArg (GInv m) h
    rw [hG_left m, hG_left m] at h'
    exact hout (by rwa [h'])
  have hGI_mem : ∀ m p, p ∈ R m → GInv m p ∈ R m := by
    intro m p hp
    by_contra hout
    have h : GInv m (GInv m p) = GInv m p := hGI_out m _ hout
    have h' := congrArg (Gm m) h
    rw [hG_right m, hG_right m] at h'
    exact hout (by rwa [h'])
  let V : ℝ × ℝ → ℝ × ℝ := fun p => if h : ∃ m, p ∈ R m then Gm h.choose p else p
  let VInv : ℝ × ℝ → ℝ × ℝ := fun p => if h : ∃ m, p ∈ R m then GInv h.choose p else p
  have hV_eq : ∀ m p, p ∈ R m → V p = Gm m p := fun m p hp => by
    have hex : ∃ k, p ∈ R k := ⟨m, hp⟩
    simp only [V, dite_eq_left hex, hR_disj _ _ p hex.choose_spec hp]
  have hVI_eq : ∀ m p, p ∈ R m → VInv p = GInv m p := fun m p hp => by
    have hex : ∃ k, p ∈ R k := ⟨m, hp⟩
    simp only [VInv, dite_eq_left hex, hR_disj _ _ p hex.choose_spec hp]
  have hglue_cd : ∀ (H : ℕ → ℝ × ℝ → ℝ × ℝ),
      (∀ m, ContDiff ℝ ∞ (H m)) → (∀ m p, p ∉ R m → H m p = p) →
      ContDiff ℝ ∞ (fun p => if h : ∃ m, p ∈ R m then H h.choose p else p) := by
    intro H hHcd hHout
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : ∃ m, p ∈ R m
    · obtain ⟨m, hpm⟩ := hp
      let R' : ℕ → Set (ℝ × ℝ) := fun j => if j = m then ∅ else R j
      have hcl : IsClosed (⋃ j, R' j) :=
        (hR_lf.subset fun j => by dsimp [R']; split_ifs <;> simp).isClosed_iUnion
          (fun j => by dsimp [R']; split_ifs <;> simp [hR_closed j])
      have hp_not : p ∉ ⋃ j, R' j := by
        rintro ⟨_, ⟨j, rfl⟩, hpj⟩
        dsimp [R'] at hpj
        split_ifs at hpj with hjm
        · exact hpj
        · exact hjm (hR_disj j m p hpj hpm)
      refine (hHcd m).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hp_not] with q hq
      by_cases hqm : ∃ k, q ∈ R k
      · have hkm : hqm.choose = m := by
          by_contra hne
          exact hq (mem_iUnion.mpr ⟨hqm.choose, by simp [R', hne, hqm.choose_spec]⟩)
        simp only [dite_eq_left hqm, hkm]
      · simp only [dite_eq_right hqm, hHout m q (fun h => hqm ⟨m, h⟩)]
    · have hcl : IsClosed (⋃ j, R j) := hR_lf.isClosed_iUnion hR_closed
      have hp_not : p ∉ ⋃ j, R j := fun h => hp (mem_iUnion.mp h)
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hp_not] with q hq
      simp only [dite_eq_right (fun h => hq (mem_iUnion.mpr h)), id_eq]
  refine ⟨V, VInv, hglue_cd Gm hG_cd hG_out, hglue_cd GInv hGI_cd hGI_out, ?_, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : ∃ m, p ∈ R m
    · obtain ⟨m, hpm⟩ := hp
      rw [hV_eq m p hpm, hVI_eq m _ (hG_mem m p hpm), hG_left m p]
    · simp only [V, VInv, dite_eq_right hp]
  · intro p
    by_cases hp : ∃ m, p ∈ R m
    · obtain ⟨m, hpm⟩ := hp
      rw [hVI_eq m p hpm, hV_eq m _ (hGI_mem m p hpm), hG_right m p]
    · simp only [V, VInv, dite_eq_right hp]
  · intro p
    by_cases hp : ∃ m, p ∈ R m
    · obtain ⟨m, hpm⟩ := hp; rw [hV_eq m p hpm, hG_fst m p]
    · simp only [V, dite_eq_right hp]
  · intro m
    have hmem : (r m, (σ m : ℝ)) ∈ R m :=
      ⟨⟨by linarith [hε_pos m], by linarith [hε_pos m]⟩,
        ⟨by dsimp [lo]; linarith [min_le_left (σ m : ℝ) (m : ℝ)],
          by dsimp [hi]; linarith [le_max_left (σ m : ℝ) (m : ℝ)]⟩⟩
    rw [hV_eq m _ hmem, hG_hit m]

/-! ### Section 5: The punctured-plane counterexample -/

private noncomputable def ratEnum : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm

private noncomputable def punct : Set (ℝ × ℝ) :=
  range fun n : ℕ => ((ratEnum n : ℝ), (n : ℝ))

private theorem isOpen_punct_compl : IsOpen punctᶜ := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  let F : Set (ℝ × ℝ) :=
    (fun n : ℕ => ((ratEnum n : ℝ), (n : ℝ))) '' Iic ⌈y + 1⌉₊
  have hFcl : IsClosed F := ((Set.finite_Iic _).image _).isClosed
  refine ⟨(univ ×ˢ Ioo (y - 1) (y + 1)) \ F, ?_,
    (isOpen_univ.prod isOpen_Ioo).sdiff hFcl,
    ⟨⟨trivial, by linarith, by linarith⟩, fun h => hxy (image_subset_range _ _ h)⟩⟩
  rintro ⟨u, v⟩ ⟨⟨-, -, hv2⟩, hnotF⟩ ⟨n, hn⟩
  have hvn : (n : ℝ) = v := congrArg Prod.snd hn
  exact hnotF ⟨n, (Nat.cast_le (α := ℝ)).mp
    (by dsimp only at hv2; linarith [Nat.le_ceil (y + 1)]), hn⟩

private theorem sqrt_two_notMem_punct (y : ℝ) : (Real.sqrt 2, y) ∉ punct := by
  rintro ⟨n, hn⟩
  exact irrational_sqrt_two.ne_rat (ratEnum n) (congrArg Prod.fst hn).symm

private theorem isConnected_punct_compl : IsConnected punctᶜ := by
  refine ⟨⟨(Real.sqrt 2, 0), sqrt_two_notMem_punct 0⟩, ?_⟩
  have hpiece : ∀ p ∈ punctᶜ, ∃ S : Set (ℝ × ℝ),
      S ⊆ punctᶜ ∧ (Real.sqrt 2, 0) ∈ S ∧ p ∈ S ∧ IsPreconnected S := by
    rintro ⟨x, y⟩ hp
    have hy'_ex : ∃ y' : ℝ, (∀ n : ℕ, y' ≠ (n : ℝ)) ∧
        ∀ t ∈ uIcc y y', (x, t) ∉ punct := by
      by_cases hk : ∃ k : ℕ, y = (k : ℝ)
      · obtain ⟨k, rfl⟩ := hk
        refine ⟨(k : ℝ) + 1 / 2, fun n hn => ?_, fun t ht ⟨n, hn⟩ => ?_⟩
        · rcases le_or_gt n k with h | h
          · have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
            linarith
          · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
            linarith
        · rw [uIcc_of_le (by linarith), mem_Icc] at ht
          have htn : (n : ℝ) = t := congrArg Prod.snd hn
          have hnk : n = k := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
              linarith
            · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
              linarith
          subst hnk
          exact hp ⟨n, by rw [hn, ← htn]⟩
      · refine ⟨y, fun n hn => hk ⟨n, hn⟩, fun t ht => ?_⟩
        rw [uIcc_self, mem_singleton_iff] at ht
        rwa [ht]
    obtain ⟨y', hy'nat, hy'seg⟩ := hy'_ex
    let V₀ : Set (ℝ × ℝ) := (fun t : ℝ => (Real.sqrt 2, t)) '' univ
    let H : Set (ℝ × ℝ) := (fun t : ℝ => (t, y')) '' univ
    let V₁ : Set (ℝ × ℝ) := (fun t : ℝ => (x, t)) '' uIcc y y'
    have hV₀ : IsPreconnected V₀ :=
      isPreconnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn
    have hH : IsPreconnected H :=
      isPreconnected_univ.image _ (continuous_id.prodMk continuous_const).continuousOn
    have hV₁ : IsPreconnected V₁ :=
      isPreconnected_uIcc.image _ (continuous_const.prodMk continuous_id).continuousOn
    have hV₀H : IsPreconnected (V₀ ∪ H) :=
      hV₀.union (Real.sqrt 2, y') ⟨y', trivial, rfl⟩ ⟨Real.sqrt 2, trivial, rfl⟩ hH
    have hS : IsPreconnected ((V₀ ∪ H) ∪ V₁) :=
      hV₀H.union (x, y') (Or.inr ⟨x, trivial, rfl⟩) ⟨y', right_mem_uIcc, rfl⟩ hV₁
    refine ⟨(V₀ ∪ H) ∪ V₁, ?_, Or.inl (Or.inl ⟨0, trivial, rfl⟩),
      Or.inr ⟨y, left_mem_uIcc, rfl⟩, hS⟩
    rintro q ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact sqrt_two_notMem_punct t
    · rintro ⟨n, hn⟩; exact hy'nat n (congrArg Prod.snd hn).symm
    · exact hy'seg t ht
  choose S hSsub hS0 hSp hSconn using hpiece
  have heq : punctᶜ = ⋃ p : {p : ℝ × ℝ // p ∈ punctᶜ}, S p.1 p.2 := by
    ext q
    constructor
    · intro hq; exact mem_iUnion.mpr ⟨⟨q, hq⟩, hSp q hq⟩
    · intro hq; obtain ⟨p, hp⟩ := mem_iUnion.mp hq; exact hSsub p.1 p.2 hp
  rw [heq]
  exact isPreconnected_iUnion ⟨(Real.sqrt 2, 0), mem_iInter.mpr fun p => hS0 p.1 p.2⟩
    (fun p => hSconn p.1 p.2)

private noncomputable def punctOpen : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨punctᶜ, isOpen_punct_compl⟩

@[instance_reducible]
private def trivAction : MulAction PUnit.{1} punctOpen :=
  { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }

private theorem slabIso_punct_univ (I : Set ℝ) (hI : IsOpenInterval I) :
    letI : MulAction PUnit.{1} punctOpen := trivAction
    SlabIso (E := ℝ × ℝ) (G := PUnit.{1}) (fun p : punctOpen => p.1.1) I univ := by
  classical
  let : MulAction PUnit.{1} punctOpen := trivAction
  let f : punctOpen → ℝ := fun p => p.1.1
  have hf_cont : Continuous f := continuous_fst.comp continuous_subtype_val
  obtain ⟨h, hInv, hhInv_mem, hh_left, hh_right, hh_cd, hhInv_cd⟩ :=
    exists_diffeo_interval_univ hI
  let Q : Set ℝ := range (fun n : ℕ => (ratEnum n : ℝ))
  have hQ_eq : Q = range (Rat.cast : ℚ → ℝ) := by
    ext x; exact ⟨fun ⟨n, hn⟩ => ⟨ratEnum n, hn⟩,
      fun ⟨q, hq⟩ => ⟨ratEnum.symm q, by simpa using hq⟩⟩
  have hQ_dense : Dense Q := by
    rw [dense_iff_inter_open]
    intro W hW ⟨t, ht⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW t ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    refine ⟨(q : ℝ), hball ?_, by rw [hQ_eq]; exact ⟨q, rfl⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  let A : Set ℝ := h '' (I ∩ Q)
  have hA_count : A.Countable := ((countable_range _).mono inter_subset_right).image h
  have hA_dense : Dense A := by
    rw [dense_iff_inter_open]
    intro W hW ⟨t, ht⟩
    have hca : ContinuousAt h (hInv t) :=
      (hh_cd.contDiffAt (hI.1.mem_nhds (hhInv_mem (mem_univ t)))).continuousAt
    have hpre : I ∩ h ⁻¹' W ∈ nhds (hInv t) :=
      Filter.inter_mem (hI.1.mem_nhds (hhInv_mem (mem_univ t)))
        (hca.preimage_mem_nhds (by rw [hh_right t]; exact hW.mem_nhds ht))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (show hInv t - δ < hInv t + δ by linarith)
    have hqm : (q : ℝ) ∈ I ∩ h ⁻¹' W := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨h q, hqm.2, q, ⟨hqm.1, by rw [hQ_eq]; exact ⟨q, rfl⟩⟩, rfl⟩
  obtain ⟨φ₀, ψ₀, hφ₀_cd, hψ₀_cd, hφ₀_left, hφ₀_right, hφ₀_img⟩ :=
    exists_smooth_diffeo_dense hA_count hA_dense (countable_range _) hQ_dense
  let r : ℕ → ℝ := fun m => (ratEnum m : ℝ)
  have hr_inj : Function.Injective r := fun i j hij =>
    ratEnum.injective (Rat.cast_injective hij)
  have hσ_ex : ∀ m : ℕ, ∃ n : ℕ, r n ∈ I ∧ φ₀ (h (r n)) = r m := by
    intro m
    have hm : r m ∈ φ₀ '' A := by rw [hφ₀_img]; exact ⟨m, rfl⟩
    obtain ⟨_, ⟨_, ⟨hxI, n, rfl⟩, rfl⟩, heq⟩ := hm
    exact ⟨n, hxI, heq⟩
  choose σ hσI hσeq using hσ_ex
  have hσ_inj : Function.Injective σ := fun i j hij =>
    hr_inj (by rw [← hσeq i, ← hσeq j, hij])
  obtain ⟨V, VInv, hV_cd, hVI_cd, hV_left, hV_right, hV_fst, hV_hit⟩ :=
    exists_global_vertical_diffeo hr_inj hσ_inj
  let φ : ℝ → ℝ := fun x => φ₀ (h x)
  let ψ : ℝ → ℝ := fun t => hInv (ψ₀ t)
  let F : ℝ × ℝ → ℝ × ℝ := fun p => V (φ p.1, p.2)
  let FInv : ℝ × ℝ → ℝ × ℝ := fun p => (ψ (VInv p).1, (VInv p).2)
  have hφ_left : ∀ x ∈ I, ψ (φ x) = x := fun x hx => by
    dsimp [φ, ψ]; rw [hφ₀_left, hh_left x hx]
  have hφ_right : ∀ t : ℝ, φ (ψ t) = t := fun t => by
    dsimp [φ, ψ]; rw [hh_right, hφ₀_right]
  have hF_left : ∀ p : ℝ × ℝ, p.1 ∈ I → FInv (F p) = p := fun ⟨x, y⟩ hx => by
    dsimp [F, FInv]; rw [hV_left, hφ_left x hx]
  have hF_right : ∀ p : ℝ × ℝ, F (FInv p) = p := fun p => by
    dsimp [F, FInv]; rw [hφ_right, Prod.eta, hV_right]
  have hF_punct : ∀ p : ℝ × ℝ, p.1 ∈ I → (F p ∈ punct ↔ p ∈ punct) := by
    rintro ⟨x, y⟩ hx
    constructor
    · rintro ⟨m, hm⟩
      have h1 : V (r m, (σ m : ℝ)) = V (φ x, y) := (hV_hit m).trans hm
      have h2 := congrArg VInv h1
      rw [hV_left, hV_left] at h2
      have hx' : r (σ m) = x := by
        have h3 : ψ (φ (r (σ m))) = ψ (φ x) :=
          congrArg ψ ((hσeq m).trans (congrArg Prod.fst h2))
        rwa [hφ_left _ (hσI m), hφ_left x hx] at h3
      have hy' : (σ m : ℝ) = y := congrArg Prod.snd h2
      exact ⟨σ m, Prod.ext hx' hy'⟩
    · rintro ⟨n, hn⟩
      have hxn : r n = x := congrArg Prod.fst hn
      have hyn : (n : ℝ) = y := congrArg Prod.snd hn
      subst hxn; subst hyn
      have hmem : φ (r n) ∈ Q := by
        dsimp only [Q]; rw [← hφ₀_img]; exact ⟨h (r n), ⟨r n, ⟨hx, n, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨m, hm⟩ := hmem
      have hns : σ m = n := by
        have h3 : ψ (φ (r (σ m))) = ψ (φ (r n)) :=
          congrArg ψ ((hσeq m).trans hm)
        rw [hφ_left _ (hσI m), hφ_left _ hx] at h3
        exact hr_inj h3
      refine ⟨m, ?_⟩
      dsimp [F]
      rw [← hm, ← hns, hV_hit m]
  let Φ : punctOpen → punctOpen := fun x =>
    if hx : x.1.1 ∈ I then ⟨F x.1, fun hp => x.2 ((hF_punct x.1 hx).mp hp)⟩ else x
  let Ψ : punctOpen → punctOpen := fun y =>
    ⟨FInv y.1, fun hp => y.2 (by
      have hI' : (FInv y.1).1 ∈ I := hhInv_mem (mem_univ _)
      have h := (hF_punct (FInv y.1) hI').mpr hp
      rwa [hF_right y.1] at h)⟩
  have hφ_cd : ContDiffOn ℝ ∞ φ I := hφ₀_cd.comp_contDiffOn hh_cd
  have hψ_cd : ContDiff ℝ ∞ ψ := hhInv_cd.comp hψ₀_cd
  have hF_cd : ∀ p : ℝ × ℝ, p.1 ∈ I → ContDiffAt ℝ ∞ F p := fun p hp =>
    hV_cd.contDiffAt.comp p
      (((hφ_cd.contDiffAt (hI.1.mem_nhds hp)).comp p contDiffAt_fst).prodMk contDiffAt_snd)
  have hFInv_cd : ContDiff ℝ ∞ FInv :=
    (hψ_cd.comp (contDiff_fst.comp hVI_cd)).prodMk (contDiff_snd.comp hVI_cd)
  refine ⟨Φ, Ψ, φ, ψ, fun _ _ => mem_univ _, fun y _ => hhInv_mem (mem_univ _),
    ?_, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ => mem_univ _,
    fun t _ => hhInv_mem (mem_univ _), hφ_left, fun t _ => hφ_right t,
    hφ_cd, hψ_cd.contDiffOn, ?_⟩
  · intro x hx
    apply Subtype.ext
    simp only [Ψ, Φ, dite_eq_left (show x.1.1 ∈ I from hx), hF_left x.1 hx]
  · intro y _
    apply Subtype.ext
    have hI' : (FInv y.1).1 ∈ I := hhInv_mem (mem_univ _)
    simp only [Φ, Ψ, dite_eq_left hI', hF_right y.1]
  · intro x hx
    refine (?_ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Φ x).contMDiffWithinAt
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    have hmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : punctOpen => F z.1) x := by
      rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
      exact hF_cd x.1 hx
    refine hmd.congr_of_eventuallyEq ?_
    filter_upwards [(hI.1.preimage hf_cont).mem_nhds hx] with z hz
    simp only [Function.comp_apply, Φ, dite_eq_left (show z.1.1 ∈ I from hz)]
  · intro y _
    refine (?_ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ y).contMDiffWithinAt
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : punctOpen => FInv z.1) y
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact hFInv_cd.contDiffAt
  · intro x hx
    simp only [Φ, dite_eq_left (show x.1.1 ∈ I from hx), F, hV_fst]

/--
[MathOverflow 352937](https://mathoverflow.net/questions/352937), negative answer: it is not true
that every smooth $G$-invariant map $f : M \to \mathbb{R}$ on a connected smooth manifold whose
slabs over all open intervals are $G$-equivariantly isomorphic admits a smooth $G$-equivariant
flow $\mathrm{Fl}$ with $f(\mathrm{Fl}(t, x)) = f(x) + t$.
-/
theorem exists_equivariant_flow :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (EG : Type) [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace EG G]
      [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G] [SecondCountableTopology G] [MulAction G M],
      ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2) →
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ (g : G) (x : M), f (g • x) = f x) →
      (∀ I J : Set ℝ, IsOpenInterval I → IsOpenInterval J → SlabIso (E := E) (G := G) f I J) →
      ∃ Fl : ℝ × M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Fl ∧
        (∀ x, Fl (0, x) = x) ∧
        (∀ (s t : ℝ) (x : M), Fl (s, Fl (t, x)) = Fl (s + t, x)) ∧
        (∀ (t : ℝ) (x : M), f (Fl (t, x)) = f x + t) ∧
        (∀ (g : G) (t : ℝ) (x : M), Fl (t, g • x) = g • Fl (t, x)) := by
  intro hall
  let : ConnectedSpace punctOpen := isConnected_iff_connectedSpace.mp isConnected_punct_compl
  let : ContMDiffMul 𝓘(ℝ, PUnit.{1}) ∞ PUnit.{1} := ⟨by
    change ContMDiff (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, PUnit.{1})) 𝓘(ℝ, PUnit.{1}) ∞
      (fun _ => PUnit.unit)
    exact contMDiff_const⟩
  let : LieGroup 𝓘(ℝ, PUnit.{1}) ∞ PUnit.{1} := ⟨by
    change ContMDiff 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, PUnit.{1}) ∞ (fun _ => PUnit.unit)
    exact contMDiff_const⟩
  let : MulAction PUnit.{1} punctOpen := trivAction
  let f : punctOpen → ℝ := fun p => p.1.1
  have hact : ContMDiff (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : PUnit.{1} × punctOpen => p.1 • p.2) := contMDiff_snd
  have hf_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    exact contDiffAt_fst
  have hslab : ∀ I J : Set ℝ, IsOpenInterval I → IsOpenInterval J →
      SlabIso (E := ℝ × ℝ) (G := PUnit.{1}) f I J := by
    intro I J hI hJ
    obtain ⟨Φ₁, Ψ₁, φ₁, ψ₁, hΦ₁m, hΨ₁m, hL₁, hR₁, hΦ₁c, hΨ₁c, -,
      hφ₁m, hψ₁m, hl₁, hr₁, hφ₁c, hψ₁c, hcov₁⟩ := slabIso_punct_univ I hI
    obtain ⟨Φ₂, Ψ₂, φ₂, ψ₂, hΦ₂m, hΨ₂m, hL₂, hR₂, hΦ₂c, hΨ₂c, -,
      hφ₂m, hψ₂m, hl₂, hr₂, hφ₂c, hψ₂c, hcov₂⟩ := slabIso_punct_univ J hJ
    refine ⟨Ψ₂ ∘ Φ₁, Ψ₁ ∘ Φ₂, ψ₂ ∘ φ₁, ψ₁ ∘ φ₂,
      hΨ₂m.comp hΦ₁m, hΨ₁m.comp hΦ₂m, ?_, ?_,
      hΨ₂c.comp hΦ₁c hΦ₁m, hΨ₁c.comp hΦ₂c hΦ₂m, fun _ _ _ => rfl,
      hψ₂m.comp hφ₁m, hψ₁m.comp hφ₂m, ?_, ?_,
      hψ₂c.comp hφ₁c hφ₁m, hψ₁c.comp hφ₂c hφ₂m, ?_⟩
    · intro x hx
      simp only [Function.comp_apply, hR₂ (Φ₁ x) (hΦ₁m hx), hL₁ x hx]
    · intro y hy
      simp only [Function.comp_apply, hR₁ (Φ₂ y) (hΦ₂m hy), hL₂ y hy]
    · intro t ht
      simp only [Function.comp_apply, hr₂ (φ₁ t) (hφ₁m ht), hl₁ t ht]
    · intro t ht
      simp only [Function.comp_apply, hr₁ (φ₂ t) (hφ₂m ht), hl₂ t ht]
    · intro x hx
      simp only [Function.comp_apply]
      have h1 : f (Ψ₂ (Φ₁ x)) ∈ J := hΨ₂m (hΦ₁m hx)
      have h2 : φ₂ (f (Ψ₂ (Φ₁ x))) = f (Φ₁ x) := by
        rw [← hcov₂ _ h1, hR₂ _ (hΦ₁m hx)]
      rw [← hl₂ _ h1, h2]; exact congrArg ψ₂ (hcov₁ x hx)
  obtain ⟨Fl, hFl_cd, hFl_zero, hFl_add, hFl_f, -⟩ :=
    hall (ℝ × ℝ) punctOpen PUnit.{1} PUnit.{1} hact f hf_cd (fun _ _ => rfl) hslab
  let n₀ : ℕ := ratEnum.symm 0
  have hn₀ : (ratEnum n₀ : ℝ) = 0 := by simp [n₀]
  have hzero_not : ∀ y : ℝ, y ≠ (n₀ : ℝ) → (0, y) ∉ punct := by
    rintro y hy ⟨n, hn⟩
    have hqn : ratEnum n = ratEnum n₀ :=
      Rat.cast_injective (α := ℝ) (by rw [hn₀]; exact congrArg Prod.fst hn)
    have : n = n₀ := ratEnum.injective hqn
    subst this
    exact hy (congrArg Prod.snd hn).symm
  let pLo : punctOpen := ⟨(0, (n₀ : ℝ) - 1), hzero_not _ (by linarith)⟩
  let pHi : punctOpen := ⟨(0, (n₀ : ℝ) + 1), hzero_not _ (by linarith)⟩
  let mkS : ℝ → punctOpen := fun y => ⟨(Real.sqrt 2, y), sqrt_two_notMem_punct y⟩
  let γ : ℝ → ℝ := fun y => (Fl (-Real.sqrt 2, mkS y)).1.2
  have hγ_cont : Continuous γ :=
    continuous_snd.comp (continuous_subtype_val.comp (hFl_cd.continuous.comp
      (continuous_const.prodMk (Continuous.subtype_mk
        (continuous_const.prodMk continuous_id) _))))
  have hγ_back : ∀ p : punctOpen, p.1.1 = 0 → γ (Fl (Real.sqrt 2, p)).1.2 = p.1.2 := by
    intro p hp
    have hmk : mkS (Fl (Real.sqrt 2, p)).1.2 = Fl (Real.sqrt 2, p) := by
      apply Subtype.ext
      apply Prod.ext
      · have hf := hFl_f (Real.sqrt 2) p
        dsimp [f, mkS] at hf ⊢
        linarith
      · rfl
    dsimp [γ]
    rw [hmk, hFl_add, neg_add_cancel, hFl_zero]
  have hγ_lo : γ (Fl (Real.sqrt 2, pLo)).1.2 = (n₀ : ℝ) - 1 := hγ_back pLo rfl
  have hγ_hi : γ (Fl (Real.sqrt 2, pHi)).1.2 = (n₀ : ℝ) + 1 := hγ_back pHi rfl
  have hmem : (n₀ : ℝ) ∈ uIcc (γ (Fl (Real.sqrt 2, pLo)).1.2) (γ (Fl (Real.sqrt 2, pHi)).1.2) := by
    rw [hγ_lo, hγ_hi, uIcc_of_le (by linarith), mem_Icc]
    constructor <;> linarith
  obtain ⟨y, -, hy⟩ := intermediate_value_uIcc hγ_cont.continuousOn hmem
  apply (Fl (-Real.sqrt 2, mkS y)).2
  refine ⟨n₀, Prod.ext ?_ hy.symm⟩
  have hf := hFl_f (-Real.sqrt 2) (mkS y)
  dsimp [f, mkS] at hf
  linarith

end Mathoverflow352937
