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

public import Mathlib

/-!
# Erdős Problem 1042

*References:*
- [erdosproblems.com/1042](https://www.erdosproblems.com/1042)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., *Metric properties of polynomials*.
  J. Analyse Math. (1958), 125-148. [PDF](https://www.renyi.hu/~p_erdos/1958-05.pdf)
- [GhRa24] Ghosh, S. and Ramachandran, K., *Number of components of polynomial lemniscates: a
  problem of Erdős, Herzog, and Piranian*. J. Math. Anal. Appl. (2024), Paper No. 128571.
  [arXiv:2312.13673](https://arxiv.org/abs/2312.13673)
-/

@[expose] public section

open Filter Polynomial
open scoped ENNReal

namespace Erdos1047

/-- The strict sublevel set $\{ z: \lvert f(z)\rvert< c\}$ of a polynomial $f\in\mathbb{C}[x]$. -/
def strictSublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ < c}

/-- The connected components of a set `s ⊆ ℂ`, viewed as subsets of `ℂ`. -/
def componentsIn (s : Set ℂ) : Set (Set ℂ) :=
  {t : Set ℂ | ∃ z ∈ s, t = connectedComponentIn s z}

end Erdos1047
open Erdos1047

namespace Erdos1042

/-- The $n$-th diameter of $F\subseteq\mathbb{C}$:
$$\sup_{z_1,\ldots,z_n\in F}\Bigl(\prod_{i<j}\lvert z_i-z_j\rvert\Bigr)^{1/\binom{n}{2}}.$$
The points need not be distinct. The value lies in `ℝ≥0∞`, so it is $\infty$ (and not a junk
value $0$) when $F$ is unbounded and $n\ge 2$. For $n<2$ the exponent is $0$; these values are
irrelevant for the limit below. -/
noncomputable def nthDiameter (F : Set ℂ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ z : Fin n → ℂ, ⨆ _ : ∀ i, z i ∈ F,
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) ^ (1 / ((n.choose 2 : ℕ) : ℝ))

/-- The transfinite diameter of $F\subseteq\mathbb{C}$ (also called the logarithmic capacity, by
the Fekete--Szegő theorem), defined as in the problem as the limit of the $n$-th diameters.
The $n$-th diameters are non-increasing in $n\ge 2$ (Fekete), so the limit exists in `ℝ≥0∞` and
`limsup` is that limit. It is $\infty$ for unbounded $F$, so a closed set of finite transfinite
diameter is compact. -/
noncomputable def transfiniteDiameter (F : Set ℂ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ nthDiameter F n) atTop

/-- `f` is a monic polynomial of degree `n` all of whose roots lie in `F`, that is,
$f(z)=\prod_{i=1}^n(z-z_i)$ with all $z_i\in F$. -/
def MonicWithRootsIn (F : Set ℂ) (n : ℕ) (f : ℂ[X]) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ ∀ z ∈ f.roots, z ∈ F

/-- The number of connected components of the open set $\{ z: \lvert f(z)\rvert < 1\}$.
For non-constant `f` each component contains a root of `f` (maximum modulus principle), so there
are at most `deg f` components and `Set.ncard` is the true count. For `f = 1` the set is
empty. -/
noncomputable def numComponents (f : ℂ[X]) : ℕ :=
  (componentsIn (strictSublevelSet f 1)).ncard

section ChebyshevSegmentProof

/-- Monic-scaled Chebyshev polynomials $Q_n(x) = 2 T_n(x/2)$ with $Q_0 = 2, Q_1 = X$. -/
private noncomputable def cheb {R : Type*} [CommRing R] : ℕ → R[X]
  | 0 => C 2
  | 1 => X
  | n + 2 => X * cheb (n + 1) - cheb n

private lemma cheb_eval_two_mul_cos_real :
    ∀ (n : ℕ) (θ : ℝ), (cheb (R := ℝ) n).eval (2 * Real.cos θ) = 2 * Real.cos (n * θ)
  | 0, θ => by simp [cheb]
  | 1, θ => by simp [cheb]
  | n + 2, θ => by
    simp only [cheb, eval_sub, eval_mul, eval_X]
    rw [cheb_eval_two_mul_cos_real (n + 1) θ, cheb_eval_two_mul_cos_real n θ]
    have h1 : Real.cos (((n + 1 : ℕ) : ℝ) * θ + θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ :=
      Real.cos_add _ _
    have h2 : Real.cos (((n + 1 : ℕ) : ℝ) * θ - θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ :=
      Real.cos_sub _ _
    have ha : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have hb : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [ha, hb]
    linarith

private lemma cheb_eval_two_mul_cos_complex :
    ∀ (n : ℕ) (w : ℂ), (cheb (R := ℂ) n).eval (2 * Complex.cos w) = 2 * Complex.cos (n * w)
  | 0, w => by simp [cheb]
  | 1, w => by simp [cheb]
  | n + 2, w => by
    simp only [cheb, eval_sub, eval_mul, eval_X]
    rw [cheb_eval_two_mul_cos_complex (n + 1) w, cheb_eval_two_mul_cos_complex n w]
    have h1 := Complex.cos_add (((n + 1 : ℕ) : ℂ) * w) w
    have h2 := Complex.cos_sub (((n + 1 : ℕ) : ℂ) * w) w
    have ha : (((n + 2 : ℕ) : ℂ) * w) = ((n + 1 : ℕ) : ℂ) * w + w := by push_cast; ring
    have hb : ((n : ℂ) * w) = ((n + 1 : ℕ) : ℂ) * w - w := by push_cast; ring
    rw [ha, hb]
    linear_combination -2 * h1 - 2 * h2

private lemma cheb_props {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ n : ℕ, (cheb (R := R) n).natDegree ≤ n ∧
      (1 ≤ n → (cheb (R := R) n).Monic ∧ (cheb (R := R) n).natDegree = n)
  | 0 => ⟨by simp [cheb], fun h => by omega⟩
  | 1 => ⟨by simp [cheb], fun _ => ⟨monic_X, natDegree_X⟩⟩
  | n + 2 => by
    have ih1 := cheb_props (R := R) (n + 1)
    have ih0 := cheb_props (R := R) n
    obtain ⟨hm1, hd1⟩ := ih1.2 (by omega)
    have hmX : (X * cheb (R := R) (n + 1)).Monic := monic_X.mul hm1
    have hdX : (X * cheb (R := R) (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_mul' (by simp [hm1.leadingCoeff]), natDegree_X, hd1]
      omega
    have hlt : (cheb (R := R) n).natDegree < (X * cheb (R := R) (n + 1)).natDegree := by
      omega
    have hlt_deg : (cheb (R := R) n).degree < (X * cheb (R := R) (n + 1)).degree :=
      Polynomial.degree_lt_degree hlt
    have hm : (cheb (R := R) (n + 2)).Monic := by
      simpa [cheb] using hmX.sub_of_left hlt_deg
    have hd : (cheb (R := R) (n + 2)).natDegree = n + 2 := by
      simpa [cheb, hdX] using Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
    exact ⟨le_of_eq hd, fun _ => ⟨hm, hd⟩⟩

private lemma cheb_monic {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (cheb (R := R) n).Monic :=
  ((cheb_props (R := R) n).2 hn).1

private lemma cheb_natDegree {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (cheb (R := R) n).natDegree = n :=
  ((cheb_props (R := R) n).2 hn).2

/-- Monic Chebyshev basis of degree $k$ on $\mathbb{R}$ ($P_0 = 1$, $P_k = Q_k$ for $k \ge 1$). -/
private noncomputable def chebBasis (k : ℕ) : ℝ[X] :=
  if k = 0 then 1 else cheb (R := ℝ) k

private lemma chebBasis_monic (k : ℕ) : (chebBasis k).Monic := by
  by_cases hk : k = 0
  · simp [chebBasis, hk]
  · simp [chebBasis, hk, cheb_monic (Nat.one_le_iff_ne_zero.mpr hk)]

private lemma chebBasis_natDegree (k : ℕ) : (chebBasis k).natDegree = k := by
  by_cases hk : k = 0
  · simp [chebBasis, hk]
  · simp [chebBasis, hk, cheb_natDegree (Nat.one_le_iff_ne_zero.mpr hk)]

private lemma chebBasis_abs_le_two (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    |(chebBasis k).eval x| ≤ 2 := by
  by_cases hk : k = 0
  · simp [chebBasis, hk]
  · simp only [chebBasis, hk, ↓reduceIte]
    have hx2 : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcos : 2 * Real.cos (Real.arccos (x / 2)) = x := by
      rw [Real.cos_arccos hx2.1 hx2.2]
      ring
    rw [← hcos, cheb_eval_two_mul_cos_real, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one (k * Real.arccos (x / 2))]

private noncomputable def chebAngle (n : ℕ) (k : Fin n) : ℝ :=
  ((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))

private noncomputable def chebRoot (n : ℕ) (k : Fin n) : ℝ :=
  2 * Real.cos (chebAngle n k)

private lemma chebAngle_pos {n : ℕ} (k : Fin n) : 0 < chebAngle n k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨k⟩).ne')
  unfold chebAngle
  positivity

private lemma chebAngle_lt_pi {n : ℕ} (k : Fin n) : chebAngle n k < Real.pi := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨k⟩).ne')
  unfold chebAngle
  rw [div_lt_iff₀ (by positivity)]
  have hk : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
  nlinarith [Real.pi_pos]

private lemma chebAngle_strictMono (n : ℕ) : StrictMono (chebAngle n) := by
  intro i j hij
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne')
  unfold chebAngle
  apply div_lt_div_of_pos_right _ (by positivity)
  have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  nlinarith [Real.pi_pos]

private lemma chebRoot_injective (n : ℕ) : Function.Injective (chebRoot n) := by
  have hanti : StrictAnti (chebRoot n) := by
    intro i j hij
    unfold chebRoot
    have hi : chebAngle n i ∈ Set.Icc 0 Real.pi :=
      ⟨le_of_lt (chebAngle_pos i), le_of_lt (chebAngle_lt_pi i)⟩
    have hj : chebAngle n j ∈ Set.Icc 0 Real.pi :=
      ⟨le_of_lt (chebAngle_pos j), le_of_lt (chebAngle_lt_pi j)⟩
    linarith [Real.strictAntiOn_cos hi hj (chebAngle_strictMono n hij)]
  exact hanti.injective

private lemma chebRoot_mem_Icc {n : ℕ} (k : Fin n) : chebRoot n k ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold chebRoot
  exact ⟨by linarith [Real.neg_one_le_cos (chebAngle n k)],
    by linarith [Real.cos_le_one (chebAngle n k)]⟩

private lemma mul_chebAngle {n : ℕ} (k : Fin n) :
    (n : ℝ) * chebAngle n k = (k : ℕ) * Real.pi + Real.pi / 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ⟨k⟩).ne'
  unfold chebAngle
  field_simp [hn]

private lemma cheb_eval_chebRoot_real {n : ℕ} (k : Fin n) :
    (cheb (R := ℝ) n).eval (chebRoot n k) = 0 := by
  rw [chebRoot, cheb_eval_two_mul_cos_real, mul_chebAngle, Real.cos_add_pi_div_two,
    Real.sin_nat_mul_pi]
  ring

private lemma cheb_eval_chebRoot_complex {n : ℕ} (k : Fin n) :
    (cheb (R := ℂ) n).eval (chebRoot n k : ℂ) = 0 := by
  have h : (chebRoot n k : ℂ) = 2 * Complex.cos (chebAngle n k : ℂ) := by
    simp [chebRoot, Complex.ofReal_cos]
  rw [h, cheb_eval_two_mul_cos_complex]
  have hm : (n : ℂ) * (chebAngle n k : ℂ) = (((n : ℝ) * chebAngle n k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hm, ← Complex.ofReal_cos, mul_chebAngle, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
  simp

private lemma monic_eq_prod_X_sub_C {K : Type*} [Field K] {n : ℕ} {f : K[X]}
    (hf : f.Monic) (hd : f.natDegree = n) {r : Fin n → K} (hinj : Function.Injective r)
    (hroot : ∀ k, f.eval (r k) = 0) :
    f = ∏ k : Fin n, (X - C (r k)) := by
  set g : K[X] := ∏ k : Fin n, (X - C (r k))
  have hg_monic : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun k _ => monic_X_sub_C (r k))
  have hg_deg : g.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (r k))]
    simp
  have hcop : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j =>
      IsCoprime (X - C (r i)) (X - C (r j)) := by
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (fun h => hij (hinj h))))
  have hdvd : g ∣ f :=
    Finset.prod_dvd_of_coprime hcop (fun k _ => Polynomial.dvd_iff_isRoot.mpr (hroot k))
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hf.ne_zero hq
  have hq_monic : q.Monic := by
    have hlc : (g * q).leadingCoeff = 1 := by rw [← hq]; exact hf.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, one_mul] at hlc
    exact hlc
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hg_monic.ne_zero hq_ne, hd, hg_deg] at hdeg
    omega
  rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]

private lemma cheb_eq_prod_real {n : ℕ} (hn : 1 ≤ n) :
    cheb (R := ℝ) n = ∏ k : Fin n, (X - C (chebRoot n k)) :=
  monic_eq_prod_X_sub_C (cheb_monic hn) (cheb_natDegree hn) (chebRoot_injective n)
    cheb_eval_chebRoot_real

private lemma cheb_eq_prod_complex {n : ℕ} (hn : 1 ≤ n) :
    cheb (R := ℂ) n = ∏ k : Fin n, (X - C (chebRoot n k : ℂ)) :=
  monic_eq_prod_X_sub_C (cheb_monic hn) (cheb_natDegree hn)
    (Complex.ofReal_injective.comp (chebRoot_injective n)) cheb_eval_chebRoot_complex

private lemma deriv_cheb_mul_sin (n : ℕ) (θ : ℝ) :
    (Polynomial.derivative (cheb (R := ℝ) n)).eval (2 * Real.cos θ) * Real.sin θ =
      (n : ℝ) * Real.sin (n * θ) := by
  have h1 : HasDerivAt (fun t => (cheb (R := ℝ) n).eval (2 * Real.cos t))
      ((Polynomial.derivative (cheb (R := ℝ) n)).eval (2 * Real.cos θ) *
        (2 * (-Real.sin θ))) θ := by
    simpa [Function.comp_def] using
      ((cheb (R := ℝ) n).hasDerivAt (2 * Real.cos θ)).comp θ
        ((Real.hasDerivAt_cos θ).const_mul 2)
  have h2 : HasDerivAt (fun t => 2 * Real.cos ((n : ℝ) * t))
      (2 * (-Real.sin ((n : ℝ) * θ) * (n : ℝ))) θ := by
    have hm : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    exact ((Real.hasDerivAt_cos ((n : ℝ) * θ)).comp θ hm).const_mul 2
  have heq : (fun t => (cheb (R := ℝ) n).eval (2 * Real.cos t)) =
      (fun t => 2 * Real.cos ((n : ℝ) * t)) :=
    funext (cheb_eval_two_mul_cos_real n)
  rw [heq] at h1
  have hu := h1.unique h2
  linarith

private lemma one_le_abs_deriv_cheb_root {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    1 ≤ |(Polynomial.derivative (cheb (R := ℝ) n)).eval (chebRoot n k)| := by
  have h := deriv_cheb_mul_sin n (chebAngle n k)
  rw [← chebRoot, mul_chebAngle, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi] at h
  have habs := congrArg abs h
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at habs
  have hsin_pos : 0 < Real.sin (chebAngle n k) :=
    Real.sin_pos_of_pos_of_lt_pi (chebAngle_pos k) (chebAngle_lt_pi k)
  have hsin_le : Real.sin (chebAngle n k) ≤ 1 := Real.sin_le_one _
  rw [abs_of_pos hsin_pos] at habs
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [abs_nonneg ((Polynomial.derivative (cheb (R := ℝ) n)).eval (chebRoot n k))]

private lemma eval_derivative_prod_X_sub_C {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    (Polynomial.derivative (∏ k : Fin n, (X - C (r k)))).eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro k _ hki
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
    rw [Finset.prod_eq_zero hmem (by simp)]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma prod_Ioi_abs_sq_eq {n : ℕ} (r : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |r i - r j|) ^ 2 =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |r i - r j| := by
  have herase : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    intro i
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    intro i
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |r i - r j|) =
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, |r i - r j|) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |r i - r j|) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [herase i, Finset.prod_union (hdisj i)]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, |r i - r j|) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |r i - r j|) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      simp [h.1, h.2]
    · intro q hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hq ⊢
      exact hq
    · intro p _
      exact abs_sub_comm (r p.1) (r p.2)
  rw [hsplit, hswap, sq]

private lemma one_le_prod_Ioi_chebRoot {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |chebRoot n i - chebRoot n j| := by
  set P := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |chebRoot n i - chebRoot n j|
  have hP_nonneg : 0 ≤ P :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
  have hsq : 1 ≤ P ^ 2 := by
    rw [prod_Ioi_abs_sq_eq]
    calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |chebRoot n i - chebRoot n j| :=
          Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => by
            have hderiv := eval_derivative_prod_X_sub_C (chebRoot n) i
            rw [← cheb_eq_prod_real hn] at hderiv
            have h1 := one_le_abs_deriv_cheb_root hn i
            rw [hderiv, Finset.abs_prod] at h1
            exact h1
  nlinarith

private lemma vandermonde_det_eq_chebBasis_det (n : ℕ) (x : Fin n → ℝ) :
    (Matrix.vandermonde x).det =
      (Matrix.of fun i j : Fin n => (chebBasis (j : ℕ)).eval (x i)).det := by
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j => (chebBasis (j : ℕ)).coeff (k : ℕ)
  have hmul : Matrix.vandermonde x * U =
      Matrix.of fun i j : Fin n => (chebBasis (j : ℕ)).eval (x i) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, U, Matrix.of_apply]
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (chebBasis_natDegree (j : ℕ)) j.isLt)]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have htri : U.BlockTriangular id := by
    intro k j hkj
    simp only [U, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [chebBasis_natDegree]
    exact hkj
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [U, Matrix.of_apply]
    have hdeg := chebBasis_natDegree (j : ℕ)
    have hmon := chebBasis_monic (j : ℕ)
    conv_lhs => arg 2; rw [← hdeg]
    exact hmon.leadingCoeff
  rw [← hmul, Matrix.det_mul, hUdet, mul_one]

private lemma prod_Ioi_abs_le_factorial_mul_two_pow (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ≤ (n.factorial : ℝ) * 2 ^ n := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (chebBasis (j : ℕ)).eval (x i)
  have hprod : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| = |M.det| := by
    rw [← vandermonde_det_eq_chebBasis_det, Matrix.det_vandermonde]
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun j _ => abs_sub_comm (x i) (x j)
  rw [hprod, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 : ℝ) ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(↑(Equiv.Perm.sign σ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin n, |M (σ i) i|
            ≤ ∏ _i : Fin n, (2 : ℝ) :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _)
                (fun i _ => chebBasis_abs_le_two (i : ℕ) (hx (σ i)))
          _ = 2 ^ n := by simp
    _ = (n.factorial : ℝ) * 2 ^ n := by
        simp [Fintype.card_perm]

private lemma tendsto_two_mul_log_div_sub_one :
    Tendsto (fun n : ℕ => 2 * Real.log (2 * (n : ℝ)) / ((n : ℝ) - 1)) atTop (nhds 0) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⌈max b 0⌉₊ ^ 2, fun n hn => ?_⟩
    have h1 : (⌈max b 0⌉₊ : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : max b 0 ≤ (⌈max b 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : max b 0 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt (by nlinarith [le_max_right b 0])
    exact le_trans (le_max_left b 0) h3
  have hupper : Tendsto (fun n : ℕ => (8 * Real.sqrt 2) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hlog_sq : Real.log (2 * (n : ℝ)) = 2 * Real.log (Real.sqrt (2 * (n : ℝ))) := by
      have h := Real.log_pow (Real.sqrt (2 * (n : ℝ))) 2
      rw [Real.sq_sqrt (by linarith), Nat.cast_ofNat] at h
      exact h
    have hlog_le : Real.log (Real.sqrt (2 * (n : ℝ))) ≤ Real.sqrt (2 * (n : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    have h1 : 2 * Real.log (2 * (n : ℝ)) ≤ 4 * Real.sqrt (2 * (n : ℝ)) := by linarith
    have h2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by norm_num) (n : ℝ)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hdiv : 2 * Real.log (2 * (n : ℝ)) / ((n : ℝ) - 1) ≤
        (8 * Real.sqrt 2) / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hsn_pos]
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (by linarith)
      have h3 : 4 * (Real.sqrt 2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
          4 * Real.sqrt 2 * (n : ℝ) := by
        calc 4 * (Real.sqrt 2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)
            = 4 * Real.sqrt 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = 4 * Real.sqrt 2 * (n : ℝ) := by rw [hsqn]
      have hs2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2, h3, hs2_nonneg, hsn_pos, hn2]
    exact hdiv

private lemma transfiniteDiameter_Icc_neg_two_two :
    transfiniteDiameter (Complex.ofReal '' Set.Icc (-2 : ℝ) 2) = 1 := by
  set F : Set ℂ := Complex.ofReal '' Set.Icc (-2 : ℝ) 2
  have hlower : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0∞) ≤ nthDiameter F n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hchoose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos hn
    have hexp_pos : 0 < 1 / ((n.choose 2 : ℕ) : ℝ) := one_div_pos.mpr hchoose_pos
    unfold nthDiameter
    refine le_iSup_of_le (fun k : Fin n => (chebRoot n k : ℂ)) ?_
    refine le_iSup_of_le (fun k => ⟨chebRoot n k, chebRoot_mem_Icc k, rfl⟩) ?_
    have hprod_eq :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (chebRoot n i : ℂ) (chebRoot n j : ℂ)) =
          ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |chebRoot n i - chebRoot n j|) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => abs_nonneg _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [edist_dist, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hprod_eq, ENNReal.ofReal_rpow_of_nonneg
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
      (le_of_lt hexp_pos)]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow (one_le_prod_Ioi_chebRoot (by omega)) (le_of_lt hexp_pos))
  have hupper_ev : ∀ᶠ n : ℕ in atTop,
      nthDiameter F n ≤ ENNReal.ofReal (Real.exp (2 * Real.log (2 * (n : ℝ)) / ((n : ℝ) - 1))) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hchoose_eq : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      have hcast : (((n * (n - 1) / 2 : ℕ) : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
        rw [Nat.cast_div heven (by norm_num)]
        norm_num
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have hchoose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
      rw [hchoose_eq]; nlinarith
    have hexp_pos : 0 < 1 / ((n.choose 2 : ℕ) : ℝ) := one_div_pos.mpr hchoose_pos
    unfold nthDiameter
    refine iSup_le fun z => iSup_le fun hz => ?_
    choose x hx hxz using hz
    have hprod_eq :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) =
          ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => abs_nonneg _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hxz i, ← hxz j, edist_dist, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hprod_eq, ENNReal.ofReal_rpow_of_nonneg
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
      (le_of_lt hexp_pos)]
    apply ENNReal.ofReal_le_ofReal
    have hfac : (n.factorial : ℝ) * 2 ^ n ≤ (2 * (n : ℝ)) ^ n := by
      have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      rw [mul_pow]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hbase : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ≤ (2 * (n : ℝ)) ^ n :=
      le_trans (prod_Ioi_abs_le_factorial_mul_two_pow n x hx) hfac
    calc (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^ (1 / ((n.choose 2 : ℕ) : ℝ))
        ≤ ((2 * (n : ℝ)) ^ n) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow
            (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
            hbase (le_of_lt hexp_pos)
      _ = Real.exp (2 * Real.log (2 * (n : ℝ)) / ((n : ℝ) - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            Real.rpow_def_of_pos (by linarith)]
          congr 1
          rw [hchoose_eq]
          field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
  have htend_upper : Tendsto
      (fun n : ℕ => ENNReal.ofReal (Real.exp (2 * Real.log (2 * (n : ℝ)) / ((n : ℝ) - 1))))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (2 * Real.log (2 * (n : ℝ)) / ((n : ℝ) - 1)))
        atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp tendsto_two_mul_log_div_sub_one
    simpa [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp h1
  have htend : Tendsto (fun n : ℕ => nthDiameter F n) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper hlower hupper_ev
  exact htend.limsup_eq

/-- Elliptic-coordinate parameterization $\Phi(\alpha,\beta) = 2\cos(\alpha + i\beta)$. -/
private noncomputable def phi (p : ℝ × ℝ) : ℂ :=
  2 * Complex.cos ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- Global continuous elliptic coordinate $\psi(z) = (\|z+2\| - \|z-2\|) / 4$. -/
private noncomputable def psi (z : ℂ) : ℝ :=
  (‖z + 2‖ - ‖z - 2‖) / 4

private lemma continuous_phi : Continuous phi := by
  unfold phi
  exact continuous_const.mul (Complex.continuous_cos.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))

private lemma continuous_psi : Continuous psi := by
  unfold psi
  exact (((continuous_id.add continuous_const).norm).sub
    ((continuous_id.sub continuous_const).norm)).div_const 4

private lemma norm_sq_two_mul_cos (a b : ℝ) :
    ‖2 * Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      4 * (Real.cos a ^ 2 + Real.sinh b ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hcos : Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) - ((Real.sin a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    push_cast
    ring
  rw [hcos]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  have hsc := Real.sin_sq_add_cos_sq a
  have hch := Real.cosh_sq_sub_sinh_sq b
  linear_combination 4 * Real.cos a ^ 2 * hch + 4 * Real.sinh b ^ 2 * hsc

private lemma norm_sq_cheb_phi (n : ℕ) (α β : ℝ) :
    ‖(cheb (R := ℂ) n).eval (phi (α, β))‖ ^ 2 =
      4 * (Real.cos (n * α) ^ 2 + Real.sinh (n * β) ^ 2) := by
  unfold phi
  rw [cheb_eval_two_mul_cos_complex]
  have hmul : (n : ℂ) * ((α : ℂ) + (β : ℂ) * Complex.I) =
      (((n : ℝ) * α : ℝ) : ℂ) + (((n : ℝ) * β : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, norm_sq_two_mul_cos]

private lemma psi_phi (α β : ℝ) : psi (phi (α, β)) = Real.cos α := by
  have hcos : Complex.cos ((α : ℂ) + (β : ℂ) * Complex.I) =
      ((Real.cos α * Real.cosh β : ℝ) : ℂ) - ((Real.sin α * Real.sinh β : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    push_cast
    ring
  have hsc := Real.sin_sq_add_cos_sq α
  have hch := Real.cosh_sq_sub_sinh_sq β
  have hcosh_ge : 1 ≤ Real.cosh β := Real.one_le_cosh β
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hcos_ge : -1 ≤ Real.cos α := Real.neg_one_le_cos α
  have hplus : ‖phi (α, β) + 2‖ = 2 * (Real.cosh β + Real.cos α) := by
    have hsq : ‖phi (α, β) + 2‖ ^ 2 = (2 * (Real.cosh β + Real.cos α)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      unfold phi
      rw [hcos]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      linear_combination 4 * Real.sinh β ^ 2 * hsc + 4 * (Real.cos α ^ 2 - 1) * hch
    nlinarith only [hsq, hcosh_ge, hcos_ge, norm_nonneg (phi (α, β) + 2)]
  have hminus : ‖phi (α, β) - 2‖ = 2 * (Real.cosh β - Real.cos α) := by
    have hsq : ‖phi (α, β) - 2‖ ^ 2 = (2 * (Real.cosh β - Real.cos α)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      unfold phi
      rw [hcos]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      linear_combination 4 * Real.sinh β ^ 2 * hsc + 4 * (Real.cos α ^ 2 - 1) * hch
    nlinarith only [hsq, hcosh_ge, hcos_le, norm_nonneg (phi (α, β) - 2)]
  unfold psi
  rw [hplus, hminus]
  ring

private lemma exists_phi_eq (z : ℂ) :
    ∃ α ∈ Set.Icc (0 : ℝ) Real.pi, ∃ β : ℝ, phi (α, β) = z := by
  let Δ : ℂ := if z ^ 2 - 4 = 0 then 0 else Complex.exp (Complex.log (z ^ 2 - 4) / 2)
  have hΔ : Δ ^ 2 = z ^ 2 - 4 := by
    by_cases h0 : z ^ 2 - 4 = 0
    · simp [Δ, h0]
    · simp only [Δ, h0, ↓reduceIte]
      rw [← Complex.exp_nat_mul]
      have hmul : (2 : ℕ) * (Complex.log (z ^ 2 - 4) / 2) = Complex.log (z ^ 2 - 4) := by
        push_cast; ring
      rw [hmul, Complex.exp_log h0]
  let u : ℂ := (z + Δ) / 2
  let v : ℂ := (z - Δ) / 2
  have huv_add : u + v = z := by simp only [u, v]; ring
  have huv_mul : u * v = 1 := by
    simp only [u, v]
    linear_combination -hΔ / 4
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at huv_mul; exact zero_ne_one huv_mul
  have hv_eq : v = u⁻¹ := eq_inv_of_mul_eq_one_right huv_mul
  have hw_ex : ∃ w : ℂ, w ≠ 0 ∧ w + w⁻¹ = z ∧ 0 ≤ w.im := by
    rcases le_total 0 u.im with him | him
    · exact ⟨u, hu_ne, by rw [← hv_eq]; exact huv_add, him⟩
    · refine ⟨u⁻¹, inv_ne_zero hu_ne, by rw [inv_inv, add_comm, ← hv_eq]; exact huv_add, ?_⟩
      rw [Complex.inv_im]
      exact div_nonneg (by linarith) (Complex.normSq_nonneg u)
  obtain ⟨w, hw_ne, hw_sum, hw_im⟩ := hw_ex
  refine ⟨w.arg, ⟨Complex.arg_nonneg_iff.mpr hw_im, Complex.arg_le_pi w⟩, -Real.log ‖w‖, ?_⟩
  unfold phi
  rw [Complex.cos]
  set s : ℂ := (w.arg : ℂ) + ((-Real.log ‖w‖ : ℝ) : ℂ) * Complex.I
  have hsI : s * Complex.I = ((Real.log ‖w‖ : ℝ) : ℂ) + (w.arg : ℂ) * Complex.I := by
    simp only [s, Complex.ofReal_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hexp : Complex.exp (s * Complex.I) = w := by
    rw [hsI, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hw_ne)]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hexp_neg : Complex.exp (-s * Complex.I) = w⁻¹ := by
    rw [neg_mul, Complex.exp_neg, hexp]
  rw [hexp, hexp_neg]
  linear_combination hw_sum

private def B (n : ℕ) (k : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ((k : ℕ) : ℝ) * Real.pi / (n : ℝ) < p.1 ∧
    p.1 < (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∧
    Real.cos ((n : ℝ) * p.1) ^ 2 + Real.sinh ((n : ℝ) * p.2) ^ 2 < 1 / 4}

private def U (n : ℕ) (k : Fin n) : Set ℂ :=
  {z : ℂ | Real.cos ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) < psi z ∧
    psi z < Real.cos (((k : ℕ) : ℝ) * Real.pi / (n : ℝ))}

private noncomputable def C_comp (n : ℕ) (k : Fin n) : Set ℂ :=
  phi '' B n k

private lemma center_mem_B {n : ℕ} (k : Fin n) : (chebAngle n k, (0 : ℝ)) ∈ B n k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ⟨k⟩)
  refine ⟨?_, ?_, ?_⟩
  · unfold chebAngle
    rw [div_lt_div_iff₀ hn (by positivity)]
    nlinarith [Real.pi_pos]
  · unfold chebAngle
    rw [div_lt_div_iff₀ (by positivity) hn]
    push_cast
    nlinarith [Real.pi_pos]
  · rw [mul_chebAngle, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
    norm_num

private lemma cos_nat_mul_pi_add_pi_div_two_add_sq (k : ℕ) (x : ℝ) :
    Real.cos ((k : ℝ) * Real.pi + Real.pi / 2 + x) ^ 2 = Real.sin x ^ 2 := by
  have h : (k : ℝ) * Real.pi + Real.pi / 2 + x = ((k : ℝ) * Real.pi + x) + Real.pi / 2 := by ring
  rw [h, Real.cos_add_pi_div_two, neg_sq, Real.sin_add, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi]
  ring_nf
  have h1 : (-1 : ℝ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  rw [h1]
  ring

private lemma B_isConnected {n : ℕ} (k : Fin n) : IsConnected (B n k) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ⟨k⟩)
  let p0 : ℝ × ℝ := (chebAngle n k, 0)
  have hp0 : p0 ∈ B n k := center_mem_B k
  let seg (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := ((1 - t) * p0.1 + t * q.1, t * q.2)
  have hseg_sub : ∀ q ∈ B n k, seg q '' Set.Icc (0 : ℝ) 1 ⊆ B n k := by
    rintro q hq _ ⟨t, ht, rfl⟩
    obtain ⟨hq1, hq2, hq3⟩ := hq
    obtain ⟨hp1, hp2, _⟩ := hp0
    refine ⟨?_, ?_, ?_⟩
    · simp only [seg]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have h1 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_of_lt hp1))
        have h2 := mul_pos ht_pos (sub_pos.mpr hq1)
        have hlin : (1 - t) * p0.1 + t * q.1 - ((k : ℕ) : ℝ) * Real.pi / (n : ℝ) =
            (1 - t) * (p0.1 - ((k : ℕ) : ℝ) * Real.pi / (n : ℝ)) +
              t * (q.1 - ((k : ℕ) : ℝ) * Real.pi / (n : ℝ)) := by ring
        linarith
    · simp only [seg]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have h1 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_of_lt hp2))
        have h2 := mul_pos ht_pos (sub_pos.mpr hq2)
        have hlin : (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) - ((1 - t) * p0.1 + t * q.1) =
            (1 - t) * ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) - p0.1) +
              t * ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) - q.1) := by ring
        linarith
    · simp only [seg, p0]
      set u : ℝ := (n : ℝ) * (q.1 - chebAngle n k)
      have hq1_mul : ((k : ℕ) : ℝ) * Real.pi < (n : ℝ) * q.1 := by
        have := (div_lt_iff₀ hn).mp hq1; linarith
      have hq2_mul : (n : ℝ) * q.1 < (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
        have := (lt_div_iff₀ hn).mp hq2; linarith
      have hu_lt : |u| ≤ Real.pi / 2 := by
        have hm := mul_chebAngle k
        have hu_eq : u = (n : ℝ) * q.1 - ((k : ℕ) : ℝ) * Real.pi - Real.pi / 2 := by
          simp only [u]; linarith
        rw [abs_le]
        push_cast at hq2_mul
        exact ⟨by linarith, by linarith⟩
      have htu_le : |t * u| ≤ |u| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg u) ht.2
      have hsin_sq : Real.sin (t * u) ^ 2 ≤ Real.sin u ^ 2 := by
        have habs_sin : ∀ y : ℝ, Real.sin y ^ 2 = Real.sin |y| ^ 2 := by
          intro y
          rcases le_total 0 y with hy | hy
          · rw [abs_of_nonneg hy]
          · rw [abs_of_nonpos hy, Real.sin_neg, neg_sq]
        rw [habs_sin (t * u), habs_sin u]
        have hmono := Real.strictMonoOn_sin.monotoneOn
          (show |t * u| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
            ⟨by linarith [abs_nonneg (t * u), Real.pi_pos], le_trans htu_le hu_lt⟩)
          (show |u| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
            ⟨by linarith [abs_nonneg u, Real.pi_pos], hu_lt⟩)
          htu_le
        have hnn : 0 ≤ Real.sin |t * u| :=
          Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _)
            (le_trans (le_trans htu_le hu_lt) (by linarith [Real.pi_pos]))
        exact pow_le_pow_left₀ hnn hmono 2
      have hcos_t : Real.cos ((n : ℝ) * ((1 - t) * chebAngle n k + t * q.1)) ^ 2 =
          Real.sin (t * u) ^ 2 := by
        have heq : (n : ℝ) * ((1 - t) * chebAngle n k + t * q.1) =
            ((k : ℕ) : ℝ) * Real.pi + Real.pi / 2 + t * u := by
          have hm := mul_chebAngle k
          simp only [u]
          linear_combination hm
        rw [heq, cos_nat_mul_pi_add_pi_div_two_add_sq]
      have hcos_q : Real.cos ((n : ℝ) * q.1) ^ 2 = Real.sin u ^ 2 := by
        have heq : (n : ℝ) * q.1 = ((k : ℕ) : ℝ) * Real.pi + Real.pi / 2 + u := by
          have hm := mul_chebAngle k
          simp only [u]
          linear_combination hm
        rw [heq, cos_nat_mul_pi_add_pi_div_two_add_sq]
      have hsinh_le : Real.sinh ((n : ℝ) * (t * q.2)) ^ 2 ≤ Real.sinh ((n : ℝ) * q.2) ^ 2 := by
        have heq : (n : ℝ) * (t * q.2) = t * ((n : ℝ) * q.2) := by ring
        rw [heq]
        set v : ℝ := (n : ℝ) * q.2
        rcases le_total 0 v with hv | hv
        · have h1 : 0 ≤ Real.sinh (t * v) := Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hv)
          have h2 : Real.sinh (t * v) ≤ Real.sinh v :=
            Real.sinh_strictMono.monotone (mul_le_of_le_one_left hv ht.2)
          exact pow_le_pow_left₀ h1 h2 2
        · have h1 : 0 ≤ Real.sinh (-(t * v)) :=
            Real.sinh_nonneg_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hv))
          have h2 : Real.sinh (-(t * v)) ≤ Real.sinh (-v) :=
            Real.sinh_strictMono.monotone (by nlinarith only [ht.2, hv])
          have hsq := pow_le_pow_left₀ h1 h2 2
          rwa [Real.sinh_neg, Real.sinh_neg, neg_sq, neg_sq] at hsq
      linarith
  have hpre : IsPreconnected (B n k) := by
    have hunion : B n k = ⋃ q : B n k, seg q.1 '' Set.Icc (0 : ℝ) 1 := by
      ext q
      simp only [Set.mem_iUnion]
      constructor
      · intro hq
        refine ⟨⟨q, hq⟩, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
        simp [seg]
      · rintro ⟨q', hmem⟩
        exact hseg_sub q'.1 q'.2 hmem
    rw [hunion]
    refine isPreconnected_iUnion (s := fun q : B n k => seg q.1 '' Set.Icc (0 : ℝ) 1) ?_ ?_
    · refine ⟨p0, Set.mem_iInter.mpr fun q => ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩⟩
      simp [seg, p0]
    · intro q
      have hcont : Continuous (seg q.1) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).prodMk (continuous_id.mul continuous_const)
      exact isPreconnected_Icc.image _ hcont.continuousOn
  exact ⟨⟨p0, hp0⟩, hpre⟩

private lemma C_comp_isConnected {n : ℕ} (k : Fin n) : IsConnected (C_comp n k) :=
  (B_isConnected k).image phi continuous_phi.continuousOn

private lemma U_isOpen (n : ℕ) (k : Fin n) : IsOpen (U n k) := by
  have heq : U n k = psi ⁻¹' Set.Ioo
      (Real.cos ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))
      (Real.cos (((k : ℕ) : ℝ) * Real.pi / (n : ℝ))) := rfl
  rw [heq]
  exact isOpen_Ioo.preimage continuous_psi

private lemma U_disjoint {n : ℕ} {j k : Fin n} (hjk : j ≠ k) : Disjoint (U n j) (U n k) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ⟨j⟩)
  have hord : ∀ a b : Fin n, a < b → Disjoint (U n a) (U n b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    have hle : (((a : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤
        ((b : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn)
      have hab' : (((a : ℕ) + 1 : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
      nlinarith [Real.pi_pos]
    have ha_mem : (((a : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      have ha' : (((a : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast a.isLt
      nlinarith [Real.pi_pos]
    have hb_mem : ((b : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      have hb' : ((b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt b.isLt
      nlinarith [Real.pi_pos]
    have hcos_le := Real.strictAntiOn_cos.antitoneOn ha_mem hb_mem hle
    linarith [hza.1, hzb.2]
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hord j k h
  · exact (hord k j h).symm

private lemma C_comp_eq_inter_U {n : ℕ} (k : Fin n) :
    C_comp n k = strictSublevelSet (cheb (R := ℂ) n) 1 ∩ U n k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ⟨k⟩)
  have hlo_mem : ((k : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn]
    have hk : ((k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt k.isLt
    nlinarith [Real.pi_pos]
  have hhi_mem : (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn]
    have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt
    nlinarith [Real.pi_pos]
  ext z
  constructor
  · rintro ⟨⟨α, β⟩, ⟨h1, h2, h3⟩, rfl⟩
    have hα_mem : α ∈ Set.Icc 0 Real.pi := ⟨le_trans hlo_mem.1 (le_of_lt h1),
      le_trans (le_of_lt h2) hhi_mem.2⟩
    refine ⟨?_, ?_, ?_⟩
    · change ‖(cheb (R := ℂ) n).eval (phi (α, β))‖ < 1
      have hsq := norm_sq_cheb_phi n α β
      nlinarith only [h3, hsq, norm_nonneg ((cheb (R := ℂ) n).eval (phi (α, β)))]
    · rw [psi_phi]
      exact Real.strictAntiOn_cos hα_mem hhi_mem h2
    · rw [psi_phi]
      exact Real.strictAntiOn_cos hlo_mem hα_mem h1
  · rintro ⟨hzS, hzU1, hzU2⟩
    obtain ⟨α, hα_mem, β, rfl⟩ := exists_phi_eq z
    rw [psi_phi] at hzU1 hzU2
    have h1 : ((k : ℕ) : ℝ) * Real.pi / (n : ℝ) < α := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn hα_mem hlo_mem hle) hzU2
    have h2 : α < (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn hhi_mem hα_mem hle) hzU1
    have h3 : Real.cos ((n : ℝ) * α) ^ 2 + Real.sinh ((n : ℝ) * β) ^ 2 < 1 / 4 := by
      have hlt : ‖(cheb (R := ℂ) n).eval (phi (α, β))‖ < 1 := hzS
      have hsq := norm_sq_cheb_phi n α β
      nlinarith only [hlt, hsq, norm_nonneg ((cheb (R := ℂ) n).eval (phi (α, β)))]
    exact ⟨(α, β), ⟨h1, h2, h3⟩, rfl⟩

private lemma strictSublevelSet_cheb_eq_iUnion {n : ℕ} (hn : 1 ≤ n) :
    strictSublevelSet (cheb (R := ℂ) n) 1 = ⋃ k : Fin n, C_comp n k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · intro hzS
    obtain ⟨α, hα_mem, β, rfl⟩ := exists_phi_eq z
    have h3 : Real.cos ((n : ℝ) * α) ^ 2 + Real.sinh ((n : ℝ) * β) ^ 2 < 1 / 4 := by
      have hlt : ‖(cheb (R := ℂ) n).eval (phi (α, β))‖ < 1 := hzS
      have hsq := norm_sq_cheb_phi n α β
      nlinarith only [hlt, hsq, norm_nonneg ((cheb (R := ℂ) n).eval (phi (α, β)))]
    have hnot_mul : ∀ m : ℕ, (n : ℝ) * α ≠ (m : ℝ) * Real.pi := by
      intro m heq
      rw [heq, Real.cos_nat_mul_pi] at h3
      have h1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith [sq_nonneg (Real.sinh ((n : ℝ) * β))]
    have ht_nonneg : 0 ≤ (n : ℝ) * α / Real.pi :=
      div_nonneg (mul_nonneg (le_of_lt hn_pos) hα_mem.1) (le_of_lt Real.pi_pos)
    have ht_lt : (n : ℝ) * α / Real.pi < (n : ℝ) := by
      have hα_lt : α < Real.pi := lt_of_le_of_ne hα_mem.2 fun heq =>
        hnot_mul n (by rw [heq])
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    let m : ℕ := ⌊(n : ℝ) * α / Real.pi⌋₊
    have hm_lt : m < n := by
      have hm_le : (m : ℝ) ≤ (n : ℝ) * α / Real.pi := Nat.floor_le ht_nonneg
      exact_mod_cast lt_of_le_of_lt hm_le ht_lt
    let k : Fin n := ⟨m, hm_lt⟩
    refine ⟨k, (α, β), ⟨?_, ?_, h3⟩, rfl⟩
    · have hle : (m : ℝ) ≤ (n : ℝ) * α / Real.pi := Nat.floor_le ht_nonneg
      have hle' : (m : ℝ) * Real.pi ≤ (n : ℝ) * α := (le_div_iff₀ Real.pi_pos).mp hle
      have hlt' : (m : ℝ) * Real.pi < (n : ℝ) * α :=
        lt_of_le_of_ne hle' (Ne.symm (hnot_mul m))
      exact (div_lt_iff₀ hn_pos).mpr (by linarith)
    · have hlt : (n : ℝ) * α / Real.pi < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt' : (n : ℝ) * α < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hlt
      rw [lt_div_iff₀ hn_pos]
      push_cast
      linarith
  · rintro ⟨k, hz⟩
    rw [C_comp_eq_inter_U k] at hz
    exact hz.1

private lemma connectedComponentIn_cheb_eq {n : ℕ} (hn : 1 ≤ n) (k : Fin n) {z : ℂ}
    (hz : z ∈ C_comp n k) :
    connectedComponentIn (strictSublevelSet (cheb (R := ℂ) n) 1) z = C_comp n k := by
  set S := strictSublevelSet (cheb (R := ℂ) n) 1
  have hCsubS : C_comp n k ⊆ S := by
    rw [C_comp_eq_inter_U k]; exact Set.inter_subset_left
  apply Set.Subset.antisymm
  · set K := connectedComponentIn S z
    have hK_pre : IsPreconnected K := isPreconnected_connectedComponentIn
    have hK_sub : K ⊆ S := connectedComponentIn_subset S z
    have hzK : z ∈ K := mem_connectedComponentIn (hCsubS hz)
    let V : Set ℂ := ⋃ (j : Fin n) (_ : j ≠ k), U n j
    have hV_open : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => U_isOpen n j
    have hK_union : K ⊆ U n k ∪ V := by
      intro w hw
      have hwS : w ∈ strictSublevelSet (cheb (R := ℂ) n) 1 := hK_sub hw
      rw [strictSublevelSet_cheb_eq_iUnion hn, Set.mem_iUnion] at hwS
      obtain ⟨j, hj⟩ := hwS
      rw [C_comp_eq_inter_U j] at hj
      by_cases hjk : j = k
      · exact Or.inl (hjk ▸ hj.2)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hjk, hj.2⟩)
    have hUV_disj : Disjoint (U n k) V := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hjk
      exact U_disjoint (Ne.symm hjk)
    have hzU : z ∈ U n k := (C_comp_eq_inter_U k ▸ hz).2
    have hKV_empty : ¬ (K ∩ V).Nonempty := by
      intro hne
      obtain ⟨w, _, hwU, hwV⟩ := hK_pre (U n k) V (U_isOpen n k) hV_open hK_union
        ⟨z, hzK, hzU⟩ hne
      exact Set.disjoint_left.mp hUV_disj hwU hwV
    intro w hw
    rw [C_comp_eq_inter_U k]
    refine ⟨hK_sub hw, ?_⟩
    rcases hK_union hw with hU | hV
    · exact hU
    · exact absurd ⟨w, hw, hV⟩ hKV_empty
  · exact (C_comp_isConnected k).isPreconnected.subset_connectedComponentIn hz hCsubS

private lemma numComponents_cheb {n : ℕ} (hn : 1 ≤ n) :
    numComponents (cheb (R := ℂ) n) = n := by
  unfold numComponents
  have hcomp : componentsIn (strictSublevelSet (cheb (R := ℂ) n) 1) = Set.range (C_comp n) := by
    ext t
    simp only [componentsIn, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨z, hzS, rfl⟩
      rw [strictSublevelSet_cheb_eq_iUnion hn, Set.mem_iUnion] at hzS
      obtain ⟨k, hzk⟩ := hzS
      exact ⟨k, (connectedComponentIn_cheb_eq hn k hzk).symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨z, hzk⟩ := (C_comp_isConnected k).nonempty
      have hzS : z ∈ strictSublevelSet (cheb (R := ℂ) n) 1 := (C_comp_eq_inter_U k ▸ hzk).1
      exact ⟨z, hzS, (connectedComponentIn_cheb_eq hn k hzk).symm⟩
  rw [hcomp]
  have hinj : Function.Injective (C_comp n) := by
    intro j k heq
    by_contra hjk
    obtain ⟨z, hzj⟩ := (C_comp_isConnected j).nonempty
    have hzk : z ∈ C_comp n k := heq ▸ hzj
    rw [C_comp_eq_inter_U j] at hzj
    rw [C_comp_eq_inter_U k] at hzk
    exact Set.disjoint_left.mp (U_disjoint hjk) hzj.2 hzk.2
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma chebyshev_segment_aux (F : Set ℂ) (hF : F = Complex.ofReal '' Set.Icc (-2 : ℝ) 2) :
    IsClosed F ∧ transfiniteDiameter F = 1 ∧ (∀ c : ℂ, ¬ F ⊆ Metric.closedBall c 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], MonicWithRootsIn F n f ∧ numComponents f = n := by
  subst hF
  refine ⟨(isCompact_Icc.image Complex.continuous_ofReal).isClosed,
    transfiniteDiameter_Icc_neg_two_two, ?_, ?_⟩
  · intro c hc
    have hneg : (-2 : ℂ) ∈ Metric.closedBall c 1 :=
      hc ⟨-2, ⟨le_rfl, by norm_num⟩, by norm_num⟩
    have hpos : (2 : ℂ) ∈ Metric.closedBall c 1 :=
      hc ⟨2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
    rw [Metric.mem_closedBall] at hneg hpos
    have htri := dist_triangle_right (-2 : ℂ) (2 : ℂ) c
    have h4 : dist (-2 : ℂ) (2 : ℂ) = 4 := by
      rw [Complex.dist_eq]
      have : (-2 : ℂ) - 2 = ((-4 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    linarith
  · intro n hn
    refine ⟨cheb (R := ℂ) n, ⟨cheb_monic hn, cheb_natDegree hn, ?_⟩, numComponents_cheb hn⟩
    intro z hz
    have hev : (cheb (R := ℂ) n).eval z = 0 :=
      (Polynomial.mem_roots (cheb_monic hn).ne_zero).mp hz
    rw [cheb_eq_prod_complex hn, Polynomial.eval_prod] at hev
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    exact ⟨chebRoot n k, chebRoot_mem_Icc k, hk.symm⟩

end ChebyshevSegmentProof

/--
Let $F\subset\mathbb{C}$ be a closed set of transfinite diameter $1$ which is not contained in
any closed disc of radius $1$.

If $f(z)=\prod_{i=1}^n(z-z_i)\in\mathbb{C}[x]$ with all $z_i\in F$ then can
$$\{ z: \lvert f(z)\rvert < 1\}$$
have $n$ connected components?

A problem of Erdős, Herzog, and Piranian [EHP58, p. 139, Problem 6], who proved that if $F$ is the
disc of radius $1$ then this set can have $n$ connected components (for example $f(z)=z^n+1$).

As in the answer of Ghosh and Ramachandran [GhRa24] to their Question 1.2, we read "can"
existentially: there is such an $F$ for which $n$ components occur for infinitely many $n$.
[GhRa24] answer this question in the affirmative; the classical example $F=[-2,2]$
[GhRa24, Example 2.7] already gives $n$ components for every $n\ge 1$, see
`erdos_1042.variants.chebyshev_segment`. The universal reading, for every such $F$, is
`erdos_1042.variants.universal`.
-/
theorem erdos_1042.parts.i :
    ∃ F : Set ℂ, IsClosed F ∧ transfiniteDiameter F = 1 ∧
      (∀ c : ℂ, ¬ F ⊆ Metric.closedBall c 1) ∧
      ∃ᶠ n : ℕ in atTop, ∃ f : ℂ[X], MonicWithRootsIn F n f ∧ numComponents f = n := by
  obtain ⟨hclosed, hdiam, hball, hcomp⟩ :=
    chebyshev_segment_aux (Complex.ofReal '' Set.Icc (-2 : ℝ) 2) rfl
  exact ⟨_, hclosed, hdiam, hball, (Filter.eventually_atTop.mpr ⟨1, hcomp⟩).frequently⟩

/--
Ghosh and Ramachandran [GhRa24, Example 2.7] note that for $F=[-2,2]\subset\mathbb{C}$ (a closed
set of transfinite diameter $1$ which is not contained in any closed disc of radius $1$) the
monic Chebyshev polynomial $f_n(z)=2T_n(z/2)$ has all its roots in $F$ and all its $n-1$ critical
values equal to $\pm 2$, so $\{\lvert f_n\rvert<1\}$ has exactly $n$ components, for every
$n\ge 1$.
-/
theorem erdos_1042.variants.chebyshev_segment (F : Set ℂ)
    (hF : F = Complex.ofReal '' Set.Icc (-2 : ℝ) 2) :
    IsClosed F ∧ transfiniteDiameter F = 1 ∧ (∀ c : ℂ, ¬ F ⊆ Metric.closedBall c 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], MonicWithRootsIn F n f ∧ numComponents f = n :=
  chebyshev_segment_aux F hF

section ConnectedLeQuarterProof

private lemma sum_card_Ioi_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
  have herase : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    intro i
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    intro i
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hswap : ∑ i : Fin n, (Finset.Iio i).card = ∑ i : Fin n, (Finset.Ioi i).card := by
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      simp [h.1, h.2]
    · intro q hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hq ⊢
      exact hq
    · intro _ _
      rfl
  have htot : ∑ i : Fin n, (Finset.univ.erase i).card = n * (n - 1) := by
    simp [Finset.card_erase_of_mem]
  have hsum : ∑ i : Fin n, (Finset.univ.erase i).card =
      2 * ∑ i : Fin n, (Finset.Ioi i).card := by
    calc ∑ i : Fin n, (Finset.univ.erase i).card
        = ∑ i : Fin n, ((Finset.Iio i).card + (Finset.Ioi i).card) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [herase i, Finset.card_union_of_disjoint (hdisj i)]
      _ = (∑ i : Fin n, (Finset.Iio i).card) + ∑ i : Fin n, (Finset.Ioi i).card :=
            Finset.sum_add_distrib
      _ = 2 * ∑ i : Fin n, (Finset.Ioi i).card := by rw [hswap, two_mul]
  rw [Nat.choose_two_right]
  omega

private lemma dist_le_one_of_connected_transfiniteDiameter_le_quarter {F : Set ℂ}
    (hconn : IsConnected F) (hd : transfiniteDiameter F ≤ 1 / 4)
    {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) :
    dist a b ≤ 1 := by
  by_cases hab : a = b
  · simp [hab]
  set D : ℝ := dist a b
  have hD_pos : 0 < D := dist_pos.mpr hab
  have hba_norm : ‖b - a‖ = D := by rw [← Complex.dist_eq, dist_comm]
  let u : ℂ := starRingEnd ℂ (b - a) / (D : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_conj, hba_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hD_pos, div_self (ne_of_gt hD_pos)]
  let L : ℂ → ℝ := fun z => ((z - a) * u).re
  have hL_cont : Continuous L := by
    unfold L
    exact Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
  have hL_lip : ∀ z w : ℂ, |L z - L w| ≤ dist z w := by
    intro z w
    have hdiff : L z - L w = ((z - w) * u).re := by
      simp only [L, ← Complex.sub_re]
      congr 1
      ring
    rw [hdiff, Complex.dist_eq]
    calc |((z - w) * u).re|
        ≤ ‖(z - w) * u‖ := Complex.abs_re_le_norm _
      _ = ‖z - w‖ * ‖u‖ := norm_mul _ _
      _ = ‖z - w‖ := by rw [hu_norm, mul_one]
  have hLa : L a = 0 := by simp [L]
  have hLb : L b = D := by
    have hmul : (b - a) * u = (D : ℂ) := by
      simp only [u]
      have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD_pos)
      rw [mul_div_assoc', Complex.mul_conj, ← Complex.sq_norm, hba_norm]
      push_cast
      field_simp [hD_ne]
    simp only [L]
    rw [hmul]
    exact Complex.ofReal_re D
  have hIcc_sub : Set.Icc (0 : ℝ) D ⊆ L '' F := by
    have hord : Set.OrdConnected (L '' F) :=
      (hconn.isPreconnected.image L hL_cont.continuousOn).ordConnected
    exact hord.out ⟨a, ha, hLa⟩ ⟨b, hb, hLb⟩
  have hbound : ∀ n : ℕ, 2 ≤ n → ENNReal.ofReal (D / 4) ≤ nthDiameter F n := by
    intro n hn
    have hchoose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hexp_pos : 0 < 1 / ((n.choose 2 : ℕ) : ℝ) := one_div_pos.mpr hchoose_pos
    have hy_mem : ∀ i : Fin n, (chebRoot n i + 2) * (D / 4) ∈ L '' F := by
      intro i
      apply hIcc_sub
      have hr := chebRoot_mem_Icc i
      exact ⟨by nlinarith [hr.1, hD_pos], by nlinarith [hr.2, hD_pos]⟩
    choose z hzF hzL using hy_mem
    unfold nthDiameter
    refine le_iSup_of_le z (le_iSup_of_le hzF ?_)
    have hprod_ge : ((D / 4) ^ n.choose 2) ≤
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, dist (z i) (z j) := by
      have hterm : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
          (D / 4) * |chebRoot n i - chebRoot n j| ≤ dist (z i) (z j) := by
        intro i j _
        have h1 := hL_lip (z i) (z j)
        rw [hzL i, hzL j] at h1
        have hdiff : (chebRoot n i + 2) * (D / 4) - (chebRoot n j + 2) * (D / 4) =
            (D / 4) * (chebRoot n i - chebRoot n j) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < D / 4)] at h1
        exact h1
      have hle1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((D / 4) * |chebRoot n i - chebRoot n j|)) ≤
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, dist (z i) (z j) := by
        refine Finset.prod_le_prod
          (fun i _ => Finset.prod_nonneg fun j _ => mul_nonneg (by positivity) (abs_nonneg _))
          (fun i _ => Finset.prod_le_prod
            (fun j _ => mul_nonneg (by positivity) (abs_nonneg _))
            (fun j hj => hterm i j hj))
      have hfac : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((D / 4) * |chebRoot n i - chebRoot n j|)) =
          (D / 4) ^ n.choose 2 *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |chebRoot n i - chebRoot n j| := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
        rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_eq_choose_two]
      rw [hfac] at hle1
      have hcheb := one_le_prod_Ioi_chebRoot (by omega : 1 ≤ n)
      have hpow_nn : 0 ≤ (D / 4) ^ n.choose 2 := by positivity
      calc (D / 4) ^ n.choose 2 = (D / 4) ^ n.choose 2 * 1 := (mul_one _).symm
        _ ≤ (D / 4) ^ n.choose 2 *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |chebRoot n i - chebRoot n j| :=
            mul_le_mul_of_nonneg_left hcheb hpow_nn
        _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, dist (z i) (z j) := hle1
    have hprod_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) =
        ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, dist (z i) (z j)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => dist_nonneg)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => dist_nonneg)]
      refine Finset.prod_congr rfl fun j _ => edist_dist (z i) (z j)
    rw [hprod_eq, ENNReal.ofReal_rpow_of_nonneg
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => dist_nonneg)
      (le_of_lt hexp_pos)]
    apply ENNReal.ofReal_le_ofReal
    have hrpow : ((D / 4) ^ n.choose 2) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) = D / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ D / 4),
        mul_one_div_cancel (ne_of_gt hchoose_pos), Real.rpow_one]
    calc D / 4 = ((D / 4) ^ n.choose 2) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) := hrpow.symm
      _ ≤ (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, dist (z i) (z j)) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hprod_ge (le_of_lt hexp_pos)
  have hfreq : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal (D / 4) ≤ nthDiameter F n :=
    (Filter.eventually_atTop.mpr ⟨2, hbound⟩).frequently
  have hle_td : ENNReal.ofReal (D / 4) ≤ transfiniteDiameter F :=
    Filter.le_limsup_of_frequently_le' hfreq
  have hle_q : ENNReal.ofReal (D / 4) ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact hq ▸ le_trans hle_td hd
  have hD4 : D / 4 ≤ 1 / 4 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle_q
  linarith

private lemma eval_norm_eq_multiset_prod {f : ℂ[X]} (hf : f.Monic) (z : ℂ) :
    ‖f.eval z‖ = (f.roots.map fun a => ‖z - a‖).prod := by
  have hprod : f = (f.roots.map fun a => X - C a).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
  conv_lhs => rw [hprod]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Multiset.induction_on f.roots (by simp) fun a s ih => by
    simp [ih]

private lemma multiset_prod_le_one {s : Multiset ℝ} (hnn : ∀ x ∈ s, 0 ≤ x)
    (hle : ∀ x ∈ s, x ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons]
    have ha0 : 0 ≤ a := hnn a (Multiset.mem_cons_self a s)
    have ha1 : a ≤ 1 := hle a (Multiset.mem_cons_self a s)
    have hs1 : s.prod ≤ 1 := ih (fun x hx => hnn x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
    have hs0 : 0 ≤ s.prod := Multiset.prod_nonneg (fun x hx => hnn x (Multiset.mem_cons_of_mem hx))
    nlinarith only [ha0, ha1, hs0, hs1]

private lemma one_le_multiset_prod {s : Multiset ℝ} (hle : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons]
    have ha1 : 1 ≤ a := hle a (Multiset.mem_cons_self a s)
    have hs1 : 1 ≤ s.prod := ih (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
    nlinarith only [ha1, hs1]

private lemma connectedComponentIn_eq_of_mem_roots {F : Set ℂ} {n : ℕ} {f : ℂ[X]}
    (hf : MonicWithRootsIn F n f) (hdiam : ∀ a ∈ F, ∀ b ∈ F, dist a b ≤ 1)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ∈ f.roots) (hr₂ : r₂ ∈ f.roots) :
    connectedComponentIn (strictSublevelSet f 1) r₁ =
      connectedComponentIn (strictSublevelSet f 1) r₂ := by
  let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * r₁ + (t : ℂ) * r₂
  have hγ_cont : Continuous γ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
  have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ strictSublevelSet f 1 := by
    rintro _ ⟨t, ht, rfl⟩
    change ‖f.eval (γ t)‖ < 1
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 : γ 0 = r₁ := by simp [γ]
      rw [h0, (Polynomial.mem_roots hf.1.ne_zero).mp hr₁, norm_zero]
      norm_num
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have h1 : γ 1 = r₂ := by simp [γ]
      rw [h1, (Polynomial.mem_roots hf.1.ne_zero).mp hr₂, norm_zero]
      norm_num
    rw [eval_norm_eq_multiset_prod hf.1]
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr₁
    rw [hs, Multiset.map_cons, Multiset.prod_cons]
    have hfirst : ‖γ t - r₁‖ < 1 := by
      have heq : γ t - r₁ = (t : ℂ) * (r₂ - r₁) := by simp only [γ]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hd12 : ‖r₂ - r₁‖ ≤ 1 := by
        rw [← Complex.dist_eq]
        exact hdiam r₂ (hf.2.2 r₂ hr₂) r₁ (hf.2.2 r₁ hr₁)
      nlinarith only [ht_pos, ht_lt, hd12, norm_nonneg (r₂ - r₁)]
    have hrest : (s.map fun a => ‖γ t - a‖).prod ≤ 1 := by
      apply multiset_prod_le_one
      · intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨a, _, rfl⟩ := hx
        exact norm_nonneg _
      · intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        have ha_mem : a ∈ f.roots := hs ▸ Multiset.mem_cons_of_mem ha
        have heq : γ t - a = ((1 - t : ℝ) : ℂ) * (r₁ - a) + (t : ℂ) * (r₂ - a) := by
          simp only [γ]; push_cast; ring
        rw [heq]
        have h1 : ‖r₁ - a‖ ≤ 1 := by
          rw [← Complex.dist_eq]; exact hdiam r₁ (hf.2.2 r₁ hr₁) a (hf.2.2 a ha_mem)
        have h2 : ‖r₂ - a‖ ≤ 1 := by
          rw [← Complex.dist_eq]; exact hdiam r₂ (hf.2.2 r₂ hr₂) a (hf.2.2 a ha_mem)
        calc ‖((1 - t : ℝ) : ℂ) * (r₁ - a) + (t : ℂ) * (r₂ - a)‖
            ≤ ‖((1 - t : ℝ) : ℂ) * (r₁ - a)‖ + ‖(t : ℂ) * (r₂ - a)‖ := norm_add_le _ _
          _ = (1 - t) * ‖r₁ - a‖ + t * ‖r₂ - a‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (sub_pos.mpr ht_lt), abs_of_pos ht_pos]
          _ ≤ (1 - t) * 1 + t * 1 := by nlinarith only [ht_pos, ht_lt, h1, h2]
          _ = 1 := by ring
    have hrest_nn : 0 ≤ (s.map fun a => ‖γ t - a‖).prod :=
      Multiset.prod_nonneg fun x hx => by
        rw [Multiset.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact norm_nonneg _
    nlinarith only [hfirst, hrest, hrest_nn, norm_nonneg (γ t - r₁)]
  have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponentIn (strictSublevelSet f 1) r₁ :=
    (isPreconnected_Icc.image γ hγ_cont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, by norm_num⟩, by simp [γ]⟩ hγ_sub
  have hr₂_mem : r₂ ∈ connectedComponentIn (strictSublevelSet f 1) r₁ :=
    hsub ⟨1, ⟨by norm_num, le_rfl⟩, by simp [γ]⟩
  exact connectedComponentIn_eq hr₂_mem

private lemma exists_root_in_connectedComponentIn {F : Set ℂ} {n : ℕ} {f : ℂ[X]}
    (hn : 1 ≤ n) (hf : MonicWithRootsIn F n f) (hdiam : ∀ a ∈ F, ∀ b ∈ F, dist a b ≤ 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ strictSublevelSet f 1) :
    ∃ r ∈ f.roots, r ∈ connectedComponentIn (strictSublevelSet f 1) z₀ := by
  set S := strictSublevelSet f 1
  set C := connectedComponentIn S z₀
  have hS_open : IsOpen S := isOpen_lt f.continuous.norm continuous_const
  have hC_open : IsOpen C := hS_open.connectedComponentIn
  have hC_sub_S : C ⊆ S := connectedComponentIn_subset S z₀
  have hcard : f.roots.card = n := by
    rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots, hf.2.1]
  have hroots_ne : f.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hS_bdd : Bornology.IsBounded S := by
    refine Metric.isBounded_ball (x := r₀) (r := 2) |>.subset fun z hz => ?_
    rw [Metric.mem_ball]
    by_contra hge
    push Not at hge
    have hge1 : 1 ≤ ‖f.eval z‖ := by
      rw [eval_norm_eq_multiset_prod hf.1]
      apply one_le_multiset_prod
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      have hda : dist a r₀ ≤ 1 := hdiam a (hf.2.2 a ha) r₀ (hf.2.2 r₀ hr₀)
      have htri := dist_triangle z a r₀
      rw [Complex.dist_eq, Complex.dist_eq] at htri
      rw [Complex.dist_eq] at hge
      linarith
    exact not_lt_of_ge hge1 hz
  have hC_bdd : Bornology.IsBounded C := hS_bdd.subset hC_sub_S
  have hfrontier_eq : ∀ w ∈ frontier C, ‖f.eval w‖ = 1 := by
    intro w hw
    have hw_cl : w ∈ closure C := hw.1
    have hw_not_C : w ∉ C := by
      intro hmem
      exact hw.2 (hC_open.interior_eq.symm ▸ hmem)
    have hle1 : ‖f.eval w‖ ≤ 1 := by
      have hcl_sub : closure C ⊆ {z : ℂ | ‖f.eval z‖ ≤ 1} :=
        closure_minimal (fun z hz => show ‖f.eval z‖ ≤ 1 from le_of_lt (hC_sub_S hz))
          (isClosed_le f.continuous.norm continuous_const)
      exact hcl_sub hw_cl
    have hnot_lt : ¬ ‖f.eval w‖ < 1 := by
      intro hlt
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open w hlt
      obtain ⟨y, hyC, hyball⟩ := Metric.mem_closure_iff.mp hw_cl ε hε
      rw [dist_comm] at hyball
      have hball_sub : Metric.ball w ε ⊆ connectedComponentIn S y :=
        (convex_ball w ε).isPreconnected.subset_connectedComponentIn hyball hball
      have hCy : connectedComponentIn S y = C := (connectedComponentIn_eq hyC).symm
      exact hw_not_C (hCy ▸ hball_sub (Metric.mem_ball_self hε))
    linarith
  by_contra hno_root
  push Not at hno_root
  have hne_on_C : ∀ w ∈ C, f.eval w ≠ 0 := by
    intro w hw h0
    exact hno_root w ((Polynomial.mem_roots hf.1.ne_zero).mpr h0) hw
  have hne_on_cl : ∀ w ∈ closure C, f.eval w ≠ 0 := by
    intro w hw
    rw [closure_eq_self_union_frontier] at hw
    rcases hw with hwC | hwF
    · exact hne_on_C w hwC
    · intro h0
      have h1 := hfrontier_eq w hwF
      rw [h0, norm_zero] at h1
      norm_num at h1
  have hd : DiffContOnCl ℂ (fun w => (f.eval w)⁻¹) C :=
    ⟨f.differentiable.differentiableOn.inv hne_on_C, f.continuous.continuousOn.inv₀ hne_on_cl⟩
  have hfront_le : ∀ w ∈ frontier C, ‖(f.eval w)⁻¹‖ ≤ 1 := by
    intro w hw
    rw [norm_inv, hfrontier_eq w hw, inv_one]
  have hinv_le : ‖(f.eval z₀)⁻¹‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hC_bdd hd hfront_le
      (subset_closure (mem_connectedComponentIn hz₀))
  rw [norm_inv] at hinv_le
  have hz₀_pos : 0 < ‖f.eval z₀‖ :=
    norm_pos_iff.mpr (hne_on_C z₀ (mem_connectedComponentIn hz₀))
  have h1_le : 1 ≤ ‖f.eval z₀‖ := (inv_le_one_iff₀.mp hinv_le).resolve_left (not_le_of_gt hz₀_pos)
  exact not_lt_of_ge h1_le hz₀

end ConnectedLeQuarterProof

/--
If $d\leq 1/4$ and $F$ is connected then the set has only one connected component.

This is [GhRa24, Theorem 2.1(c)]: if the logarithmic capacity of the compact connected set $K$ is
at most $1/4$ then $\{\lvert f\rvert<1\}$ is connected for every monic $f$ with all roots in $K$.
We take the degree $n\ge 1$ (for $n=0$ the set is empty) and, as in [GhRa24], positive capacity.
-/
theorem erdos_1042.variants.connected_le_quarter (F : Set ℂ) (hF : IsClosed F)
    (hconn : IsConnected F) (h₀ : 0 < transfiniteDiameter F) (hd : transfiniteDiameter F ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) (f : ℂ[X]) (hf : MonicWithRootsIn F n f) :
    numComponents f = 1 := by
  have _ : IsClosed F ∧ 0 < transfiniteDiameter F := ⟨hF, h₀⟩
  have hdiam : ∀ a ∈ F, ∀ b ∈ F, dist a b ≤ 1 := fun a ha b hb =>
    dist_le_one_of_connected_transfiniteDiameter_le_quarter hconn hd ha hb
  have hcard : f.roots.card = n := by
    rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots, hf.2.1]
  have hroots_ne : f.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hr₀S : r₀ ∈ strictSublevelSet f 1 := by
    change ‖f.eval r₀‖ < 1
    rw [(Polynomial.mem_roots hf.1.ne_zero).mp hr₀, norm_zero]
    norm_num
  have hcomp : componentsIn (strictSublevelSet f 1) =
      {connectedComponentIn (strictSublevelSet f 1) r₀} := by
    ext t
    simp only [componentsIn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨r, hr, hrc⟩ := exists_root_in_connectedComponentIn hn hf hdiam hz₀
      rw [connectedComponentIn_eq hrc]
      exact connectedComponentIn_eq_of_mem_roots hf hdiam hr hr₀
    · rintro rfl
      exact ⟨r₀, hr₀S, rfl⟩
  unfold numComponents
  rw [hcomp, Set.ncard_singleton]

end Erdos1042
