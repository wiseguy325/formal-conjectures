module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 1042 — Polynomial Lemniscate Components

Formalization of `erdos_1042.parts.i`, `erdos_1042.variants.chebyshev_segment`, and
`erdos_1042.variants.connected_le_quarter` (Erdős–Herzog–Piranian 1958; Ghosh–Ramachandran 2024,
arXiv:2312.13673).
-/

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

/-- The $n$-th diameter of $F\subseteq\mathbb{C}$. -/
noncomputable def nthDiameter (F : Set ℂ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ z : Fin n → ℂ, ⨆ _ : ∀ i, z i ∈ F,
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) ^ (1 / ((n.choose 2 : ℕ) : ℝ))

/-- The transfinite diameter (logarithmic capacity) of $F\subseteq\mathbb{C}$. -/
noncomputable def transfiniteDiameter (F : Set ℂ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ nthDiameter F n) atTop

/-- `f` is a monic polynomial of degree `n` all of whose roots lie in `F`. -/
def MonicWithRootsIn (F : Set ℂ) (n : ℕ) (f : ℂ[X]) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ ∀ z ∈ f.roots, z ∈ F

/-- The number of connected components of the open set $\{ z: \lvert f(z)\rvert < 1\}$. -/
noncomputable def numComponents (f : ℂ[X]) : ℕ :=
  (componentsIn (strictSublevelSet f 1)).ncard

theorem erdos_1042.parts.i :
    ∃ F : Set ℂ, IsClosed F ∧ transfiniteDiameter F = 1 ∧
      (∀ c : ℂ, ¬ F ⊆ Metric.closedBall c 1) ∧
      ∃ᶠ n : ℕ in atTop, ∃ f : ℂ[X], MonicWithRootsIn F n f ∧ numComponents f = n := by
  sorry

theorem erdos_1042.variants.chebyshev_segment (F : Set ℂ)
    (hF : F = Complex.ofReal '' Set.Icc (-2 : ℝ) 2) :
    IsClosed F ∧ transfiniteDiameter F = 1 ∧ (∀ c : ℂ, ¬ F ⊆ Metric.closedBall c 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], MonicWithRootsIn F n f ∧ numComponents f = n := by
  sorry

theorem erdos_1042.variants.connected_le_quarter (F : Set ℂ) (hF : IsClosed F)
    (hconn : IsConnected F) (h₀ : 0 < transfiniteDiameter F) (hd : transfiniteDiameter F ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) (f : ℂ[X]) (hf : MonicWithRootsIn F n f) :
    numComponents f = 1 := by
  sorry

end Erdos1042
