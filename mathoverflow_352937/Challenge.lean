module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# MathOverflow 352937 — Disproof of triviality from isomorphic slabs

Let $G$ be a Lie group acting smoothly on a connected manifold $M$, and let $f : M \to \mathbb{R}$
be smooth and $G$-invariant. Suppose that for any two open intervals $I, J \subseteq \mathbb{R}$
the $G$-bundles $f^{-1}(I)$ and $f^{-1}(J)$ are isomorphic over a diffeomorphism of the base
intervals. [MathOverflow 352937](https://mathoverflow.net/questions/352937) (asked by Bedovlat)
asks whether $f$ is then isomorphic to the trivial $G$-bundle
$\mathbb{R} \times f^{-1}(0) \to \mathbb{R}$, formulated as the existence of a smooth
$G$-equivariant $\mathbb{R}$-flow $\mathrm{Fl}$ on $M$ with $f(\mathrm{Fl}(t, x)) = f(x) + t$.

This package answers the question in the negative (negating
`Mathoverflow352937.exists_equivariant_flow` from `FormalConjectures/Mathoverflow/352937.lean`
verbatim): already for the trivial Lie group $G = \{1\}$, the open submanifold
$M = \mathbb{R}^2 \setminus \{(q_n, n) : n \in \mathbb{N}\}$
(where $q : \mathbb{N} \simeq \mathbb{Q}$)
with first projection $f(x, y) = x$ is a counterexample.
-/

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
  sorry

end Mathoverflow352937
