module

public import Solution.IntegralBox
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Arxiv2602_02349

/-- A finite domain containing every positive integer edge tuple of volume $n$. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface of a box is the sum of the products of all but one of its edges. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- Admissible edge tuples are positive, sorted, and have product exactly the given volume. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

private instance {n k : ℕ} (d : SideTuple n k) : Decidable (IsAdmissible d) := by
  unfold IsAdmissible Monotone
  infer_instance

/-- An admissible tuple minimizes the surface among every admissible tuple of the same volume. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

theorem minimum_surface_box_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d := by
  intro h
  let p : Fin 9 → ℕ := ![443, 631, 1103, 1601, 2309, 2707, 3499, 5171, 6299]
  let N : ℕ := 351643186705871067273690732127
  let S : ℕ := 150136331390474545767
  have hprod : ∏ i : Fin 9, p i = N := by decide
  have hchk : IntegralBox.checkThreeWayBound S
      ((List.finRange 9).map p) (fun _ ↦ 1) (fun _ ↦ 0) = true := by decide
  have hmin : ∀ e : SideTuple N 3, IsAdmissible e → S ≤ halfSurfaceArea e := by
    intro e ⟨hpos, _, hvol⟩
    exact IntegralBox.halfSurface_ge_of_nine_primes (M := 6299)
      (fun i ↦ by fin_cases i <;> norm_num [p]) (by decide) (by decide)
      (by rw [hprod]; decide) hchk (fun j ↦ (e j : ℕ)) hpos (hvol.trans hprod.symm)
  let d₁ : SideTuple N 3 := ![⟨6178894597, by decide⟩, ⟨7534038409, by decide⟩, ⟨7553767099, by decide⟩]
  let d₂ : SideTuple N 3 := ![⟨6363445069, by decide⟩, ⟨6894260689, by decide⟩, ⟨8015344747, by decide⟩]
  have hd₁ : IsMinimizer d₁ := ⟨by decide, fun e he ↦ by
    simpa only [show halfSurfaceArea d₁ = S by decide] using hmin e he⟩
  have hd₂ : IsMinimizer d₂ := ⟨by decide, fun e he ↦ by
    simpa only [show halfSurfaceArea d₂ = S by decide] using hmin e he⟩
  obtain ⟨_, _, huniq⟩ := h N (by decide) 3 (by decide)
  exact (show d₁ ≠ d₂ by decide) ((huniq d₁ hd₁).trans (huniq d₂ hd₂).symm)

end Arxiv2602_02349
