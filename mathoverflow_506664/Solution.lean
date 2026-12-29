module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathoverflow506664

/-- The rational number $\sum_{i=1}^k d_i/3^i$, with $d_i$ stored at index $i-1$. -/
def ternary (k : ℕ) (d : ℕ → ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (d i : ℚ) / 3 ^ (i + 1)

/-- The triples $(a,c,L)$ satisfying the ternary expansion conditions and both pairs of
strict inequalities. -/
def solutions : Set (ℚ × ℚ × ℚ) :=
  {t | ∃ (k : ℕ) (da dc : ℕ → ℕ), 5 ≤ k ∧
    (∀ i < k, (da i = 0 ∨ da i = 2) ∧ (dc i = 0 ∨ dc i = 2)) ∧
    da 0 = 2 ∧ dc 0 = 2 ∧ da 1 = 0 ∧ dc 1 = 0 ∧ da 2 = 0 ∧ dc 2 = 2 ∧
    t.1 = ternary k da ∧ t.2.1 = ternary k dc ∧ t.2.2 = (1 : ℚ) / 3 ^ k ∧
    t.1 ∈ Set.Icc (18 / 27 : ℚ) (19 / 27) ∧
    t.2.1 ∈ Set.Icc (20 / 27 : ℚ) (21 / 27) ∧
    t.1 ^ 2 + (t.2.1 + 2 * t.2.2 / 3) ^ 2 < 1 ∧
    1 < (t.1 + t.2.2 / 3) ^ 2 + (t.2.1 + t.2.2) ^ 2 ∧
    (t.1 + 2 * t.2.2 / 3) ^ 2 + t.2.1 ^ 2 < 1 ∧
    1 < (t.2.1 + t.2.2 / 3) ^ 2 + (t.1 + t.2.2) ^ 2}

private def P₀ : ℕ := 129140163
private def A₀ : ℕ := 86605274
private def C₀ : ℕ := 95795136
private def Q : ℕ := 200
private def p₀ : ℕ := 201
private def q₀ : ℕ := 364

/-- Power of `3` computed by primitive recursion for fast kernel reduction. -/
private def pow3 : ℕ → ℕ
  | 0 => 1
  | m + 1 => pow3 m * 3

private theorem pow3_eq (m : ℕ) : pow3 m = 3 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pow3, ih, pow_succ]

/-- `isCantor m u` holds iff `u < 3 ^ m` and every base-`3` digit of `u` lies in `{0, 2}`. -/
private def isCantor : ℕ → ℕ → Bool
  | 0, u => Nat.beq u 0
  | m + 1, u =>
    (Nat.beq (u % 3) 0 || Nat.beq (u % 3) 2) && isCantor m (u / 3)

private theorem isCantor_lt : ∀ m u : ℕ, isCantor m u = true → u < 3 ^ m
  | 0, u, h => by
    simp only [isCantor, Nat.beq_eq] at h
    omega
  | m + 1, u, h => by
    simp only [isCantor, Bool.and_eq_true] at h
    have ih := isCantor_lt m (u / 3) h.2
    rw [pow_succ]
    omega

private theorem isCantor_append (k A : ℕ) (hA : isCantor k A = true) :
    ∀ m u : ℕ, isCantor m u = true → isCantor (k + m) (A * 3 ^ m + u) = true
  | 0, u, hu => by
    simp only [isCantor, Nat.beq_eq] at hu
    simpa [hu] using hA
  | m + 1, u, hu => by
    simp only [isCantor, Bool.and_eq_true] at hu
    have hmod : (A * 3 ^ (m + 1) + u) % 3 = u % 3 := by
      rw [pow_succ, ← Nat.mul_assoc]
      omega
    have hdiv : (A * 3 ^ (m + 1) + u) / 3 = A * 3 ^ m + u / 3 := by
      rw [pow_succ, ← Nat.mul_assoc]
      omega
    rw [← Nat.add_assoc]
    simp only [isCantor, hmod, hdiv, hu.1, Bool.true_and]
    exact isCantor_append k A hA m (u / 3) hu.2

/-- Most-significant-first base-`3` digits of `A` of length `k`. -/
private def digitsOf (k A : ℕ) : ℕ → ℕ :=
  fun i => (A / 3 ^ (k - 1 - i)) % 3

private theorem digitsOf_succ_lt (k A i : ℕ) (hi : i < k) :
    digitsOf (k + 1) A i = digitsOf k (A / 3) i := by
  unfold digitsOf
  have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
  rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]

private theorem isCantor_digitsOf :
    ∀ k A : ℕ, isCantor k A = true → ∀ i < k, digitsOf k A i = 0 ∨ digitsOf k A i = 2
  | 0, _, _, _, hi => by omega
  | k + 1, A, h, i, hi => by
    simp only [isCantor, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · rw [digitsOf_succ_lt k A i hlt]
      exact isCantor_digitsOf k (A / 3) h.2 i hlt
    · simpa [digitsOf] using h.1

private theorem ternary_digitsOf :
    ∀ k A : ℕ, A < 3 ^ k → ternary k (digitsOf k A) = (A : ℚ) / 3 ^ k
  | 0, A, hA => by
    have : A = 0 := by omega
    simp [ternary, this]
  | k + 1, A, hA => by
    unfold ternary
    rw [Finset.sum_range_succ]
    have hcongr :
        ∑ i ∈ Finset.range k, (digitsOf (k + 1) A i : ℚ) / 3 ^ (i + 1) =
          ternary k (digitsOf k (A / 3)) := by
      unfold ternary
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [digitsOf_succ_lt k A i (Finset.mem_range.mp hi)]
    have hlt : A / 3 < 3 ^ k := by rw [pow_succ] at hA; omega
    rw [hcongr, ternary_digitsOf k (A / 3) hlt]
    have hlast : digitsOf (k + 1) A k = A % 3 := by simp [digitsOf]
    rw [hlast, pow_succ]
    have hdm : ((A / 3 : ℕ) : ℚ) * 3 + ((A % 3 : ℕ) : ℚ) = (A : ℚ) := by
      exact_mod_cast (by omega : A / 3 * 3 + A % 3 = A)
    rw [← hdm, add_div, mul_div_mul_right _ _ (by norm_num : (3 : ℚ) ≠ 0)]

/-- Scaled lower preimage numerator for a word `(u, v)` returning into `[p₀ / Q, q₀ / Q]`. -/
private def loNum (u v : ℕ) : ℕ :=
  p₀ * P₀ + 2 * Q * ((A₀ + 1) * u + (C₀ + 1) * v)

/-- Scaled upper preimage numerator for a word `(u, v)` returning into `[p₀ / Q, q₀ / Q]`. -/
private def hiNum (u v : ℕ) : ℕ :=
  q₀ * P₀ + 2 * Q * (A₀ * u + C₀ * v)

/-- Pure-`Nat` checker verifying that the preimage intervals of `l` cover
`[curN / (Q P₀ curD), q₀ / Q]` with strict margin past `q₀ / Q`. -/
private def checkCover (curN curD : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => Nat.ble (q₀ * P₀ * curD + 1) curN
  | (m, u, v) :: rest =>
    let pm := pow3 m
    Nat.ble 1 m && isCantor m u && isCantor m v &&
      Nat.ble (loNum u v * curD) (curN * pm) &&
      checkCover (hiNum u v) pm rest

private theorem checkCover_sound :
    ∀ (l : List (ℕ × ℕ × ℕ)) (curN curD : ℕ),
      0 < curD → checkCover curN curD l = true →
      ∀ (P R : ℤ), 0 < P →
        (curN : ℤ) * P ≤ R * ((Q : ℤ) * (P₀ : ℤ) * (curD : ℤ)) →
        (Q : ℤ) * R ≤ (q₀ : ℤ) * P →
        ∃ m u v : ℕ, 1 ≤ m ∧ isCantor m u = true ∧ isCantor m v = true ∧
          (loNum u v : ℤ) * P ≤ R * ((Q : ℤ) * (P₀ : ℤ) * (3 ^ m : ℤ)) ∧
          R * ((Q : ℤ) * (P₀ : ℤ) * (3 ^ m : ℤ)) ≤ (hiNum u v : ℤ) * P
  | [], curN, curD, hD, hc, P, R, hP, hlo, hhi => by
    simp only [checkCover, Nat.ble_eq] at hc
    have hcz : (q₀ : ℤ) * (P₀ : ℤ) * (curD : ℤ) + 1 ≤ (curN : ℤ) := by exact_mod_cast hc
    have hDz : (0 : ℤ) < (curD : ℤ) := by exact_mod_cast hD
    have hP0 : (0 : ℤ) < (P₀ : ℤ) := by norm_num [P₀]
    have h1 : (Q : ℤ) * R * ((P₀ : ℤ) * (curD : ℤ)) ≤
        (q₀ : ℤ) * P * ((P₀ : ℤ) * (curD : ℤ)) :=
      mul_le_mul_of_nonneg_right hhi (by nlinarith)
    have h2 : ((q₀ : ℤ) * (P₀ : ℤ) * (curD : ℤ) + 1) * P ≤ (curN : ℤ) * P :=
      mul_le_mul_of_nonneg_right hcz (le_of_lt hP)
    linarith
  | (m, u, v) :: rest, curN, curD, hD, hc, P, R, hP, hlo, hhi => by
    simp only [checkCover, Bool.and_eq_true, Nat.ble_eq, pow3_eq] at hc
    rcases hc with ⟨⟨⟨⟨hm, hu⟩, hv⟩, hov⟩, hrest⟩
    have hpm_pos : 0 < 3 ^ m := pow_pos (by norm_num) m
    by_cases hle : R * ((Q : ℤ) * (P₀ : ℤ) * (3 ^ m : ℤ)) ≤ (hiNum u v : ℤ) * P
    · refine ⟨m, u, v, hm, hu, hv, ?_, hle⟩
      have hovz : (loNum u v : ℤ) * (curD : ℤ) ≤ (curN : ℤ) * (3 ^ m : ℤ) := by
        exact_mod_cast hov
      have hDz : (0 : ℤ) < (curD : ℤ) := by exact_mod_cast hD
      have hpmz : (0 : ℤ) ≤ (3 ^ m : ℤ) := by exact_mod_cast Nat.zero_le (3 ^ m)
      have h1 : (loNum u v : ℤ) * (curD : ℤ) * P ≤ (curN : ℤ) * (3 ^ m : ℤ) * P :=
        mul_le_mul_of_nonneg_right hovz (le_of_lt hP)
      have h2 : (curN : ℤ) * P * (3 ^ m : ℤ) ≤
          R * ((Q : ℤ) * (P₀ : ℤ) * (curD : ℤ)) * (3 ^ m : ℤ) :=
        mul_le_mul_of_nonneg_right hlo hpmz
      have h3 : (loNum u v : ℤ) * P * (curD : ℤ) ≤
          R * ((Q : ℤ) * (P₀ : ℤ) * (3 ^ m : ℤ)) * (curD : ℤ) := by linarith
      exact le_of_mul_le_mul_right h3 hDz
    · refine checkCover_sound rest (hiNum u v) (3 ^ m) hpm_pos hrest P R hP ?_ hhi
      push_cast
      linarith

/-- Self-returning 118-word certificate covering `[201 / 200, 364 / 200]` on all descendants of the
level-`17` Cantor square `(A₀, C₀) = (86605274, 95795136)`. Each entry is `(m, u, v)` with
`1 ≤ m ≤ 14` and `u, v` having `m` base-`3` digits in `{0, 2}`. -/
private def cert : List (ℕ × ℕ × ℕ) := [
  (4, 0, 54), (2, 6, 0), (6, 566, 26),
  (7, 168, 1464), (7, 1520, 242), (8, 506, 4394),
  (8, 4590, 702), (7, 1700, 80), (6, 56, 488),
  (6, 510, 78), (7, 0, 1620), (8, 512, 4400),
  (8, 4596, 708), (7, 180, 1458), (7, 1532, 236),
  (6, 0, 540), (2, 0, 6), (4, 62, 8),
  (8, 5102, 674), (9, 702, 15228), (9, 15128, 2186),
  (9, 17520, 24), (9, 15138, 2178), (8, 234, 5076),
  (8, 5046, 726), (9, 704, 15230), (11, 136260, 19620),
  (12, 473112, 702), (12, 19016, 411236), (11, 157956, 6),
  (9, 17522, 26), (9, 15140, 2180), (5, 8, 188),
  (5, 216, 0), (6, 54, 540), (5, 188, 26),
  (5, 18, 180), (4, 72, 0), (4, 6, 60),
  (5, 218, 2), (6, 60, 546), (8, 4374, 1458),
  (9, 1628, 14768), (9, 17718, 222), (11, 118118, 39386),
  (9, 1638, 14760), (9, 13124, 4376), (11, 14748, 132846),
  (14, 4305984, 53970), (13, 1063070, 354536), (13, 1435328, 17990),
  (12, 354366, 118170), (12, 478386, 6048), (8, 5906, 74),
  (7, 1458, 486), (6, 656, 8), (5, 20, 182),
  (5, 162, 54), (1, 2, 0), (1, 0, 2),
  (5, 80, 188), (5, 222, 60), (6, 72, 720),
  (7, 728, 1700), (8, 654, 6486), (12, 53054, 525392),
  (12, 177074, 413270), (13, 158994, 1576332), (13, 531252, 1239786),
  (14, 476984, 4728998), (11, 162398, 44300), (9, 6558, 15306),
  (9, 18044, 4922), (11, 59028, 137760), (9, 1964, 19460),
  (9, 18054, 4914), (8, 2186, 5102), (6, 668, 182),
  (5, 24, 240), (4, 74, 20), (4, 8, 80),
  (5, 224, 62), (5, 54, 216), (6, 674, 188),
  (5, 26, 242), (5, 234, 54), (9, 4542, 17502),
  (9, 2160, 19656), (11, 19190, 177140), (12, 512424, 120204),
  (12, 58328, 530738), (11, 40886, 157526), (9, 18978, 4452),
  (8, 1514, 5834), (8, 6326, 1484), (9, 4374, 17658),
  (9, 2162, 19658), (9, 4554, 17496), (9, 18980, 4454),
  (8, 1458, 5886), (4, 18, 72), (2, 8, 2),
  (6, 728, 188), (7, 654, 1950), (7, 2006, 728),
  (8, 1964, 5852), (8, 6048, 2160), (7, 2186, 566),
  (6, 218, 650), (6, 672, 240), (7, 486, 2106),
  (8, 1970, 5858), (8, 6054, 2166), (7, 666, 1944),
  (7, 2018, 722), (6, 162, 702), (2, 2, 8),
  (4, 80, 26)
]

private theorem cert_valid : checkCover (p₀ * P₀) 1 cert = true := by
  rfl

/-- Inductive invariant for a level-`k` Cantor subsquare `[A / 3^k, (A + 1) / 3^k] ×
[C / 3^k, (C + 1) / 3^k]` nested inside the level-`17` box `(A₀, C₀)` whose rescaled residual
`d = 3^k (1 - (A / 3^k)^2 - (C / 3^k)^2)` lies in `[p₀ / Q, q₀ / Q] = [201 / 200, 364 / 200]`. -/
private def Good (k A C : ℕ) : Prop :=
  17 ≤ k ∧
  isCantor k A = true ∧
  isCantor k C = true ∧
  A₀ * 3 ^ k ≤ A * P₀ ∧
  (A + 1) * P₀ ≤ (A₀ + 1) * 3 ^ k ∧
  C₀ * 3 ^ k ≤ C * P₀ ∧
  (C + 1) * P₀ ≤ (C₀ + 1) * 3 ^ k ∧
  (p₀ : ℤ) * (3 ^ k : ℤ) ≤ (Q : ℤ) * ((3 ^ k : ℤ) ^ 2 - (A : ℤ) ^ 2 - (C : ℤ) ^ 2) ∧
  (Q : ℤ) * ((3 ^ k : ℤ) ^ 2 - (A : ℤ) ^ 2 - (C : ℤ) ^ 2) ≤ (q₀ : ℤ) * (3 ^ k : ℤ)

private theorem good_base : Good 17 A₀ C₀ := by
  refine ⟨le_rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [P₀, A₀, C₀, Q, p₀, q₀]

private theorem good_step {k A C : ℕ} (hG : Good k A C) :
    ∃ k' A' C' : ℕ, k < k' ∧ Good k' A' C' := by
  rcases hG with ⟨hk, hCA, hCC, hAlo, hAhi, hClo, hChi, hRlo, hRhi⟩
  set P : ℤ := (3 : ℤ) ^ k
  set R : ℤ := P ^ 2 - (A : ℤ) ^ 2 - (C : ℤ) ^ 2
  have hP : 0 < P := pow_pos (by norm_num) k
  have hP0 : (0 : ℤ) < (P₀ : ℤ) := by norm_num [P₀]
  have hQ0 : (0 : ℤ) ≤ (Q : ℤ) := by norm_num [Q]
  have hstart : ((p₀ * P₀ : ℕ) : ℤ) * P ≤ R * ((Q : ℤ) * (P₀ : ℤ) * ((1 : ℕ) : ℤ)) := by
    have h1 := mul_le_mul_of_nonneg_right hRlo (le_of_lt hP0)
    push_cast
    linarith
  obtain ⟨m, u, v, hm, hu, hv, hlo, hhi⟩ :=
    checkCover_sound cert (p₀ * P₀) 1 (by norm_num) cert_valid P R hP hstart hRhi
  have hult : u < 3 ^ m := isCantor_lt m u hu
  have hvlt : v < 3 ^ m := isCantor_lt m v hv
  refine ⟨k + m, A * 3 ^ m + u, C * 3 ^ m + v, by omega, by omega,
    isCantor_append k A hCA m u hu, isCantor_append k C hCC m v hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_add]
    have h1 := Nat.mul_le_mul_right (3 ^ m) hAlo
    linarith [Nat.zero_le (u * P₀)]
  · rw [pow_add]
    have h1 := Nat.mul_le_mul_right (3 ^ m) hAhi
    have h2 := Nat.mul_le_mul_right P₀ (show u + 1 ≤ 3 ^ m by omega)
    linarith
  · rw [pow_add]
    have h1 := Nat.mul_le_mul_right (3 ^ m) hClo
    linarith [Nat.zero_le (v * P₀)]
  · rw [pow_add]
    have h1 := Nat.mul_le_mul_right (3 ^ m) hChi
    have h2 := Nat.mul_le_mul_right P₀ (show v + 1 ≤ 3 ^ m by omega)
    linarith
  · set pm : ℤ := (3 : ℤ) ^ m
    have hpm : 0 ≤ pm := le_of_lt (pow_pos (by norm_num) m)
    have hAhiZ : ((A : ℤ) + 1) * (P₀ : ℤ) ≤ ((A₀ : ℤ) + 1) * P := by
      dsimp only [P]; exact_mod_cast hAhi
    have hChiZ : ((C : ℤ) + 1) * (P₀ : ℤ) ≤ ((C₀ : ℤ) + 1) * P := by
      dsimp only [P]; exact_mod_cast hChi
    have huZ : (u : ℤ) ≤ pm := by dsimp only [pm]; exact_mod_cast le_of_lt hult
    have hvZ : (v : ℤ) ≤ pm := by dsimp only [pm]; exact_mod_cast le_of_lt hvlt
    have hu0 : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
    have hv0 : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
    have hAu : (2 * (A : ℤ) * pm + (u : ℤ)) * (P₀ : ℤ) ≤ 2 * ((A₀ : ℤ) + 1) * P * pm := by
      have h1 := mul_le_mul_of_nonneg_right hAhiZ hpm
      nlinarith only [h1, huZ, hP0, hpm]
    have hCv : (2 * (C : ℤ) * pm + (v : ℤ)) * (P₀ : ℤ) ≤ 2 * ((C₀ : ℤ) + 1) * P * pm := by
      have h1 := mul_le_mul_of_nonneg_right hChiZ hpm
      nlinarith only [h1, hvZ, hP0, hpm]
    have hAu' := mul_le_mul_of_nonneg_left hAu (mul_nonneg hQ0 hu0)
    have hCv' := mul_le_mul_of_nonneg_left hCv (mul_nonneg hQ0 hv0)
    have hlo' := mul_le_mul_of_nonneg_right hlo hpm
    have hloEq : (loNum u v : ℤ) =
        (p₀ : ℤ) * (P₀ : ℤ) +
          2 * (Q : ℤ) * (((A₀ : ℤ) + 1) * (u : ℤ) + ((C₀ : ℤ) + 1) * (v : ℤ)) := by
      simp [loNum]
    rw [hloEq] at hlo'
    have hR' : (P * pm) ^ 2 - ((A : ℤ) * pm + (u : ℤ)) ^ 2 - ((C : ℤ) * pm + (v : ℤ)) ^ 2 =
        pm ^ 2 * R - (u : ℤ) * (2 * (A : ℤ) * pm + (u : ℤ)) -
          (v : ℤ) * (2 * (C : ℤ) * pm + (v : ℤ)) := by
      dsimp only [R]; ring
    have hscaled : (p₀ : ℤ) * (P * pm) * (P₀ : ℤ) ≤
        (Q : ℤ) * ((P * pm) ^ 2 - ((A : ℤ) * pm + (u : ℤ)) ^ 2 -
          ((C : ℤ) * pm + (v : ℤ)) ^ 2) * (P₀ : ℤ) := by
      rw [hR']; linarith
    have hres := le_of_mul_le_mul_right hscaled hP0
    rw [pow_add]
    push_cast
    exact hres
  · set pm : ℤ := (3 : ℤ) ^ m
    have hpm : 0 ≤ pm := le_of_lt (pow_pos (by norm_num) m)
    have hAloZ : (A₀ : ℤ) * P ≤ (A : ℤ) * (P₀ : ℤ) := by
      dsimp only [P]; exact_mod_cast hAlo
    have hCloZ : (C₀ : ℤ) * P ≤ (C : ℤ) * (P₀ : ℤ) := by
      dsimp only [P]; exact_mod_cast hClo
    have hu0 : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
    have hv0 : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
    have hAu : 2 * (A₀ : ℤ) * P * pm ≤ (2 * (A : ℤ) * pm + (u : ℤ)) * (P₀ : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_right hAloZ hpm
      nlinarith only [h1, hu0, hP0]
    have hCv : 2 * (C₀ : ℤ) * P * pm ≤ (2 * (C : ℤ) * pm + (v : ℤ)) * (P₀ : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_right hCloZ hpm
      nlinarith only [h1, hv0, hP0]
    have hAu' := mul_le_mul_of_nonneg_left hAu (mul_nonneg hQ0 hu0)
    have hCv' := mul_le_mul_of_nonneg_left hCv (mul_nonneg hQ0 hv0)
    have hhi' := mul_le_mul_of_nonneg_right hhi hpm
    have hhiEq : (hiNum u v : ℤ) =
        (q₀ : ℤ) * (P₀ : ℤ) + 2 * (Q : ℤ) * ((A₀ : ℤ) * (u : ℤ) + (C₀ : ℤ) * (v : ℤ)) := by
      simp [hiNum]
    rw [hhiEq] at hhi'
    have hR' : (P * pm) ^ 2 - ((A : ℤ) * pm + (u : ℤ)) ^ 2 - ((C : ℤ) * pm + (v : ℤ)) ^ 2 =
        pm ^ 2 * R - (u : ℤ) * (2 * (A : ℤ) * pm + (u : ℤ)) -
          (v : ℤ) * (2 * (C : ℤ) * pm + (v : ℤ)) := by
      dsimp only [R]; ring
    have hscaled : (Q : ℤ) * ((P * pm) ^ 2 - ((A : ℤ) * pm + (u : ℤ)) ^ 2 -
          ((C : ℤ) * pm + (v : ℤ)) ^ 2) * (P₀ : ℤ) ≤
        (q₀ : ℤ) * (P * pm) * (P₀ : ℤ) := by
      rw [hR']; linarith
    have hres := le_of_mul_le_mul_right hscaled hP0
    rw [pow_add]
    push_cast
    exact hres

private theorem good_mem_solutions {k A C : ℕ} (hG : Good k A C) :
    ((A : ℚ) / 3 ^ k, (C : ℚ) / 3 ^ k, (1 : ℚ) / 3 ^ k) ∈ solutions := by
  rcases hG with ⟨hk, hCA, hCC, hAlo, hAhi, hClo, hChi, hRlo, hRhi⟩
  have hAlt : A < 3 ^ k := isCantor_lt k A hCA
  have hClt : C < 3 ^ k := isCantor_lt k C hCC
  have hP0_pos : 0 < P₀ := by norm_num [P₀]
  have hA18 : 18 * 3 ^ k ≤ 27 * A := Nat.le_of_mul_le_mul_right (by
    have h0 := Nat.mul_le_mul_right (3 ^ k) (by norm_num [P₀, A₀] : 18 * P₀ ≤ 27 * A₀)
    linarith) hP0_pos
  have hA19 : 27 * (A + 1) ≤ 19 * 3 ^ k := Nat.le_of_mul_le_mul_right (by
    have h0 := Nat.mul_le_mul_right (3 ^ k) (by norm_num [P₀, A₀] : 27 * (A₀ + 1) ≤ 19 * P₀)
    linarith) hP0_pos
  have hC20 : 20 * 3 ^ k ≤ 27 * C := Nat.le_of_mul_le_mul_right (by
    have h0 := Nat.mul_le_mul_right (3 ^ k) (by norm_num [P₀, C₀] : 20 * P₀ ≤ 27 * C₀)
    linarith) hP0_pos
  have hC21 : 27 * (C + 1) ≤ 21 * 3 ^ k := Nat.le_of_mul_le_mul_right (by
    have h0 := Nat.mul_le_mul_right (3 ^ k) (by norm_num [P₀, C₀] : 27 * (C₀ + 1) ≤ 21 * P₀)
    linarith) hP0_pos
  set s := k - 3
  have hks : k = s + 3 := by omega
  have hpow3 : 3 ^ k = 27 * 3 ^ s := by rw [hks, pow_add]; ring
  have hAs_lo : 18 * 3 ^ s ≤ A := by omega
  have hAs_hi : A < 19 * 3 ^ s := by omega
  have hCs_lo : 20 * 3 ^ s ≤ C := by omega
  have hCs_hi : C < 21 * 3 ^ s := by omega
  have hP_pos : (0 : ℚ) < (3 : ℚ) ^ k := pow_pos (by norm_num) k
  have hP_ne : (3 : ℚ) ^ k ≠ 0 := ne_of_gt hP_pos
  have hA_loQ : (A₀ : ℚ) / (P₀ : ℚ) ≤ (A : ℚ) / 3 ^ k := by
    rw [div_le_div_iff₀ (by norm_num [P₀]) hP_pos]; exact_mod_cast hAlo
  have hA_hiQ : ((A : ℚ) + 1) / 3 ^ k ≤ ((A₀ : ℚ) + 1) / (P₀ : ℚ) := by
    rw [div_le_div_iff₀ hP_pos (by norm_num [P₀])]; exact_mod_cast hAhi
  have hC_loQ : (C₀ : ℚ) / (P₀ : ℚ) ≤ (C : ℚ) / 3 ^ k := by
    rw [div_le_div_iff₀ (by norm_num [P₀]) hP_pos]; exact_mod_cast hClo
  have hC_hiQ : ((C : ℚ) + 1) / 3 ^ k ≤ ((C₀ : ℚ) + 1) / (P₀ : ℚ) := by
    rw [div_le_div_iff₀ hP_pos (by norm_num [P₀])]; exact_mod_cast hChi
  set a : ℚ := (A : ℚ) / 3 ^ k
  set c : ℚ := (C : ℚ) / 3 ^ k
  set L : ℚ := (1 : ℚ) / 3 ^ k
  have hL_pos : 0 < L := div_pos one_pos hP_pos
  have haL : a + L = ((A : ℚ) + 1) / 3 ^ k := by dsimp only [a, L]; rw [← add_div]
  have hcL : c + L = ((C : ℚ) + 1) / 3 ^ k := by dsimp only [c, L]; rw [← add_div]
  rw [← haL] at hA_hiQ
  rw [← hcL] at hC_hiQ
  have hRloQ : (p₀ : ℚ) * (3 : ℚ) ^ k ≤
      (Q : ℚ) * (((3 : ℚ) ^ k) ^ 2 - (A : ℚ) ^ 2 - (C : ℚ) ^ 2) := by exact_mod_cast hRlo
  have hRhiQ : (Q : ℚ) * (((3 : ℚ) ^ k) ^ 2 - (A : ℚ) ^ 2 - (C : ℚ) ^ 2) ≤
      (q₀ : ℚ) * (3 : ℚ) ^ k := by exact_mod_cast hRhi
  have hP2 : (0 : ℚ) < ((3 : ℚ) ^ k) ^ 2 := sq_pos_of_pos hP_pos
  have haP : a * (3 : ℚ) ^ k = (A : ℚ) := div_mul_cancel₀ _ hP_ne
  have hcP : c * (3 : ℚ) ^ k = (C : ℚ) := div_mul_cancel₀ _ hP_ne
  have hLP : L * (3 : ℚ) ^ k = 1 := div_mul_cancel₀ _ hP_ne
  have hres_id : (1 - a ^ 2 - c ^ 2) * ((3 : ℚ) ^ k) ^ 2 =
      ((3 : ℚ) ^ k) ^ 2 - (A : ℚ) ^ 2 - (C : ℚ) ^ 2 := by
    rw [← haP, ← hcP]; ring
  have hL_id : L * ((3 : ℚ) ^ k) ^ 2 = (3 : ℚ) ^ k := by
    calc L * ((3 : ℚ) ^ k) ^ 2 = (L * (3 : ℚ) ^ k) * (3 : ℚ) ^ k := by ring
      _ = (3 : ℚ) ^ k := by rw [hLP, one_mul]
  have hd_lo : (201 / 200 : ℚ) * L ≤ 1 - a ^ 2 - c ^ 2 := by
    apply le_of_mul_le_mul_right _ hP2
    norm_num [Q, p₀] at hRloQ
    linarith
  have hd_hi : 1 - a ^ 2 - c ^ 2 ≤ (364 / 200 : ℚ) * L := by
    apply le_of_mul_le_mul_right _ hP2
    norm_num [Q, q₀] at hRhiQ
    linarith
  norm_num [P₀, A₀, C₀] at hA_loQ hA_hiQ hC_loQ hC_hiQ
  have ha0 : (670 / 1000 : ℚ) ≤ a := by linarith only [hA_loQ]
  have ha1 : a + L ≤ (671 / 1000 : ℚ) := by linarith only [hA_hiQ]
  have hc0 : (741 / 1000 : ℚ) ≤ c := by linarith only [hC_loQ]
  have hc1 : c + L ≤ (742 / 1000 : ℚ) := by linarith only [hC_hiQ]
  refine ⟨k, digitsOf k A, digitsOf k C, by omega,
    fun i hi => ⟨isCantor_digitsOf k A hCA i hi, isCantor_digitsOf k C hCC i hi⟩,
    ?_, ?_, ?_, ?_, ?_, ?_,
    (ternary_digitsOf k A hAlt).symm, (ternary_digitsOf k C hClt).symm, rfl,
    ⟨by linarith only [ha0], by linarith only [ha1, hL_pos]⟩,
    ⟨by linarith only [hc0], by linarith only [hc1, hL_pos]⟩, ?_, ?_, ?_, ?_⟩
  · unfold digitsOf
    have he : 3 ^ (k - 1 - 0) = 9 * 3 ^ s := by
      rw [show k - 1 - 0 = s + 2 by omega, pow_add]; ring
    rw [he, Nat.div_eq_of_lt_le (by omega : 2 * (9 * 3 ^ s) ≤ A) (by omega)]
  · unfold digitsOf
    have he : 3 ^ (k - 1 - 0) = 9 * 3 ^ s := by
      rw [show k - 1 - 0 = s + 2 by omega, pow_add]; ring
    rw [he, Nat.div_eq_of_lt_le (by omega : 2 * (9 * 3 ^ s) ≤ C) (by omega)]
  · unfold digitsOf
    have he : 3 ^ (k - 1 - 1) = 3 * 3 ^ s := by
      rw [show k - 1 - 1 = s + 1 by omega, pow_add]; ring
    rw [he, Nat.div_eq_of_lt_le (by omega : 6 * (3 * 3 ^ s) ≤ A) (by omega)]
  · unfold digitsOf
    have he : 3 ^ (k - 1 - 1) = 3 * 3 ^ s := by
      rw [show k - 1 - 1 = s + 1 by omega, pow_add]; ring
    rw [he, Nat.div_eq_of_lt_le (by omega : 6 * (3 * 3 ^ s) ≤ C) (by omega)]
  · unfold digitsOf
    rw [show k - 1 - 2 = s by omega,
      Nat.div_eq_of_lt_le (by omega : 18 * 3 ^ s ≤ A) (by omega)]
  · unfold digitsOf
    rw [show k - 1 - 2 = s by omega,
      Nat.div_eq_of_lt_le (by omega : 20 * 3 ^ s ≤ C) (by omega)]
  · dsimp only; nlinarith only [hc1, hL_pos, hd_lo]
  · dsimp only; nlinarith only [ha0, hc0, hL_pos, hd_hi]
  · dsimp only; nlinarith only [ha1, hL_pos, hd_lo]
  · dsimp only; nlinarith only [ha0, hc0, hL_pos, hd_hi]

/--
[MathOverflow 506664](https://mathoverflow.net/questions/506664):
there are infinitely many triples $(a, c, L)$ satisfying the stated ternary expansion conditions
and both pairs of strict inequalities.
-/
theorem mathoverflow_506664 : solutions.Infinite := by
  have hstep : ∀ s : {t : ℕ × ℕ × ℕ // Good t.1 t.2.1 t.2.2},
      ∃ s' : {t : ℕ × ℕ × ℕ // Good t.1 t.2.1 t.2.2}, s.1.1 < s'.1.1 := by
    intro ⟨⟨k, A, C⟩, hG⟩
    obtain ⟨k', A', C', hlt, hG'⟩ := good_step hG
    exact ⟨⟨(k', A', C'), hG'⟩, hlt⟩
  choose nxt hnxt using hstep
  let seq : ℕ → {t : ℕ × ℕ × ℕ // Good t.1 t.2.1 t.2.2} :=
    fun n => Nat.rec ⟨(17, A₀, C₀), good_base⟩ (fun _ s => nxt s) n
  have hmono : StrictMono (fun n => (seq n).1.1) :=
    strictMono_nat_of_lt_succ fun n => hnxt (seq n)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n => (((seq n).1.2.1 : ℚ) / 3 ^ (seq n).1.1,
                    ((seq n).1.2.2 : ℚ) / 3 ^ (seq n).1.1,
                    (1 : ℚ) / 3 ^ (seq n).1.1)) ?_
    (fun n => good_mem_solutions (seq n).2)
  intro i j hij
  have h3 : (1 : ℚ) / 3 ^ (seq i).1.1 = (1 : ℚ) / 3 ^ (seq j).1.1 :=
    congrArg (fun t => t.2.2) hij
  have hpowQ : (3 : ℚ) ^ (seq i).1.1 = (3 : ℚ) ^ (seq j).1.1 := by
    simpa [one_div] using h3
  have hpowN : 3 ^ (seq i).1.1 = 3 ^ (seq j).1.1 := by exact_mod_cast hpowQ
  apply hmono.injective
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hpowN (ne_of_lt (Nat.pow_lt_pow_right (by norm_num) hlt))
  · exact absurd hpowN (ne_of_gt (Nat.pow_lt_pow_right (by norm_num) hgt))

end Mathoverflow506664
