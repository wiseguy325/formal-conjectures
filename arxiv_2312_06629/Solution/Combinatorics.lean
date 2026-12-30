module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace LoopsUnboundedAux

/-- The nine fixed odd primes `{3, 5, 7, 11, 13, 17, 19, 23, 29}`. -/
def basePrime : Fin 9 → ℕ := ![3, 5, 7, 11, 13, 17, 19, 23, 29]

/-- The finset of the nine fixed odd primes. -/
def basePrimes : Finset ℕ := Finset.univ.image basePrime

/-- Product of the nine fixed odd primes. -/
def Q0 : ℕ := ∏ i : Fin 9, basePrime i

/-- A positive natural number whose prime factors all lie in `basePrimes`. -/
def IsPSmooth (d : ℕ) : Prop := 0 < d ∧ ∀ p ∈ d.primeFactors, p ∈ basePrimes

/-- Evaluate an exponent tuple `a : Fin 9 → ℕ` to `∏ i, (basePrime i) ^ (a i)`. -/
def evalExp (a : Fin 9 → ℕ) : ℕ := ∏ i : Fin 9, basePrime i ^ a i

/-- The multiplicative box `{∏ i, p_i ^ a_i : 0 ≤ a_i < L}`. -/
def smoothBox (L : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : Fin 9 => Finset.range L).image evalExp

theorem basePrime_prime (i : Fin 9) : (basePrime i).Prime := by
  fin_cases i <;> norm_num [basePrime]

theorem basePrime_odd (i : Fin 9) : Odd (basePrime i) := by
  fin_cases i <;> decide

theorem basePrime_ge_three (i : Fin 9) : 3 ≤ basePrime i := by
  fin_cases i <;> decide

theorem basePrime_le_29 (i : Fin 9) : basePrime i ≤ 29 := by
  fin_cases i <;> decide

theorem basePrime_injective : Function.Injective basePrime := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [basePrime]

theorem basePrimes_card : basePrimes.card = 9 := by
  rw [basePrimes, Finset.card_image_of_injective _ basePrime_injective, Finset.card_fin]

theorem Q0_pos : 0 < Q0 :=
  Finset.prod_pos fun i _ => (basePrime_prime i).pos

theorem Q0_eq_prod_basePrimes : Q0 = ∏ p ∈ basePrimes, p := by
  rw [basePrimes, Finset.prod_image (fun i _ j _ h => basePrime_injective h), Q0]

theorem IsPSmooth.odd {d : ℕ} (hd : IsPSmooth d) : Odd d := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ d := by omega
  have hmem : 2 ∈ basePrimes := hd.2 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hd.1.ne'⟩)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  have := basePrime_ge_three i
  omega

theorem IsPSmooth.primeFactors_subset {d : ℕ} (hd : IsPSmooth d) :
    d.primeFactors ⊆ basePrimes := hd.2

theorem IsPSmooth.rad_dvd_Q0 {d : ℕ} (hd : IsPSmooth d) :
    (∏ p ∈ d.primeFactors, p) ∣ Q0 := by
  rw [Q0_eq_prod_basePrimes]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hd.2

theorem evalExp_pos (a : Fin 9 → ℕ) : 0 < evalExp a :=
  Finset.prod_pos fun i _ => pow_pos (basePrime_prime i).pos _

theorem evalExp_add (a b : Fin 9 → ℕ) : evalExp (a + b) = evalExp a * evalExp b := by
  simp only [evalExp, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem evalExp_factorization (a : Fin 9 → ℕ) (i : Fin 9) :
    (evalExp a).factorization (basePrime i) = a i := by
  unfold evalExp
  rw [Nat.factorization_prod (fun j _ => (pow_pos (basePrime_prime j).pos _).ne')]
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Nat.factorization_pow, (basePrime_prime i).factorization]
  · intro j _ hji
    have hne : basePrime j ≠ basePrime i := fun h => hji (basePrime_injective h)
    simp [Nat.factorization_pow, (basePrime_prime j).factorization, hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem evalExp_injective : Function.Injective evalExp := by
  intro a b h
  funext i
  have := congrArg (fun n => n.factorization (basePrime i)) h
  simpa [evalExp_factorization] using this

theorem evalExp_isPSmooth (a : Fin 9 → ℕ) : IsPSmooth (evalExp a) := by
  refine ⟨evalExp_pos a, fun p hp => ?_⟩
  rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hdvd, _⟩
  have hfac : ∀ (S : Finset (Fin 9)), p ∣ ∏ i ∈ S, basePrime i ^ a i → ∃ i ∈ S, p ∣ basePrime i ^ a i := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; simp at h; exact (hpp.ne_one h).elim
    | @insert j S hj ih =>
      intro h; rw [Finset.prod_insert hj] at h
      rcases hpp.dvd_mul.mp h with h1 | h2
      · exact ⟨j, Finset.mem_insert_self _ _, h1⟩
      · rcases ih h2 with ⟨i, hi, hpi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
  rcases hfac Finset.univ hdvd with ⟨i, _, hi⟩
  have hpi := hpp.dvd_of_dvd_pow hi
  have heq := (Nat.prime_dvd_prime_iff_eq hpp (basePrime_prime i)).mp hpi
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩

theorem smoothBox_card (L : ℕ) : (smoothBox L).card = L ^ 9 := by
  rw [smoothBox, Finset.card_image_of_injective _ evalExp_injective, Fintype.card_piFinset]
  simp

theorem mem_smoothBox_isPSmooth {L s : ℕ} (hs : s ∈ smoothBox L) : IsPSmooth s := by
  rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩
  exact evalExp_isPSmooth a

theorem mem_smoothBox_le {L s : ℕ} (hs : s ∈ smoothBox L) : s ≤ 29 ^ (9 * L) := by
  rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
  rw [Fintype.mem_piFinset] at ha
  calc evalExp a
      ≤ ∏ _i : Fin 9, 29 ^ L := by
        refine Finset.prod_le_prod fun i _ => ?_
        have hai : a i ≤ L := Nat.le_of_lt (Finset.mem_range.mp (ha i))
        exact (Nat.pow_le_pow_left (basePrime_le_29 i) _).trans
          (Nat.pow_le_pow_right (by norm_num) hai)
    _ = (29 ^ L) ^ 9 := by simp
    _ = 29 ^ (9 * L) := by rw [← pow_mul, mul_comm]

theorem mul_mem_smoothBox {L u v : ℕ} (hu : u ∈ smoothBox L) (hv : v ∈ smoothBox L) :
    u * v ∈ smoothBox (2 * L) := by
  rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
  rw [← evalExp_add]
  refine Finset.mem_image.mpr ⟨a + b, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
  have hai := Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)
  have hbi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
  exact Finset.mem_range.mpr (by simp only [Pi.add_apply]; omega)

/-- Local copy of Das's map `φ_k`. -/
def phiAux (k x : ℕ) : ℕ := if x.Prime then x + k else x.primeFactors.sup id

/-- Local copy of `loops k`. -/
def loopsAux (k : ℕ) : Set (Set ℕ) :=
  {c | ∃ x : ℕ, 2 ≤ x ∧ x ∈ Function.periodicPts (phiAux k) ∧
    c = Set.range fun n : ℕ => (phiAux k)^[n] x}

private lemma phiAux_mul_eq_prime {r u v : ℕ} (hr : 29 ≤ r) (hu : IsPSmooth u) (hv : 0 < v)
    (hq : (r * v + 1).Prime) (k : ℕ) :
    phiAux k (r * u * (r * v + 1)) = r * v + 1 := by
  set q := r * v + 1
  have hru_ge : 2 ≤ r * u := by have := hu.1; nlinarith
  have hq_ge : 2 ≤ q := hq.two_le
  have hnp : ¬ (r * u * q).Prime := Nat.not_prime_mul (by omega) (by omega)
  rw [phiAux, ite_eq_right hnp]
  apply le_antisymm
  · refine Finset.sup_le fun l hl => ?_
    rcases Nat.mem_primeFactors.mp hl with ⟨hlp, hdvd, _⟩
    change l ≤ q
    have hr_lt_q : r < q := by dsimp [q]; nlinarith
    rcases hlp.dvd_mul.mp hdvd with h1 | h2
    · rcases hlp.dvd_mul.mp h1 with hlr | hlu
      · exact (Nat.le_of_dvd (by omega) hlr).trans hr_lt_q.le
      · have hmem := hu.2 l (Nat.mem_primeFactors.mpr ⟨hlp, hlu, hu.1.ne'⟩)
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        have := basePrime_le_29 i
        omega
    · exact Nat.le_of_dvd hq.pos h2
  · have hqmem : q ∈ (r * u * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left _ _, by positivity⟩
    exact Finset.le_sup (f := id) hqmem

private lemma four_loop_mem_and_min {r u v w : ℕ} (hr : 29 ≤ r)
    (hu : IsPSmooth u) (hv : IsPSmooth v) (huv : u * v = w) (hle : u ≤ v)
    (hp : (r * u + 1).Prime) (hq : (r * v + 1).Prime) :
    let k := r ^ 2 * w - 1
    let p := r * u + 1
    let c := Set.range fun n : ℕ => (phiAux k)^[n] p
    c ∈ loopsAux k ∧ p ∈ c ∧ ∀ y ∈ c, p ≤ y := by
  intro k p c
  set q := r * v + 1
  have hu1 := hu.1
  have hv1 := hv.1
  have hpos_uv : 1 ≤ r ^ 2 * (u * v) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : phiAux k p = r * u * q := by
    rw [phiAux, ite_eq_left hp]
    have : (r * u + 1) + (r ^ 2 * (u * v) - 1) = r * u * (r * v + 1) := by
      zify [hpos_uv]; ring
    simpa [k, p, q, huv] using this
  have h2 : phiAux k (r * u * q) = q := phiAux_mul_eq_prime hr hu hv1 hq k
  have h3 : phiAux k q = r * v * p := by
    rw [phiAux, ite_eq_left hq]
    have : (r * v + 1) + (r ^ 2 * (u * v) - 1) = r * v * (r * u + 1) := by
      zify [hpos_uv]; ring
    simpa [k, p, q, huv] using this
  have h4 : phiAux k (r * v * p) = p := phiAux_mul_eq_prime hr hv hu1 hp k
  have hper : Function.IsPeriodicPt (phiAux k) 4 p := by
    change (phiAux k)^[4] p = p
    simp [Function.iterate_succ_apply', h1, h2, h3, h4]
  have hmod : ∀ n : ℕ, (phiAux k)^[n] p = (phiAux k)^[n % 4] p := by
    intro n
    have hmul : ∀ t : ℕ, (phiAux k)^[4 * t] p = p := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, show (phiAux k)^[4] p = p from hper, ih]
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [add_comm, Function.iterate_add_apply, hmul]
  refine ⟨⟨p, hp.two_le, ⟨4, by norm_num, hper⟩, rfl⟩, ⟨0, rfl⟩, ?_⟩
  rintro y ⟨n, rfl⟩
  dsimp only
  rw [hmod n]
  have hpq : p ≤ q := by dsimp [p, q]; nlinarith
  have hruq : p ≤ r * u * q := hpq.trans (Nat.le_mul_of_pos_left q (by positivity))
  have hrvp : p ≤ r * v * p := Nat.le_mul_of_pos_left p (by positivity)
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 4
  · simp
  · simp [h1, hruq]
  · simp [Function.iterate_succ_apply', h1, h2, hpq]
  · simp [Function.iterate_succ_apply', h1, h2, h3, hrvp]

/-- Reduction of `loops_unbounded` to a uniform prime-in-AP lower bound on `smoothBox L`. -/
theorem loops_unbounded_of_prime_ap_lower
    (hAP : ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ ∀ L ≥ L₀,
      let R := ⌊Real.exp ((L : ℝ) ^ 4)⌋₊
      ∀ s ∈ smoothBox L,
        c * (R : ℝ) / (L : ℝ) ^ 4 ≤
          (((Finset.Icc 29 R).filter fun r => (r * s + 1).Prime).card : ℝ)) :
    ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ (m : ℕ∞) < (loopsAux k).encard := by
  rcases hAP with ⟨c, L₀, hc, hbound⟩
  intro m
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (max (max (L₀ : ℝ) 2) (1024 * ((m : ℝ) + 1) / c ^ 2))
  have hL0 : L₀ ≤ L := by exact_mod_cast (le_max_left _ _ |>.trans (le_max_left _ _) |>.trans hL_gt.le)
  have hL2 : 2 ≤ L := by exact_mod_cast (le_max_right _ _ |>.trans (le_max_left _ _) |>.trans hL_gt.le)
  have hL_big : 1024 * ((m : ℝ) + 1) / c ^ 2 < (L : ℝ) := (le_max_right _ _).trans_lt hL_gt
  have hL_pos : (0 : ℝ) < L := by positivity
  set R := ⌊Real.exp ((L : ℝ) ^ 4)⌋₊
  have hR_ge : 29 ≤ R := by
    apply Nat.le_floor
    have h16 : (16 : ℝ) ≤ (L : ℝ) ^ 4 := by
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
      nlinarith [sq_nonneg ((L : ℝ) - 2)]
    have he : (29 : ℝ) ≤ Real.exp 16 := by
      have h1 := Real.add_one_le_exp (4 : ℝ)
      have h2 : Real.exp 16 = (Real.exp 4) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (5 : ℝ) ^ 4 ≤ (Real.exp 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      rw [h2]; linarith
    exact he.trans (Real.exp_le_exp.mpr h16)
  have hR_pos : (0 : ℝ) < R := by positivity
  let I := Finset.Icc 29 R
  let S : ℕ → Finset ℕ := fun r => (smoothBox L).filter fun s => (r * s + 1).Prime
  have hdouble : ∑ r ∈ I, (S r).card =
      ∑ s ∈ smoothBox L, (I.filter fun r => (r * s + 1).Prime).card := by
    simp only [S, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ge : c * (R : ℝ) * (L : ℝ) ^ 5 ≤ ∑ r ∈ I, ((S r).card : ℝ) := by
    rw [← Nat.cast_sum, hdouble, Nat.cast_sum]
    calc c * (R : ℝ) * (L : ℝ) ^ 5
        = ∑ _s ∈ smoothBox L, (c * (R : ℝ) / (L : ℝ) ^ 4) := by
          rw [Finset.sum_const, smoothBox_card, nsmul_eq_mul, Nat.cast_pow]
          field_simp
      _ ≤ ∑ s ∈ smoothBox L, ((I.filter fun r => (r * s + 1).Prime).card : ℝ) :=
          Finset.sum_le_sum fun s hs => hbound L hL0 s hs
  have hI_card : (I.card : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (show (Finset.Icc 29 R).card ≤ R by rw [Nat.card_Icc]; omega)
  have hex_r : ∃ r ∈ I, c * (L : ℝ) ^ 5 ≤ ((S r).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ r ∈ I, ((S r).card : ℝ) < ∑ _r ∈ I, (c * (L : ℝ) ^ 5) :=
      Finset.sum_lt_sum_of_nonempty ⟨29, Finset.mem_Icc.mpr ⟨le_rfl, hR_ge⟩⟩ hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have : (I.card : ℝ) * (c * (L : ℝ) ^ 5) ≤ (R : ℝ) * (c * (L : ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_right hI_card (by positivity)
    linarith
  rcases hex_r with ⟨r, hrI, hrS⟩
  have hr29 : 29 ≤ r := (Finset.mem_Icc.mp hrI).1
  let pairs := (S r) ×ˢ (S r)
  let W := smoothBox (2 * L)
  have hmaps : ∀ p ∈ pairs, p.1 * p.2 ∈ W := fun p hp =>
    mul_mem_smoothBox (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
  have hW_card : (W.card : ℝ) = 512 * (L : ℝ) ^ 9 := by
    rw [show W.card = (2 * L) ^ 9 from smoothBox_card (2 * L)]
    push_cast; ring
  have hpairs_gt : 2 * m * W.card < pairs.card := by
    have h1 : (2 * (m : ℝ) + 2) * (512 * (L : ℝ) ^ 9) < (c * (L : ℝ) ^ 5) ^ 2 := by
      have h2 : 1024 * ((m : ℝ) + 1) < c ^ 2 * (L : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < c ^ 2)).mp hL_big
        linarith
      have hL9 : (0 : ℝ) < (L : ℝ) ^ 9 := by positivity
      nlinarith [show (c * (L : ℝ) ^ 5) ^ 2 = c ^ 2 * (L : ℝ) * (L : ℝ) ^ 9 by ring]
    have h3 : (c * (L : ℝ) ^ 5) ^ 2 ≤ (pairs.card : ℝ) := by
      rw [show pairs.card = (S r).card * (S r).card from Finset.card_product _ _, Nat.cast_mul, ← sq]
      exact pow_le_pow_left₀ (by positivity) hrS 2
    have h4 : ((2 * m * W.card : ℕ) : ℝ) < (pairs.card : ℝ) := by
      push_cast; rw [hW_card]; nlinarith [pow_pos hL_pos 9]
    exact_mod_cast h4
  have hex_w : ∃ w ∈ W, 2 * m < (pairs.filter fun p => p.1 * p.2 = w).card := by
    by_contra hall
    push Not at hall
    have hsum : pairs.card = ∑ w ∈ W, (pairs.filter fun p => p.1 * p.2 = w).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      calc pairs.card = ∑ _p ∈ pairs, 1 := by simp
        _ = ∑ p ∈ pairs, ∑ w ∈ W, if p.1 * p.2 = w then 1 else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp [hmaps p hp]
    have hle : ∑ w ∈ W, (pairs.filter fun p => p.1 * p.2 = w).card ≤ ∑ _w ∈ W, (2 * m) :=
      Finset.sum_le_sum hall
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
    omega
  obtain ⟨w, hwW, hw_gt⟩ := hex_w
  let F := pairs.filter fun p => p.1 * p.2 = w
  let Fle := F.filter fun p => p.1 ≤ p.2
  have hF_sub : F ⊆ Fle ∪ Fle.image Prod.swap := by
    intro p hp
    rcases le_total p.1 p.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.swap, ?_, Prod.swap_swap p⟩)
      rcases Finset.mem_filter.mp hp with ⟨hpp, hpw⟩
      rcases Finset.mem_product.mp hpp with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, by simpa [mul_comm] using hpw⟩, h⟩
  have hFle_gt : m < Fle.card := by
    have h1 : F.card ≤ Fle.card + Fle.card :=
      (Finset.card_le_card hF_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    change 2 * m < F.card at hw_gt
    omega
  have hw_pos : 0 < w := (mem_smoothBox_isPSmooth hwW).1
  let k := r ^ 2 * w - 1
  have hk_pos : 0 < k := by
    have hr2 : 2 ≤ r ^ 2 := by nlinarith
    have hr2w : 2 ≤ r ^ 2 * w := hr2.trans (Nat.le_mul_of_pos_right _ hw_pos)
    dsimp [k]; omega
  let orb : ℕ × ℕ → Set ℕ := fun p => Set.range fun n : ℕ => (phiAux k)^[n] (r * p.1 + 1)
  have horb_prop : ∀ p ∈ Fle, orb p ∈ loopsAux k ∧ (r * p.1 + 1) ∈ orb p ∧
      ∀ y ∈ orb p, r * p.1 + 1 ≤ y := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpF, hle⟩
    rcases Finset.mem_filter.mp hpF with ⟨hpp, hpw⟩
    rcases Finset.mem_product.mp hpp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨huB, hup⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hvB, hvp⟩
    exact four_loop_mem_and_min hr29 (mem_smoothBox_isPSmooth huB)
      (mem_smoothBox_isPSmooth hvB) hpw hle hup hvp
  have horb_inj : Set.InjOn orb (Fle : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := horb_prop p₁ hp₁
    have h2 := horb_prop p₂ hp₂
    have hle1 : r * p₁.1 + 1 ≤ r * p₂.1 + 1 := h1.2.2 _ (heq ▸ h2.2.1)
    have hle2 : r * p₂.1 + 1 ≤ r * p₁.1 + 1 := h2.2.2 _ (heq.symm ▸ h1.2.1)
    have hu_eq : p₁.1 = p₂.1 := by nlinarith
    have hw1 : p₁.1 * p₁.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have hw2 : p₂.1 * p₂.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    have hu_pos : 0 < p₁.1 := by
      have huB := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
      exact (mem_smoothBox_isPSmooth huB).1
    have hv_eq : p₁.2 = p₂.2 := by
      rw [← hu_eq] at hw2
      exact Nat.eq_of_mul_eq_mul_left hu_pos (hw1.trans hw2.symm)
    exact Prod.ext hu_eq hv_eq
  refine ⟨k, hk_pos, ?_⟩
  have hsub : orb '' (Fle : Set (ℕ × ℕ)) ⊆ loopsAux k := by
    rintro _ ⟨p, hp, rfl⟩; exact (horb_prop p hp).1
  calc (m : ℕ∞) < (Fle.card : ℕ∞) := by exact_mod_cast hFle_gt
    _ = (Fle : Set (ℕ × ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard Fle).symm
    _ = (orb '' (Fle : Set (ℕ × ℕ))).encard := (horb_inj.encard_image).symm
    _ ≤ (loopsAux k).encard := Set.encard_le_encard hsub

end LoopsUnboundedAux
