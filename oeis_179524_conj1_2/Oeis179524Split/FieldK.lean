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

public import Oeis179524Split.EigenDiffModP

/-!
# The Biquadratic CM Field $K = \mathbb{Q}(\sqrt{5}, i)$ and Unified Split-Prime Places

This module builds:
1. The quadratic extension `QuadI R` ($i^2 = -1$) and the biquadratic CM field
   `K := QuadI (Quad5 ℚ)` with integer subring `OK := QuadI (Quad5 ℤ)`, Galois
   conjugations `conjIK` ($i \mapsto -i$) and `conj5K` ($\sqrt{5} \mapsto -\sqrt{5}$),
   and dyadic subring predicate `isHalfOK`.
2. The auxiliary quadratic field `QuadSA` ($s_A^2 = A = (2+\sqrt{5})/4$) used solely for
   the 2-torsion involution $\tau$ on $E_A$ and $E'_{1-A}$ (containing $s_B = i/(2s_A)$
   with $s_B^2 = 4\bar{A} = 2 - \sqrt{5}$).
3. Generic Hensel lifting for $r^2 = d$ in `ZMod (p ^ M)`.
4. A unified `SplitPlace p` interface covering BOTH split-prime cases:
   - Case 1 ($p \equiv 1, 9 \pmod{20}$, $p = x^2 + 5y^2$): $F_1 = \mathbb{F}_p$,
     $R_2 = \mathbb{Z}/p^2\mathbb{Z}$, uniformizer $p$, $\mathfrak{P} \mid (x + y i\sqrt{5})$.
   - Case 2 ($p \equiv 3, 7 \pmod{20}$, $2p = x^2 + 5y^2$): $F_1 = \mathbb{F}_p[i]$,
     $R_2 = (\mathbb{Z}/p^2\mathbb{Z})[i]$, uniformizer $p$, $\mathfrak{P} \mid (x + y i\sqrt{5})$.
   With this uniformizer-$p$ interface, `isPInt`, `toR2`, `toF1`, `isPInt_div_p_iff`, and
   `K_factor_p` are proved ONCE for both conjectures simultaneously.
-/

@[expose] public section

namespace Oeis179524Split

open Finset

/-! ### Part 1: `QuadI` ($i^2 = -1$) and Field Instances for `Quad5 ℚ` and `K = QuadI (Quad5 ℚ)` -/

/-- Elements of $R[i]$ represented as pairs `(re, im)` with $i^2 = -1$. -/
@[ext]
structure QuadI (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

namespace QuadI

section Ring

variable {R : Type*} [CommRing R]

instance : Zero (QuadI R) := ⟨⟨0, 0⟩⟩
instance : One (QuadI R) := ⟨⟨1, 0⟩⟩
instance : Add (QuadI R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (QuadI R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (QuadI R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (QuadI R) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (QuadI R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadI R) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : QuadI R).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadI R).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadI R).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadI R).im = 0 := rfl
@[simp] lemma add_re (a b : QuadI R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : QuadI R) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : QuadI R) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : QuadI R) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : QuadI R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : QuadI R) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : QuadI R) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : QuadI R) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QuadI R).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QuadI R).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : QuadI R).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : QuadI R).im = 0 := rfl

instance : CommRing (QuadI R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadI R).re = OfNat.ofNat n := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : QuadI R).im = 0 := rfl

/-- Canonical embedding $R \to R[i]$. -/
def toQuadI (R : Type*) [CommRing R] : R →+* QuadI R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma toQuadI_re (r : R) : (toQuadI R r).re = r := rfl
@[simp] lemma toQuadI_im (r : R) : (toQuadI R r).im = 0 := rfl

/-- Conjugation $i \mapsto -i$ on $R[i]$. -/
def conj (R : Type*) [CommRing R] : QuadI R →+* QuadI R where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp; ring

@[simp] lemma conj_re (z : QuadI R) : (conj R z).re = z.re := rfl
@[simp] lemma conj_im (z : QuadI R) : (conj R z).im = -z.im := rfl

end Ring

end QuadI

/-- `5` is not a square in `ℚ`: for `a, b : ℚ`, `a^2 - 5*b^2 = 0 → a = 0 ∧ b = 0`. -/
lemma quad5_rat_norm_ne_zero {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - 5 * b ^ 2 ≠ 0 := by
  intro heq
  -- Clear denominators to ℕ via a.num, a.den, b.num, b.den!
  set A : ℕ := (a.num * (b.den : ℤ)).natAbs
  set B : ℕ := (b.num * (a.den : ℤ)).natAbs
  have hAB : A ^ 2 = 5 * B ^ 2 := by
    have hq : (a.num : ℚ) / (a.den : ℚ) = a := Rat.num_div_den a
    have hq2 : (b.num : ℚ) / (b.den : ℚ) = b := Rat.num_div_den b
    have hda : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hdb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hZ : (a.num * (b.den : ℤ)) ^ 2 = 5 * (b.num * (a.den : ℤ)) ^ 2 := by
      have hQ : ((a.num * (b.den : ℤ) : ℤ) : ℚ) ^ 2 = 5 * ((b.num * (a.den : ℤ) : ℤ) : ℚ) ^ 2 := by
        push_cast
        rw [← hq, ← hq2] at heq
        field_simp at heq
        linarith
      exact_mod_cast hQ
    have hnat : ((A : ℤ) ^ 2) = (5 * (B : ℤ) ^ 2) := by
      simp only [A, B, Int.natAbs_sq]; exact hZ
    exact_mod_cast hnat
  have hBne : B ≠ 0 := by
    intro hB0
    have hA0 : A = 0 := by rw [hB0] at hAB; nlinarith
    have ha0 : a = 0 := by
      have : a.num * (b.den : ℤ) = 0 := Int.natAbs_eq_zero.mp hA0
      have hnum : a.num = 0 := (mul_eq_zero.mp this).resolve_right (by exact_mod_cast b.den_nz)
      exact Rat.num_eq_zero.mp hnum
    have hb0 : b = 0 := by
      have : b.num * (a.den : ℤ) = 0 := Int.natAbs_eq_zero.mp hB0
      have hnum : b.num = 0 := (mul_eq_zero.mp this).resolve_right (by exact_mod_cast a.den_nz)
      exact Rat.num_eq_zero.mp hnum
    exact h.elim (fun h1 => h1 ha0) (fun h2 => h2 hb0)
  have h5_inf : ∀ B A : ℕ, A ^ 2 = 5 * B ^ 2 → B = 0 := by
    intro B
    induction B using Nat.strong_induction_on with
    | h B ih =>
      intro A hAB
      by_cases hB0 : B = 0
      · exact hB0
      · have h5A : 5 ∣ A := (by decide : Nat.Prime 5).dvd_of_dvd_pow ⟨B ^ 2, hAB⟩
        obtain ⟨A', rfl⟩ := h5A
        have hB2 : B ^ 2 = 5 * A' ^ 2 := by linarith
        have h5B : 5 ∣ B := (by decide : Nat.Prime 5).dvd_of_dvd_pow ⟨A' ^ 2, hB2⟩
        obtain ⟨B', rfl⟩ := h5B
        have hA2 : A' ^ 2 = 5 * B' ^ 2 := by linarith
        have hB'0 : B' = 0 := ih B' (by omega) A' hA2
        omega
  exact hBne (h5_inf B A hAB)

/-- Field instance on `Quad5 ℚ` = $\mathbb{Q}(\sqrt{5})$. -/
noncomputable instance : Field (Quad5 ℚ) where
  inv z :=
    let n := z.re ^ 2 - 5 * z.im ^ 2
    ⟨z.re / n, -z.im / n⟩
  mul_inv_cancel z hz := by
    have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_cases h1 : z.re = 0
      · right; intro h2; exact hz (Quad5.ext h1 h2)
      · exact Or.inl h1
    have hn : z.re ^ 2 - 5 * z.im ^ 2 ≠ 0 := quad5_rat_norm_ne_zero hne
    apply Quad5.ext
    · simp only [Quad5.mul_re, Quad5.one_re]; field_simp; ring
    · simp only [Quad5.mul_im, Quad5.one_im]; field_simp; ring
  inv_zero := by ext <;> simp
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg Quad5.re h; simp at this⟩
  qsmul := _
  nnqsmul := _

/-- Norm nonvanishing in `QuadI (Quad5 ℚ)`: since $\mathbb{Q}(\sqrt{5})$ is totally real,
`u^2 + v^2 = 0 → u = 0 ∧ v = 0`. -/
lemma quadI_quad5_norm_ne_zero {u v : Quad5 ℚ} (h : u ≠ 0 ∨ v ≠ 0) : u ^ 2 + v ^ 2 ≠ 0 := by
  intro heq
  have hre := congrArg Quad5.re heq
  simp only [sq, Quad5.add_re, Quad5.mul_re, Quad5.zero_re] at hre
  have hre' : u.re ^ 2 + 5 * u.im ^ 2 + v.re ^ 2 + 5 * v.im ^ 2 = 0 := by linear_combination hre
  have h0 : u.re = 0 ∧ u.im = 0 ∧ v.re = 0 ∧ v.im = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg u.re, sq_nonneg u.im, sq_nonneg v.re, sq_nonneg v.im]
  rcases h with hu | hv
  · exact hu (Quad5.ext h0.1 h0.2.1)
  · exact hv (Quad5.ext h0.2.2.1 h0.2.2.2)

/-- The biquadratic CM field $K = \mathbb{Q}(\sqrt{5}, i)$. -/
abbrev K := QuadI (Quad5 ℚ)

/-- The integer subring $R = \mathbb{Z}[\sqrt{5}, i] \subset K$. -/
abbrev OK := QuadI (Quad5 ℤ)

/-- Field instance on $K = \mathbb{Q}(\sqrt{5}, i)$. -/
noncomputable instance : Field K where
  inv z :=
    let n := z.re ^ 2 + z.im ^ 2
    ⟨z.re / n, -z.im / n⟩
  mul_inv_cancel z hz := by
    have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_cases h1 : z.re = 0
      · right; intro h2; exact hz (QuadI.ext h1 h2)
      · exact Or.inl h1
    have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := quadI_quad5_norm_ne_zero hne
    apply QuadI.ext
    · simp only [QuadI.mul_re, QuadI.one_re]; field_simp; ring
    · simp only [QuadI.mul_im, QuadI.one_im]; field_simp; ring
  inv_zero := by ext <;> simp
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg (fun x : K => x.re.re) h; simp at this⟩
  qsmul := _
  nnqsmul := _

/-- Canonical embedding `OK →+* K`. -/
def OK.toK : OK →+* K where
  toFun a := ⟨⟨a.re.re, a.re.im⟩, ⟨a.im.re, a.im.im⟩⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma OK.toK_injective : Function.Injective OK.toK := by
  intro a b h
  have h1 := congrArg (fun x : K => x.re.re) h
  have h2 := congrArg (fun x : K => x.re.im) h
  have h3 := congrArg (fun x : K => x.im.re) h
  have h4 := congrArg (fun x : K => x.im.im) h
  simp only [OK.toK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_inj] at h1 h2 h3 h4
  ext <;> assumption

/-- Canonical embedding `ℚ →+* K`. -/
def ratToK : ℚ →+* K := (QuadI.toQuadI (Quad5 ℚ)).comp (Quad5.toQuad ℚ)

@[simp] lemma ratToK_re_re (q : ℚ) : (ratToK q).re.re = q := rfl
@[simp] lemma ratToK_re_im (q : ℚ) : (ratToK q).re.im = 0 := rfl
@[simp] lemma ratToK_im_re (q : ℚ) : (ratToK q).im.re = 0 := rfl
@[simp] lemma ratToK_im_im (q : ℚ) : (ratToK q).im.im = 0 := rfl

/-- Key constants in `K` and `OK`. -/
def s5OK : OK := ⟨⟨0, 1⟩, 0⟩
def iOK : OK := ⟨0, 1⟩
def is5OK : OK := ⟨0, ⟨0, 1⟩⟩

noncomputable def s5K : K := OK.toK s5OK
noncomputable def iK : K := OK.toK iOK
noncomputable def is5K : K := OK.toK is5OK
def AK : K := ⟨⟨1 / 2, 1 / 4⟩, 0⟩
def AbarK : K := ⟨⟨1 / 2, -1 / 4⟩, 0⟩

lemma s5K_sq : s5K ^ 2 = 5 := by ext <;> simp [s5K, s5OK, OK.toK, sq]
lemma iK_sq : iK ^ 2 = -1 := by ext <;> simp [iK, iOK, OK.toK, sq]
lemma is5K_eq : is5K = iK * s5K := by ext <;> simp [is5K, is5OK, iK, iOK, s5K, s5OK, OK.toK]
lemma is5K_sq : is5K ^ 2 = -5 := by ext <;> simp [is5K, is5OK, OK.toK, sq]
lemma four_AK : 4 * AK = 2 + s5K := by
  ext
  · simp [AK, s5K, s5OK, OK.toK]; norm_num
  · simp [AK, s5K, s5OK, OK.toK]
  · simp [AK, s5K, s5OK, OK.toK]
  · simp [AK, s5K, s5OK, OK.toK]
lemma four_AbarK : 4 * AbarK = 2 - s5K := by
  ext
  · simp [AbarK, s5K, s5OK, OK.toK]; norm_num
  · simp [AbarK, s5K, s5OK, OK.toK]; norm_num
  · simp [AbarK, s5K, s5OK, OK.toK]
  · simp [AbarK, s5K, s5OK, OK.toK]
lemma AbarK_eq : AbarK = 1 - AK := by
  ext
  · simp [AK, AbarK]; norm_num
  · simp [AK, AbarK]; norm_num
  · simp [AK, AbarK]
  · simp [AK, AbarK]
lemma AK_mul_AbarK : AK * AbarK = ratToK (-1 / 16) := by
  ext
  · rw [ratToK_re_re]; simp [AK, AbarK]; norm_num
  · rw [ratToK_re_im]; simp [AK, AbarK]; norm_num
  · rw [ratToK_im_re]; simp [AK, AbarK]
  · rw [ratToK_im_im]; simp [AK, AbarK]

/-- Galois conjugations on `OK` and `K`. -/
def conjIOK : OK →+* OK := QuadI.conj (Quad5 ℤ)
def conjIK : K →+* K := QuadI.conj (Quad5 ℚ)

def conj5OK : OK →+* OK where
  toFun a := ⟨Quad5.conj ℤ a.re, Quad5.conj ℤ a.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

def conj5K : K →+* K where
  toFun a := ⟨Quad5.conj ℚ a.re, Quad5.conj ℚ a.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma conj5K_AK : conj5K AK = AbarK := by
  ext
  · simp [conj5K, AK, AbarK]
  · simp [conj5K, AK, AbarK]; norm_num
  · simp [conj5K, AK, AbarK]
  · simp [conj5K, AK, AbarK]
lemma conj5K_AbarK : conj5K AbarK = AK := by
  ext
  · simp [conj5K, AK, AbarK]
  · simp [conj5K, AK, AbarK]; norm_num
  · simp [conj5K, AK, AbarK]
  · simp [conj5K, AK, AbarK]
lemma conjIK_AK : conjIK AK = AK := by ext <;> simp [conjIK, QuadI.conj, AK]
lemma conjIK_AbarK : conjIK AbarK = AbarK := by ext <;> simp [conjIK, QuadI.conj, AbarK]
lemma conjIK_s5K : conjIK s5K = s5K := by ext <;> simp [conjIK, QuadI.conj, s5K, s5OK, OK.toK]
lemma conjIK_iK : conjIK iK = -iK := by ext <;> simp [conjIK, QuadI.conj, iK, iOK, OK.toK]
lemma conj5K_iK : conj5K iK = iK := by ext <;> simp [conj5K, iK, iOK, OK.toK]
lemma conj5K_s5K : conj5K s5K = -s5K := by ext <;> simp [conj5K, s5K, s5OK, OK.toK]

/-- Integer norm $N_{K/\mathbb{Q}}(a) \in \mathbb{Z}$ for $a \in \mathrm{OK}$. -/
def normOK (a : OK) : ℤ :=
  let q := (a * conjIOK a).re
  q.re ^ 2 - 5 * q.im ^ 2

lemma normOK_eq_prod (a : OK) :
    (normOK a : OK) = a * (conjIOK a * conj5OK a * conj5OK (conjIOK a)) := by
  ext
  · rw [QuadI.intCast_re, Quad5.intCast_re]
    simp [normOK, conjIOK, conj5OK, QuadI.conj, Quad5.conj]; ring
  · rw [QuadI.intCast_re, Quad5.intCast_im]
    simp [conjIOK, conj5OK, QuadI.conj, Quad5.conj]; ring
  · rw [QuadI.intCast_im, Quad5.zero_re]
    simp [conjIOK, conj5OK, QuadI.conj, Quad5.conj]; ring
  · rw [QuadI.intCast_im, Quad5.zero_im]
    simp [conjIOK, conj5OK, QuadI.conj, Quad5.conj]; ring

lemma normOK_eq_zero_iff (a : OK) : normOK a = 0 ↔ a = 0 := by
  constructor
  · intro h0
    have hK : OK.toK (normOK a : OK) = 0 := by rw [h0]; simp
    rw [normOK_eq_prod, map_mul, map_mul, map_mul] at hK
    rcases mul_eq_zero.mp hK with ha | hrest
    · exact OK.toK_injective (ha.trans (map_zero _).symm)
    · rcases mul_eq_zero.mp hrest with h1 | h2
      · rcases mul_eq_zero.mp h1 with hc | h5
        · have h0' : conjIOK a = 0 := OK.toK_injective (hc.trans (map_zero _).symm)
          ext
          · have h := congrArg (fun x : OK => x.re.re) h0'; simpa [conjIOK, QuadI.conj] using h
          · have h := congrArg (fun x : OK => x.re.im) h0'; simpa [conjIOK, QuadI.conj] using h
          · have h := congrArg (fun x : OK => x.im.re) h0'; simpa [conjIOK, QuadI.conj] using h
          · have h := congrArg (fun x : OK => x.im.im) h0'; simpa [conjIOK, QuadI.conj] using h
        · have h0' : conj5OK a = 0 := OK.toK_injective (h5.trans (map_zero _).symm)
          ext
          · have h := congrArg (fun x : OK => x.re.re) h0'; simpa [conj5OK, Quad5.conj] using h
          · have h := congrArg (fun x : OK => x.re.im) h0'; simpa [conj5OK, Quad5.conj] using h
          · have h := congrArg (fun x : OK => x.im.re) h0'; simpa [conj5OK, Quad5.conj] using h
          · have h := congrArg (fun x : OK => x.im.im) h0'; simpa [conj5OK, Quad5.conj] using h
      · have h0' : conj5OK (conjIOK a) = 0 := OK.toK_injective (h2.trans (map_zero _).symm)
        ext
        · have h := congrArg (fun x : OK => x.re.re) h0'; simpa [conj5OK, conjIOK, QuadI.conj, Quad5.conj] using h
        · have h := congrArg (fun x : OK => x.re.im) h0'; simpa [conj5OK, conjIOK, QuadI.conj, Quad5.conj] using h
        · have h := congrArg (fun x : OK => x.im.re) h0'; simpa [conj5OK, conjIOK, QuadI.conj, Quad5.conj] using h
        · have h := congrArg (fun x : OK => x.im.im) h0'; simpa [conj5OK, conjIOK, QuadI.conj, Quad5.conj] using h
  · intro ha; subst ha; simp [normOK]

/-! ### Part 2: Dyadic Subring `isHalfOK` ($R[1/2] \subset K$) -/

/-- Elements of $R[1/2] \subset K$ (only powers of $2$ in the denominator). -/
def isHalfOK (z : K) : Prop :=
  ∃ (k : ℕ) (a : OK), z = OK.toK a / (2 : K) ^ k

lemma two_ne_zero_K : (2 : K) ≠ 0 := by
  intro h; have := congrArg (fun x : K => x.re.re) h; simp at this

lemma isHalfOK_of_OK (a : OK) : isHalfOK (OK.toK a) := ⟨0, a, by simp⟩
lemma isHalfOK_zero : isHalfOK 0 := by simpa using isHalfOK_of_OK 0
lemma isHalfOK_one : isHalfOK 1 := by simpa using isHalfOK_of_OK 1
lemma isHalfOK_natCast (n : ℕ) : isHalfOK (n : K) := by simpa using isHalfOK_of_OK (n : OK)
lemma isHalfOK_intCast (n : ℤ) : isHalfOK (n : K) := by simpa using isHalfOK_of_OK (n : OK)

lemma isHalfOK_neg {z : K} (hz : isHalfOK z) : isHalfOK (-z) := by
  rcases hz with ⟨k, a, rfl⟩
  exact ⟨k, -a, by simp [neg_div]⟩

lemma isHalfOK_add {z1 z2 : K} (h1 : isHalfOK z1) (h2 : isHalfOK z2) : isHalfOK (z1 + z2) := by
  rcases h1 with ⟨k1, a1, rfl⟩
  rcases h2 with ⟨k2, a2, rfl⟩
  refine ⟨k1 + k2, a1 * (2 : OK) ^ k2 + a2 * (2 : OK) ^ k1, ?_⟩
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_K
  have h2k : ∀ k : ℕ, OK.toK ((2 : OK) ^ k) = (2 : K) ^ k := fun k => by rw [map_pow, map_ofNat]
  simp only [map_add, map_mul, h2k, pow_add]
  field_simp [h2ne]

lemma isHalfOK_sub {z1 z2 : K} (h1 : isHalfOK z1) (h2 : isHalfOK z2) : isHalfOK (z1 - z2) := by
  rw [sub_eq_add_neg]; exact isHalfOK_add h1 (isHalfOK_neg h2)

lemma isHalfOK_mul {z1 z2 : K} (h1 : isHalfOK z1) (h2 : isHalfOK z2) : isHalfOK (z1 * z2) := by
  rcases h1 with ⟨k1, a1, rfl⟩
  rcases h2 with ⟨k2, a2, rfl⟩
  refine ⟨k1 + k2, a1 * a2, ?_⟩
  simp only [map_mul, pow_add]; ring

lemma isHalfOK_pow {z : K} (hz : isHalfOK z) (n : ℕ) : isHalfOK (z ^ n) := by
  induction n with
  | zero => simpa using isHalfOK_one
  | succ n ih => rw [pow_succ]; exact isHalfOK_mul ih hz

lemma isHalfOK_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, isHalfOK (f i)) : isHalfOK (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHalfOK_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHalfOK_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isHalfOK_div_two {z : K} (hz : isHalfOK z) : isHalfOK (z / 2) := by
  rcases hz with ⟨k, a, rfl⟩
  refine ⟨k + 1, a, ?_⟩
  rw [pow_succ, div_div]

lemma isHalfOK_AK : isHalfOK AK := by
  refine ⟨2, ⟨⟨2, 1⟩, 0⟩, ?_⟩
  rw [eq_div_iff (pow_ne_zero 2 two_ne_zero_K)]
  rw [show AK * (2 : K) ^ 2 = 4 * AK by ring]
  ext
  · simp [AK, OK.toK]; norm_num
  · simp [AK, OK.toK]
  · simp [AK, OK.toK]
  · simp [AK, OK.toK]

lemma isHalfOK_AbarK : isHalfOK AbarK := by
  rw [AbarK_eq]; exact isHalfOK_sub isHalfOK_one isHalfOK_AK

lemma isHalfOK_s5K : isHalfOK s5K := isHalfOK_of_OK s5OK
lemma isHalfOK_iK : isHalfOK iK := isHalfOK_of_OK iOK
lemma isHalfOK_is5K : isHalfOK is5K := isHalfOK_of_OK is5OK

/-! ### Part 3: Auxiliary Field `QuadSA = K[s_A]` ($s_A^2 = A$) for the Involution $\tau$ -/

/-- `AK` is not a square in `K`. -/
lemma AK_not_square_K (z : K) : z ^ 2 ≠ AK := by
  intro hz
  have him : 2 * z.re * z.im = 0 := by
    have h := congrArg QuadI.im hz
    simp only [sq, QuadI.mul_im, AK] at h
    linear_combination h
  have h2ne : (2 : Quad5 ℚ) ≠ 0 := by intro h; have := congrArg Quad5.re h; simp at this
  have h0 : z.re = 0 ∨ z.im = 0 := by
    have := mul_eq_zero.mp him
    rcases this with h1 | h2
    · exact Or.inl ((mul_eq_zero.mp h1).resolve_left h2ne)
    · exact Or.inr h2
  have hre := congrArg QuadI.re hz
  simp only [sq, QuadI.mul_re, AK] at hre
  -- Norm from Q(√5) to Q: (u.re^2 - 5*u.im^2)^2 = (1/2)^2 - 5*(1/4)^2 = -1/16 < 0!
  have hneg : ∀ w : Quad5 ℚ, w * w ≠ ⟨1 / 2, 1 / 4⟩ ∧ -(w * w) ≠ ⟨1 / 2, 1 / 4⟩ := by
    intro w
    constructor <;> intro hw
    · have h1 := congrArg Quad5.re hw; have h2 := congrArg Quad5.im hw
      simp only [Quad5.mul_re, Quad5.mul_im] at h1 h2
      have hnsq : (w.re ^ 2 - 5 * w.im ^ 2) ^ 2 = (1 / 2 : ℚ) ^ 2 - 5 * (1 / 4 : ℚ) ^ 2 := by
        rw [← h1, ← h2]; ring
      nlinarith
    · have h1 := congrArg Quad5.re hw; have h2 := congrArg Quad5.im hw
      simp only [Quad5.neg_re, Quad5.neg_im, Quad5.mul_re, Quad5.mul_im] at h1 h2
      have hnsq : (w.re ^ 2 - 5 * w.im ^ 2) ^ 2 = (1 / 2 : ℚ) ^ 2 - 5 * (1 / 4 : ℚ) ^ 2 := by
        have h1' : w.re ^ 2 + 5 * w.im ^ 2 = -(1 / 2 : ℚ) := by linarith
        have h2' : 2 * w.re * w.im = -(1 / 4 : ℚ) := by linarith
        linear_combination (w.re ^ 2 + 5 * w.im ^ 2 - 1 / 2) * h1' - 5 * (2 * w.re * w.im - 1 / 4) * h2'
      nlinarith
  rcases h0 with hre0 | him0
  · rw [hre0, mul_zero, zero_sub] at hre
    exact (hneg z.im).2 hre
  · rw [him0, mul_zero, sub_zero] at hre
    exact (hneg z.re).1 hre

/-- Auxiliary quadratic field $K_{sA} = K[s_A]$ with $s_A^2 = A = (2+\sqrt{5})/4$. -/
@[ext]
structure QuadSA where
  re : K
  im : K
  deriving DecidableEq

namespace QuadSA

instance : Zero QuadSA := ⟨⟨0, 0⟩⟩
instance : One QuadSA := ⟨⟨1, 0⟩⟩
instance : Add QuadSA := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg QuadSA := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub QuadSA := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul QuadSA :=
  ⟨fun a b => ⟨a.re * b.re + AK * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast QuadSA := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast QuadSA := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : QuadSA).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadSA).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadSA).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadSA).im = 0 := rfl
@[simp] lemma add_re (a b : QuadSA) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : QuadSA) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : QuadSA) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : QuadSA) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : QuadSA) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : QuadSA) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : QuadSA) : (a * b).re = a.re * b.re + AK * a.im * b.im := rfl
@[simp] lemma mul_im (a b : QuadSA) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QuadSA).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QuadSA).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : QuadSA).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : QuadSA).im = 0 := rfl

instance : CommRing QuadSA where
  add_assoc a b c := by apply QuadSA.ext <;> simp [add_assoc]
  zero_add a := by apply QuadSA.ext <;> simp
  add_zero a := by apply QuadSA.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply QuadSA.ext <;> simp
  add_comm a b := by apply QuadSA.ext <;> simp [add_comm]
  left_distrib a b c := by apply QuadSA.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadSA.ext <;> simp <;> ring
  zero_mul a := by apply QuadSA.ext <;> simp
  mul_zero a := by apply QuadSA.ext <;> simp
  mul_assoc a b c := by apply QuadSA.ext <;> simp <;> ring
  one_mul a := by apply QuadSA.ext <;> simp
  mul_one a := by apply QuadSA.ext <;> simp
  mul_comm a b := by apply QuadSA.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply QuadSA.ext <;> simp [sub_eq_add_neg]
  natCast_zero := by apply QuadSA.ext <;> simp
  natCast_succ n := by apply QuadSA.ext <;> simp
  intCast_ofNat n := by apply QuadSA.ext <;> simp
  intCast_negSucc n := by apply QuadSA.ext <;> simp [Int.negSucc_eq]

noncomputable instance : Field QuadSA where
  inv z :=
    let n := z.re ^ 2 - AK * z.im ^ 2
    ⟨z.re / n, -z.im / n⟩
  mul_inv_cancel z hz := by
    have hn : z.re ^ 2 - AK * z.im ^ 2 ≠ 0 := by
      intro h0
      by_cases him : z.im = 0
      · rw [him] at h0; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at h0
        have hre : z.re = 0 := sq_eq_zero_iff.mp h0
        exact hz (QuadSA.ext hre him)
      · have hsq : (z.re / z.im) ^ 2 = AK := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]; linear_combination h0
        exact AK_not_square_K (z.re / z.im) hsq
    apply QuadSA.ext
    · simp only [mul_re, one_re]; field_simp; ring
    · simp only [mul_im, one_im]; field_simp; ring
  inv_zero := by apply QuadSA.ext <;> simp
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadSA.re h; simp at this⟩
  qsmul := _
  nnqsmul := _

def ofK : K →+* QuadSA where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := by apply QuadSA.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply QuadSA.ext <;> simp

lemma ofK_injective : Function.Injective ofK := fun _ _ h => congrArg QuadSA.re h

def sA : QuadSA := ⟨0, 1⟩
lemma sA_sq : sA ^ 2 = ofK AK := by apply QuadSA.ext <;> simp [sA, ofK, sq]
lemma sA_ne_zero : sA ≠ 0 := by intro h; have := congrArg QuadSA.im h; simp [sA] at this

/-- $s_B = i / (2 s_A) \in K_{sA}$ satisfies $s_B^2 = 4 \bar{A} = 2 - \sqrt{5}$. -/
noncomputable def sB : QuadSA := ofK iK / (2 * sA)

lemma sB_sq : sB ^ 2 = ofK (4 * AbarK) := by
  have h2ne : (2 : QuadSA) ≠ 0 := by
    intro h; have := congrArg QuadSA.re h; exact two_ne_zero_K this
  have hAK_ne : ofK AK ≠ 0 := by
    intro h; have := congrArg (fun x : K => x.re.re) (ofK_injective (h.trans (map_zero _).symm))
    simp [AK] at this
  have hprod : ofK (4 * AK) * ofK (4 * AbarK) = -1 := by
    rw [← map_mul]
    have : (4 * AK) * (4 * AbarK) = -1 := by
      ext
      · simp [AK, AbarK]; norm_num
      · simp [AK, AbarK]; norm_num
      · simp [AK, AbarK]
      · simp [AK, AbarK]
    rw [this, map_neg, map_one]
  have hi2 : ofK iK ^ 2 = -1 := by rw [← map_pow, iK_sq, map_neg, map_one]
  unfold sB
  rw [div_pow, mul_pow, sA_sq, hi2]
  have h4A : (2 : QuadSA) ^ 2 * ofK AK = ofK (4 * AK) := by
    rw [map_mul, map_ofNat]; norm_num
  rw [h4A, div_eq_iff (by rw [← h4A]; exact mul_ne_zero (pow_ne_zero 2 h2ne) hAK_ne)]
  linear_combination -hprod

lemma sB_ne_zero : sB ≠ 0 := by
  intro h0
  have hsq := sB_sq
  rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hsq
  have := congrArg (fun x : K => x.re.re) (ofK_injective (hsq.symm.trans (map_zero _).symm))
  simp [AbarK] at this

end QuadSA

/-! ### Part 4: Generic Hensel Lifting in `ZMod (p ^ M)` -/

/-- Generic Hensel lifting for $r^2 = d$ in `ZMod (p ^ M)` for any odd prime $p$ and $M \ge 1$. -/
theorem hensel_lift_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (r1 : ZMod p) (hr1 : r1 ^ 2 = (d : ZMod p)) (hr1_ne : r1 ≠ 0) :
    ∀ (M : ℕ) (hM : 1 ≤ M), ∃ r : ZMod (p ^ M),
      r ^ 2 = (d : ZMod (p ^ M)) ∧
      ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) r = r1 := by
  have hp : p.Prime := Fact.out
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
    cases M with
    | zero =>
      refine ⟨(r1.val : ZMod (p ^ 1)), ?_, ?_⟩
      · have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
        have hinj : Function.Injective (ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p)) := by
          intro a b hab
          have h1' : (a.val : ZMod p) = (b.val : ZMod p) := by
            rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, map_natCast, map_natCast] at hab
            exact hab
          have hmod : a.val % p = b.val % p := (ZMod.natCast_eq_natCast_iff' a.val b.val p).mp h1'
          have ha : a.val < p := by simpa [pow_one] using a.val_lt
          have hb : b.val < p := by simpa [pow_one] using b.val_lt
          rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
          exact ZMod.val_injective (p ^ 1) hmod
        apply hinj
        simp only [map_pow, map_natCast, map_intCast, ZMod.natCast_zmod_val, hr1]
      · rw [map_natCast, ZMod.natCast_zmod_val]
    | succ M =>
      set k := M + 1
      obtain ⟨rk, hrk_sq, hrk_mod⟩ := ih (by omega)
      -- Lift rk to ZMod (p^(k+1)) via its natural representative!
      set lift : ZMod (p ^ (k + 1)) := (rk.val : ZMod (p ^ (k + 1)))
      have hdvd_k : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (by omega)
      have hdvd_1 : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
      have hlift_k : ZMod.castHom hdvd_k (ZMod (p ^ k)) lift = rk := by
        dsimp only [lift]; rw [map_natCast, ZMod.natCast_zmod_val]
      have hlift_1 : ZMod.castHom hdvd_1 (ZMod p) lift = r1 := by
        have h1 : (rk.val : ZMod p) = r1 := by
          have := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) (ZMod.natCast_zmod_val rk)
          rw [map_natCast, hrk_mod] at this
          exact this
        dsimp only [lift]
        rw [map_natCast, h1]
      -- Show 2 * lift is a unit in ZMod (p^(k+1))!
      have h2r1_ne : (2 : ZMod p) * r1 ≠ 0 := by
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
        exact mul_ne_zero h2ne hr1_ne
      have hu2r : IsUnit ((2 : ZMod (p ^ (k + 1))) * lift) := by
        have hval_ne : ((2 * lift).val : ZMod p) ≠ 0 := by
          have : ZMod.castHom hdvd_1 (ZMod p) (2 * lift) = (2 : ZMod p) * r1 := by
            rw [map_mul, map_ofNat, hlift_1]
          rw [← ZMod.natCast_zmod_val (2 * lift), map_natCast] at this
          rwa [this]
        have hcop : Nat.Coprime (2 * lift).val (p ^ (k + 1)) := by
          refine (Nat.coprime_pow_right_iff (by omega : 0 < k + 1) (2 * lift).val p).mpr ?_
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hdvd
          exact hval_ne ((ZMod.natCast_eq_zero_iff _ p).mpr hdvd)
        have hu := (ZMod.isUnit_iff_coprime (2 * lift).val (p ^ (k + 1))).mpr hcop
        rwa [ZMod.natCast_zmod_val] at hu
      -- Newton step: r' = lift - (lift^2 - d) * (2 * lift)⁻¹!
      set err : ZMod (p ^ (k + 1)) := lift ^ 2 - (d : ZMod (p ^ (k + 1)))
      have herr_k : ZMod.castHom hdvd_k (ZMod (p ^ k)) err = 0 := by
        simp only [err, map_sub, map_pow, map_intCast, hlift_k, hrk_sq, sub_self]
      have herr_dvd : ∃ c : ZMod (p ^ (k + 1)), err = ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * c := by
        have hval : (err.val : ZMod (p ^ k)) = 0 := by
          have h1 := congrArg (ZMod.castHom hdvd_k (ZMod (p ^ k))) (ZMod.natCast_zmod_val err)
          rw [map_natCast, herr_k] at h1; exact h1
        obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff err.val (p ^ k)).mp hval
        refine ⟨(c : ZMod (p ^ (k + 1))), ?_⟩
        have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) hc
        rw [ZMod.natCast_zmod_val, Nat.cast_mul] at hcast
        exact hcast
      obtain ⟨c, hc⟩ := herr_dvd
      have herr_sq : err ^ 2 = 0 := by
        rw [hc, mul_pow]
        have hp_zero : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) ^ 2 = 0 := by
          rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
          exact pow_dvd_pow p (by omega)
        rw [hp_zero, zero_mul]
      set r' : ZMod (p ^ (k + 1)) := lift - err * ((2 : ZMod (p ^ (k + 1))) * lift)⁻¹
      have hinv := ZMod.mul_inv_of_unit _ hu2r
      refine ⟨r', ?_, ?_⟩
      · simp only [r']
        have h1 : (lift - err * ((2 : ZMod (p ^ (k + 1))) * lift)⁻¹) ^ 2 - (d : ZMod (p ^ (k + 1))) =
            err * (1 - ((2 : ZMod (p ^ (k + 1))) * lift) * ((2 : ZMod (p ^ (k + 1))) * lift)⁻¹) +
            err ^ 2 * (((2 : ZMod (p ^ (k + 1))) * lift)⁻¹) ^ 2 := by
          simp only [err]; ring
        rw [hinv, sub_self, mul_zero, herr_sq, zero_mul, add_zero] at h1
        exact sub_eq_zero.mp h1
      · have herr_1 : ZMod.castHom hdvd_1 (ZMod p) err = 0 := by
          simp only [err, map_sub, map_pow, map_intCast, hlift_1, hr1, sub_self]
        simp only [r', map_sub, map_mul, hlift_1, herr_1, zero_mul, sub_zero]

/-! ### Part 5: Unified `SplitPlace p` Interface (Covers Both Conjecture 1 & Conjecture 2!) -/

/-- A split prime place $\mathfrak{P} \mid p$ of $K = \mathbb{Q}(\sqrt{5}, i)$ with
uniformizer $p$, residue field $F_1$, and mod-$p^2$ quotient $R_2$. -/
structure SplitPlace (p : ℕ) [Fact p.Prime] where
  F1 : Type
  [instField : Field F1]
  R2 : Type
  [instRing2 : CommRing R2]
  ev1 : OK →+* F1
  ev2 : OK →+* R2
  proj : R2 →+* F1
  proj_ev2 : ∀ a : OK, proj (ev2 a) = ev1 a
  proj_eq_zero_iff : ∀ r : R2, proj r = 0 ↔ ∃ c : R2, r = (p : R2) * c
  isUnit_of_proj_ne_zero : ∀ r : R2, proj r ≠ 0 → IsUnit r
  p_sq_zero : (p : R2) ^ 2 = 0
  p_mul_cancel : ∀ r : R2, (p : R2) * r = 0 → proj r = 0
  u0 : OK
  ev1_u0_ne : ev1 u0 ≠ 0
  dvd_mul_u0 : ∀ a : OK, ev1 a = 0 → ∃ b : OK, u0 * a = (p : OK) * b
  evM_bound : ∀ a : OK, a ≠ 0 → ∃ M : ℕ, ∀ (e : ℕ) (b u : OK),
    ev1 u ≠ 0 → u * a = (p : OK) ^ e * b → e ≤ M

attribute [instance] SplitPlace.instField SplitPlace.instRing2

section SplitPlaceAPI

variable {p : ℕ} [Fact p.Prime] (P : SplitPlace p)

/-- $\mathfrak{P}$-integrality in $K$: $z = a / b$ with $a, b \in \mathrm{OK}$ and $\mathrm{ev}_1(b) \neq 0$. -/
def isPInt (z : K) : Prop :=
  ∃ a b : OK, P.ev1 b ≠ 0 ∧ z = OK.toK a / OK.toK b

lemma OK_toK_ne_zero_of_ev1_ne {b : OK} (hb : P.ev1 b ≠ 0) : OK.toK b ≠ 0 := by
  intro h0
  have hb0 : b = 0 := OK.toK_injective (h0.trans (map_zero _).symm)
  rw [hb0, map_zero] at hb
  exact hb rfl

lemma isPInt_of_OK (a : OK) : isPInt P (OK.toK a) :=
  ⟨a, 1, by simp, by simp⟩

lemma isPInt_zero : isPInt P 0 := by simpa using isPInt_of_OK P 0
lemma isPInt_one : isPInt P 1 := by simpa using isPInt_of_OK P 1
lemma isPInt_natCast (n : ℕ) : isPInt P (n : K) := by simpa using isPInt_of_OK P (n : OK)
lemma isPInt_intCast (n : ℤ) : isPInt P (n : K) := by simpa using isPInt_of_OK P (n : OK)

lemma isPInt_neg {z : K} (hz : isPInt P z) : isPInt P (-z) := by
  rcases hz with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by simp [neg_div]⟩

lemma isPInt_add {z1 z2 : K} (h1 : isPInt P z1) (h2 : isPInt P z2) : isPInt P (z1 + z2) := by
  rcases h1 with ⟨a1, b1, hb1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, rfl⟩
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, by rw [map_mul]; exact mul_ne_zero hb1 hb2, ?_⟩
  have h1ne := OK_toK_ne_zero_of_ev1_ne P hb1
  have h2ne := OK_toK_ne_zero_of_ev1_ne P hb2
  simp only [map_add, map_mul]
  field_simp [h1ne, h2ne]

lemma isPInt_sub {z1 z2 : K} (h1 : isPInt P z1) (h2 : isPInt P z2) : isPInt P (z1 - z2) := by
  rw [sub_eq_add_neg]; exact isPInt_add P h1 (isPInt_neg P h2)

lemma isPInt_mul {z1 z2 : K} (h1 : isPInt P z1) (h2 : isPInt P z2) : isPInt P (z1 * z2) := by
  rcases h1 with ⟨a1, b1, hb1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, by rw [map_mul]; exact mul_ne_zero hb1 hb2, ?_⟩
  simp only [map_mul]; ring

lemma isPInt_pow {z : K} (hz : isPInt P z) (n : ℕ) : isPInt P (z ^ n) := by
  induction n with
  | zero => simpa using isPInt_one P
  | succ n ih => rw [pow_succ]; exact isPInt_mul P ih hz

lemma isPInt_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, isPInt P (f i)) : isPInt P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add P (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isPInt_of_isHalfOK (hp2 : p ≠ 2) {z : K} (hz : isHalfOK z) : isPInt P z := by
  have hp : p.Prime := Fact.out
  rcases hz with ⟨k, a, rfl⟩
  refine ⟨a, (2 : OK) ^ k, ?_, ?_⟩
  · rw [map_pow, map_ofNat]
    apply pow_ne_zero
    intro h0
    have hpF1 : (p : P.F1) = 0 := by
      have := (P.proj_eq_zero_iff (p : P.R2)).mpr ⟨1, by ring⟩
      simpa using this
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mpr (by
        intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
    obtain ⟨s, t, hst⟩ := hcop
    have h1 := congrArg (Int.cast : ℤ → P.F1) hst
    push_cast at h1
    rw [h0, hpF1, mul_zero, mul_zero, add_zero] at h1
    exact one_ne_zero h1.symm
  · rw [map_pow, map_ofNat]

/-- Canonical evaluation `toR2 : {z // isPInt P z} → P.R2` (well-defined mod $p^2$!). -/
noncomputable def toR2 (z : K) (hz : isPInt P z) : P.R2 :=
  let a := hz.choose
  let b := hz.choose_spec.choose
  let hb := hz.choose_spec.choose_spec.1
  let hu : IsUnit (P.ev2 b) := P.isUnit_of_proj_ne_zero (P.ev2 b) (by rwa [P.proj_ev2])
  P.ev2 a * ((hu.unit⁻¹ : P.R2ˣ) : P.R2)

/-- `toR2` is independent of the choice of fraction $a / b$. -/
lemma toR2_eq_of_eq {z : K} (hz : isPInt P z) {a b : OK} (hb : P.ev1 b ≠ 0)
    (heq : z = OK.toK a / OK.toK b) :
    toR2 P z hz * P.ev2 b = P.ev2 a := by
  set a0 := hz.choose
  set b0 := hz.choose_spec.choose
  have hb0 : P.ev1 b0 ≠ 0 := hz.choose_spec.choose_spec.1
  have hz0 : z = OK.toK a0 / OK.toK b0 := hz.choose_spec.choose_spec.2
  have hcross_K : OK.toK a0 * OK.toK b = OK.toK a * OK.toK b0 := by
    have h1 := hz0.symm.trans heq
    rw [div_eq_div_iff (OK_toK_ne_zero_of_ev1_ne P hb0) (OK_toK_ne_zero_of_ev1_ne P hb)] at h1
    exact h1
  have hcross : a0 * b = a * b0 := OK.toK_injective (by simpa [map_mul] using hcross_K)
  have hcross2 := congrArg P.ev2 hcross
  simp only [map_mul] at hcross2
  set hu0 : IsUnit (P.ev2 b0) := P.isUnit_of_proj_ne_zero (P.ev2 b0) (by rwa [P.proj_ev2])
  apply hu0.mul_right_cancel
  calc toR2 P z hz * P.ev2 b * P.ev2 b0
      = P.ev2 a0 * (((hu0.unit⁻¹ : P.R2ˣ) : P.R2) * P.ev2 b0) * P.ev2 b := by unfold toR2; ring
    _ = P.ev2 a0 * 1 * P.ev2 b := by
        have : ((hu0.unit⁻¹ : P.R2ˣ) : P.R2) * P.ev2 b0 = 1 := by
          change ((hu0.unit⁻¹ * hu0.unit : P.R2ˣ) : P.R2) = 1; simp
        rw [this]
    _ = P.ev2 a0 * P.ev2 b := by ring
    _ = P.ev2 a * P.ev2 b0 := hcross2

lemma toR2_of_OK (a : OK) (h : isPInt P (OK.toK a)) : toR2 P (OK.toK a) h = P.ev2 a := by
  have := toR2_eq_of_eq P h (a := a) (b := 1) (by simp) (by simp)
  simpa using this

lemma toR2_zero (h : isPInt P 0) : toR2 P 0 h = 0 := by
  simpa using toR2_of_OK P 0 h

lemma toR2_one (h : isPInt P 1) : toR2 P 1 h = 1 := by
  simpa using toR2_of_OK P 1 h

lemma toR2_natCast (n : ℕ) (h : isPInt P (n : K)) : toR2 P (n : K) h = (n : P.R2) := by
  simpa using toR2_of_OK P (n : OK) h

lemma toR2_intCast (n : ℤ) (h : isPInt P (n : K)) : toR2 P (n : K) h = (n : P.R2) := by
  simpa using toR2_of_OK P (n : OK) h

lemma toR2_proof_irrel {z1 z2 : K} (heq : z1 = z2) (h1 : isPInt P z1) (h2 : isPInt P z2) :
    toR2 P z1 h1 = toR2 P z2 h2 := by
  subst heq; rfl

lemma toR2_add {z1 z2 : K} (h1 : isPInt P z1) (h2 : isPInt P z2) (h12 : isPInt P (z1 + z2)) :
    toR2 P (z1 + z2) h12 = toR2 P z1 h1 + toR2 P z2 h2 := by
  rcases h1 with ⟨a1, b1, hb1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, rfl⟩
  have hu1 : IsUnit (P.ev2 b1) := P.isUnit_of_proj_ne_zero _ (by rwa [P.proj_ev2])
  have hu2 : IsUnit (P.ev2 b2) := P.isUnit_of_proj_ne_zero _ (by rwa [P.proj_ev2])
  apply (hu1.mul hu2).mul_right_cancel
  have he1 := toR2_eq_of_eq P ⟨a1, b1, hb1, rfl⟩ hb1 rfl
  have he2 := toR2_eq_of_eq P ⟨a2, b2, hb2, rfl⟩ hb2 rfl
  have he12 := toR2_eq_of_eq P h12 (a := a1 * b2 + a2 * b1) (b := b1 * b2)
    (by rw [map_mul]; exact mul_ne_zero hb1 hb2) (by
      have h1ne := OK_toK_ne_zero_of_ev1_ne P hb1
      have h2ne := OK_toK_ne_zero_of_ev1_ne P hb2
      simp only [map_add, map_mul]; field_simp [h1ne, h2ne])
  rw [map_mul, map_add, map_mul, map_mul] at he12
  rw [he12, add_mul]
  calc P.ev2 a1 * P.ev2 b2 + P.ev2 a2 * P.ev2 b1
      = (toR2 P _ ⟨a1, b1, hb1, rfl⟩ * P.ev2 b1) * P.ev2 b2 +
        (toR2 P _ ⟨a2, b2, hb2, rfl⟩ * P.ev2 b2) * P.ev2 b1 := by rw [he1, he2]
    _ = _ := by ring

lemma toR2_neg {z : K} (h : isPInt P z) (hn : isPInt P (-z)) :
    toR2 P (-z) hn = -toR2 P z h := by
  have h0 := toR2_add P h hn (by rw [add_neg_cancel]; exact isPInt_zero P)
  rw [toR2_proof_irrel P (add_neg_cancel z) _ (isPInt_zero P), toR2_zero P] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

lemma toR2_sub {z1 z2 : K} (h1 : isPInt P z1) (h2 : isPInt P z2) (h12 : isPInt P (z1 - z2)) :
    toR2 P (z1 - z2) h12 = toR2 P z1 h1 - toR2 P z2 h2 := by
  have h12' : isPInt P (z1 + -z2) := by rwa [← sub_eq_add_neg]
  rw [toR2_proof_irrel P (sub_eq_add_neg z1 z2) h12 h12',
    toR2_add P h1 (isPInt_neg P h2) h12', toR2_neg P h2, sub_eq_add_neg]

lemma toR2_mul {z1 z2 : K} (h1 : isPInt P z1) (h2 : isPInt P z2) (h12 : isPInt P (z1 * z2)) :
    toR2 P (z1 * z2) h12 = toR2 P z1 h1 * toR2 P z2 h2 := by
  rcases h1 with ⟨a1, b1, hb1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, rfl⟩
  have hu1 : IsUnit (P.ev2 b1) := P.isUnit_of_proj_ne_zero _ (by rwa [P.proj_ev2])
  have hu2 : IsUnit (P.ev2 b2) := P.isUnit_of_proj_ne_zero _ (by rwa [P.proj_ev2])
  apply (hu1.mul hu2).mul_right_cancel
  have he1 := toR2_eq_of_eq P ⟨a1, b1, hb1, rfl⟩ hb1 rfl
  have he2 := toR2_eq_of_eq P ⟨a2, b2, hb2, rfl⟩ hb2 rfl
  have he12 := toR2_eq_of_eq P h12 (a := a1 * a2) (b := b1 * b2)
    (by rw [map_mul]; exact mul_ne_zero hb1 hb2) (by simp only [map_mul]; ring)
  rw [map_mul, map_mul] at he12
  rw [he12]
  calc P.ev2 a1 * P.ev2 a2
      = (toR2 P _ ⟨a1, b1, hb1, rfl⟩ * P.ev2 b1) * (toR2 P _ ⟨a2, b2, hb2, rfl⟩ * P.ev2 b2) := by rw [he1, he2]
    _ = _ := by ring

lemma toR2_pow {z : K} (h : isPInt P z) (n : ℕ) (hn : isPInt P (z ^ n)) :
    toR2 P (z ^ n) hn = (toR2 P z h) ^ n := by
  induction n with
  | zero => rw [toR2_proof_irrel P (pow_zero z) hn (isPInt_one P), toR2_one P, pow_zero]
  | succ n ih =>
    have hpow := isPInt_pow P h n
    rw [toR2_proof_irrel P (pow_succ z n) hn (isPInt_mul P hpow h),
      toR2_mul P hpow h, ih hpow, pow_succ]

lemma toR2_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, isPInt P (f i)) (hs : isPInt P (∑ i ∈ s, f i)) :
    toR2 P (∑ i ∈ s, f i) hs = ∑ i ∈ s, toR2 P (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [toR2_proof_irrel P (Finset.sum_empty) hs (isPInt_zero P), toR2_zero P, Finset.sum_empty]
  | insert a s ha ih =>
    have hs_s := isPInt_sum P s f (fun i _ => hf i)
    rw [toR2_proof_irrel P (Finset.sum_insert ha) hs (isPInt_add P (hf a) hs_s),
      toR2_add P (hf a) hs_s, ih hs_s, Finset.sum_insert ha]

/-- Residue-field evaluation `toF1 z hz := P.proj (toR2 P z hz)`. -/
noncomputable def toF1 (z : K) (hz : isPInt P z) : P.F1 := P.proj (toR2 P z hz)

lemma isPInt_inv_of_toF1_ne_zero {z : K} (hz : isPInt P z) (hne : toF1 P z hz ≠ 0) :
    isPInt P z⁻¹ := by
  rcases hz with ⟨a, b, hb, rfl⟩
  have heq := toR2_eq_of_eq P ⟨a, b, hb, rfl⟩ hb rfl
  have ha_ne : P.ev1 a ≠ 0 := by
    have h1 := congrArg P.proj heq
    rw [map_mul, P.proj_ev2, P.proj_ev2] at h1
    rw [← h1]
    exact mul_ne_zero hne hb
  exact ⟨b, a, ha_ne, by simp [inv_div]⟩

/-- Uniformizer-$p$ divisibility criterion:
`toF1 P z hz = 0 ↔ isPInt P (z / (p : K))`. -/
theorem isPInt_div_p_iff {z : K} (hz : isPInt P z) :
    toF1 P z hz = 0 ↔ isPInt P (z / (p : K)) := by
  have hp : p.Prime := Fact.out
  have hpK : (p : K) ≠ 0 := by
    intro h0
    have := congrArg (fun x : K => x.re.re) h0
    simp only [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re, Nat.cast_eq_zero] at this
    exact hp.ne_zero this
  constructor
  · intro h0
    rcases hz with ⟨a, b, hb, rfl⟩
    have heq := toR2_eq_of_eq P ⟨a, b, hb, rfl⟩ hb rfl
    have ha0 : P.ev1 a = 0 := by
      have h1 := congrArg P.proj heq
      rw [map_mul, P.proj_ev2, P.proj_ev2] at h1
      have : toF1 P (OK.toK a / OK.toK b) ⟨a, b, hb, rfl⟩ = 0 := h0
      unfold toF1 at this
      rw [this, zero_mul] at h1
      exact h1.symm
    obtain ⟨c, hc⟩ := P.dvd_mul_u0 a ha0
    refine ⟨c, P.u0 * b, by rw [map_mul]; exact mul_ne_zero P.ev1_u0_ne hb, ?_⟩
    have hu0_ne := OK_toK_ne_zero_of_ev1_ne P P.ev1_u0_ne
    have hb_ne := OK_toK_ne_zero_of_ev1_ne P hb
    have hcK := congrArg OK.toK hc
    simp only [map_mul, map_natCast] at hcK
    rw [div_div, map_mul, div_eq_div_iff (mul_ne_zero hb_ne hpK) (mul_ne_zero hu0_ne hb_ne)]
    linear_combination OK.toK b * hcK
  · intro hdiv
    have hmul : z = (p : K) * (z / (p : K)) := by field_simp [hpK]
    have h1 := toR2_mul P (isPInt_natCast P p) hdiv (by rwa [← hmul])
    unfold toF1
    rw [toR2_proof_irrel P hmul hz (by rwa [← hmul]), h1, toR2_natCast P p, map_mul]
    have hpF : P.proj (p : P.R2) = 0 := (P.proj_eq_zero_iff (p : P.R2)).mpr ⟨1, by ring⟩
    rw [hpF, zero_mul]

/-- Factoring any nonzero $z \in K$ as $z = p^e \cdot u$ with $e \in \mathbb{Z}$,
$u$ $\mathfrak{P}$-integral, and $\mathrm{toF1}(u) \neq 0$! -/
theorem K_factor_p (z : K) (hz : z ≠ 0) :
    ∃ (e : ℤ) (u : K) (hu : isPInt P u), toF1 P u hu ≠ 0 ∧ z = (p : K) ^ e * u := by
  have hp : p.Prime := Fact.out
  have hpK : (p : K) ≠ 0 := by
    intro h0
    have := congrArg (fun x : K => x.re.re) h0
    simp only [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re, Nat.cast_eq_zero] at this
    exact hp.ne_zero this
  -- First prove for any nonzero a : OK, ∃ (e : ℕ) (u : K) (hu : isPInt P u), toF1 u ≠ 0 ∧ OK.toK a = p^e * u!
  have hOK : ∀ a : OK, a ≠ 0 →
      ∃ (e : ℕ) (u : K) (hu : isPInt P u), toF1 P u hu ≠ 0 ∧ OK.toK a = (p : K) ^ e * u := by
    intro a ha
    obtain ⟨M, hM⟩ := P.evM_bound a ha
    -- Strong descent on M - e!
    have hdesc : ∀ k : ℕ, ∀ (e : ℕ) (w : K) (hw : isPInt P w),
        OK.toK a = (p : K) ^ e * w → e ≤ M → M - e ≤ k →
        ∃ (e' : ℕ) (u : K) (hu : isPInt P u), toF1 P u hu ≠ 0 ∧ OK.toK a = (p : K) ^ e' * u := by
      intro k
      induction k with
      | zero =>
        intro e w hw heq heM hle0
        have he_eq : e = M := by omega
        by_cases h0 : toF1 P w hw = 0
        · -- Contradicts hM!
          have hdiv : isPInt P (w / (p : K)) := (isPInt_div_p_iff P hw).mp h0
          rcases hdiv with ⟨c, u, hu_ne, hwdiv⟩
          have heq' : OK.toK (u * a) = OK.toK ((p : OK) ^ (e + 1) * c) := by
            simp only [map_mul, map_pow, map_natCast]
            have hu_K := OK_toK_ne_zero_of_ev1_ne P hu_ne
            have hw' : w = (p : K) * (OK.toK c / OK.toK u) := by
              rw [← hwdiv]; field_simp [hpK]
            rw [heq, hw', pow_succ]; field_simp [hu_K]
          have hbound := hM (e + 1) c u hu_ne (OK.toK_injective heq')
          omega
        · exact ⟨e, w, hw, h0, heq⟩
      | succ k ihk =>
        intro e w hw heq heM hlek
        by_cases h0 : toF1 P w hw = 0
        · have hdiv : isPInt P (w / (p : K)) := (isPInt_div_p_iff P hw).mp h0
          have heq1 : OK.toK a = (p : K) ^ (e + 1) * (w / (p : K)) := by
            rw [heq, pow_succ]; field_simp [hpK]
          have he1M : e + 1 ≤ M := by
            rcases hdiv with ⟨c, u, hu_ne, hwdiv⟩
            have heq' : OK.toK (u * a) = OK.toK ((p : OK) ^ (e + 1) * c) := by
              simp only [map_mul, map_pow, map_natCast]
              have hu_K := OK_toK_ne_zero_of_ev1_ne P hu_ne
              rw [heq1, hwdiv]; field_simp [hu_K]
            exact hM (e + 1) c u hu_ne (OK.toK_injective heq')
          exact ihk (e + 1) (w / (p : K)) hdiv heq1 he1M (by omega)
        · exact ⟨e, w, hw, h0, heq⟩
    exact hdesc M 0 (OK.toK a) (isPInt_of_OK P a) (by simp) (Nat.zero_le M) (by omega)
  -- Express arbitrary z ∈ K as OK.toK a / (d : K) with d : ℕ, d > 0!
  set d : ℕ := z.re.re.den * z.re.im.den * z.im.re.den * z.im.im.den
  have hd_pos : 0 < d := by
    have h1 := z.re.re.pos; have h2 := z.re.im.pos
    have h3 := z.im.re.pos; have h4 := z.im.im.pos
    positivity
  let a : OK :=
    ⟨⟨z.re.re.num * (z.re.im.den * z.im.re.den * z.im.im.den : ℕ),
      z.re.im.num * (z.re.re.den * z.im.re.den * z.im.im.den : ℕ)⟩,
     ⟨z.im.re.num * (z.re.re.den * z.re.im.den * z.im.im.den : ℕ),
      z.im.im.num * (z.re.re.den * z.re.im.den * z.im.re.den : ℕ)⟩⟩
  have hza : OK.toK a = (d : K) * z := by
    have hd1 : (z.re.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.re.re.den_nz
    have hd2 : (z.re.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.re.im.den_nz
    have hd3 : (z.im.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.im.re.den_nz
    have hd4 : (z.im.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.im.im.den_nz
    have hq1 : (z.re.re.num : ℚ) = z.re.re * (z.re.re.den : ℚ) := by
      have h := Rat.num_div_den z.re.re; rw [div_eq_iff hd1] at h; exact h
    have hq2 : (z.re.im.num : ℚ) = z.re.im * (z.re.im.den : ℚ) := by
      have h := Rat.num_div_den z.re.im; rw [div_eq_iff hd2] at h; exact h
    have hq3 : (z.im.re.num : ℚ) = z.im.re * (z.im.re.den : ℚ) := by
      have h := Rat.num_div_den z.im.re; rw [div_eq_iff hd3] at h; exact h
    have hq4 : (z.im.im.num : ℚ) = z.im.im * (z.im.im.den : ℚ) := by
      have h := Rat.num_div_den z.im.im; rw [div_eq_iff hd4] at h; exact h
    ext <;> simp only [OK.toK, a, d, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadI.mul_re, QuadI.mul_im, Quad5.mul_re, Quad5.mul_im, QuadI.natCast_re, QuadI.natCast_im,
      Quad5.natCast_re, Quad5.natCast_im, zero_mul, mul_zero, add_zero, sub_zero]
    · push_cast; rw [hq1]; ring
    · push_cast; rw [hq2]; ring
    · push_cast; rw [hq3]; ring
    · push_cast; rw [hq4]; ring
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hza
    have hdK : (d : K) ≠ 0 := by
      intro h; have := congrArg (fun x : K => x.re.re) h
      simp only [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re, Nat.cast_eq_zero] at this
      exact hd_pos.ne' this
    exact hz ((mul_eq_zero.mp hza.symm).resolve_left hdK)
  have hd_ne : (d : OK) ≠ 0 := by
    intro h0; have := congrArg (fun x : OK => x.re.re) h0
    simp only [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re, Nat.cast_eq_zero] at this
    exact hd_pos.ne' this
  obtain ⟨e1, u1, hu1, hu1_ne, ha_eq⟩ := hOK a ha_ne
  obtain ⟨e2, u2, hu2, hu2_ne, hd_eq⟩ := hOK (d : OK) hd_ne
  have hu2_inv : isPInt P u2⁻¹ := isPInt_inv_of_toF1_ne_zero P hu2 hu2_ne
  have hu : isPInt P (u1 * u2⁻¹) := isPInt_mul P hu1 hu2_inv
  have hu_ne : toF1 P (u1 * u2⁻¹) hu ≠ 0 := by
    have hmul : toF1 P (u1 * u2⁻¹) hu = toF1 P u1 hu1 * toF1 P u2⁻¹ hu2_inv := by
      unfold toF1; rw [toR2_mul P hu1 hu2_inv hu, map_mul]
    rw [hmul]
    apply mul_ne_zero hu1_ne
    intro h0
    have h1 : toF1 P (u2 * u2⁻¹) (isPInt_mul P hu2 hu2_inv) = 1 := by
      have hu2K : u2 ≠ 0 := by
        intro h; subst h
        rw [toF1, toR2_zero P, map_zero] at hu2_ne; exact hu2_ne rfl
      rw [toF1, toR2_proof_irrel P (mul_inv_cancel₀ hu2K) _ (isPInt_one P), toR2_one P, map_one]
    have h2 : toF1 P (u2 * u2⁻¹) (isPInt_mul P hu2 hu2_inv) = toF1 P u2 hu2 * toF1 P u2⁻¹ hu2_inv := by
      unfold toF1; rw [toR2_mul P hu2 hu2_inv, map_mul]
    rw [h0, mul_zero] at h2
    exact one_ne_zero (h1.symm.trans h2)
  refine ⟨(e1 : ℤ) - (e2 : ℤ), u1 * u2⁻¹, hu, hu_ne, ?_⟩
  have hdK : (d : K) ≠ 0 := by
    intro h; have := congrArg (fun x : K => x.re.re) h
    simp only [QuadI.natCast_re, Quad5.natCast_re, QuadI.zero_re, Quad5.zero_re, Nat.cast_eq_zero] at this
    exact hd_pos.ne' this
  have hu2K : u2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hd_eq; exact hdK (by simpa using hd_eq)
  have h1 : (d : K) * z = (p : K) ^ e1 * u1 := by rw [← hza, ha_eq]
  have h2 : (d : K) = (p : K) ^ e2 * u2 := by simpa using hd_eq
  rw [h2] at h1
  rw [zpow_sub₀ hpK, zpow_natCast, zpow_natCast]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e2 hpK) hu2K)
  calc (p : K) ^ e2 * u2 * z = (p : K) ^ e1 * u1 := h1
    _ = (p : K) ^ e2 * u2 * ((p : K) ^ e1 / (p : K) ^ e2 * (u1 * u2⁻¹)) := by
        field_simp [hpK, hu2K]

end SplitPlaceAPI

/-! ### Part 6: Constructing `SplitPlace p` for Case 1 ($p \equiv 1, 9 \pmod{20}$) and Case 2 ($p \equiv 3, 7 \pmod{20}$) -/

/-- The CM element $\varpi = x + y i \sqrt{5} \in \mathrm{OK}$ and its conjugate $\bar{\varpi} = x - y i \sqrt{5}$. -/
def wbarOK (x y : ℤ) : OK := ⟨⟨x, 0⟩, ⟨0, y⟩⟩
def wconjOK (x y : ℤ) : OK := ⟨⟨x, 0⟩, ⟨0, -y⟩⟩

lemma wbarOK_mul_wconjOK (x y : ℤ) :
    wbarOK x y * wconjOK x y = ((x ^ 2 + 5 * y ^ 2 : ℤ) : OK) := by
  ext
  · rw [QuadI.intCast_re, Quad5.intCast_re]; simp [wbarOK, wconjOK]; ring
  · rw [QuadI.intCast_re, Quad5.intCast_im]; simp [wbarOK, wconjOK]
  · rw [QuadI.intCast_im, Quad5.zero_re]; simp [wbarOK, wconjOK]
  · rw [QuadI.intCast_im, Quad5.zero_im]; simp [wbarOK, wconjOK]; ring

lemma wbarOK_add_wconjOK (x y : ℤ) :
    wbarOK x y + wconjOK x y = ((2 * x : ℤ) : OK) := by
  ext
  · rw [QuadI.intCast_re, Quad5.intCast_re]; simp [wbarOK, wconjOK]; ring
  · rw [QuadI.intCast_re, Quad5.intCast_im]; simp [wbarOK, wconjOK]
  · rw [QuadI.intCast_im, Quad5.zero_re]; simp [wbarOK, wconjOK]
  · rw [QuadI.intCast_im, Quad5.zero_im]; simp [wbarOK, wconjOK]

/-- Helper: building a ring hom `OK →+* ZMod m` given `s5, i1 : ZMod m` with `s5^2 = 5, i1^2 = -1`. -/
def evalOKZMod {m : ℕ} (s5 i1 : ZMod m) (hs5 : s5 ^ 2 = 5) (hi1 : i1 ^ 2 = -1) :
    OK →+* ZMod m where
  toFun a := ((a.re.re : ZMod m) + (a.re.im : ZMod m) * s5) +
    ((a.im.re : ZMod m) + (a.im.im : ZMod m) * s5) * i1
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadI.mul_re, QuadI.mul_im, Quad5.add_re, Quad5.add_im, Quad5.sub_re, Quad5.sub_im,
      Quad5.mul_re, Quad5.mul_im, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination
      -((a.re.im : ZMod m) * (b.re.im : ZMod m) - (a.im.im : ZMod m) * (b.im.im : ZMod m) +
       ((a.re.im : ZMod m) * (b.im.im : ZMod m) + (a.im.im : ZMod m) * (b.re.im : ZMod m)) * i1) * hs5 -
      (((a.im.re : ZMod m) + (a.im.im : ZMod m) * s5) *
       ((b.im.re : ZMod m) + (b.im.im : ZMod m) * s5)) * hi1

/-- **Case 1 SplitPlace ($p \equiv 1, 9 \pmod{20}$, $p = x^2 + 5 y^2$):**
Constructs `P : SplitPlace p` with `P.F1 = ZMod p`, `P.R2 = ZMod (p ^ 2)`,
`P.ev1 (wbarOK x y) = 0`, `P.ev1 (wconjOK x y) ≠ 0`, and
`P.ev2 (wconjOK x y) ^ 2 = (4 * x ^ 2 - 2 * p : ZMod (p ^ 2))`. -/
theorem exists_splitPlace_case1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hs5_ex : ∃ r : ZMod p, r ^ 2 = 5) (hi_ex : ∃ r : ZMod p, r ^ 2 = -1)
    (x y : ℤ) (hxy : (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    ∃ (P : SplitPlace p) (eR : P.R2 ≃+* ZMod (p ^ 2)),
      P.ev1 (wbarOK x y) = 0 ∧
      P.ev1 (wconjOK x y) ≠ 0 ∧
      (∀ z : ℤ, eR (P.ev2 (z : OK)) = (z : ZMod (p ^ 2))) ∧
      (eR (P.ev2 (wconjOK x y)) ^ 2 = (4 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨s5_1, hs5_1⟩ := hs5_ex
  obtain ⟨i_raw, hi_raw⟩ := hi_ex
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0; exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)))
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have hs5_ne : s5_1 ≠ 0 := by intro h; rw [h] at hs5_1; simp at hs5_1; exact h5ne hs5_1.symm
  have hi_raw_ne : i_raw ≠ 0 := by intro h; rw [h] at hi_raw; simp at hi_raw
  -- Show x ≠ 0 mod p and y ≠ 0 mod p!
  have hx_ne : (x : ZMod p) ≠ 0 := by
    intro hx0
    have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
    have hp5y : (p : ℤ) ∣ 5 * y ^ 2 := by
      have : 5 * y ^ 2 = (p : ℤ) - x ^ 2 := by linarith
      rw [this]; exact dvd_sub dvd_rfl (dvd_pow hpx (by norm_num))
    have hpy : (p : ℤ) ∣ y := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hp5y with h5 | hy2
      · exfalso
        have : p ∣ 5 := Int.natCast_dvd_natCast.mp h5
        exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp this)
      · exact hpZ.dvd_of_dvd_pow hy2
    have hp2_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      have h : (p : ℤ) ^ 2 ∣ x ^ 2 + 5 * y ^ 2 :=
        dvd_add (pow_dvd_pow_of_dvd hpx 2)
          (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) 5)
      rwa [← hxy] at h
    have hle := Int.le_of_dvd (by exact_mod_cast hp.pos) hp2_dvd
    have : 2 ≤ p := hp.two_le
    nlinarith
  -- Choose sign of i_1 so x + y * s5_1 * i_1 = 0 in ZMod p!
  have hxy_p : (x : ZMod p) ^ 2 + 5 * (y : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hxy
    push_cast at h; rw [ZMod.natCast_self] at h; exact h.symm
  have hfac : ((x : ZMod p) + (y : ZMod p) * s5_1 * i_raw) *
      ((x : ZMod p) - (y : ZMod p) * s5_1 * i_raw) = 0 := by
    linear_combination hxy_p - (y : ZMod p) ^ 2 * i_raw ^ 2 * hs5_1 - 5 * (y : ZMod p) ^ 2 * hi_raw
  obtain ⟨i_1, hi_1, hwbar_0⟩ : ∃ i_1 : ZMod p, i_1 ^ 2 = -1 ∧ (x : ZMod p) + (y : ZMod p) * s5_1 * i_1 = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨i_raw, hi_raw, h1⟩
    · exact ⟨-i_raw, by rw [neg_sq]; exact hi_raw, by linear_combination h2⟩
  have hi_ne : i_1 ≠ 0 := by intro h; rw [h] at hi_1; simp at hi_1
  -- Hensel lift to ZMod (p^2)!
  obtain ⟨s5_2, hs5_2, hs5_proj⟩ := hensel_lift_sq hp2 5 s5_1 (by simpa using hs5_1) hs5_ne 2 (by omega)
  obtain ⟨i_2, hi_2, hi_proj⟩ := hensel_lift_sq hp2 (-1) i_1 (by simpa using hi_1) hi_ne 2 (by omega)
  set ev1 := evalOKZMod s5_1 i_1 hs5_1 hi_1
  set ev2 := evalOKZMod s5_2 i_2 (by simpa using hs5_2) (by simpa using hi_2)
  set π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  have hproj_ev2 : ∀ a : OK, π (ev2 a) = ev1 a := by
    intro a
    simp only [ev1, ev2, evalOKZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_add, map_mul, map_intCast, hs5_proj, hi_proj]
  -- Multiplier u0 = (√5 + s5_1.val) * (i + i_1.val) ∈ OK!
  let u0 : OK := (s5OK + ((s5_1.val : ℤ) : OK)) * (iOK + ((i_1.val : ℤ) : OK))
  have hu0_ne : ev1 u0 ≠ 0 := by
    have h1 : ev1 (s5OK + ((s5_1.val : ℤ) : OK)) = 2 * s5_1 := by
      rw [map_add, map_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp [ev1, evalOKZMod, s5OK]; ring
    have h2 : ev1 (iOK + ((i_1.val : ℤ) : OK)) = 2 * i_1 := by
      rw [map_add, map_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp [ev1, evalOKZMod, iOK]; ring
    rw [map_mul, h1, h2]
    exact mul_ne_zero (mul_ne_zero h2ne hs5_ne) (mul_ne_zero h2ne hi_ne)
  have hdvd_u0 : ∀ a : OK, ev1 a = 0 → ∃ b : OK, u0 * a = (p : OK) * b := by
    intro a ha
    set S : ℤ := (s5_1.val : ℤ)
    set I : ℤ := (i_1.val : ℤ)
    have hS2 : (p : ℤ) ∣ 5 - S ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [S, hs5_1]
    have hI2 : (p : ℤ) ∣ -1 - I ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [I, hi_1]
    have ha_dvd : (p : ℤ) ∣ (a.re.re + a.re.im * S) + (a.im.re + a.im.im * S) * I := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; simpa [ev1, evalOKZMod, S, I] using ha
    obtain ⟨k1, hk1⟩ := hS2
    obtain ⟨k2, hk2⟩ := hI2
    obtain ⟨k3, hk3⟩ := ha_dvd
    -- Algebraic identity in OK: u0 * a = (ev_val)*u0 + (5 - S^2)*(...) + (-1 - I^2)*(...)!
    have h5S : (s5OK + (S : OK)) * s5OK = (S : OK) * (s5OK + (S : OK)) + ((5 - S ^ 2 : ℤ) : OK) := by
      have hs5 : s5OK ^ 2 = 5 := by ext <;> simp [s5OK, sq]
      push_cast; linear_combination hs5
    have h1I : (iOK + (I : OK)) * iOK = (I : OK) * (iOK + (I : OK)) + ((-1 - I ^ 2 : ℤ) : OK) := by
      have hi : iOK ^ 2 = -1 := by ext <;> simp [iOK, sq]
      push_cast; linear_combination hi
    have ha_decomp : a = ((a.re.re : OK) + (a.re.im : OK) * s5OK) +
        ((a.im.re : OK) + (a.im.im : OK) * s5OK) * iOK := by
      ext <;> simp [s5OK, iOK]
    have hu0_def : u0 = (s5OK + (S : OK)) * (iOK + (I : OK)) := rfl
    have hmul : u0 * a =
        (((a.re.re + a.re.im * S) + (a.im.re + a.im.im * S) * I : ℤ) : OK) * u0 +
        ((5 - S ^ 2 : ℤ) : OK) * ((a.re.im : OK) + (a.im.im : OK) * iOK) * (iOK + (I : OK)) +
        ((-1 - I ^ 2 : ℤ) : OK) * ((a.im.re : OK) + (a.im.im : OK) * (S : OK)) * (s5OK + (S : OK)) := by
      conv_lhs => rw [hu0_def, ha_decomp]
      push_cast at h5S h1I
      -- Verify directly componentwise with ring!
      have h1 : (s5OK + (S : OK)) * ((a.re.re : OK) + (a.re.im : OK) * s5OK) =
          ((a.re.re + a.re.im * S : ℤ) : OK) * (s5OK + (S : OK)) + ((5 - S ^ 2 : ℤ) : OK) * (a.re.im : OK) := by
        push_cast; linear_combination (a.re.im : OK) * h5S
      have h2 : (s5OK + (S : OK)) * ((a.im.re : OK) + (a.im.im : OK) * s5OK) =
          ((a.im.re + a.im.im * S : ℤ) : OK) * (s5OK + (S : OK)) + ((5 - S ^ 2 : ℤ) : OK) * (a.im.im : OK) := by
        push_cast; linear_combination (a.im.im : OK) * h5S
      push_cast at h1 h2 ⊢
      linear_combination (iOK + (I : OK)) * h1 + ((iOK + (I : OK)) * iOK) * h2 +
        (((a.im.re : OK) + (a.im.im : OK) * (S : OK)) * (s5OK + (S : OK))) * h1I
    rw [hmul, hk1, hk2, hk3]
    refine ⟨(k3 : OK) * u0 + (k1 : OK) * ((a.re.im : OK) + (a.im.im : OK) * iOK) * (iOK + (I : OK)) +
      (k2 : OK) * ((a.im.re : OK) + (a.im.im : OK) * (S : OK)) * (s5OK + (S : OK)), ?_⟩
    push_cast; ring
  have hevM_bound : ∀ a : OK, a ≠ 0 → ∃ M : ℕ, ∀ (e : ℕ) (b u : OK),
      ev1 u ≠ 0 → u * a = (p : OK) ^ e * b → e ≤ M := by
    intro a ha
    have hna : normOK a ≠ 0 := fun h => ha ((normOK_eq_zero_iff a).mp h)
    set M := padicValNat p (normOK a).natAbs
    refine ⟨M, ?_⟩
    intro e b u hu heq
    by_contra hgt
    have hM1 : M + 1 ≤ e := by omega
    obtain ⟨s5M, hs5M, hs5M_proj⟩ := hensel_lift_sq hp2 5 s5_1 (by simpa using hs5_1) hs5_ne (M + 1) (by omega)
    obtain ⟨iM, hiM, hiM_proj⟩ := hensel_lift_sq hp2 (-1) i_1 (by simpa using hi_1) hi_ne (M + 1) (by omega)
    set evM := evalOKZMod s5M iM (by simpa using hs5M) (by simpa using hiM)
    have hproj_M : ∀ c : OK, ZMod.castHom (dvd_pow_self p (by omega : M + 1 ≠ 0)) (ZMod p) (evM c) = ev1 c := by
      intro c
      simp only [evM, ev1, evalOKZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        map_add, map_mul, map_intCast, hs5M_proj, hiM_proj]
    have hu_unit : IsUnit (evM u) := by
      have hval_ne : ((evM u).val : ZMod p) ≠ 0 := by
        have := hproj_M u
        rw [← ZMod.natCast_zmod_val (evM u), map_natCast] at this
        rwa [this]
      have hcop : Nat.Coprime (evM u).val (p ^ (M + 1)) := by
        refine (Nat.coprime_pow_right_iff (by omega : 0 < M + 1) (evM u).val p).mpr ?_
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hdvd; exact hval_ne ((ZMod.natCast_eq_zero_iff _ p).mpr hdvd)
      have := (ZMod.isUnit_iff_coprime (evM u).val (p ^ (M + 1))).mpr hcop
      rwa [ZMod.natCast_zmod_val] at this
    have hmap := congrArg evM heq
    rw [map_mul, map_mul, map_pow, map_natCast] at hmap
    have hp_zero : (p : ZMod (p ^ (M + 1))) ^ e = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hM1
    rw [hp_zero, zero_mul] at hmap
    have ha_zero : evM a = 0 := hu_unit.mul_left_cancel (by rw [mul_zero]; exact hmap)
    have hnorm_zero : (normOK a : ZMod (p ^ (M + 1))) = 0 := by
      have h1 := congrArg evM (normOK_eq_prod a)
      rw [map_intCast, map_mul, ha_zero, zero_mul] at h1
      exact h1
    have hdvd_norm : ((p ^ (M + 1) : ℕ) : ℤ) ∣ normOK a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (normOK a) (p ^ (M + 1))).mp hnorm_zero
    have hdvd_nat : p ^ (M + 1) ∣ (normOK a).natAbs := Int.natCast_dvd.mp hdvd_norm
    have hle := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hna)).mp hdvd_nat
    omega
  let P : SplitPlace p :=
    { F1 := ZMod p
      R2 := ZMod (p ^ 2)
      ev1 := ev1
      ev2 := ev2
      proj := π
      proj_ev2 := hproj_ev2
      proj_eq_zero_iff := fun r => zmod_castHom_eq_zero_iff r
      isUnit_of_proj_ne_zero := fun r hr => by
        have hcop : Nat.Coprime r.val (p ^ 2) := by
          refine (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) r.val p).mpr ?_
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hdvd; apply hr
          have : π (r.val : ZMod (p ^ 2)) = 0 := by rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
          rwa [ZMod.natCast_zmod_val] at this
        have := (ZMod.isUnit_iff_coprime r.val (p ^ 2)).mpr hcop
        rwa [ZMod.natCast_zmod_val] at this
      p_sq_zero := p_sq_eq_zero_zmod_sq p
      p_mul_cancel := fun r hr => by
        -- p * r = 0 in ZMod (p^2) => p^2 ∣ p * r.val => p ∣ r.val => π r = 0!
        have hdvd : p ^ 2 ∣ p * r.val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]; exact hr
        have hdvd1 : p ∣ r.val := by
          obtain ⟨k, hk⟩ := hdvd
          exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hk]; ring)⟩
        have : π (r.val : ZMod (p ^ 2)) = 0 := by rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd1
        rwa [ZMod.natCast_zmod_val] at this
      u0 := u0
      ev1_u0_ne := hu0_ne
      dvd_mul_u0 := hdvd_u0
      evM_bound := hevM_bound }
  refine ⟨P, RingEquiv.refl _, ?_, ?_, ?_, ?_⟩
  · -- ev1 (wbarOK x y) = 0
    simpa [P, ev1, evalOKZMod, wbarOK, mul_assoc] using hwbar_0
  · -- ev1 (wconjOK x y) ≠ 0
    have hadd := congrArg P.ev1 (wbarOK_add_wconjOK x y)
    have hw0 : P.ev1 (wbarOK x y) = 0 := by simpa [P, ev1, evalOKZMod, wbarOK, mul_assoc] using hwbar_0
    rw [map_add, hw0, zero_add, map_intCast] at hadd
    rw [hadd]; push_cast; exact mul_ne_zero h2ne hx_ne
  · intro z; simp [P]
  · -- ev2 (wconjOK x y)^2 = 4*x^2 - 2*p in ZMod (p^2)!
    have hw0 : P.ev1 (wbarOK x y) = 0 := by simpa [P, ev1, evalOKZMod, wbarOK, mul_assoc] using hwbar_0
    have hwbar_p : P.proj (P.ev2 (wbarOK x y)) = 0 := by rw [P.proj_ev2, hw0]
    obtain ⟨c, hc⟩ := (P.proj_eq_zero_iff _).mp hwbar_p
    have hwbar_sq : P.ev2 (wbarOK x y) ^ 2 = 0 := by
      rw [hc, mul_pow, P.p_sq_zero, zero_mul]
    have hprod := congrArg P.ev2 (wbarOK_mul_wconjOK x y)
    have hsum := congrArg P.ev2 (wbarOK_add_wconjOK x y)
    rw [map_mul, map_intCast, ← hxy] at hprod
    rw [map_add, map_intCast] at hsum
    change P.ev2 (wconjOK x y) ^ 2 = (4 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2))
    have h1 : P.ev2 (wconjOK x y) ^ 2 + P.ev2 (wbarOK x y) ^ 2 =
        (P.ev2 (wbarOK x y) + P.ev2 (wconjOK x y)) ^ 2 -
        2 * (P.ev2 (wbarOK x y) * P.ev2 (wconjOK x y)) := by ring
    rw [hwbar_sq, add_zero, hsum, hprod] at h1
    rw [h1]; push_cast; ring

/-- Field instance on `QuadI (ZMod p)` whenever `-1` is not a square in `ZMod p` (e.g., $p \equiv 3 \pmod 4$). -/
@[instance_reducible]
noncomputable def fieldQuadIZMod {p : ℕ} [Fact p.Prime] (hnsq : ∀ r : ZMod p, r ^ 2 ≠ -1) :
    Field (QuadI (ZMod p)) where
  inv z :=
    let n := z.re ^ 2 + z.im ^ 2
    ⟨z.re / n, -z.im / n⟩
  mul_inv_cancel z hz := by
    have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      intro h0
      by_cases him : z.im = 0
      · rw [him] at h0; simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0
        exact hz (QuadI.ext (sq_eq_zero_iff.mp h0) him)
      · have hsq : (z.re / z.im) ^ 2 = -1 := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]; linear_combination h0
        exact hnsq (z.re / z.im) hsq
    apply QuadI.ext
    · simp only [QuadI.mul_re, QuadI.one_re]; field_simp; ring
    · simp only [QuadI.mul_im, QuadI.one_im]; field_simp; ring
  inv_zero := by ext <;> simp
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg QuadI.re h; simp at this⟩
  qsmul := _
  nnqsmul := _

/-- Helper: building a ring hom `OK →+* QuadI (ZMod m)` given `is5 : ZMod m` with `is5^2 = -5`
(mapping $i \mapsto \langle 0, 1 \rangle$, $\sqrt{5} \mapsto \langle 0, -\mathrm{is5} \rangle$,
$i\sqrt{5} \mapsto \langle \mathrm{is5}, 0 \rangle$). -/
def evalOKQuadIZMod {m : ℕ} (is5 : ZMod m) (his5 : is5 ^ 2 = -5) :
    OK →+* QuadI (ZMod m) where
  toFun a := ⟨(a.re.re : ZMod m) + (a.im.im : ZMod m) * is5,
              (a.im.re : ZMod m) - (a.re.im : ZMod m) * is5⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring
  map_mul' a b := by
    ext
    · simp only [QuadI.mul_re, QuadI.mul_im, Quad5.add_im, Quad5.sub_re,
        Quad5.mul_re, Quad5.mul_im, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linear_combination ((a.re.im : ZMod m) * (b.re.im : ZMod m) -
        (a.im.im : ZMod m) * (b.im.im : ZMod m)) * his5
    · simp only [QuadI.mul_re, QuadI.mul_im, Quad5.add_re, Quad5.sub_im,
        Quad5.mul_re, Quad5.mul_im, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linear_combination ((a.re.im : ZMod m) * (b.im.im : ZMod m) +
        (a.im.im : ZMod m) * (b.re.im : ZMod m)) * his5

/-- **Case 2 SplitPlace ($p \equiv 3, 7 \pmod{20}$, $2p = x^2 + 5 y^2$):**
Constructs `P : SplitPlace p` with `P.F1 = QuadI (ZMod p)`, `P.R2 = QuadI (ZMod (p ^ 2))`,
`P.ev1 (wbarOK x y) = 0`, `P.ev1 (wconjOK x y) ≠ 0`, and
`P.ev2 (wconjOK x y) ^ 2 = ⟨2 * (2 * x ^ 2 - 2 * p), 0⟩`. -/
theorem exists_splitPlace_case2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (his5_ex : ∃ r : ZMod p, r ^ 2 = -5) (hnsq : ∀ r : ZMod p, r ^ 2 ≠ -1)
    (x y : ℤ) (hxy : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    ∃ (P : SplitPlace p) (eR : P.R2 ≃+* QuadI (ZMod (p ^ 2))),
      P.ev1 (wbarOK x y) = 0 ∧
      P.ev1 (wconjOK x y) ≠ 0 ∧
      (∀ z : ℤ, eR (P.ev2 (z : OK)) = QuadI.toQuadI (ZMod (p ^ 2)) (z : ZMod (p ^ 2))) ∧
      (eR (P.ev2 (wconjOK x y)) ^ 2 =
        QuadI.toQuadI (ZMod (p ^ 2)) (2 * (2 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2)))) := by
  have hp : p.Prime := Fact.out
  let _instF : Field (QuadI (ZMod p)) := fieldQuadIZMod hnsq
  obtain ⟨is5_raw, his5_raw⟩ := his5_ex
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0; exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)))
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have hx_ne : (x : ZMod p) ≠ 0 := by
    intro hx0
    have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
    have hp5y : (p : ℤ) ∣ 5 * y ^ 2 := by
      have : 5 * y ^ 2 = 2 * (p : ℤ) - x ^ 2 := by linarith
      rw [this]; exact dvd_sub (dvd_mul_left (p : ℤ) 2) (dvd_pow hpx (by norm_num : 2 ≠ 0))
    have hpy : (p : ℤ) ∣ y := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hp5y with h5 | hy2
      · exfalso
        have : p ∣ 5 := Int.natCast_dvd_natCast.mp h5
        exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp this)
      · exact hpZ.dvd_of_dvd_pow hy2
    have hp2_dvd : (p : ℤ) ^ 2 ∣ 2 * (p : ℤ) := by
      rw [hxy]
      exact dvd_add (pow_dvd_pow_of_dvd hpx 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) 5)
    have hp_dvd2 : (p : ℤ) ∣ 2 := by
      rw [sq] at hp2_dvd
      exact (mul_dvd_mul_iff_right (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).mp hp2_dvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp hp_dvd2))
  have hxy_p : (x : ZMod p) ^ 2 + 5 * (y : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hxy
    push_cast at h; rw [ZMod.natCast_self, mul_zero] at h; exact h.symm
  have hfac : ((x : ZMod p) + (y : ZMod p) * is5_raw) * ((x : ZMod p) - (y : ZMod p) * is5_raw) = 0 := by
    linear_combination hxy_p - (y : ZMod p) ^ 2 * his5_raw
  obtain ⟨is5_1, his5_1, hwbar_0⟩ : ∃ is5_1 : ZMod p, is5_1 ^ 2 = -5 ∧ (x : ZMod p) + (y : ZMod p) * is5_1 = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨is5_raw, his5_raw, h1⟩
    · exact ⟨-is5_raw, by rw [neg_sq]; exact his5_raw, by linear_combination h2⟩
  have his5_ne : is5_1 ≠ 0 := by
    intro h; rw [h] at his5_1; simp only [zero_pow (by norm_num : 2 ≠ 0)] at his5_1
    exact h5ne (by linear_combination his5_1)
  obtain ⟨is5_2, his5_2, his5_proj⟩ := hensel_lift_sq hp2 (-5) is5_1 (by simpa using his5_1) his5_ne 2 (by omega)
  set ev1 := evalOKQuadIZMod is5_1 his5_1
  set ev2 := evalOKQuadIZMod is5_2 (by simpa using his5_2)
  set π1 : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
  let π : QuadI (ZMod (p ^ 2)) →+* QuadI (ZMod p) :=
    { toFun := fun z => ⟨π1 z.re, π1 z.im⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp
      map_mul' := fun a b => by ext <;> simp }
  have hproj_ev2 : ∀ a : OK, π (ev2 a) = ev1 a := by
    intro a
    ext <;> simp [π, ev1, ev2, evalOKQuadIZMod, his5_proj]
  -- Multiplier u0 = i√5 + is5_1.val ∈ OK!
  let u0 : OK := is5OK + ((is5_1.val : ℤ) : OK)
  have hu0_ne : ev1 u0 ≠ 0 := by
    have h1 : ev1 u0 = ⟨2 * is5_1, 0⟩ := by
      dsimp only [u0]
      rw [map_add, map_intCast, Int.cast_natCast]
      ext
      · rw [QuadI.add_re, QuadI.natCast_re, ZMod.natCast_zmod_val]
        simp [ev1, evalOKQuadIZMod, is5OK]; ring
      · rw [QuadI.add_im, QuadI.natCast_im]
        simp [ev1, evalOKQuadIZMod, is5OK]
    intro h0
    rw [h1] at h0
    exact mul_ne_zero h2ne his5_ne (congrArg QuadI.re h0)
  have hdvd_u0 : ∀ a : OK, ev1 a = 0 → ∃ b : OK, u0 * a = (p : OK) * b := by
    intro a ha
    set S : ℤ := (is5_1.val : ℤ)
    have hS2 : (p : ℤ) ∣ -5 - S ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [S, his5_1]
    have hre0 : (p : ℤ) ∣ a.re.re + a.im.im * S := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h := congrArg QuadI.re ha
      push_cast; simpa [ev1, evalOKQuadIZMod, S] using h
    have him0 : (p : ℤ) ∣ a.im.re - a.re.im * S := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h := congrArg QuadI.im ha
      push_cast; simpa [ev1, evalOKQuadIZMod, S] using h
    obtain ⟨k0, hk0⟩ := hS2
    obtain ⟨k1, hk1⟩ := hre0
    obtain ⟨k2, hk2⟩ := him0
    have hmul : u0 * a =
        (((a.re.re + a.im.im * S : ℤ) : OK) + ((a.im.re - a.re.im * S : ℤ) : OK) * iOK) * u0 +
        ((-5 - S ^ 2 : ℤ) : OK) * ((a.im.im : OK) - (a.re.im : OK) * iOK) := by
      have ha_decomp : a = (a.re.re : OK) + (a.im.re : OK) * iOK +
          (a.im.im : OK) * is5OK - (a.re.im : OK) * is5OK * iOK := by
        ext <;> simp [is5OK, iOK]
      have his5_sq : is5OK ^ 2 = -5 := by ext <;> simp [is5OK, sq]
      have hu0_def : u0 = is5OK + (S : OK) := rfl
      conv_lhs => rw [ha_decomp, hu0_def]
      push_cast
      linear_combination ((a.im.im : OK) - (a.re.im : OK) * iOK) * his5_sq
    rw [hmul, hk0, hk1, hk2]
    refine ⟨((k1 : OK) + (k2 : OK) * iOK) * u0 + (k0 : OK) * ((a.im.im : OK) - (a.re.im : OK) * iOK), ?_⟩
    push_cast; ring
  -- Helper: any element z ∈ QuadI (ZMod (p^M)) whose mod-p projection is nonzero is a unit!
  have isUnit_quadI_pow : ∀ (M : ℕ) (hM : 1 ≤ M) (z : QuadI (ZMod (p ^ M))),
      (⟨ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) z.re,
        ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) z.im⟩ : QuadI (ZMod p)) ≠ 0 →
      IsUnit z := by
    intro M hM z hz
    set πM := ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
    have hnorm_p : πM (z.re ^ 2 + z.im ^ 2) ≠ 0 := by
      rw [map_add, map_pow, map_pow]
      intro h0
      by_cases him : πM z.im = 0
      · rw [him] at h0; simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0
        exact hz (QuadI.ext (sq_eq_zero_iff.mp h0) him)
      · have hsq : (πM z.re / πM z.im) ^ 2 = -1 := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]; linear_combination h0
        exact hnsq (πM z.re / πM z.im) hsq
    set n := z.re ^ 2 + z.im ^ 2
    have hu_n : IsUnit n := by
      have hcop : Nat.Coprime n.val (p ^ M) := by
        refine (Nat.coprime_pow_right_iff (by omega : 0 < M) n.val p).mpr ?_
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hdvd; apply hnorm_p
        have : πM (n.val : ZMod (p ^ M)) = 0 := by rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
        rwa [ZMod.natCast_zmod_val] at this
      have := (ZMod.isUnit_iff_coprime n.val (p ^ M)).mpr hcop
      rwa [ZMod.natCast_zmod_val] at this
    refine isUnit_iff_exists_inv.mpr ⟨⟨z.re * ((hu_n.unit⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)),
      -z.im * ((hu_n.unit⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))⟩, ?_⟩
    have hinv : n * ((hu_n.unit⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 1 := by
      change ((hu_n.unit * hu_n.unit⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 1; simp
    ext
    · simp only [QuadI.mul_re, QuadI.one_re]; linear_combination hinv
    · simp only [QuadI.mul_im, QuadI.one_im]; ring
  have hevM_bound : ∀ a : OK, a ≠ 0 → ∃ M : ℕ, ∀ (e : ℕ) (b u : OK),
      ev1 u ≠ 0 → u * a = (p : OK) ^ e * b → e ≤ M := by
    intro a ha
    have hna : normOK a ≠ 0 := fun h => ha ((normOK_eq_zero_iff a).mp h)
    set M := padicValNat p (normOK a).natAbs
    refine ⟨M, ?_⟩
    intro e b u hu heq
    by_contra hgt
    have hM1 : M + 1 ≤ e := by omega
    obtain ⟨is5M, his5M, his5M_proj⟩ := hensel_lift_sq hp2 (-5) is5_1 (by simpa using his5_1) his5_ne (M + 1) (by omega)
    set evM := evalOKQuadIZMod is5M (by simpa using his5M)
    have hu_unit : IsUnit (evM u) := by
      apply isUnit_quadI_pow (M + 1) (by omega) (evM u)
      have h1 : (⟨ZMod.castHom (dvd_pow_self p (by omega : M + 1 ≠ 0)) (ZMod p) (evM u).re,
                  ZMod.castHom (dvd_pow_self p (by omega : M + 1 ≠ 0)) (ZMod p) (evM u).im⟩ : QuadI (ZMod p)) = ev1 u := by
        ext
        · simp only [evM, ev1, evalOKQuadIZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            map_add, map_mul, map_intCast, his5M_proj]
        · simp only [evM, ev1, evalOKQuadIZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            map_sub, map_mul, map_intCast, his5M_proj]
      rwa [h1]
    have hmap := congrArg evM heq
    rw [map_mul, map_mul, map_pow, map_natCast] at hmap
    have hp_zero : (p : QuadI (ZMod (p ^ (M + 1)))) ^ e = 0 := by
      have hpz : ((p : ℕ) : ZMod (p ^ (M + 1))) ^ e = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hM1
      rw [← Nat.cast_pow]
      ext
      · rw [QuadI.natCast_re, QuadI.zero_re, Nat.cast_pow]; exact hpz
      · rw [QuadI.natCast_im, QuadI.zero_im]
    rw [hp_zero, zero_mul] at hmap
    have ha_zero : evM a = 0 := hu_unit.mul_left_cancel (by rw [mul_zero]; exact hmap)
    have hnorm_zero : (normOK a : ZMod (p ^ (M + 1))) = 0 := by
      have h1 := congrArg evM (normOK_eq_prod a)
      rw [map_intCast, map_mul, ha_zero, zero_mul] at h1
      have hre := congrArg QuadI.re h1
      simpa using hre
    have hdvd_norm : ((p ^ (M + 1) : ℕ) : ℤ) ∣ normOK a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (normOK a) (p ^ (M + 1))).mp hnorm_zero
    have hdvd_nat : p ^ (M + 1) ∣ (normOK a).natAbs := Int.natCast_dvd.mp hdvd_norm
    have hle := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hna)).mp hdvd_nat
    omega
  let P : SplitPlace p :=
    { F1 := QuadI (ZMod p)
      R2 := QuadI (ZMod (p ^ 2))
      ev1 := ev1
      ev2 := ev2
      proj := π
      proj_ev2 := hproj_ev2
      proj_eq_zero_iff := fun r => by
        constructor
        · intro h0
          have hr1 : π1 r.re = 0 := congrArg QuadI.re h0
          have hr2 : π1 r.im = 0 := congrArg QuadI.im h0
          obtain ⟨c1, hc1⟩ := (zmod_castHom_eq_zero_iff _).mp hr1
          obtain ⟨c2, hc2⟩ := (zmod_castHom_eq_zero_iff _).mp hr2
          refine ⟨⟨c1, c2⟩, ?_⟩
          ext <;> simp [hc1, hc2]
        · rintro ⟨c, rfl⟩
          ext <;> simp [π, π1]
      isUnit_of_proj_ne_zero := fun r hr => isUnit_quadI_pow 2 (by omega) r hr
      p_sq_zero := by
        have h := p_sq_eq_zero_zmod_sq p
        rw [← Nat.cast_pow]
        ext
        · rw [QuadI.natCast_re, QuadI.zero_re, Nat.cast_pow]; exact h
        · rw [QuadI.natCast_im, QuadI.zero_im]
      p_mul_cancel := fun r hr => by
        have hre := congrArg QuadI.re hr
        have him := congrArg QuadI.im hr
        simp only [QuadI.mul_re, QuadI.mul_im, QuadI.natCast_re, QuadI.natCast_im,
          QuadI.zero_re, QuadI.zero_im, zero_mul, sub_zero, add_zero] at hre him
        have hcancel : ∀ x : ZMod (p ^ 2), (p : ZMod (p ^ 2)) * x = 0 → π1 x = 0 := fun x hx => by
          have hdvd : p ^ 2 ∣ p * x.val := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]; exact hx
          have hdvd1 : p ∣ x.val := by
            obtain ⟨k, hk⟩ := hdvd
            exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hk]; ring)⟩
          have : π1 (x.val : ZMod (p ^ 2)) = 0 := by rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd1
          rwa [ZMod.natCast_zmod_val] at this
        ext <;> [exact hcancel r.re hre; exact hcancel r.im him]
      u0 := u0
      ev1_u0_ne := hu0_ne
      dvd_mul_u0 := hdvd_u0
      evM_bound := hevM_bound }
  refine ⟨P, RingEquiv.refl _, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [P, ev1, evalOKQuadIZMod, wbarOK, hwbar_0]
  · intro h0
    have hre := congrArg QuadI.re h0
    simp only [P, ev1, evalOKQuadIZMod, wconjOK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadI.zero_re, Int.cast_neg] at hre
    exact mul_ne_zero h2ne hx_ne (by linear_combination hwbar_0 + hre)
  · intro z; ext <;> simp [P]
  · have hw0 : P.ev1 (wbarOK x y) = 0 := by ext <;> simp [P, ev1, evalOKQuadIZMod, wbarOK, hwbar_0]
    have hwbar_p : P.proj (P.ev2 (wbarOK x y)) = 0 := by rw [P.proj_ev2, hw0]
    obtain ⟨c, hc⟩ := (P.proj_eq_zero_iff _).mp hwbar_p
    have hwbar_sq : P.ev2 (wbarOK x y) ^ 2 = 0 := by
      rw [hc, mul_pow, P.p_sq_zero, zero_mul]
    have hprod := congrArg P.ev2 (wbarOK_mul_wconjOK x y)
    have hsum := congrArg P.ev2 (wbarOK_add_wconjOK x y)
    rw [map_mul, map_intCast, ← hxy] at hprod
    rw [map_add, map_intCast] at hsum
    have h1 : P.ev2 (wconjOK x y) ^ 2 + P.ev2 (wbarOK x y) ^ 2 =
        (P.ev2 (wbarOK x y) + P.ev2 (wconjOK x y)) ^ 2 -
        2 * (P.ev2 (wbarOK x y) * P.ev2 (wconjOK x y)) := by ring
    rw [hwbar_sq, add_zero, hsum, hprod] at h1
    have h2 : ((2 * x : ℤ) : P.R2) ^ 2 - 2 * ((2 * (p : ℤ) : ℤ) : P.R2) =
        (((2 * x) ^ 2 - 2 * (2 * (p : ℤ)) : ℤ) : P.R2) := by push_cast; ring
    rw [h2] at h1
    change P.ev2 (wconjOK x y) ^ 2 =
      QuadI.toQuadI (ZMod (p ^ 2)) (2 * (2 * x ^ 2 - 2 * (p : ℤ) : ZMod (p ^ 2)))
    rw [h1]
    ext
    · rw [QuadI.intCast_re, QuadI.toQuadI_re]; push_cast; ring
    · rw [QuadI.intCast_im, QuadI.toQuadI_im]

end Oeis179524Split
