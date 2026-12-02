module

public import Erdos128Const39.Flag6DefsInit

@[expose] public section

namespace Erdos128Flag6

def K_CON_NAT : Nat := 2340000

def fE2N (b0 b1 b2 b3 b4 : Bool) : Nat :=
  match b0, b1, b2, b3, b4 with
  | false, false, false, false, false => 0
  | true,  false, false, false, false | false, true,  false, false, false => 1
  | true,  true,  false, false, false => 2
  | false, false, true,  false, false | false, false, false, true,  false => 3
  | true,  false, true,  false, false | false, true,  false, true,  false => 4
  | false, true,  true,  false, false | true,  false, false, true,  false => 5
  | true,  true,  true,  false, false | true,  true,  false, true,  false => 6
  | false, false, true,  true,  false => 7
  | true,  false, true,  true,  false | false, true,  true,  true,  false => 8
  | true,  true,  true,  true,  false => 9
  | false, false, false, false, true  => 10
  | true,  false, false, false, true  | false, true,  false, false, true  => 11
  | false, false, true,  false, true  | false, false, false, true,  true  => 12
  | true,  false, true,  false, true  | false, true,  false, true,  true  => 13
  | _,     _,     _,     _,     _     => 14

def swapE2N (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 3 | 2 => 7 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 8
  | 7 => 2 | 8 => 6 | 9 => 9 | 10 => 10 | 11 => 12 | 12 => 11 | 13 => 13 | _ => 14

def fK2N (b0 b1 b2 b3 b4 : Bool) : Nat :=
  match b0, b1, b2, b3, b4 with
  | false, false, false, false, false => 0
  | true,  false, false, false, false | false, true,  false, false, false => 1
  | true,  true,  false, false, false => 2
  | false, false, true,  false, false | false, false, false, true,  false => 3
  | false, true,  true,  false, false | true,  false, false, true,  false => 4
  | false, false, true,  true,  false => 5
  | false, false, false, false, true  => 6
  | true,  false, false, false, true  | false, true,  false, false, true  => 7
  | false, false, true,  false, true  | false, false, false, true,  true  => 8
  | _,     _,     _,     _,     _     => 9

def swapK2N (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 4 | 5 => 2 | 6 => 6 | 7 => 8 | 8 => 7 | _ => 9

def mask4N (a0 a1 a2 a3 : Bool) : Nat :=
  (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) + (if a3 then 8 else 0)

def bit4 (m k : Nat) : Bool :=
  match k with
  | 0 => Nat.beq (m % 2) 1
  | 1 => Nat.beq ((m / 2) % 2) 1
  | 2 => Nat.beq ((m / 4) % 2) 1
  | _ => Nat.beq ((m / 8) % 2) 1

def permMask4P (π : Perm4) (m : Nat) : Nat :=
  mask4N (bit4 m π.q0) (bit4 m π.q1) (bit4 m π.q2) (bit4 m π.q3)

def pack6N (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

def packR4N (r : Root4) : Nat := pack6N r.r01 r.r02 r.r03 r.r12 r.r13 r.r23

structure PN where
  pos : Nat
  neg : Nat
  deriving DecidableEq

def PN.zero : PN := ⟨0, 0⟩
def PN.ofNat (n : Nat) : PN := ⟨n, 0⟩
def PN.ofNegNat (n : Nat) : PN := ⟨0, n⟩
def PN.add (a b : PN) : PN := ⟨a.pos + b.pos, a.neg + b.neg⟩
def PN.sub (a b : PN) : PN := ⟨a.pos + b.neg, a.neg + b.pos⟩
def PN.negate (a : PN) : PN := ⟨a.neg, a.pos⟩
def PN.mulNat (k : Nat) (a : PN) : PN := ⟨k * a.pos, k * a.neg⟩
def PN.mul (a b : PN) : PN := ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def PN.eqb (a b : PN) : Bool := Nat.beq (a.pos + b.neg) (b.pos + a.neg)

def pnSumList : List PN → PN
  | [] => PN.zero
  | x :: xs => PN.add x (pnSumList xs)

structure SliceData where
  p0K : Nat
  p1_200 : Nat
  sqE2 : List (Nat → PN)
  sqK2 : List (Nat → PN)
  sqR4 : Nat → List (Nat → PN)
  wE2Sym : Nat → Nat → PN
  wK2Sym : Nat → Nat → PN
  wR4Raw : Nat → Nat → Nat → PN
  wR4Sym : Nat → Nat → Nat → PN
  lam_le : Nat → Nat
  lam_ge : Nat → Nat
  lam_k2f : Nat → Nat
  lam_var : Nat
  w_e2_a0 : Nat → Nat
  w_e2_a1 : Nat → Nat
  w_e2_a2 : Nat → Nat
  C1 : Nat → PN
  Cs2 : Nat → PN
  w_tot : Nat → Nat
  Cwin0 : Nat → PN
  Cwin1 : Nat → PN

def matFromSqPN (sq : List (Nat → PN)) (i j : Nat) : PN :=
  pnSumList (sq.map fun v => (v i).mul (v j))

def symAt (f : Nat → Nat → PN) (i j : Nat) : PN :=
  if Nat.ble i j then f i j else f j i

def checkWE2 (sd : SliceData) : Bool :=
  (List.range 15).all fun i => (List.range (i + 1)).all fun j =>
    let rhs := PN.add (matFromSqPN sd.sqE2 j i) (matFromSqPN sd.sqE2 (swapE2N j) (swapE2N i))
    (sd.wE2Sym j i).eqb rhs

def checkWK2 (sd : SliceData) : Bool :=
  (List.range 10).all fun i => (List.range (i + 1)).all fun j =>
    let rhs := PN.add (matFromSqPN sd.sqK2 j i) (matFromSqPN sd.sqK2 (swapK2N j) (swapK2N i))
    (sd.wK2Sym j i).eqb rhs

def checkWR4RawB (sd : SliceData) (b : Nat) : Bool :=
  (List.range 16).all fun i => (List.range (i + 1)).all fun j =>
    (sd.wR4Raw b j i).eqb (matFromSqPN (sd.sqR4 b) j i)

def checkWR4SymB (sd : SliceData) (b : Nat) : Bool :=
  let auts := (autR4IdxList b).map perm4P
  (List.range 16).all fun i => (List.range (i + 1)).all fun j =>
    let rhs := pnSumList (auts.map fun q =>
      symAt (sd.wR4Raw b) (permMask4P q j) (permMask4P q i))
    (sd.wR4Sym b j i).eqb rhs

def checkFolded (sd : SliceData) : Bool :=
  let c1_0 : PN := ⟨127200, 351 * sd.p1_200⟩
  let cs2_0 : PN := ⟨2120000, 97500 * sd.p1_200⟩
  let c1_1 : PN := ⟨132000, 585 * sd.p1_200⟩
  let cs2_1 : PN := ⟨1320000, 58500 * sd.p1_200⟩
  let c1_2 : PN := ⟨144000, 1170 * sd.p1_200⟩
  let cs2_2 : PN := ⟨720000, 29250 * sd.p1_200⟩
  let okE2 := (List.range 15).all fun fi =>
    let w0 := sd.w_e2_a0 fi; let w1 := sd.w_e2_a1 fi; let w2 := sd.w_e2_a2 fi
    let c1e := PN.add (PN.add (c1_0.mulNat w0) (c1_1.mulNat w1)) (c1_2.mulNat w2)
    let cs2e := PN.add (PN.add (cs2_0.mulNat w0) (cs2_1.mulNat w1)) (cs2_2.mulNat w2)
    (sd.C1 fi).eqb c1e && (sd.Cs2 fi).eqb cs2e && Nat.beq (sd.w_tot fi) (w0 + w1 + w2)
  let okWin := (List.range 7).all fun ci =>
    let le := sd.lam_le ci; let ge := sd.lam_ge ci
    let v0 : PN := ⟨48 * ge * sd.p0K, 48 * le * (11700 * sd.p1_200)⟩
    let v1 : PN := ⟨24 * le * K_CON_NAT, 24 * ge * K_CON_NAT⟩
    (sd.Cwin0 ci).eqb v0 && (sd.Cwin1 ci).eqb v1
  okE2 && okWin

def slot45K2FHalfPN (sd : SliceData) (fi : Nat)
    (e04 e05 e14 e15 e45 : Bool) : PN :=
  let lw := sd.lam_k2f fi + sd.lam_k2f (swapK2N fi)
  if Nat.beq lw 0 then PN.zero else
    let term : PN :=
      if e45 then
        let ei := (if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0)
        match ei with
        | 0 => ⟨960000, 4680000⟩
        | 1 => ⟨960000, 0⟩
        | _ => ⟨5640000, 0⟩
      else ⟨960000, 0⟩
    term.mulNat lw

def slot45VarHalfPN (lam_var : Nat)
    (e02 e03 e12 e13 e04 e05 e14 e15 e45 : Bool) : PN :=
  if Nat.beq lam_var 0 then PN.zero else
    let sw0 : PN := ⟨1, (if e02 then 1 else 0) + (if e12 then 1 else 0)⟩
    let sw1 : PN := ⟨1, (if e03 then 1 else 0) + (if e13 then 1 else 0)⟩
    let tA : PN := (sw0.mul sw1).mulNat 480000
    let tB : PN :=
      if e45 then
        let ei := (if e04 && e15 then 1 else 0) + (if e05 && e14 then 1 else 0)
        if Nat.beq ei 1 then PN.zero else
          let b02 : PN := if e02 then ⟨0, 1⟩ else ⟨1, 0⟩
          let b13 : PN := if e13 then ⟨0, 1⟩ else ⟨1, 0⟩
          let b03 : PN := if e03 then ⟨0, 1⟩ else ⟨1, 0⟩
          let b12 : PN := if e12 then ⟨0, 1⟩ else ⟨1, 0⟩
          let fw := PN.add (b02.mul b13) (b03.mul b12)
          if Nat.beq ei 0 then (fw.mulNat 1170000).negate else fw.mulNat 1170000
      else PN.zero
    (PN.add tA tB).mulNat lam_var

def slot45E2CutHalfPN (sd : SliceData) (fi : Nat)
    (e04 e05 e14 e15 e45 : Bool) : PN :=
  let fi' := swapE2N fi
  let u4 := e04 || e14
  let u5 := e05 || e15
  let c1s := (PN.add (sd.C1 fi) (sd.C1 fi')).mulNat 4
  let cs2s0 := (PN.add (sd.Cs2 fi) (sd.Cs2 fi')).mulNat 4
  let eqU := beqB u4 u5
  let cs2s := if eqU then cs2s0 else cs2s0.negate
  let cutS : PN :=
    if e45 && eqU then ⟨0, 2 * (sd.w_tot fi + sd.w_tot fi') * K_CON_NAT⟩ else PN.zero
  PN.add (PN.add c1s cs2s) cutS

def evalSlot45PN (sd : SliceData) (g : Graph6) : PN :=
  if g.e01 then
    let f1 := fK2N g.e02 g.e03 g.e12 g.e13 g.e23
    let f2 := fK2N g.e04 g.e05 g.e14 g.e15 g.e45
    let psd := (symAt sd.wK2Sym f1 f2).mulNat (8 * K_CON_NAT)
    let k1 := slot45K2FHalfPN sd f1 g.e04 g.e05 g.e14 g.e15 g.e45
    let k2 := slot45K2FHalfPN sd f2 g.e02 g.e03 g.e12 g.e13 g.e23
    let v1 := slot45VarHalfPN sd.lam_var g.e02 g.e03 g.e12 g.e13 g.e04 g.e05 g.e14 g.e15 g.e45
    let v2 := slot45VarHalfPN sd.lam_var g.e04 g.e05 g.e14 g.e15 g.e02 g.e03 g.e12 g.e13 g.e23
    PN.sub (PN.add (PN.add k1 k2) (PN.add v1 v2)) psd
  else
    let f1 := fE2N g.e02 g.e03 g.e12 g.e13 g.e23
    let f2 := fE2N g.e04 g.e05 g.e14 g.e15 g.e45
    let psd := (symAt sd.wE2Sym f1 f2).mulNat (8 * K_CON_NAT)
    let c1 := slot45E2CutHalfPN sd f1 g.e04 g.e05 g.e14 g.e15 g.e45
    let c2 := slot45E2CutHalfPN sd f2 g.e02 g.e03 g.e12 g.e13 g.e23
    PN.sub (PN.add c1 c2) psd

def evalSlot15PN (sd : SliceData) (g : Graph6) : PN :=
  let info := canonR4InfoP (packR4N (root4Of g))
  let b := info.1
  let q := perm4P info.2
  let m4 := mask4N (adj6N g q.q0 4) (adj6N g q.q1 4) (adj6N g q.q2 4) (adj6N g q.q3 4)
  let m5 := mask4N (adj6N g q.q0 5) (adj6N g q.q1 5) (adj6N g q.q2 5) (adj6N g q.q3 5)
  let psd := (symAt (sd.wR4Sym b) m4 m5).mulNat (2 * K_CON_NAT)
  let win := if g.e45 then PN.add (sd.Cwin0 b) (sd.Cwin1 b) else sd.Cwin0 b
  PN.sub win psd

def sum45DirectPN_c0 (sd : SliceData) (g : Graph6) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot45PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (evalSlot45PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e12, g.e14, g.e13, g.e15, g.e24, g.e23, g.e25, g.e34, g.e45, g.e35⟩)) (evalSlot45PN sd ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e12, g.e15, g.e13, g.e14, g.e25, g.e23, g.e24, g.e35, g.e45, g.e34⟩)) (evalSlot45PN sd ⟨g.e02, g.e01, g.e03, g.e04, g.e05, g.e12, g.e23, g.e24, g.e25, g.e13, g.e14, g.e15, g.e34, g.e35, g.e45⟩)) (evalSlot45PN sd ⟨g.e02, g.e01, g.e04, g.e03, g.e05, g.e12, g.e24, g.e23, g.e25, g.e14, g.e13, g.e15, g.e34, g.e45, g.e35⟩)) (evalSlot45PN sd ⟨g.e02, g.e01, g.e05, g.e03, g.e04, g.e12, g.e25, g.e23, g.e24, g.e15, g.e13, g.e14, g.e35, g.e45, g.e34⟩)) (evalSlot45PN sd ⟨g.e03, g.e01, g.e02, g.e04, g.e05, g.e13, g.e23, g.e34, g.e35, g.e12, g.e14, g.e15, g.e24, g.e25, g.e45⟩)) (evalSlot45PN sd ⟨g.e03, g.e01, g.e04, g.e02, g.e05, g.e13, g.e34, g.e23, g.e35, g.e14, g.e12, g.e15, g.e24, g.e45, g.e25⟩)) (evalSlot45PN sd ⟨g.e03, g.e01, g.e05, g.e02, g.e04, g.e13, g.e35, g.e23, g.e34, g.e15, g.e12, g.e14, g.e25, g.e45, g.e24⟩)) (evalSlot45PN sd ⟨g.e04, g.e01, g.e02, g.e03, g.e05, g.e14, g.e24, g.e34, g.e45, g.e12, g.e13, g.e15, g.e23, g.e25, g.e35⟩)) (evalSlot45PN sd ⟨g.e04, g.e01, g.e03, g.e02, g.e05, g.e14, g.e34, g.e24, g.e45, g.e13, g.e12, g.e15, g.e23, g.e35, g.e25⟩)) (evalSlot45PN sd ⟨g.e04, g.e01, g.e05, g.e02, g.e03, g.e14, g.e45, g.e24, g.e34, g.e15, g.e12, g.e13, g.e25, g.e35, g.e23⟩)) (evalSlot45PN sd ⟨g.e05, g.e01, g.e02, g.e03, g.e04, g.e15, g.e25, g.e35, g.e45, g.e12, g.e13, g.e14, g.e23, g.e24, g.e34⟩)) (evalSlot45PN sd ⟨g.e05, g.e01, g.e03, g.e02, g.e04, g.e15, g.e35, g.e25, g.e45, g.e13, g.e12, g.e14, g.e23, g.e34, g.e24⟩)) (evalSlot45PN sd ⟨g.e05, g.e01, g.e04, g.e02, g.e03, g.e15, g.e45, g.e25, g.e35, g.e14, g.e12, g.e13, g.e24, g.e34, g.e23⟩)
def sum45DirectPN_c1 (sd : SliceData) (g : Graph6) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot45PN sd ⟨g.e12, g.e01, g.e13, g.e14, g.e15, g.e02, g.e23, g.e24, g.e25, g.e03, g.e04, g.e05, g.e34, g.e35, g.e45⟩)) (evalSlot45PN sd ⟨g.e12, g.e01, g.e14, g.e13, g.e15, g.e02, g.e24, g.e23, g.e25, g.e04, g.e03, g.e05, g.e34, g.e45, g.e35⟩)) (evalSlot45PN sd ⟨g.e12, g.e01, g.e15, g.e13, g.e14, g.e02, g.e25, g.e23, g.e24, g.e05, g.e03, g.e04, g.e35, g.e45, g.e34⟩)) (evalSlot45PN sd ⟨g.e13, g.e01, g.e12, g.e14, g.e15, g.e03, g.e23, g.e34, g.e35, g.e02, g.e04, g.e05, g.e24, g.e25, g.e45⟩)) (evalSlot45PN sd ⟨g.e13, g.e01, g.e14, g.e12, g.e15, g.e03, g.e34, g.e23, g.e35, g.e04, g.e02, g.e05, g.e24, g.e45, g.e25⟩)) (evalSlot45PN sd ⟨g.e13, g.e01, g.e15, g.e12, g.e14, g.e03, g.e35, g.e23, g.e34, g.e05, g.e02, g.e04, g.e25, g.e45, g.e24⟩)) (evalSlot45PN sd ⟨g.e14, g.e01, g.e12, g.e13, g.e15, g.e04, g.e24, g.e34, g.e45, g.e02, g.e03, g.e05, g.e23, g.e25, g.e35⟩)) (evalSlot45PN sd ⟨g.e14, g.e01, g.e13, g.e12, g.e15, g.e04, g.e34, g.e24, g.e45, g.e03, g.e02, g.e05, g.e23, g.e35, g.e25⟩)) (evalSlot45PN sd ⟨g.e14, g.e01, g.e15, g.e12, g.e13, g.e04, g.e45, g.e24, g.e34, g.e05, g.e02, g.e03, g.e25, g.e35, g.e23⟩)) (evalSlot45PN sd ⟨g.e15, g.e01, g.e12, g.e13, g.e14, g.e05, g.e25, g.e35, g.e45, g.e02, g.e03, g.e04, g.e23, g.e24, g.e34⟩)) (evalSlot45PN sd ⟨g.e15, g.e01, g.e13, g.e12, g.e14, g.e05, g.e35, g.e25, g.e45, g.e03, g.e02, g.e04, g.e23, g.e34, g.e24⟩)) (evalSlot45PN sd ⟨g.e15, g.e01, g.e14, g.e12, g.e13, g.e05, g.e45, g.e25, g.e35, g.e04, g.e02, g.e03, g.e24, g.e34, g.e23⟩)) (evalSlot45PN sd ⟨g.e23, g.e02, g.e12, g.e24, g.e25, g.e03, g.e13, g.e34, g.e35, g.e01, g.e04, g.e05, g.e14, g.e15, g.e45⟩)) (evalSlot45PN sd ⟨g.e23, g.e02, g.e24, g.e12, g.e25, g.e03, g.e34, g.e13, g.e35, g.e04, g.e01, g.e05, g.e14, g.e45, g.e15⟩)) (evalSlot45PN sd ⟨g.e23, g.e02, g.e25, g.e12, g.e24, g.e03, g.e35, g.e13, g.e34, g.e05, g.e01, g.e04, g.e15, g.e45, g.e14⟩)
def sum45DirectPN_c2 (sd : SliceData) (g : Graph6) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot45PN sd ⟨g.e24, g.e02, g.e12, g.e23, g.e25, g.e04, g.e14, g.e34, g.e45, g.e01, g.e03, g.e05, g.e13, g.e15, g.e35⟩)) (evalSlot45PN sd ⟨g.e24, g.e02, g.e23, g.e12, g.e25, g.e04, g.e34, g.e14, g.e45, g.e03, g.e01, g.e05, g.e13, g.e35, g.e15⟩)) (evalSlot45PN sd ⟨g.e24, g.e02, g.e25, g.e12, g.e23, g.e04, g.e45, g.e14, g.e34, g.e05, g.e01, g.e03, g.e15, g.e35, g.e13⟩)) (evalSlot45PN sd ⟨g.e25, g.e02, g.e12, g.e23, g.e24, g.e05, g.e15, g.e35, g.e45, g.e01, g.e03, g.e04, g.e13, g.e14, g.e34⟩)) (evalSlot45PN sd ⟨g.e25, g.e02, g.e23, g.e12, g.e24, g.e05, g.e35, g.e15, g.e45, g.e03, g.e01, g.e04, g.e13, g.e34, g.e14⟩)) (evalSlot45PN sd ⟨g.e25, g.e02, g.e24, g.e12, g.e23, g.e05, g.e45, g.e15, g.e35, g.e04, g.e01, g.e03, g.e14, g.e34, g.e13⟩)) (evalSlot45PN sd ⟨g.e34, g.e03, g.e13, g.e23, g.e35, g.e04, g.e14, g.e24, g.e45, g.e01, g.e02, g.e05, g.e12, g.e15, g.e25⟩)) (evalSlot45PN sd ⟨g.e34, g.e03, g.e23, g.e13, g.e35, g.e04, g.e24, g.e14, g.e45, g.e02, g.e01, g.e05, g.e12, g.e25, g.e15⟩)) (evalSlot45PN sd ⟨g.e34, g.e03, g.e35, g.e13, g.e23, g.e04, g.e45, g.e14, g.e24, g.e05, g.e01, g.e02, g.e15, g.e25, g.e12⟩)) (evalSlot45PN sd ⟨g.e35, g.e03, g.e13, g.e23, g.e34, g.e05, g.e15, g.e25, g.e45, g.e01, g.e02, g.e04, g.e12, g.e14, g.e24⟩)) (evalSlot45PN sd ⟨g.e35, g.e03, g.e23, g.e13, g.e34, g.e05, g.e25, g.e15, g.e45, g.e02, g.e01, g.e04, g.e12, g.e24, g.e14⟩)) (evalSlot45PN sd ⟨g.e35, g.e03, g.e34, g.e13, g.e23, g.e05, g.e45, g.e15, g.e25, g.e04, g.e01, g.e02, g.e14, g.e24, g.e12⟩)) (evalSlot45PN sd ⟨g.e45, g.e04, g.e14, g.e24, g.e34, g.e05, g.e15, g.e25, g.e35, g.e01, g.e02, g.e03, g.e12, g.e13, g.e23⟩)) (evalSlot45PN sd ⟨g.e45, g.e04, g.e24, g.e14, g.e34, g.e05, g.e25, g.e15, g.e35, g.e02, g.e01, g.e03, g.e12, g.e23, g.e13⟩)) (evalSlot45PN sd ⟨g.e45, g.e04, g.e34, g.e14, g.e24, g.e05, g.e35, g.e15, g.e25, g.e03, g.e01, g.e02, g.e13, g.e23, g.e12⟩)
def sum45DirectPN (sd : SliceData) (g : Graph6) : PN := PN.add (PN.add (sum45DirectPN_c0 sd g) (sum45DirectPN_c1 sd g)) (sum45DirectPN_c2 sd g)
def sum15DirectPN_c0 (sd : SliceData) (g : Graph6) : PN :=
  PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.add (PN.zero) (evalSlot15PN sd ⟨g.e01, g.e02, g.e03, g.e04, g.e05, g.e12, g.e13, g.e14, g.e15, g.e23, g.e24, g.e25, g.e34, g.e35, g.e45⟩)) (evalSlot15PN sd ⟨g.e01, g.e02, g.e04, g.e03, g.e05, g.e12, g.e14, g.e13, g.e15, g.e24, g.e23, g.e25, g.e34, g.e45, g.e35⟩)) (evalSlot15PN sd ⟨g.e01, g.e02, g.e05, g.e03, g.e04, g.e12, g.e15, g.e13, g.e14, g.e25, g.e23, g.e24, g.e35, g.e45, g.e34⟩)) (evalSlot15PN sd ⟨g.e01, g.e03, g.e04, g.e02, g.e05, g.e13, g.e14, g.e12, g.e15, g.e34, g.e23, g.e35, g.e24, g.e45, g.e25⟩)) (evalSlot15PN sd ⟨g.e01, g.e03, g.e05, g.e02, g.e04, g.e13, g.e15, g.e12, g.e14, g.e35, g.e23, g.e34, g.e25, g.e45, g.e24⟩)) (evalSlot15PN sd ⟨g.e01, g.e04, g.e05, g.e02, g.e03, g.e14, g.e15, g.e12, g.e13, g.e45, g.e24, g.e34, g.e25, g.e35, g.e23⟩)) (evalSlot15PN sd ⟨g.e02, g.e03, g.e04, g.e01, g.e05, g.e23, g.e24, g.e12, g.e25, g.e34, g.e13, g.e35, g.e14, g.e45, g.e15⟩)) (evalSlot15PN sd ⟨g.e02, g.e03, g.e05, g.e01, g.e04, g.e23, g.e25, g.e12, g.e24, g.e35, g.e13, g.e34, g.e15, g.e45, g.e14⟩)) (evalSlot15PN sd ⟨g.e02, g.e04, g.e05, g.e01, g.e03, g.e24, g.e25, g.e12, g.e23, g.e45, g.e14, g.e34, g.e15, g.e35, g.e13⟩)) (evalSlot15PN sd ⟨g.e03, g.e04, g.e05, g.e01, g.e02, g.e34, g.e35, g.e13, g.e23, g.e45, g.e14, g.e24, g.e15, g.e25, g.e12⟩)) (evalSlot15PN sd ⟨g.e12, g.e13, g.e14, g.e01, g.e15, g.e23, g.e24, g.e02, g.e25, g.e34, g.e03, g.e35, g.e04, g.e45, g.e05⟩)) (evalSlot15PN sd ⟨g.e12, g.e13, g.e15, g.e01, g.e14, g.e23, g.e25, g.e02, g.e24, g.e35, g.e03, g.e34, g.e05, g.e45, g.e04⟩)) (evalSlot15PN sd ⟨g.e12, g.e14, g.e15, g.e01, g.e13, g.e24, g.e25, g.e02, g.e23, g.e45, g.e04, g.e34, g.e05, g.e35, g.e03⟩)) (evalSlot15PN sd ⟨g.e13, g.e14, g.e15, g.e01, g.e12, g.e34, g.e35, g.e03, g.e23, g.e45, g.e04, g.e24, g.e05, g.e25, g.e02⟩)) (evalSlot15PN sd ⟨g.e23, g.e24, g.e25, g.e02, g.e12, g.e34, g.e35, g.e03, g.e13, g.e45, g.e04, g.e14, g.e05, g.e15, g.e01⟩)
def sum15DirectPN (sd : SliceData) (g : Graph6) : PN := sum15DirectPN_c0 sd g

def evalSlackPN (sd : SliceData) (g : Graph6) : PN :=
  PN.add (sum45DirectPN sd g) (sum15DirectPN sd g)

def checkSlackQ (sd : SliceData) (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    let s := evalSlackPN sd (canonG6P (lo + i))
    Nat.blt s.neg s.pos

end Erdos128Flag6

