module

@[expose] public section

namespace Erdos128Flag6

structure Graph6 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e05 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e15 : Bool
  e23 : Bool
  e24 : Bool
  e25 : Bool
  e34 : Bool
  e35 : Bool
  e45 : Bool
  deriving DecidableEq

@[inline] def beqB (a b : Bool) : Bool :=
  match a, b with | false, false | true, true => true | _, _ => false

@[inline] def Graph6.eqb (a b : Graph6) : Bool :=
  beqB a.e01 b.e01 && beqB a.e02 b.e02 && beqB a.e03 b.e03 && beqB a.e04 b.e04 && beqB a.e05 b.e05 &&
  beqB a.e12 b.e12 && beqB a.e13 b.e13 && beqB a.e14 b.e14 && beqB a.e15 b.e15 &&
  beqB a.e23 b.e23 && beqB a.e24 b.e24 && beqB a.e25 b.e25 &&
  beqB a.e34 b.e34 && beqB a.e35 b.e35 && beqB a.e45 b.e45

structure Perm6 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  deriving DecidableEq

structure Perm4 where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  deriving DecidableEq

structure Root4 where
  r01 : Bool
  r02 : Bool
  r03 : Bool
  r12 : Bool
  r13 : Bool
  r23 : Bool
  deriving DecidableEq

@[inline] def Root4.eqb (a b : Root4) : Bool :=
  beqB a.r01 b.r01 && beqB a.r02 b.r02 && beqB a.r03 b.r03 &&
  beqB a.r12 b.r12 && beqB a.r13 b.r13 && beqB a.r23 b.r23

@[inline] def adj6N (g : Graph6) (i j : Nat) : Bool :=
  match i, j with
  | 0, 1 | 1, 0 => g.e01 | 0, 2 | 2, 0 => g.e02 | 0, 3 | 3, 0 => g.e03
  | 0, 4 | 4, 0 => g.e04 | 0, 5 | 5, 0 => g.e05 | 1, 2 | 2, 1 => g.e12
  | 1, 3 | 3, 1 => g.e13 | 1, 4 | 4, 1 => g.e14 | 1, 5 | 5, 1 => g.e15
  | 2, 3 | 3, 2 => g.e23 | 2, 4 | 4, 2 => g.e24 | 2, 5 | 5, 2 => g.e25
  | 3, 4 | 4, 3 => g.e34 | 3, 5 | 5, 3 => g.e35 | 4, 5 | 5, 4 => g.e45
  | _, _ => false

@[inline] def permGraph6P (p : Perm6) (g : Graph6) : Graph6 :=
  ⟨adj6N g p.p0 p.p1, adj6N g p.p0 p.p2, adj6N g p.p0 p.p3, adj6N g p.p0 p.p4, adj6N g p.p0 p.p5,
   adj6N g p.p1 p.p2, adj6N g p.p1 p.p3, adj6N g p.p1 p.p4, adj6N g p.p1 p.p5,
   adj6N g p.p2 p.p3, adj6N g p.p2 p.p4, adj6N g p.p2 p.p5,
   adj6N g p.p3 p.p4, adj6N g p.p3 p.p5, adj6N g p.p4 p.p5⟩

@[inline] def Perm6.apply (p : Perm6) (i : Nat) : Nat :=
  match i with | 0 => p.p0 | 1 => p.p1 | 2 => p.p2 | 3 => p.p3 | 4 => p.p4 | _ => p.p5

@[inline] def Perm6.comp (p q : Perm6) : Perm6 :=
  ⟨p.apply q.p0, p.apply q.p1, p.apply q.p2, p.apply q.p3, p.apply q.p4, p.apply q.p5⟩

@[inline] def Perm6.isBij (p : Perm6) : Bool :=
  Nat.blt p.p0 6 && Nat.blt p.p1 6 && Nat.blt p.p2 6 && Nat.blt p.p3 6 && Nat.blt p.p4 6 && Nat.blt p.p5 6 &&
  !Nat.beq p.p0 p.p1 && !Nat.beq p.p0 p.p2 && !Nat.beq p.p0 p.p3 && !Nat.beq p.p0 p.p4 && !Nat.beq p.p0 p.p5 &&
  !Nat.beq p.p1 p.p2 && !Nat.beq p.p1 p.p3 && !Nat.beq p.p1 p.p4 && !Nat.beq p.p1 p.p5 &&
  !Nat.beq p.p2 p.p3 && !Nat.beq p.p2 p.p4 && !Nat.beq p.p2 p.p5 &&
  !Nat.beq p.p3 p.p4 && !Nat.beq p.p3 p.p5 && !Nat.beq p.p4 p.p5

@[inline] def Perm4.apply (q : Perm4) (i : Nat) : Nat :=
  match i with | 0 => q.q0 | 1 => q.q1 | 2 => q.q2 | _ => q.q3

@[inline] def Perm4.comp (p q : Perm4) : Perm4 :=
  ⟨p.apply q.q0, p.apply q.q1, p.apply q.q2, p.apply q.q3⟩

@[inline] def Perm4.isBij (q : Perm4) : Bool :=
  Nat.blt q.q0 4 && Nat.blt q.q1 4 && Nat.blt q.q2 4 && Nat.blt q.q3 4 &&
  !Nat.beq q.q0 q.q1 && !Nat.beq q.q0 q.q2 && !Nat.beq q.q0 q.q3 &&
  !Nat.beq q.q1 q.q2 && !Nat.beq q.q1 q.q3 && !Nat.beq q.q2 q.q3

@[inline] def isTF6 (g : Graph6) : Bool :=
  !(g.e01 && g.e02 && g.e12) && !(g.e01 && g.e03 && g.e13) && !(g.e01 && g.e04 && g.e14) && !(g.e01 && g.e05 && g.e15) &&
  !(g.e02 && g.e03 && g.e23) && !(g.e02 && g.e04 && g.e24) && !(g.e02 && g.e05 && g.e25) &&
  !(g.e03 && g.e04 && g.e34) && !(g.e03 && g.e05 && g.e35) && !(g.e04 && g.e05 && g.e45) &&
  !(g.e12 && g.e13 && g.e23) && !(g.e12 && g.e14 && g.e24) && !(g.e12 && g.e15 && g.e25) &&
  !(g.e13 && g.e14 && g.e34) && !(g.e13 && g.e15 && g.e35) && !(g.e14 && g.e15 && g.e45) &&
  !(g.e23 && g.e24 && g.e34) && !(g.e23 && g.e25 && g.e35) && !(g.e24 && g.e25 && g.e45) &&
  !(g.e34 && g.e35 && g.e45)

@[inline] def adjR4N (r : Root4) (i j : Nat) : Bool :=
  match i, j with
  | 0, 1 | 1, 0 => r.r01 | 0, 2 | 2, 0 => r.r02 | 0, 3 | 3, 0 => r.r03
  | 1, 2 | 2, 1 => r.r12 | 1, 3 | 3, 1 => r.r13 | 2, 3 | 3, 2 => r.r23
  | _, _ => false

@[inline] def permRoot4P (q : Perm4) (r : Root4) : Root4 :=
  ⟨adjR4N r q.q0 q.q1, adjR4N r q.q0 q.q2, adjR4N r q.q0 q.q3,
   adjR4N r q.q1 q.q2, adjR4N r q.q1 q.q3, adjR4N r q.q2 q.q3⟩

def root4Of (g : Graph6) : Root4 := ⟨g.e01, g.e02, g.e03, g.e12, g.e13, g.e23⟩

def isTFR4 (r : Root4) : Bool :=
  !(r.r01 && r.r02 && r.r12) && !(r.r01 && r.r03 && r.r13) &&
  !(r.r02 && r.r03 && r.r23) && !(r.r12 && r.r13 && r.r23)

@[inline] def bit (i k : Nat) : Bool := Nat.beq ((i / (2 ^ k)) % 2) 1
def mkD1 (i : Nat) : Graph6 := ⟨true,false,false,false,false,false,false,false,false,bit i 0,bit i 1,bit i 2,bit i 3,bit i 4,bit i 5⟩
def mkD2a (i : Nat) : Graph6 := ⟨true,true,false,false,false,false,false,false,false,bit i 0,bit i 1,bit i 2,bit i 3,bit i 4,bit i 5⟩
def mkD2b (i : Nat) : Graph6 := ⟨true,true,false,false,false,false,true,false,false,bit i 0,bit i 1,bit i 2,bit i 3,bit i 4,bit i 5⟩
def mkD3a (i : Nat) : Graph6 := ⟨true,true,true,false,false,false,false,bit i 0,bit i 1,false,bit i 2,bit i 3,bit i 4,bit i 5,false⟩
def mkD3b (i : Nat) : Graph6 := ⟨true,true,true,false,false,false,false,bit i 0,bit i 1,false,bit i 2,bit i 3,bit i 4,bit i 5,true⟩
def mkD4 (i : Nat) : Graph6 := ⟨true,true,true,true,false,false,false,false,bit i 0,false,false,bit i 1,false,bit i 2,bit i 3⟩
def mkR4 (i : Nat) : Root4 := ⟨bit i 0, bit i 1, bit i 2, bit i 3, bit i 4, bit i 5⟩

def canonG6P (i : Nat) : Graph6 :=
  (if Nat.ble i 18 then (if Nat.ble i 9 then (if Nat.ble i 4 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then ⟨false,false,false,false,false,false,false,false,false,false,false,false,false,false,false⟩ else ⟨false,false,false,false,false,false,false,false,false,false,false,false,false,false,true⟩) else ⟨false,false,false,false,false,false,false,false,false,false,false,true,true,false,false⟩) else (if Nat.ble i 3 then ⟨false,false,false,false,false,false,false,false,false,false,false,false,false,true,true⟩ else ⟨false,false,false,false,true,false,false,true,false,true,false,false,false,false,false⟩)) else (if Nat.ble i 7 then (if Nat.ble i 6 then (if Nat.ble i 5 then ⟨false,false,false,false,false,false,false,false,true,false,false,true,true,false,false⟩ else ⟨false,false,false,false,false,false,false,false,false,false,false,true,true,false,true⟩) else ⟨false,false,false,false,false,false,false,false,false,false,false,true,false,true,true⟩) else (if Nat.ble i 8 then ⟨false,false,false,false,true,false,false,false,true,false,true,false,true,false,false⟩ else ⟨false,false,false,false,true,false,false,false,true,false,false,true,true,false,false⟩))) else (if Nat.ble i 14 then (if Nat.ble i 12 then (if Nat.ble i 11 then (if Nat.ble i 10 then ⟨false,false,false,false,false,false,false,false,true,false,true,false,true,true,false⟩ else ⟨false,false,false,false,false,false,false,false,false,false,true,true,true,true,false⟩) else ⟨false,false,false,false,true,false,false,true,false,true,false,false,false,false,true⟩) else (if Nat.ble i 13 then ⟨false,false,false,false,false,false,false,false,true,false,false,true,true,false,true⟩ else ⟨false,false,false,false,false,false,false,false,true,false,false,true,false,true,true⟩)) else (if Nat.ble i 16 then (if Nat.ble i 15 then ⟨false,false,false,false,true,false,false,true,false,true,false,true,true,false,false⟩ else ⟨false,false,false,false,false,false,false,true,true,true,false,true,true,false,false⟩) else (if Nat.ble i 17 then ⟨false,false,false,false,true,false,false,false,true,false,true,false,true,true,false⟩ else ⟨true,false,false,false,false,false,false,false,false,false,true,true,true,true,false⟩)))) else (if Nat.ble i 28 then (if Nat.ble i 23 then (if Nat.ble i 21 then (if Nat.ble i 20 then (if Nat.ble i 19 then ⟨false,false,false,false,false,false,false,false,true,false,true,true,true,true,false⟩ else ⟨false,false,false,false,true,false,false,false,true,false,true,false,true,false,true⟩) else ⟨false,false,false,false,true,false,false,false,true,false,false,true,true,false,true⟩) else (if Nat.ble i 22 then ⟨false,false,false,false,true,false,false,true,false,true,false,false,false,true,true⟩ else ⟨false,false,false,false,true,false,false,false,true,false,false,true,false,true,true⟩)) else (if Nat.ble i 26 then (if Nat.ble i 25 then (if Nat.ble i 24 then ⟨false,false,false,true,true,false,true,false,true,true,true,false,false,false,false⟩ else ⟨false,false,false,false,true,false,false,true,true,true,false,true,true,false,false⟩) else ⟨false,false,true,false,false,false,false,true,true,false,true,true,false,true,false⟩) else (if Nat.ble i 27 then ⟨false,false,false,false,true,false,false,true,false,false,true,true,true,true,false⟩ else ⟨false,false,false,false,true,false,false,false,true,false,true,true,true,true,false⟩))) else (if Nat.ble i 33 then (if Nat.ble i 31 then (if Nat.ble i 30 then (if Nat.ble i 29 then ⟨false,false,false,false,false,false,false,true,true,false,true,true,true,true,false⟩ else ⟨false,false,false,false,true,false,false,true,false,true,false,true,true,false,true⟩) else ⟨false,false,false,true,true,false,false,true,true,true,false,true,true,false,false⟩) else (if Nat.ble i 32 then ⟨false,false,true,false,false,false,false,true,true,false,true,true,true,true,false⟩ else ⟨false,false,false,false,true,false,false,true,true,false,true,true,true,true,false⟩)) else (if Nat.ble i 35 then (if Nat.ble i 34 then ⟨false,false,true,false,true,true,false,false,true,false,true,false,true,false,true⟩ else ⟨false,false,false,true,true,true,true,false,false,false,true,true,true,true,false⟩) else (if Nat.ble i 36 then ⟨false,false,false,true,true,false,false,true,true,false,true,true,true,true,false⟩ else ⟨false,false,true,true,true,false,true,true,true,true,true,true,false,false,false⟩)))))
def perm45P (i : Nat) : Perm6 :=
  (if Nat.ble i 22 then (if Nat.ble i 11 then (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then ⟨0,1,2,3,4,5⟩ else ⟨0,1,2,4,3,5⟩) else ⟨0,1,2,5,3,4⟩) else (if Nat.ble i 4 then (if Nat.ble i 3 then ⟨0,2,1,3,4,5⟩ else ⟨0,2,1,4,3,5⟩) else ⟨0,2,1,5,3,4⟩)) else (if Nat.ble i 8 then (if Nat.ble i 7 then (if Nat.ble i 6 then ⟨0,3,1,2,4,5⟩ else ⟨0,3,1,4,2,5⟩) else ⟨0,3,1,5,2,4⟩) else (if Nat.ble i 10 then (if Nat.ble i 9 then ⟨0,4,1,2,3,5⟩ else ⟨0,4,1,3,2,5⟩) else ⟨0,4,1,5,2,3⟩))) else (if Nat.ble i 17 then (if Nat.ble i 14 then (if Nat.ble i 13 then (if Nat.ble i 12 then ⟨0,5,1,2,3,4⟩ else ⟨0,5,1,3,2,4⟩) else ⟨0,5,1,4,2,3⟩) else (if Nat.ble i 16 then (if Nat.ble i 15 then ⟨1,2,0,3,4,5⟩ else ⟨1,2,0,4,3,5⟩) else ⟨1,2,0,5,3,4⟩)) else (if Nat.ble i 20 then (if Nat.ble i 19 then (if Nat.ble i 18 then ⟨1,3,0,2,4,5⟩ else ⟨1,3,0,4,2,5⟩) else ⟨1,3,0,5,2,4⟩) else (if Nat.ble i 21 then ⟨1,4,0,2,3,5⟩ else ⟨1,4,0,3,2,5⟩)))) else (if Nat.ble i 33 then (if Nat.ble i 28 then (if Nat.ble i 25 then (if Nat.ble i 24 then (if Nat.ble i 23 then ⟨1,4,0,5,2,3⟩ else ⟨1,5,0,2,3,4⟩) else ⟨1,5,0,3,2,4⟩) else (if Nat.ble i 27 then (if Nat.ble i 26 then ⟨1,5,0,4,2,3⟩ else ⟨2,3,0,1,4,5⟩) else ⟨2,3,0,4,1,5⟩)) else (if Nat.ble i 31 then (if Nat.ble i 30 then (if Nat.ble i 29 then ⟨2,3,0,5,1,4⟩ else ⟨2,4,0,1,3,5⟩) else ⟨2,4,0,3,1,5⟩) else (if Nat.ble i 32 then ⟨2,4,0,5,1,3⟩ else ⟨2,5,0,1,3,4⟩))) else (if Nat.ble i 39 then (if Nat.ble i 36 then (if Nat.ble i 35 then (if Nat.ble i 34 then ⟨2,5,0,3,1,4⟩ else ⟨2,5,0,4,1,3⟩) else ⟨3,4,0,1,2,5⟩) else (if Nat.ble i 38 then (if Nat.ble i 37 then ⟨3,4,0,2,1,5⟩ else ⟨3,4,0,5,1,2⟩) else ⟨3,5,0,1,2,4⟩)) else (if Nat.ble i 42 then (if Nat.ble i 41 then (if Nat.ble i 40 then ⟨3,5,0,2,1,4⟩ else ⟨3,5,0,4,1,2⟩) else ⟨4,5,0,1,2,3⟩) else (if Nat.ble i 43 then ⟨4,5,0,2,1,3⟩ else ⟨4,5,0,3,1,2⟩)))))
def permH16P (i : Nat) : Perm6 :=
  (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then ⟨0,1,2,3,4,5⟩ else ⟨0,1,4,5,2,3⟩) else (if Nat.ble i 2 then ⟨0,1,2,3,5,4⟩ else ⟨0,1,5,4,2,3⟩)) else (if Nat.ble i 5 then (if Nat.ble i 4 then ⟨0,1,3,2,4,5⟩ else ⟨0,1,4,5,3,2⟩) else (if Nat.ble i 6 then ⟨0,1,3,2,5,4⟩ else ⟨0,1,5,4,3,2⟩))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then ⟨1,0,2,3,4,5⟩ else ⟨1,0,4,5,2,3⟩) else (if Nat.ble i 10 then ⟨1,0,2,3,5,4⟩ else ⟨1,0,5,4,2,3⟩)) else (if Nat.ble i 13 then (if Nat.ble i 12 then ⟨1,0,3,2,4,5⟩ else ⟨1,0,4,5,3,2⟩) else (if Nat.ble i 14 then ⟨1,0,3,2,5,4⟩ else ⟨1,0,5,4,3,2⟩))))
def perm15P (i : Nat) : Perm6 :=
  (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then ⟨0,1,2,3,4,5⟩ else ⟨0,1,2,4,3,5⟩) else (if Nat.ble i 2 then ⟨0,1,2,5,3,4⟩ else ⟨0,1,3,4,2,5⟩)) else (if Nat.ble i 5 then (if Nat.ble i 4 then ⟨0,1,3,5,2,4⟩ else ⟨0,1,4,5,2,3⟩) else (if Nat.ble i 6 then ⟨0,2,3,4,1,5⟩ else ⟨0,2,3,5,1,4⟩))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then ⟨0,2,4,5,1,3⟩ else ⟨0,3,4,5,1,2⟩) else (if Nat.ble i 10 then ⟨1,2,3,4,0,5⟩ else ⟨1,2,3,5,0,4⟩)) else (if Nat.ble i 13 then (if Nat.ble i 12 then ⟨1,2,4,5,0,3⟩ else ⟨1,3,4,5,0,2⟩) else ⟨2,3,4,5,0,1⟩)))
def perm4P (i : Nat) : Perm4 :=
  (if Nat.ble i 11 then (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then ⟨0,1,2,3⟩ else ⟨0,1,3,2⟩) else ⟨0,2,1,3⟩) else (if Nat.ble i 4 then (if Nat.ble i 3 then ⟨0,2,3,1⟩ else ⟨0,3,1,2⟩) else ⟨0,3,2,1⟩)) else (if Nat.ble i 8 then (if Nat.ble i 7 then (if Nat.ble i 6 then ⟨1,0,2,3⟩ else ⟨1,0,3,2⟩) else ⟨1,2,0,3⟩) else (if Nat.ble i 10 then (if Nat.ble i 9 then ⟨1,2,3,0⟩ else ⟨1,3,0,2⟩) else ⟨1,3,2,0⟩))) else (if Nat.ble i 17 then (if Nat.ble i 14 then (if Nat.ble i 13 then (if Nat.ble i 12 then ⟨2,0,1,3⟩ else ⟨2,0,3,1⟩) else ⟨2,1,0,3⟩) else (if Nat.ble i 16 then (if Nat.ble i 15 then ⟨2,1,3,0⟩ else ⟨2,3,0,1⟩) else ⟨2,3,1,0⟩)) else (if Nat.ble i 20 then (if Nat.ble i 19 then (if Nat.ble i 18 then ⟨3,0,1,2⟩ else ⟨3,0,2,1⟩) else ⟨3,1,0,2⟩) else (if Nat.ble i 22 then (if Nat.ble i 21 then ⟨3,1,2,0⟩ else ⟨3,2,0,1⟩) else ⟨3,2,1,0⟩))))
def nbhdPerm0P (m : Nat) : Perm6 :=
  (if Nat.ble m 15 then (if Nat.ble m 7 then (if Nat.ble m 3 then (if Nat.ble m 1 then (if Nat.ble m 0 then ⟨0,1,2,3,4,5⟩ else ⟨0,1,2,3,4,5⟩) else (if Nat.ble m 2 then ⟨0,2,1,3,4,5⟩ else ⟨0,1,2,3,4,5⟩)) else (if Nat.ble m 5 then (if Nat.ble m 4 then ⟨0,3,1,2,4,5⟩ else ⟨0,1,3,2,4,5⟩) else (if Nat.ble m 6 then ⟨0,2,3,1,4,5⟩ else ⟨0,1,2,3,4,5⟩))) else (if Nat.ble m 11 then (if Nat.ble m 9 then (if Nat.ble m 8 then ⟨0,4,1,2,3,5⟩ else ⟨0,1,4,2,3,5⟩) else (if Nat.ble m 10 then ⟨0,2,4,1,3,5⟩ else ⟨0,1,2,4,3,5⟩)) else (if Nat.ble m 13 then (if Nat.ble m 12 then ⟨0,3,4,1,2,5⟩ else ⟨0,1,3,4,2,5⟩) else (if Nat.ble m 14 then ⟨0,2,3,4,1,5⟩ else ⟨0,1,2,3,4,5⟩)))) else (if Nat.ble m 23 then (if Nat.ble m 19 then (if Nat.ble m 17 then (if Nat.ble m 16 then ⟨0,5,1,2,3,4⟩ else ⟨0,1,5,2,3,4⟩) else (if Nat.ble m 18 then ⟨0,2,5,1,3,4⟩ else ⟨0,1,2,5,3,4⟩)) else (if Nat.ble m 21 then (if Nat.ble m 20 then ⟨0,3,5,1,2,4⟩ else ⟨0,1,3,5,2,4⟩) else (if Nat.ble m 22 then ⟨0,2,3,5,1,4⟩ else ⟨0,1,2,3,5,4⟩))) else (if Nat.ble m 27 then (if Nat.ble m 25 then (if Nat.ble m 24 then ⟨0,4,5,1,2,3⟩ else ⟨0,1,4,5,2,3⟩) else (if Nat.ble m 26 then ⟨0,2,4,5,1,3⟩ else ⟨0,1,2,4,5,3⟩)) else (if Nat.ble m 29 then (if Nat.ble m 28 then ⟨0,3,4,5,1,2⟩ else ⟨0,1,3,4,5,2⟩) else (if Nat.ble m 30 then ⟨0,2,3,4,5,1⟩ else ⟨0,1,2,3,4,5⟩)))))
def root4TargetP (b : Nat) : Root4 :=
  (if Nat.ble b 3 then (if Nat.ble b 1 then (if Nat.ble b 0 then ⟨false,false,false,false,false,false⟩ else ⟨true,false,false,false,false,false⟩) else (if Nat.ble b 2 then ⟨true,false,false,false,false,true⟩ else ⟨true,false,false,true,false,false⟩)) else (if Nat.ble b 5 then (if Nat.ble b 4 then ⟨true,true,true,false,false,false⟩ else ⟨true,false,false,true,false,true⟩) else ⟨true,false,true,true,false,true⟩))
def canonR4InfoP (m : Nat) : Nat × Nat :=
  (if Nat.ble m 31 then (if Nat.ble m 15 then (if Nat.ble m 7 then (if Nat.ble m 3 then (if Nat.ble m 1 then (if Nat.ble m 0 then (0,0) else (1,0)) else (if Nat.ble m 2 then (1,2) else (3,6))) else (if Nat.ble m 5 then (if Nat.ble m 4 then (1,4) else (3,7)) else (if Nat.ble m 6 then (3,13) else (4,0)))) else (if Nat.ble m 11 then (if Nat.ble m 9 then (if Nat.ble m 8 then (1,8) else (3,0)) else (if Nat.ble m 10 then (3,2) else (0,0))) else (if Nat.ble m 13 then (if Nat.ble m 12 then (2,4) else (5,14)) else (if Nat.ble m 14 then (5,8) else (0,0))))) else (if Nat.ble m 23 then (if Nat.ble m 19 then (if Nat.ble m 17 then (if Nat.ble m 16 then (1,10) else (3,1)) else (if Nat.ble m 18 then (2,2) else (5,12))) else (if Nat.ble m 21 then (if Nat.ble m 20 then (3,4) else (0,0)) else (if Nat.ble m 22 then (5,10) else (0,0)))) else (if Nat.ble m 27 then (if Nat.ble m 25 then (if Nat.ble m 24 then (3,15) else (4,6)) else (if Nat.ble m 26 then (5,2) else (0,0))) else (if Nat.ble m 29 then (if Nat.ble m 28 then (5,4) else (0,0)) else (if Nat.ble m 30 then (6,2) else (0,0)))))) else (if Nat.ble m 47 then (if Nat.ble m 39 then (if Nat.ble m 35 then (if Nat.ble m 33 then (if Nat.ble m 32 then (1,16) else (2,0)) else (if Nat.ble m 34 then (3,3) else (5,6))) else (if Nat.ble m 37 then (if Nat.ble m 36 then (3,5) else (5,7)) else (if Nat.ble m 38 then (0,0) else (0,0)))) else (if Nat.ble m 43 then (if Nat.ble m 41 then (if Nat.ble m 40 then (3,9) else (5,0)) else (if Nat.ble m 42 then (4,12) else (0,0))) else (if Nat.ble m 45 then (if Nat.ble m 44 then (5,5) else (6,0)) else (if Nat.ble m 46 then (0,0) else (0,0))))) else (if Nat.ble m 55 then (if Nat.ble m 51 then (if Nat.ble m 49 then (if Nat.ble m 48 then (3,11) else (5,1)) else (if Nat.ble m 50 then (5,3) else (6,1))) else (if Nat.ble m 53 then (if Nat.ble m 52 then (4,18) else (0,0)) else (if Nat.ble m 54 then (0,0) else (0,0)))) else (if Nat.ble m 59 then (if Nat.ble m 57 then (if Nat.ble m 56 then (0,0) else (0,0)) else (if Nat.ble m 58 then (0,0) else (0,0))) else (if Nat.ble m 61 then (if Nat.ble m 60 then (0,0) else (0,0)) else (if Nat.ble m 62 then (0,0) else (0,0)))))))
def autR4IdxList (b : Nat) : List Nat :=
  (if Nat.ble b 3 then (if Nat.ble b 1 then (if Nat.ble b 0 then [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] else [0,1,6,7]) else (if Nat.ble b 2 then [0,1,6,7,16,17,22,23] else [0,14])) else (if Nat.ble b 5 then (if Nat.ble b 4 then [0,1,2,3,4,5] else [0,23]) else [0,5,7,9,14,16,18,23]))

def checkZip (mkG : Nat → Graph6) : Nat → List (Perm6 × Nat) → Bool
  | _, [] => true
  | i, (p, idx) :: rest =>
    let g := mkG i
    ((!isTF6 g) || (p.isBij && Nat.blt idx 38 && (permGraph6P p g).eqb (canonG6P idx))) && checkZip mkG (i + 1) rest

def witD1 : List (Perm6 × Nat) := [(⟨2,3,4,5,0,1⟩,1),(⟨4,5,0,2,3,1⟩,2),(⟨3,5,0,2,4,1⟩,2),(⟨5,3,4,0,1,2⟩,5),(⟨3,4,0,2,5,1⟩,2),(⟨4,3,5,0,1,2⟩,5),(⟨3,4,5,0,1,2⟩,5),(⟨3,4,5,0,1,2⟩,9),(⟨2,5,0,3,4,1⟩,2),(⟨5,2,4,0,1,3⟩,5),(⟨5,2,3,0,1,4⟩,5),(⟨0,1,2,3,4,5⟩,0),(⟨0,2,3,4,5,1⟩,4),(⟨4,5,0,1,2,3⟩,12),(⟨3,5,0,1,2,4⟩,12),(⟨0,1,2,3,4,5⟩,0),(⟨2,4,0,3,5,1⟩,2),(⟨4,2,5,0,1,3⟩,5),(⟨0,2,3,5,4,1⟩,4),(⟨4,5,0,1,3,2⟩,12),(⟨4,2,3,0,1,5⟩,5),(⟨0,1,2,3,4,5⟩,0),(⟨3,4,0,1,2,5⟩,12),(⟨0,1,2,3,4,5⟩,0),(⟨2,4,5,0,1,3⟩,5),(⟨2,4,5,0,1,3⟩,9),(⟨2,5,0,1,3,4⟩,12),(⟨0,1,2,3,4,5⟩,0),(⟨2,4,0,1,3,5⟩,12),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,18),(⟨0,1,2,3,4,5⟩,0),(⟨2,3,0,4,5,1⟩,2),(⟨0,2,4,5,3,1⟩,4),(⟨3,2,5,0,1,4⟩,5),(⟨3,5,0,1,4,2⟩,12),(⟨3,2,4,0,1,5⟩,5),(⟨3,4,0,1,5,2⟩,12),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨2,3,5,0,1,4⟩,5),(⟨2,5,0,1,4,3⟩,12),(⟨2,3,5,0,1,4⟩,9),(⟨0,1,2,3,4,5⟩,0),(⟨2,3,0,1,4,5⟩,12),(⟨0,1,2,4,3,5⟩,18),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨2,3,4,0,1,5⟩,5),(⟨2,4,0,1,5,3⟩,12),(⟨2,3,0,1,5,4⟩,12),(⟨0,1,2,5,3,4⟩,18),(⟨2,3,4,0,1,5⟩,9),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0)]
def witD2a : List (Perm6 × Nat) := [(⟨3,4,5,1,2,0⟩,3),(⟨4,5,1,3,2,0⟩,6),(⟨3,5,1,4,2,0⟩,6),(⟨5,3,4,1,0,2⟩,13),(⟨3,4,1,5,2,0⟩,6),(⟨4,3,5,1,0,2⟩,13),(⟨3,4,5,1,0,2⟩,13),(⟨3,4,5,1,0,2⟩,21),(⟨5,1,2,3,4,0⟩,5),(⟨5,1,4,2,3,0⟩,10),(⟨5,1,3,2,4,0⟩,10),(⟨0,1,2,3,4,5⟩,0),(⟨1,5,3,4,2,0⟩,12),(⟨5,1,4,3,0,2⟩,22),(⟨5,1,3,4,0,2⟩,22),(⟨0,1,2,3,4,5⟩,0),(⟨4,1,2,3,5,0⟩,5),(⟨4,1,5,2,3,0⟩,10),(⟨1,4,3,5,2,0⟩,12),(⟨4,1,5,3,0,2⟩,22),(⟨4,1,3,2,5,0⟩,10),(⟨0,1,2,3,4,5⟩,0),(⟨4,1,3,5,0,2⟩,22),(⟨0,1,2,3,4,5⟩,0),(⟨1,2,4,5,3,0⟩,8),(⟨4,5,1,2,0,3⟩,17),(⟨1,5,2,4,3,0⟩,15),(⟨0,1,2,3,4,5⟩,0),(⟨1,4,2,5,3,0⟩,15),(⟨0,1,2,3,4,5⟩,0),(⟨1,4,5,0,3,2⟩,26),(⟨0,1,2,3,4,5⟩,0),(⟨3,1,2,4,5,0⟩,5),(⟨1,3,4,5,2,0⟩,12),(⟨3,1,5,2,4,0⟩,10),(⟨3,1,5,4,0,2⟩,22),(⟨3,1,4,2,5,0⟩,10),(⟨3,1,4,5,0,2⟩,22),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨1,2,3,5,4,0⟩,8),(⟨1,5,2,3,4,0⟩,15),(⟨3,5,1,2,0,4⟩,17),(⟨0,1,2,3,4,5⟩,0),(⟨1,3,2,5,4,0⟩,15),(⟨1,3,5,0,4,2⟩,26),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨1,2,3,4,5,0⟩,8),(⟨1,4,2,3,5,0⟩,15),(⟨1,3,2,4,5,0⟩,15),(⟨1,3,4,0,5,2⟩,26),(⟨3,4,1,2,0,5⟩,17),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0)]
def witD2b : List (Perm6 × Nat) := [(⟨4,5,2,3,1,0⟩,6),(⟨4,5,0,3,1,2⟩,11),(⟨5,3,4,0,2,1⟩,10),(⟨5,4,0,3,1,2⟩,19),(⟨4,3,5,0,2,1⟩,10),(⟨4,5,0,3,1,2⟩,19),(⟨4,5,3,0,1,2⟩,17),(⟨4,5,0,3,1,2⟩,28),(⟨5,2,4,1,3,0⟩,10),(⟨5,4,1,2,0,3⟩,19),(⟨5,0,3,4,2,1⟩,16),(⟨0,1,2,3,4,5⟩,0),(⟨4,5,1,0,2,3⟩,15),(⟨4,5,1,0,2,3⟩,30),(⟨5,0,4,3,1,2⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨4,2,5,1,3,0⟩,10),(⟨4,5,1,2,0,3⟩,19),(⟨4,5,0,1,3,2⟩,15),(⟨4,5,0,1,3,2⟩,30),(⟨4,0,3,5,2,1⟩,16),(⟨0,1,2,3,4,5⟩,0),(⟨4,0,5,3,1,2⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨4,5,2,1,0,3⟩,17),(⟨4,5,1,2,0,3⟩,28),(⟨5,1,4,2,0,3⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨4,1,5,2,0,3⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨4,5,0,1,3,2⟩,31),(⟨0,1,2,3,4,5⟩,0),(⟨2,3,4,5,1,0⟩,12),(⟨4,5,0,3,1,2⟩,18),(⟨3,5,0,2,4,1⟩,15),(⟨5,0,3,4,1,2⟩,26),(⟨3,4,0,2,5,1⟩,15),(⟨4,0,3,5,1,2⟩,26),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨2,5,1,3,4,0⟩,15),(⟨5,1,2,4,0,3⟩,26),(⟨5,2,3,1,0,4⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨0,3,5,4,2,1⟩,24),(⟨0,5,4,1,3,2⟩,34),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨2,4,1,3,5,0⟩,15),(⟨4,1,2,5,0,3⟩,26),(⟨0,3,4,5,2,1⟩,24),(⟨0,4,5,1,3,2⟩,34),(⟨4,2,3,1,0,5⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0)]
def witD3a : List (Perm6 × Nat) := [(⟨4,5,1,2,3,0⟩,7),(⟨5,2,3,4,1,0⟩,13),(⟨4,2,3,5,1,0⟩,13),(⟨2,3,4,5,1,0⟩,20),(⟨5,1,3,4,2,0⟩,13),(⟨5,3,1,2,4,0⟩,19),(⟨3,4,5,1,2,0⟩,22),(⟨3,5,2,4,1,0⟩,30),(⟨4,1,3,5,2,0⟩,13),(⟨3,4,5,2,1,0⟩,22),(⟨4,3,1,2,5,0⟩,19),(⟨3,4,2,5,1,0⟩,30),(⟨1,3,4,5,2,0⟩,20),(⟨3,5,1,4,2,0⟩,30),(⟨3,4,1,5,2,0⟩,30),(⟨3,4,5,0,1,2⟩,32),(⟨5,1,2,4,3,0⟩,13),(⟨5,2,1,3,4,0⟩,19),(⟨2,4,5,1,3,0⟩,22),(⟨2,5,3,4,1,0⟩,30),(⟨5,1,2,3,4,0⟩,19),(⟨5,1,2,3,0,4⟩,29),(⟨5,2,3,1,4,0⟩,26),(⟨5,2,3,1,0,4⟩,32),(⟨1,4,5,2,3,0⟩,22),(⟨5,1,3,2,4,0⟩,26),(⟨4,1,2,3,5,0⟩,26),(⟨2,3,4,5,1,0⟩,34),(⟨1,5,3,4,2,0⟩,30),(⟨5,1,3,2,0,4⟩,32),(⟨1,3,4,5,2,0⟩,34),(⟨3,5,1,2,0,4⟩,35),(⟨4,1,2,5,3,0⟩,13),(⟨2,4,5,3,1,0⟩,22),(⟨4,2,1,3,5,0⟩,19),(⟨2,4,3,5,1,0⟩,30),(⟨1,4,5,3,2,0⟩,22),(⟨5,1,2,3,4,0⟩,26),(⟨4,1,3,2,5,0⟩,26),(⟨2,3,5,4,1,0⟩,34),(⟨4,1,2,3,5,0⟩,19),(⟨4,2,3,1,5,0⟩,26),(⟨4,1,2,3,0,5⟩,29),(⟨4,2,3,1,0,5⟩,32),(⟨1,4,3,5,2,0⟩,30),(⟨1,3,5,4,2,0⟩,34),(⟨4,1,3,2,0,5⟩,32),(⟨3,4,1,2,0,5⟩,35),(⟨1,2,4,5,3,0⟩,20),(⟨2,5,1,4,3,0⟩,30),(⟨2,4,1,5,3,0⟩,30),(⟨2,4,5,0,1,3⟩,32),(⟨1,5,2,4,3,0⟩,30),(⟨5,1,2,3,0,4⟩,32),(⟨1,2,4,5,3,0⟩,34),(⟨2,5,1,3,0,4⟩,35),(⟨1,4,2,5,3,0⟩,30),(⟨1,2,5,4,3,0⟩,34),(⟨4,1,2,3,0,5⟩,32),(⟨2,4,1,3,0,5⟩,35),(⟨1,4,5,0,2,3⟩,32),(⟨1,5,2,3,0,4⟩,35),(⟨1,4,2,3,0,5⟩,35),(⟨0,4,5,1,2,3⟩,37)]
def witD3b : List (Perm6 × Nat) := [(⟨1,2,3,4,5,0⟩,9),(⟨2,3,5,1,4,0⟩,17),(⟨2,3,4,1,5,0⟩,17),(⟨0,1,2,3,4,5⟩,0),(⟨1,3,5,2,4,0⟩,17),(⟨3,5,1,2,4,0⟩,27),(⟨3,1,2,4,5,0⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨1,3,4,2,5,0⟩,17),(⟨3,1,2,5,4,0⟩,25),(⟨3,4,1,2,5,0⟩,27),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨1,2,5,3,4,0⟩,17),(⟨2,5,1,3,4,0⟩,27),(⟨2,1,3,4,5,0⟩,25),(⟨0,1,2,3,4,5⟩,0),(⟨1,5,2,3,4,0⟩,27),(⟨5,1,2,3,0,4⟩,33),(⟨2,3,1,5,4,0⟩,31),(⟨0,1,2,3,4,5⟩,0),(⟨1,2,3,4,5,0⟩,25),(⟨1,3,2,5,4,0⟩,31),(⟨1,2,3,4,5,0⟩,31),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨1,2,4,3,5,0⟩,17),(⟨2,1,3,5,4,0⟩,25),(⟨2,4,1,3,5,0⟩,27),(⟨0,1,2,3,4,5⟩,0),(⟨1,2,3,5,4,0⟩,25),(⟨1,2,3,5,4,0⟩,31),(⟨1,3,2,4,5,0⟩,31),(⟨0,1,2,3,4,5⟩,0),(⟨1,4,2,3,5,0⟩,27),(⟨2,3,1,4,5,0⟩,31),(⟨4,1,2,3,0,5⟩,33),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0),(⟨0,1,2,3,4,5⟩,0)]
def witD4 : List (Perm6 × Nat) := [(⟨5,1,2,3,4,0⟩,14),(⟨2,3,4,5,1,0⟩,21),(⟨1,3,4,5,2,0⟩,21),(⟨3,4,1,2,5,0⟩,28),(⟨1,2,4,5,3,0⟩,21),(⟨2,4,1,3,5,0⟩,28),(⟨1,4,2,3,5,0⟩,28),(⟨4,1,2,3,5,0⟩,33),(⟨1,2,3,5,4,0⟩,21),(⟨2,3,1,4,5,0⟩,28),(⟨1,3,2,4,5,0⟩,28),(⟨3,1,2,4,5,0⟩,33),(⟨1,2,3,4,5,0⟩,28),(⟨2,1,3,4,5,0⟩,33),(⟨1,2,3,4,5,0⟩,33),(⟨1,2,3,4,0,5⟩,36)]

theorem t_d1 : checkZip mkD1 0 witD1 = true := by decide
theorem t_d2a : checkZip mkD2a 0 witD2a = true := by decide
theorem t_d2b : checkZip mkD2b 0 witD2b = true := by decide
theorem t_d3a : checkZip mkD3a 0 witD3a = true := by decide
theorem t_d3b : checkZip mkD3b 0 witD3b = true := by decide
theorem t_d4 : checkZip mkD4 0 witD4 = true := by decide

theorem nbhdPerm0P_bij : (List.range 32).all (fun m => (nbhdPerm0P m).isBij && Nat.beq (nbhdPerm0P m).p0 0) = true := by decide
theorem perm45P_bij : (List.range 45).all (fun k => (perm45P k).isBij) = true := by decide
theorem permH16P_bij : (List.range 16).all (fun h => (permH16P h).isBij) = true := by decide
theorem perm15P_bij : (List.range 15).all (fun k => (perm15P k).isBij) = true := by decide
theorem perm4P_bij : (List.range 24).all (fun q => (perm4P q).isBij) = true := by decide

def invH16P (p : Perm6) : Nat :=
  let s01 := if Nat.blt p.p0 p.p1 then 0 else 8
  let sb := Nat.blt (if Nat.blt p.p4 p.p5 then p.p4 else p.p5) (if Nat.blt p.p2 p.p3 then p.p2 else p.p3)
  let s23 := if (if sb then Nat.blt p.p4 p.p5 else Nat.blt p.p2 p.p3) then 0 else 4
  let s45 := if (if sb then Nat.blt p.p2 p.p3 else Nat.blt p.p4 p.p5) then 0 else 2
  s01 + s23 + s45 + (if sb then 1 else 0)

theorem t_perm45_ord : (List.range 45).all (fun k =>
    let p := perm45P k
    Nat.blt p.p0 p.p1 && Nat.blt p.p2 p.p3 && Nat.blt p.p4 p.p5 && Nat.blt p.p2 p.p4) = true := by decide

theorem t_perm45_nodup : (List.range 45).all (fun k =>
    let p := perm45P k
    (List.range 45).all (fun j => Nat.beq k j ||
      !(Nat.beq p.p0 (perm45P j).p0 && Nat.beq p.p1 (perm45P j).p1 &&
        Nat.beq p.p2 (perm45P j).p2 && Nat.beq p.p3 (perm45P j).p3 &&
        Nat.beq p.p4 (perm45P j).p4 && Nat.beq p.p5 (perm45P j).p5))) = true := by decide

theorem t_permH16_inv : (List.range 16).all (fun h => Nat.beq (invH16P (permH16P h)) h) = true := by decide

def p4Idx (a b c : Nat) : Nat :=
  let c1 := (if Nat.blt a b then b - 1 else b)
  let c2 := (if Nat.blt a c then 1 else 0) + (if Nat.blt b c then 1 else 0)
  a * 6 + c1 * 2 + (c - c2)

theorem t_perm4_inv : (List.range 24).all (fun qi =>
    let q := perm4P qi
    Nat.beq (p4Idx q.q0 q.q1 q.q2) qi) = true := by decide

def invK15P (r0 r1 : Nat) : Nat :=
  match r0, r1 with
  | 4, 5 => 0 | 3, 5 => 1 | 3, 4 => 2 | 2, 5 => 3 | 2, 4 => 4
  | 2, 3 => 5 | 1, 5 => 6 | 1, 4 => 7 | 1, 3 => 8 | 1, 2 => 9
  | 0, 5 => 10 | 0, 4 => 11 | 0, 3 => 12 | 0, 2 => 13 | _, _ => 14

theorem t_perm15_inv : (List.range 15).all (fun k =>
    let p := perm15P k
    Nat.blt p.p4 p.p5 && Nat.beq (invK15P p.p4 p.p5) k) = true := by decide

theorem t_r4_canon : (List.range 64).all (fun m =>
    let r := mkR4 m
    let info := canonR4InfoP m
    (!isTFR4 r) || (Nat.blt info.1 7 && Nat.blt info.2 24 && (permRoot4P (perm4P info.2) r).eqb (root4TargetP info.1))) = true := by decide

theorem t_r4_aut_char : (List.range 7).all (fun c =>
    let rc := root4TargetP c
    (List.range 24).all (fun qi =>
      let r' := permRoot4P (perm4P qi) rc
      (List.range 7).all (fun b =>
        beqB (r'.eqb (root4TargetP b)) (Nat.beq c b && (autR4IdxList b).elem qi)))) = true := by decide

theorem t_r4_aut_bounds : (List.range 7).all (fun b =>
    (autR4IdxList b).all (fun qi => Nat.blt qi 24)) = true := by decide

def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && listNodupNat xs

theorem t_r4_aut_nodup : (List.range 7).all (fun b => listNodupNat (autR4IdxList b)) = true := by decide

end Erdos128Flag6

