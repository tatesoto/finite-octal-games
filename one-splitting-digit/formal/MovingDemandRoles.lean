import MovingPartnerMarks

/-! Role projection for the full background certificate in Appendix C.
χ is a test functional, not a change of the physical addresses. -/
namespace Moving.Addr.Demand
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

inductive Role where
  | C
  | O
  | W
  | V
  | Q
  | M
  | D
  | H
  | G
  | J
  | I
  | N
  | Xp
  | Xa
  | Xs
  | Yz
  | Yp
  | Ys
  | pM
  | LD
  | pLD
  | LH
  | pLH
  | LG
  | pLG
  | LV
  | pLV
  | LC
  | pLC
  | pJ
  | pI
  | pXp
  | FYz
  | FFYz
  | pFFYz
  | Tp
  | Uz
  | pXa
  | FYp
  | FFYp
  | pFFYp
  | Ta
  | Up
  | pXs
  | FYs
  | FFYs
  | pFFYs
  | Ts
  | Us
  | FO
  | FFO
  | pFFO
  | pW
  | WW
  | E
  | A
  | P
  | Z
  | Ka
  | Ba
  | Ks
  | Bs
  | UV
  | RR
  | S0
  | R0
  | S1
  | R1
deriving DecidableEq, Repr

structure Reading where
  phi : Int
  test : Int
  base : Int
  labels : List Nat
  lead : Nat
  early : Bool
deriving Repr

def info : Role → Reading
  | .C => ⟨3600,3600,1,[8],3,true⟩
  | .O => ⟨2400,2400,1,[12],5,true⟩
  | .W => ⟨1830,1830,0,[4],2,true⟩
  | .V => ⟨2710,2710,1,[8],3,true⟩
  | .Q => ⟨16670,16670,0,[5],0,true⟩
  | .M => ⟨5150,5150,1,[5],1,true⟩
  | .D => ⟨9674,9674,1,[9],3,true⟩
  | .H => ⟨6650,6650,1,[8],3,true⟩
  | .G => ⟨7560,7560,1,[8],3,true⟩
  | .J => ⟨7220,7220,0,[8],2,true⟩
  | .I => ⟨5109,5109,0,[8],2,true⟩
  | .N => ⟨16670,16670,0,[4],0,true⟩
  | .Xp => ⟨3100,3100,0,[8,11],2,false⟩
  | .Xa => ⟨3100,3101,0,[8,11],2,false⟩
  | .Xs => ⟨2860,2860,0,[8,11],2,false⟩
  | .Yz => ⟨2663,2664,1,[8,11],5,false⟩
  | .Yp => ⟨2663,2663,1,[8,11],5,false⟩
  | .Ys => ⟨2960,2960,1,[8,11],5,false⟩
  | .pM => ⟨-26520,-26520,0,[4],0,true⟩
  | .LD => ⟨-10476,-10476,1,[4],1,true⟩
  | .pLD => ⟨-42146,-42146,0,[4],0,true⟩
  | .LH => ⟨-13500,-13500,1,[4],1,true⟩
  | .pLH => ⟨-45170,-45170,0,[4],0,true⟩
  | .LG => ⟨-12590,-12590,1,[4],1,true⟩
  | .pLG => ⟨-44260,-44260,0,[4],0,true⟩
  | .LV => ⟨-17440,-17440,1,[4],1,true⟩
  | .pLV => ⟨-49110,-49110,0,[4],0,true⟩
  | .LC => ⟨-16550,-16550,1,[4],1,true⟩
  | .pLC => ⟨-48220,-48220,0,[4],0,true⟩
  | .pJ => ⟨2696,2696,0,[4],0,true⟩
  | .pI => ⟨585,585,0,[4],0,true⟩
  | .pXp => ⟨-1424,-1424,0,[4],0,true⟩
  | .FYz => ⟨-29007,-29006,0,[4],4,false⟩
  | .FFYz => ⟨-33531,-33530,0,[4],2,false⟩
  | .pFFYz => ⟨-38055,-38054,0,[4],0,false⟩
  | .Tp => ⟨27774,27774,2,[8],13,false⟩
  | .Uz => ⟨27337,27338,1,[8],9,false⟩
  | .pXa => ⟨-1424,-1423,0,[4],0,true⟩
  | .FYp => ⟨-29007,-29007,0,[4],4,false⟩
  | .FFYp => ⟨-33531,-33531,0,[4],2,false⟩
  | .pFFYp => ⟨-38055,-38055,0,[4],0,false⟩
  | .Ta => ⟨27774,27775,2,[11],13,false⟩
  | .Up => ⟨27337,27337,1,[8],9,false⟩
  | .pXs => ⟨-1664,-1664,0,[4],0,true⟩
  | .FYs => ⟨-28710,-28710,0,[4],4,false⟩
  | .FFYs => ⟨-33234,-33234,0,[4],2,false⟩
  | .pFFYs => ⟨-37758,-37758,0,[4],0,false⟩
  | .Ts => ⟨27534,27534,2,[11],13,false⟩
  | .Us => ⟨27634,27634,1,[8],9,false⟩
  | .FO => ⟨-29270,-29270,0,[4],4,true⟩
  | .FFO => ⟨-33794,-33794,0,[4],2,true⟩
  | .pFFO => ⟨-38318,-38318,0,[4],0,true⟩
  | .pW => ⟨4270,4270,0,[4],0,true⟩
  | .WW => ⟨3330,3330,0,[4],4,true⟩
  | .E => ⟨4240,4240,0,[12],4,true⟩
  | .A => ⟨890,890,0,[14],6,true⟩
  | .P => ⟨18290,18290,2,[6],12,true⟩
  | .Z => ⟨24883,24884,0,[4],8,false⟩
  | .Ka => ⟨70548,70549,3,[4],27,false⟩
  | .Ba => ⟨103838,103839,2,[8],40,false⟩
  | .Ks => ⟨70308,70308,3,[4],27,false⟩
  | .Bs => ⟨103598,103598,2,[8],40,false⟩
  | .UV => ⟨27384,27384,1,[11],7,false⟩
  | .RR => ⟨28274,28274,1,[12],7,true⟩
  | .S0 => ⟨52208,52208,2,[16],17,false⟩
  | .R0 => ⟨70018,70018,3,[16],17,false⟩
  | .S1 => ⟨52208,52208,2,[17],17,false⟩
  | .R1 => ⟨70018,70018,3,[17],17,false⟩

def χ (n : Nat) : Atom → Int
  | .Y i => (if i=n-3 ∨ i=n-1 then 2960 else 2663) + if i=0 then 1 else 0
  | .X i => if i=n-3 ∨ i=n-1 then 2860 else if 2≤i ∧ i%2=0 then 3101 else 3100
  | a => a.phase n

def catX (n i : Nat) (p a s : Role) : Role :=
  if i=n-3 ∨ i=n-1 then s else if 2≤i ∧ i%2=0 then a else p

def catY (n i : Nat) (z p s : Role) : Role :=
  if i=n-3 ∨ i=n-1 then s else if i=0 then z else p

def role (n : Nat) : Mark → Role
  | .E0 .V => .V
  | .E0 .D => .D
  | .E0 .H => .H
  | .E0 .G => .G
  | .E0 .C₀ => .C
  | .L .V => .LV
  | .L .D => .LD
  | .L .H => .LH
  | .L .G => .LG
  | .L .C₀ => .LC
  | .pL .V => .pLV
  | .pL .D => .pLD
  | .pL .H => .pLH
  | .pL .G => .pLG
  | .pL .C₀ => .pLC
  | .O => .O
  | .W => .W
  | .Q => .Q
  | .N => .N
  | .M => .M
  | .J => .J
  | .I => .I
  | .pM => .pM
  | .pJ => .pJ
  | .pI => .pI
  | .pW => .pW
  | .WW => .WW
  | .A => .A
  | .E => .E
  | .P => .P
  | .UV => .UV
  | .RR => .RR
  | .Z => .Z
  | .X i => catX n i .Xp .Xa .Xs
  | .T i => catX n i .Tp .Ta .Ts
  | .pX i => catX n i .pXp .pXa .pXs
  | .Y i => catY n i .Yz .Yp .Ys
  | .U i => catY n i .Uz .Up .Us
  | .K _ j => if j=n-3 ∨ j=n-1 then .Ks else .Ka
  | .B _ j => if j=n-3 ∨ j=n-1 then .Bs else .Ba
  | .phase .origin => .FO
  | .phase (.gate i) => catY n i .FYz .FYp .FYs
  | .phase2 .origin => .FFO
  | .phase2 (.gate i) => catY n i .FFYz .FFYp .FFYs
  | .pPhase2 .origin => .pFFO
  | .pPhase2 (.gate i) => catY n i .pFFYz .pFFYp .pFFYs
  | .S j => if j then .S1 else .S0
  | .R j => if j then .R1 else .R0


theorem reads (hn : 15≤n) (ho : n%2=1) (hz : z.valid n) :
    z.lowPhase n = (info (role n z)).phi ∧
    (z.recipe n).eval (χ n) = (info (role n z)).test ∧
    z.ground = (info (role n z)).base := by
  cases z
  all_goals try exact ⟨rfl,rfl,rfl⟩
  case E0 e => cases e <;> exact ⟨rfl,rfl,rfl⟩
  case L e => cases e <;> exact ⟨rfl,rfl,rfl⟩
  case pL e => cases e <;> exact ⟨rfl,rfl,rfl⟩
  case Z =>
    simp only [Mark.lowPhase,Mark.recipe,Term.add_val,Term.eval,Atom.phase,χ]
    rw [ite_eq_right (show ¬(0=n-3 ∨ 0=n-1) by omega)]
    exact ⟨rfl,rfl,rfl⟩
  case S j =>
    have hh : chosen n j=n-3 ∨ chosen n j=n-1 := by cases j <;> simp [chosen]
    simp only [Mark.lowPhase,Mark.recipe,tap,onD,Term.add_val,Term.eval,Atom.phase,χ,ite_eq_left hh]
    cases j <;> exact ⟨rfl,rfl,rfl⟩
  case R j =>
    have hh : chosen n j=n-3 ∨ chosen n j=n-1 := by cases j <;> simp [chosen]
    have ht : chosen n j≠0 := by omega
    simp only [Mark.lowPhase,Mark.recipe,onD,Term.add_val,Term.eval,Atom.phase,χ,ite_eq_left hh,ite_eq_right ht]
    cases j <;> exact ⟨rfl,rfl,rfl⟩
  case K i j | B i j =>
    simp only [Mark.valid,Primary,Auxiliary] at hz
    have hi : ¬(i=n-3 ∨ i=n-1) := by omega
    have hi' : ¬(2≤i ∧ i%2=0) := by omega
    have hj : 2≤j ∧ j%2=0 := by omega
    simp only [Mark.lowPhase,Mark.recipe,P1,raiseT,gain,Kij,tap,onD,Term.add_val,Term.sub_val,
      Term.eval,Atom.phase,χ,role,ite_eq_right hi,ite_eq_right hi',ite_eq_left hj]
    split <;> exact ⟨rfl,rfl,rfl⟩
  case phase b | phase2 b | pPhase2 b =>
    cases b
    · exact ⟨rfl,rfl,rfl⟩
    · rename_i i
      simp only [Mark.lowPhase,Mark.recipe,third,precursor,Branch.atom,
        Term.add_val,Term.sub_val,Term.eval,χ,Atom.phase,role,catY]
      split
      · rw [ite_eq_right (show i≠0 by omega)];exact ⟨rfl,rfl,rfl⟩
      · split <;> exact ⟨rfl,rfl,rfl⟩
  case Y i | U i =>
    simp only [Mark.lowPhase,Mark.recipe,onD,Term.add_val,Term.eval,χ,Atom.phase,role,catY]
    split
    · rw [ite_eq_right (show i≠0 by omega)];exact ⟨rfl,rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl,rfl⟩
  case X i | T i | pX i =>
    simp only [Mark.lowPhase,Mark.recipe,third,tap,onD,Term.add_val,Term.sub_val,
      Term.eval,χ,Atom.phase,role,catX]
    split
    · exact ⟨rfl,rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl,rfl⟩


end Moving.Addr.Demand
