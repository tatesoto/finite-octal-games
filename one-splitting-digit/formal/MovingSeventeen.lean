import MovingCompress

/-! A certificate for the actual short chain of reset indices. It stores
the indices in reverse chronological order, so each step uses only
previously built signals. -/
namespace Moving.Compress
open Moving.Early Moving.Reset

inductive Built (A L : Nat) : List Nat → Prop where
  | first : Built A L [1]
  | step {u : List Nat} {i j : Nat} :
      Built A L u → i∈u → j∈u →
      neg A L (neg A L (both (Q A L i) (Q A L j)))=Q A L (i+j) →
      Built A L ((i+j)::u)

def indices : List Nat := [1,2,3,5,8,10,20,40,80,83,166,249,498,996,1992,2000,2008]

theorem seventeen {A L : Nat} (hl : 0<L) :
    Built A L indices.reverse ∧ indices.length=17 ∧ 5∈indices ∧
      1992∈indices ∧ 2000∈indices ∧ 2008∈indices := by
  have x1 : Built A L [1] := .first
  have x2 : Built A L [2,1] :=
    Built.step (i:=1) (j:=1) x1 (by decide) (by decide) (add_chain hl 0 0)
  have x3 : Built A L [3,2,1] :=
    Built.step (i:=1) (j:=2) x2 (by decide) (by decide) (add_chain hl 0 1)
  have x5 : Built A L [5,3,2,1] :=
    Built.step (i:=2) (j:=3) x3 (by decide) (by decide) (add_chain hl 1 2)
  have x8 : Built A L [8,5,3,2,1] :=
    Built.step (i:=3) (j:=5) x5 (by decide) (by decide) (add_chain hl 2 4)
  have x10 : Built A L [10,8,5,3,2,1] :=
    Built.step (i:=5) (j:=5) x8 (by decide) (by decide) (add_chain hl 4 4)
  have x20 : Built A L [20,10,8,5,3,2,1] :=
    Built.step (i:=10) (j:=10) x10 (by decide) (by decide) (add_chain hl 9 9)
  have x40 : Built A L [40,20,10,8,5,3,2,1] :=
    Built.step (i:=20) (j:=20) x20 (by decide) (by decide) (add_chain hl 19 19)
  have x80 : Built A L [80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=40) (j:=40) x40 (by decide) (by decide) (add_chain hl 39 39)
  have x83 : Built A L [83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=80) (j:=3) x80 (by decide) (by decide) (add_chain hl 79 2)
  have x166 : Built A L [166,83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=83) (j:=83) x83 (by decide) (by decide) (add_chain hl 82 82)
  have x249 : Built A L [249,166,83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=166) (j:=83) x166 (by decide) (by decide) (add_chain hl 165 82)
  have x498 : Built A L [498,249,166,83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=249) (j:=249) x249 (by decide) (by decide) (add_chain hl 248 248)
  have x996 : Built A L [996,498,249,166,83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=498) (j:=498) x498 (by decide) (by decide) (add_chain hl 497 497)
  have x1992 : Built A L [1992,996,498,249,166,83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=996) (j:=996) x996 (by decide) (by decide) (add_chain hl 995 995)
  have x2000 : Built A L [2000,1992,996,498,249,166,83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=1992) (j:=8) x1992 (by decide) (by decide) (add_chain hl 1991 7)
  have x2008 : Built A L [2008,2000,1992,996,498,249,166,83,80,40,20,10,8,5,3,2,1] :=
    Built.step (i:=2000) (j:=8) x2000 (by decide) (by decide) (add_chain hl 1999 7)
  exact ⟨x2008,by decide⟩

end Moving.Compress
