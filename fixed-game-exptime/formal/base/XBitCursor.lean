import XTimeBase

set_option autoImplicit false
namespace FixedOctal.Cursor
open StopOctal Tape Single Steps Listed Timed

/-! One read-only bit track and one transient cursor mark. The work
symbol and origin mark are untouched. A finite-state macro returns
to the origin, carrying the consumed bit in its state. -/
structure Cell (A : Type) where
  bit : Bool
  origin : Bool
  cursor : Bool
  work : A

inductive Phase where
  | seek
  | mark (b : Bool)
  | back (b : Bool)
  | done (b : Bool)
  deriving DecidableEq

instance : Listed Phase where
  all := [.seek,.mark false,.mark true,.back false,.back true,.done false,.done true]
  mem p := by cases p <;> simp; all_goals rename_i b;cases b <;> simp

def instr {A : Type} (q : Phase) (c : Cell A) : Option (Phase × Cell A × Tape.Move) :=
  match q with
  | .seek => if c.cursor then some (.mark c.bit,{c with cursor := false},.right)
             else some (.seek,c,.right)
  | .mark b => some (.back b,{c with cursor := true},.left)
  | .back b => if c.origin then some (.done b,c,.stay) else some (.back b,c,.left)
  | .done _ => none

def cpu {A : Type} (blank : A) : Single.CPU Phase (Cell A) :=
  ⟨.seek,⟨false,false,false,blank⟩,fun b => ⟨b,false,false,blank⟩,instr⟩

def model {A : Type} (bits : Int → Bool) (w : Int → A) (p : Option Nat) (i : Int) : Cell A :=
  ⟨bits i,decide (i=0),decide (∃ k : Nat, p=some k ∧ i=(k:Int)),w i⟩

def posAt {A : Type} (bits : Int → Bool) (w : Int → A) (p : Option Nat) (q : Phase) (i : Nat) :
    Single.Conf Phase (Cell A) :=
  ⟨q,i,model bits w p⟩

theorem marked {A : Type} (b : Int → Bool) (w : Int → A) (i j : Nat) :
    (model b w (some i) j).cursor=decide (j=i) := by
  simp [model,Int.ofNat_inj]

theorem blank_cursor {A : Type} (b : Int → Bool) (w : Int → A) (i : Int) :
    (model b w none i).cursor=false := by simp [model]

theorem erase_mark {A : Type} (b : Int → Bool) (w : Int → A) (i : Nat) :
    put (model b w (some i)) (i:Int) {(model b w (some i) i) with cursor:=false}
       = model b w none := by
  funext x
  by_cases h : x=(i:Int)
  · subst x; simp [model,put]
  · simp [model,put,h]

theorem install_mark {A : Type} (b : Int → Bool) (w : Int → A) (i : Nat) :
    put (model b w none) (i:Int) {(model b w none i) with cursor:=true}
       = model b w (some i) := by
  funext x
  by_cases h : x=(i:Int)
  · subst x; simp [model,put]
  · simp [model,put,h]

theorem scan {A : Type} (bits : Int→Bool) (w : Int→A) (a : A) (p x : Nat) (h : x≤p) :
    iter (Single.step (cpu a)) (posAt bits w (some p) .seek 0) x=
      some (posAt bits w (some p) .seek x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [iter,ih (by omega)]
    change Single.step (cpu a) (posAt bits w (some p) .seek x)=_
    have hc : (model bits w (some p) x).cursor=false := by
      rw [marked];simp [show x≠p by omega]
    simp [Single.step,Single.act,cpu,posAt,instr,hc,Tape.delta,put_same]

theorem rewind {A : Type} (bits : Int→Bool) (w : Int→A) (a : A) (p j : Nat) (b : Bool) :
    iter (Single.step (cpu a)) (posAt bits w (some p) (.back b) j) (j+1)=
    some (posAt bits w (some p) (.done b) 0) := by
  induction j with
  | zero =>
    change Single.step (cpu a) (posAt bits w (some p) (.back b) 0)=_
    have h : (model bits w (some p) ((0:Nat):Int)).origin=true := rfl
    simp only [Single.step,cpu,posAt,instr,h,ite_true,Option.map_some,Single.act,Tape.delta,Int.add_zero,put_same]
  | succ j ih =>
    rw [show j+1+1=1+(j+1) by omega,iter_add]
    have e : Single.step (cpu a) (posAt bits w (some p) (.back b) (j+1)) =
        some (posAt bits w (some p) (.back b) j) := by
      have h : (model bits w (some p) (((j+1:Nat):Int))).origin=false := by
        have t : (((j+1:Nat):Int))≠0 := by omega
        simp only [model,t,decide_false]
      simp only [Single.step,cpu,posAt,instr,h,Bool.false_eq_true,ite_false,Option.map_some,
        Single.act,Tape.delta,put_same]
      rw [show ((j+1:Nat):Int)+(-1)=(j:Int) by omega]
    change (Single.step (cpu a) (posAt bits w (some p) (.back b) (j+1))).bind _=_
    rw [e];exact ih

theorem read_next {A : Type} (bits : Int→Bool) (w : Int→A) (a : A) (p : Nat) :
    iter (Single.step (cpu a)) (posAt bits w (some p) .seek 0) (2*p+3)=
    some (posAt bits w (some (p+1)) (.done (bits p)) 0) := by
  have step1 : Single.step (cpu a) (posAt bits w (some p) .seek p) =
      some (posAt bits w none (.mark (bits p)) (p+1)) := by
    have hc : (model bits w (some p) p).cursor=true := by rw [marked];simp
    simp only [Single.step,cpu,posAt,instr,hc,ite_true,Option.map_some,Single.act,Tape.delta,erase_mark]
    rfl
  have step2 : Single.step (cpu a) (posAt bits w none (.mark (bits p)) (p+1)) =
      some (posAt bits w (some (p+1)) (.back (bits p)) p) := by
    simp only [Single.step,cpu,posAt,instr,Option.map_some,Single.act,Tape.delta,install_mark]
    rw [show ((p+1:Nat):Int)+(-1)=(p:Int) by omega]
  have s := (scan bits w a p p (Nat.le_refl _))
  rw [show 2*p+3=(p+1+1)+(p+1) by omega,iter_add,iter,iter,s]
  simp only [Option.bind_some,step1,step2]
  exact rewind bits w a (p+1) p (bits p)

end FixedOctal.Cursor

