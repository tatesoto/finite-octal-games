import XDPTransfer
import XMassGuarded

/-! A source is needed only at positive machine instances and on
the canonical diagonal words. This permits strict rejection of malformed
descriptions without changing either complexity argument. -/
set_option autoImplicit false
namespace FixedOctal.Mass
open StopOctal Steps Listed FixedOctal Bits Standard OneHead.Physical

structure Agrees (F : Word → Bool) (b : Nat) : Prop where
  pos : ∀ P : Binary.Program, ∀ w t,
    F (reduce (Binary.encode P) w t)=strict (Binary.encode P) w (2^t)
  neg : ∀ P : Binary.Program, ∀ k,
    let w := hard (Binary.encode P) k
    F w = !(strict (Binary.encode P) w (2^(b*w.length)))

theorem Agrees.correct {F : Word → Bool} {b : Nat} (u : Agrees F b)
    {f : Word → Bool} {C d : Nat} (D : Decider)
    (hD : ∀ w,Life D w (f w) (2^(C*(w.length+1)^d))) (w : Word) :
    F (completeInput D C d w)=f w := by
  rw [completeInput,u.pos]
  exact strict_correct D w (f w) (hD w)

theorem Agrees.reduction {F : Word → Bool} {b : Nat} (u : Agrees F b) :
    Hard (fun w => F w=true) := by
  rintro f ⟨C,d,D,hD⟩
  refine ⟨completeInput D C d,of_prints (completeInput_stream D C d),
    fun _ _ e => OneHead.reduce_word_inj e,fun w => ⟨valid_cons _,?_⟩⟩
  exact (congrArg (·=true) (u.correct D hD w)).to_iff

theorem Agrees.complete {F : Word → Bool} {b : Nat} (u : Agrees F b)
    (t : E F) : SharpComplete (fun w => F w=true) :=
  ⟨⟨F,t,fun _ => Iff.rfl⟩,u.reduction⟩

theorem Agrees.diag {F : Word → Bool} {b : Nat} (u : Agrees F b) (D : Decider) (k : Nat) :
    let x := hard (Binary.encode (accepting D)) k
    ¬Life D x (F x) (2^(b*x.length)) := by
  intro x h
  have a := strict_correct D x _ h
  have r := u.neg (accepting D) k
  change F x= !(strict _ x _) at r
  rw [a] at r
  exact (Bool.eq_not_self _).mp r

theorem Agrees.all {F : Word → Bool} {b : Nat} (u : Agrees F b) (D : Decider)
    (m : Nat) (hm : (record (Binary.encode (accepting D))).length+2 ≤ m) :
    ∃ x : Word, x.length=m ∧ ¬Life D x (F x) (2^(b*m)) := by
  let k := m-((record (Binary.encode (accepting D))).length+2)
  let x := hard (Binary.encode (accepting D)) k
  have h : x.length=m := by unfold x k; rw [hard_len];omega
  exact ⟨x,h,by rw [←h];exact u.diag D k⟩

variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {F : Word → Bool} {b : Nat}
    (u : Agrees F b) (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<FixedOctal.Block.Q c) (hz : Z<FixedOctal.Block.Q c)
    (hS : Port.Selects c S (fun w => F w=true))
include u P hc hj hz hS

theorem Agrees.target_reduce {f : Word → Bool} (h : Standard.EXP f) :
    ∃ F : Word → Word, LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      ∀ w, Bits.Valid (F w) ∧
       game (ed.rules true true) (value (F w)) = (if f w then 4 else 0) := by
  rcases h with ⟨C,d,D,hD⟩
  let F := fun w => FixedOctal.Block.encode c Z J (completeInput D C d w)
  have p : Stream.Prints 0
      (Stream.octalReduction (Binary.encode (accepting D)) d C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  refine ⟨F,of_prints p,?_,?_⟩
  · intro x y hxy
    exact OneHead.reduce_word_inj (FixedOctal.Block.encode_inj hc P.scale_pos hj hxy)
  · intro w
    refine ⟨FixedOctal.Block.canonical_encode P.scale_pos _,?_⟩
    apply Eq.trans (P.probe hc hj hz hS (completeInput D C d w))
    simp [u.correct D hD w]

theorem Agrees.target_sharp :
    SharpComplete (Wins (ed.rules true true)) ∧ SharpComplete (Loses (ed.rules true true)) := by
  refine ⟨⟨DP.wins_E _,?_⟩,⟨DP.loses_E _,?_⟩⟩
  · intro f hf
    obtain ⟨F,p,i,r⟩ := u.target_reduce P hc hj hz hS hf
    refine ⟨F,p,i,fun w => ⟨(r w).1,?_⟩⟩
    rw [Wins,NormalPlay.single,(r w).2]
    cases f w <;> simp [(r w).1]
  · intro f hf
    obtain ⟨F,p,i,r⟩ := u.target_reduce P hc hj hz hS hf.compl
    refine ⟨F,p,i,fun w => ⟨(r w).1,?_⟩⟩
    rw [Loses,NormalPlay.single,(r w).2]
    cases f w <;> simp [(r w).1]

theorem Agrees.length (hb : 0<b) :
    LengthBound (ed.rules true true) b c J := by
  classical
  intro α observe sep D label
  let E : Decider := ⟨D,fun i => decide (label i=observe 4)⟩
  obtain ⟨M,hM⟩ := Packet.wrapper (Z:=Z) hc hj E
  refine ⟨(record (Binary.encode (accepting M))).length+7,fun m hm => ?_⟩
  obtain ⟨x,l,diag⟩ := u.all M m (by omega)
  have g := P.probe hc hj hz hS x
  refine ⟨Block.encode c Z J x,Block.canonical_encode P.scale_pos _,?_,?_,?_⟩
  · rw [Block.length_encode,l];rfl
  · rw [g];split <;> simp
  · rintro ⟨t,ht,v,rv,stop,out⟩
    apply diag
    have a : Life E (Block.encode c Z J x) (F x) (2^(b*m-1)) := by
      refine ⟨t,ht,v,rv,stop,?_⟩
      change decide (label v.state=observe 4)=F x
      rw [out,g]
      cases F x <;> simp [sep]
    exact life_mono (hM x _ _ a) (by rw [l];exact transfer_cost b m hb (by omega))

end FixedOctal.Mass

namespace FixedOctal.Universal
open StopOctal Steps Listed FixedOctal Bits Standard OneHead.Physical
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

theorem checked_agrees (b : Nat) : Mass.Agrees (checkedMass b) b :=
  ⟨fun P => checked_reduce P b,fun P => checked_hard P b⟩

theorem checked_source (b : Nat) : SharpComplete (fun x => checkedMass b x=true) :=
  (checked_agrees b).complete (checked_E b)

theorem checked_full {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*Board.outputJ (Board.Compile.widthOf N)<Block.Q c)
    (hz : Board.outputZ (Board.Compile.widthOf N)<Block.Q c)
    (b : Nat) (hpos : 0<b)
    (h : Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t o)
      (fun x=>checkedMass b x=true)) :
    Board.CompleteGame (Board.selectedGame C o c hc) ∧
    Mass.LengthBound (Board.selectedGame C o c hc) b c (Board.outputJ (Board.Compile.widthOf N)) := by
  have p := Board.compiledPort C o (Block.threshold c) (Block.threshold_ok hc)
  exact ⟨⟨Board.no_other_splits C o c hc,Board.selected_maximum C o c hc,
    (checked_agrees b).target_sharp p (by omega) hb hz h⟩,
    (checked_agrees b).length p (by omega) hb hz h hpos⟩

theorem checked_exists (b : Nat) (hpos : 0<b) (q : Nat) :
    ∃ (R : Rules) (c J : Nat), 0<c ∧ q≤c ∧ 0<J ∧
       Board.CompleteGame R ∧ Mass.LengthBound R b c J := by
  obtain ⟨N,C,o,sel⟩ := checked_selections b
  obtain ⟨c,t,hc,h⟩ :=
    sel (3 + 65*Board.outputJ (Board.Compile.widthOf N) + Board.outputZ (Board.Compile.widthOf N) + q)
  have r : 6*c<Block.Q c := Nat.lt_two_pow_self
  have p := Board.compiledPort C o (Block.threshold c) (Block.threshold_ok hc)
  exact ⟨_,_,_,by omega,by omega,p.scale_pos,checked_full C o c hc (by omega) (by omega) b hpos h⟩

end FixedOctal.Universal

