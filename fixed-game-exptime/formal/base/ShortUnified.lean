import ShortExactFamily
import XCompleteGuarded

/-! The very same affine literal family can be used both for all of E
and for the guarded diagonal language.  In the main conclusion the
control game deletes only the split and keeps the terminal unary digit. -/
set_option autoImplicit false
namespace FixedOctal.Board
open Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal Standard

def Specializes (F : ExactFamily) : Prop :=
  ∀ b q : Nat,0<b → ∃ c,q≤c ∧ ∃ hc:3≤c,
    let e := F.edits (Block.threshold c) (Block.threshold_ok hc)
    CodedLanguage c F.Z F.J F.ctrl e (Universal.checkedMass b) ∧
    CompleteGame (e.rules true true) ∧
    Mass.LengthBound (e.rules true true) b c F.J ∧
    ∃ G : CertifiedGame q,G.game=e.rules true true ∧ G.control=e.rules true false

theorem unified : ∃ F : ExactFamily, Specializes F := by
  obtain ⟨N,C,o,H⟩ := Dial.all_E
  let w := Compile.widthOf N
  let D := Compile.designPins C o
  let t := (Compile.designClock N 32 (by decide)).target
  let A := (origin w*(layout w).C).toNat
  let K := (intercept w t).toNat
  let s := (removal w).toNat
  let ctrl := fun n=>raw w n=0
  let E := fun t ht=>D.edit (Compile.designClock N t ht)
  have j := (compiledPort C o 32 (by decide)).scale_pos
  refine ⟨⟨fixedPrefix D,A,K,s,outputZ w,outputJ w,?_,ctrl,?_,E,at_clock C o,?_⟩,?_⟩
  · have p : t≠.key .master := (Compile.designClock N 32 (by decide)).proper
    have b := intercept_bounds p
    change 0<intercept w t ∧ intercept w t < origin w*(layout w).C at b
    have sp : 0<s := (E 32 (by decide)).split_pos
    exact ⟨by unfold K;omega,by unfold K A;omega,sp,j⟩
  · obtain ⟨a,⟨B,h⟩,_⟩ := raw_least w
    refine ⟨B,_,a,fun n hn=>?_⟩
    unfold ctrl
    rw [←h n hn]
  · intro f hf lower
    obtain ⟨c,b,hc,h⟩ := H f hf (lower+65*outputJ w+outputZ w)
    have g : 6*c<Block.Q c := Nat.lt_two_pow_self
    refine ⟨c,by omega,hc,?_⟩
    have pin := compiledPort C o (Block.threshold c) (Block.threshold_ok hc)
    apply code_of_selection pin (by omega)
    · change 65*outputJ w<Block.Q c
      omega
    · change outputZ w<Block.Q c
      omega
    · exact h
    · intro n
      exact ((at_clock C o _ (Block.threshold_ok hc)).controls n).2.2
  · intro b q bp
    obtain ⟨c,m,hc,h⟩ := H _ (Universal.checked_E b) (q+65*outputJ w+outputZ w)
    have r : 6*c<Block.Q c := Nat.lt_two_pow_self
    have hb : 65*outputJ w<Block.Q c := by omega
    have hz : outputZ w<Block.Q c := by omega
    have full := Universal.checked_full C o c hc hb hz b bp h
    let e := E (Block.threshold c) (Block.threshold_ok hc)
    have a := at_clock C o _ (Block.threshold_ok hc)
    have cd : CodedLanguage c (outputZ w) (outputJ w) ctrl e (Universal.checkedMass b) :=
      code_of_selection (compiledPort C o _ (Block.threshold_ok hc)) (by omega) hb hz h
        (fun n=>(a.controls n).2.2)
    refine ⟨c,by omega,hc,cd,full.1,full.2,⟨e.rules true true,e.rules true false,full.1,⟨b,c,_,bp,by omega,full.2⟩,
        a.octal,fun _=>digit_low _ _ _,fun d x=>Bool.noConfusion ((e.split_iff true false d).mp x).1,
        6*c,by omega,by omega,?_,?_⟩,rfl,rfl⟩
    · obtain ⟨p,⟨B,hp⟩,_⟩ := raw_least w
      refine ⟨B,_,p,fun n hn=>?_⟩
      dsimp only
      rw [(a.controls n).1,(a.controls (n+(layout w).C.toNat)).1,←hp n hn]
    · intro a0 N hn xs hx hs
      apply cd.local_bound a0 N hn xs hx
      intro n hm
      have j0 := hs n hm
      rw [(a.controls n).1] at j0
      exact j0

#print axioms unified
end FixedOctal.Board

