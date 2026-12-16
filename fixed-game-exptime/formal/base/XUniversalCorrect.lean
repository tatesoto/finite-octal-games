import XUniversalMachine
import XCodecCanonical
import ZipperStep

set_option autoImplicit false
namespace FixedOctal.Universal
open StopOctal Effective Tape Partial Binary ZipTape
open FixedOctal Bits Decode Cost

def encTape {a : Nat} (u : List (Fin a)) : Bits := u.foldr (fun n w => symCons n.val w) []

theorem unary_cons_eq (n : Nat) (w : Bits) : symCons n w=unary.encode n++w := by
  simp [symCons,Effective.num,unary,List.append_assoc]

theorem encTape_pop {a : Nat} (u : List (Fin a)) :
    symPop (encTape u)=encTape u.tail := by
  cases u with
  | nil => rfl
  | cons p u => simp [encTape,symPop,unary_cons_eq]

theorem encTape_top {q a : Nat} (P : Spec q a) (u : List (Fin a)) :
    symTop P.blank.val (encTape u)= (ZipTape.read P u 0).val := by
  cases u with
  | nil => rfl
  | cons p u =>
    have h : ¬(symCons p.val (encTape u)).isEmpty=true := by
      cases q : symCons p.val (encTape u) with
      | nil => have z := symCons_len p.val (encTape u);rw [q] at z;simp at z
      | cons b t => simp
    change symTop P.blank.val (symCons p.val (encTape u))=_
    rw [symTop,ite_eq_right h,unary_cons_eq,prefix_enc]
    rfl

def embedView {q a : Nat} (v : ZipTape.View q a) : State :=
  (false,v.state.val,encTape v.left,encTape v.right)

theorem enc_input (P : Program) (x : Bits) :
    initRight (encode P) x=encTape (P.input x) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [initRight,encTape,low_code,high_code,Program.input] at * <;> simp [ih]

theorem initial (P : Program) (x : Bits) :
    setup (encode P) x=embedView (ZipTape.init P.control.spec (P.input x)) := by
  simp [setup,embedView,ZipTape.init,s_code,Table.spec,encTape,enc_input]

theorem next_view (P : Program) (v : ZipTape.View P.q P.a) :
    next (encode P) (embedView v) =
      let d := query P.control.spec v
      match d with
      | none => (true,v.state.val,encTape v.left,encTape v.right)
      | some d => embedView (ZipTape.exec P.control.spec v d) := by
  let tab := P.control.spec
  let u := ZipTape.read tab v.right 0
  obtain ⟨t,e⟩ := select_code P v.state u
  have q : tab.transition v.state u = query tab v := rfl
  rw [q] at e
  unfold next embedView
  simp only [Bool.false_eq_true,ite_false,b_code]
  have r := encTape_top tab v.right
  change symTop P.control.blank.val (encTape v.right)=u.val at r
  rw [r,e]
  cases hv : query tab v with
  | none => rw [act_stop]; rfl
  | some d =>
    have h := act_fields d t
    dsimp only at h
    rw [act_stop,h.1,h.2.1,h.2.2]
    have eTop : symTop P.control.blank.val (encTape v.left) = (ZipTape.read P.control.spec v.left 0).val :=
      encTape_top P.control.spec v.left
    rw [encTape_pop,show symTop P.control.blank.val (encTape v.left)=(ZipTape.read P.control.spec v.left 0).val from eTop]
    cases m : d.move <;> simp only [dirCode,m,ZipTape.exec,encTape_pop,Option.isNone_some,
      Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem run_match (P : Program) (x : Binary.Bits) (n : Nat) :
    let v := ZipTape.atTime P.control.spec (P.input x) n
    let s := run (encode P) x n
    match Partial.run P.control.spec (P.input x) n with
    | none => s.1=true
    | some _ => s=embedView v := by
  let M := P.control.spec
  let w := P.input x
  induction n with
  | zero => simpa only [Partial.run,run,Effective.recur,ZipTape.atTime] using initial P x
  | succ n ih =>
    unfold run Effective.recur
    cases e : Partial.run M w n with
    | none =>
      change (match Partial.run M w (n+1) with
        | none => (next (encode P) (run (encode P) x n)).1=true
        | some _ => _) 
      rw [Partial.run,e]
      have h : (run (encode P) x n).1=true := by simpa [M,w,e] using ih
      simp [next,h]
    | some c =>
      change (match Partial.run M w (n+1) with
        | none => (next (encode P) (run (encode P) x n)).1=true
        | some _ => next (encode P) (run (encode P) x n)=embedView (ZipTape.atTime M w (n+1)))
      have h : run (encode P) x n=embedView (ZipTape.atTime M w n) := by simpa [M,w,e] using ih
      have q := (trace e).query_eq
      rw [h,next_view]
      change (match Partial.run M w (n+1) with
      | none => _
      | some _ => _)
      rw [Partial.run,e]
      simp only [Option.bind_some,tick,q]
      cases a : query M (ZipTape.atTime M w n)
      · rfl
      · have z : ZipTape.atTime M w (n+1)=ZipTape.advance M (ZipTape.atTime M w n) := rfl
        rw [z,ZipTape.advance,a]
        rfl

theorem universal_coded (P : Program) (x : Bits) (n : Nat) :
    universal (encode P) x n=Standard.strict (encode P) x n := by
  rw [Standard.strict_law]
  unfold universal
  rw [good_code,Bool.true_and]
  have h := run_match P x (n+1)
  cases e : Partial.run P.control.spec (P.input x) (n+1)
  · simp only [e,Option.isNone_none] at *
    exact h
  · simp only [e,Option.isNone_some] at *
    rw [h]
    rfl

theorem mass_completeInput (f : Word → Bool) {C d : Nat} (D : Standard.Decider)
    (hD : ∀ w,Standard.Life D w (f w) (2^(C*(w.length+1)^d))) (b : Nat) (w : Word) :
    Mass.lang universal b (Standard.completeInput D C d w)=f w := by
  rw [Standard.completeInput,Mass.reduce_correct,universal_coded]
  exact Standard.strict_correct D w (f w) (hD w)

end FixedOctal.Universal

