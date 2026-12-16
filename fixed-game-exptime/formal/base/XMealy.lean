import XTapeReduction

/-! Finite passes over a single, two-way input head. Each input symbol
can issue at most one fresh bit; the final state chooses a continuation
after rewinding the head. -/
set_option autoImplicit false
namespace FixedOctal.Stream
open StopOctal Steps Listed FixedOctal Bits

structure Pass where
  Q : Type
  [listing : Listed Q]
  [eq : DecidableEq Q]
  start : Q
  next : Q → Bool → Q
  send : Q → Bool → Option Bool
  yes : Q → Bool

attribute [instance] Pass.listing Pass.eq

namespace Pass
inductive Stage where
  | advance | inspect | write (b : Bool) | rewind | leftward
  deriving DecidableEq

instance : Listed Stage where
  all := [.advance,.inspect,.write false,.write true,.rewind,.leftward]
  mem p := by
    cases p with
    | write b => cases b <;> simp
    | _ => simp

variable (D : Pass)

def out : D.Q → Word → Word
  | _,[] => []
  | q,b::t => (D.send q b).toList ++ out (D.next q b) t

def run (q : D.Q) (w : Word) := w.foldl D.next q

theorem out_append (q : D.Q) (x y : Word) :
    out D q (x++y)=out D q x ++ out D (run D q x) y := by
  induction x generalizing q with
  | nil => simp [out,run]
  | cons b x ih => simp [out,run,ih,List.append_assoc]

variable (B C : Block 1)

abbrev Loc := Sum (D.Q × Stage) (Sum B.Q C.Q)

def resume (q : D.Q) : Loc D B C :=
  if D.yes q then .inr (.inl B.start) else .inr (.inr C.start)

def digit (q : D.Q) (b : Bool) : Loc D B C :=
  .inl (D.next q b,match D.send q b with | some z => .write z | none => .advance)

def machine : Block 1 where
  Q := Loc D B C
  start := .inl (D.start,.advance)
  code
  | .inl (q,.advance) => .move 0 true (some (.inl (q,.inspect)))
  | .inl (q,.inspect) => .read 0 none
      (some (digit D B C q false)) (some (digit D B C q true)) (some (.inl (q,.rewind)))
  | .inl (q,.write b) => .emit b (some (.inl (q,.advance)))
  | .inl (q,.rewind) => .read 0 (some (resume D B C q))
      (some (.inl (q,.leftward))) (some (.inl (q,.leftward))) (some (.inl (q,.leftward)))
  | .inl (q,.leftward) => .move 0 false (some (.inl (q,.rewind)))
  | .inr (.inl p) => (B.code p).map (dispatch (fun v => .inr (.inl v)) none)
  | .inr (.inr p) => (C.code p).map (dispatch (fun v => .inr (.inr v)) none)

theorem back (w : Word) (m : Mem 1) (q : D.Q) (p : Nat) :
    Reach (step (D.machine B C) w) (some (.inl (q,.rewind)),replace m 0 p)
      (some (D.resume B C q),replace m 0 0) := by
  induction p with
  | zero =>
    apply Jump.reach
    apply Jump.one
    simp [step,machine,execute,sym]
  | succ p ih =>
    apply Reach.trans _ ih
    apply Reach.trans (y:=(some (.inl (q,.leftward)),replace m 0 (p+1)))
    · apply Jump.reach
      apply Jump.one
      simp only [step,machine,execute,replaced_here]
      cases e : w[p]? with
      | none => simp [sym,e]
      | some b => cases b <;> simp [sym,e]
    · apply Jump.reach
      apply Jump.one
      simp [step,machine,execute]

theorem issue (w : Word) (m : Mem 1) (q : D.Q) (b : Bool) :
    Reach (step (D.machine B C) w) (some (D.digit B C q b),m)
      (some (.inl (D.next q b,.advance)), mark m (D.send q b).toList) := by
  cases e : D.send q b with
  | none =>
    have a : mark m []=m := by simp [mark]
    simp only [digit,e,Option.toList_none,a]
    exact Reach.refl ..
  | some z =>
    simp only [digit,e,Option.toList_some]
    apply Jump.reach; apply Jump.one; rfl

theorem scan (w : Word) (m : Mem 1) (q : D.Q) (p : Nat) (hp : p≤w.length) :
    Reach (step (D.machine B C) w) (some (.inl (q,.advance)),replace m 0 p)
      (some (D.resume B C (D.run q (w.drop p))),replace (mark m (D.out q (w.drop p))) 0 0) := by
  generalize hk : w.length-p=k
  induction k using Nat.strongRecOn generalizing p m q with
  | ind k ih =>
    have e : step (D.machine B C) w (some (.inl (q,.advance)),replace m 0 p) =
        some (some (.inl (q,.inspect)), replace m 0 (p+1)) := by
      simp [step,machine,execute,Nat.min_eq_left (by omega : p+1≤w.length+1)]
    apply (Jump.one e).reach.trans
    by_cases z : p=w.length
    · subst p
      have r : step (D.machine B C) w (some (.inl (q,.inspect)),replace m 0 (w.length+1)) =
          some (some (.inl (q,.rewind)),replace m 0 (w.length+1)) := by
        simp [step,machine,execute,sym_next]
      have a : mark m []=m := by simp [mark]
      simpa [out,run,a] using (Jump.one r).reach.trans (D.back B C w m q (w.length+1))
    · have hlt : p<w.length := by omega
      let b := w[p]
      have hb : w.drop p = b::w.drop (p+1) := List.drop_eq_getElem_cons hlt
      have r : step (D.machine B C) w (some (.inl (q,.inspect)),replace m 0 (p+1)) =
          some (some (D.digit B C q b),replace m 0 (p+1)) := by
        cases e : b <;> simp [step,machine,execute,sym_next,hb,e]
      have cont := ih (w.length-(p+1)) (by omega)
        (mark m (D.send q b).toList) (D.next q b) (p+1) (by omega) rfl
      apply (Jump.one r).reach.trans
      apply (D.issue B C w (replace m 0 (p+1)) q b).trans
      rw [hb,out,run,List.foldl_cons,←mark_twice,commute_mark]
      exact cont

theorem prints {f g : Word → Word} (a : Prints 0 B f) (b : Prints 0 C g) :
    Prints 0 (D.machine B C) (fun w =>
      D.out D.start w ++ if D.yes (D.run D.start w) then f w else g w) := by
  intro w m hm
  have mh : m.heads 0=0 := hm 0 (Nat.zero_le _)
  have p := D.scan B C w m D.start 0 (Nat.zero_le _)
  rw [List.drop_zero,replace_same _ _ mh,replace_same _ _ (show (mark m _).heads 0=0 from mh)] at p
  apply p.trans
  unfold resume
  rw [←mark_twice]
  split
  · exact embed (a w _ (ready_mark _ _ _ hm)) (D.machine B C)
      (fun q => .inr (.inl q)) none (fun _ => rfl)
  · exact embed (b w _ (ready_mark _ _ _ hm)) (D.machine B C)
      (fun q => .inr (.inr q)) none (fun _ => rfl)

theorem pure :
    Prints 0 (D.machine (skip 1) (skip 1)) (D.out D.start) := by
  have p := D.prints _ _ (literal_print 0 1 []) (literal_print 0 1 [])
  simpa [literal] using p

end Pass

end FixedOctal.Stream
