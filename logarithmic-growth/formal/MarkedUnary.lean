import MarkedMachine
import UnaryController

/-!
Blank-start unary preparation followed by one shock and a shifted
single-head simulation. State encodings and tape symbols are finite.
The initial move leaves the origin blank. At time e the post-move
head is at -e, and the shock installs the first letter of the word.
The full half-open interval [-e,0) is then occupied by true letters.
-/
namespace StopOctal.Marked

open Listed Binary Effective Steps

namespace Loader
variable {Q A : Type}

abbrev Phase (Q : Type) := Option (Sum Bool Q)

def walking (b : Bool) : Phase Q := some (.inl b)
def active (q : Q) : Phase Q := some (.inr q)

def drive (M : Single.CPU Q A) (p : Phase Q) (x : A) :
    Phase Q × A × Tape.Move :=
  match p with
  | none => (none,x,.stay)
  | some (.inl b) => (walking true,if b then M.letter true else M.blank,.left)
  | some (.inr q) =>
    match M.instr q x with
    | none => (none,x,.stay)
    | some d => (active d.1,d.2.1,d.2.2)

variable [Listed Q] [DecidableEq Q] [Listed A] [DecidableEq A]

abbrev Config (Q A : Type) [Listed Q] [Listed A] :=
  Tape.Config (size (Phase Q)) (size A)

def loader (M : Single.CPU Q A) (r : Q) :
    Machine (size (Phase Q)) (size A) where
  start := code (walking (Q:=Q) false)
  blank := code M.blank
  action i x := Single.actionCode (drive M (decode i) (decode x))
  report i := decide (i=code (active r))
  shock _ _ := (code (active M.start),code (M.letter true))

def preTape (M : Single.CPU Q A) (n : Nat) (i : Int) :=
  if -(n:Int)<i ∧ i<0 then M.letter true else M.blank

def prep (M : Single.CPU Q A) (n : Nat) : Config Q A :=
  ⟨code (walking (Q:=Q) (decide (0<n))),-(n:Int),fun i => code (preTape M n i)⟩

def shift (e : Nat) (c : Single.Conf Q A) : Config Q A :=
  ⟨code (active c.pc),c.pos-(e:Int),fun i => code (c.tape (i+e))⟩

variable (M : Single.CPU Q A) (r : Q)

theorem prep_zero : Tape.initial (loader M r).base = prep M 0 := by
  simp only [Tape.initial,Machine.base,loader,prep]
  congr 1
  funext i
  rw [preTape,ite_eq_right (by omega)]

theorem prep_step (n : Nat) :
    Tape.advance (loader M r).base (prep M n) = prep M (n+1) := by
  simp only [Tape.advance,Tape.action,Machine.base,loader,prep,decode_code,drive,
    walking,Single.actionCode,Tape.delta,Nat.zero_lt_succ,decide_true]
  congr 1
  · omega
  · funext i
    by_cases h : i= -(n:Int)
    · subst i
      rw [ite_eq_left rfl,preTape]
      by_cases h0 : 0<n
      · rw [decide_eq_true h0,ite_eq_left rfl,ite_eq_left (by omega)]
      · rw [decide_eq_false h0,ite_eq_right (by decide),ite_eq_right (by omega)]
    · rw [ite_eq_right h]
      have he : (-(n:Int)<i ∧ i<0) ↔ (-((n+1:Nat):Int)<i ∧ i<0) := by omega
      simp only [preTape,he]

theorem preparing {e n : Nat} (hn : n<e) :
    (loader M r).run e n=prep M n := by
  induction n with
  | zero => exact prep_zero M r
  | succ n ih =>
    rw [Machine.run_step,ite_eq_right (by omega),ih (by omega),prep_step]

theorem edited {e : Nat} (he : 0<e) :
    (loader M r).inject (prep M e) = shift e (Single.initial M (num e)) := by
  simp only [Machine.inject,loader,prep,shift,Single.initial,num,List.getElem?_replicate]
  congr 1
  · omega
  · funext i
    change (if i= -(e:Int) then code (M.letter true) else code (preTape M e i)) = _
    simp only [preTape]
    repeat' split
    all_goals first | rfl | omega

theorem installed {e : Nat} (he : 0<e) :
    (loader M r).run e e = shift e (Single.initial M (num e)) := by
  cases e with
  | zero => omega
  | succ e =>
    rw [Machine.run_step,ite_eq_left rfl,preparing M r (by omega),prep_step,edited M r he]

theorem shock_head {e : Nat} (he : 0<e) :
    ((loader M r).run e e).head= -(e:Int) := by
  rw [installed M r he]
  simp [shift,Single.initial]

theorem ordinary {e n : Nat} (hn : e≤n) :
    (loader M r).run e (n+1) =
      Tape.advance (loader M r).base ((loader M r).run e n) := by
  rw [Machine.run_step,ite_eq_right (by omega)]

theorem step_action (e : Nat) (c : Single.Conf Q A) :
    Tape.action (loader M r).base (shift e c) =
      Single.actionCode (drive M (active c.pc) (c.tape c.pos)) := by
  simp [Tape.action,Machine.base,loader,shift,decode_code]

theorem active_step (e : Nat) (c : Single.Conf Q A) (d : Q × A × Tape.Move)
    (hd : M.instr c.pc (c.tape c.pos)=some d) :
    Tape.advance (loader M r).base (shift e c)=shift e (Single.act c d) := by
  rw [Tape.advance,step_action]
  simp only [drive,active,hd,Single.actionCode,shift,Single.act]
  congr 1
  · omega
  · funext i
    by_cases h : i=c.pos-(e:Int)
    · rw [ite_eq_left h,put,ite_eq_left (by omega)]
    · rw [ite_eq_right h,put,ite_eq_right (by omega)]

theorem stop_step (e : Nat) (c : Single.Conf Q A)
    (hd : M.instr c.pc (c.tape c.pos)=none) :
    (Tape.advance (loader M r).base (shift e c)).state=code (none : Phase Q) := by
  rw [Tape.advance,step_action]
  simp only [drive,active,hd,Single.actionCode]

theorem silent_step (c : Config Q A) (h : c.state=code (none : Phase Q)) :
    (Tape.advance (loader M r).base c).state=code (none : Phase Q) := by
  simp only [Tape.advance,Tape.action,Machine.base,loader,h,decode_code,drive,Single.actionCode]

def matchesRun (e : Nat) (x : Config Q A) : Option (Single.Conf Q A) → Prop
  | none => x.state=code (none : Phase Q)
  | some c => x=shift e c

theorem matches_step {e : Nat} {x : Config Q A} {y : Option (Single.Conf Q A)}
    (h : matchesRun e x y) :
    matchesRun e (Tape.advance (loader M r).base x) (y.bind (Single.step M)) := by
  cases y with
  | none => exact silent_step M r x h
  | some c =>
    have hx : x=shift e c := h
    subst x
    simp only [Option.bind_some,Single.step]
    cases hd : M.instr c.pc (c.tape c.pos) with
    | none => exact stop_step M r e c hd
    | some d => exact active_step M r e c d hd

theorem trace {e : Nat} (he : 0<e) (n : Nat) :
    matchesRun e ((loader M r).run e (e+n))
      (iter (Single.step M) (Single.initial M (num e)) n) := by
  induction n with
  | zero => exact installed M r he
  | succ n ih =>
    rw [←Nat.add_assoc,ordinary M r (by omega),iter]
    exact matches_step M r ih

theorem code_eq (s t : Phase Q) : code s=code t ↔ s=t := by
  constructor
  · intro h
    exact (decode_code s).symm.trans ((congrArg (decode (α:=Phase Q)) h).trans (decode_code t))
  · intro h; rw [h]

theorem exact_output {e : Nat} (he : 0<e) (n : Nat) :
    (loader M r).reports e (e+n)=
      ((iter (Single.step M) (Single.initial M (num e)) n).map
        (fun c => decide (c.pc=r))).getD false := by
  have ht := trace M r he n
  unfold Machine.reports
  cases h : iter (Single.step M) (Single.initial M (num e)) n with
  | none =>
    rw [h] at ht
    have hx : ((loader M r).run e (e+n)).state=code (none : Phase Q) := ht
    rw [hx]
    simp [loader,code_eq,active]
  | some c =>
    rw [h] at ht
    have hx : ((loader M r).run e (e+n))=shift e c := ht
    rw [hx]
    apply Bool.eq_iff_iff.mpr
    simp [loader,shift,code_eq,active]

theorem before_silent {e n : Nat} (hn : n<e) :
    (loader M r).reports e n=false := by
  rw [Machine.reports,preparing M r hn]
  simp [loader,prep,code_eq,walking,active]

end Loader

open Second Assembler

def marked (B : Block) := Loader.loader (cpu B true) (flagged B)

theorem marked_exact (B : Block) {e : Nat} (he : 0<e) (n : Nat) :
    (marked B).reports e (e+n) = seen B (num e) n :=
  Loader.exact_output _ _ he n

theorem marked_quiet {B : Block} {e : Nat} {f : Nat → Bool}
    (he : 0<e) (hr : Ready B (num e) f) :
    Quiet ((marked B).reports e) ↔ Quiet f :=
  (quiet_shift e (marked_exact B he)).trans (seen_iff hr)

theorem all_positive :
    ∃ (q a : Nat) (M : Machine q a),
      (∀ e, 0<e → (M.run e e).head= -(e:Int)) ∧
      (∀ e n, n<e → M.reports e n=false) ∧
      (∀ (T : Binary.Program) (w : Bits),
        let e := rankBits (Universal.pairName (T,w)) + 1
        Quiet (M.reports e) ↔ ∃ k, ¬Binary.Accepts T (Second.arg w k)) := by
  obtain ⟨B,hB⟩ := Universal.unary_ready
  refine ⟨_,_,marked B,fun _ he => Loader.shock_head _ _ he,
    fun _ _ hn => Loader.before_silent _ _ hn,fun T w => ?_⟩
  exact (marked_quiet (Nat.succ_pos _) (hB T w)).trans (Trial.pulse_iff T w)

theorem universal :
    ∃ (q a : Nat) (M : Machine q a), ∀ (T : Binary.Program) (w : Bits),
      let e := rankBits (Universal.pairName (T,w)) + 1
      (M.run e e).head= -(e:Int) ∧
        (Quiet (M.reports e) ↔ ∃ k, ¬Binary.Accepts T (Second.arg w k)) := by
  obtain ⟨q,a,M,hh,_,hg⟩ := all_positive
  exact ⟨q,a,M,fun T w => ⟨hh _ (Nat.succ_pos _),hg T w⟩⟩

end StopOctal.Marked
