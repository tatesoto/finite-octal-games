import XTimeBlocks
import XBits

set_option autoImplicit false

/-! A deterministic finite-control transducer with finitely many heads
over the same endmarked read-only input, and one write-only output.
The semantics uses lists only for the immutable input and the emitted
word. No instruction can examine the output or act on an entire word. -/
namespace FixedOctal.Stream
open StopOctal Steps Listed
open FixedOctal Bits Timed

inductive Char where
  | left | digit (b : Bool) | right
  deriving DecidableEq

def sym (w : Word) (p : Nat) : Char :=
  if p=0 then .left else
    match w[p-1]? with | some b => .digit b | none => .right

inductive Op (Q : Type) (H : Nat) where
  | stop
  | next (q : Q)
  | emit (b : Bool) (q : Q)
  | move (h : Fin H) (right : Bool) (q : Q)
  | read (h : Fin H) (l f t r : Q)

structure Mem (H : Nat) where
  heads : Fin H → Nat
  out : Word

def replace {H : Nat} (m : Mem H) (h : Fin H) (p : Nat) : Mem H :=
  ⟨put m.heads h p,m.out⟩

def mark {H : Nat} (m : Mem H) (x : Word) : Mem H := ⟨m.heads,m.out++x⟩

def execute {Q : Type} {H : Nat} (w : Word) (m : Mem H) : Op Q H → Option (Q × Mem H)
  | .stop => none
  | .next q => some (q,m)
  | .emit b q => some (q,mark m [b])
  | .move h r q =>
    let p := m.heads h
    some (q,replace m h (if r then min (p+1) (w.length+1) else p-1))
  | .read h l f t r => some
    (match sym w (m.heads h) with | .left => l | .digit false => f | .digit true => t | .right => r,m)

def Op.map {Q Q' : Type} {H : Nat} (f : Q → Q') : Op Q H → Op Q' H
  | .stop => .stop
  | .next q => .next (f q)
  | .emit b q => .emit b (f q)
  | .move h b q => .move h b (f q)
  | .read h l c t r => .read h (f l) (f c) (f t) (f r)

theorem map_execute {Q Q' : Type} {H : Nat} (f : Q → Q') (w : Word) (m : Mem H) (op : Op Q H) :
    execute w m (op.map f)=(execute w m op).map (fun (q,m) => (f q,m)) := by
  cases op with
  | read h l c t r =>
    cases e : sym w (m.heads h) with
    | left | right => simp [Op.map,execute,e]
    | digit b => cases b <;> simp [Op.map,execute,e]
  | stop | next | emit | move => rfl

structure Block (H : Nat) where
  Q : Type
  [listing : Listed Q]
  [eq : DecidableEq Q]
  start : Q
  code : Q → Op (Option Q) H
attribute [instance] Block.listing Block.eq

abbrev State {H : Nat} (B : Block H) := Option B.Q × Mem H

def step {H : Nat} (B : Block H) (w : Word) (u : State B) :=
  match u.1 with | none => none | some q => execute w u.2 (B.code q)

def start {H : Nat} (B : Block H) (m : Mem H) : State B := (some B.start,m)

def finish {H : Nat} (B : Block H) (m : Mem H) : State B := (none,m)

def Does {H : Nat} (B : Block H) (w : Word) (m n : Mem H) :=
  Reach (step B w) (start B m) (finish B n)

def dispatch {Q U : Type} (f : Q → U) (k : Option U) : Option Q → Option U
  | none => k
  | some p => some (f p)

variable {H : Nat} {B C : Block H} {w : Word} {m n o : Mem H}

theorem embed (h : Does B w m n) (C : Block H) (f : B.Q → C.Q) (k : Option C.Q)
    (run : ∀ q,C.code (f q)=(B.code q).map (dispatch f k)) :
    Reach (step C w) (some (f B.start),m) (k,n) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,lift_iter (fun x : State B => (dispatch f k x.1,x.2)) (by
    rintro ⟨q,m⟩ y hy
    cases q with
    | none => cases hy
    | some q =>
      change execute w m (B.code q)=some y at hy
      change execute w m (C.code (f q))=_
      rw [run,map_execute,hy]
      rfl) hi⟩

def skip (H : Nat) : Block H where
  Q := Unit
  start := ()
  code _ := .next none

def bit (H : Nat) (b : Bool) : Block H where
  Q := Unit
  start := ()
  code _ := .emit b none

def seq (B C : Block H) : Block H where
  Q := Sum B.Q C.Q
  start := .inl B.start
  code
  | .inl q => (B.code q).map (dispatch Sum.inl (some (.inr C.start)))
  | .inr q => (C.code q).map (dispatch Sum.inr none)

theorem seq_done (h : Does B w m n) (k : Does C w n o) : Does (seq B C) w m o :=
  (embed h (seq B C) Sum.inl (some (.inr C.start)) (fun _ => rfl)).trans
    (embed k (seq B C) Sum.inr none (fun _ => rfl))

def literal (H : Nat) : Word → Block H
  | [] => skip H
  | b::w => seq (bit H b) (literal H w)

theorem literal_done (H : Nat) (x w : Word) (m : Mem H) :
    Does (literal H x) w m (mark m x) := by
  induction x generalizing m with
  | nil => exact ⟨1,by cases m;simp [step,literal,skip,start,finish,mark,iter,execute]⟩
  | cons b x ih =>
    have e : mark (mark m [b]) x = mark m (b::x) := by
      cases m
      simp [mark,List.append_assoc]
    rw [←e]
    exact seq_done ⟨1,rfl⟩ (ih _)

inductive Phase where
  | enter | visit | more | rewind | leftward
  deriving DecidableEq

instance : Listed Phase where
  all := [.enter,.visit,.more,.rewind,.leftward]
  mem p := by cases p <;> simp

abbrev Loc (E F T : Block H) := Sum Phase (Sum E.Q (Sum F.Q T.Q))

/--
For each input bit, run F or T with the current bit on head h. At the
end run E once, then move h back to the left endmarker. The callbacks
never need to preserve or pass any information about the output. -/
def sweep (h : Fin H) (E F T : Block H) : Block H where
  Q := Loc E F T
  start := .inl .enter
  code
  | .inl .enter => .move h true (some (.inl .visit))
  | .inl .visit =>
    .read h (some (.inl .more)) (some (.inr (.inr (.inl F.start))))
      (some (.inr (.inr (.inr T.start)))) (some (.inr (.inl E.start)))
  | .inl .more => .move h true (some (.inl .visit))
  | .inl .rewind => .read h none (some (.inl .leftward))
      (some (.inl .leftward)) (some (.inl .leftward))
  | .inl .leftward => .move h false (some (.inl .rewind))
  | .inr (.inl e) => (E.code e).map (dispatch (fun z => .inr (.inl z)) (some (.inl .rewind)))
  | .inr (.inr (.inl f)) =>
    (F.code f).map (dispatch (fun z => .inr (.inr (.inl z))) (some (.inl .more)))
  | .inr (.inr (.inr t)) =>
    (T.code t).map (dispatch (fun z => .inr (.inr (.inr z))) (some (.inl .more)))

end FixedOctal.Stream
