import XScanLaw

set_option autoImplicit false

/-!
A transducer with a single endmarked read-only input head, H semi-infinite
work tapes and a write-only output. The unused suffix of a work tape
is blank. One transition may either scan/move the input, emit one bit,
or perform one local work-tape instruction. The work alphabet is blank,
zero, one; position zero has a permanent origin mark.

In the zipper representation the left part is in reverse order.
Every right move writes a bit, so the part strictly to the left of the
head never contains blanks. No transition can inspect that part except
for the origin flag. The infinite function is the tape itself, not an
operand available to finite control.
-/

namespace FixedOctal.OneHead
open StopOctal Steps Listed FixedOctal Bits

structure Work where
  past : Word
  here : Nat → Option Bool

def tape (l r : Word) : Work := ⟨l, fun i => r[i]?⟩

inductive Edit where
 | idle
 | replace (b : Option Bool)
 | right (b : Bool)
 | left

def edit (s : Work) : Edit → Work
 | .idle => s
 | .replace b => ⟨s.past, fun i => if i = 0 then b else s.here i⟩
 | .right b => ⟨b :: s.past, fun i => s.here (i+1)⟩
 | .left =>
   match s.past with
   | [] => s
   | b :: l => ⟨l, fun i => match i with
                          | 0 => some b
                          | i+1 => s.here i⟩

@[simp] theorem replace_bit (l r : Word) (b c : Bool) :
    edit (tape l (b::r)) (.replace (some c)) = tape l (c::r) := by
  simp only [tape,edit, Work.mk.injEq, true_and]
  funext i
  cases i <;> rfl

@[simp] theorem write_blank (l : Word) (c : Bool) :
    edit (tape l []) (.replace (some c)) = tape l [c] := by
  simp only [tape,edit, Work.mk.injEq, true_and]
  funext i
  cases i <;> rfl

@[simp] theorem erase_last (l : Word) (c : Bool) :
    edit (tape l [c]) (.replace none) = tape l [] := by
  simp only [tape,edit, Work.mk.injEq, true_and]
  funext i
  cases i <;> rfl

@[simp] theorem shift_right (l r : Word) (b c : Bool) :
    edit (tape l (b::r)) (.right c) = tape (c::l) r := by
  rfl

@[simp] theorem shift_left (l r : Word) (b : Bool) :
    edit (tape (b::l) r) .left = tape l (b::r) := by
  simp only [tape,edit, Work.mk.injEq, true_and]
  funext i
  cases i <;> rfl

theorem span (s : Work) (e : Edit) :
    (edit s e).past.length ≤ s.past.length+1 ∧
    s.past.length ≤ (edit s e).past.length+1 := by
  rcases s with ⟨_|⟨b,l⟩,x⟩ <;> cases e <;> simp [edit] <;> omega

inductive Ins (Q : Type) (H : Nat) where
 | halt
 | go (q : Q)
 | emit (b : Bool) (q : Q)
 | move (right : Bool) (q : Q)
 | read (next : Stream.Char → Q)
 | work (h : Fin H) (table : Bool → Option Bool → Edit × Q)

structure Machine (H : Nat) where
  Q : Type
  [listing : Listed Q]
  [eq : DecidableEq Q]
  start : Q
  code : Q → Ins Q H
attribute [instance] Machine.listing Machine.eq

structure Mem (H : Nat) where
  work : Fin H → Work
  pos : Nat
  out : Word

variable {Q : Type} {H : Nat}

def act (w : Word) (m : Mem H) : Ins Q H → Option (Q × Mem H)
 | .halt => none
 | .go q => some (q,m)
 | .emit b q => some (q,{m with out := m.out ++ [b]})
 | .move r q =>
    some (q,{m with pos := if r then min (m.pos+1) (w.length+1) else m.pos-1})
 | .read f => some (f (Stream.sym w m.pos),m)
 | .work h table =>
    let s := m.work h
    let (e,q) := table s.past.isEmpty (s.here 0)
    some (q,{m with work := put m.work h (edit s e)})

abbrev State (M : Machine H) := M.Q × Mem H

def step (M : Machine H) (w : Word) (s : State M) :=
  act w s.2 (M.code s.1)

def initial (M : Machine H) : State M :=
  (M.start,⟨fun _ => tape [] [],0,[]⟩)

/-- A finite sequence of individual transitions costing at most T.
Safety is checked on every pre-transition state. -/
def Path {A : Type} (g : A → Option A) (ok : A → Prop) (x y : A) (T : Nat) : Prop :=
  ∃ n ≤ T, iter g x n = some y ∧ ∀ i < n, ∀ s, iter g x i = some s → ok s

section Path
variable {A : Type} {g : A → Option A} {ok : A → Prop} {x y z : A} {T U : Nat}

theorem Path.id (g : A → Option A) (ok : A → Prop) (x : A) :
    Path g ok x x 0 :=
  ⟨0,Nat.le_refl _,rfl,by intro i hi; omega⟩

theorem Path.one (h : ok x) (e : g x=some y) :
    Path g ok x y 1 := by
  refine ⟨1,Nat.le_refl _,e,?_⟩
  intro i hi z he
  obtain rfl : i = 0 := by omega
  simp only [iter,Option.some.injEq] at he
  exact he ▸ h

theorem Path.trans (h : Path g ok x y T) (k : Path g ok y z U) :
    Path g ok x z (T+U) := by
  obtain ⟨n,hn,en,sn⟩ := h
  obtain ⟨m,hm,em,sm⟩ := k
  refine ⟨n+m,Nat.add_le_add hn hm,(iter_prefix en m).trans em,?_⟩
  intro i hi s hs
  by_cases h : i<n
  · exact sn i h _ hs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
  rw [iter_prefix en] at hs
  exact sm j (by omega) s hs

theorem Path.mono (h : Path g ok x y T) (le : T ≤ U) :
    Path g ok x y U := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,Nat.le_trans hn le,h⟩

theorem Path.complete (h : Path g ok x y T) (hy : ok y) (stop : g y = none) :
    ∀ i s, iter g x i = some s → ok s := by
  obtain ⟨n,_,en,sn⟩ := h
  intro i s hi
  rcases Nat.lt_trichotomy i n with lt|eq|gt
  · exact sn i lt s hi
  · subst i
    rw [en,Option.some.injEq] at hi
    exact hi ▸ hy
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le gt
    have e : iter g x (n+1)=none := by rw [iter,en,Option.bind_some,stop]
    rw [iter_add,e] at hi
    contradiction
end Path

/-- A bound on every *visited address*, not just on the nonblank cells
of the final configuration. -/
def Safe (L : Nat) (M : Machine H) (s : State M) : Prop :=
  ∀ h : Fin H, (s.2.work h).past.length ≤ L

def logWidth (w : Word) := (w.length+1).log2+1

/-- The address bound L gives H*(L+1) visited work cells overall.
Each cell has one of three mutable symbols, hence costs two bits. -/
def LogSpace (f : Word → Word) : Prop :=
  ∃ H, ∃ M : Machine H, ∃ C : Nat, ∀ w : Word,
   (∃ n, ∃ u : State M, iter (step M w) (initial M) n = some u ∧
       step M w u = none ∧ u.2.out = f w) ∧
   ∀ i s, iter (step M w) (initial M) i=some s →
     ∀ h, (s.2.work h).past.length+1 ≤ C * logWidth w

end FixedOctal.OneHead

