import TransducerSearch
import DataList

/-! Converse direction: simulate the machine for a bounded number
of steps, search for its first undefined transition, and copy the
binary output starting at the head. The padding blanks of the finite
zipper are ignored only after proving that they hide no output. -/
namespace StopOctal.Transducer
open Binary Steps Listed Assembler

open Effective

variable {T : Binary.Program} {w v : Bits} {k n : Nat} {c : Tape.Config T.q T.a}

def halted (T : Binary.Program) (w : Bits) (k : Nat) :=
  (ZipTape.query T.control.spec (ZipTape.atTime T.control.spec (T.input w) k)).isNone

theorem before {P : Partial.Spec T.q T.a} {u : List (Fin T.a)}
    (hn : Partial.run P u n=some c) (hk : k<n) :
    ∃ d, Partial.run P u k=some d ∧ Partial.instruction P d≠none := by
  rw [partial_iter] at hn ⊢
  cases he : iter (Partial.tick P) (Partial.initial P u) k with
  | none => exact False.elim (Nat.lt_asymm hk (suffix hn he).1)
  | some d =>
    refine ⟨d,rfl,?_⟩
    intro hh
    have hx : Partial.tick P d=none := by rw [Partial.tick,hh];rfl
    have := (suffix hn (last_step he hx)).1
    omega

theorem hit (hn : Partial.run T.control.spec (T.input w) n=some c)
    (hh : Partial.instruction T.control.spec c=none) : halted T w n=true := by
  rw [halted,←(ZipTape.trace hn).query_eq,hh]
  rfl

theorem miss (hn : Partial.run T.control.spec (T.input w) n=some c)
    (hk : k<n) : halted T w k=false := by
  obtain ⟨d,hd,hi⟩ := before hn hk
  rw [halted,←(ZipTape.trace hd).query_eq]
  cases he : Partial.instruction T.control.spec d with
  | none => exact False.elim (hi he)
  | some _ => rfl

structure Stream where
  data : Bits

instance : Serial Stream where
  pack x := x.data
  inj := by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg Stream.mk h

def emitHead (T : Binary.Program) (i : Fin T.a) (b : Stream) :=
  Stream.mk ((interpret T i).toList ++ b.data)

def decodeList (T : Binary.Program) (l : List (Fin T.a)) :=
  (l.foldr (emitHead T) ⟨[]⟩).data

theorem decode_cons (T : Binary.Program) (b : Fin T.a) (l : List (Fin T.a)) :
    decodeList T (b::l)=(interpret T b).toList ++ decodeList T l := rfl

theorem read_exact (h : Clean T) (l : List (Fin T.a)) (v : Bits)
    (he : ∀ i, interpret T (ZipTape.read T.control.spec l i)=v[i]?) :
    decodeList T l=v := by
  induction l generalizing v with
  | nil =>
    have hi : interpret T T.control.spec.blank=v[0]? := he 0
    rw [blank h] at hi
    cases v with
    | nil => rfl
    | cons b l => cases hi
  | cons b l ih =>
    have hi : interpret T b=v[0]? := he 0
    have ht : ∀ i, interpret T (ZipTape.read T.control.spec l i)=v.tail[i]? := by
      intro i
      rw [←ZipTape.read_next T.control.spec b l i,he]
      simp
    rw [decode_cons,hi,ih v.tail ht]
    cases v <;> rfl

theorem recover (h : Clean T) (hn : Partial.run T.control.spec (T.input w) n=some c)
    (hp : c.head=0) (ht : c.tape=(Partial.initial T.control.spec (T.input v)).tape) :
    decodeList T (ZipTape.atTime T.control.spec (T.input w) n).right=v := by
  apply read_exact h
  intro i
  rw [←(ZipTape.trace hn).right i,hp,ht,Int.zero_add,input_read h v i]

variable {X : Type} {C : Context X} {u : X → Bits} {f : Bits → Bits}

theorem decode_ready {l : X → List (Fin T.a)} (h : Many C finNum l) :
    Effective.Computes C (fun x => decodeList T (l x)) := by
  have hs : Gets C l := h
  have hz : Gets C (fun _ => Stream.mk []) := known _ _
  have hf : Gets C (fun x => (l x).foldr (emitHead T) ⟨[]⟩) := by
    apply hs.foldr hz (fun _ => emitHead T)
    intro Y D p e i b hi hb
    exact finite_cases (i:=i) hi.bits (fun j y => (emitHead T j (b y)).data)
      (fun j => (constant D (interpret T j).toList).append hb.bits)
  exact hf.bits

theorem Computes.apply (h : Computes f) (hu : Effective.Computes C u) :
    Effective.Computes C (fun x => f (u x)) := by
  obtain ⟨D,hd,hw⟩ := h
  let time (x : X) := Classical.choose (hw (u x))
  have htime (x : X) : ∃ c, Partial.run D.control.spec (D.input (u x)) (time x)=some c ∧
      Partial.instruction D.control.spec c=none ∧ c.head=0 ∧
      c.tape=(Partial.initial D.control.spec (D.input (f (u x)))).tape :=
    Classical.choose_spec (hw (u x))
  have ht : Number C time := by
    apply least_total (fun x i => halted D (u x) i) time
    · intro r _
      have hn : Number (C.extend num r) Prod.snd := current _ _ _
      exact (ZipTape.bounded (hu.lift num r) hn D).halted D.control.spec
    · intro x
      obtain ⟨c,hn,hh,_⟩ := htime x
      exact hit hn hh
    · intro x k hk
      obtain ⟨c,hn,_⟩ := htime x
      exact miss hn hk
  apply (decode_ready (T:=D) (ZipTape.bounded hu ht D).right).eq
  intro x
  obtain ⟨c,hn,_,hp,ht⟩ := htime x
  exact recover hd hn hp ht

theorem equivalence (f : Bits → Bits) :
    Computes f ↔ Effective.Computes (inputCtx id) f :=
  ⟨fun h => h.apply (input_value id),of_effective⟩

theorem Computes.comp {g : Bits → Bits} (hf : Computes f) (hg : Computes g) :
    Computes (fun x => f (g x)) :=
  of_effective (hf.apply ((equivalence g).mp hg))

end StopOctal.Transducer

