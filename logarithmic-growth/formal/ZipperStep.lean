import EffectiveSearch
import EffectiveChain

/-!
Every fixed partial machine can be simulated for a bounded number
of steps by operations on two finite lists. The left list starts at
the left neighbor; the right list starts at the scanned cell. Blanks
off either end are implicit. Undefined instructions freeze the zipper.
-/
namespace StopOctal.ZipTape
open Tape Partial Effective

structure View (q a : Nat) where
  state : Fin q
  left : List (Fin a)
  right : List (Fin a)

variable {q a : Nat}

def read (P : Spec q a) (xs : List (Fin a)) (i : Nat) : Fin a := xs[i]?.getD P.blank

theorem read_cons (P : Spec q a) (v : Fin a) (xs : List (Fin a)) :
    read P (v::xs) 0=v := rfl

theorem read_next (P : Spec q a) (v : Fin a) (xs : List (Fin a)) (i : Nat) :
    read P (v::xs) (i+1)=read P xs i := by simp [read]

theorem read_tail (P : Spec q a) (xs : List (Fin a)) (i : Nat) :
    read P xs.tail i=read P xs (i+1) := by
  cases xs <;> simp [read]

theorem read_head (P : Spec q a) (xs : List (Fin a)) :
    read P xs 0=xs.headD P.blank := by cases xs <;> rfl

def init (P : Spec q a) (u : List (Fin a)) : View q a := ⟨P.start,[],u⟩

def query (P : Spec q a) (v : View q a) := P.transition v.state (read P v.right 0)

def exec (P : Spec q a) (v : View q a) (d : Action q a) : View q a :=
  match d.move with
  | .stay => ⟨d.state,v.left,d.write :: v.right.tail⟩
  | .right => ⟨d.state,d.write :: v.left,v.right.tail⟩
  | .left => ⟨d.state,v.left.tail,read P v.left 0 :: d.write :: v.right.tail⟩

def advance (P : Spec q a) (v : View q a) :=
  match query P v with
  | none => v
  | some d => exec P v d

structure Describes (P : Spec q a) (c : Config q a) (v : View q a) : Prop where
  state : c.state=v.state
  right (i : Nat) : c.tape (c.head+i)=read P v.right i
  left (i : Nat) : c.tape (c.head-((i:Int)+1))=read P v.left i

variable {P : Spec q a} {c : Config q a} {v : View q a}

theorem initial_ok (P : Spec q a) (u : List (Fin a)) :
    Describes P (Partial.initial P u) (init P u) := by
  constructor
  · rfl
  · intro i
    by_cases h : i<u.length
    · simp [Partial.initial,init,loaded,read,h]
    · simp [Partial.initial,init,loaded,read,h]
  · intro i
    have h : ¬0≤0-((i:Int)+1) := by omega
    simp only [Partial.initial,init,loaded,h,false_and,↓reduceIte]
    simp [read]

theorem Describes.query_eq (h : Describes P c v) : instruction P c=query P v := by
  have hc := h.right 0
  simp only [Int.ofNat_zero,Int.add_zero] at hc
  rw [instruction,query,h.state,hc]

theorem Describes.exec_ok (h : Describes P c v) (d : Action q a) :
    Describes P (execute c d) (exec P v d) := by
  cases hm : d.move with
  | stay =>
    constructor
    · simp [exec,execute,hm]
    · intro i
      cases i with
      | zero => simp [exec,execute,hm,delta,read_cons]
      | succ i =>
        simp only [exec,execute,hm,delta,Int.add_zero,read_next,read_tail]
        rw [ite_eq_right (by omega)]
        exact h.right _
    · intro i
      simp only [exec,execute,hm,delta,Int.add_zero]
      rw [ite_eq_right (by omega)]
      exact h.left _
  | right =>
    constructor
    · simp [exec,execute,hm]
    · intro i
      simp only [exec,execute,hm,delta,read_tail]
      rw [ite_eq_right (by omega),← h.right]
      congr 1;omega
    · intro i
      cases i with
      | zero => simp [exec,execute,hm,delta,read_cons]
      | succ i =>
        simp only [exec,execute,hm,delta,read_next]
        rw [ite_eq_right (by omega),← h.left]
        congr 1;omega
  | left =>
    constructor
    · simp [exec,execute,hm]
    · intro i
      cases i with
      | zero =>
        simp only [exec,execute,hm,delta,read_cons]
        rw [ite_eq_right (by omega),← h.left]
        congr 1;omega
      | succ i =>
        cases i with
        | zero =>
          simp only [exec,execute,hm,delta,read_next,read_cons]
          rw [ite_eq_left (by omega)]
        | succ i =>
          simp only [exec,execute,hm,delta,read_next,read_tail]
          rw [ite_eq_right (by omega),← h.right]
          congr 1;omega
    · intro i
      simp only [exec,execute,hm,delta,read_tail]
      rw [ite_eq_right (by omega),← h.left]
      congr 1;omega

def atTime (P : Spec q a) (u : List (Fin a)) (n : Nat) :=
  recur (init P u) (fun _ => advance P) n

theorem trace {u : List (Fin a)} {n : Nat} (h : Partial.run P u n=some c) :
    Describes P c (atTime P u n) := by
  induction n generalizing c with
  | zero =>
    cases h
    exact initial_ok P u
  | succ n ih =>
    rw [Partial.run] at h
    cases he : Partial.run P u n with
    | none => rw [he] at h; cases h
    | some old =>
      have ho := ih he
      simp only [he,Option.bind_some,tick,ho.query_eq] at h
      cases hq : query P (atTime P u n) with
      | none => rw [hq] at h;cases h
      | some d =>
        rw [hq] at h
        cases h
        change Describes P (execute old d) (advance P (atTime P u n))
        rw [advance,hq]
        exact ho.exec_ok d

theorem halts (P : Spec q a) (u : List (Fin a)) :
    Halts P u ↔ ∃ n, (query P (atTime P u n)).isNone=true := by
  constructor
  · rintro ⟨n,c,h,he⟩
    exact ⟨n,by rw [← (trace h).query_eq,he];rfl⟩
  · rintro ⟨n,h⟩
    cases he : Partial.run P u n with
    | none => exact (halts_iff _ _).mpr ⟨n,he⟩
    | some c => exact ⟨n,c,he,by rw [(trace he).query_eq];simpa using h⟩

end StopOctal.ZipTape


