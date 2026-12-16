import Observed

/-! A machine description with a numeric transition matrix. Its physical
input is the very same finite word which is being read as a description.
The matrix has one entry per *source* state and symbol, before loading,
so there is no circular dependence on the length of the name. -/
namespace StopOctal.Effective.Source
open StopOctal.Binary StopOctal.Tape
variable {X A : Type} {C : Context X} {g : X → Bits}
    {r : A → Bits} {u : X → List A} {k : X → Nat}

theorem length_bits (h : Computes C g) : Number C (fun x => (g x).length) := by
  have hf := foldr_bits (fun _ _ t => true::t) h (empty C)
    (fun n _ _ => (current C (id : Bits → Bits) n).cons true)
  apply hf.eq
  intro x
  dsimp only
  induction g x with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons,List.length_cons,ih];simp [num,List.replicate_succ]

theorem skip_bits (h : Computes C g) (hk : Number C k) :
    Computes C (fun x => (g x).drop (k x)) :=
  iterate_spec (id : Bits → Bits) hk (fun x m => (g x).drop m) (fun _ t => t.tail)
    h (fun n _ => (current C id n).tail) (fun _ _ => List.tail_drop.symm)

theorem read_bit (h : Computes C g) (hk : Number C k) :
    Boolean C (fun x => ((g x)[k x]?).getD false) := by
  apply ((skip_bits h hk).choose (bool C false) (bool C false) (bool C true)).eq
  intro x
  dsimp only
  rw [← List.head?_drop]
  cases (g x).drop (k x) with
  | nil => rfl
  | cons b l => cases b <;> rfl

theorem indexed (h : Many C r u) (hk : Number C k) (d : A) :
    Computes C (fun x => r (((u x)[k x]?).getD d)) := by
  have ht : Many C r (fun x => (u x).drop (k x)) :=
    iterate_spec (chain r) hk (fun x m => (u x).drop m) (fun _ t => t.tail) h
      (fun n _ => Many.tail (f:=Prod.snd) (current C (chain r) n))
      (fun _ _ => List.tail_drop.symm)
  apply (Many.headD ht (g:=fun _ => d) (constant C (r d))).eq
  intro x
  rw [List.headD_eq_head?_getD,List.head?_drop]

/-- State, written symbol and move of an embedded *ordinary* state.
Undefined source transitions go to state 0 without moving. -/
structure Triple where
  state : Nat
  write : Nat
  move : Nat

def repr3 (z : Triple) := pair (num z.state) (pair (num z.write) (num z.move))

def rowEntry (T : Program) (i : Fin T.q) (j : Fin T.a) : Triple :=
  match T.control.spec.transition i j with
  | none => ⟨0,j.val,1⟩
  | some d => ⟨1+d.state.val,d.write.val,direction d.move⟩

def matrix (T : Program) :=
  List.ofFn fun i : Fin T.q => List.ofFn fun j : Fin T.a => rowEntry T i j

def lookup (T : Program) (i j : Nat) : Triple :=
  ((((matrix T)[i]?).getD [])[j]?).getD ⟨0,0,1⟩

theorem lookup_valid (T : Program) (i : Fin T.q) (j : Fin T.a) :
    lookup T i.val j.val = rowEntry T i j := by
  simp [lookup,matrix,i.isLt,j.isLt]

def name (T : Program) : Bits :=
  pair (num T.q) (pair (num T.a)
    (pair (num T.control.start.val) (pair (num T.control.blank.val)
      (pair (num T.low.val) (pair (num T.high.val) (chain (chain repr3) (matrix T)))))))

structure Data {X : Type} (C : Context X) (p : X → Program) : Prop where
  q : Number C (fun x => (p x).q)
  a : Number C (fun x => (p x).a)
  start : Number C (fun x => (p x).control.start.val)
  blank : Number C (fun x => (p x).control.blank.val)
  low : Number C (fun x => (p x).low.val)
  high : Number C (fun x => (p x).high.val)
  entries : Many C (chain repr3) (fun x => matrix (p x))
  word : Computes C (fun x => name (p x))

theorem data {p : X → Program} (e : Extends (inputCtx name) C p) : Data C p := by
  have h := (input_value name).weaken e
  have h' := h
  unfold name at h'
  obtain ⟨hq,h'⟩ := pair_iff.mp h'
  obtain ⟨ha,h'⟩ := pair_iff.mp h'
  obtain ⟨hs,h'⟩ := pair_iff.mp h'
  obtain ⟨hb,h'⟩ := pair_iff.mp h'
  obtain ⟨hl,h'⟩ := pair_iff.mp h'
  obtain ⟨hh,hm⟩ := pair_iff.mp h'
  exact ⟨hq,ha,hs,hb,hl,hh,hm,h⟩

structure Available (C : Context X) (d : X → Triple) : Prop where
  state : Number C (fun x => (d x).state)
  write : Number C (fun x => (d x).write)
  move : Number C (fun x => (d x).move)

theorem Data.lookup {p : X → Program} (h : Data C p) {i j : X → Nat}
    (hi : Number C i) (hj : Number C j) :
    Available C (fun x => Source.lookup (p x) (i x) (j x)) := by
  have r := indexed h.entries hi []
  have v := indexed (r:=repr3) (u:=fun x => ((matrix (p x))[i x]?).getD []) r hj ⟨0,0,1⟩
  have he : Computes C (fun x => repr3 (Source.lookup (p x) (i x) (j x))) := v
  unfold repr3 at he
  obtain ⟨hs,hv⟩ := pair_iff.mp he
  obtain ⟨hw,hm⟩ := pair_iff.mp hv
  exact ⟨hs,hw,hm⟩
end StopOctal.Effective.Source

