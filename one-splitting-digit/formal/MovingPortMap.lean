import MovingSwitch
import MovingBoard

/-! A more local presentation of the readout hypotheses: bind the
finite list of observed signals to the ports of a delayed NOR system,
and check the special erasure address directly from its two options. -/
namespace Moving.Assembly
open StopOctal Binary Moving.Early Moving.Serial Moving.Frame

theorem coordinate (u : List Sig) (i : Nat) :
    (∀ n, ¬display u n i) ∨ ∃ X, X∈u ∧ ∀ n, display u n i ↔ X n := by
  induction u generalizing i with
  | nil => exact .inl (fun _ h => h)
  | cons X u ih =>
    cases i with
    | zero => exact .inr ⟨X,List.mem_cons.mpr (.inl rfl),fun _ => Iff.rfl⟩
    | succ i =>
      rcases ih i with h|⟨Y,hy,h⟩
      · exact .inl h
      · exact .inr ⟨Y,List.mem_cons.mpr (.inr hy),h⟩

variable {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
  {R : Rules} {v : Sig} {r : Run a s P w}

structure Circuit (r : Run a s P w) (R : Rules) where
  ι : Type
  keys : List ι
  total : Network.Covers keys
  p : Switch.Places ι
  count : p.C=a.C
  N : Switch.Program ι
  pulses : ι → Sig
  wiring : Switch.Solves (27*s) (8*(s+a.beta)) N pulses
  options : Switch.Ledger p R s a.beta N
  includes : ∀ X, X∈r.wires → ∃ i, X=pulses i
  key : ι
  reads : r.signals.del=pulses key
  erase : ∀ j, 5*s≤j → Switch.Port R (p.atRow a.Z (j+3*s)) 0 4
    ((game R (p.atRow (p.Y false key) j) ^^^ 8)=0)

namespace Circuit

variable (c : Circuit r R)
include c

theorem inverse : Lift.Reads a s r.signals (game R) := by
  apply Switch.reads c.options c.count a.offset c.wiring
  intro i
  rcases coordinate r.wires i with h|⟨X,hi,hx⟩
  · exact .inl h
  · obtain ⟨j,rfl⟩ := c.includes X hi
    exact .inr ⟨j,hx⟩

theorem deleted {t : Nat} (ht : 27*s≤t) :
    Loss (game R) (addr a.Z (19*s) a.C t) ↔ ¬r.signals.del t := by
  have e := (Switch.erasure_port c.options (by omega : 5*s≤t-22*s)
      c.key a.Z (c.erase _ (by omega))).2
  rw [Nat.sub_add_cancel (by omega),c.count,Switch.identifies c.options a.offset c.wiring] at e
  rw [c.reads]
  exact e

end Circuit

def Column (a : Parameters) (s n : Nat) := ∃ t, 49*s≤t ∧ n=addr a.Z (19*s) a.C t

theorem column_hit {n : Nat} (hn : a.Z+30*s*a.C≤n)
    (hi : image a.Z (19*s) a.C r.signals.del n) : Column a s n := by
  obtain ⟨t,ht,_,rfl⟩ := hi
  unfold addr at hn
  exact ⟨t,by
    have := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hn) a.pos
    omega,rfl⟩

theorem column_image {t : Nat} (ht : 49*s≤t) :
    image a.Z (19*s) a.C r.signals.del (addr a.Z (19*s) a.C t) ↔ r.signals.del t := by
  constructor
  · rintro ⟨j,hj,he,eq⟩
    unfold addr at eq
    have := Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_left_cancel eq)
    exact (show j=t by omega) ▸ he
  · exact fun e => ⟨t,by omega,e,rfl⟩

structure Background (a : Parameters) (s : Nat) (v : Sig) (R : Rules) : Prop where
  period : Per v a.C
  root : ∃ ell x, a.C=Marker.C ell ∧
    Marker.marks (Marker.sample v x (2*Marker.R ell)) (Marker.M ell) ∧
    x%(2*Marker.R ell)≠a.Z%(2*Marker.R ell)
  onZ : ∀ n, Column a s n → v n
  away : ∀ n, a.Z+30*s*a.C≤n → ¬Column a s n → (Loss (game R) n ↔ v n)

theorem Circuit.outcomes (c : Circuit r R) (e : Background a s v R) :
    Lift.Erasures a s r.signals.del v (game R) := by
  refine ⟨e.period,e.root,?_,fun n hn hi => e.onZ n (column_hit hn hi)⟩
  intro n hn
  by_cases h : Column a s n
  · have hv := e.onZ n h
    obtain ⟨t,ht,rfl⟩ := h
    rw [c.deleted (by omega),column_image ht,and_iff_right hv]
  · have neg : ¬image a.Z (19*s) a.C r.signals.del n := fun hi => h (column_hit hn hi)
    rw [e.away n hn h,and_iff_left neg]

theorem local_of_ports (c : Circuit r R) (e : Background a s v R)
    {l : Terminal.Layout} (hc : l.C=a.C) (hd : l.d=a.d)
    (ht : Contacts l s r.signals.recs R)
    (hp : (size r.signals.recs).finite →
      ∀ j, j<a.C → Lift.Paint r.signals (Lift.column (game R) a.C j)) :
    Local a s r.signals R v := ⟨⟨l,hc,hd,ht⟩,c.outcomes e,c.inverse,hp⟩

end Moving.Assembly
