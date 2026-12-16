import One17Sites

/-! Non-fixed contacts. Increasing the encoded lag does not change the
residue test. All coincident static rows would require a negative source
index and are excluded before passing to the label argument. -/
namespace StopOctal.One17
namespace Wire
def normal : Wire → Wire
  | .seed _ s => .seed 0 s
  | .lag _ s => .lag 0 s
  | .mask _ s => .mask 0 s
def list : List Wire :=
  ((List.finRange 3).map (.seed 0)) ++
  ((List.finRange 3).map (.lag 0)) ++
  ((List.finRange 2).map (.mask 0))
theorem listed (w : Wire) : w.normal∈list := by
  cases w <;> simp [normal,list]
theorem congr (w : Wire) : amount w%C=amount w.normal%C := by
  cases w <;> simp only [normal,amount,C,D] <;> omega
end Wire

namespace Site
open Track

def rel : Wire → Site → Site → Bool
  | .seed _ s, .row .run i, .yf => i.val==13+s.val
  | .lag _ s, .row .run i, .yfr
  | .lag _ s, .row .first i, .yf
  | .lag _ s, .row .terminal i, .yft => i.val==13+s.val
  | .mask _ s, .row .run i, .ytr
  | .mask _ s, .row .first i, .yft
  | .mask _ s, .row .terminal i, .ytt => i.val==10+s.val
  | _, _, _ => false

def route : Wire → Site → Site → Nat → Nat → Prop
  | .seed k s, .row .run i, .yf, a, _ => i.val=13+s.val ∧ a=k+1
  | .lag k s, .row .run i, .yfr, a, b => i.val=13+s.val ∧ a=b+k+1
  | .mask k s, .row .run i, .ytr, a, b => i.val=10+s.val ∧ a=b+k+2
  | _, _, _, _, _ => False

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem verified_wires : list.all (fun a => list.all (fun b =>
    Wire.list.all fun w =>
      (((b.offset+amount w)%C == a.offset%C) == rel w a b)))=true := by
  decide +kernel

variable {a b : Site} {i j n m : Nat} {w : Wire}

theorem contact (ha : a.At i n) (hb : b.At j m) (he : m+amount w=n) :
    rel w.normal a b=true := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp verified_wires a (listed a)) b (listed b)) _ (Wire.listed w)
  have hr : (b.offset+amount w.normal)%C=a.offset%C := by
    rw [Nat.add_mod,←w.congr,←hb.res,←Nat.add_mod,he,ha.res]
  rw [hr] at hh
  simpa using hh.symm

theorem rel_same (w : Wire) (a b : Site) : rel w.normal a b = rel w a b := by
  cases w <;> cases a <;> try rfl
  all_goals
    rename_i t i
    cases t <;> cases b <;> rfl

theorem wire (ha : a.At i n) (hb : b.At j m) (w : Wire) :
    m+amount w=n ↔ route w a b i j := by
  have hx := ha.2
  have hy := hb.2
  have hf : a.low≠0 ∨ i=0 := if h : a.low=0 then .inr (ha.1.2 h) else .inl h
  have hg : b.low≠0 ∨ j=0 := if h : b.low=0 then .inr (hb.1.2 h) else .inl h
  constructor
  · intro he
    have hh := contact ha hb he
    rw [rel_same] at hh
    all_goals
      unfold rel at hh
      split at hh <;> try contradiction
      all_goals
        simp only [amount,offset,low,route,C,Rf,R,T,D,beq_iff_eq] at *
        omega
  · intro hr
    unfold route at hr
    split at hr <;> try contradiction
    all_goals
      simp only [amount,offset,low,C,R,D] at *
      omega

end Site
end StopOctal.One17
