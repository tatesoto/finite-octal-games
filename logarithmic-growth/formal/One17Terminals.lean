import One17Incoming

/-! The two fixed rows plus the three fixed sum sites. At each such site
all possible high inputs come from fixed rows and fill [0,label). -/
namespace StopOctal.One17
open Site Track

def Site.plain : Site → Nat
  | .row _ p => p.val
  | .head | .out | .clock => 0
  | _ => 13

def Site.down (a b : Site) :=
  (link a b).all fun r => decide (r=4 ∧ b.low=0 ∧ b.plain<a.plain)

def Site.up (a : Site) (z : Nat) :=
  Site.list.any fun b => decide (link a b=some 4 ∧ b.low=0 ∧ b.plain=z)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem terminal_cert : Site.list.all (fun a => decide (a.low≠0) ||
    (Site.list.all a.down && (List.range a.plain).all a.up))=true := by
  decide +kernel

namespace Plan
variable {s : Plan} {a b : Site} {ws : List Wire} {i j n m z r : Nat}

theorem plain_eq (s : Plan) (ha : a.low=0) : s.lit a 0 ∧ s.label a 0=a.plain := by
  cases a with
  | row t p => cases t <;> simp [low,lit,label,Site.plain] at *
  | _ => simp [low,lit,label,Site.plain] at *

theorem terminal (s : Plan) (ws : List Wire) (ha : a.At i n) (h : a.low=0) :
    IsMex (Unary (rules ws) s.word n) (s.label a i) := by
  have hz := ha.1.2 h
  subst i
  rw [isolated s ws ha (by intro p hp;rw [hp] at h;contradiction),(s.plain_eq h).2]
  have hc := List.all_eq_true.mp terminal_cert _ (listed a)
  simp only [h,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.and_eq_true] at hc
  constructor
  · rintro ⟨b,j,r,hv,_,he,hr,_⟩
    have hd := List.all_eq_true.mp hc.1 _ (listed b)
    unfold Site.down at hd
    rw [hr] at hd
    have hb : r=4 ∧ b.low=0 ∧ b.plain<a.plain := of_decide_eq_true hd
    have hj := hv.2 hb.2.1
    rw [hj,(s.plain_eq hb.2.1).2] at he
    exact Nat.ne_of_lt hb.2.2 he
  · intro z hz
    have hu := List.all_eq_true.mp hc.2 z (List.mem_range.mpr hz)
    obtain ⟨b,_,hb⟩ := List.any_eq_true.mp hu
    obtain ⟨hr,hb',he⟩ := of_decide_eq_true hb
    have hd := s.plain_eq hb'
    exact ⟨b,0,4,⟨by simp [hb'],fun _ => rfl⟩,hd.1,hd.2.trans he,hr,rfl⟩

end Plan
end StopOctal.One17
