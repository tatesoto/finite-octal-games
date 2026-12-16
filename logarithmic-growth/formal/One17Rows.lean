import One17Split

/-! A row of 128 consecutive positions contains at most one exception.
The row intervals below deliberately overapproximate the clock tracks
and ignore all reachability constraints on the seven single sites. -/
namespace StopOctal.One17
def rowTest (r : Nat) : Bool :=
  let q := r/128
  let c := r%128
  (256≤q && q≤511 && c==8) ||
  (512≤q && q≤752 && c==20) ||
  (7168≤q && q≤7423 && c==6) ||
  (7424≤q && q≤7664 && c==18) ||
  (r==198457) || (r==231237) || (r==264017) || (r==722765) ||
  (r==1115971) || (r==1148751) || (r==1277952)

def Marked (n : Nat) := rowTest (n%C)=true

set_option maxHeartbeats 2000000
theorem marks : highs.all (fun s => rowTest s.1)=true := by decide +kernel

variable {m n z : Nat}

theorem High.marked (h : High n z) : Marked n := List.all_eq_true.mp marks _ h

theorem Low.marked (h : Low n z) (h' : z≠bg n) : Marked n := by
  have hh := h.resolve_left h'
  simp only [Marked,rowTest,shifted,change,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,C,D,Xf,X] at *
  omega

theorem Marked.bounds (h : Marked n) :
    n%128≤81 ∧ (n%2=0 → n%128=0 ∨ n%128=6 ∨ n%128=8 ∨ n%128=18 ∨ n%128=20) := by
  simp only [Marked,rowTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,C] at h
  omega

theorem same_row {r s : Nat} (hr : rowTest r=true) (hs : rowTest s=true)
    (he : r/128=s/128) : r=s := by
  simp only [rowTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *
  omega

theorem Marked.unique (hm : Marked m) (hn : Marked n) (he : m/128=n/128) : m=n := by
  have := same_row hm hn (by unfold C;omega)
  unfold C at this;omega

theorem Marked.out (h : Marked n) (hc : n%128=0) :
    n%C=O ∧ 65536<n ∧ ¬Marked (n-65536) := by
  simp only [Marked,rowTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,C,O] at *
  omega

def Stamped (f : Nat → Nat) :=
  ∀ n, Low n (f n) ∨ ∃ z, High n z ∧ f n=512+z

variable {f : Nat → Nat}

theorem Stamped.marked (h : Stamped f) (he : f m≠bg m) : Marked m := by
  rcases h m with hl|⟨_,hv,_⟩
  · exact hl.marked he
  · exact hv.marked

theorem Stamped.ordinary (h : Stamped f) (he : ¬Marked m) : f m=bg m :=
  Classical.byContradiction fun hx => he (h.marked hx)

theorem Stamped.other (h : Stamped f) (hx : f m≠bg m)
    (hr : m/128=n/128) (hn : m≠n) : f n=bg n :=
  h.ordinary (fun he => hn ((h.marked hx).unique he hr))

theorem Stamped.last (h : Stamped f) (hc : 81<m%128) : f m=bg m :=
  h.ordinary (fun he => Nat.not_le_of_gt hc he.bounds.1)

end StopOctal.One17
