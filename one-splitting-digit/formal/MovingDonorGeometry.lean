import MovingDemands

/-! Positive witness partners avoid every marked column. The one-delay
cases have nominal margin at least 110, whereas a split costs <20. -/
namespace Moving.Addr.Demand
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

def lower : Role → Int
  | .A => 13300
  | .D => 2500
  | .E => 11400
  | .I => 2100
  | .J => 2000
  | .M => 1100
  | .Xp | .Xa | .Xs => 5000
  | _ => 0

def upper : Role → Int
  | .A => 13300
  | .D => 2500
  | .E => 11400
  | .G => 2500
  | .H => 2500
  | .I => 2100
  | .J => 2000
  | .LD => 1390
  | .LH => 1390
  | .LV => 1890
  | .M => 1100
  | .O => 10000
  | .Q => 500
  | .RR => 5010
  | .V => 3000
  | .pI => 700
  | .pJ => 600
  | .pLD => 880
  | .pM => 590
  | _ => 0

theorem donor_upper (n : Nat) {b : Role} (hf : fixed b) : (donor b).time n=upper b := by
  cases b <;> try contradiction
  all_goals rfl

theorem mark_lower (hn : 15≤n) (hx : x.valid n) : lower (role n x) ≤ x.time n := by
  have h0 : 0≤x.time n := by have := x.clock_bounds hn hx;omega
  cases x <;> try exact h0
  case E0 e => cases e <;> exact of_decide_eq_true rfl
  case L e => cases e <;> exact h0
  case pL e => cases e <;> exact h0
  case X i =>
    have h := (x_times (i:=i) hn hx).1
    simp only [role,catX];split <;> try exact h
    split <;> exact h
  case pX i | T i | Y i | U i =>
    simp only [role,catX,catY];split <;> try exact h0
    split <;> exact h0
  case K i j | B i j | S i | R i =>
    simp only [role];split <;> exact h0
  case phase e | phase2 e | pPhase2 e =>
    cases e
    · exact h0
    · simp only [role,catY];split <;> try exact h0
      split <;> exact h0
  all_goals exact of_decide_eq_true rfl

def clear (a b : Role) :=
  roles.all fun c => decide ((info a).phi-(info b).phi-15000≠(info c).phi)

def shortOK (a : Role) :=
  (supply a).all fun m => clear a m.2 &&
    decide (whenNeeded a m.1=(info m.2).lead+1 → upper m.2+110≤lower a)

set_option maxHeartbeats 3000000 in
theorem short_all (a : Role) : shortOK a := by
  cases a <;> decide +kernel

theorem close_entry (hn : 15≤n) (hx : x.valid n) {k : Nat} {b : Role}
    (he : (k,b)∈supply (role n x))
    (h : whenNeeded (role n x) k=(info b).lead+1) :
    (donor b).time n+110≤x.time n := by
  have hc := List.all_eq_true.mp (short_all (role n x)) _ he
  have hm := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
  rw [donor_upper n (entry_ok _ _ he).1]
  exact Int.le_trans (hm h) (mark_lower hn hx)

theorem free_entry (hn : 15≤n) (ho : n%2=1) (hx : x.valid n) (hz : z.valid n)
    {k : Nat} {b : Role} (he : (k,b)∈supply (role n x)) :
    (x.addr n-(donor b).addr n-split n)%R (ell n) ≠ z.addr n%R (ell n) := by
  intro h
  obtain ⟨hd,hr,_⟩ := fixed_sound n b (entry_ok _ _ he).1
  let t := x.recipe n-(donor b).recipe n-Term.point .split
  have ht : t.valid n := ⟨⟨x.good hn hx,(donor b).good hn hd⟩,trivial⟩
  have hl : t.size≤31 := by
    change (x.recipe n).size+((donor b).recipe n).size+1≤31
    have := x.small n;have := (donor b).small n;omega
  have eq := (Term.column hn ht (z.good hn hz) hl (Nat.le_trans (z.small n) (by decide))).mp h
  have hp : x.lowPhase n-(donor b).lowPhase n-15000=z.lowPhase n :=
    Term.same_eval hn ht (z.good hn hz) eq (Atom.phase n)
  rw [(reads hn ho hx).1,(reads hn ho hd).1,(reads hn ho hz).1,hr] at hp
  have hc := List.all_eq_true.mp (short_all (role n x)) _ he
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1
    (role n z) (roles_all _)) hp


end Moving.Addr.Demand
