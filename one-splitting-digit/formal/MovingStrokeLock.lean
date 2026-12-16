import MovingStrokeLive

/-! A nominally dangerous mixed contact is in fact high/high.
The actual translated child is a required member of its pair. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Catalogue
variable {n i j x y v u a b w k l r t : Nat} {X Y Z' : Mark} {I : Ink} {G : Int → Prop}

theorem HighSpot.backwards (hn : 15≤n)
    (p : HighSpot n I x u X i j) (q : HighSpot n I y v Y a b)
    (ht : y+Demand.lag n I.s<x) (h : Contact n Y Z' X) (hz : Z'.valid n)
    (hb : b=0) (hk : i=a+k+I.s) :
    x-(y+Demand.lag n I.s)+j*radix n=loc n Z'+k*span n := by
  have e := p.coord;have f := q.coord
  have g := high_address hn q.valid hz p.valid h
  rw [hb,Nat.zero_mul] at f
  rw [hk,Nat.add_mul,Nat.add_mul] at e
  unfold Demand.lag at ht ⊢
  omega

theorem HighSpot.basecase (hn : 15≤n)
    (p : HighSpot n I x u X i j) (q : HighSpot n I y v Y a b)
    (ht : y+Demand.lag n I.s<x) (h : Contact n Y Z' X) (hz : Z'.valid n)
    (hxy : j=0 ∧ b=0 ∧ i=a+k*I.s+I.s) (ss : singles Z'=some (k,l)) :
    4≤render n G I (x-(y+Demand.lag n I.s)) := by
  have c := p.backwards hn q ht h hz hxy.2.1 hxy.2.2
  rw [hxy.1,Nat.zero_mul,Nat.add_zero] at c
  rw [high_single hn hz ss c]
  exact single_high ss

theorem HighSpot.relay (hn : 15≤n)
    (p : HighSpot n I x u X i j) (q : HighSpot n I y v Y a b)
    (ht : y+Demand.lag n I.s<x) (h : Contact n Y Z' X) (hz : Z'.valid n)
    (hb : b=0) (hi : Live (a+k*I.s+I.s) i j) (ss : paired Z'=some (k,l)) :
    4≤render n G I (x-(y+Demand.lag n I.s)) := by
  have g := p.backwards hn (k:=i-a-I.s) q ht h hz hb (by unfold Live at hi;omega)
  exact high_pair hn hz ss (by unfold Live at hi ⊢;omega) g

theorem HighSpot.t_wire (p : HighSpot n I x u (.T k) i j) :
    j=0 ∧ u=(if 0<k ∧ k%2=0 then 11 else 8) ∧ I.bit k (i+14*I.s) := by
  obtain ⟨l,hl,h⟩ := p.data (by simp) (by simp)
  have hv := p.high
  change u=(if j=0 then dropInk (I.bit k (i+14*I.s)) l (if 0<k ∧ k%2=0 then 11 else 8) else l) at h
  unfold dropInk at h;split at h
  · split at h
    · exact ⟨by assumption,h,by assumption⟩
    · omega
  · omega

theorem locked_pair (hn : 15≤n) (ha : Awake I)
    (p : HighSpot n I x u X i j) (q : HighSpot n I y v Y a b)
    (ht : y+Demand.lag n I.s<x) (h : Demand.lock X=some Y) :
    4≤render n G I (x-(y+Demand.lag n I.s)) := by
  cases X <;> simp [Demand.lock] at h
  all_goals subst Y
  case M =>
    have hp := p.one (u:=1) (v:=5) rfl (by simp)
    have hq := q.towerQ rfl
    exact p.basecase (Z':=.pM) (k:=0) (l:=4) hn q ht (.inl ⟨.inl rfl,rfl⟩) trivial (by omega) rfl
  case L e =>
    have hp := p.one (u:=1) (v:=4) rfl (by simp)
    have hq := q.one (u:=0) (v:=4) rfl (by simp)
    have c := p.backwards (Z':=.Q) (k:=0) hn q ht (.inr ⟨.inl rfl,rfl⟩) trivial hq.2.1 (by omega)
    rw [hp.2.1,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero,tower_site] at c
    rw [c,render_Q hn];decide
  case W =>
    have hp := p.one (u:=2) (v:=4) rfl (by simp)
    have hq := q.one (u:=1) (v:=4) rfl (by simp)
    exact p.basecase (Z':=.pW) (k:=0) (l:=4) hn q ht (.inr ⟨rfl,rfl⟩) trivial (by omega) rfl
  case WW =>
    have hp := p.one (u:=4) (v:=4) rfl (by simp)
    have hq := q.one (u:=1) (v:=4) rfl (by simp)
    exact p.basecase (Z':=.W) (k:=2) (l:=4) hn q ht (.inl ⟨rfl,rfl⟩) trivial (by omega) rfl
  case phase c =>
    have hq := q.one (u:=1) (v:=4) rfl (by simp)
    cases c with
    | origin =>
      have hp := p.one (u:=4) (v:=4) rfl (by simp)
      exact p.basecase (Z':=.phase2 .origin) (k:=2) (l:=4) hn q ht (.inl ⟨rfl,rfl⟩) trivial (by omega) rfl
    | gate d =>
      have hp := p.live (u:=4) (v:=4) rfl
      exact p.relay (Z':=.phase2 (.gate d)) (k:=2) (l:=4) hn q ht (.inl ⟨rfl,rfl⟩)
        p.valid hq.2.1 (by unfold Live at hp ⊢;omega) rfl
  case phase2 c =>
    have hq := q.one (u:=1) (v:=4) rfl (by simp)
    cases c with
    | origin =>
      have hp := p.one (u:=2) (v:=4) rfl (by simp)
      exact p.basecase (Z':=.pPhase2 .origin) (k:=0) (l:=4) hn q ht (.inl ⟨rfl,rfl⟩) trivial (by omega) rfl
    | gate d =>
      have hp := p.live (u:=2) (v:=4) rfl
      exact p.relay (Z':=.pPhase2 (.gate d)) (k:=0) (l:=4) hn q ht (.inl ⟨rfl,rfl⟩)
        p.valid hq.2.1 (by unfold Live at hp ⊢;omega) rfl
  case U c =>
    have hq := q.one (u:=3) (v:=9) rfl (by simp)
    have hp := p.u_wire
    have := ha.bit _ _ hp.2.2
    exact p.relay (Z':=.Y c) (k:=5) (l:=11) hn q ht (.inl ⟨rfl,rfl⟩)
      p.valid hq.2.1 (by unfold Live;omega) rfl
  case T c =>
    have hq := q.one (u:=3) (v:=9) rfl (by simp)
    have hp := p.t_wire
    have := ha.bit _ _ hp.2.2
    exact p.relay (Z':=.X c) (k:=2) (l:=8) hn q ht (.inl ⟨rfl,rfl⟩)
      p.valid.1 hq.2.1 (by unfold Live;omega) rfl

theorem mixed_check (hn : 15≤n) (ho : n%2=1) (hs : top n<I.s) (ha : Awake I) : Mixed n I := by
  intro x hx hl y _ _ ht hb hp
  obtain ⟨X,_,_,p⟩ := high_spot hn ho ha hx
  obtain ⟨Y,_,_,q⟩ := high_spot hn ho ha (show 4≤render n (Demand.J n) I y by omega)
  by_cases e : Demand.insured (Demand.role n X) (Demand.role n Y) = true
  · exact .inl (locked_pair hn ha p q ht (Demand.locked e))
  by_cases hi : 4≤render n (Demand.J n) I (x-(y+Demand.lag n I.s))
  · exact .inl hi
  · exact .inr (Demand.ordinary_case hn ho p q ht (Demand.can_test hn hs p q ht hl e)
      (Demand.is_relevant hn ho p q ht hb hp) (by omega))

end Moving.AddressBook
