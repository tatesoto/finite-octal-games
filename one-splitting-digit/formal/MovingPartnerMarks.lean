import MovingTerminalCut

/-! The sixteen terminal partner requests.  None can hit a marked
column. Their prescribed background values are jointly consistent
with one another and with all requested colours at base marks. -/
namespace Moving.AddressBook
open Moving.Addr
variable {n : Nat} {a b q u : Bool} {z : Mark} {v : List Int} {d : Int}

def partner (n : Nat) (a b q u : Bool) :=
  (tip a b).recipe n-(tip q u).recipe n-Term.point .split

def shade (a q : Bool) : Int := if q=a then 1 else 2

theorem partner_valid (h : 15≤n) (a b q u : Bool) : (partner n a b q u).valid n :=
  ⟨⟨(tip a b).good h (tip_valid n _ _),(tip q u).good h (tip_valid n _ _)⟩,trivial⟩

theorem partner_size (n : Nat) (a b q u : Bool) : (partner n a b q u).size≤31 := by
  change ((tip a b).recipe n).size+((tip q u).recipe n).size+1≤31
  have := Mark.small n (tip a b);have := Mark.small n (tip q u);omega

theorem partner_address (n : Nat) (a b q u : Bool) :
    (partner n a b q u).eval (Atom.addr n) =
      (tip a b).addr n-(tip q u).addr n-Addr.split n := rfl

theorem partner_stamp (n : Nat) (a b q u : Bool) :
    (partner n a b q u).eval fingerprint =
      (if q=a then -49 else if a then -613 else 515) := by
  cases a <;> cases q <;> rfl

theorem disjoint_stamp (n : Nat) (a b q u : Bool) (z : Mark) :
    (partner n a b q u).eval fingerprint≠stamp n z := by
  intro e
  have t := (stamp_mem n z).2
  rw [←e,partner_stamp] at t
  cases a <;> cases q <;> exact absurd t (of_decide_eq_true rfl)

theorem apart (h : 15≤n) (a b q u : Bool) (hz : z.valid n) :
    coords n (partner n a b q u)≠coords n (z.recipe n) := by
  intro e
  exact disjoint_stamp n a b q u z
    (Term.same_eval h (partner_valid h a b q u) (z.good h hz) e fingerprint)

theorem unmarked (h : 15≤n) (a b q u : Bool) (hz : z.valid n) :
    ((tip a b).addr n-(tip q u).addr n-Addr.split n)%R (ell n) ≠ z.addr n%R (ell n) := by
  intro e
  exact apart h a b q u hz ((Term.column h (partner_valid h a b q u) (z.good h hz)
    (partner_size _ _ _ _ _) (Nat.le_trans (z.small n) (by decide))).mp e)

theorem partner_sign (n : Nat) (a b q u : Bool) :
    (partner n a b q u).eval Atom.parity%2=shade a q%2 := by
  cases a <;> cases q <;> rfl

theorem tip_phase (n : Nat) (a b : Bool) :
    (tip a b).lowPhase n=if a then 70018 else 52208 := by
  have e : chosen n b=n-3 ∨ chosen n b=n-1 := by cases b <;> simp [chosen]
  cases a
  · change Atom.phase n (.X (chosen n b))+9674+15000+9674+15000=52208
    rw [Atom.phase,ite_eq_left e];decide
  · change Atom.phase n (.Y (chosen n b))+9674+15000+(2710+9674+15000)+15000=70018
    rw [Atom.phase,ite_eq_left e];decide

theorem partner_phase (n : Nat) (a b q u : Bool) (hs : shade a q%2=1) :
    10000*(shade a q/2)<(partner n a b q u).eval (Atom.phase n)%20000 ∧
    (partner n a b q u).eval (Atom.phase n)%20000<10000*(shade a q/2+1) := by
  have e : (partner n a b q u).eval (Atom.phase n) =
      (tip a b).lowPhase n-(tip q u).lowPhase n-15000 := rfl
  rw [e,tip_phase,tip_phase]
  cases a <;> cases q <;> simp [shade] at hs ⊢

def requests (n : Nat) (v : List Int) (c : Int) :=
  ∃ a b q u, coords n (partner n a b q u)=v ∧ shade a q=c

theorem incompatible (h : 15≤n) {e : Int} (s : asks n v d) (p : requests n v e) : False := by
  obtain ⟨z,hz,rfl,_⟩ := s
  obtain ⟨a,b,q,u,hp,_⟩ := p
  exact apart h a b q u hz hp

theorem partner_goals (h : 15≤n) : Goals (board n) (ell n) (requests n) where
  len := by
    rintro _ _ ⟨a,b,q,u,rfl,_⟩
    exact (Term.coords_bound h (partner_valid h a b q u)).1
  small := by
    rintro _ _ ⟨a,b,q,u,rfl,_⟩
    exact Nat.le_trans (Term.coords_bound h (partner_valid h a b q u)).2 (partner_size _ _ _ _ _)
  nonzero := by
    rintro _ _ ⟨a,b,q,u,rfl,_⟩ e
    have he := dot_of_null e (Addr.deck n fingerprint)
    rw [Term.dot_eval h (partner_valid h a b q u),partner_stamp] at he
    split at he <;> try contradiction
    split at he <;> contradiction
  range := by
    rintro _ _ ⟨a,b,q,u,_,rfl⟩
    unfold shade;split <;> decide
  sign := by
    rintro _ _ ⟨a,b,q,u,rfl,rfl⟩
    change dot _ (Addr.deck n Atom.parity)%2=_
    rw [Term.dot_eval h (partner_valid h a b q u)]
    exact partner_sign _ _ _ _ _
  phase := by
    rintro _ _ ⟨a,b,q,u,rfl,rfl⟩ hy
    change 10000*(shade a q/2)<dot _ (Addr.deck n (Atom.phase n))%20000 ∧
      dot _ (Addr.deck n (Atom.phase n))%20000<_
    rw [Term.dot_eval h (partner_valid h a b q u)]
    exact partner_phase _ _ _ _ _ hy
  consistent := by
    rintro _ _ _ ⟨a,b,q,u,rfl,rfl⟩ ⟨a',b',q',u',e,rfl⟩
    have he := Term.same_eval h (partner_valid h a' b' q' u') (partner_valid h a b q u) e fingerprint
    rw [partner_stamp,partner_stamp] at he
    cases a <;> cases q <;> cases a' <;> cases q' <;> simp [shade] at he ⊢

def basic (n : Nat) (v : List Int) (c : Int) := asks n v c ∨ requests n v c

theorem basic_goals (h : 15≤n) : Goals (board n) (ell n) (basic n) := by
  have a := mark_goals h
  have b := partner_goals h
  refine ⟨fun v c s => s.elim (a.len v c) (b.len v c),
    fun v c s => s.elim (a.small v c) (b.small v c),
    fun v c s => s.elim (a.nonzero v c) (b.nonzero v c),
    fun v c s => s.elim (a.range v c) (b.range v c),
    fun v c s => s.elim (a.sign v c) (b.sign v c),
    fun v c s => s.elim (a.phase v c) (b.phase v c),?_⟩
  rintro v c d (u|u) (e|e)
  · exact a.consistent _ _ _ u e
  · exact False.elim (incompatible h u e)
  · exact False.elim (incompatible h e u)
  · exact b.consistent _ _ _ u e

end Moving.AddressBook
