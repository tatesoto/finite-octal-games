import MovingMixedImage

/-! Unmarked or ordinary marked partner values make a mixed split
offer a value different from the intended high label. -/
namespace Moving.Addr.Demand
variable {n : Nat} {x y z : Mark}
open Moving.AddressBook
variable {m p i j l w u v : Nat} {I : Ink}

theorem not_paired (h : ¬risky (role n z)) : paired z=none := by
  cases z <;> try rfl
  case X i | Y i =>
    simp only [role,catX,catY] at h
    split at h <;> try exact (h rfl).elim
    split at h <;> exact (h rfl).elim
  case phase c | phase2 c | pPhase2 c =>
    cases c
    · rfl
    · simp only [role,catY] at h
      split at h <;> try exact (h rfl).elim
      split at h <;> exact (h rfl).elim

theorem pulse_low {k : Nat} (h : I.pulse z i k<4) : I.pulse z i k=k := by
  cases z <;> try rfl
  all_goals simp only [Ink.pulse,dropInk] at h ⊢
  all_goals split <;> try rfl
  all_goals rename_i e; rw [ite_eq_left e] at h
  all_goals first | omega | (split at h <;> omega)

theorem singles_high {a b : Nat} (e : singles z=some (a,b)) : 4≤b := by
  cases z <;> try contradiction
  case E0 d => cases d <;> simp [singles] at e <;> omega
  case phase c | phase2 c | pPhase2 c => cases c <;> simp [singles] at e <;> omega
  all_goals simp [singles] at e <;> omega

theorem stripe_low {k : Nat} (p : paired z=none) (h : I.stripe z i j k<4) :
    I.stripe z i j k=k := by
  unfold Ink.stripe at h ⊢
  rw [p] at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i a b e
    split at h
    · have := singles_high e;omega
    · rename_i he;rw [ite_eq_right he]
  · rename_i e
    split at h
    · rename_i he;rw [ite_eq_left he]
      exact pulse_low h
    · rename_i he;rw [ite_eq_right he]

theorem low_plain (hn : 15≤n) {G : Int → Prop} (hm : 0<m)
    (hl : render n G I m<4)
    (h : ∀ z : Mark, z.valid n → (m:Int)%R (ell n)=z.addr n%R (ell n) →
      ¬risky (role n z)) : (render n G I m:Int)=bg (ell n) G m := by
  have aux (z : Mark) (hz : z.valid n) (hp : m%radix n=loc n z%radix n) :
      ¬risky (role n z) := by
    apply h _ hz
    have eq : (↑(m%radix n):Int) = (↑(loc n z%radix n):Int) := congrArg Nat.cast hp
    rw [Int.natCast_emod,Int.natCast_emod,loc_ok hn hz,radix_eq] at eq
    exact eq
  have nt : ¬towerAt n m := by
    intro q
    have g : loc n .Q=crown n := by rw [loc,←crown_eq];simp
    exact aux .Q trivial (by rw [g];exact q.2) rfl
  have e : render n G I m=underlay n G m := by
    by_cases hd : ∃ c : Stone, c.At n m
    · obtain ⟨c,hc⟩ := hd
      rw [stroke hn hc] at hl ⊢
      exact stripe_low (not_paired (aux c.root hc.1.1 hc.mod_radix)) hl
    · exact render_misc hm nt hd
  rw [e,underlay]
  exact Int.toNat_of_nonneg (by unfold bg;split <;> omega)

theorem ordinary_case (hn : 15≤n) (ho : n%2=1)
    (a : HighSpot n I m u x i j) (b : HighSpot n I p v y l w)
    (ht : p+lag n I.s<m) (hp : permitted false (role n x) (role n y))
    (hr : relevant (role n x) (role n y) u v)
    (hl : render n (J n) I (m-(p+lag n I.s))<4) :
    render n (J n) I (m-(p+lag n I.s))=((v ^^^ u) ^^^ 2) := by
  have hh : ∀ z : Mark, z.valid n →
      (↑(m-(p+lag n I.s)):Int)%R (ell n)=z.addr n%R (ell n) →
      ¬risky (role n z) := by
    intro z hv he
    rw [difference_mod hn a b ht] at he
    apply nonrisk a.label.1 b.label.1 hp hr
    let t := x.recipe n - y.recipe n - Term.point .split
    have vt : t.valid n := ⟨⟨x.good hn a.valid,y.good hn b.valid⟩,trivial⟩
    have sl : t.size≤31 := by
      change (x.recipe n).size+(y.recipe n).size+1≤31
      have := x.small n;have := y.small n;omega
    have eq := (Term.column hn vt (z.good hn hv) sl (Nat.le_trans (z.small n) (by decide))).mp he
    rw [←(reads hn ho a.valid).1,←(reads hn ho b.valid).1,←(reads hn ho hv).1]
    exact Term.same_eval hn vt (z.good hn hv) eq (Atom.phase n)
  have hv := low_plain hn (Nat.sub_pos_of_lt ht) hl hh
  exact Int.ofNat_inj.mp (hv.trans (root_agree hn ho a b ht hp hr))


end Moving.Addr.Demand
