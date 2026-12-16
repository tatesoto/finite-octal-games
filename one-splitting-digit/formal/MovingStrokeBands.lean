import MovingStrokeValues

/-! Exact set of nonterminal high swatches and both directions of
the terminal support law, without any mex hypothesis. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Terminal
variable {n x i j a b : Nat} {z : Mark} {G : Int → Prop} {I : Ink}

def sw (k : Nat) := k<4 ∨ k∈[4,5,6,8,9,11,12,14]

theorem sw.low {k : Nat} (h : sw k) : k≤14 := by
  simp [sw] at h; omega

theorem only_singles (q : singles z=some (a,b)) : sw b ∧ a≤12 := by
  cases z <;> simp [singles] at q
  all_goals try (obtain ⟨rfl,rfl⟩ := q; simp [sw])
  all_goals rename_i k;cases k <;> simp at q
  all_goals obtain ⟨rfl,rfl⟩ := q; simp [sw]

theorem only_paired (q : paired z=some (a,b)) : sw b ∧ a≤5 := by
  cases z <;> simp [paired] at q
  all_goals try (obtain ⟨rfl,rfl⟩ := q; simp [sw])
  all_goals rename_i k;cases k <;> simp at q
  all_goals obtain ⟨rfl,rfl⟩ := q; simp [sw]

theorem sw_drop {p : Prop} (v : sw a) (w : sw b) : sw (dropInk p a b) := by
  unfold dropInk;split <;> assumption

theorem sw_ground (z : Mark) : sw z.ground.toNat := by
  have := z.ground_range; exact .inl (by omega)

theorem sw_pair (I : Ink) (z : Mark) (a i j : Nat) {l : Nat} (low : sw l) (vb : sw b) :
    sw (I.pairInk z a b i j l) := by
  unfold Ink.pairInk
  split
  · split
    · split
      · exact sw_drop (by simp [sw]) (by simp [sw])
      · exact sw_drop (by simp [sw]) (by simp [sw])
      · exact vb
    · exact low
  · split
    · split
      · exact sw_ground z
      · exact vb
    · exact low

def terminalAt (I : Ink) (z : Mark) (i j v : Nat) :=
  ∃ a b, j=0 ∧ z=tip a b ∧ I.record (i+10*I.s) ∧ v=16+offset b

theorem tag_pulse (I : Ink) (z : Mark) (i : Nat) {l : Nat} (low : sw l) :
    sw (I.pulse z i l) ∨ terminalAt I z i 0 (I.pulse z i l) := by
  cases z <;> simp only [Ink.pulse] <;> try exact .inl low
  case S b =>
    by_cases h : I.record (i+10*I.s)
    · exact .inr ⟨false,b,rfl,rfl,h,dropInk.true_at h _ _⟩
    · rw [dropInk.false_at h];exact .inl low
  case R b =>
    by_cases h : I.record (i+10*I.s)
    · exact .inr ⟨true,b,rfl,rfl,h,dropInk.true_at h _ _⟩
    · rw [dropInk.false_at h];exact .inl low
  all_goals left;apply sw_drop low;try (solve | simp [sw])
  all_goals split <;> simp [sw]

theorem tag_stripe (I : Ink) (z : Mark) (i j : Nat) {l : Nat} (low : sw l) :
    sw (I.stripe z i j l) ∨ terminalAt I z i j (I.stripe z i j l) := by
  rw [Ink.stripe]
  split
  · rename_i a b h
    exact .inl (sw_pair I z a i j low (only_paired h).1)
  · split
    · rename_i a b h
      split
      · exact .inl (only_singles h).1
      · exact .inl low
    · split
      · subst j; exact tag_pulse _ _ _ low
      · exact .inl low

theorem tag_render (n : Nat) (G : Int → Prop) (I : Ink) (x : Nat) :
    sw (render n G I x) ∨
    ∃ c : Stone,c.At n x ∧ terminalAt I c.root c.row c.shift (render n G I x) := by
  have l : sw (underlay n G x) := .inl (brightness _ _ _).1
  rw [render]
  split
  · exact .inl (.inl (by decide))
  split
  · have h := validate_tower n x
    unfold Bands.Tower at h
    left; simp [sw];omega
  split
  · rename_i h
    let c := Classical.choose h
    rcases tag_stripe I c.root c.row c.shift l with a|a
    · exact .inl a
    · exact .inr ⟨c,Classical.choose_spec h,a⟩
  · exact .inl l

theorem swatches (h : 15≤n) (g : Book n G) (I : Ink) :
    Bands.Swatches (render n G I) := by
  intro z h₁ h₂
  refine ⟨?_,occurs h g I⟩
  rintro ⟨x,rfl⟩
  rcases tag_render n G I x with (e|e)|⟨_,_,_,_,_,_,_,u⟩
  · omega
  · exact e
  · omega

theorem terminal_dye (h : 15≤n) (g : Book n G) (I : Ink) (hs : 0<I.s)
    (e : ∀ y, I.record y → 27*I.s≤y) :
    Bands.Dye (groups n h) I.s I.record (render n G I) where
  positive := hs
  start := e
  color y hy a b := by
    have eq : y-10*I.s+10*I.s=y := by have := e y hy;omega
    rw [at_tip,g.main h (tip_valid n a b) (tip_named n a b) (by cases a <;> simp [tip])]
    cases a
    · change dropInk (I.record (y-10*I.s+10*I.s)) 2 (16+offset b)=_
      rw [eq,dropInk.true_at hy]
    · change dropInk (I.record (y-10*I.s+10*I.s)) 3 (16+offset b)=_
      rw [eq,dropInk.true_at hy]
  outside x hx := by
    rcases tag_render n G I x with s|⟨c,hc,a,b,u,w,ht,_⟩
    · have := s.low;omega
    · refine ⟨_,ht,a,b,?_⟩
      have eq := hc.2
      rw [u,w,Nat.zero_mul,Nat.add_zero] at eq
      rw [at_tip,Nat.add_sub_cancel]
      exact eq

end Moving.AddressBook
