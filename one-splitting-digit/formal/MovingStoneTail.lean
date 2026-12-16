import MovingStrokeValues

/-! Exact membership in each late corrected offset. Outside the three
offsets of one well-identified even pair the reference uses b. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Classical
variable {n x i j s : Nat} {c : Stone} {G : Int → Prop} {I : Ink}

theorem beyond (h : 15≤n) (hx : top n*span n≤x) {z : Mark} (hz : z.valid n) :
    loc n z<x := Nat.lt_of_lt_of_le (address (geometry h) hz).2 hx

theorem pair_regular {z : Mark} (v : pair n z) : z≠.Q := by
  rintro rfl
  exact v

theorem altered_stone (h : 15≤n) (hx : top n*span n≤x) (b : j≤2) (d : altered n x j) :
    ∃ z i, pair n z ∧ (⟨z,i,j⟩ : Stone).At n x := by
  obtain ⟨z,v,e⟩ := d
  obtain ⟨a,c₀,_⟩ := pair_ok v
  have l := beyond h hx a
  obtain ⟨i,p⟩ := Stone.complete a c₀ (pair_regular v) b (by omega) e
  exact ⟨z,i,v,p⟩

theorem Stone.At.correction (h : 15≤n) (hx : top n*span n≤x) (e : c.At n x)
    (b : j≤2) : altered n x j ↔ pair n c.root ∧ c.shift=j := by
  constructor
  · intro v
    obtain ⟨z,i,p,y⟩ := altered_stone h hx b v
    rw [Stone.At.unique h e y]
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨c.root,p,e.mod_span⟩

theorem sky (n : Nat) (G : Int → Prop) (x : Nat) :
    bg (ell n) G x=0 ↔ underlay n G x=0 := by
  unfold underlay bg
  split <;> omega

theorem Stone.At.corrected (h : 15≤n) (hx : top n*span n≤x) (e : c.At n x) :
    reference n G x ↔
      if pair n c.root then c.shift=1 else underlay n G x=0 := by
  classical
  rw [reference,e.correction h hx (show 1≤2 by decide),
    e.correction h hx (show 0≤2 by decide),e.correction h hx (show 2≤2 by decide),sky]
  have := e.1.2.2.2
  by_cases p : pair n c.root
  · simp [p];omega
  · simp [p]

theorem open_sky (h : 15≤n) (hx : top n*span n≤x) (no : ¬∃ c : Stone, c.At n x) :
    Loss (render n G I) x ↔ reference n G x := by
  have free {j : Nat} (b : j≤2) : ¬altered n x j := by
    intro u
    obtain ⟨z,i,_,v⟩ := altered_stone h hx b u
    exact no ⟨_,v⟩
  have hp := beyond h hx (show Mark.valid n .Q from trivial)
  rw [loc,←crown_eq] at hp
  have t : ¬towerAt n x := fun b => by have := b.1;omega
  unfold Loss
  rw [render_misc (by omega) t no,reference,sky]
  simp only [free (show 1≤2 by decide),free (show 0≤2 by decide),free (show 2≤2 by decide),
    not_false_eq_true,and_true,false_or]

end Moving.AddressBook
