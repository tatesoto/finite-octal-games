import MovingChanging
import MovingStoneTail

/-! Away from the seven live types, discard only genuine terminal
occurrences. Everything else is constant down each late column. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Catalogue Moving.Early
variable {n x i j r : Nat} {c : Stone} {G : Int → Prop} {I : Ink}

def clearTip (h : 15≤n) (I : Ink) (x : Nat) :=
  ¬∃ w a b, I.record w ∧ x=(groups n h).site I.s w a b

theorem quiet_at (h : 15≤n) (e : c.At n x) (u : clearTip h I x)
    (q : c.shift=0) : quiet I c.root c.row := by
  intro a b hq v
  have g := e.2
  rw [q,hq,Nat.zero_mul,Nat.add_zero] at g
  exact u ⟨_,a,b,v,by rw [at_tip,Nat.add_sub_cancel];exact g⟩

theorem late_bound (hs : top n<I.s) (r : Nat) (hi : 30*I.s≤i) :
    top n*span n≤r+i*span n ∧ 30*I.s*span n≤r+i*span n := by
  have := Nat.mul_le_mul_right (span n) hi
  have := Nat.mul_le_mul_right (span n) (show top n≤i by omega)
  omega

theorem replicate (h : 15≤n) (hs : top n<I.s)
    (e : c.At n (r+i*span n)) (hj : 30*I.s≤j) :
    ∃ k, (⟨c.root,k,c.shift⟩ : Stone).At n (r+j*span n) := by
  have hp := beyond h (late_bound hs r hj).1 e.1.1
  have eq := e.mod_span
  rw [Nat.add_right_comm r, Nat.add_mul_mod_self_right] at eq
  apply Stone.complete e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 (by omega)
  rw [Nat.add_right_comm r, Nat.add_mul_mod_self_right]
  exact eq

theorem under_repeat (r i j : Nat) :
    underlay n G (r+i*span n)=underlay n G (r+j*span n) := by
  simp only [underlay,Int.natCast_add,Int.natCast_mul,span_eq,periodic]

theorem blank_at (h : 15≤n) (hs : top n<I.s) (hi : 30*I.s≤i)
    (v : ¬∃ c : Stone, c.At n (r+i*span n)) :
    render n G I (r+i*span n)=underlay n G (r+i*span n) := by
  have p := beyond h (late_bound hs r hi).1 (show Mark.valid n .Q from trivial)
  rw [loc,←crown_eq] at p
  exact render_misc (by omega) (fun t => by have := t.1;omega) v

variable {ι : Type} {d a t : ι} {A : Index d a t}

def flicker (A : Index d a t) (r : Nat) :=
  ∃ x, Switch.Mark (places A) (loc A.n .Z) x ∧ x%span A.n=r

theorem constant_row (A : Index d a t) (hs : top A.n<I.s) (hr : r<span A.n)
    (no : ¬flicker A r) (hi : 30*I.s≤i) (hj : 30*I.s≤j)
    (qi : clearTip A.many I (r+i*span A.n)) (qj : clearTip A.many I (r+j*span A.n)) :
    render A.n G I (r+i*span A.n)=render A.n G I (r+j*span A.n) := by
  by_cases e : ∃ c : Stone, c.At A.n (r+i*span A.n)
  · obtain ⟨c,e⟩ := e
    obtain ⟨k,p⟩ := replicate A.many hs e hj
    have off (q : c.shift=0) (l : live c.root) : False := by
      have eq := e.mod_span
      rw [q,Nat.zero_mul,Nat.add_zero,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr] at eq
      exact no ⟨_,live_mark A e.1.1 l,eq.symm⟩
    have g := e.late A.many hs (late_bound hs r hi).2
    have b := p.late A.many hs (late_bound hs r hj).2
    rw [stroke A.many e,stroke A.many p,under_repeat r i j]
    exact quiet_stripe off (by omega) g b (quiet_at A.many e qi) (quiet_at A.many p qj)
  · have q : ¬∃ c : Stone, c.At A.n (r+j*span A.n) := by
      rintro ⟨z,v⟩
      obtain ⟨k,p⟩ := replicate A.many hs v hi
      exact e ⟨_,p⟩
    rw [blank_at A.many hs hi e,blank_at A.many hs hj q,under_repeat r i j]

theorem stationary (A : Index d a t) (hs : top A.n<I.s) :
    Switch.Fixed (places A) (loc A.n .Z) I.s (groups A.n A.many) I.record
      (render A.n G I) := by
  intro r hr
  by_cases v : flicker A r
  · exact .inr v
  left
  by_cases y : ∃ j, 30*I.s≤j ∧ clearTip A.many I (r+j*span A.n)
  · obtain ⟨j,hj,e⟩ := y
    exact ⟨30*I.s,render A.n G I (r+j*span A.n),
      fun _ hi u => constant_row A hs hr v hi hj u e⟩
  · exact ⟨30*I.s,0,fun i hi u => False.elim (y ⟨i,hi,u⟩)⟩

end Moving.AddressBook
