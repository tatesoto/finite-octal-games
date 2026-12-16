import MovingStripe

/-! A single even column forces the bound to be sharp. Before the
tower begins its protected cells alternate 0,2; at the top both
even unary moves supply the two distinct positive even options 2,4. -/
namespace Moving.Plain
open StopOctal Moving.Bands

def Contest (x z : Nat) (P : Prop) := (x=z → ¬P) ∧ (z<x → P)

variable {R : Rules} {a r m n q j x y z : Nat}

theorem initial_rows (hm : 5≤m) (hq : 3*m+1≤q) (ho : q%2=1) (hj : j<m)
    (l : 0<j → Tower m ((q:Int)-j+1) y)
    (h : x≤5) (u : x≠1) (v : x≠3)
    (zero : Contest x 0 (Cup m ((q:Int)-j) ∨ (0<j ∧ 0=y)))
    (two : Contest x 2 (0<j ∧ 2=y)) :
    Tower m ((q:Int)-j) x := by
  unfold Contest Cup Tower at *
  by_cases b : 0<j
  · specialize l b
    omega
  · omega

theorem occurs {i : Int} : ∃ w : Nat, Tower m i w := by
  by_cases v : i=0
  · exact ⟨5,.inr (.inr (.inr ⟨rfl,v⟩))⟩
  by_cases e : i%2=0
  · by_cases b : i≤(m:Int)+1
    · exact ⟨0,.inl ⟨rfl,.inl ⟨e,v,b⟩⟩⟩
    · exact ⟨2,.inr (.inl ⟨rfl,.inr ⟨e,by omega⟩⟩)⟩
  by_cases l : i≤1
  · exact ⟨2,.inr (.inl ⟨rfl,.inl ⟨by omega,l⟩⟩)⟩
  by_cases t : i≤2*(m:Int)+1
  · exact ⟨4,.inr (.inr (.inl ⟨rfl,by omega,by omega,t⟩))⟩
  · exact ⟨0,.inl ⟨rfl,.inr ⟨by omega,by omega⟩⟩⟩

theorem agree {b : Nat} {A B D : Prop} (h : x≤5) (u : x≠1) (v : x≠3)
    (tag : b=0 ∨ b=2 ∨ b=4 ∨ b=5)
    (z : Contest x 0 A) (t : Contest x 2 B) (f : Contest x 4 D)
    (p : Contest b 0 A) (q : Contest b 2 B) (r : Contest b 4 D) : b=x := by
  by_cases a : b<x
  · rcases (show b=0 ∨ b=2 ∨ b=4 by omega) with hb|hb|hb
    · exact False.elim (p.1 hb (z.2 (by omega)))
    · exact False.elim (q.1 hb (t.2 (by omega)))
    · exact False.elim (r.1 hb (f.2 (by omega)))
  by_cases w : x<b
  · rcases (show x=0 ∨ x=2 ∨ x=4 by omega) with hx|hx|hx
    · exact False.elim (z.1 hx (p.2 (by omega)))
    · exact False.elim (t.1 hx (q.2 (by omega)))
    · exact False.elim (f.1 hx (r.2 (by omega)))
  omega

theorem normal_rows {i : Int} (hm : 5≤m) (ho : m%2=1)
    (l : Tower m (i+1) y) (k : Tower m (i+m) z)
    (h : x≤5) (u : x≠1) (v : x≠3)
    (zero : Contest x 0 (Cup m i ∨ 0=y ∨ 0=z))
    (two : Contest x 2 (2=y ∨ 2=z))
    (four : Contest x 4 (4=y ∨ 4=z)) :
    Tower m i x := by
  obtain ⟨b,hb⟩ := occurs (i:=i) (m:=m)
  obtain ⟨hl,hs,ht⟩ := tower_rows (by omega) (by omega) hb l k
  have tag : b=0 ∨ b=2 ∨ b=4 ∨ b=5 := by unfold Tower at hb;omega
  have no4 : b=4 → y≠4 ∧ z≠4 := by
    intro he
    have odd : i%2=1 := by unfold Tower at hb;omega
    constructor
    · unfold Tower at l;omega
    · unfold Tower at k;omega
  have yes4 : b=5 → z=4 := by
    intro he
    have eq : i=0 := by unfold Tower at hb;omega
    unfold Tower at k;omega
  have eq : b=x := by
    apply agree h u v tag zero two four
    · refine ⟨?_,fun a => (hs a).imp id (fun h => h.imp Eq.symm Eq.symm)⟩
      intro e wrong
      have w := hl (by omega)
      have nc : ¬Cup m i := w.1.elim And.right (fun c => False.elim (by omega))
      rcases wrong with a|a|a
      · exact nc a
      · exact w.2.1 (e.trans a)
      · exact w.2.2 (e.trans a)
    · refine ⟨?_,fun a => (ht a).imp Eq.symm Eq.symm⟩
      intro e wrong
      have w := hl (by omega)
      exact wrong.elim (fun a => w.2.1 (e.trans a)) (fun a => w.2.2 (e.trans a))
    · refine ⟨?_,fun a => .inr (yes4 (by omega)).symm⟩
      intro e wrong
      exact wrong.elim (fun a => (no4 e).1 a.symm) (fun a => (no4 e).2 a.symm)
  exact eq ▸ hb

structure Ladder (R : Rules) (r m a q : Nat) : Prop where
  pos : 0<a
  bound : a≤r
  even : a%2=0
  tall : 3*m+1≤q
  odd : q%2=1
  pins : ∀ j, j≤q → (allow R 0 (a+j*r) ↔ Cup m ((q:Int)-j))

variable (g : Deck R r m)

include g in
theorem contest (he : n%2=0) (l : z≠1) (u : z≠3) :
    Contest (game R n) z (Axis R r m n z) := by
  rw [← options g he l u]
  exact ⟨fun eq v => (game_spec R n).1 (eq.symm ▸ v),fun h => (game_spec R n).2 _ h⟩

theorem Contest.convert {P Q : Prop} (t : Contest x z P) (e : P ↔ Q) :
    Contest x z Q := (propext e) ▸ t

variable (w : Ladder R r m a q)
include g w

theorem measured (j : Nat) (hj : j≤q) : Tower m ((q:Int)-j) (game R (a+j*r)) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have p : (a+j*r)%2=0 := by have := w.even;have := g.mul j;omega
    obtain ⟨u,v,h⟩ := ((all g _).heavy p)
    have s : r<a+j*r ↔ 0<j := by
      simpa [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using (prior (k:=1) (j:=j) w.pos w.bound)
    have t : m*r<a+j*r ↔ m≤j := prior w.pos w.bound
    have l (e : 0<j) : Tower m ((q:Int)-j+1) (game R (a+j*r-r)) := by
      rw [show a+j*r-r=a+(j-1)*r by simpa using (before (a:=a) (r:=r) e),
        show (q:Int)-j+1=(q:Int)-(↑(j-1):Int) by omega]
      exact ih _ (by omega) (by omega)
    have z0 := contest g (z:=0) p (by decide) (by decide)
    have z2 := contest g (z:=2) p (by decide) (by decide)
    have z4 := contest g (z:=4) p (by decide) (by decide)
    by_cases b : j<m
    · exact initial_rows g.slope w.tall w.odd b l h u v
        (z0.convert (by simp [Axis,w.pins j hj,s,t,Nat.not_le.mpr b]))
        (z2.convert (by simp [Axis,s,t,Nat.not_le.mpr b]))
    have hm := g.slope
    have k : Tower m ((q:Int)-j+m) (game R (a+j*r-m*r)) := by
      rw [before (show m≤j by omega),show (q:Int)-j+m=(q:Int)-(↑(j-m):Int) by omega]
      exact ih _ (by omega) (by omega)
    exact normal_rows hm g.odd (l (by omega)) k h u v
      (z0.convert (by simp [Axis,w.pins j hj,s,t,show 0<j by omega,show m≤j by omega]))
      (z2.convert (by simp [Axis,s,t,show 0<j by omega,show m≤j by omega]))
      (z4.convert (by simp [Axis,s,t,show 0<j by omega,show m≤j by omega]))

theorem maximum : (∀ n, game R n≤5) ∧ game R (a+q*r)=5 := by
  refine ⟨cap g,?_⟩
  have := measured g w q (Nat.le_refl _)
  unfold Tower at this
  omega

end Moving.Plain
