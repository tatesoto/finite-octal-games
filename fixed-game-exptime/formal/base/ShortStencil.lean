import ShortSites
import XSmall

/-! Closing support equations on the packed grid. A recursive occurrence
can be read only via increment, i.e. a guarded positive sum. -/
namespace FixedOctal.Synthesis
open Pack

variable {P : Type} {τ : P → Nat} {Γ : List (Lang P)}
         {F G : P → Point → Prop}

structure World (τ : P → Nat) : Prop where
  space : Built τ floorGrid
  shifts : ∀ a : Axis, Built τ (deltas a.wei)

theorem sites_eq {p : P} {t : Nat} {i : Point} (e : (t:Int)=grid i) :
    sites F p t ↔ F p i := by
  constructor
  · rintro ⟨j,hj,r⟩
    exact grid_inj (r.symm.trans e) ▸ hj
  · exact fun h => ⟨i,h,e⟩

theorem pend_ready (H : World τ) (a : Axis) (h : sites F∈Γ ∨ Ready τ Γ (sites F)) :
    Ready τ Γ (sites (pend F a)) := by
  apply ((H.space.lift (Γ:=Γ)).and (Ready.add h (.inr (H.shifts a).lift))).congr
  intro p t _
  constructor
  · rintro ⟨⟨i,_,e⟩,u,v,_,_,s,⟨j,hj,g⟩,k,q⟩
    have y : grid i=grid j+a.wei*delta 64 k := by omega
    exact ⟨i,⟨j,hj,carry_sound y⟩,e⟩
  · rintro ⟨i,⟨j,hj,rfl⟩,e⟩
    obtain ⟨k,g⟩ := carry_complete j a
    have x := grid_pos j
    have y : 0<a.wei*delta 64 k := by
      apply Int.mul_pos _ (delta_pos (by decide) k)
      cases a <;> decide
    exact ⟨⟨_,trivial,e⟩,(grid j).toNat,(a.wei*delta 64 k).toNat,by omega,by omega,by omega,
      ⟨j,hj,by omega⟩,k,by omega⟩

abbrev mark (A : Point → Prop) : Lang P := sites (fun _ => A)
abbrev Region (τ : P → Nat) (Γ : List (Lang P)) (A : Point → Prop) :=
  Ready τ Γ (mark A)

namespace Region

variable {A B : Point → Prop}

theorem congr (h : Region τ Γ A) (e : ∀ i,A i ↔ B i) : Region τ Γ B := by
  apply Ready.congr h
  intro p t _
  constructor
  · rintro ⟨i,k,u⟩;exact ⟨i,(e i).mp k,u⟩
  · rintro ⟨i,k,u⟩;exact ⟨i,(e i).mpr k,u⟩

theorem and (h : Region τ Γ A) (g : Region τ Γ B) :
    Region τ Γ (fun i => A i ∧ B i) := by
  apply (Ready.and h g).congr
  intro p t _
  constructor
  · rintro ⟨⟨i,u,e⟩,v⟩
    exact ⟨i,⟨u,(sites_eq e).mp v⟩,e⟩
  · rintro ⟨i,⟨u,v⟩,e⟩
    exact ⟨⟨i,u,e⟩,i,v,e⟩

theorem or (h : Region τ Γ A) (g : Region τ Γ B) :
    Region τ Γ (fun i => A i ∨ B i) := by
  apply (Ready.or h g).congr
  intro p t _
  constructor
  · rintro (⟨i,u,e⟩|⟨i,u,e⟩)
    · exact ⟨i,.inl u,e⟩
    · exact ⟨i,.inr u,e⟩
  · rintro ⟨i,u|u,e⟩
    · exact .inl ⟨i,u,e⟩
    · exact .inr ⟨i,u,e⟩

theorem diff (h : Region τ Γ A) (g : Region τ Γ B) :
    Region τ Γ (fun i => A i ∧ ¬B i) := by
  apply (Ready.diff h g).congr
  intro p t _
  constructor
  · rintro ⟨⟨i,u,e⟩,v⟩
    exact ⟨i,⟨u,fun n => v ⟨i,n,e⟩⟩,e⟩
  · rintro ⟨i,⟨u,v⟩,e⟩
    exact ⟨⟨i,u,e⟩,fun n => v ((sites_eq e).mp n)⟩

theorem top (H : World τ) : Region τ Γ (fun _ => True) := H.space.lift

theorem bot : Region τ Γ (fun _ => False) :=
  Ready.bot.congr (fun _ _ _ => by simp [mark,sites])

theorem not (H : World τ) (a : Region τ Γ A) : Region τ Γ (fun i => ¬A i) :=
  congr (diff (top H) a) (fun _ => by simp)

theorem union {I : Type} (l : List I) {f : I → Point → Prop}
    (h : ∀ i∈l,Region τ Γ (f i)) : Region τ Γ (fun x => ∃ i∈l, f i x) := by
  induction l with
  | nil => exact congr bot (fun _ => by simp)
  | cons a l ih =>
    exact congr (or (h a (by simp)) (ih (fun i e => h i (.tail _ e)))) (fun _ => by simp)

theorem move (H : World τ) (a : Axis) (h : mark A∈Γ ∨ Region τ Γ A) :
    Region τ Γ (fun i => ∃ j,A j ∧ i=j.next a) := pend_ready H a h

def ShiftI (A : Point→Prop) (x : Point) := 0<x.i ∧ A ⟨x.i-1,x.j,x.r⟩
def ShiftJ (A : Point→Prop) (x : Point) := 0<x.j ∧ A ⟨x.i,x.j-1,x.r⟩
def ShiftR (A : Point→Prop) (x : Point) := 0<x.r ∧ A ⟨x.i,x.j,x.r-1⟩

theorem prevI (H : World τ) (h : mark A∈Γ ∨ Region τ Γ A) : Region τ Γ (ShiftI A) := by
  apply congr (move H .i h)
  intro x
  constructor
  · rintro ⟨q,u,rfl⟩
    simpa [ShiftI,Point.next] using u
  · rintro ⟨v,u⟩
    exact ⟨_,u,by simp [Point.next,Nat.sub_add_cancel v]⟩

theorem prevJ (H : World τ) (h : mark A∈Γ ∨ Region τ Γ A) : Region τ Γ (ShiftJ A) := by
  apply congr (move H .j h)
  intro x
  constructor
  · rintro ⟨q,u,rfl⟩
    simpa [ShiftJ,Point.next] using u
  · rintro ⟨v,u⟩
    exact ⟨_,u,by simp [Point.next,Nat.sub_add_cancel v]⟩

theorem prevR (H : World τ) (h : mark A∈Γ ∨ Region τ Γ A) : Region τ Γ (ShiftR A) := by
  apply congr (move H .r h)
  intro x
  constructor
  · rintro ⟨q,u,rfl⟩
    simpa [ShiftR,Point.next] using u
  · rintro ⟨v,u⟩
    exact ⟨_,u,by simp [Point.next,Nat.sub_add_cancel v]⟩

theorem positiveI (H : World τ) : Region τ Γ (fun q => 0<q.i) :=
  congr (prevI H (.inr (top H))) (fun _ => by simp [ShiftI])
theorem positiveJ (H : World τ) : Region τ Γ (fun q => 0<q.j) :=
  congr (prevJ H (.inr (top H))) (fun _ => by simp [ShiftJ])
theorem positiveR (H : World τ) : Region τ Γ (fun q => 0<q.r) :=
  congr (prevR H (.inr (top H))) (fun _ => by simp [ShiftR])
theorem zeroI (H : World τ) : Region τ Γ (fun q => q.i=0) :=
  congr (not H (positiveI H)) (fun _ => by omega)
theorem zeroJ (H : World τ) : Region τ Γ (fun q => q.j=0) :=
  congr (not H (positiveJ H)) (fun _ => by omega)
theorem zeroR (H : World τ) : Region τ Γ (fun q => q.r=0) :=
  congr (not H (positiveR H)) (fun _ => by omega)

theorem diagonalTests (H : World τ) :
    Region τ Γ (fun q => q.r<q.i ∧ q.i≤2*q.r) := by
  have f : Region τ Γ (fun q => q.i≤q.r) := by
    apply loop
    let L : Point → Prop := fun q => q.i≤q.r
    have q := prevR (A:=L) (Γ:=mark L::Γ) H (.inl (by simp))
    apply congr (or (zeroI H) (or q (prevI H (.inr q))))
    intro x
    simp only [L,ShiftI,ShiftR]
    omega
  have g : Region τ Γ (fun q => q.i≤2*q.r) := by
    apply loop
    let L : Point → Prop := fun q => q.i≤2*q.r
    have q := prevR (A:=L) (Γ:=mark L::Γ) H (.inl (by simp))
    have r := prevI H (.inr q)
    apply congr (or (zeroI H) (or q (or r (prevI H (.inr r)))))
    intro x
    simp only [L,ShiftI,ShiftR]
    omega
  exact congr (and (not H f) g) (fun _ => by omega)

end Region

end FixedOctal.Synthesis

