import MovingStrokeTower
import MovingMixedOrdinary

/-! Exact time and displacement on a high occurrence, irrespective of
the value of the low background at a vacant cell. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early
variable {n i j x v u l t : Nat} {z : Mark} {I : Ink} {G : Int → Prop}

def Live (q i j : Nat) := (j=0 ∧ q≤i) ∨ (j=2 ∧ q<i)

theorem single_at (s : singles z=some (u,v)) : paired z=none ∧ z≠.Q ∧ z≠.N := by
  cases z <;> simp [singles] at s
  all_goals first | exact ⟨rfl,by simp,by simp⟩ | (rename_i k;cases k <;> simp at s <;> exact ⟨rfl,by simp,by simp⟩)

theorem pair_at (s : paired z=some (u,v)) : z≠.Q ∧ z≠.N := by
  constructor <;> intro h <;> subst z <;> contradiction

theorem HighSpot.one (p : HighSpot n I x t z i j)
    (s : singles z=some (u,v)) (r : ∀ k,z≠.pX k) : i=u*I.s ∧ j=0 ∧ t=v := by
  obtain ⟨q,zq,zn⟩ := single_at s
  obtain ⟨a,ha,e⟩ := p.data zq zn
  simp only [Ink.stripe,q,s] at e
  split at e
  · rename_i b
    rcases b with ⟨d,b⟩|⟨_,_,k,b⟩
    · exact ⟨b,d,e⟩
    · exact False.elim (r k b)
  · have := p.high;omega

theorem HighSpot.live (p : HighSpot n I x t z i j) (s : paired z=some (u,v)) :
    Live (u*I.s) i j := by
  obtain ⟨zq,zn⟩ := pair_at s
  obtain ⟨a,ha,e⟩ := p.data zq zn
  simp only [Ink.stripe,s] at e
  have := p.high
  unfold Ink.pairInk at e
  rcases p.normal zn with rfl|rfl
  · rw [ite_eq_left rfl] at e
    exact .inl ⟨rfl,by split at e <;> omega⟩
  · rw [ite_eq_right (by decide)] at e
    exact .inr ⟨rfl,by split at e <;> omega⟩

theorem Ink.active (s : paired z=some (u,v)) (I : Ink) (l : Nat)
    (a : Live (u*I.s) i j) : 4≤I.stripe z i j l := by
  simp only [Ink.stripe,s]
  have := paired_high s
  unfold Ink.pairInk
  rcases a with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [ite_eq_left rfl,ite_eq_left h]
    split <;> first | omega | (unfold dropInk;split <;> omega)
  · rw [ite_eq_right (by decide),ite_eq_left h,ite_eq_right (by decide)]
    exact this

theorem high_pair (hn : 15≤n) (hz : z.valid n) (s : paired z=some (u,v))
    (a : Live (u*I.s) i j) (c : x+j*radix n=loc n z+i*span n) :
    4≤render n G I x := by
  have r := pair_at s
  have e : (⟨z,i,j⟩ : Stone).At n x := ⟨⟨hz,r.2,r.1,by change j≤2;unfold Live at a;omega⟩,c⟩
  rw [stroke hn e]
  exact I.active s _ a

theorem high_single (hn : 15≤n) (hz : z.valid n) (s : singles z=some (u,v))
    (c : x=loc n z+u*I.s*span n) : render n G I x=v := by
  have r := single_at s
  have e : (⟨z,u*I.s,0⟩ : Stone).At n x := ⟨⟨hz,r.2.2,r.2.1,by change 0≤2;decide⟩,by simpa using c⟩
  rw [stroke hn e]
  exact I.single r.1 s _

theorem high_address (hn : 15≤n) {a b : Mark}
    (h₁ : a.valid n) (h₂ : b.valid n) (h₃ : z.valid n) (h : Contact n a b z) :
    loc n a+loc n b+move n=loc n z := by
  have e := h.eq
  rw [←loc_ok hn h₁,←loc_ok hn h₂,←loc_ok hn h₃,←split_eq] at e
  omega

end Moving.AddressBook
