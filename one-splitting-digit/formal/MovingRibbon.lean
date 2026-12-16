import MovingStrokeBars

/-! The three column patterns, expressed at every absolute page.
A pair may have additional split inputs after its first main and
first twin; no assumption about those later input values is needed. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early
variable {n x i j k l a b : Nat} {p q : Int} {z : Mark} {I : Ink} {G : Int → Prop}

def tops (n : Nat) (I : Ink) (z : Mark) (p : Int) := onPage n p (active I z)
def mids (n : Nat) (I : Ink) (z : Mark) (p : Int) := onPage n p (inset I z)
def needed (n : Nat) (I : Ink) (z : Mark) (p : Int) := onPage n p (must I z)
def validHit (n : Nat) (I : Ink) (z : Mark) (p : Int) := onPage n p (allowed I z)

theorem needed.ok (h : needed n I z p) : validHit n I z p := by
  obtain ⟨i,j,r,w⟩ := h
  exact ⟨i,j,r,w.allowed⟩

theorem pointwise {P : Prop} (e : needed n I z p → P) (u : P → validHit n I z p) :
    ∃ J : Int → Prop, (J p ↔ P) ∧ (∀ q,needed n I z q → J q) ∧ (∀ q,J q → validHit n I z q) := by
  refine ⟨fun q => needed n I z q ∨ q=p ∧ P,
    ⟨fun h => h.elim e And.right,fun h => .inr ⟨rfl,h⟩⟩,fun _ h => .inl h,?_⟩
  rintro q (h|⟨rfl,h⟩)
  · exact h.ok
  · exact u h

theorem non_pair (h : paired z=none) :
    mids n I z=Bands.NoneAt ∧ needed n I z=validHit n I z := by
  constructor
  · funext p
    apply propext
    refine ⟨?_,fun e => False.elim e⟩
    rintro ⟨_,_,_,_,_,m,_⟩
    rw [h] at m;contradiction
  · funext p;simp only [needed,validHit,onPage,must,h]

theorem single_patterns (h : paired z=none) (hp : ∀ k,z≠.pX k) :
    validHit n I z=tops n I z ∧ ∀ p, tops n I z p → (depth n:Int)+1∣p := by
  constructor
  · funext p;apply propext
    constructor
    · rintro ⟨i,j,q,a|⟨⟨k,g⟩,_⟩⟩
      · exact ⟨i,j,q,a⟩
      · exact False.elim (hp k g)
    · rintro ⟨i,j,q,a⟩
      exact ⟨i,j,q,.inl a⟩
  · rintro p ⟨i,j,rfl,t⟩
    have hj : j=0 := by
      simp only [active,h] at t
      split at t
      · rcases t with t|⟨_,_,k,g⟩
        · exact t.1
        · exact False.elim (hp k g)
      · exact t.1
    subst j
    exact ⟨i,by unfold bar pitch;rw [Int.natCast_zero,Int.sub_zero,Int.mul_comm]⟩

theorem pX_patterns (n k : Nat) (I : Ink) :
    tops n I (.pX k)=Bands.pad (depth n) ∧ validHit n I (.pX k)=Bands.repair (depth n) := by
  have e : bar n 0 0=0 := by simp [bar]
  have f : bar n 1 2=(depth n:Int)-1 := by simp [bar,pitch];omega
  have g : bar n 1 1=(depth n:Int) := by simp [bar,pitch]
  have t (p : Int) : tops n I (.pX k) p ↔ Bands.pad (depth n) p := by
    unfold tops onPage
    simp only [active,paired,singles,Nat.zero_mul]
    constructor
    · rintro ⟨i,j,rfl,⟨rfl,rfl⟩|⟨rfl,rfl,_⟩⟩
      · exact .inl e
      · exact .inr f
    · rintro (d|d)
      · exact ⟨0,0,d.trans e.symm,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨1,2,d.trans f.symm,.inr ⟨rfl,rfl,_,rfl⟩⟩
  refine ⟨funext fun p => propext (t p),?_⟩
  funext p;apply propext
  constructor
  · rintro ⟨i,j,rfl,h|⟨_,rfl,rfl⟩⟩
    · exact .inl ((t _).mp ⟨i,j,rfl,h⟩)
    · exact .inr g
  · rintro (h|d)
    · obtain ⟨i,j,c,u⟩ := (t _).mpr h
      exact ⟨i,j,c,.inl u⟩
    · exact ⟨1,1,d.trans g.symm,.inr ⟨⟨_,rfl⟩,rfl,rfl⟩⟩

theorem pair_patterns (n : Nat) (I : Ink) (h : paired z=some (a,b)) :
    tops n I z=(fun p => Bands.ends (depth n) (p-bar n (a*I.s) 0)) ∧
    mids n I z=(fun p => Bands.center (depth n) (p-bar n (a*I.s) 0)) ∧
    validHit n I z=tops n I z := by
  refine ⟨?_,?_,?_⟩
  · funext p;apply propext
    rw [←bars_live]
    simp only [tops,onPage,active,h]
  · funext p;apply propext
    rw [←bars_inset]
    unfold mids onPage
    constructor
    · rintro ⟨i,j,r,u,v,q,t,e⟩
      rw [h] at q
      cases q
      exact ⟨i,j,r,t,e⟩
    · rintro ⟨i,j,r,t,e⟩
      exact ⟨i,j,r,a,b,h,t,e⟩
  · funext p;apply propext
    constructor
    · rintro ⟨i,j,r,t|⟨⟨k,rfl⟩,_⟩⟩
      · exact ⟨i,j,r,t⟩
      · contradiction
    · rintro ⟨i,j,r,t⟩
      exact ⟨i,j,r,.inl t⟩

end Moving.AddressBook
