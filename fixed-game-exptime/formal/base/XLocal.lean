import XRules

/-! Sound local mex templates for the appendix. All side conditions are
imposed on the actual legal-removal relation. -/
namespace FixedOctal.Local
open StopOctal

def band (n : Nat) := n/4

theorem band_xor (a b : Nat) : band (a^^^b) = band a ^^^ band b :=
  Nat.xor_div_two_pow (n:=2)

theorem xor_low (a b : Nat) : (a^^^b)<4 ↔ band a=band b := by
  have z (x : Nat) : x<4 ↔ band x=0 := by unfold band;omega
  rw [z,band_xor]
  constructor
  · intro h
    have e : band a ^^^ band a = band a ^^^ band b := by simp [h]
    exact NormalPlay.cancel _ _ _ e
  · rintro h
    rw [h,Nat.xor_self]

theorem same_band {a b : Nat} (h : b<4) : band (a^^^b)=band a := by
  rw [band_xor,show band b=0 by unfold band;omega,Nat.xor_zero]

theorem parity_xor (a b : Nat) : (a^^^b)%2=(a+b)%2 := by
  have e : (a^^^b)%2=a%2 ^^^ b%2 := Nat.xor_mod_two_pow (n:=1)
  rcases Nat.mod_two_eq_zero_or_one a with h|h <;> rcases Nat.mod_two_eq_zero_or_one b with j|j
  all_goals rw [e,h,j];simp <;> omega

def LowParity (f : Nat → Nat) := ∀ n,f n<4 → f n%2=n%2

def Whole (R : Rules) (n z : Nat) := allow R 0 n ∧ z=0
def EvenStep (R : Rules) (f : Nat → Nat) (n z : Nat) :=
    ∃ d,allow R 1 d ∧ d<n ∧ d%2=0 ∧ z=f (n-d)
def Paired (R : Rules) (f : Nat → Nat) (n z : Nat) :=
    ∃ d x y,allow R 2 d ∧ 0<x ∧ 0<y ∧ x+y+d=n ∧
         4≤f x ∧ 4≤f y ∧ band (f x)=band (f y) ∧ z=(f x ^^^ f y)

theorem relevant {R : Rules} {f : Nat → Nat} {n z : Nat}
    (p : LowParity f) (s : ∀ d,allow R 2 d → d%2=1) (l : z<4) (h : z%2=n%2) :
    MoveValue R f n z ↔ Whole R n z ∨ EvenStep R f n z ∨ Paired R f n z := by
  constructor
  · rintro (a|⟨d,a,u,g⟩|⟨d,x,y,a,xp,yp,e,g⟩)
    · exact .inl a
    · have t := p (n-d) (g ▸ l)
      exact .inr (.inl ⟨d,a,u,by omega,g⟩)
    · have b := (xor_low (f x) (f y)).mp (g ▸ l)
      have hl : 4≤f x ∧ 4≤f y := by
        by_cases cx : f x<4
        · have cy : f y<4 := by unfold band at b;omega
          have xx := p x cx
          have yy := p y cy
          have gg := parity_xor (f x) (f y)
          have dd := s d a
          exfalso;omega
        · constructor
          · omega
          · unfold band at b;omega
      exact .inr (.inr ⟨d,x,y,a,xp,yp,e,hl.1,hl.2,b,g⟩)
  · rintro (q|⟨d,h,k,_,z⟩|⟨d,x,y,h,xp,yp,u,_,_,_,z⟩)
    · exact .inl q
    · exact .inr (.inl ⟨d,h,k,z⟩)
    · exact .inr (.inr ⟨d,x,y,h,xp,yp,u,z⟩)

theorem high_options {R : Rules} {f : Nat → Nat} {n z : Nat} (h : 4≤z) :
    MoveValue R f n z ↔
      (∃ d,allow R 1 d ∧ d<n ∧ z=f (n-d)) ∨
      ∃ d x y,allow R 2 d ∧ 0<x ∧ 0<y ∧ x+y+d=n ∧
        band (f x)≠band (f y) ∧ z=(f x ^^^ f y) := by
  constructor
  · rintro (⟨_,e⟩|a|⟨d,x,y,a,p,q,e,g⟩)
    · omega
    · exact .inl a
    · refine .inr ⟨d,x,y,a,p,q,e,?_,g⟩
      exact fun e => (Nat.not_lt_of_ge h) (g ▸ (xor_low _ _).mpr e)
  · rintro (a|⟨d,x,y,a,p,q,e,_,g⟩)
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨d,x,y,a,p,q,e,g⟩)

structure GateCheck (S : Nat → Prop) (input : Bool) : Prop where
  low : ∀ z,z<8 → S z
  ninth : S 9
  tenth : S 10
  cap : ¬S 11
  input8 : S 8 ↔ input=true

def gateValue (input : Bool) := if input then 11 else 8

theorem GateCheck.exact {S : Nat → Prop} {b : Bool} (g : GateCheck S b) :
    IsMex S (gateValue b) := by
  cases b
  · refine ⟨fun h => ?_,fun z h => g.low z h⟩
    exact Bool.noConfusion (g.input8.mp h)
  · refine ⟨g.cap,fun z h => ?_⟩
    change z<11 at h
    by_cases c : z<8
    · exact g.low _ c
    have v : z=8 ∨ z=9 ∨ z=10 := by omega
    rcases v with rfl|rfl|rfl
    · exact g.input8.mpr rfl
    · exact g.ninth
    · exact g.tenth

structure LowCheck (S : Nat → Prop) (n z : Nat) : Prop where
  range : z<4
  parity : z%2=n%2
  opposite : ∀ b,b<4 → b%2≠n%2 → S b
  misses : ¬S z
  same_lower : ∀ b,b<z → b%2=n%2 → S b

theorem LowCheck.exact {S : Nat → Prop} {n z : Nat} (g : LowCheck S n z) :
    IsMex S z := by
  refine ⟨g.misses,fun b h => ?_⟩
  by_cases p : b%2=n%2
  · exact g.same_lower b h p
  · exact g.opposite b (by have := g.range;omega) p

end FixedOctal.Local

