import XSmall

/-! The two-direction stride selector on exponent pairs in §5.1.
This checks the infinite walk, not a bounded simulation of its early points. -/
namespace FixedOctal.Walk

def Horizontal (c s i j : Nat) :=
  ∃ k,j=s+k*c ∧ j≤i ∧ i<j+c

def Vertical (c s i j : Nat) :=
  ∃ k,i=s+(k+1)*c ∧ s+k*c≤j ∧ j<i

def Hlaw (c s : Nat) (H V : Nat → Nat → Prop) (i j : Nat) :=
  (i=s ∧ j=s) ∨ (0<i ∧ H (i-1) j ∧ i≠j+c) ∨
    (0<j ∧ V i (j-1) ∧ i=j)

def Vlaw (c : Nat) (H V : Nat → Nat → Prop) (i j : Nat) :=
  (0<i ∧ H (i-1) j ∧ i=j+c) ∨ (0<j ∧ V i (j-1) ∧ i≠j)

theorem h_correct {c : Nat} (hc : 0<c) (s i j : Nat) :
    Horizontal c s i j ↔ Hlaw c s (Horizontal c s) (Vertical c s) i j := by
  constructor
  · rintro ⟨k,eq,hlo,hhi⟩
    by_cases e : i=j
    · subst i
      cases k with
      | zero => exact .inl (by simp at eq;omega)
      | succ k =>
        have v : s+(k+1)*c=s+k*c+c := by rw [Nat.succ_mul,Nat.add_assoc]
        exact .inr (.inr ⟨by omega,⟨k,eq,by omega,by omega⟩,rfl⟩)
    · exact .inr (.inl ⟨by omega,⟨k,eq,by omega,by omega⟩,by omega⟩)
  · rintro (⟨rfl,rfl⟩|⟨u,⟨k,eq,h₁,h₂⟩,h₃⟩|⟨u,⟨k,eq,h₁,h₂⟩,rfl⟩)
    · exact ⟨0,by simp,by omega,by omega⟩
    · exact ⟨k,eq,by omega,by omega⟩
    · exact ⟨k+1,eq,by omega,by omega⟩

theorem v_correct {c : Nat} (hc : 0<c) (s i j : Nat) :
    Vertical c s i j ↔ Vlaw c (Horizontal c s) (Vertical c s) i j := by
  constructor
  · rintro ⟨k,eq,h₁,h₂⟩
    have b : s+(k+1)*c=s+k*c+c := by rw [Nat.succ_mul,Nat.add_assoc]
    by_cases e : j=s+k*c
    · exact .inl ⟨by omega,⟨k,e,by omega,by omega⟩,by omega⟩
    · exact .inr ⟨by omega,⟨k,eq,by omega,by omega⟩,by omega⟩
  · rintro (⟨_,⟨k,h,_,_⟩,e⟩|⟨_,⟨k,h,g,v⟩,p⟩)
    · refine ⟨k,?_,by omega,by omega⟩
      rw [e,h,Nat.succ_mul,Nat.add_assoc]
    · exact ⟨k,h,by omega,by omega⟩

theorem unique {c s : Nat} {H V H' V' : Nat → Nat → Prop}
    (p : ∀ i j,H i j ↔ Hlaw c s H V i j)
    (q : ∀ i j,V i j ↔ Vlaw c H V i j)
    (p' : ∀ i j,H' i j ↔ Hlaw c s H' V' i j)
    (q' : ∀ i j,V' i j ↔ Vlaw c H' V' i j) :
    ∀ i j,(H i j ↔ H' i j) ∧ (V i j ↔ V' i j) := by
  intro i j
  induction h : i+j using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    have a (u : 0<i) : H (i-1) j ↔ H' (i-1) j := (ih _ (by omega) _ _ rfl).1
    have b (u : 0<j) : V i (j-1) ↔ V' i (j-1) := (ih _ (by omega) _ _ rfl).2
    rw [p,q,p',q']
    unfold Hlaw Vlaw
    by_cases x : 0<i <;> by_cases y : 0<j
    · simp [x,y,a x,b y]
    · simp [x,y,a x]
    · simp [x,y,b y]
    · simp [x,y]

theorem diagonals {c s : Nat} (hc : 0<c) {H V : Nat → Nat → Prop}
    (p : ∀ i j,H i j ↔ Hlaw c s H V i j)
    (q : ∀ i j,V i j ↔ Vlaw c H V i j) (i : Nat) :
    H i i ↔ ∃ k,i=s+k*c := by
  rw [(unique p q (h_correct hc s) (v_correct hc s) i i).1]
  constructor
  · rintro ⟨k,e,_,_⟩;exact ⟨k,e⟩
  · rintro ⟨k,e⟩;exact ⟨k,e,by omega,by omega⟩

end FixedOctal.Walk

