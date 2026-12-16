import MovingReset

/-! A doubling/addition chain for constructing the reset signals. -/
namespace Moving.Compress
open Moving.Early Moving.Reset

private theorem mix_iff {x d : Nat} {X Y : Sig} :
    mix d X Y x ↔ ∃ i j, X i ∧ Y j ∧ x=i+j+d := by
  constructor
  · rintro ⟨_,⟨i,j,hx,hy,rfl⟩,rfl⟩
    exact ⟨i,j,hx,hy,rfl⟩
  · rintro ⟨i,j,hx,hy,rfl⟩
    exact ⟨i+j,⟨i,j,hx,hy,rfl⟩,rfl⟩

private theorem sum_interval {a b c d : Nat} (hab : a≤b) (hcd : c≤d) (lag : Nat) :
    mix lag (interval a b) (interval c d) = interval (a+c+lag) (b+d+lag) := by
  apply funext
  intro n
  apply propext
  rw [mix_iff]
  unfold interval
  constructor
  · rintro ⟨i,j,⟨h1,h2⟩,⟨h3,h4⟩,h5⟩
    omega
  · intro he
    exact ⟨max a (n-lag-d), n-lag-max a (n-lag-d),by omega,by omega,by omega⟩


private theorem two_neg {A L : Nat} (U : Sig) (hu : ∀ i, U i → A≤i)
    (n : Nat) :
    neg A L (neg A L U) n ↔ base A L n ∨ wire (2*L) U n := by
  constructor
  · rintro ⟨hn,he⟩
    by_cases h : n<A+L
    · left
      refine ⟨hn,?_⟩
      rintro ⟨i,hi,rfl⟩
      unfold always at hi
      omega
    · right
      have hw : wire L U (n-L) :=
        Classical.byContradiction (fun hw => he ⟨n-L,⟨by omega,hw⟩,by omega⟩)
      obtain ⟨i,hi,eq⟩ := hw
      exact ⟨i,hi,by omega⟩
  · rintro (h|⟨i,hi,rfl⟩)
    · exact ⟨h.1,fun ⟨t,ht,eq⟩ => h.2 ⟨t,ht.1,eq⟩⟩
    · have h := hu _ hi
      refine ⟨by omega,?_⟩
      rintro ⟨t,ht,eq⟩
      exact ht.2 ⟨i,hi,by omega⟩

private theorem plus_piece {A L : Nat} (hl : 0<L) (i j : Nat) :
    mix (2*L) (piece A L i) (piece A L j) = piece A L (i+j+1) := by
  have hi := Nat.mul_le_mul_left i (show A+2*L ≤ A+3*L-1 by omega)
  have hj := Nat.mul_le_mul_left j (show A+2*L ≤ A+3*L-1 by omega)
  unfold piece
  rw [sum_interval (by omega) (by omega), Nat.add_mul (i+j),Nat.add_mul (i+j),
    Nat.add_mul i, Nat.add_mul i]
  funext n
  apply propext
  unfold interval
  omega

theorem add_chain {A L : Nat} (hl : 0<L) (i j : Nat) :
    neg A L (neg A L (both (Q A L (i+1)) (Q A L (j+1)))) = Q A L ((i+1)+(j+1)) := by
  have h (n : Nat) (e : both (Q A L (i+1)) (Q A L (j+1)) n) : A≤n := by
    obtain ⟨u,v,hu,_,rfl⟩ := e
    obtain ⟨t,_,h0,_⟩ := (support hl i u).mp hu
    omega
  funext n
  apply propext
  rw [two_neg _ h,base_eq hl,← Nat.add_assoc,support hl (i+1+j)]
  constructor
  · rintro (h0|⟨_,⟨u,v,hu,hv,rfl⟩,rfl⟩)
    · exact ⟨0,by omega,by simpa [piece] using h0⟩
    · obtain ⟨a,ha,h1⟩ := (support hl i u).mp hu
      obtain ⟨b,hb,h2⟩ := (support hl j v).mp hv
      refine ⟨a+b+1,by omega,?_⟩
      rw [← plus_piece hl]
      exact mix_iff.mpr ⟨u,v,h1,h2,rfl⟩
  · rintro ⟨k,hk,h0⟩
    cases k with
    | zero => exact Or.inl (by simpa [piece] using h0)
    | succ k =>
      let a := min i k
      let b := k-a
      have eq : k+1 = a+b+1 := by unfold b a; omega
      rw [eq,← plus_piece hl] at h0
      obtain ⟨u,v,hu,hv,rfl⟩ := mix_iff.mp h0
      exact Or.inr ⟨u+v,⟨u,v,(support hl i u).mpr ⟨a,by unfold a;omega,hu⟩,
        (support hl j v).mpr ⟨b,by unfold b a;omega,hv⟩,rfl⟩,rfl⟩

end Moving.Compress
