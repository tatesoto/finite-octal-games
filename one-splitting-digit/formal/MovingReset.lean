import MovingEarly

/-!
A full reset proof at the delayed-NOR interface. This file derives both
the reset and the ordinary start from the signal equations, rather than
assuming these properties for an input sequence. The remaining hypothesis
for the packing formula is containment of the post-reset record times in
one slot of frames of length F. This file does not prove the interpreter.
-/
namespace Moving.Reset
open Moving.Early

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

private theorem qstep (A L i n : Nat) :
    Q A L (i+2) n ↔ base A L n ∨ mix (2*L) (Q A L (i+1)) (base A L) n := by
  rw [Q,mix_iff]
  constructor
  · rintro ⟨hn,he⟩
    by_cases h : n<A+L
    · left
      refine ⟨hn,?_⟩
      rintro ⟨u,hu,rfl⟩
      unfold always at hu
      omega
    · right
      have hw : wire L (both (Q A L (i+1)) (base A L)) (n-L) :=
        Classical.byContradiction (fun hw => he ⟨n-L,⟨by omega,hw⟩,by omega⟩)
      obtain ⟨_,⟨u,v,hu,hv,rfl⟩,eq⟩ := hw
      exact ⟨u,v,hu,hv,by omega⟩
  · rintro (h|⟨u,v,hu,hv,rfl⟩)
    · exact ⟨h.1,fun ⟨t,ht,eq⟩ => h.2 ⟨t,ht.1,eq⟩⟩
    · have h := hv.1
      refine ⟨by omega,?_⟩
      rintro ⟨t,ht,eq⟩
      exact ht.2 ⟨u+v,⟨u,v,hu,hv,rfl⟩,by omega⟩

def piece (A L i : Nat) :=
  interval (A+i*(A+2*L)) (A+L-1+i*(A+3*L-1))

private theorem step_piece {A L : Nat} (hl : 0<L) (i : Nat) :
    mix (2*L) (piece A L i) (base A L) = piece A L (i+1) := by
  have h := Nat.mul_le_mul_left i (show A+2*L ≤ A+3*L-1 by omega)
  unfold piece
  rw [base_eq hl, sum_interval (by omega) (by omega), Nat.succ_mul i (A+2*L),
    Nat.succ_mul i (A+3*L-1)]
  apply funext
  intro n
  apply propext
  unfold interval
  omega

theorem support {A L : Nat} (hl : 0<L) (i n : Nat) :
    Q A L (i+1) n ↔ ∃ j, j≤i ∧ piece A L j n := by
  induction i generalizing n with
  | zero =>
    rw [Q,base_eq hl]
    simp [piece]
  | succ i ih =>
    rw [qstep]
    constructor
    · rintro (e|e)
      · exact ⟨0,Nat.zero_le _,by simpa [piece,base_eq hl] using e⟩
      · obtain ⟨x,y,hx,hy,rfl⟩ := mix_iff.mp e
        obtain ⟨j,hj,h⟩ := (ih _).mp hx
        refine ⟨j+1,by omega,?_⟩
        rw [← step_piece hl]
        exact mix_iff.mpr ⟨x,y,h,hy,rfl⟩
    · rintro ⟨j,hj,h⟩
      cases j with
      | zero => exact Or.inl (by simpa [piece,base_eq hl] using h)
      | succ j =>
        rw [← step_piece hl] at h
        obtain ⟨x,y,hx,hy,rfl⟩ := mix_iff.mp h
        exact Or.inr (mix_iff.mpr ⟨x,y,(ih _).mpr ⟨j,by omega,hx⟩,hy,rfl⟩)

theorem last_piece {A L i n : Nat} (hl : 0<L) (ha : A+5≤4*L)
    (hi : 5≤i) (hn : 6*A+10*L≤n) :
    Q A L (i+1) n ↔ n≤A+L-1+i*(A+3*L-1) := by
  rw [support hl]
  constructor
  · rintro ⟨j,hj,_,he⟩
    have := Nat.mul_le_mul_right (A+3*L-1) hj
    omega
  · intro he
    induction i with
    | zero => omega
    | succ i ih =>
      rw [Nat.succ_mul i] at he
      by_cases h5 : 5≤i
      · by_cases e : n≤A+L-1+i*(A+3*L-1)
        · obtain ⟨j,hj,h⟩ := ih h5 e
          exact ⟨j,by omega,h⟩
        · have h := Nat.mul_le_mul_right (L-1) h5
          have hc : i*(A+3*L-1) = i*(A+2*L)+i*(L-1) := by
            rw [← Nat.mul_add,show A+2*L+(L-1)=A+3*L-1 by omega]
          refine ⟨i+1,Nat.le_refl _,?_⟩
          unfold piece interval
          rw [Nat.succ_mul i, Nat.succ_mul i]
          omega
      · have : i=4 := by omega
        subst i
        refine ⟨5,by decide,?_⟩
        unfold piece interval
        omega

/-- The same alignment identity also describes each earlier clock. -/
structure Align (s β A L b k W : Nat) : Prop where
  ha : A=27*s
  hl : L=8*(s+β)
  hb : b=27*β+1
  hβ : 1<β
  hs : 8*β<s
  hk : 6≤k
  hbound : 10*(k*b)<L
  he : k*(A+3*L-1+b)=W+L
  hw : 39*L≤W

theorem align {s β A L b k W M F : Nat}
    (ha : A=27*s) (hl : L=8*(s+β)) (hb : b=27*β+1) (hβ : 1<β)
    (hk : k*51=8*(50*M+1)) (hM : 256≤M) (hf : F=M*L) (hw : W=50*F)
    (hbound : 10*(k*b)<L) : Align s β A L b k W := by
  have hz := Nat.mul_le_mul_right b (show 1≤k by omega)
  rw [Nat.one_mul] at hz
  have he : k*(A+3*L-1+b)=W+L := by
    rw [show A+3*L-1+b=51*(s+β) by omega,← Nat.mul_assoc,hk,
      Nat.mul_comm 8 (50*M+1),Nat.mul_assoc (50*M+1),←hl,Nat.add_mul,
      Nat.one_mul, Nat.mul_assoc 50,←hf,hw]
  have hi := Nat.mul_le_mul_right L hM
  exact ⟨ha,hl,hb,hβ,by omega,by omega,hbound,he,by omega⟩

variable {s β A L b k W : Nat}

theorem Align.advance (h : Align s β A L b k W) (hk : 14≤k) (hw : 90*L≤W) :
    Align s β A L b (k-8) (W-51*L) := by
  obtain ⟨ha,hl,hb,hβ,hs,_,hbound,he,_⟩ := h
  have hc := Nat.mul_le_mul_right b (show k-8≤k by omega)
  have hd : (k-8)*(A+3*L-1+b)+8*(A+3*L-1+b)=W+L := by
    rw [← Nat.add_mul,show k-8+8=k by omega,he]
  exact ⟨ha,hl,hb,hβ,hs,by omega,by omega,by omega,by omega⟩

theorem endpoint (h : Align s β A L b k W) :
    A+L-1+(k-1)*(A+3*L-1)+(L+k*b-1)+1 = W := by
  obtain ⟨_,_,_,_,_,hk,hbound,he,_⟩ := h
  rw [Nat.mul_add k _ b] at he
  have hd : (k-1)*(A+3*L-1)+(A+3*L-1)=k*(A+3*L-1) := by
    rw [←Nat.succ_mul,show (k-1).succ=k by omega]
  omega

def reset (A L b k : Nat) := wire (L+k*b-1) (Q A L k)

theorem reset_min (h : Align s β A L b k W) {n : Nat}
    (hn : reset A L b k n) : A+L≤n := by
  obtain ⟨x,hx,rfl⟩ := hn
  obtain ⟨_,_,hb,_,_,hk,hbound,_,_⟩ := h
  have ht := Nat.mul_le_mul_right b (show 1≤k by omega)
  rw [Nat.one_mul] at ht
  rw [←show k-1+1=k by omega,support (by omega)] at hx
  obtain ⟨j,_,hj,_⟩ := hx
  omega

theorem reset_exact (h : Align s β A L b k W) {n : Nat} (hn : 34*L≤n) :
    reset A L b k n ↔ n<W := by
  have e := endpoint h
  obtain ⟨ha,hl,_,hβ,hs,hk,hbound,_,_⟩ := h
  have eq (x : Nat) (hx : n=x+(L+k*b-1)) :
      Q A L k x ↔ x≤A+L-1+(k-1)*(A+3*L-1) := by
    have hp := last_piece (n:=x) (A:=A) (L:=L) (i:=k-1)
      (by omega) (by omega) (by omega) (by omega)
    rw [show k-1+1=k by omega] at hp
    exact hp
  constructor
  · rintro ⟨x,hx,ex⟩
    have := (eq _ ex).mp hx
    omega
  · intro he
    exact ⟨n-(L+k*b-1),(eq _ (by omega)).mpr (by omega),by omega⟩

/-- Ordinary inputs are collected after any extra nonnegative delays,
before the common delay L. The controller adds just the three reset inputs. -/
def controller (A L b k : Nat) (X : Sig) :=
  guarded A L (fun n => neg A L X n ∧ ¬reset A L b k n)

theorem complete_reset (h : Align s β A L b k W) (n : Nat) :
    (blocked A L n ∨ reset A L b k n) ↔ A+L≤n ∧ n<W := by
  have hg := block_bounds h.ha h.hl h.hβ h.hs
  have hw := h.hw
  rw [blocked_eq (by omega)]
  unfold interval
  by_cases hn : 34*L≤n
  · rw [reset_exact h hn]
    have ha := h.ha
    have hl := h.hl
    omega
  · constructor
    · rintro (he|he)
      · omega
      · exact ⟨reset_min h he,by omega⟩
    · exact fun he => Or.inl (by omega)

theorem controller_iff (h : Align s β A L b k W) {X : Sig}
    (hx : ∀ n, X n → A≤n) (n : Nat) :
    controller A L b k X n ↔ (A≤n ∧ n<A+L) ∨ (W≤n ∧ neg A L X n) := by
  have hr := complete_reset h n
  change ((neg A L X n ∧ ¬reset A L b k n) ∧ ¬blocked A L n) ↔ _
  by_cases hn : n<A+L
  · rw [forced hx _ hn]
    have : ¬(blocked A L n ∨ reset A L b k n) := fun he => Nat.not_le_of_gt hn (hr.mp he).1
    exact ⟨fun he => Or.inl ⟨he.1.1,hn⟩,
      fun he => ⟨⟨he.elim And.left And.right,fun e => this (.inr e)⟩,fun e => this (.inl e)⟩⟩
  · constructor
    · rintro ⟨⟨he,hz⟩,hb⟩
      refine Or.inr ⟨Nat.le_of_not_lt ?_,he⟩
      intro hlt
      exact (hr.mpr ⟨Nat.le_of_not_lt hn,hlt⟩).elim hb hz
    · rintro (⟨_,hn'⟩|⟨hw,he⟩)
      · exact False.elim (hn hn')
      · have : ¬(blocked A L n ∨ reset A L b k n) := fun e => Nat.not_lt_of_ge hw (hr.mp e).2
        exact ⟨⟨he,fun e => this (.inr e)⟩,fun e => this (.inl e)⟩

theorem slot_spacing {F t i j : Nat} (hf : s<F)
    (hi : ∃ q, i=q*F+t) (hj : ∃ q, j=q*F+t) (hij : i<j) : i+s<j := by
  obtain ⟨q,rfl⟩ := hi
  obtain ⟨r,rfl⟩ := hj
  have hr : q+1≤r := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_right F (show r≤q by omega)
    omega
  have h := Nat.mul_le_mul_right F hr
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem controller_packing (h : Align s β A L b k W) {X : Sig} {F t : Nat}
    (hx : ∀ n, X n → A≤n) (hf : s<F)
    (hslot : ∀ i, Tail W (neg A L X) i → ∃ q, i=q*F+t) :
    packing s (controller A L b k X) = Count.add 9 (size (Tail W (neg A L X))) := by
  have ha := h.ha
  have hl := h.hl
  have hw := h.hw
  have hg := block_bounds ha hl h.hβ h.hs
  have hp : Tail W (controller A L b k X) = Tail W (neg A L X) := by
    apply funext
    intro n
    apply propext
    unfold Tail
    rw [controller_iff h hx]
    constructor
    · rintro ⟨hn,he|he⟩
      · omega
      · exact he
    · exact fun he => ⟨he.1,Or.inr he⟩
  have he (n : Nat) (hn : n<W) :
      controller A L b k X n ↔ A≤n ∧ n<A+L := by
    rw [controller_iff h hx]
    exact ⟨fun e => e.elim id (fun g => False.elim (Nat.not_le_of_gt hn g.1)),Or.inl⟩
  rw [pack_nine hg.2.2.1 hg.2.2.2 (show A+L+s≤W by omega) he, hp]
  rw [hp]
  exact fun i j hi hj => slot_spacing hf (hslot i hi) (hslot j hj)

end Moving.Reset
