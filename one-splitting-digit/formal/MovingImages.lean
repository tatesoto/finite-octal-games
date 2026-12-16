import MovingCounts

/-! Affine expansion of a support preserves all counts and the exact
integer form of the interval sparsity estimate. -/
namespace Moving
open StopOctal

def addr (Z B C n : Nat) := Z+(n-B)*C
def image (Z B C : Nat) (P : Nat → Prop) :=
  fun n => ∃ w, B ≤ w ∧ P w ∧ n = addr Z B C w

variable {Z B C T : Nat} {P : Nat → Prop}

theorem addr_mono (Z B C : Nat) {i j : Nat} (h : i ≤ j) :
    addr Z B C i ≤ addr Z B C j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h B)) _

theorem addr_gap (Z : Nat) (hc : 0<C) {i j : Nat} (hb : B ≤ i) (h : i ≤ j) :
    addr Z B C i + (j-i) ≤ addr Z B C j := by
  have e : j-B=i-B+(j-i) := by omega
  have := Nat.le_mul_of_pos_right (j-i) hc
  unfold addr
  rw [e,Nat.add_mul]
  omega

theorem addr_lt (Z : Nat) (hc : 0<C) {i j : Nat} (hb : B ≤ i) (h : i < j) :
    addr Z B C i < addr Z B C j := by
  have := addr_gap Z hc hb (Nat.le_of_lt h)
  omega

theorem addr_inv {i j : Nat} (h : addr Z B C i < addr Z B C j) : i<j :=
  Nat.lt_of_not_ge fun e => Nat.not_lt_of_ge (addr_mono _ _ _ e) h

theorem unpack {k : Nat} {f : Nat → Nat}
    (h : ∀ i, i<k → image Z B C P (f i)) (hs : Spaced 0 k f) :
    ∃ g : Nat → Nat, (∀ i, i<k → B ≤ g i ∧ P (g i) ∧ f i=addr Z B C (g i)) ∧
       Spaced 0 k g := by
  have h1 (i : Nat) : ∃ w, i<k → B ≤ w ∧ P w ∧ f i=addr Z B C w := by
    by_cases e : i<k
    · obtain ⟨w,hw⟩ := h i e
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h2 => False.elim (e h2)⟩
  let g (i : Nat) := Classical.choose (h1 i)
  have hg (i : Nat) := Classical.choose_spec (h1 i)
  refine ⟨g,hg,?_⟩
  intro i j hij hj
  have e : f i < f j := hs i j hij hj
  rw [(hg i (by omega)).2.2,(hg j hj).2.2] at e
  exact addr_inv e

theorem image_card (Z B : Nat) (hc : 0<C) (P : Nat → Prop) :
    size (image Z B C P) = size (Tail B P) := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨f,hf,hs⟩
    obtain ⟨g,hg,hs'⟩ := unpack hf hs
    exact ⟨g,fun i hi => ⟨(hg i hi).1,(hg i hi).2.1⟩,hs'⟩
  · rintro ⟨g,hg,hs⟩
    exact ⟨fun i => addr Z B C (g i), fun i hi =>
      ⟨g i,(hg i hi).1,(hg i hi).2,rfl⟩, fun i j hij hj =>
        addr_lt Z hc (hg i (by omega)).1 (hs i j hij hj)⟩

theorem Sparse.image (Z B : Nat) (hc : 0<C) (h : Sparse (Tail B P)) :
    Sparse (Moving.image Z B C P) := by
  rintro a N k hN hk ⟨f,hf,hs⟩
  obtain ⟨g,hg,hs'⟩ := unpack (P:=P) (Z:=Z) (B:=B) (C:=C)
    (fun i hi => (hf i hi).2.2) hs
  refine h (g 0) N k hN hk ⟨g,?_,hs'⟩
  intro i hi
  have hh := hf i hi
  have h0 := hf 0 hk
  have hw := hg i hi
  have hw0 := hg 0 hk
  have le : g 0 ≤ g i := by
    by_cases e : 0<i
    · exact Nat.le_of_lt (hs' 0 i e hi)
    · rw [show i=0 by omega]
      exact Nat.le_refl _
  have hgap := addr_gap Z hc hw0.1 le
  exact ⟨le,by omega,hw.1,hw.2.1⟩

theorem image_cut (Z : Nat) (hc : 0<C) (_h : B≤T) (P : Nat → Prop) :
    Tail (addr Z B C T) (image Z B C P) = image Z B C (Tail T P) := by
  ext n
  constructor
  · rintro ⟨hn,w,hw,hp,rfl⟩
    have hle := Nat.le_of_not_lt fun e => Nat.not_lt_of_ge hn (addr_lt Z hc hw e)
    exact ⟨w, hw,⟨hle,hp⟩,rfl⟩
  · rintro ⟨w,hw,⟨ht,hp⟩,rfl⟩
    exact ⟨addr_mono _ _ _ ht,w,hw,hp,rfl⟩

theorem tail_merge (h : B≤T) (P : Nat → Prop) : Tail B (Tail T P) = Tail T P := by
  ext n; exact ⟨fun e => e.2, fun e => ⟨Nat.le_trans h e.1,e⟩⟩

def diff (v p : Nat → Prop) (T : Nat) := fun n => T≤n ∧ ¬(v n ↔ p n)

theorem Per.congr_tail {α : Type} {f g : Nat → α} {h : Nat}
    (e : ∃ t, ∀ n, t≤n → f n=g n) (p : Per f h) : Per g h := by
  obtain ⟨t,ht⟩ := e
  obtain ⟨hp,k,hk⟩ := p
  refine ⟨hp,t+k,?_⟩
  intro n hn
  rw [←ht n (by omega),←ht (n+h) (by omega)]
  exact hk n (by omega)

theorem EP.diff {v p : Nat → Prop} (a : EP v) (b : EP p) (t : Nat) :
    EP (Moving.diff v p t) := by
  obtain ⟨l,r,hr,ha⟩ := a
  obtain ⟨m,s,hs,hb⟩ := b
  refine ⟨t+l+m,s*r,Nat.mul_pos hs hr,?_⟩
  intro n hn
  have e := period_multiple ha n (by omega) s
  have f := period_multiple hb n (by omega) r
  rw [Nat.mul_comm r s] at f
  simp only [Moving.diff,show t≤n by omega,show t≤n+s*r by omega,e,f]

theorem sparse_outcome {v p : Nat → Prop} {T c : Nat} (h : Least v c)
    (s : Sparse (diff v p T)) :
    (EP p ↔ (size (diff v p T)).finite) ∧
    ((size (diff v p T)).finite → Least p c) := by
  have H (hf : (size (diff v p T)).finite) : Least p c := by
    obtain ⟨a,ha⟩ := (packing_finite _ _).mp hf
    have e (n : Nat) (hn : a+T≤n) : v n=p n := by
      apply propext
      exact Classical.byContradiction fun e => ha n (by omega) ⟨by omega,e⟩
    exact ⟨Per.congr_tail ⟨a+T,e⟩ h.1,fun q hq =>
      h.2 q (Per.congr_tail ⟨a+T,fun n hn => (e n hn).symm⟩ hq)⟩
  exact ⟨⟨fun hp => s.finite_of_ep (EP.diff (ep_iff.mpr ⟨_,h.1⟩) hp T),
    fun hf => ep_iff.mpr ⟨_,(H hf).1⟩⟩,H⟩

end Moving
