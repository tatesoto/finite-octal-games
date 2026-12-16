import MovingStrokeGrid

/-! The low two-page initial condition of the actual bounded rendering,
including the exceptional column directly beneath the finite Q tower. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Addr Moving.Early Moving.Uniform Moving.Catalogue
open Classical
variable {n x i j : Nat} {G : Int → Prop} {I : Ink}

theorem Stone.At.far (hn : 15≤n) {c : Stone} (e : c.At n x) :
    2*span n<x := by
  have p : 3*span n<loc n c.root := (address (geometry hn) e.1.1).1
  have := e.2
  have := Stone.bounded_offset n _ e.1.2.2.2
  omega

theorem along_tower (G : Int → Prop) (I : Ink) (hx : 0<x)
    (e : x+i*radix n=crown n) :
    Bands.Tower (depth n) i (render n G I x) := by
  have ht : towerAt n x := ⟨by omega,by rw [←e,Nat.add_mul_mod_self_right]⟩
  rw [tower_stroke hx ht]
  have hv := validate_tower n x
  have he : crown n-x=i*radix n := by omega
  rw [he,Nat.mul_div_cancel _ (by have := wide n;omega)] at hv
  exact hv

theorem cap_base (n : Nat) (G : Int → Prop) (I : Ink) :
    render n G I (start n)=0 ∧ render n G I (start n+radix n)=2 := by
  have hh := height n
  have hm := slope n
  have hp := post n
  have h₀ := along_tower (x:=start n) (n:=n) (i:=head n) G I (by omega) rfl
  have h₁ := along_tower (x:=start n+radix n) (n:=n) (i:=head n-1) G I (by omega) (by
    rw [Nat.sub_mul,Nat.one_mul,crown]
    have := Nat.le_mul_of_pos_left (radix n) (show 0<head n by omega)
    omega)
  unfold Bands.Tower at h₀ h₁
  omega

theorem not_tower (hx : 0<x) (hr : x≤radix n) (e : x≠start n) (j : Nat) :
    ¬towerAt n (x+j*radix n) := by
  intro p
  have q := p.2
  rw [Nat.add_mul_mod_self_right,crown_mod] at q
  have t := post n
  rcases Nat.eq_or_lt_of_le hr with eq|lt
  · rw [eq,Nat.mod_self,Nat.mod_eq_of_lt (show start n<radix n by omega)] at q;omega
  · rw [Nat.mod_eq_of_lt lt] at q
    rcases Nat.eq_or_lt_of_le t.2.1 with uq|ul
    · rw [uq,Nat.mod_self] at q;omega
    · rw [Nat.mod_eq_of_lt ul] at q;omega

theorem untouched (hn : 15≤n) (G : Int → Prop) (I : Ink) (hx : 0<x)
    (hr : x≤radix n) (e : x≠start n) :
    (render n G I x:Int)=bg (ell n) G x ∧
    (render n G I (x+radix n):Int)=2+2*((x:Int)%2)-bg (ell n) G x := by
  have a := size n
  have b := not_tower hx hr e 0
  have c := not_tower hx hr e 1
  simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at b c
  rw [render_misc hx b (fun ⟨_,h⟩ => by have := h.far hn;omega),
      render_misc (by omega) c (fun ⟨_,h⟩ => by have := h.far hn;omega)]
  have l : ∀ t : Nat, (underlay n G t:Int)=bg (ell n) G t := fun t =>
    Int.toNat_of_nonneg (by unfold bg;split <;> omega)
  rw [l,l,Int.natCast_add,radix_eq]
  have u := translate (ell n) G x 1
  rw [Int.one_mul,ite_eq_right (by decide)] at u
  exact ⟨rfl,u⟩

theorem first_page (hn : 15≤n) (G : Int → Prop) (I : Ink)
    (hx : 0<x) (hr : x≤radix n) (e : x≠start n) :
    render n G I x=x%2+2*(if G x then 1 else 0) := by
  have h := (untouched hn G I hx hr e).1
  rw [bg_first _ _ hx hr] at h
  split <;> split at h <;> first | omega | contradiction

theorem initial_mask (hn : 15≤n) (G : Int → Prop) (hx : x≤2*radix n) :
    whole n (fun t => G t) (pad n) x ↔
    0<x ∧ x≤radix n ∧ (x%2=1 ∨ x%2=0 ∧ ¬(G x ↔ x=start n)) := by
  constructor
  · rintro (e|e|e)
    · exact e
    · have := tower_bound e;omega
    · have := pad_range (geometry hn) e;omega
  · exact fun e => .inl e

variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Index K.erase (K.raise false) (K.raise true)}

theorem Plate.start_check (P : Plate K A G L) (e : Nat) (I : Ink) :
    Bands.Start (parse (L.word e 4)) (render A.n G I) (radix A.n) := by
  have fw := P.actual e
  have w := wide A.n
  have a := post A.n
  refine ⟨start_render _ _ _,?_,?_,?_,?_⟩
  · intro x hx hr h
    have ne : ¬ G x := by intro m;have := P.book.even _ m;omega
    rw [first_page A.many G I hx hr (by omega),ite_eq_right ne]
    exact ⟨(fw.zero _).mpr (.inl ⟨hx,hr,.inl h⟩),by omega⟩
  · intro x hx hr h
    rw [fw.zero,initial_mask A.many G (by omega)]
    by_cases hs : x=start A.n
    · subst x
      have m : G (start A.n) := P.book.colors.tower
      refine .inr ⟨?_,(cap_base _ _ _).1⟩
      simp [h,m]
    rw [first_page A.many G I hx hr hs]
    by_cases g : G x <;> simp [hx,hr,h,g,hs]
  · rw [first_page A.many G I (by decide) (by omega) (by omega),ite_eq_left P.book.colors.four]
  · intro x hx hr
    rw [fw.zero,initial_mask A.many G hr]
    refine ⟨fun m => by omega,?_⟩
    let y := x-radix A.n
    have hy : 0<y := by unfold y;omega
    have ht : y≤radix A.n := by unfold y;omega
    have hr' : x=y+radix A.n := by unfold y;omega
    have mp : x%2=y%2 := by rw [hr',Nat.add_mod,even];simp
    have sub : x-radix A.n=y := rfl
    rw [sub,mp,hr']
    by_cases sy : y=start A.n
    · rw [sy,(cap_base _ _ _).1,(cap_base _ _ _).2,a.2.2]
    obtain ⟨m,k⟩ := untouched A.many G I hy ht sy
    omega

end Moving.AddressBook
