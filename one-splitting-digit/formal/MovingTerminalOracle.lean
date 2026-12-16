import MovingPartnerMarks
import MovingOffsetGuard

/-! All terminal obligations, including the values in columns cut
out by subtraction, are consequences of elementary colour requests,
unmarked background, and the positions of the two capped colours. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Bands Moving.Terminal Moving.Catalogue
variable {n s x : Nat} {f : Nat → Nat} {J : Int → Prop}

structure Book (n : Nat) (J : Int → Prop) : Prop where
  even : ∀ j, J j → j%2=0
  two : ¬J 2
  four : J 4
  base : ∀ z : Mark, z.valid n → bg (ell n) J (z.addr n)=z.ground
  partners : ∀ a b q u, bg (ell n) J
      ((tip a b).addr n-(tip q u).addr n-Addr.split n)=shade a q

theorem book_from_goals (h : 15≤n) {ask : List Int → Int → Prop}
    (g : Goals (board n) (ell n) ask)
    (covers : ∀ v c, basic n v c → ask v c) :
    Book n (flips (board n) (ell n) ask) := by
  refine ⟨fun _ e => g.even e,g.two,.inl rfl,?_,?_⟩
  · intro z hz
    have e := g.solve (covers (coords n (z.recipe n)) z.ground (.inl ⟨z,hz,rfl,rfl⟩))
    rw [Term.value_eq h (z.good h hz)] at e
    exact e
  · intro a b q u
    have e := g.solve (covers (coords n (partner n a b q u)) (shade a q)
      (.inr ⟨a,b,q,u,rfl,rfl⟩))
    rw [Term.value_eq h (partner_valid h a b q u),partner_address] at e
    exact e

theorem book_exists (h : 15≤n) : ∃ J, Book n J :=
  ⟨_,book_from_goals h (basic_goals h) (fun _ _ => id)⟩

theorem Book.colors (g : Book n J) : Colors n (fun x => J x) := by
  refine ⟨g.two,g.four,?_⟩
  have e : bg (ell n) J (Mark.addr n .Q)=0 := g.base .Q trivial
  unfold bg at e
  rw [(tower_position n).1,(tower_position n).2] at e
  have := (height n).2
  split at e
  · assumption
  · omega

theorem Book.x1 (g : Book n J) (h : 15≤n) : bg (ell n) J (Mark.addr n (.X 1))=0 :=
  g.base (.X 1) (show 1<n by omega)

theorem Book.z (g : Book n J) : bg (ell n) J (Mark.addr n .Z)=0 := g.base .Z trivial

def Ordinary (n : Nat) (J : Int → Prop) (f : Nat → Nat) :=
  ∀ x, 0<x → ¬marked n (x%radix n) → (f x:Int)=bg (ell n) J x

theorem Ordinary.close (o : Ordinary n J f) (e : f 0=0) : close_columns n f := by
  intro x h
  apply Classical.byContradiction
  intro p
  have hx : 0<x := Nat.pos_of_ne_zero (by rintro rfl;omega)
  have eq := o x hx p
  unfold bg at eq
  split at eq <;> omega

theorem Ordinary.partner_value (o : Ordinary n J f) (h : 15≤n) (g : Book n J)
    (a b q u : Bool) (hx : 0<x) (i : Int)
    (e : (x:Int)=(tip a b).addr n-(tip q u).addr n-Addr.split n+i*C (ell n)) :
    f x=if q=a then 1 else 2 := by
  have clr : ¬marked n (x%radix n) := by
    rintro ⟨z,hz,hp⟩
    have eq : (↑(x%radix n):Int) = (↑(loc n z%radix n):Int) := congrArg Nat.cast hp
    rw [Int.natCast_emod,Int.natCast_emod,loc_ok h hz,radix_eq,e,(formula (ell n)).2,
      ←Int.mul_assoc,Int.add_mul_emod_self_right] at eq
    exact unmarked h a b q u hz eq
  have eq := o x hx clr
  rw [e,periodic,g.partners] at eq
  unfold shade at eq
  split <;> split at eq <;> first | contradiction | omega

theorem Ordinary.terminal (o : Ordinary n J f) (h : 15≤n) (g : Book n J)
    {a b q u : Bool} {s t y : Nat}
    (v : (groups n h).site s y q u+(groups n h).d+s*(groups n h).C <
       (groups n h).site s t a b) :
    f ((groups n h).site s t a b-
      ((groups n h).site s y q u+(groups n h).d+s*(groups n h).C))=if q=a then 1 else 2 := by
  apply o.partner_value h g a b q u (Nat.sub_pos_of_lt v) (((t-10*s:Nat):Int)-↑(y-10*s:Nat)-s)
  rw [Int.natCast_sub (Nat.le_of_lt v),at_tip,at_tip]
  change (↑(loc n (tip a b)+(t-10*s)*span n):Int)-
    ↑(loc n (tip q u)+(y-10*s)*span n+move n+s*span n)=_
  simp only [Int.natCast_add,Int.natCast_mul,span_eq,loc_ok h (tip_valid n a b),
      loc_ok h (tip_valid n q u),split_eq]
  rw [Int.sub_mul,Int.sub_mul]
  omega

theorem rails {ι : Type} {d r t : ι} {A : Index d r t} {β : Nat}
    {N : Switch.Program ι} {F : Rules} {E : Nat → Prop}
    (g : Book A.n J) (o : Ordinary A.n J f)
    (one : ∀ k, allow F 1 k ↔ unary A.n (leads A β N) k)
    (D : Dye (groups A.n A.many) s E f) :
    Rails (groups A.n A.many) s E f F where
  toDye := D
  cross y _ := crossed one s y
  only _ _ _ _ _ := terminal_only one D
  partner _ _ _ _ _ _ _ _ h := o.terminal A.many g h

end Moving.AddressBook
