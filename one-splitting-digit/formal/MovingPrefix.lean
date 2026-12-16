import MovingVariableLinks

/-! All address-built inputs and both first pages of the split-free
word. No nonsplitting mex claim remains an assumption. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Mask Moving.Addr Moving.Switch Moving.Catalogue

structure Colors (n : Nat) (J : Nat → Prop) : Prop where
  two : ¬J 2
  four : J 4
  tower : J (start n)

theorem tower_position (n : Nat) :
    col (ell n) (Mark.addr n .Q)=start n ∧ page (ell n) (Mark.addr n .Q)=head n := by
  have h := post n
  rw [←crown_eq,crown,Int.natCast_add,Int.natCast_mul,radix_eq]
  have h' : (start n:Int)≤R (ell n) := by rw [←radix_eq];omega
  constructor
  · unfold col
    rw [show (start n:Int)+(head n:Int)*R (ell n)-1=
        (start n:Int)-1+(head n:Int)*R (ell n) by omega,Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · exact page_of (by omega) (by omega)

theorem colors {n : Nat} {a : Row} {ask : List Int → Int → Prop} {v : List Int}
    (h : Goals a (ell n) ask) (e : ask v 0) (u : a.value v=Mark.addr n .Q) :
    Colors n (fun x => flips a (ell n) ask x) := by
  refine ⟨h.two,.inl rfl,?_⟩
  have eq := h.flip e (by decide)
  rw [u,(tower_position n).1,(tower_position n).2] at eq
  apply eq.mpr
  have := (height n).2;omega

variable {ι : Type} {d r t : ι} {A : Index d r t} {β : Nat} {N : Program ι}
    {J : Nat → Prop} {l : List ι}

structure Prefix (A : Index d r t) (β : Nat) (N : Program ι) (J : Nat → Prop) where
  U : OctalWord
  clean : Clean U
  fixed : Fixed (whole A.n J (pad A.n)) (unary A.n (leads A β N)) (parse U) 0
  base : Bands.Paint (parse U) (game (parse U)) (radix A.n) (depth A.n*radix A.n) 0
  small : ∀ i, game (parse U) i≤5
  peak : game (parse U) (crown A.n)=5

theorem prefix_exists (u : Geometry A.n) (hβ : top A.n<β)
    (c : ∀ i, i∈l) (b : Colors A.n J) (N : Program ι) :
    Nonempty (Prefix A β N J) := by
  have v : Clear A.n J (pad A.n) (leads A β N) :=
    ⟨b.two,b.four,b.tower,pad_bound u,bounded u hβ c N,
      fun _ h => (pad_range u h).1,pad_two u,pad_crown u,
      fun _ h => (leads_size u hβ c h).2.2⟩
  obtain ⟨U,cl,f⟩ := store (finite_whole v) (finite_unary v)
  obtain ⟨paint,cap,maximum⟩ := simple v f
  exact ⟨⟨U,cl,f,paint,cap,maximum⟩⟩

theorem Prefix.append (p : Prefix A β N J) (s : Nat)
    (h : p.U.length<move A.n+s*span A.n) :
    Fixed (whole A.n J (pad A.n)) (unary A.n (leads A β N))
      (parse (slot p.U (move A.n+s*span A.n) 4)) (move A.n+s*span A.n) :=
  extend p.clean p.fixed h

end Moving.AddressBook
