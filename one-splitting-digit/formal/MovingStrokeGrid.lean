import MovingStrokeParity

/-! Mark-free test columns, exact low parity and the unary mask. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Addr Moving.Early Moving.Uniform Moving.Catalogue
variable {n x i j : Nat} {G : Int → Prop} {I : Ink}

theorem blank_tiny (hn : 15≤n) (hx : x≤4) (j : Nat) :
    ¬marked n ((x+j*radix n)%radix n) := by
  rintro ⟨z,hz,he⟩
  rw [Nat.add_mul_mod_self_right] at he
  apply Mark.reserve hn z hz x (by omega) (by omega)
  have hh := congrArg (fun t : Nat => (t:Int)) he
  simp only [Int.natCast_emod,loc_ok hn hz,radix_eq] at hh
  exact hh.symm

open Classical

theorem bg_first (n : Nat) (G : Int → Prop) (hx : 0<x) (hy : x≤radix n) :
    bg (ell n) G x=(x:Int)%2+2*(if G x then 1 else 0) := by
  have hr := radix_eq n
  have hp : page (ell n) x=0 := page_of (by omega) (by omega)
  have hc : col (ell n) x=x := by
    rw [col,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [bg,hc,hp];split <;> omega

theorem probe (hn : 15≤n) (g : Book n G) (I : Ink) (hx : x=1 ∨ x=2) (j : Nat) :
    render n G I (x+j*radix n)=x%2+2*(j%2) := by
  have t := wide n
  have he := render_ordinary n G I (x+j*radix n) (by omega) (blank_tiny hn (by omega) j)
  have hp : ¬G x := by
    rcases hx with rfl|rfl
    · exact fun p => by have := g.even _ p;omega
    · exact g.two
  rw [Int.natCast_add,Int.natCast_mul,radix_eq,translate,
    bg_first n G (by omega) (by omega),ite_eq_right hp] at he
  split at he <;> omega

variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Index K.erase (K.raise false) (K.raise true)}

theorem Plate.grid (P : Plate K A G L) (hβ : top A.n<L.a.beta) (e : Nat) (I : Ink) :
    Bands.Grid (parse (L.word e 4)) (render A.n G I)
      (radix A.n) (depth A.n*radix A.n) (move A.n+L.s e*span A.n) := by
  have fw := P.actual e
  rw [P.pos e] at fw
  have w := wide A.n
  refine ⟨by omega,?_,even _,?_,.inr (appended_odd _ _),fw.two,
    fun _ hx hy => (fw.one _).mpr (.inl ⟨hx,hy⟩),?_,
    (fw.one _).mpr (.inr (.inl rfl)),(fw.one _).mpr (.inr (.inr (.inl rfl))),
    parity_render A.many P.book I,?_,?_⟩
  · have := Nat.mul_le_mul_right (radix A.n) (slope A.n)
    omega
  · rw [Nat.mul_mod,even];simp
  · intro k hk he
    rcases (fw.one _).mp hk with ⟨_,h⟩|a|a|t
    · omega
    · exact .inl a
    · exact .inr a
    · have := leads_size (geometry A.many) hβ K.covers t
      omega
  · intro j;exact probe A.many P.book I (x:=1) (.inl rfl) j
  · intro j;simpa using probe A.many P.book I (x:=2) (.inr rfl) j

end Moving.AddressBook
