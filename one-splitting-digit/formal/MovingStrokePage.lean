import MovingStrokeFree

/-! Integer page coordinates for all positive heaps in a marked
column, including negative pages strictly before a mark. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early
variable {n x y i j : Nat} {Z' W' : Mark} {p q : Int} {I : Ink} {G : Int → Prop}

def Page (n : Nat) (z : Mark) (x : Nat) (p : Int) :=
  (x:Int)=z.addr n+p*R (ell n)

theorem Page.column (h : Page n Z' x p) :
    (x:Int)%R (ell n)=Z'.addr n%R (ell n) := by rw [h,Int.add_mul_emod_self_right]

theorem Page.natural (hn : 15≤n) (hz : Z'.valid n) (h : Page n Z' x p) :
    x%radix n=loc n Z'%radix n := by
  have m := h.column
  rw [←radix_eq,←loc_ok hn hz,←Int.natCast_emod,←Int.natCast_emod] at m;omega

theorem Page.exists_page (hn : 15≤n) (hz : Z'.valid n)
    (e : x%radix n=loc n Z'%radix n) : ∃ p,Page n Z' x p := by
  have he := congrArg (fun z : Nat => (z:Int)) e
  simp only [Int.natCast_emod,radix_eq,loc_ok hn hz] at he
  obtain ⟨p,hp⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  exact ⟨p,by rw [Int.mul_comm] at hp;unfold Page;omega⟩

theorem Page.previous (h : Page n Z' x p) (hy : j*radix n≤x) :
    Page n Z' (x-j*radix n) (p-(j:Int)) := by
  unfold Page at *
  rw [Int.natCast_sub hy,Int.natCast_mul,radix_eq,Int.sub_mul];omega

theorem Page.left (h : Page n Z' x p) (hy : radix n≤x) :
    Page n Z' (x-radix n) (p-1) := by
  simpa using h.previous (j:=1) (by simpa using hy)

theorem ordered_pages (n : Nat) (h : p*R (ell n)≤q*R (ell n)) : p≤q := by
  by_cases u : p≤q
  · exact u
  have := Int.mul_lt_mul_of_pos_right (show q<p by omega) (pos (ell n)).2.2.1
  omega

theorem cancel_page (n : Nat) (h : p*R (ell n)=q*R (ell n)) : p=q := by
  have := ordered_pages n (Int.le_of_eq h)
  have := ordered_pages n (Int.le_of_eq h.symm)
  omega

theorem Page.unique (h : Page n Z' x p) (g : Page n Z' x q) : p=q := by
  unfold Page at *; exact cancel_page n (by omega)

theorem Page.same (hn : 15≤n) (hz : Z'.valid n) (hw : W'.valid n)
    (zn : Z'≠.N) (wn : W'≠.N) (e : Page n Z' x p) (f : Page n W' x q) : Z'=W' :=
  (Mark.column hn Z' W' hz hw zn wn).mp (e.column.symm.trans f.column)

theorem Page.at_coords (hn : 15≤n) (hz : Z'.valid n) (h : Page n Z' x p) :
    x+j*radix n=loc n Z'+i*span n ↔ p=(i:Int)*((depth n:Int)+1)-j := by
  have e : (↑(span n):Int)=((depth n:Int)+1)*R (ell n) := by
    rw [span,Int.natCast_mul,radix_eq,Int.natCast_add,Int.natCast_one]
  constructor
  · intro f
    have g := congrArg (fun z : Nat => (z:Int)) f
    simp only [Int.natCast_add,Int.natCast_mul,loc_ok hn hz,radix_eq,e] at g
    apply cancel_page n
    rw [Int.sub_mul,Int.mul_assoc]
    unfold Page at h;omega
  · intro hp
    have f : (↑(x+j*radix n):Int)=↑(loc n Z'+i*span n) := by
      simp only [Int.natCast_add,Int.natCast_mul,loc_ok hn hz,radix_eq,e]
      unfold Page at h
      rw [hp,Int.sub_mul,Int.mul_assoc] at h
      omega
    omega

theorem Page.under (h : Page n Z' x p) (g : Book n G) (hz : Z'.valid n) :
    underlay n G x = if p%2=0 then Z'.ground.toNat else
      (2+2*(Z'.ground%2)-Z'.ground).toNat := by
  have hq := g.base _ hz
  have hp : Z'.addr n%2=Z'.ground%2 := by
    unfold bg at hq;split at hq <;> omega
  rw [underlay,h,translate,hq,hp]
  split <;> rfl

end Moving.AddressBook
