import MovingComparison
import MovingWireUnique

/-! Recover the exact direct and programmed unary wires from actual
distances. The comparison includes all short odd moves and both even
moves, without relying on finite simulations. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Switch Moving.Catalogue

variable {ι : Type} {d r t : ι} {A : Index d r t} {β k i j n : Nat} {N : Program ι}
  {v w : Mark}

theorem FixedLink.named {δ : Nat} (p : FixedLink n v w δ) : Lead n v w := by
  cases p with
  | master i _ _ => exact .seed i
  | gate i _ _ => exact .reveal i
  | top => exact .first
  | mid => exact .second

theorem wired_name (A : Index d r t) (b : Bool) (i : ι) (u : Source ι) :
    Lead A.n (target A b i) (origin A u) := by
  cases u with
  | one j => exact .simple _ _ ((A.primary _).mpr ⟨j,rfl⟩)
  | sum j k => exact .sum _ _ _

def longLink (A : Index d r t) (β : Nat) (N : Program ι) (v w : Mark) (k : Nat) :=
  (∃ δ, FixedLink A.n v w δ ∧ (k:Int)=v.addr A.n-w.addr A.n-(δ:Int)*R (ell A.n)) ∨
  ∃ b i u δ, (u,δ)∈N i ∧ v=target A b i ∧ w=origin A u ∧
    (k:Int)=v.addr A.n-w.addr A.n+(↑(8*β+δ):Int)*C (ell A.n)

theorem restore_link (hk : leads A β N k)
    (hv : v.valid A.n) (hw : w.valid A.n)
    (hx : (k:Int)%R (ell A.n)=(v.addr A.n-w.addr A.n)%R (ell A.n)) :
    longLink A β N v w k := by
  rcases hk with ⟨a,b,δ,q,eq⟩|⟨b,i,u,δ,e,eq⟩
  · obtain ⟨ha,hb,_⟩ := fixed_ok A.many q
    rw [eq,Int.sub_mul_emod_self_right] at hx
    obtain ⟨rfl,rfl⟩ := Lead.unique A.many A.odd q.named ha hb hv hw hx.symm
    exact .inl ⟨δ,q,eq⟩
  · have hβ := (tgt_valid A b i).1
    have hu := (src_valid A u).1
    rw [eq,(formula (ell A.n)).2,←Int.mul_assoc,Int.add_mul_emod_self_right] at hx
    obtain ⟨rfl,rfl⟩ := Lead.unique A.many A.odd (wired_name A b i u)
      hβ hu hv hw hx.symm
    exact .inr ⟨b,i,u,δ,e,rfl,rfl,eq⟩

theorem diff_row (h : 15≤n) (hv : v.valid n) (hw : w.valid n)
    (e : loc n v+i*span n=loc n w+j*span n+k) :
    (k:Int)=v.addr n-w.addr n+((i:Int)-j)*C (ell n) := by
  have q : ((loc n v+i*span n:Nat):Int)=(↑(loc n w+j*span n+k):Int) := congrArg Nat.cast e
  simp only [Int.natCast_add,Int.natCast_mul,loc_ok h hv,loc_ok h hw,span_eq] at q
  rw [Int.sub_mul];omega

theorem row_mod (h : 15≤n) (hv : v.valid n) (hw : w.valid n)
    (e : loc n v+i*span n=loc n w+j*span n+k) :
    (k:Int)%R (ell n)=(v.addr n-w.addr n)%R (ell n) := by
  rw [diff_row h hv hw e,(formula (ell n)).2,←Int.mul_assoc,Int.add_mul_emod_self_right]

theorem close_forbidden (h : 15≤n) (hv : v.valid n) (hw : w.valid n)
    (vn : v≠.N) (wn : w≠.N)
    (e : loc n v+i*span n=loc n w+j*span n+k)
    (lo : 0<k) (hi : k<span n) (q : k≤2*radix n ∨ span n≤k+2*radix n) : False := by
  by_cases eq : v=w
  · subst w
    have v₁ := congrArg (·%span n) e
    rw [Nat.add_right_comm (loc n v) (j*span n),Nat.add_mul_mod_self_right,
       Nat.add_mul_mod_self_right] at v₁
    exact Nat.not_le_of_gt hi (Nat.le_of_dvd lo ((shifted _ _ _).mp v₁.symm))
  have hh := diff_row h hv hw e
  have a := Mark.distinct h v w hv hw vn wn eq ((j:Int)-i)
  have b := Mark.distinct h v w hv hw vn wn eq ((j:Int)-i+1)
  rw [Int.sub_mul] at hh
  rw [Int.sub_mul,←radix_eq] at a
  rw [Int.add_mul,Int.sub_mul,Int.one_mul,←radix_eq] at b
  have := span_eq n
  omega

theorem only_long (hk : unary A.n (leads A β N) k)
    (hv : v.valid A.n) (hw : w.valid A.n) (vn : v≠.N) (wn : w≠.N)
    (e : loc A.n v+i*span A.n=loc A.n w+j*span A.n+k) :
    longLink A β N v w k := by
  have hw' := wide A.n
  have hs := size A.n
  have hd := rows (n:=A.n)
  rcases hk with s|rfl|rfl|s
  · exact False.elim (close_forbidden A.many hv hw vn wn e (by omega) (by omega) (by omega))
  · exact False.elim (close_forbidden A.many hv hw vn wn e (by omega) (by omega) (by omega))
  · exact False.elim (close_forbidden A.many hv hw vn wn e (by omega) (by omega) (by omega))
  · exact restore_link s hv hw (row_mod A.many hv hw e)

end Moving.AddressBook
