import Std
/-! Two-scale separation for Appendix A.2.
Use signed coefficient lists, in the fixed primitive order. The time
coordinate may be arbitrarily large; the phase and parity errors
are controlled uniformly by the absolute coefficient budget. -/
namespace Moving.Addr
variable {v w : List Int} {x y t h b : Int} {k : Nat}

def mass : List Int → Nat
  | [] => 0
  | x::v => x.natAbs+mass v

def digit : List Int → Int
  | [] => 0
  | x::v => x+100*digit v

def norm (w : List Int) (k : Nat) := ∀x∈w, Int.natAbs x≤k

theorem norm_mass (h : mass v≤k) : norm v k := by
  induction v with
  | nil => simp [norm]
  | cons x v ih =>
    rw [mass] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    · exact ih (by omega) y hy

theorem norm.rev (h : norm v k) : norm v.reverse k := fun x hx => h x (List.mem_reverse.mp hx)

theorem digits (h : norm v 62) :
    -(100:Int)^v.length<digit v ∧ digit v<100^v.length ∧
    (digit v=0 ↔ ∀ x∈v, x=0) := by
  induction v with
  | nil => simp [digit]
  | cons x v ih =>
    obtain ⟨h1,h2,he⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hx := h x (List.mem_cons_self)
    rw [digit,List.length_cons,Int.pow_succ]
    refine ⟨by omega,by omega,?_⟩
    constructor
    · intro he'
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      · exact he.mp (by omega) y hy
    · intro h0
      have h' := h0 x List.mem_cons_self
      have := he.mpr (fun y hy => h0 y (List.mem_cons_of_mem x hy))
      omega

def dot : List Int → List Int → Int
  | x::xs, y::ys => x*y+dot xs ys
  | _, _ => 0

theorem dot_bound (v : List Int) (h : norm w k) :
    (dot v w).natAbs ≤ k*mass v := by
  induction v generalizing w with
  | nil => simp [dot,mass]
  | cons x v ih =>
    cases w with
    | nil => simp [dot]
    | cons y w =>
      have hy := h y List.mem_cons_self
      have h' := ih (w:=w) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      rw [dot,mass,Nat.mul_add]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul,Nat.mul_comm x.natAbs]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hy) h'

def diff (v w : List Int) := List.zipWith (·-·) v w

theorem difference (he : v.length = w.length) :
    (diff v w).length=v.length ∧ mass (diff v w)≤mass v+mass w ∧
    digit (diff v w)=digit v-digit w ∧
    ((∀ x∈diff v w, x=0) ↔ v=w) := by
  induction v generalizing w with
  | nil =>
    have : w=[] := by simpa using he.symm
    subst w;simp [diff,mass,digit]
  | cons x v ih =>
    cases w with
    | nil => simp at he
    | cons y w =>
      obtain ⟨a,b,c,d⟩ := ih (w:=w) (by simpa using he)
      have := Int.natAbs_sub_le x y
      change ((x-y)::diff v w).length=_ ∧ mass ((x-y)::diff v w) ≤ _ ∧
        digit ((x-y)::diff v w)=_ ∧ ((∀ a∈((x-y)::diff v w), a=0) ↔ _)
      simp only [List.length_cons,mass,digit,List.forall_mem_cons,List.cons.injEq,a,d]
      exact ⟨True.intro,by omega,by omega,and_congr (by omega) Iff.rfl⟩

theorem dot_difference (he : v.length=w.length) (l : List Int) :
    dot (diff v w) l = dot v l - dot w l := by
  induction v generalizing w l with
  | nil =>
    have : w=[] := by simpa using he.symm
    subst w;simp [dot,diff]
  | cons x v ih =>
    cases w with
    | nil => simp at he
    | cons y w =>
      cases l with
      | nil => simp [dot]
      | cons a l =>
        change (x-y)*a+dot (diff v w) l=_ 
        rw [Int.sub_mul,ih (by simpa using he),dot,dot]
        omega

def P (k : Nat) : Int := 100^k
def U (k : Nat) : Int := 2000000*P k
def R (k : Nat) : Int := 10000*U k
def H (k : Nat) : Int := 2000000*R k
def T (k : Nat) : Int := (100000000*P k)*H k
def C (k : Nat) : Int := 100*T k

theorem pos (k : Nat) : 0<P k ∧ 0<U k ∧ 0<R k ∧ 0<H k ∧ 0<T k ∧ 0<C k := by
  have hp : 0<P k := Int.pow_pos (by decide)
  have hu : 0<U k := by unfold U;omega
  have hr : 0<R k := by unfold R;omega
  have hh : 0<H k := by unfold H;omega
  have ht : 0<T k := Int.mul_pos (by omega) hh
  exact ⟨hp,hu,hr,hh,ht,by unfold C;omega⟩

theorem formula (k : Nat) :
    R k=2*100^(k+5) ∧ C k=2*100^(k+8)*R k := by
  constructor
  · rw [Int.pow_add]
    unfold R U P
    omega
  · rw [Int.pow_add]
    unfold C T H P
    rw [Int.mul_comm ((100:Int)^k) (100^8),←Int.mul_assoc 2,
      show (2:Int)*100^8=100*100000000*2000000 by decide]
    ac_rfl

structure Row where
  time : List Int
  phase : List Int
  parity : List Int
  ph : norm phase 20000
  bit : norm parity 1

namespace Row

def fine (a : Row) (v : List Int) := 200*digit v + dot v a.parity

def residue (a : Row) (v : List Int) := dot v a.phase * U v.length + a.fine v

def value (a : Row) (v : List Int) :=
  dot v a.time * T v.length + digit v.reverse * H v.length + a.residue v

variable (a : Row)
theorem subtract (he : v.length=w.length) :
    a.value (diff v w)=a.value v-a.value w := by
  have h := (difference he).1
  have h' := (difference (v:=v.reverse) (w:=w.reverse)
    (by simpa only [List.length_reverse] using he)).2.2.1
  have ht : (diff v w).reverse=diff v.reverse w.reverse := List.reverse_zipWith he
  unfold value residue fine
  rw [h,ht,h',dot_difference he,dot_difference he,dot_difference he,(difference he).2.2.1,
    ←he,Int.sub_mul,Int.sub_mul,Int.sub_mul]
  omega

theorem fine_bounds (M : mass v≤62) (h : ¬∀x∈v, x=0) :
    (4<a.fine v ∨ a.fine v< -4) ∧
    -(U v.length)+4<a.fine v ∧ a.fine v<U v.length-4 := by
  have hh := dot_bound v a.bit
  obtain ⟨h1,h2,h3⟩ := digits (norm_mass M)
  have hn : digit v≠0 := fun e => h (h3.mp e)
  unfold fine U P
  omega

theorem residue_bounds (M : mass v≤62) :
    -(125*R v.length)<a.residue v ∧ a.residue v<125*R v.length := by
  have he := dot_bound v a.ph
  have hp := dot_bound v a.bit
  obtain ⟨h1,h2,_⟩ := digits (norm_mass M)
  have h0 : 0<U v.length := (pos _).2.1
  have ht := Int.mul_le_mul_of_nonneg_right (by omega : -1240000 ≤ dot v a.phase)
    (Int.le_of_lt h0)
  have hx := Int.mul_le_mul_of_nonneg_right (by omega : dot v a.phase ≤1240000)
    (Int.le_of_lt h0)
  have hc : U v.length=2000000*100^v.length := rfl
  unfold residue R fine
  omega

end Row

theorem product_nonzero {i n : Int} (h : 0<n) (hi : i≠0) :
    i*n≤ -n ∨ n≤i*n := by
  rcases (show i≤ -1 ∨ 1≤i by omega) with hu|hu
  · have := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt h);omega
  · have := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt h);omega

theorem shift_small {i n x : Int} (h : 0<n)
    (e : (4<x ∨ x< -4) ∧ -n+4<x ∧ x<n-4) :
    4<i*n+x ∨ i*n+x< -4 := by
  by_cases hx : i=0
  · rw [hx,Int.zero_mul,Int.zero_add];exact e.1
  · have := product_nonzero h hx;omega

theorem shift_tag {j m k : Int} (h : 0<k) (hj : -k<j ∧ j<k) (hn : j≠0) :
    m*(100000000*k)+j≠0 := by
  by_cases ht : m=0
  · rwa [ht,Int.zero_mul,Int.zero_add]
  · have := product_nonzero (by omega : 0<100000000*k) ht;omega

namespace Row
variable (a : Row)
theorem small_separation (M : mass v≤62) (h : ¬∀x∈v, x=0) (j : Int) :
    4<a.value v-j*R v.length ∨ a.value v-j*R v.length< -4 := by
  let i := (dot v a.time * (100000000 * P v.length) + digit v.reverse) *
    2000000*10000 + dot v a.phase - j*10000
  have he : a.value v-j*R v.length=i*U v.length+a.fine v := by
    unfold i value residue T H R
    simp only [Int.sub_mul,Int.add_mul,Int.mul_assoc]
    omega
  rw [he]
  exact shift_small (pos _).2.1 (a.fine_bounds M h)

theorem large_separation (M : mass v≤62) (h : ¬∀x∈v, x=0) (j : Int) :
    100*R v.length<a.value v-j*C v.length ∨
    a.value v-j*C v.length< -(100*R v.length) := by
  have Hrev := digits (norm_mass M).rev
  rw [List.length_reverse] at Hrev
  have h0 : digit v.reverse≠0 :=
    fun he => h (fun x hx => Hrev.2.2.mp he x (List.mem_reverse.mpr hx))
  let i := (dot v a.time-j*100)*(100000000*P v.length)+digit v.reverse
  have hu : i≠0 := shift_tag (pos _).1 ⟨Hrev.1,Hrev.2.1⟩ h0
  have hx : a.value v-j*C v.length=i*H v.length+a.residue v := by
    unfold i value T C
    unfold T
    simp only [Int.sub_mul,Int.add_mul,Int.mul_assoc]
    omega
  rw [hx]
  have hv := product_nonzero (pos v.length).2.2.2.1 hu
  have hc := a.residue_bounds M
  have hp := (pos v.length).2.2.1
  unfold H at *
  omega
end Row

namespace Row
variable (a : Row)
theorem small_columns (hv : mass v≤31) (hw : mass w≤31)
    (he : v.length=w.length) :
    a.value v%R v.length = a.value w%R v.length ↔ v=w := by
  constructor
  · intro hz
    have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz
    obtain ⟨j,hj⟩ := Int.dvd_iff_emod_eq_zero.mpr eq
    obtain ⟨h0,h1,_,h2⟩ := difference he
    apply h2.mp
    apply Classical.byContradiction
    intro h
    have hc := a.small_separation (v:=diff v w) (by omega) h j
    rw [h0,a.subtract he,Int.mul_comm j] at hc
    omega
  · rintro rfl;rfl

theorem avoid_reserved (hv : mass v≤62) (h : ¬∀x∈v, x=0) (i : Int)
    (hi : -4≤i) (hj : i≤4) : a.value v%R v.length≠i%R v.length := by
  intro he
  obtain ⟨j,hj'⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  have hs := a.small_separation hv h j
  rw [Int.mul_comm j] at hs
  omega

theorem separation (hv : mass v≤31) (hw : mass w≤31)
    (he : v.length=w.length) (hn : v≠w) (j : Int) :
    100*R v.length<a.value v-a.value w-j*C v.length ∨
    a.value v-a.value w-j*C v.length< -(100*R v.length) := by
  obtain ⟨h0,h1,_,h2⟩ := difference he
  have hh := a.large_separation (v:=diff v w) (by omega) (fun h => hn (h2.mp h)) j
  rw [h0,a.subtract he] at hh
  exact hh

theorem nominal (hv : mass v≤62) :
    let error := a.value v-dot v a.time*T v.length;
    -(C v.length)<10000*error ∧ 10000*error<C v.length := by
  dsimp only
  have hh := digits (norm_mass hv).rev
  rw [List.length_reverse] at hh
  have hl : -P v.length<digit v.reverse := hh.1
  have hu : digit v.reverse<P v.length := hh.2.1
  have hp := (pos v.length).2.2.2.1
  have hi := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hl) (Int.le_of_lt hp)
  have hj := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hu) (Int.le_of_lt hp)
  rw [Int.neg_mul] at hi
  have hr := a.residue_bounds hv
  have hm := Int.mul_le_mul_of_nonneg_right (show 1≤P v.length from (pos v.length).1)
    (Int.le_of_lt hp)
  have hc : C v.length=10000000000*(P v.length*H v.length) := by
    unfold C T
    rw [Int.mul_assoc 100000000,←Int.mul_assoc];rfl
  have hH : H v.length=2000000*R v.length := rfl
  unfold value
  omega

end Row

/-- There are i primitive symbols before the selected one and j after it. -/
def basis (i j : Nat) := List.replicate i (0:Int) ++ [1] ++ List.replicate j 0

theorem basis_rev (i j : Nat) : (basis i j).reverse=basis j i := by
  simp [basis]

theorem basis_length (i j : Nat) : (basis i j).length=i+j+1 := by
  simp [basis];omega

theorem digit_zeros (k : Nat) : digit (List.replicate k 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,digit,ih]

theorem digit_basis (i j : Nat) : digit (basis i j)=100^i := by
  induction i with
  | zero => simp [basis,digit,digit_zeros]
  | succ i ih =>
    have he : basis (i+1) j=0::basis i j := by simp [basis,List.replicate_succ]
    rw [he,digit,ih,Int.pow_succ,Int.zero_add,Int.mul_comm 100]

theorem dot_zeros (k : Nat) (l : List Int) : dot (List.replicate k 0) l=0 := by
  induction k generalizing l with
  | zero => simp [dot]
  | succ k ih => cases l <;> simp [List.replicate_succ,dot,ih]

theorem dot_basis (i j : Nat) (l : List Int) : dot (basis i j) l=l[i]?.getD 0 := by
  induction i generalizing l with
  | zero => cases l <;> simp [basis,dot,dot_zeros]
  | succ i ih =>
    have he : basis (i+1) j=0::basis i j := by simp [basis,List.replicate_succ]
    rw [he]
    cases l <;> simp [dot,ih]

theorem chunk (i j : Nat) :
    C (i+j+1)/(100^(i+6))=100^j*H (i+j+1) := by
  refine Int.ediv_eq_of_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide))) ?_
  unfold C T P
  have he : (100:Int)*100000000=100^5 := by decide
  rw [←Int.mul_assoc,←Int.mul_assoc,he,←Int.pow_add,
    show 5+(i+j+1)=j+(i+6) by omega,Int.pow_add]
  ac_rfl

theorem primitive (a : Row) (i j : Nat) :
    let k := i+j+1
    a.value (basis i j) = a.time[i]?.getD 0 * (C k/100) + C k/100^(i+6) +
      a.phase[i]?.getD 0 * (R k/10000) + 2*100^(i+1) + a.parity[i]?.getD 0 := by
  dsimp only
  have h₁ : C (i+j+1)/100 = T (i+j+1) := Int.mul_ediv_cancel_left _ (by decide)
  have h₂ : R (i+j+1)/10000 = U (i+j+1) := Int.mul_ediv_cancel_left _ (by decide)
  unfold Row.value Row.residue Row.fine
  rw [h₁,h₂,chunk,basis_length,basis_rev,digit_basis,digit_basis,
    dot_basis,dot_basis,dot_basis,Int.pow_succ]
  omega


end Moving.Addr
