import MovingAddr
/-! Realizing simultaneous low-background requests from the symbolic
odd/even tests. No complete list of marks or gates is postulated here. -/
namespace Moving.Addr
variable {v w : List Int} {x y t h b : Int} {k : Nat}

def col (k : Nat) (x : Int) := (x-1)%R k+1
def page (k : Nat) (x : Int) := (x-1)/R k
noncomputable def bg (k : Nat) (J : Int → Prop) (x : Int) : Int := by
  classical
  exact x%2 + 2 * (if J (col k x) then 1-page k x%2 else page k x%2)

theorem col_eq (k : Nat) (x y : Int) : col k x=col k y ↔ x%R k=y%R k := by
  unfold col
  rw [Int.add_left_inj,Int.emod_sub_cancel_right]

theorem col_tiny (k : Nat) (hx : 1≤x) (hu : x≤4) : col k x=x := by
  have hp := (pos k).2.1
  have hr : R k=10000*U k := rfl
  rw [col,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem col_parity (k : Nat) (x : Int) : col k x%2=x%2 := by
  have h : (2:Int)∣R k := ⟨5000*U k,by unfold R;omega⟩
  have h' := Int.emod_emod_of_dvd (x-1) h
  unfold col
  omega

theorem page_of (ht : t*R k<x) (hx : x≤t*R k+R k) : page k x=t := by
  have hp := (pos k).2.2.1
  have hl := (Int.le_ediv_iff_mul_le hp).mpr (show t*R k≤x-1 by omega)
  have hu := (Int.ediv_lt_iff_lt_mul hp).mpr (show x-1<(t+1)*R k by
    rw [Int.add_mul,Int.one_mul];omega)
  unfold page
  omega

namespace Row
variable (a : Row)
theorem parts (v : List Int) : ∃ q, a.value v = q*R v.length +
    dot v a.phase*U v.length + a.fine v ∧ q%2=0 := by
  let b := dot v a.time*(100000000*P v.length)+digit v.reverse
  refine ⟨b*2000000,?_,by omega⟩
  unfold value residue T H b
  simp only [Int.add_mul,Int.mul_assoc,Int.add_assoc]

theorem parity_value (v : List Int) : a.value v%2=dot v a.parity%2 := by
  obtain ⟨q,hq,_⟩ := a.parts v
  rw [hq]
  unfold R U fine
  rw [←Int.mul_assoc q,Int.mul_comm q,Int.mul_assoc,
    ←Int.mul_assoc (dot v a.phase),Int.mul_comm (dot v a.phase),Int.mul_assoc]
  omega

theorem phases (v : List Int) : ∃ q, q%2=0 ∧
    a.value v=q*R v.length+(dot v a.phase%20000)*U v.length+a.fine v := by
  obtain ⟨j,hj,hq⟩ := a.parts v
  refine ⟨j+2*(dot v a.phase/20000),by omega,?_⟩
  have h := congrArg (fun z => z*U v.length) (Int.emod_add_mul_ediv (dot v a.phase) 20000)
  rw [Int.add_mul,Int.mul_assoc] at h
  rw [hj,Int.add_mul j,Int.mul_assoc 2]
  unfold R
  rw [←Int.mul_assoc (dot v a.phase/20000),Int.mul_comm (dot v a.phase/20000),Int.mul_assoc 10000]
  omega

theorem aligned (hv : mass v≤62) (hh : ¬∀ x∈v,x=0) (c : Int)
    (hr : 10000*c<dot v a.phase%20000 ∧ dot v a.phase%20000<10000*(c+1)) :
    page v.length (a.value v)%2=c%2 := by
  obtain ⟨j,hj,hq⟩ := a.phases v
  obtain ⟨_,hl,hu⟩ := a.fine_bounds hv hh
  have hp := (pos v.length).2.1
  have lo := Int.mul_le_mul_of_nonneg_right
    (by omega : 10000*c + 1 ≤dot v a.phase%20000) (Int.le_of_lt hp)
  have hi := Int.mul_le_mul_of_nonneg_right
    (by omega : dot v a.phase%20000≤10000*c+9999) (Int.le_of_lt hp)
  rw [Int.add_mul,Int.one_mul,Int.mul_assoc] at lo
  rw [Int.add_mul,Int.mul_assoc] at hi
  have add : (j+c)*R v.length=j*R v.length+10000*(c*U v.length) := by
    rw [Int.add_mul]
    congr 1
    unfold R
    rw [←Int.mul_assoc,Int.mul_comm c,Int.mul_assoc]
  have hR : R v.length=10000*U v.length := rfl
  have he := page_of (t:=j+c) (k:=v.length) (x:=a.value v) (by omega) (by omega)
  omega

end Row

/-- Each request has the right parity. The extra strict phase
test applies to odd addresses only. Duplicate requests agree. -/
structure Goals (a : Row) (k : Nat) (ask : List Int → Int → Prop) : Prop where
  len : ∀ v c, ask v c → v.length=k
  small : ∀ v c, ask v c → mass v≤31
  nonzero : ∀ v c, ask v c → ¬∀x∈v,x=0
  range : ∀ v c, ask v c → 0≤c ∧ c≤3
  sign : ∀ v c, ask v c → dot v a.parity%2=c%2
  phase : ∀ v c, ask v c → c%2=1 →
    10000*(c/2)<dot v a.phase%20000 ∧ dot v a.phase%20000<10000*(c/2+1)
  consistent : ∀ v c d, ask v c → ask v d → c=d

def flips (a : Row) (k : Nat) (ask : List Int → Int → Prop) (r : Int) :=
  r=4 ∨ ∃ v c, ask v c ∧ c%2=0 ∧ col k (a.value v)=r ∧ page k (a.value v)%2≠c/2

namespace Goals
variable {a : Row} {ask : List Int → Int → Prop} (G : Goals a k ask)
include G

theorem reserved (hv : ask v x) (ht : 1≤t) (hu : t≤4) : col k (a.value v)≠t := by
  have hm := G.small _ _ hv
  intro he
  have h' := (col_eq k (a.value v) t).mp (he.trans (col_tiny _ ht hu).symm)
  rw [←G.len _ _ hv] at h'
  exact a.avoid_reserved (by omega) (G.nonzero _ _ hv) t (by omega) hu h'

theorem even (h : flips a k ask x) : x%2=0 := by
  rcases h with rfl|⟨v,c,hv,hc,rfl,_⟩
  · decide
  · rw [col_parity,a.parity_value,G.sign _ _ hv,hc]

theorem two : ¬flips a k ask 2 := by
  rintro (h|⟨v,c,hv,_,hc,_⟩)
  · omega
  · exact G.reserved hv (by decide) (by decide) hc

theorem flip (hv : ask v x) (hx : x%2=0) :
    flips a k ask (col k (a.value v)) ↔ page k (a.value v)%2≠x/2 := by
  constructor
  · rintro (h|⟨w,d,hw,_,he,hd⟩)
    · exact (G.reserved hv (by decide) (by decide) h).elim
    · have hc := (col_eq _ _ _).mp he
      rw [←G.len _ _ hw] at hc
      have ha := (a.small_columns (G.small _ _ hw) (G.small _ _ hv)
        ((G.len _ _ hw).trans (G.len _ _ hv).symm)).mp hc
      subst w
      rw [G.consistent v d x hw hv] at hd;exact hd
  · exact fun h => Or.inr ⟨v,x,hv,hx,rfl,h⟩

theorem solve (hv : ask v x) : bg k (flips a k ask) (a.value v)=x := by
  have hc := G.range _ _ hv
  unfold bg
  rw [a.parity_value,G.sign _ _ hv]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
  · have h₁ := G.flip hv h
    split
    · rename_i hp;have := h₁.mp hp;omega
    · rename_i hp;have := mt h₁.mpr hp;omega
  · have hi : ¬flips a k ask (col k (a.value v)) := fun hh => by
      have he := G.even hh
      rw [col_parity,a.parity_value,G.sign _ _ hv] at he
      omega
    have h₀ := G.small _ _ hv
    have hl := a.aligned (by omega : mass v≤62) (G.nonzero _ _ hv) (x/2) (G.phase _ _ hv h)
    rw [G.len _ _ hv] at hl
    rw [ite_eq_right hi];omega

theorem exists_bg : ∃ J : Int → Prop,
    J 4 ∧ ¬J 2 ∧ (∀x,J x → x%2=0) ∧
      ∀v x, ask v x → bg k J (a.value v)=x :=
  ⟨flips a k ask,.inl rfl,G.two,fun _ hx => G.even hx,fun _ _ h => G.solve h⟩
end Goals

theorem translate (k : Nat) (J : Int → Prop) (x i : Int) :
    bg k J (x+i*R k) = if i%2=0 then bg k J x else
      2+2*(x%2)-bg k J x := by
  have he : col k (x+i*R k)=col k x := (col_eq _ _ _).mpr (Int.add_mul_emod_self_right _ _ _)
  have hp : page k (x+i*R k)=page k x+i := by
    unfold page
    rw [show x+i*R k-1=x-1+i*R k by omega,Int.add_mul_ediv_right _ _ (Int.ne_of_gt (pos k).2.2.1)]
  have hr : (x+i*R k)%2=x%2 := by rw [←col_parity k,he,col_parity]
  unfold bg
  rw [he,hp,hr]
  split <;> split <;> omega

theorem periodic (k : Nat) (J : Int → Prop) (x i : Int) : bg k J (x+i*C k)=bg k J x := by
  rw [(formula k).2,←Int.mul_assoc,translate]
  simp only [Int.mul_comm (2:Int) _,←Int.mul_assoc]
  rw [ite_eq_left (by omega)]


end Moving.Addr
