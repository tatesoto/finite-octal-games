import XReadout
import XTable

/-! Integer form of the interval bound: at most 2^(q+1) observations
in any interval of at most Q^q integers. No real logarithms are used. -/
namespace FixedOctal.Block
open Bits

def rank (x : Word) := value (true::x)-1

theorem rank_inj {x y : Word} (e : rank x=rank y) : x=y := by
  have p : 0<value (true::x) := by
    rw [value,Bool.toNat_true,Nat.one_mul]
    have := Nat.pow_pos (n:=x.length) (by decide : 0<2);omega
  have q : 0<value (true::y) := by
    rw [value,Bool.toNat_true,Nat.one_mul]
    have := Nat.pow_pos (n:=y.length) (by decide : 0<2);omega
  unfold rank at e
  have t := congrArg canonical (show value (true::x)=value (true::y) by omega)
  simpa only [canonical_cons,List.cons.injEq,true_and] using t

theorem rank_bound {x : Word} {q : Nat} (h : x.length<q) : rank x<2^q := by
  unfold rank
  have e := value_lt (true::x)
  simp only [List.length_cons] at e
  have d := Nat.pow_le_pow_right (show 0<2 by decide) (show x.length+1≤q by omega)
  omega

theorem suffix_div (s t : Word) : value (s++t)/2^t.length=value s := by
  rw [value_append,Nat.add_comm,Nat.add_mul_div_right _ _ (by exact Nat.two_pow_pos _),
    Nat.div_eq_of_lt (value_lt t),Nat.zero_add]

theorem Q_pos (c : Nat) : 0<Q c := Nat.two_pow_pos _
theorem Q_pow (c q : Nat) : Q c^q=2^(width c*q) := by
  rw [Nat.pow_mul,block_width]

def lead (c J : Nat) (x : Word) := canonical (21*J)++x.flatMap (block c J)

theorem lead_valid {c J : Nat} (h : 0<J) (x : Word) : Valid (lead c J x) := by
  unfold lead
  rw [canonical_positive (by omega : 0<21*J)]
  exact valid_cons _

theorem lead_pos {c J : Nat} (h : 0<J) (x : Word) : 0<value (lead c J x) := by
  rw [lead,value_append,canonical_value]
  have u := Nat.mul_pos (show 0<21*J by omega) (Nat.two_pow_pos ((x.flatMap (block c J)).length))
  omega

theorem lead_inj {c J : Nat} (h : 0<c) (u : 0<J) (b : 65*J<Q c) {x y : Word}
    (e : value (lead c J x)=value (lead c J y)) : x=y := by
  have p := congrArg canonical e
  rw [←lead_valid u x,←lead_valid u y] at p
  exact blocks_inj h u b (List.append_inj_right p rfl)

theorem quotient1 {c J Z : Nat} (x : Word) :
    value (encode c Z J x)/Q c=value (lead c J x++padded (width c) J) := by
  simpa only [encode,lead,padded_length,block_width] using
    suffix_div (lead c J x++padded (width c) J) (padded (width c) Z)

theorem quotient1_inj {c J Z : Nat} (h : 0<c) (p : 0<J) (b : 65*J<Q c) {x y : Word}
    (e : value (encode c Z J x)/Q c=value (encode c Z J y)/Q c) : x=y := by
  rw [quotient1,quotient1,value_append,value_append,padded_length] at e
  have u := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (width c))
    (show value (lead c J x)*2^width c=value (lead c J y)*2^width c by omega)
  exact lead_inj h p b u

theorem quotient_long {c J Z q : Nat} (hq : 2≤q) (s t : Word)
    (ht : t.length=q-2) :
    value (encode c Z J (s++t))/Q c^q=value (lead c J s) := by
  let u := t.flatMap (block c J)++padded (width c) J++padded (width c) Z
  have l : u.length=width c*q := by
    simp only [u,List.length_append,blocks_length,padded_length,ht]
    rw [show q=q-2+2 by omega,Nat.mul_add,Nat.mul_succ,Nat.mul_one]
    rw [show q-2+2-2=q-2 by omega]
    omega
  have e : encode c Z J (s++t)=lead c J s++u := by
    simp [encode,lead,u,List.append_assoc]
  rw [e,Q_pow,←l,suffix_div]

theorem quotient_short {c J Z q : Nat} (hc : 0<c) (hb : 65*J<Q c)
    (x : Word) (h : x.length+2<q) :
    value (encode c Z J x)/Q c^q=0 := by
  have v := Table.canonical_size (show 0<width c by unfold width;omega)
    (show 21*J<2^width c by rw [block_width];omega)
  have l := length_encode c Z J x
  have k : (encode c Z J x).length≤width c*q := by
    have r := Nat.mul_le_mul_left (width c) (show x.length+2+1≤q by omega)
    rw [Nat.mul_succ] at r
    omega
  have pos := Nat.pow_le_pow_right (show 0<2 by decide) k
  rw [Q_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (value_lt _) pos)

def key (q : Nat) (x : Word) :=
  if q<2 then 0 else
  if x.length+2<q then rank x else value (x.drop (x.length-(q-2)))

theorem key_bound (q : Nat) (x : Word) : key q x<2^q := by
  unfold key
  split
  · exact Nat.two_pow_pos _
  split
  · exact rank_bound (by omega)
  · refine Nat.lt_of_lt_of_le (value_lt _) (Nat.pow_le_pow_right (by decide : 0<2) ?_)
    simp only [List.length_drop];omega

theorem key_inj_fiber {c J Z q : Nat} (hc : 0<c) (p : 0<J) (b : 65*J<Q c) (_z : Z<Q c)
    {x y : Word} (he : value (encode c Z J x)/Q c^q=value (encode c Z J y)/Q c^q)
    (hk : key q x=key q y) : x=y := by
  by_cases q₀ : q=0
  · subst q
    simp only [Nat.pow_zero,Nat.div_one] at he
    apply encode_inj hc p b
    have t := congrArg canonical he
    rw [←canonical_encode p x,←canonical_encode p y] at t
    exact t
  by_cases q₁ : q=1
  · subst q
    rw [Nat.pow_one] at he
    exact quotient1_inj hc p b he
  have q₂ : 2≤q := by omega
  have hx := List.take_append_drop (x.length-(q-2)) x
  have hy := List.take_append_drop (y.length-(q-2)) y
  have gx (hx' : q≤x.length+2) : value (encode c Z J x)/Q c^q =
      value (lead c J (x.take (x.length-(q-2)))) := by
    conv => lhs;rw [← hx]
    exact quotient_long q₂ _ _ (by simp only [List.length_drop];omega)
  have gy (hy' : q≤y.length+2) : value (encode c Z J y)/Q c^q =
      value (lead c J (y.take (y.length-(q-2)))) := by
    conv => lhs;rw [←hy]
    exact quotient_long q₂ _ _ (by simp only [List.length_drop];omega)
  unfold key at hk
  rw [ite_eq_right (by omega : ¬q<2),ite_eq_right (by omega : ¬q<2)] at hk
  by_cases xx : x.length+2<q
  · by_cases yy : y.length+2<q
    · rw [ite_eq_left xx,ite_eq_left yy] at hk;exact rank_inj hk
    · rw [quotient_short hc b x xx,gy (by omega)] at he
      have h := lead_pos (c:=c) p (y.take (y.length-(q-2)))
      omega
  by_cases yy : y.length+2<q
  · rw [gx (by omega),quotient_short hc b y yy] at he
    have h := lead_pos (c:=c) p (x.take (x.length-(q-2)))
    omega
  rw [gx (by omega),gy (by omega)] at he
  have xx' := lead_inj hc p b he
  rw [ite_eq_right xx,ite_eq_right yy] at hk
  have l₁ : (x.drop (x.length-(q-2))).length=q-2 := by simp only [List.length_drop];omega
  have l₂ : (y.drop (y.length-(q-2))).length=q-2 := by simp only [List.length_drop];omega
  have xx₂ := same_length (l₁.trans l₂.symm) hk
  apply Eq.trans hx.symm
  rw [xx',xx₂,hy]


theorem quotient_pair {a X N v : Nat} (p : 0<v) (h : N≤v)
    (l : a≤X) (r : X<a+N) : X/v=a/v ∨ X/v=a/v+1 := by
  have e := Nat.div_le_div_right (c:=v) l
  have d := Nat.div_add_mod a v
  have m := Nat.mod_lt a p
  have t : X<(a/v+2)*v := by
    rw [Nat.add_mul,Nat.mul_comm (a/v)]
    omega
  have u := (Nat.div_lt_iff_lt_mul p).mpr t
  omega

theorem window_count {c J Z q a N : Nat} (hc : 0<c) (p : 0<J) (b : 65*J<Q c) (z : Z<Q c)
    (hN : N≤Q c^q) (xs : List Word) (hn : xs.Nodup)
    (h : ∀ x∈xs, a≤value (encode c Z J x) ∧ value (encode c Z J x)<a+N) :
    xs.length≤2^(q+1) := by
  let V := Q c^q
  let m := 2^q
  let quotient (x : Word) := value (encode c Z J x)/V
  let ix (x : Word) := (quotient x-a/V)*m + key q x
  have pos : 0<V := Nat.pow_pos (Q_pos _)
  have kk (x : Word) : key q x<m := key_bound q x
  have opt (x : Word) (hx : x∈xs) : quotient x=a/V ∨ quotient x=a/V+1 :=
    quotient_pair pos hN (h x hx).1 (h x hx).2
  have range (x : Word) (hx : x∈xs) : ix x<2^(q+1) := by
    have b := kk x
    rcases opt x hx with e|e
    all_goals unfold ix;rw [e,Nat.pow_succ]
    · simp only [Nat.sub_self,Nat.zero_mul,Nat.zero_add]
      unfold m at b
      omega
    · rw [show a/V+1-a/V=1 by omega,Nat.one_mul]
      unfold m at *
      omega
  have inj {x y : Word} (hx : x∈xs) (hy : y∈xs) (e : ix x=ix y) : x=y := by
    have l := kk x
    have r := kk y
    have t : quotient x=quotient y ∧ key q x=key q y := by
      change (quotient x-a/V)*m+key q x=(quotient y-a/V)*m+key q y at e
      have ox := opt x hx
      have oy := opt y hy
      have dx : quotient x-a/V=0 ∨ quotient x-a/V=1 := by omega
      have dy : quotient y-a/V=0 ∨ quotient y-a/V=1 := by omega
      rcases dx with ax|ax <;> rcases dy with ay|ay <;> rw [ax,ay] at e <;> simp at e <;> omega
    exact key_inj_fiber hc p b z t.1 t.2
  have pn : (xs.map ix).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_mem.mpr
    exact hn.imp (fun ne hx hy eq => ne (inj hx hy eq))
  have sub : xs.map ix ⊆ List.range (2^(q+1)) := by
    intro s th
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp th
    exact List.mem_range.mpr (range x hx)
  simpa only [List.length_map,List.length_range] using pn.length_le_of_subset sub

end FixedOctal.Block


