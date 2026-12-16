import GeomSignals

/-! The output mask is deliberately checked at all scalar positions,
including absent lanes. Only the first filler and the designated
report are visible. -/
namespace StopOctal.One17.Geo.Net.Run
open Atom Lane
variable {A B : Type} [DecidableEq A] [DecidableEq B] {c : Space A B}
  {P : Net c} {v : Nat} (r : P.Run v)
  {x : Lane A B} {i k : Nat}

omit [DecidableEq B] in
theorem filler (i : Nat) (hi : 1≤i) :
    r.W (c.posn (norm c.f) i) :=
  ⟨_,i,c.at_pos _ hi,r.fillers _ (.inl rfl) i hi,.inl rfl⟩

omit [DecidableEq B] in
theorem buried (ha : c.At x i k) (h : ¬P.Visible x) :
    (P.delays v).mask r.W k := by
  obtain ⟨j,hr,hj,_⟩ := Space.mask_address (c:=c) (x:=x) (fun e => h (.inl e))
  have hb := c.at_pos (norm c.f) ha.1
  have hc := hr.forward hb
  have hq : P.Mask j := ⟨x,h,hr⟩
  have ht : j-2∈P.base.B :=
    (P.laws.2.2 _).mpr (by rw [Nat.sub_add_cancel hj];exact hq)
  exact ⟨j-2,_,ht,by have := ha.2;have he := hc.2;rw [Nat.add_zero] at he;omega,r.filler i ha.1⟩

theorem clear (ha : c.At x i k) (h : P.Visible x) : ¬(P.delays v).mask r.W k := by
  rintro ⟨t,m,ht,he,y,j,hb,_,_⟩
  obtain ⟨z,hz,hr⟩ := (P.laws.2.2 t).mp ht
  have hh := hr.matching ha hb (by omega)
  exact hz (hh.1 ▸ h)

theorem report (k : Nat) : r.W k ↔ r.L k ∧ ¬(P.delays v).mask r.W k := by
  constructor
  · rintro ⟨x,i,ha,hx,h⟩
    exact ⟨⟨x,i,ha,hx⟩,r.clear ha h⟩
  · rintro ⟨⟨x,i,ha,hx⟩,h⟩
    exact ⟨x,i,ha,hx,Classical.byContradiction fun he => h (r.buried ha he)⟩

theorem separate (k : Nat) (h : (P.delays v).mask r.W k) :
    ¬(P.delays v).mask (fun j => r.L j ∧ ¬r.W j) k := by
  obtain ⟨t,m,ht,he,x,i,ha,_,hx⟩ := h
  rintro ⟨s,n,hs,hf,⟨y,j,hb,hy⟩,hn⟩
  obtain ⟨u,_,hu⟩ := (P.laws.2.2 t).mp ht
  obtain ⟨z,hz,hv⟩ := (P.laws.2.2 s).mp hs
  rcases Space.same_mask ha hb hu hv (by omega) with ⟨hxy,_⟩|⟨hxz,_⟩
  · exact hn ⟨y,j,hb,hy,hxy ▸ hx⟩
  · exact hz (hxz ▸ hx)

noncomputable def solution (hv : 1≤v) : (P.delays v).Solution where
  L := r.L
  W := r.W
  rooted := .tail _ P.root
  logic := r.logic hv
  report := r.report
  separated := r.separate

end StopOctal.One17.Geo.Net.Run
