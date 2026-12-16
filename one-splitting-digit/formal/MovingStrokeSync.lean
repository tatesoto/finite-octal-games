import MovingStrokeWires

namespace Moving.AddressBook
open Moving.Addr Moving.Catalogue Moving.Early
variable {n i j a b x y v w k δ τ : Nat} {z t : Mark} {I : Ink}

theorem match_pages {l u : Nat} (h : l<span n) (g : u<span n)
    (e : i*span n+l=a*span n+u) : i=a ∧ l=u := by
  have op (r s : Nat) (h : r<s) : r*span n+span n≤s*span n := by
    rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ h
  rcases Nat.lt_trichotomy i a with o|o|o
  · have := op _ _ o;omega
  · subst a;omega
  · have := op _ _ o;omega

theorem HighSpot.sync (hn : 15≤n) (p : HighSpot n I x v z i j)
    (q : HighSpot n I y w t a b) (e : x=y+k) (zn : z≠.N) (tn : t≠.N)
    (hd : δ≤2) (hk : (k:Int)=z.addr n-t.addr n+(τ:Int)*C (ell n)-(δ:Int)*R (ell n)) :
    i=a+τ ∧ j=b+δ := by
  have hp := p.coord
  have hq := q.coord
  rw [←loc_ok hn p.valid,←loc_ok hn q.valid,←span_eq,←radix_eq,
    ←Int.natCast_mul,←Int.natCast_mul] at hk
  have hi := p.normal zn;have hl := q.normal tn
  have c := size n;have d := wide n
  have u := Nat.mul_le_mul_right (radix n) (show b+δ≤4 by omega)
  have l := Stone.bounded_offset n j (by omega)
  have g := match_pages (n:=n) (i:=i) (a:=a+τ) (l:=(b+δ)*radix n) (u:=j*radix n)
    (by omega) l (by rw [Nat.add_mul,Nat.add_mul];omega)
  exact ⟨g.1,Nat.mul_right_cancel (by omega : 0<radix n) g.2.symm⟩

theorem HighSpot.x_wire {c : Nat} (p : HighSpot n I x v (.X c) i 0) (u : c≠1)
    (e : I.bit c (i+18*I.s)) : v=11 := by
  obtain ⟨l,hl,h⟩ := p.data (by simp) (by simp)
  change v=I.pairInk (.X c) 2 8 i 0 l at h
  rw [Ink.pairInk,ite_eq_left rfl] at h
  have hv := p.high
  split at h
  · change v=dropInk (c≠1 ∧ I.bit c (i+18*I.s)) 8 11 at h
    rw [dropInk.true_at ⟨u,e⟩] at h
    exact h
  · omega

theorem HighSpot.u_wire {c : Nat} (p : HighSpot n I x v (.U c) i j) :
    j=0 ∧ v=8 ∧ I.bit c (i+18*I.s) := by
  obtain ⟨l,hl,h⟩ := p.data (by simp) (by simp)
  have hv := p.high
  change v=(if j=0 then dropInk (I.bit c (i+18*I.s)) l 8 else l) at h
  unfold dropInk at h;split at h
  · split at h
    · exact ⟨by assumption,h,by assumption⟩
    · omega
  · omega

theorem HighSpot.y_twin {c : Nat} (p : HighSpot n I x v (.Y c) i 2) :
    v=11 := by
  obtain ⟨l,hl,h⟩ := p.data (by simp) (by simp)
  have hv := p.high
  change v=I.pairInk (.Y c) 5 11 i 2 l at h
  rw [Ink.pairInk,ite_eq_right (by decide)] at h
  split at h
  · rw [ite_eq_right (by decide)] at h
    exact h
  · omega

theorem HighSpot.y_off {c : Nat} (p : HighSpot n I x v (.Y c) i 0)
    (e : ¬I.bit c (i+22*I.s)) : v=11 := by
  obtain ⟨l,hl,h⟩ := p.data (by simp) (by simp)
  have hv := p.high
  change v=I.pairInk (.Y c) 5 11 i 0 l at h
  rw [Ink.pairInk,ite_eq_left rfl] at h
  split at h
  · change v=dropInk (I.bit c (i+22*I.s)) 11 8 at h
    rw [dropInk.false_at e] at h
    exact h
  · omega

end Moving.AddressBook
