import MovingStrokeClash

namespace Moving.AddressBook
open StopOctal WordCode Moving.Addr Moving.Early Moving.Uniform Moving.Catalogue
variable {n z x j : Nat} {I : Ink} {G : Int → Prop} {F : Rules}

theorem whole_mark (hn : 15≤n) (hz : 2*radix n<z)
    (q : whole n (fun t => G t) (pad n) z) : marked n (z%radix n) := by
  rcases q with ⟨_,u,_⟩|⟨i,_,rfl,_⟩|⟨a,i,p,h⟩
  · omega
  · refine ⟨.Q,trivial,?_⟩
    have hc : loc n .Q=crown n := by rw [loc,←crown_eq];simp
    rw [hc,crown_mod,Nat.add_mul_mod_self_right]
  · have v := (peg_ok p).1
    refine ⟨a,v,?_⟩
    rw [←loc_ok hn v,←radix_eq,←Int.natCast_mul,←Int.natCast_add] at h
    rw [show z=loc n a+i*radix n by omega,Nat.add_mul_mod_self_right]

theorem bg_previous (n : Nat) (G : Int → Prop) (x j : Nat)
    (h : j*radix n<x) (ho : j%2=1) :
    bg (ell n) G (↑(x-j*radix n):Int)=2+2*((x:Int)%2)-bg (ell n) G x := by
  have hi : (↑(x-j*radix n):Int)=(x:Int)+(-(j:Int))*R (ell n) := by
    rw [Int.natCast_sub (by omega),Int.natCast_mul,radix_eq,Int.neg_mul];omega
  rw [hi,translate,ite_eq_right (by omega)]

theorem before_free (G : Int → Prop) (I : Ink) (free : ¬marked n (x%radix n))
    (h : j*radix n<x) (ho : j%2=1) :
    (render n G I (x-j*radix n):Int)=2+2*((x:Int)%2)-bg (ell n) G x := by
  have hm : (x-j*radix n)%radix n=x%radix n := by
    calc
      _ = (x-j*radix n+j*radix n)%radix n := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  rw [render_ordinary n G I _ (by omega) (by rw [hm];exact free),bg_previous _ _ _ _ h ho]

theorem free_window (hn : 15≤n) (ho : n%2=1) (ha : Awake I)
    (hw : ∀t,allow F 0 t → whole n (fun k => Demand.J n k) (pad n) t)
    (hz : 2*radix n<z) (free : ¬marked n (z%radix n)) :
    Bands.Window F (render n (Demand.J n) I) (radix n) (depth n*radix n) (move n+I.s*span n) z := by
  have h₀ := render_ordinary n (Demand.J n) I z (by omega) free
  have h₁ := before_free (Demand.J n) I free (j:=1) (by omega) rfl
  rw [Nat.one_mul] at h₁
  have l : render n (Demand.J n) I z<4 ∧ render n (Demand.J n) I z%2=z%2 := by
    unfold bg at h₀;split at h₀ <;> omega
  refine .plain ⟨by omega,by omega,by omega,by omega,by omega⟩ ?_ ?_
  · intro hb
    have := before_free (Demand.J n) I free hb (odd n)
    omega
  · rintro (⟨m,_⟩|⟨x,y,_,_,_,eq,a,b,hk,h⟩)
    · exact free (whole_mark hn hz (hw _ m))
    obtain ⟨_,_,_,p⟩ := high_spot hn ho ha a
    obtain ⟨_,_,_,q⟩ := high_spot hn ho ha b
    have par := h ▸ l.2
    have g := p.sum_exclusion hn ho q eq free hk par
    unfold Demand.color at g
    rw [←h,←h₀] at g
    exact Bands.no_flip (render n (Demand.J n) I z) (by omega)

end Moving.AddressBook
