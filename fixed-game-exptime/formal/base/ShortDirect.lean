import ShortFlow
import MovingPaint

/-! The full direct-move exclusion. The source and target are recovered from
the actual difference, not taken as part of an interpretation of a wire. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Octal.Binary.Short.Board.Timing.Numerical
open StopOctal

variable {w : Nat}

namespace Direct

/-- Offsets are signed: the master reads a future twin in the earlier column,
and the other Y twins read the current master T pulse. -/
inductive Link (w : Nat) : Site w → Site w → Int → Prop
  | take (s t : Port w) (hs : ordinary w s=true) (ht : t≠.key .master) :
      Link w (lane w .U s) (lane w .X t) 0
  | fire (s t : Port w) (u : Nat) (hs : isPrimary w s=true) (ht : t≠.key .master) :
      Link w (lane w .T s) (lane w .Y t) (base w u)
  | add (s : Port w) (j : A w) (t : Port w) (hs : isPrimary w s=true) (ht : t≠.key .master) :
      Link w (joinSite w s j) (lane w .Y t) (origin w*(layout w).C)
  | master :
      Link w (lane w .U (.key .master)) (lane w .X (.key .master)) (-(layout w).C+2*(layout w).R)
  | twin (t : Port w) (ht : t≠.key .master) :
      Link w (lane w .T (.key .master)) (lane w .Y t) (-2*(layout w).R)

theorem installed_link {k : Int} (h : Installed w k) :
    ∃ x y δ, Link w x y δ ∧ k=addr w y+δ-addr w x := by
  cases h with
  | take s t hs ht _ => exact ⟨_,_,_,.take s t hs ht,by simp [takeWire]⟩
  | fire s t u hs ht _ lo _ =>
    exact ⟨_,_,_,.fire s t u.toNat hs ht,by rw [base,Int.toNat_of_nonneg lo];rfl⟩
  | add s j t hs ht => exact ⟨_,_,_,.add s j t hs ht,rfl⟩
  | master => exact ⟨_,_,_,.master,by unfold masterWire takeWire;omega⟩
  | twin t ht => exact ⟨_,_,_,.twin t ht,by unfold twinWire;rw [Int.neg_mul];omega⟩

theorem active_link {W : Wires w} {k : Int} (h : W.active k) :
    ∃ x y δ, Link w x y δ ∧ k=addr w y+δ-addr w x := by
  rcases h with h|⟨_,rfl⟩
  · exact installed_link (W.ok _ h)
  · exact ⟨_,_,_,.fire (.key .master) W.clock.target W.clock.delay rfl W.clock.proper,
        W.clock.distance⟩

theorem Link.data {x y : Site w} {δ : Int} (u : Link w x y δ) :
    legal x ∧ legal y ∧ wire x.tag y.tag=true ∧ ∃ j:Int, δ=j*(layout w).R := by
  cases u with
  | take s t hs ht => exact ⟨lane_legal ..,lane_legal ..,take_valid w s t hs ht,0,by simp⟩
  | fire s t u hs ht => exact ⟨lane_legal ..,lane_legal ..,fire_valid w s t hs ht,period_offset w u⟩
  | add s j t _ ht => exact ⟨join_legal ..,lane_legal ..,add_valid w s j t ht,period_offset w _⟩
  | master =>
    exact ⟨lane_legal ..,lane_legal ..,rfl,-(periodIndex w+1)+2,
      by rw [Int.add_mul,Int.neg_mul,←span]⟩
  | twin t ht => exact ⟨lane_legal ..,lane_legal ..,fire_valid w _ t rfl ht,-2,rfl⟩

theorem link_of_difference {W : Wires w} {x y : Site w} {i j k : Int}
    (hx : legal x) (hy : legal y)
    (a : Occurs (layout w).R (layout w).C x.tag i)
    (b : Occurs (layout w).R (layout w).C y.tag j)
    (hk : W.active k) (e : k=addr w y+j-(addr w x+i)) :
    Link w x y (j-i) := by
  obtain ⟨s,t,δ,r,g⟩ := active_link hk
  obtain ⟨hs,ht,v,l,hl⟩ := r.data
  obtain ⟨p,hp,_⟩ := a.rail (even_stride w)
  obtain ⟨q,hq,_⟩ := b.rail (even_stride w)
  have h := exact_wire w s t x y hs ht hx hy v (same_col w (k:=l) (j:=q-p)
    (by rw [Int.sub_mul];omega))
  rcases h with ⟨rfl,rfl⟩
  rwa [show j-i=δ by omega]

private theorem master_offset {i j : Int}
    (a : Pair (layout w).R (layout w).C i) (b : Pair (layout w).R (layout w).C j)
    (e : j-i= -(layout w).C+2*(layout w).R) :
    ∃ n : Nat,j=base w n := by
  rcases pair_eq.mp b with h|⟨n,_,h⟩
  · exact h
  exfalso
  have o := width w
  have := (frame w).size
  have := (frame w).wide
  have elim (l k : Int) (lo : 0<k) (hi : k<(layout w).C) (g : k=l*(layout w).C) : False := by
    have d : k%(layout w).C=0 := by rw [g,Int.mul_emod_left]
    rw [Int.emod_eq_of_lt (by omega) hi] at d
    omega
  rcases pair_eq.mp a with ⟨m,rfl⟩|⟨m,_,rfl⟩
  · apply elim ((n:Int)-m+1) (4*(layout w).R) (by omega) (by omega)
    rw [Int.add_mul,Int.sub_mul,Int.one_mul]
    unfold twin base at *
    omega
  · apply elim ((n:Int)-m+1) (2*(layout w).R) (by omega) (by omega)
    rw [Int.add_mul,Int.sub_mul,Int.one_mul]
    unfold twin base at *
    omega


variable {W : Wires w} {S : Signals w}

theorem Link.carries {x y : Site w} {i j δ : Int} {z v : Nat} (u : Link w x y δ)
    (F : Flow W S) (a : paintValue S x i=some z) (b : paintValue S y j=some v)
    (hk : W.active (addr w y+δ-addr w x)) (e : j-i=δ) : z=8 ∧ v=11 := by
  cases u with
  | take s t hs ht =>
    obtain ⟨n,rfl,on,rfl⟩ := (u_input S s hs).mp a
    have hw : W.active (takeWire w s t) := by rw [Int.add_zero] at hk;exact hk
    have p := (F.x t n ht).mpr ⟨s,hs,hw,on⟩
    rw [show j=base w n by omega,x_main,p] at b
    simp only [Bool.or_true,voltage,↓reduceIte,Option.some.injEq] at b
    exact ⟨rfl,b.symm⟩
  | fire s t u hs ht =>
    obtain ⟨n,rfl,on,rfl⟩ := (t_input S s hs).mp a
    have p := (F.y t (n+u) ht).mpr (.inl ⟨s,u,n,hs,hk,rfl,on⟩)
    have g : j=base w (n+u) := by rw [base_add];unfold base at *;omega
    rw [g,y_main,p,(no_master w t).mpr ht] at b
    exact ⟨rfl,(Option.some.inj b).symm⟩
  | add s l t hs ht =>
    obtain ⟨n,rfl,on,rfl⟩ := (b_input S s l).mp a
    have p := (F.y t (n+(origin w).toNat) ht).mpr (.inr ⟨s,l,n,hs,hk,rfl,on⟩)
    have g : j=base w (n+(origin w).toNat) := by
      rw [base_add,Int.toNat_of_nonneg (by have := origin_size w;omega)]
      omega
    rw [g,y_main,p,(no_master w t).mpr ht] at b
    exact ⟨rfl,(Option.some.inj b).symm⟩
  | master =>
    obtain ⟨h,rfl⟩ := (u_master S).mp a
    have py := paintValue_occ _ b
    rw [lane_tag,Occurs] at py
    obtain ⟨n,rfl⟩ := master_offset h py e
    rw [x_main] at b
    exact ⟨rfl,(Option.some.inj b).symm⟩
  | twin t ht =>
    obtain ⟨n,rfl,_,rfl⟩ := (t_input S (.key .master) rfl).mp a
    have g : j=Direct.twin w n := by unfold Direct.twin;rw [Int.neg_mul] at e;omega
    have pos : 0<n := by
      have py := paintValue_occ _ b
      rw [lane_tag,Occurs] at py
      have h := (frame w).scale
      have r := width w
      apply Nat.lt_of_not_ge
      intro hn
      have ng : j= -(2*(layout w).R) := by
        rw [g,Direct.twin,show n=0 by omega,base]
        simp
      rcases py with ⟨l,hl,el⟩|⟨l,hl,el⟩
      · have := Int.mul_nonneg hl (Int.le_of_lt h.2.1)
        omega
      · have := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt h.2.1)
        rw [Int.one_mul] at this
        omega
    rw [g,y_twin S t n pos,(no_master w t).mpr ht] at b
    exact ⟨rfl,(Option.some.inj b).symm⟩

end Direct

namespace Flow
open Direct
variable {W : Wires w} {S : Signals w} (F : Flow W S)

include F in
theorem long_forced (P : Paint w) (eq : P.value=paintValue S)
    {k n : Nat} (active : W.active k) (p : k<n)
    (hn : 4≤P.label n) (hx : 4≤P.label (n-k)) :
    P.label (n-k)=8 ∧ P.label n=11 := by
  obtain ⟨x,hx,vx⟩ := P.label_high hx
  obtain ⟨y,hy,vy⟩ := P.label_high hn
  have g := link_of_difference hx hy (P.occurrence _ _ _ vx) (P.occurrence _ _ _ vy)
    active (by omega)
  rw [eq] at vx vy
  exact g.carries F vx vy (by rwa [show addr w y+((n:Int)-addr w y-((↑(n-k):Int)-addr w x))-addr w x=(k:Int) by omega]) rfl

include F in
theorem odd_wire (s : Bool) (P : Paint w) (eq : P.value=paintValue S)
    (n k : Nat) (hn : 4≤P.label n) (h : allow (W.rules s) 1 k)
    (p : k<n) (e : k%2=1) : P.label n≠P.label (n-k) := by
  intro same
  rcases (W.unary_iff s k).mp h with ⟨_,hk,_⟩|a|a|a
  · have := P.short_odd_no_high (by omega) e p hn
    omega
  · have := (layout w).r_even
    omega
  · have u : (periodIndex w*(layout w).R)%2=0 := by
      rw [Int.mul_emod,(layout w).r_even];simp
    omega
  · have := F.long_forced P eq a p hn (by omega)
    omega

private theorem serve {S : Signals w} (W : Wires w) (s : Bool)
    (P : Paint w) (eq : P.value=paintValue S) {n : Nat}
    {x : Site w} {k d : Int} (hx : legal x) (v : paintValue S x k=some 8)
    (a : W.active d) (e : d=(n:Int)-(addr w x+k)) :
    Moving.Bands.Cheap (W.rules s) P.label n 8 := by
  have ht := (timed w _ hx).site (frame w) (paintValue_occ _ v)
  have hi := (frame w).scale
  have hd := (W.bounds a).1
  have := width w
  have he : (d.toNat:Int)=d := by omega
  refine .inr (.inl ⟨d.toNat,(W.unary_iff s _).mpr (.inr (.inr (.inr (he.symm ▸ a)))),
    by omega,Eq.symm (P.marked ⟨x,hx,?_⟩)⟩)
  rw [eq,show ((n-d.toNat:Nat):Int)-addr w x=k by omega]
  exact v

include F in
theorem x_eight (s : Bool) (P : Paint w) (eq : P.value=paintValue S)
    (t : Port w) (n : Nat)
    (e : paintValue S (lane w .X t) ((n:Int)-addr w (lane w .X t))=some 11) :
    Moving.Bands.Cheap (W.rules s) P.label n 8 := by
  have h := paintValue_occ _ e
  rw [lane_tag,Occurs,pair_eq] at h
  rcases h with ⟨m,hm⟩|⟨m,pos,hm⟩
  · rw [hm,x_main] at e
    by_cases ht : t=.key .master
    · subst t
      apply serve W s P eq (lane_legal w .U (.key .master))
        ((u_master S).mpr ⟨pair_eq.mpr (.inr ⟨m+1,by omega,rfl⟩),rfl⟩) F.master
      rw [masterWire,takeWire,Direct.twin,base_add,Int.natCast_one,Int.one_mul]
      omega
    · rw [(no_master w t).mpr ht,Bool.false_or] at e
      have b : S.bit (lane w .X t) m=true := by
        cases q : S.bit (lane w .X t) m <;> simp [voltage,q] at e ⊢
      obtain ⟨u,hu,a,on⟩ := (F.x t m ht).mp b
      apply serve W s P eq (lane_legal w .U u) ((u_main S u m 8).mpr ⟨.inr on,rfl⟩) a
      unfold takeWire
      omega
  · rw [hm,x_twin S t m pos] at e
    contradiction

include F in
theorem y_eight (s : Bool) (P : Paint w) (eq : P.value=paintValue S)
    (t : Port w) (n : Nat)
    (e : paintValue S (lane w .Y t) ((n:Int)-addr w (lane w .Y t))=some 11) :
    Moving.Bands.Cheap (W.rules s) P.label n 8 := by
  have h := paintValue_occ _ e
  rw [lane_tag,Occurs,pair_eq] at h
  rcases h with ⟨m,hm⟩|⟨m,pos,hm⟩
  · rw [hm,y_main] at e
    have ht : t≠.key .master := by
      rintro rfl
      simp [mode,Octal.Binary.Short.Board.master,voltage] at e
    rw [(no_master w t).mpr ht] at e
    have b : S.bit (lane w .Y t) m=false := by
      cases q : S.bit (lane w .Y t) m <;> simp [voltage,q] at e ⊢
    rcases (F.y t m ht).mp b with ⟨u,l,i,hu,a,hg,on⟩|⟨u,j,i,_,a,hg,on⟩
    · apply serve W s P eq (lane_legal w .T u) ((t_input S u hu).mpr ⟨i,rfl,on,rfl⟩) a
      rw [←hg,base_add] at hm
      unfold fireWire
      omega
    · apply serve W s P eq (join_legal w u j) ((b_input S u j).mpr ⟨i,rfl,on,rfl⟩) a
      rw [←hg,base_add,Int.toNat_of_nonneg (by have := origin_size w;omega)] at hm
      change addr w (lane w .Y t)+origin w*(layout w).C-addr w (joinSite w u j)=_
      omega
  · rw [hm,y_twin S t m pos] at e
    have ht : t≠.key .master := by
      rintro rfl
      simp [mode,Octal.Binary.Short.Board.master,voltage] at e
    apply serve W s P eq (lane_legal w .T (.key .master))
      ((t_input S _ rfl).mpr ⟨m,rfl,.inl rfl,rfl⟩) (F.twin t ht)
    unfold twinWire
    unfold Direct.twin at hm
    omega

include F in
theorem xy_eight (s : Bool) (P : Paint w) (eq : P.value=paintValue S)
    (a : Site w) (n : Nat) (ha : legal a) (h : ∃ r, a.tag=.lane .X r ∨ a.tag=.lane .Y r)
    (v : paintValue S a ((n:Int)-addr w a)=some 11) :
    Moving.Bands.Cheap (W.rules s) P.label n 8 := by
  obtain ⟨_,h|h⟩ := h
  · obtain ⟨t,rfl⟩ := lane_of_tag ha h
    exact F.x_eight s P eq t n v
  · obtain ⟨t,rfl⟩ := lane_of_tag ha h
    exact F.y_eight s P eq t n v

end Flow

end FixedOctal.Board

