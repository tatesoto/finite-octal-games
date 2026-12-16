import XIsolated

/-! The K/B convolution and return rails. The physical pair equation
recovers both variable source indices, including repeated arguments. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands Direct

variable {w : Nat} {S : Signals w}

namespace Convolution

theorem unpack {a : Site w} {b : Bool} {src : Option Bool}
    (ha : legal a) (e : a.tag=.sum b src) :
    ∃ s j,isPrimary w s=true ∧ a=sumSite w b s j := by
  obtain ⟨t,p,d⟩ := a
  change t=.sum b src at e
  subst t
  cases d with
  | none => simp [legal,aSlot] at ha
  | some d =>
    obtain ⟨j,c⟩ := d
    cases src with
    | none =>
      cases p with
      | none => simp [legal,pSlot] at ha
      | some p =>
        obtain ⟨i,f⟩ := p
        refine ⟨.prim i,j,rfl,?_⟩
        simp_all [legal,pSlot,aSlot,sumSite,fromPrim,mode]
    | some v =>
      cases v
      · refine ⟨.key .master,j,rfl,?_⟩
        cases p <;> simp_all [legal,pSlot,aSlot,sumSite,fromPrim,mode]
      · refine ⟨.key .final,j,rfl,?_⟩
        cases p <;> simp_all [legal,pSlot,aSlot,sumSite,fromPrim,mode]

theorem aux_input (S : Signals w) (j : A w) {k : Int} {z : Nat} :
    paintValue S (lane w .T (.aux j)) k=some z ↔
      ∃ n : Nat,k=base w n ∧ S.on (lane w .T (.aux j)) n=true ∧ z=11 := by
  rw [pv_iff,lane_tag,Occurs,main_eq]
  constructor
  · rintro ⟨⟨n,rfl⟩,v⟩
    refine ⟨n,rfl,?_⟩
    simpa [potential,lane_tag,bidx,mode,master,reserved,principal,show 11=z ↔ z=11 from eq_comm] using v
  · rintro ⟨n,rfl,h,rfl⟩
    exact ⟨⟨n,rfl⟩,by simp [potential,lane_tag,bidx,mode,master,reserved,principal,h]⟩

theorem k_input (S : Signals w) (t : Port w) (j : A w) {k : Int} {z : Nat} :
    paintValue S (sumSite w false t j) k=some z ↔
      ∃ n : Nat,k=base w n ∧ S.on (sumSite w false t j) n=true ∧ z=14 := by
  rw [pv_iff]
  change (Main (layout w).C k ∧ _) ↔ _
  rw [main_eq]
  constructor
  · rintro ⟨⟨n,rfl⟩,v⟩
    refine ⟨n,rfl,?_⟩
    simpa [potential,sumSite,bidx,show 14=z ↔ z=14 from eq_comm] using v
  · rintro ⟨n,rfl,h,rfl⟩
    refine ⟨⟨n,rfl⟩,?_⟩
    unfold sumSite at h
    simp [potential,sumSite,bidx,h]

theorem recover_k {a x y : Site w} {src : Option Bool}
    (hx : legal x) (hy : legal y)
    (h : a.tag=.sum false src) (p : x.tag=.lane .T (firstInput src))
    (q : y.tag=.lane .T .aux) (j : FormalJoin x y a) :
    ∃ s t, isPrimary w s=true ∧ x=lane w .T s ∧ y=lane w .T (.aux t) ∧
       a=sumSite w false s t := by
  obtain ⟨s,rfl⟩ := lane_of_tag hx p
  obtain ⟨u,rfl⟩ := lane_of_tag hy q
  rw [lane_tag] at p q
  have hs := (Shape.lane.inj p).2
  have hu := (Shape.lane.inj q).2
  obtain ⟨t,rfl⟩ : ∃ t,u=.aux t := by
    cases u <;> simp_all only [mode] <;> first | exact ⟨_,rfl⟩ | contradiction
  refine ⟨s,t,?_,rfl,rfl,?_⟩
  · rw [isPrimary,hs]
    rcases src with _|(_|_) <;> rfl
  · have g := (exact_target j).2
    rw [h] at g
    rw [g]
    unfold sumSite
    rw [hs]
    rcases src with _|(_|_) <;> cases s <;> first | rfl | cases hs

def right (w : Nat) : Site w := ⟨.ra,none,none⟩

theorem recover_b {a x y : Site w} {src : Option Bool}
    (hx : legal x) (hy : legal y)
    (h : a.tag=.sum true src) (p : x.tag=.sum false src)
    (q : y.tag=.ra) (j : FormalJoin x y a) :
    ∃ s t, isPrimary w s=true ∧ x=sumSite w false s t ∧ y=right w ∧
       a=joinSite w s t := by
  obtain ⟨s,t,hs,rfl⟩ := unpack hx p
  have ey : y=right w := by
    obtain ⟨d,r,v⟩ := y
    change d=.ra at q
    subst d
    cases r <;> cases v <;> simp_all [legal,pSlot,aSlot,right]
  subst y
  refine ⟨s,t,hs,rfl,rfl,?_⟩
  have g := (exact_target j).2
  rw [h] at g
  have eq := (Shape.sum.inj p).2
  rw [g,←eq]
  cases s <;> rfl

theorem send_k {s : Port w} {t : A w} {h l : Nat}
    (hs : isPrimary w s=true)
    (p : S.on (lane w .T s) h=true)
    (q : S.on (lane w .T (.aux t)) l=true) :
    Nonempty (Fires S (sumSite w false s t) (base w (h+l)) 3) := by
  rw [base_add]
  refine ⟨fire_of_pair (sum_legal ..) (lane_legal w .T s) (lane_legal w .T (.aux t))
    ?_ ?_ ?_ ((t_input S s hs).mpr ⟨h,rfl,.inr p,rfl⟩)
      ((aux_input S t).mpr ⟨l,rfl,q,rfl⟩) rfl⟩
  · cases s with
    | key k => cases k <;> first | rfl | cases hs
    | _ => first | rfl | cases hs
  · cases s <;> exact ⟨.inr rfl,rfl⟩
  · cases s <;> first | exact ⟨.inl rfl,rfl⟩ | cases hs

theorem send_b {s : Port w} {t : A w} {n : Nat}
    (p : S.on (sumSite w false s t) n=true) :
    Nonempty (Fires S (joinSite w s t) (base w n) 2) := by
  have q : paintValue S (right w) 0=some 12 := (pv_iff ..).mpr ⟨rfl,rfl⟩
  rw [← Int.add_zero (base w n)]
  refine ⟨fire_of_pair (join_legal ..) (sum_legal ..) (show legal (right w) from ⟨rfl,rfl⟩)
    rfl ?_ ?_ ((k_input S s t).mpr ⟨n,rfl,p,rfl⟩) q rfl⟩
  · cases s <;> exact ⟨.inr rfl,rfl⟩
  · exact ⟨.inr rfl,rfl⟩

theorem fresh_k {a : Site w} {src : Option Bool} (r : Run S)
    (ha : legal a) (h : a.tag=.sum false src) (i : Int) :
    FireAt S a i ↔ Active S a i := by
  constructor
  · rintro (v|fn)
    · rw [h] at v
      exact False.elim v
    obtain ⟨f⟩ := fn
    obtain ⟨g,x,y⟩ := f.ordered (show supportingShapes a.tag=
      some (.lane .T (firstInput src),.lane .T .aux) by rw [h];rfl)
    obtain ⟨s,t,hs,hx,hy,he⟩ := recover_k g.ha g.hb h x y (g.join ha)
    have p := g.ap
    have q := g.bp
    rw [hx] at p
    rw [hy] at q
    obtain ⟨u,eu,pu,_⟩ := (t_input S s hs).mp p
    obtain ⟨v,ev,pv,_⟩ := (aux_input S t).mp q
    have ht : S.on (lane w .T s) u=true := by
      rcases pu with rfl|on
      · exact r.master u
      · exact on
    have on := (r.k s t (u+v) hs).mpr ⟨u,v,rfl,ht,pv⟩
    rw [he]
    exact ⟨14,(k_input S s t).mpr ⟨u+v,by rw [g.time,eu,ev,base_add];rfl,on,rfl⟩⟩
  · obtain ⟨s,t,hs,rfl⟩ := unpack ha h
    rintro ⟨z,hz⟩
    obtain ⟨n,e,on,_⟩ := (k_input S s t).mp hz
    obtain ⟨u,v,rfl,pu,pv⟩ := (r.k s t n hs).mp on
    right
    rw [e]
    exact send_k hs pu pv

theorem fresh_b {a : Site w} {src : Option Bool} (r : Run S)
    (ha : legal a) (h : a.tag=.sum true src) (i : Int) :
    FireAt S a i ↔ Active S a i := by
  constructor
  · rintro (v|fn)
    · rw [h] at v
      exact False.elim v
    obtain ⟨f⟩ := fn
    obtain ⟨g,x,y⟩ := f.ordered (show supportingShapes a.tag=
      some (.sum false src,.ra) by rw [h];rfl)
    obtain ⟨s,t,hs,hx,hy,he⟩ := recover_b g.ha g.hb h x y (g.join ha)
    have p := g.ap
    rw [hx] at p
    obtain ⟨n,en,on,_⟩ := (k_input S s t).mp p
    have zero := paintValue_occ _ g.bp
    rw [hy] at zero
    change g.j=0 at zero
    rw [he]
    exact ⟨8,(b_input S s t).mpr ⟨n,by rw [g.time,en,zero,Int.add_zero],
      (r.b s t n hs).trans on,rfl⟩⟩
  · obtain ⟨s,t,hs,rfl⟩ := unpack ha h
    rintro ⟨z,hz⟩
    obtain ⟨n,e,on,_⟩ := (b_input S s t).mp hz
    right
    rw [e]
    exact send_b ((r.b s t n hs).symm.trans on)

end Convolution

theorem row_sum {a : Site w} {b : Bool} {src : Option Bool} (r : Run S)
    (ha : legal a) (h : a.tag=.sum b src) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  refine isolated_row_of (by rw [h];rfl)
    (fun _ => active_main_only (fun k hk => by rw [h] at hk;exact hk)) ?_
  cases b
  · exact Convolution.fresh_k r ha h
  · exact Convolution.fresh_b r ha h

end FixedOctal.Board

