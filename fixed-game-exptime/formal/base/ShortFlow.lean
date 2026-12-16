import ShortDigits
import XSignal

/-! Direct (one-heap) data dependencies of the physical board.  Signals
are only inspected at nonnegative integer clock indices. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Octal.Binary.Short.Board.Timing.Numerical
open StopOctal

variable {w : Nat}

def highInput (W : Wires w) (S : Signals w) (t : Port w) (n : Nat) : Prop :=
  ∃ s : Port w, ordinary w s=true ∧ W.active (takeWire w s t) ∧
    S.on (lane w .U s) n=true

def norInput (W : Wires w) (S : Signals w) (t : Port w) (n : Nat) : Prop :=
  (∃ (s : Port w) (u i : Nat), isPrimary w s=true ∧
    W.active (fireWire w s t u) ∧ i+u=n ∧
    (s=.key .master ∨ S.on (lane w .T s) i=true)) ∨
  (∃ (s : Port w) (j : A w) (i : Nat), isPrimary w s=true ∧
    W.active (addWire w s j t) ∧ i+(origin w).toNat=n ∧
    S.on (joinSite w s j) i=true)

structure Flow (W : Wires w) (S : Signals w) : Prop where
  master : W.active (masterWire w)
  twin : ∀ t : Port w, t≠.key .master → W.active (twinWire w t)
  x : ∀ (t : Port w) (n : Nat), t≠.key .master →
    (S.bit (lane w .X t) n=true ↔ highInput W S t n)
  y : ∀ (t : Port w) (n : Nat), t≠.key .master →
    (S.bit (lane w .Y t) n=false ↔ norInput W S t n)

namespace Direct

def base (w n : Nat) : Int := (n:Int)*(layout w).C
def twin (w n : Nat) : Int := base w n-2*(layout w).R

theorem main_eq {k : Int} :
    Main (layout w).C k ↔ ∃ n:Nat,k=base w n := by
  constructor
  · rintro ⟨i,p,rfl⟩
    exact ⟨i.toNat, by rw [base,Int.toNat_of_nonneg p]⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,by omega,rfl⟩

theorem twin_eq {k : Int} :
    Twin (layout w).R (layout w).C k ↔ ∃ n:Nat,0<n ∧ k=twin w n := by
  constructor
  · rintro ⟨i,p,rfl⟩
    exact ⟨i.toNat,by omega,by rw [twin,base,Int.toNat_of_nonneg (by omega)]⟩
  · rintro ⟨n,h,rfl⟩
    exact ⟨n,by omega,rfl⟩

theorem pair_eq {k : Int} :
    Pair (layout w).R (layout w).C k ↔
      (∃ n:Nat,k=base w n) ∨ (∃ n:Nat,0<n ∧ k=twin w n) :=
  or_congr main_eq twin_eq

theorem base_add (w i u : Nat) : base w (i+u)=base w i+(u:Int)*(layout w).C := by
  rw [base,base,Int.natCast_add,Int.add_mul]

theorem bmod (w n : Nat) : base w n % (layout w).C=0 := Int.mul_emod_left _ _

theorem tmod (w n : Nat) : twin w n % (layout w).C≠0 := by
  have a := (frame w).scale
  have b := width w
  have u : twin w n=(layout w).C-2*(layout w).R+((n:Int)-1)*(layout w).C := by
    rw [twin,base,Int.sub_mul,Int.one_mul]
    omega
  rw [u,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem bidx (w n : Nat) : kIndex w (base w n)=n := by
  have := (frame w).scale
  rw [kIndex,ite_eq_left (bmod w n),Int.mul_zero,Int.add_zero,base]
  rw [Int.mul_ediv_cancel _ (by omega),Int.toNat_natCast]

theorem tidx (w n : Nat) : kIndex w (twin w n)=n := by
  have := (frame w).scale
  rw [kIndex,ite_eq_right (tmod w n),Int.mul_one,twin,Int.sub_add_cancel,base]
  rw [Int.mul_ediv_cancel _ (by omega),Int.toNat_natCast]

theorem pv_iff (S : Signals w) (x : Site w) (k : Int) (z : Nat) :
    paintValue S x k=some z ↔
      Occurs (layout w).R (layout w).C x.tag k ∧ potential S x k=some z := by
  classical
  unfold paintValue
  split <;> simp_all

theorem x_main (S : Signals w) (t : Port w) (n : Nat) :
    paintValue S (lane w .X t) (base w n)=
      some (voltage (master (mode w t) || S.bit (lane w .X t) n)) := by
  rw [pv_iff,lane_tag]
  refine ⟨(pair_eq.mpr (.inl ⟨n,rfl⟩)),?_⟩
  simp [potential,lane_tag,bidx,bmod]

theorem x_twin (S : Signals w) (t : Port w) (n : Nat) (p : 0<n) :
    paintValue S (lane w .X t) (twin w n)=some 8 := by
  rw [pv_iff,lane_tag]
  refine ⟨(pair_eq.mpr (.inr ⟨n,p,rfl⟩)),?_⟩
  simp [potential,lane_tag,tmod,voltage]

theorem y_main (S : Signals w) (t : Port w) (n : Nat) :
    paintValue S (lane w .Y t) (base w n)=
      some (voltage (!master (mode w t) && !S.bit (lane w .Y t) n)) := by
  rw [pv_iff,lane_tag]
  refine ⟨(pair_eq.mpr (.inl ⟨n,rfl⟩)),?_⟩
  simp [potential,lane_tag,bidx,bmod]

theorem y_twin (S : Signals w) (t : Port w) (n : Nat) (p : 0<n) :
    paintValue S (lane w .Y t) (twin w n)=some (voltage (!master (mode w t))) := by
  rw [pv_iff,lane_tag]
  refine ⟨(pair_eq.mpr (.inr ⟨n,p,rfl⟩)),?_⟩
  simp [potential,lane_tag,tmod]

theorem u_main (S : Signals w) (t : Port w) (n z : Nat) :
    paintValue S (lane w .U t) (base w n)=some z ↔
    (t=.key .master ∨ S.on (lane w .U t) n=true) ∧ z=8 := by
  rw [pv_iff,lane_tag]
  have o : Occurs (layout w).R (layout w).C (.lane .U (mode w t)) (base w n) :=
    .inl (main_eq.mpr ⟨n,rfl⟩)
  rw [and_iff_right o]
  by_cases ht : t=.key .master
  · subst t
    simp [potential,lane_tag,mode,Octal.Binary.Short.Board.master,show 8=z ↔ z=8 from eq_comm]
  · simp [potential,lane_tag,bidx,ht,(no_master w t).mpr ht,show 8=z ↔ z=8 from eq_comm]

theorem u_master (S : Signals w) {k : Int} {z : Nat} :
    paintValue S (lane w .U (.key .master)) k=some z ↔
      Pair (layout w).R (layout w).C k ∧ z=8 := by
  rw [pv_iff,lane_tag]
  simp [Occurs,Pair,potential,lane_tag,mode,Octal.Binary.Short.Board.master,show 8=z ↔ z=8 from eq_comm]

theorem u_input (S : Signals w) (t : Port w) (ht : ordinary w t=true) {k : Int} {z : Nat} :
    paintValue S (lane w .U t) k=some z ↔
      ∃ n : Nat, k=base w n ∧ S.on (lane w .U t) n=true ∧ z=8 := by
  have m : master (mode w t)=false := by
    simp [ordinary] at ht
    exact ht.1
  have u := (no_master w t).mp m
  constructor
  · intro v
    have g := paintValue_occ _ v
    rw [lane_tag,Occurs,m] at g
    obtain ⟨n,rfl⟩ := main_eq.mp (g.resolve_right (fun h => by cases h.1))
    have a := (u_main S t n z).mp v
    exact ⟨n,rfl,a.1.resolve_left u,a.2⟩
  · rintro ⟨n,rfl,p,rfl⟩
    exact (u_main S t n _).mpr ⟨.inr p,rfl⟩

theorem t_input (S : Signals w) (t : Port w) (ht : isPrimary w t=true)
    {k : Int} {z : Nat} :
    paintValue S (lane w .T t) k=some z ↔ ∃ n : Nat,k=base w n ∧
      (t=.key .master ∨ S.on (lane w .T t) n=true) ∧ z=8 := by
  have hp : principal (mode w t)=true := ht
  have hr : reserved (mode w t)=false := by
    generalize mode w t = r at hp ⊢
    cases r with
    | fixed k => cases k <;> first | rfl | contradiction
    | _ => rfl
  have r (n : Nat) : paintValue S (lane w .T t) (base w n)=some z ↔
      (t=.key .master ∨ S.on (lane w .T t) n=true) ∧ z=8 := by
    rw [pv_iff,lane_tag,and_iff_right (show
      Occurs (layout w).R (layout w).C (.lane .T (mode w t)) (base w n)
      from main_eq.mpr ⟨n,rfl⟩)]
    by_cases h : t=.key .master
    · subst t
      simp [potential,lane_tag,mode,master,principal,show 8=z ↔ z=8 from eq_comm]
    · simp [potential,lane_tag,bidx,h,hp,hr,(no_master w t).mpr h,show 8=z ↔ z=8 from eq_comm]
  constructor
  · intro v
    have a := paintValue_occ _ v
    rw [lane_tag,Occurs] at a
    obtain ⟨n,rfl⟩ := main_eq.mp a
    exact ⟨n,rfl,(r n).mp v⟩
  · rintro ⟨n,rfl,h⟩
    exact (r n).mpr h

theorem b_input (S : Signals w) (t : Port w) (j : A w) {k : Int} {z : Nat} :
    paintValue S (joinSite w t j) k=some z ↔ ∃ n : Nat,k=base w n ∧
      S.on (joinSite w t j) n=true ∧ z=8 := by
  have r (n : Nat) : paintValue S (joinSite w t j) (base w n)=some z ↔
      S.on (joinSite w t j) n=true ∧ z=8 := by
    rw [pv_iff,and_iff_right (show
      Occurs (layout w).R (layout w).C (joinSite w t j).tag (base w n)
      from main_eq.mpr ⟨n,rfl⟩)]
    simp [potential,joinSite,sumSite,bidx,show 8=z ↔ z=8 from eq_comm]
  constructor
  · intro v
    have a : Main (layout w).C k := paintValue_occ _ v
    obtain ⟨n,rfl⟩ := main_eq.mp a
    exact ⟨n,rfl,(r n).mp v⟩
  · rintro ⟨n,rfl,h⟩
    exact (r n).mpr h

theorem lane_of_tag {x : Site w} {k : Kind} {r : Role}
    (hx : legal x) (e : x.tag=.lane k r) : ∃ t : Port w, x=lane w k t := by
  rcases x with ⟨tag,p,a⟩
  change tag=.lane k r at e
  subst tag
  cases r with
  | fixed s =>
    refine ⟨.key s,?_⟩
    cases p <;> cases a <;> simp_all [legal,pSlot,aSlot,lane]
  | prim =>
    cases p with
    | none => simp [legal,pSlot] at hx
    | some p =>
      obtain ⟨i,b⟩ := p
      refine ⟨.prim i,?_⟩
      cases a <;> simp_all [legal,pSlot,aSlot,lane]
  | aux =>
    cases a with
    | none => simp [legal,aSlot] at hx
    | some a =>
      obtain ⟨j,b⟩ := a
      refine ⟨.aux j,?_⟩
      cases p <;> simp_all [legal,pSlot,aSlot,lane]

end Direct
end FixedOctal.Board

