import ShortKeep
import ShortRawPlain

/-! Local trigger and window proof with the unique split disabled. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing.Numerical
open Moving.Bands (ends center pad repair propagated Pattern isolated repaired NoneAt
  Cell Window Trigger Tower Cup)
open StopOctal

variable {w n : Nat} {a : Site w} {i : Int}

theorem raw_pair_pattern {m : Int} (mm : 5≤m ∧ m%2=1) :
    Pattern m (ends m) (center m) (pad m) := by
  apply propagated mm.1 mm.2 (.inl rfl) (.inr rfl)
  rintro i (h|h)
  · exact ⟨by omega,.inl ⟨0,by rw [Int.mul_zero]; omega⟩⟩
  · exact ⟨by omega,.inr ⟨1,by rw [Int.mul_one];omega⟩⟩

theorem raw_pattern (S : Signals w) (hr : retain a.tag=true) (nq : a.tag≠.Q) (nn : a.tag≠.N) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j)
      (fun i => WholeAt w a.tag (i*(layout w).R)) := by
  have mm := period_size w
  rcases retained_cases hr nq nn with ⟨r,hx⟩|⟨r,hx⟩|q
  · have hp : paired a.tag=true := by rw [hx]; rfl
    rw [show Active S a=ends (periodIndex w) from funext (fun i=>propext (active_paired S hp i)),
        show (fun j => paired a.tag=true ∧ center (periodIndex w) j)=center (periodIndex w)
          by funext i; simp [hp],
        show (fun i => WholeAt w a.tag (i*(layout w).R))=pad (periodIndex w) from
          funext (fun i=>propext (whole_X hx i))]
    exact raw_pair_pattern mm
  · have hp : paired a.tag=false := by rw [hx];rfl
    rw [show Active S a=pad (periodIndex w) from funext (fun i=>propext (active_pad S hx i)),
        show (fun j => paired a.tag=true ∧ center (periodIndex w) j)=NoneAt
          by funext i; simp [hp,NoneAt],
        show (fun i => WholeAt w a.tag (i*(layout w).R))=repair (periodIndex w) from
          funext (fun i=>propext (whole_pad hx i))]
    exact repaired mm.1 mm.2
  · obtain ⟨hs,hp,hw⟩ := retained_single (w:=w) q
    rw [show (fun j => paired a.tag=true ∧ center (periodIndex w) j)=NoneAt
          by funext i; simp [hp,NoneAt],
        show (fun i => WholeAt w a.tag (i*(layout w).R))=Active S a
          from funext (fun i=>propext ((hw i).trans (active_single S hs nn i).symm))]
    apply isolated mm.1 mm.2
    intro i hi
    exact ⟨0,by rw [Int.mul_zero];exact (active_single S hs nn i).mp hi⟩

theorem raw_cell (S : Signals w) (hn : 0<n) (ha : legal a) (hr : retain a.tag=true)
    (e : (n:Int)=addr w a+i*(layout w).R) (hc : col w (addr w a)≠crownCol w) :
    Cell (Active S a) (fun j => paired a.tag=true ∧ center (periodIndex w) j) 0 2 (raw w n) i := by
  have c : col w n=col w (addr w a) := by rw [e,translate_col]
  have u := mt (fun eq => c.symm.trans eq) hc
  rw [raw_ordinary S hn ⟨a,ha,hr,c⟩ u]
  have l := lab_cell S hn ha e u
  rw [(retain_info hr).2.1,show (0:Nat)^^^2=2 from rfl] at l
  constructor
  · intro p
    exact ⟨fun f => by have := (l.1 p).1 f; omega, fun f => by have := (l.1 p).2 f; omega⟩
  · intro p
    exact ⟨fun f => by have := (l.2 p).1 f; omega, fun f => by have := (l.2 p).2 f; omega⟩

theorem raw_trigger (W : Wires w) {U : Prop} (e : allow (W.rules false) 0 n ↔ U) :
    Trigger (W.rules false) (raw w) 0 n 0 2 U := by
  refine ⟨?_,?_,fun h => .inl ⟨e.mpr h,rfl⟩⟩
  · rintro (⟨v,_⟩|⟨_,_,_,_,z,_⟩)
    · exact e.mp v
    · omega
  · rintro (⟨_,z⟩|⟨_,_,_,_,z,_⟩) <;> omega

theorem raw_tower (hn : 0<n) (he : (n:Int)=crown w-i*(layout w).R) :
    Tower (periodIndex w) i (raw w n) := by
  rw [raw_crown (emptySignals w) hn (crown_rail_col he)]
  exact tower_label _ hn he

theorem line_page (h : col w n=col w (addr w a)) :
    ∃ i : Int,(n:Int)=addr w a+i*(layout w).R := by
  refine ⟨page (layout w).R n-page (layout w).R (addr w a),?_⟩
  have := rejoin (layout w).R n
  have := rejoin (layout w).R (addr w a)
  change column (layout w).R n=column (layout w).R (addr w a) at h
  rw [Int.mul_comm,Int.mul_sub]
  omega

theorem raw_window (W : Wires w) (n : Nat) (h : 2*Wires.radius w<n) :
    Window (W.rules false) (raw w) (Wires.radius w) (Wires.long w) 0 n := by
  classical
  by_cases t : Tame w n
  · exact raw_tame_window W h t
  have j : Wires.long w < n := Nat.lt_of_not_ge (fun e => t (.inl e))
  have k : Kept w n := Classical.byContradiction (fun e => t (.inr e))
  have parity := kept_even k
  have hp := (layout w).rpos
  have hs := split_bounds w
  have wr : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have wm : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  have pp := period_size w
  by_cases q : col w n=crownCol w
  · obtain ⟨i,he⟩ := crown_rail q
    have x := raw_tower (by omega) he
    have y := raw_tower (w:=w) (n:=n-Wires.radius w) (i:=i+1) (by omega)
      (by rw [Int.ofNat_sub (by omega),wr,Int.add_mul,Int.one_mul];omega)
    have z := raw_tower (w:=w) (n:=n-Wires.long w) (i:=i+periodIndex w) (by omega)
      (by rw [Int.ofNat_sub (by omega),wm,Int.add_mul];omega)
    exact .ladder j parity pp.1 pp.2 (raw_trigger W (tower_cup W false (by omega) he)) x y z
  obtain ⟨a,ha,hr,c⟩ := k
  have hc : col w (addr w a)≠crownCol w := fun e => q (c.trans e)
  have nn := off_crown ha c q
  have nq : a.tag≠.Q := by
    intro ht
    have eq : a=headQ w := by
      rcases a with ⟨t,p,z⟩
      change t=.Q at ht
      subst t
      cases p <;> cases z <;> first | rfl | simp_all [legal,pSlot,aSlot]
    subst a
    exact hc rfl
  obtain ⟨i,he⟩ := line_page c
  let S := emptySignals w
  have trig := W.rules_whole_at false (by omega : (layout w).R<(n:Int)) a ha c
  rw [show (n:Int)-addr w a=i*(layout w).R by omega] at trig
  refine .column (raw_pattern S hr nq nn) j
    ⟨by decide,by decide,parity.symm,parity.symm,by decide⟩ (raw_trigger W trig)
    (raw_cell S (by omega) ha hr he hc) (raw_cell S (by omega) ha hr ?_ hc)
    (raw_cell S (by omega) ha hr ?_ hc) (fun _ => by decide)
  · rw [Int.ofNat_sub (by omega),wr,Int.sub_mul,Int.one_mul];omega
  · rw [Int.ofNat_sub (by omega),wm,Int.sub_mul];omega

end FixedOctal.Board
