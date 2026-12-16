import XInitial
import ShortMixed

/-! A single split-free control label, independent of all circuit bits
    and wires.  On a retained column only the high labels themselves
    change; the crown and tower even keep their exact values. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands (Tower)
open StopOctal

variable {w n : Nat} {a : Site w}

def retain : Shape → Bool
  | .Q | .N | .padM | .padL _ | .lane .padY _ | .lane .X _
  | .J | .I | .ra | .rb | .rc => true
  | _ => false

theorem retain_physical (t : Shape) : retain (physical t)=retain t := by
  cases t <;> rfl

theorem retain_info {t : Shape} (hr : retain t=true) :
    certain t=true ∧ defaultLow t=0 ∧
    Octal.Binary.Short.Board.paint par t%2=0 := by
  have all : (shapes.all fun y => decide (retain y=true →
      certain y=true ∧ defaultLow y=0 ∧
      Octal.Binary.Short.Board.paint par y%2=0))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all t (all_shapes t)) hr

theorem whole_retain {k : Int} {t : Shape} (h : WholeAt w t k) :
    retain t=true := by
  rw [←retain_physical]
  unfold WholeAt AtOffset at h
  split at h <;> first | contradiction | (rename_i e;rw [e];rfl)

def Kept (w n : Nat) :=
  ∃ a : Site w,legal a ∧ retain a.tag=true ∧ col w n=col w (addr w a)

theorem kept_col {m : Nat} (h : col w n=col w m) : Kept w n ↔ Kept w m := by
  unfold Kept
  simp only [h]

theorem kept_crown (h : col w n=crownCol w) : Kept w n :=
  ⟨headQ w,headQ_legal w,rfl,h⟩

theorem kept_at (ha : legal a) (hcol : col w n=col w (addr w a)) :
    Kept w n ↔ retain a.tag=true := by
  constructor
  · rintro ⟨b,hb,t,e⟩
    have eq := (mark_unique ha hb (col_value w a b ha hb (hcol.symm.trans e))).1
    rw [←retain_physical,eq,retain_physical]
    exact t
  · exact fun t => ⟨a,ha,t,hcol⟩

theorem kept_even (h : Kept w n) : n%2=0 := by
  obtain ⟨a,ha,ht,e⟩ := h
  have u := mark_parity w a ha
  have v := (retain_info ht).2.2
  have c := Phase.column_parity (layout w).R n (layout w).r_even
  have d := Phase.column_parity (layout w).R (addr w a) (layout w).r_even
  change Phase.column (layout w).R n=Phase.column (layout w).R (addr w a) at e
  omega

def emptySignals (w : Nat) : Signals w :=
  ⟨fun _ _ => false,fun _ _ => false⟩

noncomputable def raw (w n : Nat) : Nat := by
  classical
  exact if n=0 then 0 else if col w n=crownCol w then lab (emptySignals w) n
    else if Kept w n then min 4 (lab (emptySignals w) n) else nominal w n

theorem raw_zero (w : Nat) : raw w 0=0 := by simp [raw]

theorem raw_nominal (hn : 0<n) (h : ¬Kept w n) : raw w n=nominal w n := by
  rw [raw,ite_eq_right (Nat.ne_of_gt hn),ite_eq_right (mt kept_crown h),ite_eq_right h]

theorem raw_ordinary (S : Signals w) (hn : 0<n)
    (h : Kept w n) (off : col w n≠crownCol w) :
    raw w n=min 4 (lab S n) := by
  rw [raw,ite_eq_right (Nat.ne_of_gt hn),ite_eq_right off,ite_eq_left h]
  obtain ⟨a,ha,ht,hc⟩ := h
  by_cases u : Occurs (layout w).R (layout w).C a.tag ((n:Int)-addr w a)
  · have hi (T : Signals w) : 4≤lab T n := by
      obtain ⟨z,hz⟩ := certain_high T (retain_info ht).1 u
      have e : lab T n=z := (paint T _ (low_lt w) (low_par w)).marked ⟨a,ha,hz⟩
      rw [e]
      exact (paintValue_range T hz).1
    rw [Nat.min_eq_left (hi S),Nat.min_eq_left (hi (emptySignals w))]
  · rw [lab_at_mark _ ha hc off,lab_at_mark S ha hc off]
    simp [paintValue,u]

theorem raw_crown (S : Signals w) (hn : 0<n)
    (u : col w n=crownCol w) : raw w n=lab S n := by
  rw [raw,ite_eq_right (Nat.ne_of_gt hn),ite_eq_left u]
  obtain ⟨i,he⟩ := crown_rail u
  have a := tower_label (emptySignals w) hn he
  have b := tower_label S hn he
  have := period_size w
  unfold Moving.Bands.Tower at a b
  omega

theorem raw_range (w n : Nat) : raw w n≤5 ∧ (raw w n=5 → (n:Int)=crown w) := by
  by_cases zero : n=0
  · rw [zero,raw_zero];omega
  have pos := Nat.pos_of_ne_zero zero
  by_cases u : col w n=crownCol w
  · rw [raw_crown (emptySignals w) pos u]
    obtain ⟨i,he⟩ := crown_rail u
    have t := tower_label (emptySignals w) pos he
    unfold Moving.Bands.Tower at t
    refine ⟨by omega,fun h => ?_⟩
    have e : i=0 := by omega
    rw [he,e,Int.zero_mul,Int.sub_zero]
  by_cases q : Kept w n
  · rw [raw_ordinary (emptySignals w) pos q u];omega
  rw [raw_nominal pos q]
  have := nominal_spec w n
  omega

theorem raw_large (h : 4≤raw w n) : Kept w n := by
  by_cases k : Kept w n
  · exact k
  have p : 0<n := by
    by_cases e : n=0
    · rw [e,raw_zero] at h;omega
    · omega
  rw [raw_nominal p k] at h
  have := nominal_spec w n
  omega

theorem raw_parity (h : raw w n<4) : raw w n%2=n%2 := by
  by_cases zero : n=0
  · rw [zero,raw_zero]
  have pos := Nat.pos_of_ne_zero zero
  let S := emptySignals w
  let P := paint S (low w) (low_lt w) (low_par w)
  by_cases u : col w n=crownCol w
  · rw [raw_crown S pos u] at h ⊢
    exact P.parity h
  by_cases q : Kept w n
  · rw [raw_ordinary S pos q u] at h ⊢
    have k : lab S n<4 := by omega
    rw [Nat.min_eq_right (by omega : lab S n≤4)]
    exact P.parity k
  rw [raw_nominal pos q]
  exact (nominal_spec _ _).2

theorem raw_early (S : Signals w) (h : n≤2*Wires.radius w) :
    raw w n=lab S n := by
  by_cases zero : n=0
  · rw [zero,raw_zero,early_label S (by omega)];simp [low]
  have pos := Nat.pos_of_ne_zero zero
  by_cases u : col w n=crownCol w
  · exact raw_crown S pos u
  have e : lab S n=nominal w n := by simp [early_formula S pos h,u]
  by_cases q : Kept w n
  · rw [raw_ordinary S pos q u,e]
    have := nominal_spec w n
    omega
  exact (raw_nominal pos q).trans e.symm

theorem raw_phase (w b : Nat) (hb : b=1 ∨ b=2) (j : Nat) :
    raw w (b+j*(layout w).R.toNat)=b%2+2*(j%2) := by
  let n := b+j*(layout w).R.toNat
  have rp := (layout w).rpos
  have rw := width w
  have rc : ((layout w).R.toNat:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have en : (n:Int)=b+(j:Int)*(layout w).R := by
    unfold n
    rw [Int.natCast_add,Int.natCast_mul,rc]
  have u : Unmarked w n := by
    intro a ha
    have e := mark_away w a ha
    rw [en,translate_col]
    have t : col w b=b := by
      unfold col column
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [t]
    omega
  have k : ¬Kept w n := by rintro ⟨a,h,_,g⟩;exact u a h g
  have p : 0<n := by unfold n;omega
  rw [raw_nominal p k,←lab_regular (emptySignals w) p u]
  exact lab_phase _ _ hb _

end FixedOctal.Board
