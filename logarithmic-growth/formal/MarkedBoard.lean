import MarkedUnary
import TapeGrid

/-! A single marked Boolean input at the left endpoint of one even
diagonal. No time counter is hidden in the table. -/
namespace StopOctal.Marked
open Grid

variable {q a : Nat} (M : Machine q a) {e i j t : Nat}

theorem head_bound (e t : Nat) :
    -(t:Int)≤(M.run e t).head ∧ (M.run e t).head≤(t:Int) := by
  induction t with
  | zero => simp [Machine.run,Tape.initial]
  | succ t ih =>
    have hs := Tape.step_bound (Tape.action M.base (M.run e t)).move
    rw [Machine.run_step]
    split <;> simp only [Machine.inject_head,Tape.advance] <;> omega

theorem symbol_far (e t : Nat) (x : Int) (h : x< -(t:Int) ∨ (t:Int)<x) :
    (M.run e t).tape x=M.blank := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hb := head_bound M e t
    have hs := Tape.step_bound (Tape.action M.base (M.run e t)).move
    have hx : x≠(M.run e t).head := by omega
    have hy : x≠(Tape.advance M.base (M.run e t)).head := by
      simp only [Tape.advance]
      omega
    rw [Machine.run_step]
    split
    · rw [Machine.inject]
      simp only [ite_eq_right hy]
      simp only [Tape.advance,ite_eq_right hx]
      exact ih (by omega)
    · simp only [Tape.advance,ite_eq_right hx];exact ih (by omega)

theorem cell_far (e t : Nat) (x : Int) (h : x< -(t:Int) ∨ (t:Int)<x) :
    Tape.cell (M.run e t) x=Tape.emptyCell M.base := by
  have hb := head_bound M e t
  have hx : x≠(M.run e t).head := by omega
  simp [Tape.cell,Tape.emptyCell,hx,symbol_far M e t x h,Machine.base]

def markedRecord : Tape.Record q a → Tape.Record q a
  | .single (s,some p) =>
    let r := M.shock p s
    .single (r.2,some r.1)
  | c => c

def gate (m : Prop) (z : Tape.Record q a) : Grid.Bits (Tape.Wire q a) :=
  fun b => (m ∧ Tape.encode M.base (markedRecord M z) b) ∨
    (¬m ∧ Tape.encode M.base z b)

def rule (m : Prop) (x y : Grid.Bits (Tape.Wire q a)) : Grid.Bits (Tape.Wire q a) :=
  fun b => ∃ u∈Tape.choices q a, ∃ v∈Tape.choices q a,
    Tape.matchesInput x u ∧ Tape.matchesInput y v ∧ gate M m (Tape.update M.base u v) b

theorem gate_off {m : Prop} (h : ¬m) (z : Tape.Record q a) :
    gate M m z = Tape.encode M.base z := by
  funext b; simp [gate,h]

theorem gate_on {m : Prop} (h : m) (z : Tape.Record q a) :
    gate M m z = Tape.encode M.base (markedRecord M z) := by
  funext b; simp [gate,h]

theorem rule_input (m : Prop) (u v : Option (Tape.Record q a)) :
    rule M m (Tape.input M.base u) (Tape.input M.base v) =
      gate M m (Tape.update M.base u v) := by
  funext b
  apply propext
  constructor
  · rintro ⟨x,_,y,_,hx,hy,h⟩
    rwa [←(Tape.matches_input M.base u x).mp hx,←(Tape.matches_input M.base v y).mp hy]
  · intro h
    exact ⟨_,Tape.choices_complete u,_,Tape.choices_complete v,
      (Tape.matches_input _ _ _).mpr rfl,(Tape.matches_input _ _ _).mpr rfl,h⟩

theorem rule_00 (m : Prop) :
    rule M m blank blank=gate M m (.single (M.blank,some M.start)) :=
  rule_input M m none none

theorem rule_10 (m : Prop) (u : Tape.Record q a) :
    rule M m (Tape.encode M.base u) blank=gate M m (Tape.update M.base (some u) none) :=
  rule_input M m (some u) none

theorem rule_01 (m : Prop) (v : Tape.Record q a) :
    rule M m blank (Tape.encode M.base v)=gate M m (Tape.update M.base none (some v)) :=
  rule_input M m none (some v)

theorem rule_11 (m : Prop) (u v : Tape.Record q a) :
    rule M m (Tape.encode M.base u) (Tape.encode M.base v)=
      gate M m (Tape.update M.base (some u) (some v)) :=
  rule_input M m (some u) (some v)

theorem marker_iff : site i j=1+4*16^(2*e) ↔ i=0 ∧ j=2*e := by
  constructor
  · intro h;exact site_injective (u:=0) (v:=2*e) h
  · rintro ⟨rfl,rfl⟩;rfl

theorem injected (c : Tape.Config q a) (x : Int) (h : x=c.head) :
    (.single (Tape.cell (M.inject c) x) : Tape.Record q a) =
      markedRecord M (.single (Tape.cell c x)) := by
  subst x
  simp [Tape.cell,Machine.inject,markedRecord]

theorem untouched (c : Tape.Config q a) (x : Int) (h : x ≠ c.head) :
    Tape.cell (M.inject c) x=Tape.cell c x := by
  simp [Tape.cell,Machine.inject,h]

def recordsAt (e i j : Nat) : Grid.Bits (Tape.Wire q a) :=
  let t := (i+j)/2
  let c := M.run e t
  if i+j=2*t then Tape.encode M.base (.single (Tape.cell c ((i:Int)-t)))
  else Tape.encode M.base (.pair (Tape.cell c ((i:Int)-t-1)) (Tape.cell c ((i:Int)-t)))

theorem even_formula (e : Nat) (h : i+j=2*t) :
    recordsAt M e i j =
      Tape.encode M.base (.single (Tape.cell (M.run e t) ((i:Int)-t))) := by
  simp only [recordsAt,show (i+j)/2=t by omega,ite_eq_left h]

theorem odd_formula (e : Nat) (h : i+j=2*t+1) :
    recordsAt M e i j = Tape.encode M.base
      (.pair (Tape.cell (M.run e t) ((i:Int)-t-1)) (Tape.cell (M.run e t) ((i:Int)-t))) := by
  simp only [recordsAt,show (i+j)/2=t by omega,ite_eq_right (show i+j≠2*t by omega)]

theorem even_next (hh : (M.run e e).head= -(e:Int)) (h : i+j=2*(t+1)) :
    recordsAt M e i j =
      gate M (site i j=1+4*16^(2*e))
        (.single (Tape.cell (Tape.advance M.base (M.run e t)) ((i:Int)-((t+1:Nat):Int)))) := by
  rw [even_formula M e h,Machine.run_step]
  by_cases hs : t+1=e
  · subst e
    rw [ite_eq_left rfl]
    rw [Machine.run_step,ite_eq_left rfl,Machine.inject_head] at hh
    by_cases hm : site i j=1+4*16^(2*(t+1))
    · rw [gate_on M hm]
      have hi := (marker_iff.mp hm).1
      rw [injected M _ _ (by omega)]
    · rw [gate_off M hm]
      have hi : i≠0 := fun hz => hm (marker_iff.mpr ⟨hz,by omega⟩)
      rw [untouched M _ _ (by omega)]
  · have hm : site i j≠1+4*16^(2*e) := by
      intro hn
      obtain ⟨hi,hj⟩ := marker_iff.mp hn
      omega
    rw [ite_eq_right hs,gate_off M hm]

def xPred (e i j : Nat) : Grid.Bits (Tape.Wire q a) :=
  if i=0 then blank else recordsAt M e (i-1) j
def yPred (e i j : Nat) : Grid.Bits (Tape.Wire q a) :=
  if j=0 then blank else recordsAt M e i (j-1)

theorem x0 (e j : Nat) : xPred M e 0 j=blank := rfl
theorem y0 (e i : Nat) : yPred M e i 0=blank := rfl
theorem x1 (e i j : Nat) : xPred M e (i+1) j=recordsAt M e i j := rfl
theorem y1 (e i j : Nat) : yPred M e i (j+1)=recordsAt M e i j := rfl

def Equation (e i j : Nat) :=
    recordsAt M e i j =
      rule M (site i j=1+4*16^(2*e)) (xPred M e i j) (yPred M e i j)

theorem origin (he : 0<e) : Equation M e 0 0 := by
  have hm : site 0 0≠1+4*16^(2*e) := by rw [Ne,marker_iff];omega
  rw [Equation,x0,y0,rule_00,gate_off M hm,even_formula M e (t:=0) rfl]
  simp [Machine.run,Tape.initial,Tape.cell,Machine.base]

theorem odd_local (e : Nat) (h : i+j=2*t+1) : Equation M e i j := by
  have hm : site i j≠1+4*16^(2*e) := by rw [Ne,marker_iff];omega
  rw [Equation,odd_formula M e h]
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [x0,y1,even_formula M e (t:=t) (by omega),rule_01,gate_off M hm]
      have hf := cell_far M e t ((0:Nat)-(t:Int)-1) (by omega)
      rw [hf];rfl
  | succ i =>
    cases j with
    | zero =>
      rw [x1,y0,even_formula M e (t:=t) (by omega),rule_10,gate_off M hm]
      have hf := cell_far M e t ((i.succ:Int)-t) (by omega)
      rw [hf,show (i.succ:Int)-t-1=(i:Int)-t by omega]
      rfl
    | succ j =>
      rw [x1,y1,even_formula M e (i:=i) (j:=j+1) (t:=t) (by omega),
        even_formula M e (i:=i+1) (j:=j) (t:=t) (by omega),rule_11,gate_off M hm]
      rw [show (i.succ:Int)-t-1=(i:Int)-t by omega]
      rfl

theorem even_local (hh : (M.run e e).head= -(e:Int)) (h : i+j=2*(t+1)) :
    Equation M e i j := by
  rw [Equation,even_next M hh h,←Tape.step_cell]
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [x0,y1,odd_formula M e (t:=t) (by omega),rule_01]
      simp only [Tape.update]
      have hf := cell_far M e t ((0:Nat)-((t+1:Nat):Int)-1) (by omega)
      rw [hf,show (0:Nat)-((t+1:Nat):Int)=(0:Nat)-(t:Int)-1 by omega,
        show (0:Nat)-(t:Int)-1+1=(0:Nat)-(t:Int) by omega]
  | succ i =>
    cases j with
    | zero =>
      rw [x1,y0,odd_formula M e (t:=t) (by omega),rule_10]
      simp only [Tape.update]
      have hf := cell_far M e t ((i.succ:Int)-((t+1:Nat):Int)+1) (by omega)
      rw [hf,show (i.succ:Int)-((t+1:Nat):Int)=(i:Int)-t by omega]
    | succ j =>
      rw [x1,y1,odd_formula M e (i:=i) (j:=j+1) (t:=t) (by omega),
        odd_formula M e (i:=i+1) (j:=j) (t:=t) (by omega),rule_11]
      simp only [Tape.update]
      rw [show (i.succ:Int)-((t+1:Nat):Int)=(i:Int)-t by omega,
        show (i.succ:Int)-t=(i:Int)-t+1 by omega]

theorem local_rule (he : 0<e) (hh : (M.run e e).head= -(e:Int)) (i j : Nat) :
    recordsAt M e i j = rule M (site i j=1+4*16^(2*e))
      (if i=0 then blank else recordsAt M e (i-1) j)
      (if j=0 then blank else recordsAt M e i (j-1)) := by
  by_cases ho : i+j=2*((i+j)/2)+1
  · exact odd_local M e ho
  · by_cases hz : i+j=0
    · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
      exact origin M he
    · exact even_local M hh (t:=((i+j)/2-1)) (by omega)

theorem report_cell (e t : Nat) (x : Int) :
    Tape.isReport M.base (.single (Tape.cell (M.run e t) x)) = true ↔
      x=(M.run e t).head ∧ M.reports e t=true := by
  by_cases h : x=(M.run e t).head <;>
    simp [Tape.cell,h,Tape.isReport,Machine.base,Machine.reports]

theorem report_iff (e i j : Nat) :
    recordsAt M e i j none ↔
      ∃ t : Nat, i+j=2*t ∧ (i:Int)-t=(M.run e t).head ∧ M.reports e t=true := by
  let t := (i+j)/2
  by_cases he : i+j=2*t
  · rw [even_formula M e he]
    change Tape.isReport M.base (.single (Tape.cell (M.run e t) ((i:Int)-t)))=true ↔ _
    rw [report_cell]
    constructor
    · intro h;exact ⟨t,he,h⟩
    · rintro ⟨u,hu,h⟩
      have : u=t := by omega
      rwa [←this]
  · have ho : i+j=2*t+1 := by omega
    rw [odd_formula M e ho]
    constructor
    · intro h;exact (Bool.false_ne_true h).elim
    · rintro ⟨u,hu,_⟩;omega

theorem on_grid (e t : Nat) (h : M.reports e t=true) :
    ∃ i j : Nat, i+j=2*t ∧ recordsAt M e i j none := by
  let i := ((t:Int)+(M.run e t).head).toNat
  let j := ((t:Int)-(M.run e t).head).toNat
  have hb := head_bound M e t
  exact ⟨i,j,by omega,(report_iff M _ _ _).mpr ⟨t,by omega,by omega,h⟩⟩

theorem site_lower (i j : Nat) : i+j≤site i j := by
  have he (n : Nat) : n<16^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  have hi := he i
  have hj := he j
  unfold site;omega

theorem site_upper (h : i+j=2*t) : site i j≤5*16^(2*t) := by
  have hi := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (show i≤2*t by omega)
  have hj := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (show j≤2*t by omega)
  unfold site;omega

theorem quiet_iff (e : Nat) :
    Second.Quiet (M.reports e) ↔
      ∃ N, ∀ i j, N≤site i j → ¬recordsAt M e i j none := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨5*16^(2*N)+1,?_⟩
    intro i j hi hr
    obtain ⟨t,ht,_,ha⟩ := (report_iff M _ _ _).mp hr
    have hk : N≤t := by
      apply Nat.le_of_not_gt
      intro hk
      have hu := site_upper ht
      have hp := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (show 2*t≤2*N by omega)
      omega
    rw [hN t hk] at ha
    cases ha
  · rintro ⟨N,hN⟩
    refine ⟨N,fun t ht => ?_⟩
    cases he : M.reports e t with
    | false => rfl
    | true =>
      obtain ⟨i,j,hij,hr⟩ := on_grid M _ _ he
      have hb := site_lower i j
      exact False.elim (hN i j (by omega) hr)

end StopOctal.Marked
