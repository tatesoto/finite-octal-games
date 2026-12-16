import MarkedBoard

/-! A single misplaced marker cannot alter a record off the
left boundary of an even diagonal. All such parameters realize
the same all-silent reporting trace. -/

namespace StopOctal.Marked
open Grid

def HasCode (v : Nat) := ∃ e : Nat, 0<e ∧ v=1+4*16^(2*e)

variable {q a : Nat} (M : Machine q a) {e t i j : Nat}

theorem unshocked (h : t<e) : M.run e t=M.run 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Machine.run_step,Machine.run_step,ite_eq_right (by omega),
      ite_eq_right (by omega),ih (by omega)]

theorem unshocked_head (hh : ∀ e, 0<e → (M.run e e).head= -(e:Int)) (t : Nat) :
    (M.run 0 t).head= -(t:Int) := by
  cases t with
  | zero => rfl
  | succ t =>
    have hx := hh (t+1) (by omega)
    rw [Machine.run_step,ite_eq_left rfl,Machine.inject_head,
      unshocked M (show t<t+1 by omega)] at hx
    rw [Machine.run_step,ite_eq_right (by omega)]
    exact hx

theorem unshocked_silent (hs : ∀ e n, n<e → M.reports e n=false) (t : Nat) :
    M.reports 0 t=false := by
  have h := hs (t+1) t (by omega)
  rw [Machine.reports,unshocked M (by omega)] at h
  exact h

theorem before_mark (h : i+j<e) : recordsAt M e i j=recordsAt M 0 i j := by
  simp only [recordsAt,unshocked M (show (i+j)/2<e by omega)]

theorem unshocked_rule (hh : ∀ e, 0<e → (M.run e e).head= -(e:Int)) (i j : Nat) :
    recordsAt M 0 i j = rule M False
      (if i=0 then blank else recordsAt M 0 (i-1) j)
      (if j=0 then blank else recordsAt M 0 i (j-1)) := by
  let n := i+j+1
  have ht : 0<n := by omega
  have hf : ¬site i j=1+4*16^(2*n) := by rw [marker_iff];omega
  have he := local_rule M ht (hh n ht) i j
  rw [before_mark M (show i+j<n by omega),before_mark M (show i-1+j<n by omega),
    before_mark M (show i+(j-1)<n by omega),iff_false_intro hf] at he
  exact he

theorem stable_update {x y : Grid.Bits (Tape.Wire q a)} {z : Tape.Record q a}
    (hz : Tape.encode M.base z = rule M False x y) (hm : markedRecord M z=z)
    (s : Prop) : Tape.encode M.base z = rule M s x y := by
  have hg (u v : Option (Tape.Record q a)) (hu : Tape.matchesInput x u)
      (hv : Tape.matchesInput y v) :
      gate M s (Tape.update M.base u v)=Tape.encode M.base z := by
    have hq : rule M False x y (some (Tape.update M.base u v)) :=
      ⟨u,Tape.choices_complete _,v,Tape.choices_complete _,hu,hv,Or.inr ⟨id,rfl⟩⟩
    rw [←hz] at hq
    change Tape.update M.base u v=z at hq
    rw [hq]
    by_cases he : s
    · rw [gate_on M he,hm]
    · exact gate_off M he _
  funext b
  apply propext
  constructor
  · intro hb
    have hw := hb
    rw [hz] at hw
    obtain ⟨u,hu,v,hv,hx,hy,_⟩ := hw
    exact ⟨u,hu,v,hv,hx,hy,by rw [hg _ _ hx hy];exact hb⟩
  · rintro ⟨u,_,v,_,hx,hy,hb⟩
    rw [hg _ _ hx hy] at hb
    exact hb

theorem harmless (hh : ∀ e, 0<e → (M.run e e).head= -(e:Int))
    {v : Nat} (hv : 32≤v) (ho : ¬HasCode v) (hm : site i j=v) :
    ∃ z, recordsAt M 0 i j=Tape.encode M.base z ∧ markedRecord M z=z := by
  let t := (i+j)/2
  by_cases hi : i+j=2*t
  · have hn : i≠0 := by
      intro he
      subst i
      by_cases ht : t=0
      · have hj : j=0 := by omega
        subst j
        have eq : site 0 0=5 := rfl
        omega
      · exact ho ⟨t,by omega,(hm.symm.trans (marker_iff.mpr ⟨rfl,by omega⟩))⟩
    have he : (i:Int)-t ≠ (M.run 0 t).head := by rw [unshocked_head M hh];omega
    refine ⟨_,even_formula M _ hi,?_⟩
    simp [Tape.cell,he,markedRecord]
  · exact ⟨_,odd_formula M _ (t:=t) (by omega),rfl⟩

theorem off_code (hh : ∀ e, 0<e → (M.run e e).head= -(e:Int))
    (hs : ∀ e n, n<e → M.reports e n=false)
    {v : Nat} (hv : 32≤v) (ho : ¬HasCode v) :
    ∃ f : Nat → Nat → Grid.Bits (Tape.Wire q a),
      (∀ i j, f i j = rule M (site i j=v)
        (if i=0 then blank else f (i-1) j)
        (if j=0 then blank else f i (j-1))) ∧
      ∀ i j, ¬f i j none := by
  refine ⟨recordsAt M 0,?_,?_⟩
  · intro i j
    have hz := unshocked_rule M hh i j
    by_cases hm : site i j=v
    · obtain ⟨z,hz',ha⟩ := harmless M hh hv ho hm
      exact hz'.trans (stable_update M (hz'.symm.trans hz) ha _)
    · rw [iff_false_intro hm]
      exact hz
  · intro i j h
    obtain ⟨t,_,_,hr⟩ := (report_iff M _ _ _).mp h
    rw [unshocked_silent M hs t] at hr
    cases hr

end StopOctal.Marked
