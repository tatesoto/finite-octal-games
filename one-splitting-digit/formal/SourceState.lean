import SourceLookup
/-! The machine table and the actual binary input may vary independently. Recover the four regions
of the blank-start controller by arithmetic, including all copy and rewind
states. State 0 is the absorbing report state. -/
namespace StopOctal.Effective.Source
open StopOctal.Binary StopOctal.Tape StopOctal.Partial

variable {X : Type} {C : Context X} {p : X → Program} {u : X → Bits}

theorem ifN {f g : X → Nat} {P : X → Prop} [DecidablePred P]
    (hb : Boolean C (fun x => decide (P x))) (hf : Number C f) (hg : Number C g) :
    Number C (fun x => if P x then f x else g x) := by
  apply (Boolean.ite num (u:=f) (v:=g) hb hf hg).eq
  simp

theorem branches {s t : X → Triple} {P : X → Prop} [DecidablePred P]
    (hb : Boolean C (fun x => decide (P x))) (hs : Available C s) (ht : Available C t) :
    Available C (fun x => if P x then s x else t x) := by
  refine ⟨(ifN hb hs.state ht.state).eq ?_,(ifN hb hs.write ht.write).eq ?_,
    (ifN hb hs.move ht.move).eq ?_⟩ <;> intro x <;> dsimp only <;> split <;> rfl

def loaded (p : X → Program) (u : X → Bits) : Family X where
  q x := count (p x).q ((p x).input (u x)).length
  a x := (p x).a
  M x := compile (p x).control.spec ((p x).input (u x))

def loadedOne (T : Program) (w : Bits) :=
  compile T.control.spec (T.input w)

def len (T : Program) (w : Bits) := (T.input w).length

def nextInit (T : Program) (w : Bits) :=
  if 0<len T w then 1+T.q else 1+T.control.start.val

def bitAt (T : Program) (w : Bits) (i : Nat) :=
  if (w[i]?).getD false then T.high.val else T.low.val

def loader (T : Program) (w : Bits) (i : Nat) : Triple :=
  ⟨if i+1 < 1+T.q+len T w then i+1 else T.q+len T w+len T w,
    bitAt T w (i-1-T.q),2⟩

def rewind (T : Program) (w : Bits) (i j : Nat) : Triple :=
  ⟨if i=1+T.q+len T w then 1+T.control.start.val else i-1,j,0⟩

def rules (T : Program) (w : Bits) (i j : Nat) : Triple :=
  if i=0 then ⟨0,j,1⟩
  else if i<1+T.q then lookup T (i-1) j
  else if i<1+T.q+len T w then loader T w i else rewind T w i j

theorem Data.len (_h : Data C p) (hw : Computes C u) : Number C (fun x => Source.len (p x) (u x)) := by
  apply (length_bits hw).eq
  simp [Source.len,input_length]

theorem Data.count (h : Data C p) (hw : Computes C u) : Number C (fun x => (loaded p u).q x) :=
  (((numer C 1).add h.q).add (h.len hw)).add (h.len hw)

theorem Data.nextInit (h : Data C p) (hw : Computes C u) : Number C (fun x => Source.nextInit (p x) (u x)) :=
  ifN (h.len hw).positive ((numer C 1).add h.q) ((numer C 1).add h.start)

theorem Data.bitAt (h : Data C p) (hw : Computes C u) {k : X → Nat} (hk : Number C k) :
    Number C (fun x => Source.bitAt (p x) (u x) (k x)) :=
  Boolean.ite num (u:=fun x => (p x).high.val) (v:=fun x => (p x).low.val)
    (read_bit hw hk) h.high h.low

theorem Data.loader (h : Data C p) (hw : Computes C u) {i : X → Nat} (hi : Number C i) :
    Available C (fun x => Source.loader (p x) (u x) (i x)) :=
  ⟨ifN (hi.inc.lt (((numer C 1).add h.q).add (h.len hw))) hi.inc ((h.q.add (h.len hw)).add (h.len hw)),
      h.bitAt hw (hi.pred.sub h.q),numer C 2⟩

theorem Data.rewind (h : Data C p) (hw : Computes C u) {i j : X → Nat} (hi : Number C i) (hj : Number C j) :
    Available C (fun x => Source.rewind (p x) (u x) (i x) (j x)) :=
  ⟨ifN (hi.equals (((numer C 1).add h.q).add (h.len hw))) ((numer C 1).add h.start)
        hi.pred,hj,numer C 0⟩

theorem Data.rules (h : Data C p) (hw : Computes C u) {i j : X → Nat} (hi : Number C i) (hj : Number C j) :
    Available C (fun x => Source.rules (p x) (u x) (i x) (j x)) := by
  unfold Source.rules
  apply branches (hi.equals (numer C 0))
  · exact ⟨numer C 0,hj,numer C 1⟩
  apply branches (hi.lt ((numer C 1).add h.q)) (h.lookup hi.pred hj)
  exact branches (hi.lt (((numer C 1).add h.q).add (h.len hw))) (h.loader hw hi) (h.rewind hw hi hj)

def view {q a : Nat} (d : Action q a) := Triple.mk d.state.val d.write.val (direction d.move)

theorem bit_correct (T : Program) (w : Bits) (k : Fin (len T w)) :
    bitAt T w k.val = ((T.input w).get k).val := by
  have hh : k.val<w.length := by rw [←input_length T];exact k.isLt
  change bitAt T w k.val = ((T.input w)[k.val]'k.isLt).val
  simp [bitAt,List.getElem?_eq_getElem hh,Program.input]
  split <;> rfl

theorem start_correct (T : Program) (w : Bits) :
    nextInit T w = (loadedOne T w).start.val := by
  change nextInit T w=(code (copyState T.control.spec (len T w) 0)).val
  unfold nextInit copyState
  split
  · simp_all [code]
  · simp_all [backState,code,Table.spec]

theorem report_correct (T : Program) (w : Bits) (i : Fin (count T.q (len T w))) :
    (loadedOne T w).report i=decide (i.val=0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [loadedOne,len] at i ⊢
  rw [report_unique,decide_eq_true_eq,Fin.ext_iff]
  rfl

theorem step_code (T : Program) (w : Bits) (s : State T.q (len T w)) (j : Fin T.a) :
    rules T w (code s).val j.val=view (command T.control.spec (T.input w) s j) := by
  cases s with
  | stopped => rfl
  | machine i =>
    change rules T w (1+i.val) j.val = _
    unfold rules
    rw [ite_eq_right (by omega : ¬1+i.val=0),ite_eq_left (by omega : 1+i.val<1+T.q),
      show 1+i.val-1=i.val by omega,lookup_valid]
    simp only [rowEntry,command]
    cases T.control.spec.transition i j <;> rfl
  | copy i =>
    let k := 1+T.q+i.val
    change rules T w k j.val =
      view ⟨code (copyState T.control.spec (len T w) (i.val+1)),(T.input w).get i,.right⟩
    have h : i.val<len T w := i.isLt
    have he : k=1+T.q+i.val := rfl
    unfold rules
    rw [ite_eq_right (by omega : ¬k=0),ite_eq_right (by omega : ¬k<1+T.q),
      ite_eq_left (by omega : k<1+T.q+len T w),loader,show k-1-T.q=i.val by omega,bit_correct]
    simp only [view,direction,copyState]
    by_cases h' : i.val+1<len T w
    · rw [dite_eq_left h',ite_eq_left (by omega : k+1<1+T.q+len T w)]
      simp [code,k,Nat.add_assoc]
    · have ht : 0<len T w ∧ len T w≤len T w := by omega
      rw [dite_eq_right h',ite_eq_right (by omega : ¬k+1<1+T.q+len T w),backState,dite_eq_left ht]
      simp only [code,Triple.mk.injEq,and_true]
      omega
  | back i =>
    let k := 1+T.q+len T w+i.val
    change rules T w k j.val = view ⟨code (backState T.control.spec (len T w) i.val),j,.left⟩
    have h : i.val<len T w := i.isLt
    have he : k=1+T.q+len T w+i.val := rfl
    unfold rules
    rw [ite_eq_right (by omega : ¬k=0),ite_eq_right (by omega : ¬k<1+T.q),
       ite_eq_right (by omega : ¬k<1+T.q+len T w),rewind]
    simp only [view,direction,backState]
    by_cases h' : i.val=0
    · rw [dite_eq_right (by omega : ¬(0<i.val ∧ i.val≤len T w)),
        ite_eq_left (by omega : k=1+T.q+len T w)]
      rfl
    · rw [dite_eq_left (by omega : 0<i.val ∧ i.val≤len T w),
        ite_eq_right (by omega : ¬k=1+T.q+len T w)]
      simp only [code,Triple.mk.injEq,and_true]
      omega

theorem rules_correct (T : Program) (w : Bits) (i : Fin (count T.q (len T w))) (j : Fin T.a) :
    rules T w i.val j.val=view ((loadedOne T w).transition i j) := by
  simp only [loadedOne,len] at i ⊢
  conv => lhs; arg 3;rw [←code_decode i]
  exact step_code T w (decode i) j

theorem Data.weaken {Y : Type} {D : Context Y} {r : Y → X}
    (h : Data C p) (e : Extends C D r) : Data D (fun y => p (r y)) :=
  ⟨h.q.weaken e,h.a.weaken e,h.start.weaken e,h.blank.weaken e,
    h.low.weaken e,h.high.weaken e,h.entries.weaken e,h.word.weaken e⟩

theorem observed (hx : Data C p) (hw : Computes C u) : Observed C (loaded p u) := by
  refine ⟨hx.count hw,hx.a,(hx.nextInit hw).eq
    (fun x => congrArg num (start_correct (p x) (u x))),hx.blank,?_,?_⟩
  · intro Y D r _ i hi
    exact (hi.equals (numer D 0)).eq
      (fun y => congrArg bit (report_correct (p (r y)) (u (r y)) (i y)).symm)
  · intro Y D r e i j hi hj
    have hrs := (hx.weaken e).rules (hw.weaken e) hi hj
    have he (y : Y) := rules_correct (p (r y)) (u (r y)) (i y) (j y)
    exact ⟨hrs.state.eq (fun y => congrArg (fun z => num z.state) (he y)),
      hrs.write.eq (fun y => congrArg (fun z => num z.write) (he y)),
      hrs.move.eq (fun y => congrArg (fun z => num z.move) (he y))⟩

theorem fixed (T : Program) (hw : Computes C u) :
    Observed C (loaded (fun _ => T) u) := by
  have hx : Data C (fun _ => T) := ⟨numer C _,numer C _,numer C _,numer C _,
    numer C _,numer C _,constant _ _,constant _ _⟩
  exact observed hx hw

/-- The self-input instance, used for diagonalization. -/
theorem ready : SourceOK name :=
  observed (data (Extends.refl _)) (input_value name)

end StopOctal.Effective.Source
