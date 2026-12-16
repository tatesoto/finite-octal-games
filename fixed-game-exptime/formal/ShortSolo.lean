import ShortSweep

set_option autoImplicit false
set_option maxHeartbeats 600000

/-! An exact clock for all finite runs of the sweep simulation, and
a concrete standard binary-input decider. No clock is precomputed
and no totality assumption on the input machine is required. -/
namespace FixedOctal.Multi
open StopOctal Steps Listed Tape Bits

def slow (m t : Nat) := 1+t*(2*max 1 m+t+2)

theorem slow_succ (m t : Nat) :
    slow m (t+1)=slow m t+(2*(max 1 m+t)+3) := by
  unfold slow
  rw [Nat.succ_mul,show 2*max 1 m+(t+1)+2=2*max 1 m+t+2+1 by omega,
    Nat.mul_succ]
  omega

theorem slow_mono (m : Nat) {t T : Nat} (h : t≤T) : slow m t≤slow m T :=
  Nat.add_le_add_left (Nat.mul_le_mul h (by omega)) _

namespace Machine
variable (M : Machine)

theorem column_input (w : Word) (j : Nat) :
    M.column (M.startAt w) j=(w[j]?.map M.symbol).getD M.white := by
  funext i
  cases h : w[j]? <;> simp [column,startAt,symbol,white,h] <;> grind only

theorem blank_input (w : Word) (z : Int) (h : z<0 ∨ (w.length:Int)≤z) :
    (Single.initial M.cpu w).tape z=none := by
  by_cases e : 0≤z
  · simp [Single.initial,cpu,e,List.getElem?_eq_none (by omega : w.length≤z.toNat)]
  · simp [Single.initial,cpu,e]

theorem inside (w : Word) (z : Int) (h : 0≤z) (k : z<(w.length:Int)) :
    (Single.initial M.cpu w).tape z=some (M.column (M.startAt w) z.toNat) := by
  simp [Single.initial,cpu,h,M.column_input,List.getElem?_eq_getElem (by omega : z.toNat<w.length)]

theorem init_tape (w : Word) :
    put (Single.initial M.cpu w).tape 0
      (some (((Single.initial M.cpu w).tape 0).getD M.white))=
        M.strip (max 1 w.length) (M.column (M.startAt w)) := by
  funext z
  by_cases e : z=0
  · subst z
    simp [put,strip,Single.initial,cpu,M.column_input]
    exact ⟨by omega,by cases w <;> rfl⟩
  · simp only [put,ite_eq_right e,strip]
    split
    · exact M.inside w z (by omega) (by omega)
    · exact M.blank_input w z (by omega)

theorem setup (w : Word) : Single.step M.cpu (Single.initial M.cpu w)=
    some (M.ready (M.startAt w) (max 1 w.length)) := by
  unfold Single.step
  simp only [cpu,Single.initial,ctrl,Option.map_some,Single.act,delta,Int.add_zero]
  exact congrArg some (congrArg (fun t => (⟨M.head M.start,0,t⟩ : M.Solo)) (M.init_tape w))

theorem simulate (w : Word) {c : M.Config} {t : Nat}
    (h : iter M.step (M.startAt w) t=some c) :
    iter (Single.step M.cpu) (Single.initial M.cpu w) (slow w.length t)=
      some (M.ready c (max 1 w.length+t)) ∧ M.contains c (max 1 w.length+t) := by
  induction t generalizing c with
  | zero =>
    cases h
    simp only [Nat.add_zero,slow,Nat.zero_mul]
    exact ⟨M.setup w,M.start_contains w⟩
  | succ t ih =>
    rw [iter] at h
    cases d : iter M.step (M.startAt w) t with
    | none => simp [d] at h
    | some v =>
      rw [d,Option.bind_some] at h
      obtain ⟨u,r⟩ := ih d
      rw [slow_succ,iter_add,u,Option.bind_some]
      exact M.full_step r h

local instance : Listed Move where
  all := [.left,.right,.stay]
  mem v := by cases v <;> decide

local instance : Inhabited Move := ⟨.stay⟩

noncomputable def single : Standard.Decider := by
  letI : Inhabited (Fin M.a) := ⟨M.blank⟩
  classical
  exact ⟨Single.compile M.cpu,fun q => M.label (Listed.decode q)⟩

def Reports {α : Type} (out : M.State → α) (w : Word) (y : α) (n : Nat) : Prop :=
  ∃ t ≤ n, ∃ c, iter M.step (M.startAt w) t=some c ∧
    M.transition c.state (M.read c)=none ∧ out c.state=y

def decodeHead {α : Type} (out : M.State → α) (d : α) : M.Pc → α
  | some (.inl q) => out q
  | _ => d

noncomputable def liftOutput {α : Type} (out : M.State → α) (d : α) :
    Fin M.single.machine.q → α := by
  letI : Inhabited (Fin M.a) := ⟨M.blank⟩
  classical
  exact fun i => M.decodeHead out d (Listed.decode (α:=M.Pc) i)

theorem single_report {α : Type} {out : M.State → α} {w : Word} {b : α} {T : Nat}
    (d₀ : α) (h : M.Reports out w b T) :
    ∃ t ≤ slow w.length T, ∃ c, Partial.run M.single.machine.control.spec
      (M.single.machine.input w) t=some c ∧
      Partial.instruction M.single.machine.control.spec c=none ∧ M.liftOutput out d₀ c.state=b := by
  letI : Inhabited (Fin M.a) := ⟨M.blank⟩
  classical
  obtain ⟨t,ht,c,e,k,d⟩ := h
  obtain ⟨v,r⟩ := M.simulate w e
  let y := M.ready c (max 1 w.length+t)
  refine ⟨_,slow_mono _ ht,Single.pack y,?_,?_,?_⟩
  · change Partial.run (Single.machine M.cpu).table.spec ((Single.compile M.cpu).input w) _ = _
    rw [Partial.table_equiv,partial_iter,Single.packed_init,Single.packed_iter,v]
    rfl
  · have p : Partial.tick (Single.machine M.cpu) (Single.pack y)=none := by
      rw [Single.packed_step,M.halt_here r k]
      rfl
    change Partial.instruction (Single.machine M.cpu).table.spec (Single.pack y)=none
    rw [Partial.table_equiv]
    unfold Partial.tick at p
    cases z : Partial.instruction (Single.machine M.cpu) (Single.pack y)
    · rfl
    · rw [z] at p;contradiction
  · change M.decodeHead out d₀ (Listed.decode (Listed.code y.pc))=b
    rw [Listed.decode_code]
    exact d

theorem single_life {w : Word} {b : Bool} {T : Nat} (h : M.Life w b T) :
    Standard.Life M.single w b (slow w.length T) := by
  have e : M.liftOutput M.report false=M.single.label := by
    letI : Inhabited (Fin M.a) := ⟨M.blank⟩
    classical
    funext i
    change M.decodeHead M.report false (Listed.decode (α:=M.Pc) i) = M.label (Listed.decode (α:=M.Pc) i)
    generalize Listed.decode i = p
    cases p with
    | none => rfl
    | some q => cases q <;> rfl
  have v := M.single_report (out:=M.report) false h
  rw [e] at v
  exact v

#print axioms single_report
#print axioms single_life
end Machine
end FixedOctal.Multi

