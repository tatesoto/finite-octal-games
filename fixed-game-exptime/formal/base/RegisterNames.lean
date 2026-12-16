import StackSimulation

/-!
Only finitely many registers can be named by a finite-control program,
even when its assembler uses natural numbers as register labels.
Projection preserves every used register through push and pop, and
therefore preserves and reflects termination.
-/
namespace StopOctal.Stack
open StopOctal.Listed StopOctal.Steps

variable {Q R S : Type}

def Command.mapReg (f : R → S) : Command Q R → Command Q S
  | .halt => .halt
  | .goto q => .goto q
  | .push r b q => .push (f r) b q
  | .pop r e x y => .pop (f r) e x y

def Command.reg (d : R) : Command Q R → R
  | .halt | .goto _ => d
  | .push r .. | .pop r .. => r

variable [Listed Q] [DecidableEq R] (M : Program Q R)

def used := M.input :: (all (α:=Q)).map (fun q => (M.code q).reg M.input)
abbrev Reg := Fin (used M).length

omit [DecidableEq R] in
theorem input_used : M.input ∈ used M := List.mem_cons_self

omit [DecidableEq R] in
theorem reg_used (q : Q) : (M.code q).reg M.input ∈ used M :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,mem _,rfl⟩)

def register (r : R) : Reg M :=
  if h : r∈used M then ⟨(used M).idxOf r,List.idxOf_lt_length_iff.mpr h⟩
  else ⟨0,by simp [used]⟩

theorem index_read {r : R} (hr : r∈used M) :
    (used M).get (register M r)=r := by
  rw [register,dite_eq_left hr]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hr)

theorem index_inj {i r : R} (hi : i∈used M) (hr : r∈used M) :
    register M i=register M r ↔ i=r := by
  constructor
  · intro h
    exact (index_read M hi).symm.trans ((congrArg (used M).get h).trans (index_read M hr))
  · exact congrArg _

def compress : Program Q (Reg M) where
  start := M.start
  code q := (M.code q).mapReg (register M)
  input := register M M.input

def Agree (s : Store R) (t : Store (Reg M)) :=
  ∀ i∈used M, t (register M i)=s i

def Rel (x : State Q R) (y : State Q (Reg M)) :=
  x.1=y.1 ∧ Agree M x.2 y.2

theorem Agree.write {s : Store R} {t : Store (Reg M)} (h : Agree M s t)
    {r : R} (hr : r∈used M) (w : Binary.Bits) :
    Agree M (put s r w) (put t (register M r) w) := by
  intro i hi
  simp only [put,index_inj M hi hr,h i hi]

theorem rel_initial (w : Binary.Bits) :
    Rel M (initial M w) (initial (compress M) w) := by
  refine ⟨rfl,?_⟩
  exact Agree.write M (s:=fun _ => []) (t:=fun _ => []) (fun _ _ => rfl)
    (input_used M) w.reverse

theorem compress_none (x : State Q R) (y : State Q (Reg M)) (h : Rel M x y)
    (hn : step M x=none) : step (compress M) y=none := by
  obtain ⟨q,s⟩ := x
  obtain ⟨u,t⟩ := y
  have he : q=u := h.1
  subst u
  change act s (M.code q)=none at hn
  cases hc : M.code q with
  | halt => simp [step,compress,hc,Command.mapReg,act]
  | goto _ | push _ _ _ => simp [hc,act] at hn
  | pop r e z o => cases hs : s r <;> simp [hc,act,hs] at hn

theorem compress_some (x y : State Q R) (u : State Q (Reg M)) (h : Rel M x u)
    (hs : step M x=some y) :
    ∃ v, step (compress M) u=some v ∧ Rel M y v := by
  obtain ⟨q,s⟩ := x
  obtain ⟨p,t⟩ := u
  have he : q=p := h.1
  subst p
  have ha : Agree M s t := h.2
  have hr := reg_used M q
  change act s (M.code q)=some y at hs
  change ∃ v, act t ((M.code q).mapReg (register M))=some v ∧ _
  cases hc : M.code q with
  | halt => simp [hc,act] at hs
  | goto z =>
    simp only [hc,act,Option.some.injEq] at hs
    subst y
    exact ⟨_,rfl,rfl,ha⟩
  | push r b z =>
    simp only [hc,act,Option.some.injEq] at hs
    subst y
    rw [hc,Command.reg] at hr
    rw [Command.mapReg,act,ha r hr]
    exact ⟨_,rfl,rfl,Agree.write M ha hr _⟩
  | pop r e z o =>
    rw [hc,Command.reg] at hr
    rw [Command.mapReg,act,ha r hr]
    cases hc' : s r with
    | nil =>
      simp only [hc,act,hc',Option.some.injEq] at hs
      subst y
      exact ⟨_,rfl,rfl,ha⟩
    | cons b xs =>
      simp only [hc,act,hc',Option.some.injEq] at hs
      subst y
      exact ⟨_,rfl,rfl,Agree.write M ha hr _⟩

theorem compressed (w : Binary.Bits) : Accepts (compress M) w ↔ Accepts M w := by
  apply simulation (step M) (step (compress M)) (Rel M)
  · exact fun _ _ h hn => Stops.now (compress_none M _ _ h hn)
  · intro x y s h he
    obtain ⟨v,hv,hr⟩ := compress_some M x y s h he
    exact ⟨v,Jump.one hv,hr⟩
  · exact rel_initial _ _

variable [DecidableEq Q]

def assemble : Binary.Program := compile (compress M)

theorem assembled (w : Binary.Bits) : Binary.Accepts (assemble M) w ↔ Accepts M w :=
  (compile_correct (compress M) w).trans (compressed M w)

end StopOctal.Stack


