import ShortMulti

set_option autoImplicit false

/-! Exact finite sweeps. A pair of passes over the live columns,
including extension of the right delimiter, uses 2n+3 transitions. -/
namespace FixedOctal.Multi.Machine
open StopOctal Steps Listed Tape Bits
variable (M : Machine)

abbrev Row := Nat → M.Col

def strip (n : Nat) (v : M.Row) (z : Int) : M.Cell :=
  if 0≤z ∧ z<n then some (v z.toNat) else none

def phase (n j : Nat) (a b : M.Row) (z : Int) : M.Cell :=
  M.strip n (fun t => if t<j then a t else b t) z

variable {n j : Nat} {a b : M.Row}

theorem strip_get (h : j<n) : M.strip n a j=some (a j) := by simp [strip,h]

theorem strip_end : M.strip n a n=none := by simp [strip]

theorem phase_get (h : j<n) : M.phase n j a b j=some (b j) := by simp [phase,strip,h]

theorem phase_back (h : j<n) : M.phase n (j+1) a b j=some (a j) := by simp [phase,strip,h]

theorem phase_zero : M.phase n 0 a b=M.strip n b := by funext z;simp [phase,strip]

theorem phase_full : M.phase n n a b=M.strip n a := by
  funext z
  simp only [phase,strip]
  split
  · rw [ite_eq_left (by omega)]
  · rfl

theorem phase_push (h : j<n) :
    put (M.phase n j a b) j (some (a j))=M.phase n (j+1) a b := by
  funext z
  by_cases e : z=(j:Int)
  · subst z;simp only [put,ite_true,M.phase_back h]
  · simp only [put,ite_eq_right e,phase,strip]
    split
    · grind only
    · rfl

theorem phase_pop (h : j<n) :
    put (M.phase n (j+1) a b) j (some (b j))=M.phase n j a b := by
  funext z
  by_cases e : z=(j:Int)
  · subst z;simp only [put,ite_true,M.phase_get h]
  · simp only [put,ite_eq_right e,phase,strip]
    split
    · grind only
    · rfl

theorem strip_grow :
    put (M.strip n a) n (some (a n))=M.strip (n+1) a := by
  funext z
  by_cases e : z=(n:Int)
  · subst z;simp only [put,ite_true,M.strip_get (Nat.lt_succ_self n)]
  · simp only [put,ite_eq_right e,strip]
    grind only

def ready (c : M.Config) (n : Nat) : M.Solo :=
  ⟨M.head c.state,0,M.strip n (M.column c)⟩

def forth (c : M.Config) (u : M.Update) (n j : Nat) : M.Solo :=
  ⟨M.move false u.1 u.2.2 (M.edited c u (j-1)),j,
    M.phase n j (M.pushed c u) (M.column c)⟩

def back (c : M.Config) (u : M.Update) (n j : Nat) : M.Solo :=
  ⟨M.move true u.1 u.2.2 (M.pushed c u j),(j:Int)-1,
    M.phase (n+1) j (M.pushed c u) (M.column (M.commit c u))⟩

variable {c : M.Config} {u : M.Update}

theorem top (h : M.contains c n) :
    ((M.strip n (M.column c) 0).getD M.white)=M.column c 0 := by
  have p := h.1
  simp [strip,p]

theorem halt_here (h : M.contains c n) (e : M.transition c.state (M.read c)=none) :
    Single.step M.cpu (M.ready c n)=none := by
  simp only [Single.step,cpu,ready,head,ctrl,M.top h]
  have t : (fun i => (M.column c 0 i).2)=M.read c := by funext i;simp [column,read]
  simp [t,e]

theorem front_move (h : M.contains c n) (e : M.transition c.state (M.read c)=some u) :
    Single.step M.cpu (M.ready c n)=some (M.forth c u n 1) := by
  unfold ready forth
  apply M.micro (d:=.right) (a:=some (M.pushed c u 0))
  · have t : (fun i => (M.column c 0 i).2)=M.read c := by funext i;simp [column,read]
    simp [head,ctrl,M.top h,t,e,pushed,edited]
  · have p := M.phase_push (a:=M.pushed c u) (b:=M.column c) h.1
    rw [phase_zero] at p
    exact p
  · rfl

theorem forth_move (p : 0<j) (h : j<n) :
    Single.step M.cpu (M.forth c u n j)=some (M.forth c u n (j+1)) := by
  unfold forth
  apply M.micro (d:=.right) (a:=some (M.pushed c u j))
  · rw [M.phase_get h]
    cases j with
    | zero => omega
    | succ j => rfl
  · exact M.phase_push h
  · simp [delta]

theorem at_turn (h : M.contains c n) :
    Single.step M.cpu (M.forth c u n n)=some (M.back c u n (n+1)) := by
  unfold forth back
  rw [M.phase_full,M.phase_full]
  apply M.micro (d:=.stay) (a:=some (M.pushed c u n))
  · rw [M.strip_end,M.pushed_white h _ _ (Nat.le_refl _)]
    have p := h.1
    cases n with
    | zero => omega
    | succ j => simp only [move,ctrl,Nat.add_sub_cancel,pushed,edited,h.2 _ (Nat.le_refl _)]
  · exact M.strip_grow
  · simp [delta]

theorem back_move (h : j≤n) :
    Single.step M.cpu (M.back c u n (j+1))=some (M.back c u n j) := by
  unfold back
  rw [show (↑(j+1:Nat):Int)-1=(j:Int) by omega]
  apply M.micro (d:=.left) (a:=some (M.column (M.commit c u) j))
  · rw [M.phase_back (Nat.lt_succ_of_le h)]
    simp only [move,ctrl,M.commit_column]
  · exact M.phase_pop (Nat.lt_succ_of_le h)
  · rfl

theorem finish (n : Nat) :
    Single.step M.cpu (M.back c u n 0)=some (M.ready (M.commit c u) (n+1)) := by
  unfold back ready
  rw [M.phase_zero]
  apply M.micro (d:=.right) (a:=none)
  · simp [move,strip,ctrl,commit]
  · funext z
    by_cases e : z=(↑(0:Nat):Int)-1
    · subst z;simp [put,strip]
    · simp only [put,ite_eq_right e]
  · rfl

theorem outward (h : M.contains c n) (e : M.transition c.state (M.read c)=some u)
    (p : 0<j) (hj : j≤n) :
    iter (Single.step M.cpu) (M.ready c n) j=some (M.forth c u n j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases s : j=0
    · subst j;exact M.front_move h e
    rw [iter,ih (by omega) (by omega),Option.bind_some]
    exact M.forth_move (by omega) (by omega)

theorem inward (hj : j≤n+1) :
    iter (Single.step M.cpu) (M.back c u n j) j=some (M.back c u n 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_comm j 1,iter_add]
    change (Single.step M.cpu _).bind _ = _
    rw [Nat.add_comm 1 j,M.back_move (by omega),Option.bind_some]
    exact ih (by omega)

theorem full_step {y : M.Config} (h : M.contains c n) (e : M.step c=some y) :
    iter (Single.step M.cpu) (M.ready c n) (2*n+3)=some (M.ready y (n+1)) ∧
      M.contains y (n+1) := by
  unfold step at e
  cases d : M.transition c.state (M.read c) with
  | none => simp [d] at e
  | some u =>
    rw [d,Option.map_some,Option.some.injEq] at e
    subst y
    refine ⟨?_,M.commit_contains h u⟩
    rw [show 2*n+3=n+1+(n+1)+1 by omega,iter,iter_add,iter,
      M.outward h d h.1 (Nat.le_refl _),Option.bind_some,M.at_turn h,Option.bind_some,
      M.inward (Nat.le_refl _),Option.bind_some,M.finish]

#print axioms full_step
end FixedOctal.Multi.Machine

