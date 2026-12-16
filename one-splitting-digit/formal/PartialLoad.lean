import PartialCode

/-!
Exact ordinary blank-start loading and rewinding.  The two extra phases
each last precisely the input length, and neither can raise a report.
-/
namespace StopOctal.Partial
open StopOctal.Tape

variable {q a : Nat}

def embedded (L : Nat) (c : Config q a) : Config (count q L) a :=
  ⟨code (.machine c.state),c.head,c.tape⟩

def front (P : Spec q a) (u : List (Fin a)) (k : Nat) : Config (count q u.length) a :=
  ⟨code (copyState P u.length k),k,loaded P u k⟩

def back (P : Spec q a) (u : List (Fin a)) (k : Nat) : Config (count q u.length) a :=
  ⟨code (backState P u.length k),k,loaded P u u.length⟩

theorem load_step (P : Spec q a) (u : List (Fin a)) (k : Nat) (hk : k<u.length) :
    (fun x => if x=(k:Int) then u.get ⟨k,hk⟩ else loaded P u k x) =
    loaded P u (k+1) := by
  funext x
  by_cases he : x=(k:Int)
  · subst x
    simp [loaded,List.get_eq_getElem,List.getElem?_eq_getElem hk]
    omega
  · have hiff : (0≤x ∧ x<((k+1:Nat):Int)) ↔ (0≤x ∧ x<(k:Int)) := by omega
    simp only [he,↓reduceIte,loaded,hiff]

theorem front_step (P : Spec q a) (u : List (Fin a)) (k : Nat) (hk : k<u.length) :
    advance (compile P u) (front P u k) = front P u (k+1) := by
  have h : copyState P u.length k = .copy ⟨k,hk⟩ := by simp [copyState,hk]
  simp only [advance,action,front,h,transition_code,command,delta,load_step P u k hk]
  simp

theorem front_run (P : Spec q a) (u : List (Fin a)) (k : Nat) (hk : k≤u.length) :
    Tape.run (compile P u) k = front P u k := by
  induction k with
  | zero =>
    simp [Tape.run,Tape.initial,compile,front]
    funext i
    simp [loaded,show ¬(0≤i ∧ i<(0:Int)) by omega]
  | succ k ih =>
    rw [Tape.run,ih (by omega),front_step P u k (by omega)]

theorem unchanged (tape : Int → Fin a) (i : Int) :
    (fun z => if z=i then tape i else tape z)=tape := by
  funext z
  by_cases h : z=i <;> simp [h]

theorem back_step (P : Spec q a) (u : List (Fin a)) (k : Nat)
    (hk : 0<k ∧ k≤u.length) :
    advance (compile P u) (back P u k) = back P u (k-1) := by
  have h : backState P u.length k = .back ⟨k-1,by omega⟩ := by simp [backState,hk]
  simp only [advance,action,back,h,transition_code,command,delta,unchanged]
  simp
  omega

theorem back_run (P : Spec q a) (u : List (Fin a)) (t : Nat) (ht : t≤u.length) :
    Tape.run (compile P u) (u.length+t) = back P u (u.length-t) := by
  induction t with
  | zero =>
    rw [Nat.add_zero,Nat.sub_zero,front_run P u u.length (Nat.le_refl _)]
    simp [front,copyState,back]
  | succ t ih =>
    rw [← Nat.add_assoc,Tape.run,ih (by omega),back_step P u (u.length-t) (by omega),
      Nat.sub_sub]

theorem initialized (P : Spec q a) (u : List (Fin a)) :
    Tape.run (compile P u) (2*u.length) = embedded u.length (initial P u) := by
  rw [Nat.two_mul,back_run P u u.length (Nat.le_refl _)]
  simp [back,backState,embedded,initial]

theorem backState_no_report (P : Spec q a) (L k : Nat) :
    isStopped (backState P L k) = false := by
  unfold backState
  split <;> rfl

theorem copyState_no_report (P : Spec q a) (L k : Nat) :
    isStopped (copyState P L k) = false := by
  unfold copyState
  split
  · rfl
  · exact backState_no_report P L L

/-- Includes the first simulation instant, before the first input
instruction is tested. In particular a missing initial transition
reports at 2L+1, not during the load. -/
theorem no_initial_report (P : Spec q a) (u : List (Fin a)) (t : Nat) (ht : t≤2*u.length) :
    (compile P u).report (Tape.run (compile P u) t).state = false := by
  by_cases h : t≤u.length
  · rw [front_run P u t h]
    exact (report_code _ _ _).trans (copyState_no_report P u.length t)
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show u.length≤t by omega)
    rw [hj,back_run P u j (by omega)]
    exact (report_code _ _ _).trans (backState_no_report P u.length (u.length-j))

end StopOctal.Partial


