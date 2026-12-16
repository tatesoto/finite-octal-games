import StackCPU

/-! Every instruction of a finite stack machine is a nonempty, finite
piece of an ordinary one-head computation. No assumption of termination
of the emulated stack program is used. -/
namespace StopOctal.Stack
open StopOctal.Steps StopOctal.Listed

variable {Q R : Type} [DecidableEq R] {M : Program Q R} {p p' : Phase}
variable {q q' : Q} {s t : Store R} {r : R} {i j : Nat}
variable {v : Cell R} {d : Tape.Move}

theorem micro
    (h : instr M (p,q) (image s i) = some ((p',q'),v,d))
    (ht : put (image s) (i:Int) v = image t)
    (hi : (i:Int)+Tape.delta d=j) :
    Single.step (cpu M) (atPos p q s i) = some (atPos p' q' t j) := by
  change (instr M (p,q) (image s i)).map _ = _
  rw [h]
  simp only [Option.map_some,Single.act,atPos,ht,hi]

theorem rewind (M : Program Q R) (q : Q) (s : Store R) (i : Nat) :
    Jump (Single.step (cpu M)) (atPos .rewind q s i) (atPos .scan q s 0) := by
  induction i with
  | zero =>
    apply Jump.one
    apply micro (d:=.stay) (v:=image s (0:Nat))
    · rw [image_nat]; simp [instr]
    · exact put_same _ _
    · rfl
  | succ i ih =>
    apply Reach.jump _ ih
    apply Jump.reach
    apply Jump.one
    apply micro (d:=.left) (v:=image s (i+1:Nat))
    · rw [image_nat]; simp [instr]
    · exact put_same _ _
    · simp [Tape.delta]; omega

theorem scan (M : Program Q R) (q : Q) (s : Store R) (r : R)
    (h : (∃ b t, M.code q=.push r b t) ∨ (∃ e x y, M.code q=.pop r e x y))
    (i : Nat) (hi : i≤(s r).length) :
    Reach (Single.step (cpu M)) (atPos .scan q s 0) (atPos .scan q s i) := by
  induction i with
  | zero => exact Reach.refl _ _
  | succ i ih =>
    apply (ih (by omega)).trans
    apply Jump.reach
    apply Jump.one
    apply micro (d:=.right) (v:=image s i)
    · rcases h with ⟨b,t,h⟩|⟨e,x,y,h⟩ <;>
        simp [instr,h,image_nat,slot_some,show i<(s r).length by omega]
    · exact put_same _ _
    · simp [Tape.delta]

theorem goto_run (h : M.code q=.goto q') (s : Store R) :
    Jump (Single.step (cpu M)) (atPos .scan q s 0) (atPos .scan q' s 0) := by
  apply Jump.one
  apply micro (d:=.stay) (v:=image s (0:Nat))
  · simp [instr,h]
  · exact put_same _ _
  · rfl

theorem push_run (b : Bool) (h : M.code q=.push r b q') (s : Store R) :
    Jump (Single.step (cpu M)) (atPos .scan q s 0)
      (atPos .scan q' (put s r (b::s r)) 0) := by
  apply (scan M q s r (.inl ⟨b,q',h⟩) _ (Nat.le_refl _)).jump
  apply Reach.jump _ (rewind M q' _ (s r).length)
  apply Jump.reach
  apply Jump.one
  apply micro (d:=.stay) (v:=write (image s (s r).length) r (some b))
  · rw [image_nat]
    simp [instr,h,slot_some]
  · exact push_tape _ _ _
  · simp [Tape.delta]

theorem empty_run {e x y : Q} (h : M.code q=.pop r e x y) (hs : s r=[]) :
    Jump (Single.step (cpu M)) (atPos .scan q s 0) (atPos .scan e s 0) := by
  apply Jump.one
  apply micro (d:=.stay) (v:=image s (0:Nat))
  · rw [image_nat]
    simp [instr,h,slot_some,hs]
  · exact put_same _ _
  · rfl

theorem pop_run {e x y : Q} {b : Bool} {xs : Binary.Bits}
    (h : M.code q=.pop r e x y) (hs : s r=b::xs) :
    Jump (Single.step (cpu M)) (atPos .scan q s 0)
      (atPos .scan (if b then y else x) (put s r xs) 0) := by
  apply (scan M q s r (.inr ⟨e,x,y,h⟩) (xs.length+1) (by simp [hs])).jump
  apply Reach.jump _ (rewind M _ _ xs.length)
  apply Reach.trans (y:=atPos .take q s xs.length)
  · apply Jump.reach
    apply Jump.one
    apply micro (d:=.left) (v:=image s (xs.length+1:Nat))
    · rw [image_nat]
      simp [instr,h,slot_some,hs]
    · exact put_same _ _
    · simp [Tape.delta];omega
  · apply Jump.reach
    apply Jump.one
    apply micro (d:=.stay) (v:=write (image s xs.length) r none)
    · rw [image_nat]
      simp [instr,h,slot,hs]
    · exact pop_tape _ _ _ _ hs
    · simp [Tape.delta]

theorem macro_halt (M : Program Q R) (x : State Q R) (h : step M x=none) :
    Single.step (cpu M) (represent x)=none := by
  obtain ⟨q,s⟩ := x
  cases hc : M.code q with
  | halt => simp [Single.step,cpu,instr,represent,atPos,hc]
  | goto q' => simp [step,hc,act] at h
  | push r b q' => simp [step,hc,act] at h
  | pop r e x y => cases hs : s r <;> simp [step,hc,act,hs] at h

theorem macro_step (M : Program Q R) (x y : State Q R) (h : step M x=some y) :
    Jump (Single.step (cpu M)) (represent x) (represent y) := by
  obtain ⟨q,s⟩ := x
  change act s (M.code q)=some y at h
  cases hc : M.code q with
  | halt => simp [hc,act] at h
  | goto q' =>
    simp only [hc,act,Option.some.injEq] at h
    subst y
    exact goto_run hc s
  | push r b q' =>
    simp only [hc,act,Option.some.injEq] at h
    subst y
    exact push_run b hc s
  | pop r e z o =>
    cases hs : s r with
    | nil =>
      simp only [hc,act,hs,Option.some.injEq] at h
      subst y
      exact empty_run hc hs
    | cons b xs =>
      simp only [hc,act,hs,Option.some.injEq] at h
      subst y
      exact pop_run hc hs

theorem cpu_correct (M : Program Q R) (w : Binary.Bits) :
    Stops (Single.step (cpu M)) (Single.initial (cpu M) w) ↔ Accepts M w := by
  rw [(Jump.one (initialize_step M w)).reach.stops_iff]
  apply Steps.simulation (step M) _ (fun x y => y=represent x)
  · rintro x _ rfl h
    exact Steps.Stops.now (macro_halt M x h)
  · rintro x y _ rfl h
    exact ⟨_,macro_step M x y h,rfl⟩
  · rfl

variable [Listed Q] [DecidableEq Q] [Listed R]

def compile (M : Program Q R) : Binary.Program := Single.compile (cpu M)

theorem compile_correct (M : Program Q R) (w : Binary.Bits) :
    Binary.Accepts (compile M) w ↔ Accepts M w :=
  (Single.correct (cpu M) w).trans (cpu_correct M w)

end StopOctal.Stack


