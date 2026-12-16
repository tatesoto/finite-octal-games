import StackSimulation

set_option autoImplicit false

/-! Concrete time accounting for the compiled Boolean-stack machine.
A step counts one deterministic Turing transition, including movements,
over the finite alphabet already constructed by StackSimulation. -/
namespace FixedOctal.Timed
open StopOctal Steps Stack Listed

def Within {α : Type} (f : α → Option α) (x y : α) (T : Nat) : Prop :=
  ∃ t ≤ T, iter f x t = some y

def DoneWithin {α : Type} (f : α → Option α) (x : α) (T : Nat) : Prop :=
  ∃ t ≤ T, iter f x t = none

variable {α : Type} {f : α → Option α} {x y z : α} {T U : Nat}

theorem Within.mono (h : Within f x y T) (e : T≤U) : Within f x y U :=
  h.elim fun n h => ⟨n,Nat.le_trans h.1 e,h.2⟩

theorem Within.one (h : f x=some y) : Within f x y 1 := ⟨1,by omega,h⟩

theorem Within.trans (h : Within f x y T) (k : Within f y z U) : Within f x z (T+U) := by
  rcases h with ⟨n,hn,en⟩
  rcases k with ⟨m,hm,em⟩
  exact ⟨n+m,Nat.add_le_add hn hm,(iter_prefix en m).trans em⟩

theorem Within.done (h : Within f x y T) (k : DoneWithin f y U) :
    DoneWithin f x (T+U) := by
  rcases h with ⟨n,hn,en⟩
  rcases k with ⟨m,hm,em⟩
  exact ⟨n+m,Nat.add_le_add hn hm,(iter_prefix en m).trans em⟩

theorem done_exact (h : DoneWithin f x T) : iter f x T=none := by
  obtain ⟨n,hn,h⟩ := h
  rw [← Nat.add_sub_of_le hn,iter_add,h]
  rfl

theorem done_le (h : iter f x T=none) (e : T≤U) : iter f x U=none :=
  done_exact ⟨T,e,h⟩

section Stack

variable {Q R : Type} [DecidableEq R]
variable {M : Program Q R} {r : R} {q q' : Q}

theorem rewind_time (M : Program Q R) (q : Q) (s : Store R) (i : Nat) :
    iter (Single.step (cpu M)) (atPos .rewind q s i) (i+1) =
    some (atPos .scan q s 0) := by
  induction i with
  | zero =>
    change Single.step (cpu M) (atPos .rewind q s 0) = _
    apply micro (d:=.stay) (v:=image s (0:Nat))
    · rw [image_nat]; simp [instr]
    · exact put_same _ _
    · rfl
  | succ i ih =>
    rw [show i+1+1=1+(i+1) by omega,iter_add]
    have h : Single.step (cpu M) (atPos .rewind q s (i+1)) =
        some (atPos .rewind q s i) := by
      apply micro (d:=.left) (v:=image s (i+1:Nat))
      · rw [image_nat]; simp [instr]
      · exact put_same _ _
      · simp [Tape.delta]; omega
    change (Single.step (cpu M) (atPos .rewind q s (i+1))).bind _ = _
    rw [h]
    exact ih

theorem scan_time (M : Program Q R) (q : Q) (s : Store R) (r : R)
    (h : (∃ b t, M.code q=.push r b t) ∨ (∃ e x y, M.code q=.pop r e x y))
    (i : Nat) (hi : i≤(s r).length) :
    iter (Single.step (cpu M)) (atPos .scan q s 0) i=some (atPos .scan q s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter,ih (by omega),Option.bind_some]
    apply micro (d:=.right) (v:=image s i)
    · rcases h with ⟨b,t,h⟩|⟨e,x,y,h⟩ <;>
        simp [instr,h,image_nat,slot_some,show i<(s r).length by omega]
    · exact put_same _ _
    · simp [Tape.delta]

theorem push_time (b : Bool) (h : M.code q=.push r b q') (s : Store R) :
    Within (Single.step (cpu M)) (atPos .scan q s 0)
      (atPos .scan q' (put s r (b::s r)) 0) (2*(s r).length+2) := by
  have scan : Within (Single.step (cpu M)) (atPos .scan q s 0)
      (atPos .scan q s (s r).length) (s r).length :=
    ⟨_,Nat.le_refl _,scan_time M q s r (.inl ⟨b,q',h⟩) _ (Nat.le_refl _)⟩
  have step : Single.step (cpu M) (atPos .scan q s (s r).length) =
      some (atPos .rewind q' (put s r (b::s r)) (s r).length) := by
    apply micro (d:=.stay) (v:=write (image s (s r).length) r (some b))
    · rw [image_nat]; simp [instr,h,slot_some]
    · exact push_tape _ _ _
    · simp [Tape.delta]
  exact ((scan.trans (Within.one step)).trans
    ⟨_,Nat.le_refl _,rewind_time M q' _ (s r).length⟩).mono (by omega)

theorem pop_time {e x y : Q} {b : Bool} {xs : Binary.Bits}
    (h : M.code q=.pop r e x y) (s : Store R) (hs : s r=b::xs) :
    Within (Single.step (cpu M)) (atPos .scan q s 0)
      (atPos .scan (if b then y else x) (put s r xs) 0) (2*(s r).length+2) := by
  have scan : Within (Single.step (cpu M)) (atPos .scan q s 0)
      (atPos .scan q s (xs.length+1)) (xs.length+1) :=
    ⟨_,Nat.le_refl _,scan_time M q s r (.inr ⟨e,x,y,h⟩) _ (by simp [hs])⟩
  have d1 : Single.step (cpu M) (atPos .scan q s (xs.length+1)) =
      some (atPos .take q s xs.length) := by
    apply micro (d:=.left) (v:=image s (xs.length+1:Nat))
    · rw [image_nat]; simp [instr,h,slot_some,hs]
    · exact put_same _ _
    · simp [Tape.delta]; omega
  have d2 : Single.step (cpu M) (atPos .take q s xs.length) =
      some (atPos .rewind (if b then y else x) (put s r xs) xs.length) := by
    apply micro (d:=.stay) (v:=write (image s xs.length) r none)
    · rw [image_nat]; simp [instr,h,slot,hs]
    · exact pop_tape _ _ _ _ hs
    · simp [Tape.delta]
  exact (((scan.trans (Within.one d1)).trans (Within.one d2)).trans
      ⟨_,Nat.le_refl _,rewind_time M _ _ xs.length⟩).mono (by simp [hs];omega)

theorem macro_cost (M : Program Q R) (x y : State Q R) (S : Nat)
    (hs : ∀ r,(x.2 r).length≤S) (h : step M x=some y) :
    Within (Single.step (cpu M)) (represent x) (represent y) (2*S+2) := by
  obtain ⟨q,s⟩ := x
  change act s (M.code q)=some y at h
  cases hc : M.code q with
  | halt => simp [hc,act] at h
  | goto q' =>
    simp only [hc,act,Option.some.injEq] at h
    subst y
    apply Within.mono (T:=1) _ (by omega)
    apply Within.one
    apply micro (d:=.stay) (v:=image s (0:Nat))
    · simp [instr,hc]
    · exact put_same _ _
    · rfl
  | push r b q' =>
    simp only [hc,act,Option.some.injEq] at h
    subst y
    exact (push_time b hc s).mono (by have v : (s r).length≤S := hs r;omega)
  | pop r e z o =>
    cases hd : s r with
    | nil =>
      simp only [hc,act,hd,Option.some.injEq] at h
      subst y
      apply Within.mono (T:=1) _ (by omega)
      apply Within.one
      apply micro (d:=.stay) (v:=image s (0:Nat))
      · rw [image_nat];simp [instr,hc,slot_some,hd]
      · exact put_same _ _
      · rfl
    | cons b xs =>
      simp only [hc,act,hd,Option.some.injEq] at h
      subst y
      exact (pop_time hc s hd).mono (by have v : (s r).length≤S := hs r;omega)

theorem grows (M : Program Q R) {x y : State Q R} (h : step M x=some y)
    (r : R) : (y.2 r).length≤(x.2 r).length+1 := by
  obtain ⟨q,s⟩ := x
  change act s (M.code q)=some y at h
  cases hc : M.code q with
  | halt => simp [hc,act] at h
  | goto q' =>
    simp only [hc,act,Option.some.injEq] at h
    subst y
    simp
  | push k b q' =>
    simp only [hc,act,Option.some.injEq] at h
    subst y
    by_cases e : r=k
    · subst r;simp [put]
    · simp [put,e]
  | pop k e z o =>
    cases hd : s k with
    | nil =>
      simp only [hc,act,hd,Option.some.injEq] at h
      subst y;simp
    | cons b xs =>
      simp only [hc,act,hd,Option.some.injEq] at h
      subst y
      by_cases e : r=k
      · subst r;simp [put,hd];omega
      · simp [put,e]

theorem iter_growth (M : Program Q R) {x y : State Q R} {n : Nat}
    (h : iter (step M) x n=some y) (r : R) :
    (y.2 r).length≤(x.2 r).length+n := by
  induction n generalizing y with
  | zero => cases h; simp
  | succ n ih =>
    rw [iter] at h
    cases e : iter (step M) x n with
    | none => simp [e] at h
    | some z =>
      simp only [e,Option.bind_some] at h
      have a := grows M h r
      have b := ih e
      omega

theorem run_time (M : Program Q R) {x y : State Q R} {n S : Nat}
    (h : iter (step M) x n=some y) (hs : ∀ r,(x.2 r).length≤S) :
    Within (Single.step (cpu M)) (represent x) (represent y) (n*(2*(S+n)+2)) := by
  induction n generalizing y with
  | zero =>
    cases h
    exact ⟨0,by simp,rfl⟩
  | succ n ih =>
    rw [iter] at h
    cases e : iter (step M) x n with
    | none => simp [e] at h
    | some z =>
      simp only [e,Option.bind_some] at h
      have s : ∀ r,(z.2 r).length≤S+n := fun r =>
        Nat.le_trans (iter_growth M e r) (Nat.add_le_add_right (hs r) n)
      have a := ih e
      have b := macro_cost M z y (S+n) s h
      rw [Nat.succ_mul]
      apply (a.trans b).mono
      have c : 2*(S+n)+2≤2*(S+(n+1))+2 := by omega
      exact Nat.add_le_add (Nat.mul_le_mul_left _ c) c

theorem time_on_input (M : Program Q R) (w : Binary.Bits)
    {n : Nat} {y : State Q R} (h : iter (step M) (initial M w) n=some y) :
    Within (Single.step (cpu M)) (Single.initial (cpu M) w) (represent y)
      (1+n*(2*(w.length+n)+2)) := by
  refine (Within.one (initialize_step M w)).trans (run_time M h (fun r => ?_))
  by_cases e : r=M.input <;> simp [initial,load,put,e]

variable [Listed Q] [DecidableEq Q] [Listed R]

/-- The finite binary-input transition table, not an abstract evaluator,
has the same polynomial bound. -/
theorem compiled_time (M : Program Q R) (w : Binary.Bits)
    {n : Nat} {y : State Q R} (h : iter (step M) (initial M w) n=some y)
    (terminal : step M y=none) :
    let P := compile M
    let spec := Single.machine (cpu M)
    Partial.run spec (P.input w) (2+n*(2*(w.length+n)+2)) = none := by
  change Partial.run (Single.machine (cpu M)) ((Single.compile (cpu M)).input w) _ = none
  rw [Steps.partial_iter (Single.machine (cpu M)) (Single.compile (cpu M) |>.input w),
    Single.packed_init]
  obtain ⟨m,hm,he⟩ := time_on_input M w h
  have hn : Single.step (cpu M) (represent y)=none := macro_halt M y terminal
  have hl := iter_prefix he 1
  have gone : iter (Single.step (cpu M)) (Single.initial (cpu M) w) (m+1)=none := by
    rw [hl];exact hn
  rw [Single.packed_iter,done_le gone (by omega)]
  rfl

end Stack
end FixedOctal.Timed

