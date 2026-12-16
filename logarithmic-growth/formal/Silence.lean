import Shadow

/-! The blocked machine rules out all nuisance pulse visits, including
during right scans, left rewinds, and the blocks computing the test. -/
namespace StopOctal.Second
open Binary Effective Assembler Steps Listed

variable {B : Block} {w : Bits} {f : Nat → Bool}

/-- An exact pointwise equality, not merely equality at stage boundaries. -/
theorem single_discrepancy (B : Block) (c : Cfg B) :
    micro B false c=if c.pc=flagged B then none else micro B true c := by
  obtain ⟨⟨p,i⟩,x,t⟩ := c
  by_cases hi : i=flag B
  · subst i
    have h0 : (finite B false).code (flag B)=.halt := by rw [finite_code];simp
    have h1 : (finite B true).code (flag B)=.goto (tick B) := rfl
    cases p <;> simp [micro,cpu,Stack.cpu,Stack.instr,Single.step,flagged,h0,h1]
  · have he : (finite B false).code i=(finite B true).code i := by rw [finite_code];simp [hi]
    cases p <;> simp [micro,cpu,Stack.cpu,Stack.instr,Single.step,flagged,hi,he]

theorem blocked_continues (h : Ready B w f) {N : Nat} (hn : ∀ n, N≤n → f n=false)
    {s : State B} (hs : Models B (atStage B w N) s) :
    ¬Stops (micro B false) (Stack.represent s) := by
  have atLeast (m : Nat) :
      ∃ u : State B, Models B (atStage B w (N+m)) u ∧ ∃ t, m≤t ∧
        iter (micro B false) (Stack.represent s) t=some (Stack.represent u) := by
    induction m with
    | zero => exact ⟨s,hs,0,Nat.le_refl _,rfl⟩
    | succ m ih =>
      obtain ⟨v,hv,t,ht,ht'⟩ := ih
      obtain ⟨u,hu,d,hd,hd'⟩ := lift_jump hv (quiet_step h (N+m) (hn _ (by omega)))
      exact ⟨u,hu,t+d,by omega,(iter_prefix ht' d).trans hd'⟩
  rintro ⟨m,hm⟩
  obtain ⟨_,_,t,ht,ht'⟩ := atLeast m
  exact Nat.not_lt_of_ge ht (suffix ht' hm).1

theorem cannot_visit {x y : Cfg B} (h : ¬Stops (micro B false) x)
    {n : Nat} (hxy : iter (micro B true) x n=some y) :
    ¬Stops (micro B false) y ∧ y.pc≠flagged B := by
  induction n generalizing y with
  | zero =>
    cases hxy
    exact ⟨h,fun he => h (Stops.now (by rw [single_discrepancy,ite_eq_left he]))⟩
  | succ n ih =>
    rw [iter] at hxy
    cases he : iter (micro B true) x n with
    | none => rw [he] at hxy;cases hxy
    | some v =>
      rw [he] at hxy
      obtain ⟨h0,h1⟩ := ih he
      have hv : micro B false v=some y := by
        rw [single_discrepancy,ite_eq_right h1]
        exact hxy
      have hy : ¬Stops (micro B false) y :=
        fun hs => h0 ((Jump.one hv).reach.stops_iff.mpr hs)
      exact ⟨hy,fun e => hy (Stops.now (by rw [single_discrepancy,ite_eq_left e]))⟩

def seen (B : Block) (w : Bits) (t : Nat) : Bool :=
  ((iter (micro B true) (start B w) t).map (fun c => decide (c.pc=flagged B))).getD false

theorem seen_iff (h : Ready B w f) : Quiet (seen B w) ↔ Quiet f := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,fun n hn => Bool.eq_false_iff.mpr (fun hf => ?_)⟩
    obtain ⟨t,ht,c,he,hc⟩ := later_signal h n hf
    have hh := hi t (by omega)
    simp [seen,he,hc] at hh
  · rintro ⟨N,hn⟩
    obtain ⟨s,hs,t,_,ht⟩ := late_stage h N
    have hb := blocked_continues h hn hs
    refine ⟨t,fun m hm => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    unfold seen
    rw [iter_prefix ht]
    cases he : iter (micro B true) (Stack.represent s) d with
    | none => rfl
    | some c => simp [(cannot_visit hb he).2]

end StopOctal.Second
