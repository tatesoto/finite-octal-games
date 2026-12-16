import MovingFeedScan

/-! A clean transducer step keeps both input tracks intact. The undefined
transition is replaced by one visit to an output state, never a multi-tick
pulse. Returning to the origin is certified by Transducer.Writes. -/
namespace Moving.Feed
open StopOctal Binary Listed Moving.Serial

variable (T : Program) (L n : Nat)

theorem write_one (c : Tape.Config T.q T.a) (d : Tape.Action T.q T.a) :
    put (zip T L (n+1) c.tape) c.head (d.write,mark L (n+1) c.head) =
      zip T L (n+1) (Partial.execute c d).tape := by
  funext i
  by_cases e : i=c.head
  · subst i;simp [put,zip,Partial.execute]
  · simp [put,zip,Partial.execute,e]

theorem core_step {c d : Tape.Config T.q T.a}
    (he : Partial.tick T.control.spec c=some d) :
    step T (core T L n c)=core T L n d := by
  rw [Partial.tick,Option.map_eq_some_iff] at he
  obtain ⟨u,hu,rfl⟩ := he
  have x : instruction T (clock n,.cpu c.state) (zip T L (n+1) c.tape c.head)=
      ((clock n,.cpu u.state),(u.write,mark L (n+1) c.head),u.move) := by
    unfold Partial.instruction at hu
    simp only [zip,instruction,hu]
  change Single.act (core T L n c)
    (instruction T (clock n,.cpu c.state) (zip T L (n+1) c.tape c.head))=_
  rw [x,Single.act]
  change Single.Conf.mk _ _ (put (zip T L (n+1) c.tape) c.head
    (u.write,mark L (n+1) c.head))=_
  rw [write_one]
  rfl

theorem core_path {w : Bits} {i : Nat} {c : Tape.Config T.q T.a}
    (e : Partial.run T.control.spec (T.input w) i=some c) :
    Arc (core T L n (Partial.initial T.control.spec (T.input w))) (core T L n c) := by
  induction i generalizing c with
  | zero =>
    rw [Partial.run,Option.some.injEq] at e
    subst c
    exact Arc.same _
  | succ i ih =>
    rw [Partial.run] at e
    cases h : Partial.run T.control.spec (T.input w) i with
    | none => simp [h] at e
    | some d =>
      rw [h,Option.bind_some] at e
      exact (ih h).trans (Arc.one (fun _ => rfl) (core_step T L n e))

variable (P : Pulse)

def hold (n : Nat) : Fin T.a :=
  if n=0 then T.control.spec.blank else Transducer.symbol T (fires P (word L n))

def launch (n : Nat) := search T L n (ready T (word L n) (hold T L P n)) 0

def tell (n : Nat) : Config T :=
  ⟨(clock n,.tell (fires P (word L (n+1)))),0,
    zip T L (n+1) (setup T (result P (word L (n+1))))⟩

theorem launch_zero : launch T L P 0=start T L := by
  simp only [launch,hold,ite_true,word,blanks]
  rfl

theorem tell_step : step T (tell T L P n)=launch T L P (n+1) := by
  unfold launch hold
  rw [ite_eq_right (by omega),put_cons]
  apply passive T _ _ _ _ _ .stay
  · simp only [instruction,clock_succ]
  · rfl

theorem report_at (j : Fin 3) :
    signal T j (tell T L P n).pc=report P L j n := by
  simp only [tell,signal,clock_colour,report]

variable {T L P}

theorem announced (hc : Transducer.Clean T)
    {c : Tape.Config T.q T.a} (u : Partial.instruction T.control.spec c=none)
    (he : c.head=0) (hw : c.tape=setup T (result P (word L (n+1)))) :
    step T (core T L n c)=tell T L P n := by
  have fs : c.tape c.head=Transducer.symbol T (fires P (word L (n+1))) := by
    rw [he,hw,setup,Transducer.input_tape]
    simp [result]
  have v : decide (c.tape c.head=T.high)=fires P (word L (n+1)) := by
    rw [fs]
    cases fires P (word L (n+1)) <;> simp [Transducer.symbol,hc.1]
  have hc' : instruction T (clock n,.cpu c.state) (zip T L (n+1) c.tape c.head)=
      ((clock n,.tell (fires P (word L (n+1)))),zip T L (n+1) c.tape c.head,.stay) := by
    unfold Partial.instruction at u
    simp only [zip,instruction,u]
    exact congrArg (fun z => ((clock n, Mode.tell z), (c.tape c.head,mark L (n+1) c.head),Tape.Move.stay)) v
  unfold core tell
  rw [←hw]
  exact passive T _ _ _ _ _ .stay hc' (by simp [Tape.delta,he])

theorem rounds (h : Transducer.Clean T) (proc : ∀ w, Transducer.Writes T w (result P w)) :
    Arc (launch T L P n) (tell T L P n) := by
  obtain ⟨i,c,hc,u,e,z⟩ := proc (word L (n+1))
  exact (begin_round T L n _).trans ((core_path T L n hc).trans
    (Arc.one (fun _ => rfl) (announced n h u e z)))

end Moving.Feed
