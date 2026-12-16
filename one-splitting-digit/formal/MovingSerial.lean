import MovingReadout

/-! Serial realization of a plan at the level of effective streams.
Each round has three distinct ticks: pay at most one record, pay at
most one deletion, then test whether to halt. After the halt tick all
later ticks are inactive. This is not yet the stack/circuit compilation. -/
namespace Moving.Serial
open StopOctal Binary Effective

def paid (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if paid f n < f n then paid f n+1 else paid f n

def pay (f : Counter) (w : Bits) (n : Nat) := decide (paid (f.fn w) n < f.fn w n)

theorem paid_ready (f : Counter) : Ready (fun w => paid (f.fn w)) := by
  intro X C w n hw hn
  apply Ground.rec_number hn (fun x => paid (f.fn (w x)))
    (fun x i z => if z<f.fn (w x) i then z+1 else z) (numer _ 0)
  · intro r _
    have hz : Number (C.extend (prodCode num num) r) (fun y => y.2.2) := current_value C num r
    have h1 := f.ready (hw.lift (prodCode num num) r) (current_count C num r)
    exact Ground.select_nat (hz.lt h1) hz.inc hz
  · intro x i;rfl

theorem pay_ready (f : Counter) : Checks (pay f) :=
  fun hw hn => (paid_ready f hw hn).lt (f.ready hw hn)

theorem paid_eq (f : Counter) (w : Bits) (n : Nat) :
    hits (pay f w) n=paid (f.fn w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hits,ih,paid]
    unfold pay
    simp only [decide_eq_true_eq]
    split <;> simp

theorem no_overshoot {f : Nat → Nat} (h : Rising f) (n : Nat) : paid f n ≤ f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := h (show n≤n+1 by omega)
    rw [paid]
    split <;> omega

theorem paid_rising (f : Nat → Nat) : Rising (paid f) := by
  intro i j hij
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [←Nat.add_assoc,paid];split <;> omega

theorem catches {f : Nat → Nat} (h : Rising f) (i : Nat) :
    f i ≤ paid f (i+f i) := by
  have aux (r : Nat) : f i ≤ paid f (i+r) ∨ r≤paid f (i+r) := by
    induction r with
    | zero => exact .inr (Nat.zero_le _)
    | succ r ih =>
      have hle := h (Nat.le_add_right i r)
      rw [←Nat.add_assoc,paid]
      split <;> omega
  exact (aux _).elim id id

theorem exact_pay (f : Counter) (w : Bits) :
    size (fun n => pay f w n=true)=f.total w := by
  rw [←Hits.exact_count,funext (paid_eq f w)]
  apply Count.ext
  intro k
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,Nat.le_trans hn (no_overshoot (f.mono w) _)⟩
  · rintro ⟨n,hn⟩
    exact ⟨_,Nat.le_trans hn (catches (f.mono w) n)⟩

def settled (f : Counter) (w : Bits) (n : Nat) :=
  decide (paid (f.fn w) (n+1)=f.fn w n)
def done (P : Plan) (w : Bits) (n : Nat) :=
  reached P.stop w n && settled P.U w n && settled P.V w n
def quit (P : Plan) (w : Bits) (n : Nat) :=
  done P w n && !(decide (0<n) && done P w (n-1))

theorem settled_check (f : Counter) : Checks (settled f) :=
  fun hw hn => (paid_ready f hw hn.inc).equals (f.ready hw hn)
theorem done_check (P : Plan) : Checks (done P) :=
  fun hw hn => ((reached_check P.check hw hn).conj
    (settled_check P.U hw hn)).conj (settled_check P.V hw hn)
theorem quit_check (P : Plan) : Checks (quit P) :=
  fun hw hn => (done_check P hw hn).conj
    (hn.positive.conj (done_check P hw hn.pred)).neg

variable {w : Bits} {i j : Nat} {P : Plan}

theorem stable (he : reached P.stop w i=true) (hij : i≤j) :
    P.U.fn w j=P.U.fn w i ∧ P.V.fn w j=P.V.fn w i := by
  have e : cut P.stop w j=cut P.stop w i := Cut.stays he hij
  exact ⟨congrArg (P.records.fn w) e,congrArg (P.deletions.fn w) e⟩

theorem settled_after {f : Counter} (e : ∀ n, i≤n → f.fn w n=f.fn w i)
    (h : settled f w i=true) (hij : i≤j) : settled f w j=true := by
  have hb := no_overshoot (f.mono w) (j+1)
  rw [e (j+1) (by omega)] at hb
  have hm := paid_rising (f.fn w) (show i+1≤j+1 by omega)
  have hi : paid (f.fn w) (i+1)=f.fn w i := of_decide_eq_true h
  rw [settled,e j hij]
  exact decide_eq_true (by omega)

theorem done_after (h : done P w i=true) (hij : i≤j) : done P w j=true := by
  obtain ⟨⟨he,hu⟩,hv⟩ := (show (reached P.stop w i=true ∧ settled P.U w i=true)
    ∧ settled P.V w i=true from by simpa only [done,Bool.and_eq_true] using h)
  simp only [done,Bool.and_eq_true]
  exact ⟨⟨by unfold reached;rw [Cut.stays he hij];exact he,
    settled_after (fun _ hn => (stable he hn).1) hu hij⟩,
    settled_after (fun _ hn => (stable he hn).2) hv hij⟩

theorem no_pay {f : Counter} (e : ∀ n, i≤n → f.fn w n=f.fn w i)
    (h : settled f w i=true) (hij : i<j) : pay f w j=false := by
  have hm := paid_rising (f.fn w) (show i+1≤j by omega)
  have hi : paid (f.fn w) (i+1)=f.fn w i := of_decide_eq_true h
  rw [pay,e j (by omega)]
  exact decide_eq_false (by omega)

theorem silent (h : quit P w i=true) (hij : i<j) :
    pay P.U w j=false ∧ pay P.V w j=false ∧ quit P w j=false := by
  have hd : done P w i=true := (Bool.and_eq_true _ _ |>.mp h).1
  have later := done_after hd (show i≤j-1 by omega)
  simp only [done,Bool.and_eq_true] at hd
  exact ⟨no_pay (fun _ hn => (stable hd.1.1 hn).1) hd.1.2 hij,
    no_pay (fun _ hn => (stable hd.1.1 hn).2) hd.2 hij,
    by simp [quit,later,show 0<j by omega]⟩

theorem clears {f : Counter} (e : ∀ n, i≤n → f.fn w n=f.fn w i)
    (hij : i+f.fn w i≤j) : settled f w j=true := by
  have hu := no_overshoot (f.mono w) (j+1)
  rw [e (j+1) (by omega)] at hu
  have h0 := catches (f.mono w) i
  have hm := paid_rising (f.fn w) (show i+f.fn w i≤j+1 by omega)
  rw [settled,e j (by omega)]
  exact decide_eq_true (by omega)

theorem finished (P : Plan) (w : Bits) :
    (∃ i, quit P w i=true) ↔ P.halt w := by
  constructor
  · rintro ⟨i,h⟩
    simp only [quit,done,Bool.and_eq_true] at h
    exact ⟨_,h.1.1.1⟩
  · rintro ⟨i,hi⟩
    have he : reached P.stop w i=true := Cut.found hi (Nat.le_refl _)
    let n := i+P.U.fn w i+P.V.fn w i
    have ha : done P w n=true := by
      simp only [done,Bool.and_eq_true]
      exact ⟨⟨Cut.found hi (by unfold n;omega),
        clears (i:=i) (fun _ hn => (stable he hn).1) (by unfold n;omega)⟩,
        clears (i:=i) (fun _ hn => (stable he hn).2) (by unfold n;omega)⟩
    suffices ∀ t, done P w t=true → ∃ j, quit P w j=true from this n ha
    intro t
    induction t with
    | zero => exact fun h => ⟨0,by simp [quit,h]⟩
    | succ t ih =>
      intro h
      by_cases b : done P w t=true
      · exact ih b
      · exact ⟨t+1,by simp [quit,h,b]⟩

end Moving.Serial
