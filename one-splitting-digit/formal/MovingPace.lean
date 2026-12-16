import MovingLookup
import MovingSpeed

/-! A source tick is retired exactly once. Even an arbitrary computable
wait can be simulated without compressing intervals between its outputs. -/
namespace Moving.Lookup
open StopOctal Binary Effective Serial Registry
open StopOctal.Second.Universal (unrank_ready)
open StopOctal.Transducer (fields)

def valid (p : Test) (z : Bits) (n i : Nat) :=
  grant p z n && decide (left (contents n)=i)

def cursor (p : Test) (z : Bits) : Nat → Nat
  | 0 => 0
  | n+1 => if valid p z n (cursor p z n) then cursor p z n+1 else cursor p z n

def take (p : Test) (z : Bits) (n : Nat) := valid p z n (cursor p z n)

def issue (p : Test) (r : Nat) (z : Bits) (n : Nat) :=
  take p z n && decide (right (contents n)=r)

variable {p : Test} {P : Pulse} {a : Nat} {z : Bits}

theorem valid_ready (h : Checks p) : DoubleChecks (valid p) :=
  fun hz hn hi => (credit h hz hn).conj
    ((ready_l (fields (fields (unrank_ready hn)).1).1).equals hi)

theorem cursor_ready (h : Checks p) : Ready (cursor p) := by
  intro X C w n hw hn
  apply Ground.rec_number hn (fun x => cursor p (w x))
    (fun x k i => if valid p (w x) k i then i+1 else i) (numer C 0)
  · intro r _
    have hi : Number (C.extend (prodCode num num) r) (fun x => x.2.2) :=
      current_value C num r
    exact Boolean.ite num (u:=fun x => x.2.2+1) (v:=fun x => x.2.2)
      (valid_ready h (hw.lift (prodCode num num) r) (current_count C num r) hi) hi.inc hi
  · intro _ _;rfl

theorem computes (h : Checks p) (r : Nat) : Checks (issue p r) := by
  intro X C z n hz hn
  exact (valid_ready h hz hn (cursor_ready h hz hn)).conj
    ((ready_r (fields (fields (unrank_ready hn)).1).1).equals (numer C r))

theorem mono (p : Test) (z : Bits) : Rising (cursor p z) := by
  intro i j hij
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [←Nat.add_assoc,cursor]
    split <;> omega

theorem advances {i j : Nat} (e : take p z i=true) (lt : i<j) :
    cursor p z i<cursor p z j := by
  have h := mono p z (show i+1≤j from lt)
  unfold take at e
  rw [cursor,ite_eq_left e] at h
  exact h

theorem reflects {i j : Nat} (h : cursor p z i<cursor p z j) : i<j :=
  Nat.lt_of_not_ge fun e => Nat.not_lt_of_ge (mono p z e) h

theorem moves (h : serves p a P) (w : Bits) {n : Nat} :
    ∃ t, take p (Registry.source a w) t=true ∧
      cursor p (Registry.source a w) t=cursor p (Registry.source a w) n := by
  let z := Registry.source a w
  obtain ⟨m,hm,hg,he⟩ := revisit h w (cursor p z n) n
  apply Classical.byContradiction
  intro ne
  have fixed (i : Nat) (hi : n≤i) : cursor p z i=cursor p z n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : ¬take p z (n+k)=true := fun e' => ne ⟨_,e',ih⟩
      unfold take at e
      rw [←Nat.add_assoc,cursor,ite_eq_right e,ih]
  have hm' := fixed m hm
  exact ne ⟨m,Bool.and_eq_true _ _ |>.mpr ⟨hg,decide_eq_true (he.trans hm'.symm)⟩,hm'⟩

theorem processed (h : serves p a P) (w : Bits) (i : Nat) :
    ∃ t, take p (Registry.source a w) t=true ∧ cursor p (Registry.source a w) t=i := by
  induction i with
  | zero => exact moves (n:=0) h w
  | succ i ih =>
    obtain ⟨t,ht,he⟩ := ih
    obtain ⟨s,hs,eq⟩ := moves (n:=t+1) h w
    unfold take at ht
    rw [cursor,ite_eq_left ht,he] at eq
    exact ⟨s,hs,eq⟩

theorem positions (h : serves p a P) (w : Bits) :
    ∃ f : Nat → Nat, Expands f ∧ ∀ i,
      take p (Registry.source a w) (f i)=true ∧ cursor p (Registry.source a w) (f i)=i := by
  let f (i : Nat) := Classical.choose (processed h w i)
  have h0 (i : Nat) : take p (Registry.source a w) (f i)=true ∧ cursor p (Registry.source a w) (f i)=i :=
    Classical.choose_spec (processed h w i)
  refine ⟨f,?_,h0⟩
  intro i j hij
  exact reflects (show cursor p (Registry.source a w) (f i)<cursor p (Registry.source a w) (f j)
    from by rw [(h0 i).2,(h0 j).2];exact hij)

theorem issued (h : serves p a P) (w : Bits)
    {f : Nat → Nat}
    (hf : ∀ i, take p (Registry.source a w) (f i)=true ∧ cursor p (Registry.source a w) (f i)=i)
    (r n : Nat) :
    issue p r (Registry.source a w) n=true ↔ ∃ i, f i=n ∧ symbol P w i=r := by
  have law (m : Nat) (e : take p (Registry.source a w) m=true) :
      right (contents m)=symbol P w (cursor p (Registry.source a w) m) := by
    obtain ⟨hy,hu⟩ := Bool.and_eq_true _ _ |>.mp e
    exact (answer h hy).trans (congrArg (symbol P w) (of_decide_eq_true hu))
  constructor
  · intro e
    obtain ⟨ht,er⟩ := Bool.and_eq_true _ _ |>.mp e
    let i := cursor p (Registry.source a w) n
    refine ⟨i,?_,(law _ ht).symm.trans (of_decide_eq_true er)⟩
    rcases Nat.lt_trichotomy (f i) n with lt|eq|gt
    · have he := advances (hf i).1 lt
      rw [(hf i).2] at he
      exact False.elim (Nat.lt_irrefl _ he)
    · exact eq
    · have he := advances ht gt
      rw [(hf i).2] at he
      exact False.elim (Nat.lt_irrefl _ he)
  · rintro ⟨i,rfl,he⟩
    exact Bool.and_eq_true _ _ |>.mpr ⟨(hf i).1,decide_eq_true (by
      rw [law _ (hf i).1,(hf i).2,he])⟩

end Moving.Lookup
