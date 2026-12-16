import MovingFramePeriod

/-!
Finite-table semantics and period transfer.
We avoid an abstract 'infinitary gate' by enumerating all row patterns on
a given exhaustive list of the logical registers. The clock, reset and
truth-table expressions all lie in the closure from MovingFramePeriod.
A vector of finitely many such taps has the exact common-period theorem
provided it contains (at a minimum) the two main clocks and one store per bit.
-/
namespace Moving.Frame.Network
open StopOctal Moving.Early Moving.Reset Moving.Clock Moving.Frame.Timing

variable {ι κ : Type} {s β A L b n i j k p q t W f : Nat}
variable {X Y : Sig} {V : ι → Sig}

def Covers (u : List κ) := ∀ i, i∈u

def enumerate (u : List ι) : List (Port ι Bool) :=
  [.tap false,.tap true] ++ u.map .prev ++ u.flatMap fun i => u.map (.add i)

theorem enumerate_all {u : List ι} (h : Covers u) : Covers (enumerate u) := by
  intro p
  cases p with
  | tap d => cases d <;> simp [enumerate]
  | prev i => simp [enumerate,h i]
  | add i j =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,h i,List.mem_map.mpr ⟨j,h j,rfl⟩⟩

/-- An exhaustive list of all Prop vectors. Duplicates are harmless. -/
def assignments : List κ → List (κ → Prop)
  | [] => [fun _ => False]
  | i::u => let v := assignments u; (v.map fun r j => j=i ∨ r j) ++ v

private theorem truncation (u : List κ) (r : κ → Prop) :
    (fun i => i∈u ∧ r i) ∈ assignments u := by
  induction u with
  | nil => simp [assignments]
  | cons i u ih =>
    rw [assignments]
    by_cases hi : r i
    · apply List.mem_append_left
      refine List.mem_map.mpr ⟨_,ih,?_⟩
      funext j
      apply propext
      simp only [List.mem_cons]
      by_cases h : j=i
      · subst j
        simp [hi]
      · simp [h]
    · apply List.mem_append_right
      have eq : (fun j => j∈i::u ∧ r j) = (fun j => j∈u ∧ r j) := by
        funext j
        apply propext
        by_cases h : j=i
        · subst j
          simp [hi]
        · simp [h]
      exact eq.symm ▸ ih

theorem assignments_all {u : List κ} (h : Covers u) : Covers (assignments u) := by
  intro r
  have eq : (fun i => i∈u ∧ r i) = r := by
    funext i
    exact propext (and_iff_right (h i))
  exact eq ▸ truncation u r

theorem assignments_count (u : List κ) :
    (assignments u).length=2^u.length := by
  induction u with
  | nil => simp [assignments]
  | cons i u ih =>
    simp only [assignments,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega


private theorem const_gate (c : Prop) : Gate A L b V (fun _ => c) :=
  Gate.combine (fun _ _ => c) (.start A) (.start A)

theorem neg_gate (h : Gate A L b V X) (d : Nat) : Gate A L b V (neg A d X) :=
  Gate.combine (fun x y => x ∧ ¬y) (.start A) (.delay d h)

theorem chain_gate (h : Gate A L b V X) (d : Nat) : Gate A L b V (chain A L X d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact neg_gate ih _

theorem block_gate (d : Nat) : Gate A L b V (Q A L d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => exact const_gate False
    | 1 => exact neg_gate (.start A) L
    | i+2 =>
      exact neg_gate (neg_gate (.sum (ih (i+1) (by omega)) (ih 1 (by omega))) L) L

theorem reset_gate (d : Nat) : Gate A L b V (reset A L b d) :=
  .delay _ (block_gate d)

theorem guard_gate : Gate A L b V (blocked A L) := by
  have he : Gate A L b V (extra A L) := neg_gate (.sum (.start A) (.start A)) _
  exact Gate.combine Or (.delay L he) (.delay L (.sum he (block_gate 5)))

theorem feedback (h : Gate A L b V X) (j f : Nat) :
    Gate A L b V (step A L b j 256 f X) := by
  have seed : Gate A L b V (branch A L 50 ((j-8)*b) (Q A L (j-8))) :=
    .delay _ (chain_gate (block_gate _) _)
  have lag : Gate A L b V (branch A L (256-2) (f-256*L) X) :=
    .delay _ (chain_gate h _)
  exact .combine (fun x y => x ∧ ¬y)
    (neg_gate (neg_gate (.combine Or seed lag) L) L) (reset_gate j)

theorem signs (h : Gate A L b V X) (h' : Gate A L b V Y) (d : Nat) :
    Gate A L b V (positive A L d X Y) ∧ Gate A L b V (negative A L d X Y) := by
  unfold positive negative
  split
  · exact ⟨chain_gate h _,chain_gate h' _⟩
  · exact ⟨chain_gate h' _,chain_gate h _⟩

def admissible (A L b : Nat) (V : ι → Sig) (P : Pins κ) :=
  ∀ d, Gate A L b V (P.pos d) ∧ Gate A L b V (P.neg d)

theorem signed_clock (hf : 256*L≤f ∧ f≤256*L+1) (d : Nat) :
    admissible A L b V (clockPair A L b f d) :=
  fun _ => signs (.clock _ _ (.inl rfl) hf) (.clock _ _ (.inr rfl) hf) d

private theorem joined {C D : Pins Unit} (h : admissible A L b V C)
    (h' : admissible A L b V D) : admissible A L b V (combine C D) := by
  intro d
  cases d
  · exact h ()
  · exact h' ()

theorem dual_gate : admissible A L b V (inputs A L b) := by
  unfold inputs
  apply joined
  · exact signed_clock (by omega) _
  · exact signed_clock (by omega) _

theorem masked_gate (h : Gate A L b V X) (d : Nat) : Gate A L b V (Masked A L b d X) := by
  have hm : Gate A L b V (mask A L b d) :=
    ((signed_clock (V:=V) (f:=256*L) (by omega) d) ()).2
  exact .combine (fun x y => x ∧ ¬y) (.combine (fun x y => x ∧ ¬y)
    (neg_gate (.combine Or hm h) L) (reset_gate _)) guard_gate

private theorem list_union {X : κ → Sig} (h : ∀ i, Gate A L b V (X i)) (u : List κ) :
    Gate A L b V (fun w => ∃ i, i∈u ∧ X i w) := by
  induction u with
  | nil =>
    have eq : (fun w => ∃ i, i∈([]:List κ) ∧ X i w) = (fun _ => False) := by simp
    rw [eq]
    exact const_gate _
  | cons i u ih =>
    have eq : (fun w => ∃ j, j∈i::u ∧ X j w) =
        (fun w => X i w ∨ ∃ j, j∈u ∧ X j w) := by
      funext w
      apply propext
      simp only [List.mem_cons]
      constructor
      · rintro ⟨j,hj|hj,hx⟩
        · exact .inl (hj ▸ hx)
        · exact .inr ⟨j,hj,hx⟩
      · rintro (hx|⟨j,hj,hx⟩)
        · exact ⟨i,.inl rfl,hx⟩
        · exact ⟨j,.inr hj,hx⟩
    rw [eq]
    exact Gate.combine Or (h i) ih

private theorem finite_union {X : κ → Sig} (h : ∀ i, Gate A L b V (X i))
    {u : List κ} (hc : Covers u) : Gate A L b V (fun w => ∃ i, X i w) := by
  have eq : (fun w => ∃ i, i∈u ∧ X i w) = (fun w => ∃ i, X i w) := by
    funext w
    exact propext (exists_congr fun i => and_iff_right (hc i))
  rw [←eq]
  exact list_union h _

theorem one_row {P : Pins κ} (h : admissible A L b V P)
    {u : List κ} (hc : Covers u) (r : κ → Prop) :
    Gate A L b V (row A L P r) := by
  apply neg_gate
  exact finite_union (X:=fun i w => (¬r i ∧ P.pos i w) ∨ (r i ∧ P.neg i w))
    (fun i => .combine (fun x y => (¬r i ∧ x) ∨ (r i ∧ y)) (h i).1 (h i).2) hc

theorem all_rows {P : Pins κ} (h : admissible A L b V P)
    {u : List κ} (hc : Covers u) (B : (κ → Prop) → Prop) :
    Gate A L b V (rows A L P B) :=
  finite_union (X:=fun r w => B r ∧ row A L P r w)
    (fun r => .combine And (const_gate (B r)) (one_row h hc r)) (assignments_all hc)

theorem access_gate : admissible A L b V (access A L V (inputs A L b)) := by
  intro i
  cases i with
  | tap d => exact ⟨chain_gate (dual_gate d).1 _,chain_gate (dual_gate d).2 _⟩
  | prev i => exact ⟨chain_gate (.stored i _ (.inl rfl)) _,chain_gate (.stored i _ (.inr rfl)) _⟩
  | add i j =>
    have hi : Gate A L b V (store A L 128 (V i)) := .stored i _ (.inl rfl)
    have hi' : Gate A L b V (store A L 129 (V i)) := .stored i _ (.inr rfl)
    have hj : Gate A L b V (store A L 128 (V j)) := .stored j _ (.inl rfl)
    exact ⟨chain_gate (.sum hi hj) _,chain_gate (.sum hi' hj) _⟩

theorem both_writes {u : List ι} (hc : Covers u) (B : (Port ι Bool → Prop) → Prop) :
    Gate A L b V (writeFirst A L b (access A L V (inputs A L b)) B) ∧
    Gate A L b V (writeSecond A L b (access A L V (inputs A L b)) B) :=
  ⟨masked_gate (all_rows access_gate (enumerate_all hc) _) _,
   masked_gate (neg_gate (all_rows access_gate (enumerate_all hc) B) _) _⟩


def word (u : List Sig) (n : Nat) := u.map fun X => X n

theorem vector_period (u : List Sig) :
    Per (word u) p ↔ 0<p ∧ ∀ X, X∈u → Per X p := by
  induction u with
  | nil =>
    exact ⟨fun h => ⟨h.1,by simp⟩,fun h => ⟨h.1,0,fun _ _ => rfl⟩⟩
  | cons X u ih =>
    have eq (m n : Nat) :
        word (X::u) m=word (X::u) n ↔ X m=X n ∧ word u m=word u n :=
      List.cons.injEq _ _ _ _ |>.to_iff
    constructor
    · rintro ⟨hp,T,hT⟩
      have hx : Per X p := ⟨hp,T,fun _ hn => ((eq _ _).mp (hT _ hn)).1⟩
      have hu : Per (word u) p := ⟨hp,T,fun _ hn => ((eq _ _).mp (hT _ hn)).2⟩
      refine ⟨hp,?_⟩
      intro Y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact hx
      · exact (ih.mp hu).2 Y e
    · rintro ⟨hp,h⟩
      obtain ⟨_,T,hT⟩ := h X (List.mem_cons.mpr (.inl rfl))
      obtain ⟨_,U,hU⟩ := ih.mpr ⟨hp,fun Y hy => h Y (List.mem_cons.mpr (.inr hy))⟩
      exact ⟨hp,T+U,fun n hn => (eq _ _).mpr ⟨hT n (by omega),hU n (by omega)⟩⟩

structure Contains (A L b : Nat) (V : ι → Sig) (u : List Sig) : Prop where
  gates : ∀ X, X∈u → Gate A L b V X
  fast : osc A L b 2008 (256*L)∈u
  slow : osc A L b 2008 (256*L+1)∈u
  bits : ∀ i, store A L 128 (V i)∈u

/-- For a finite observation vector containing both main clocks and
one stored copy of each bit, the exact period criterion in both directions. -/
theorem criterion (h : Fits s β A L b) {u : List Sig} (e : Contains A L b V u) :
    Per (word u) p ↔
      ∃ k, p=k*(256*L) ∧ 0<k ∧ (256*L+1)∣k ∧ ∀i, Per (V i) k := by
  rw [vector_period]
  have hl : 0<L := by have := h.hbound;omega
  have ha : A≤4*L := by have := h.ha;have := h.hl;omega
  constructor
  · rintro ⟨hp,hu⟩
    have cycles (f : Nat) (hf : 256*L≤f ∧ f≤256*L+1) (hm : osc A L b 2008 f∈u) :
        f∣p := by
      have he := calibrated (M:=256) (f:=f) h (by decide) (by decide) (by decide) rfl hf
      exact ((clock_period he.1).mp (hu _ hm)).2
    have hy := cycles _ (by omega) e.slow
    obtain ⟨k,he⟩ := cycles _ (by omega) e.fast
    rw [Nat.mul_comm] at he
    subst p
    refine ⟨k,rfl,Nat.pos_of_mul_pos_right hp,?_,?_⟩
    · have hk : (256*L+1) ∣ k*(256*L+1) := ⟨k,Nat.mul_comm _ _⟩
      have eq : k*(256*L+1)-k*(256*L)=k := by rw [Nat.mul_add,Nat.mul_one];omega
      exact eq ▸ Nat.dvd_sub hk hy
    · intro i
      exact (store_period (t:=128) hl ha).mp (hu _ (e.bits i))
  · intro hx
    have hc := (transfer h).mpr hx
    exact ⟨(hc _ (.start A)).1,fun X he => hc X (e.gates X he)⟩

theorem exact_least (h : Fits s β A L b) {u : List Sig} (e : Contains A L b V u)
    (hv : ∀i, Per (V i) (256*L+1)) : Least (word u) ((256*L)*(256*L+1)) := by
  have he := fundamental h hv
  constructor
  · exact (criterion h e).mpr ((transfer h).mp he.1)
  · intro q hq
    exact Nat.le_of_dvd hq.1 (he.2 _ ((transfer h).mpr ((criterion h e).mp hq)))


/-- Observation of the physical solution, with any finite additional
clock/reset/combinational wires. Taking extra=[] gives the basic trace. -/
def observe (A L b : Nat) (u : List ι) (X Y : ι → Sig) (extra : List Sig) :=
  osc A L b 2008 (256*L) :: osc A L b 2008 (256*L+1) :: 
    ((u.map X ++ u.map Y) ++ extra)

theorem trace {u : List ι} (hc : Covers u) {extra : List Sig}
    (hx : ∀ X, X∈extra → Gate A L b V X) :
    Contains A L b V (observe A L b u (System.copy A L 128 V) (System.copy A L 129 V) extra) := by
  constructor
  · intro X he
    simp only [observe,List.mem_cons,List.mem_append,List.mem_map] at he
    rcases he with rfl|rfl|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|hh)
    · exact .clock _ _ (.inl rfl) (by omega)
    · exact .clock _ _ (.inl rfl) (by omega)
    · exact .stored i _ (.inl rfl)
    · exact .stored i _ (.inr rfl)
    · exact hx _ hh
  · exact List.mem_cons.mpr (.inl rfl)
  · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))
  · intro i
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hc i,rfl⟩))))))))

theorem signature (h : Fits s β A L b) {u : List ι} (hc : Covers u)
    {B : System.Table ι} {P D : ι → Sig} (hsol : System.Physical A L b B P D)
    {extra : List Sig} (hx : ∀ X, X∈extra → Gate A L b (System.evolve L B) X) :
    Per (word (observe A L b u P D extra)) p ↔
      ∃ k, p=k*(256*L) ∧ 0<k ∧ (256*L+1)∣k ∧ ∀i, Per (System.evolve L B i) k := by
  obtain ⟨rfl,rfl⟩ := (System.solution h).mp hsol
  exact criterion h (trace hc hx)

theorem nonperiodic (h : Fits s β A L b) {u : List Sig} (e : Contains A L b V u)
    (i : ι) (hn : ¬EP (V i)) : ¬EP (word u) := by
  intro hp
  obtain ⟨p,he⟩ := ep_iff.mp hp
  obtain ⟨k,_,_,_,hv⟩ := (criterion h e).mp he
  exact hn (ep_iff.mpr ⟨k,hv i⟩)


end Moving.Frame.Network
