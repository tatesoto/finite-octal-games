import MovingFeedCPU

/-!
From terminating binary queries to a single infinite-head run. The
duration of a query need not be predictable. Each interval contributes
one possible output at its endpoint; the intervals cover every time.
-/
namespace Moving.Feed
open StopOctal Binary Moving.Serial Moving.Lattice

variable (g : Nat → Nat)

def enter : Nat → Nat
  | 0 => 0
  | n+1 => enter n+g n+1

def pay (n : Nat) := enter g n+g n

theorem ordered : Expands (pay g) := by
  intro i j h
  induction j with
  | zero => omega
  | succ j ih =>
    have a : pay g j<pay g (j+1) := by unfold pay;rw [enter];omega
    by_cases b : i=j
    · rw [b];exact a
    · exact Nat.lt_trans (ih (by omega)) a

theorem covers (t : Nat) : ∃ n, enter g n≤t ∧ t≤pay g n := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨n,u,v⟩ := ih
    by_cases h : t=pay g n
    · rw [h]
      exact ⟨n+1,Nat.le_refl _,Nat.le_add_right _ _⟩
    · exact ⟨n,by omega,by omega⟩

variable {g} {T : Program} {P : Pulse} {L : Nat}
  (h : ∀ n, Walk (launch T L P n) (tell T L P n) (g n))

include h in
theorem reached (n : Nat) :
    run T (start T L) (enter g n)=launch T L P n := by
  induction n with
  | zero => exact (launch_zero T L P).symm
  | succ n ih =>
    rw [enter,run,add,ih,(h n).1,tell_step]

include h in
theorem paid (n : Nat) :
    run T (start T L) (pay g n)=tell T L P n := by
  rw [pay,add,reached h,(h n).1]

include h in
theorem only_at (j : Fin 3) :
    Lookup.Delay (pay g) (report P L j) ((device T).report L j) := by
  intro t
  rw [decoded]
  constructor
  · intro hv
    obtain ⟨n,hu,hw⟩ := covers g t
    by_cases e : t=pay g n
    · rw [e,paid h,report_at] at hv
      exact ⟨n,e.symm,hv⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hu
      have hi : i<g n := by unfold pay at hw e;omega
      rw [add,reached h,(h n).2 i hi j] at hv
      contradiction
  · rintro ⟨n,rfl,v⟩
    rw [paid h,report_at]
    exact v

theorem compose {f : Nat → Nat} {x y z : Nat → Bool}
    (u : Lookup.Delay f x y) (v : Lookup.Delay g y z) :
    Lookup.Delay (fun i => g (f i)) x z := by
  intro t
  rw [v t]
  constructor
  · rintro ⟨n,rfl,hn⟩
    obtain ⟨i,rfl,hi⟩ := (u n).mp hn
    exact ⟨i,rfl,hi⟩
  · rintro ⟨i,rfl,hi⟩
    exact ⟨f i,rfl,(u _).mpr ⟨i,rfl,hi⟩⟩

theorem programs (hc : Transducer.Clean T)
    (proc : ∀ w, Transducer.Writes T w (result P w)) :
    (device T).Interpreter P := by
  rintro L e ⟨p,hp⟩
  let g := fun n => Classical.choose (rounds (L:=L) n hc proc)
  have hg : ∀ n, Walk (launch T L P n) (tell T L P n) (g n) :=
    fun n => Classical.choose_spec (rounds n hc proc)
  refine ⟨fun i => pay g (position P L e i),?_,?_,?_,?_⟩
  · intro i j hij
    exact ordered g (expands P L e hij)
  · exact compose (recs P hp) (only_at hg 0)
  · exact compose (dels P hp) (only_at hg 1)
  · exact compose (halt P hp) (only_at hg 2)

/-- The interpreter has finite control and alphabet, independent of
the scale and the input index. No oracle or scheduling hypothesis. -/
theorem interpreter (Q : Pulse) : ∃ (q a : Nat) (d : Device q a), d.Interpreter Q := by
  obtain ⟨T,c,p⟩ := processor Q
  exact ⟨_,_,device T,programs c p⟩

end Moving.Feed
