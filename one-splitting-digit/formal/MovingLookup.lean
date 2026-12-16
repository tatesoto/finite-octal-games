import MovingOneTable

/-! An order-preserving universal table. Unlike the maximum-based
interpreter, this also simulates prescribed delays between events.
Every valid answer has arbitrarily late tickets, by the ignored padding
field. Each stage checks exactly one ticket. -/
namespace Moving.Lookup
open StopOctal Binary Effective Serial Registry
open StopOctal.Second.Universal (unrank unrank_rank rank_unrank unrank_ready)
open StopOctal.Transducer (base stageNo fields)

def symbol (P : Pulse) (w : Bits) (i : Nat) :=
  if P.R w i then 1 else if P.D w i then 2 else if P.H w i then 3 else 0

theorem symbol_ready (P : Pulse) : Ready (symbol P) := by
  intro X C w i hw hi
  have u := Boolean.ite num (u:=fun _ => 3) (v:=fun _ => 0)
    (P.hh hw hi) (numer _ _) (numer _ _)
  have v := Boolean.ite num (u:=fun _ => 2)
    (v:=fun x => if P.H (w x) (i x) then 3 else 0) (P.hd hw hi) (numer _ _) u
  exact Boolean.ite num (u:=fun _ => 1)
    (v:=fun x => if P.D (w x) (i x) then 2 else if P.H (w x) (i x) then 3 else 0)
    (P.hr hw hi) (numer _ _) v

theorem decodes (P : Pulse) (w : Bits) (i : Nat) :
    (symbol P w i=1 ↔ P.R w i=true) ∧ (symbol P w i=2 ↔ P.D w i=true) ∧
    (symbol P w i=3 ↔ P.H w i=true) := by
  obtain ⟨h1,h2,h3⟩ := P.unique w i
  cases he : P.R w i <;> cases hd : P.D w i <;> cases hh : P.H w i <;>
    simp_all [symbol]

def label (P : Pulse) (y : Bits) := right y=symbol P (data y) (left y)

theorem label_ce (P : Pulse) : Transducer.SigmaOne (label P) := by
  apply checked_one.mpr
  refine ⟨fun y _ => decide (right y=symbol P (data y) (left y)),?_,fun y => ?_⟩
  · intro X C y i hy _
    exact (ready_r hy).equals
      (symbol_ready P (fields (fields (fields hy).1).1).1 (ready_l hy))
  · simp [label]

def serves (p : Test) (a : Nat) (P : Pulse) :=
  ∀ y, (∃ i, p (pair (unrank a) y) i=true) ↔ label P y

theorem all_names : ∃ p : Test, Checks p ∧ ∀ P : Pulse, ∃ a, serves p a P := by
  obtain ⟨U,hU⟩ := Degrees.interpreter
  have hs : Transducer.SigmaOne (Accepts U) :=
    (Transducer.sigma_one _).mpr ⟨U,fun _ => Iff.rfl⟩
  obtain ⟨p,hp,he⟩ := checked_one.mp hs
  refine ⟨p,hp,fun P => ?_⟩
  obtain ⟨M,hM⟩ := (Transducer.sigma_one _).mp (label_ce P)
  refine ⟨rankBits (Source.name M),fun y => ?_⟩
  rw [unrank_rank,←he,hU,hM]

theorem ranked (z : Bits) : z.length≤rankBits z := by
  induction z with
  | nil => exact Nat.le_refl _
  | cons b z ih => cases b <;> rw [List.length_cons,rankBits] <;> omega

theorem long (z : Bits) (n : Nat) :
    (Registry.pack z n).length=2*z.length+1+n := by
  induction z with
  | nil => simp [Registry.pack,num,pair_nil,Nat.add_comm]
  | cons b z ih =>
    unfold Registry.pack at *
    rw [pair_cons,List.length_cons,List.length_cons,List.length_cons,ih];omega

variable {p : Test} {a n : Nat} {P : Pulse} {w : Bits}

theorem answer (h : serves p a P) (e : grant p (Registry.source a w) n=true) :
    right (contents n)=symbol P w (left (contents n)) := by
  obtain ⟨hz,hq⟩ := Bool.and_eq_true _ _ |>.mp e
  have eq := of_decide_eq_true hz
  rw [Registry.source,rank_unrank] at eq
  obtain ⟨ha,hw⟩ := code_unique eq
  have ew : w=data (contents n) := rankBits_inj hw
  rw [←ha] at hq
  rw [ew]
  exact (h _).mp ⟨_,hq⟩

theorem revisit (h : serves p a P) (w : Bits) (i N : Nat) :
    ∃ n, N≤n ∧ grant p (Registry.source a w) n=true ∧ left (contents n)=i := by
  let y := payload w i (symbol P w i) N
  obtain ⟨hw,hl,hr,_⟩ := fields_ok w i (symbol P w i) N
  have hy : label P y := by rw [label];simp only [y,hw,hl,hr]
  obtain ⟨t,ht⟩ := (h y).mpr hy
  let z := Registry.pack (Registry.pack y a) t
  have hh : Registry.program (rankBits z)=a ∧ contents (rankBits z)=y ∧ witness (rankBits z)=t := by
    simp only [z,Registry.pack,Registry.program,contents,witness,unrank_rank,(Transducer.decode_arg _ _).1,
      (Transducer.decode_arg _ _).2,and_self]
  obtain ⟨ha,hc,hk⟩ := hh
  refine ⟨rankBits z,?_,?_,?_⟩
  · apply Nat.le_trans _ (ranked z)
    simp only [z,y,payload,long]
    omega
  · rw [grant,ha,hc,hk,Registry.source,rank_unrank,ht,show data y=w from hw]
    simp
  · rw [hc];exact hl

end Moving.Lookup
