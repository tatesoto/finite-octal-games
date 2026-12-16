import MarkedEmit

/-! Terminal distances are not just computable. For each fixed
predicate code, the positive port visits an affine progression in
binary-word rank, and the terminal digit visits a shifted geometric
progression. The offset is common to all predicates. -/

namespace StopOctal.Marked
open Binary Effective WordCode Second.Universal

theorem rank_concat (s t : Bits) :
    rankBits (s++t)=rankBits s + 2^s.length * rankBits t := by
  induction s with
  | nil => simp [rankBits]
  | cons b s ih =>
    cases b <;> simp only [List.cons_append,List.length_cons,rankBits,ih,Nat.pow_succ,
      Nat.mul_right_comm (2^s.length) 2 (rankBits t)] <;> omega

theorem pair_concat (s t : Bits) : pair s t=pair s []++t := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [pair_cons,pair_cons,ih];rfl

theorem paired_length (s : Bits) : (pair s []).length=2*s.length+1 := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [pair_cons,List.length_cons,List.length_cons,List.length_cons,ih];omega

def spacing (T : Binary.Program) := 2^(2*(Source.name T).length+1)

theorem progression (T : Binary.Program) (w : Bits) :
    portNo T w = portNo T [] + spacing T * rankBits w := by
  dsimp only [portNo,pairName,spacing]
  rw [pair_concat (Source.name T) w,rank_concat,paired_length]
  omega

def offset (M I : Nat) := (M-I)*1310720-599487
def scale (M : Nat) (T : Binary.Program) := (4*M*1310720)*16^(2*portNo T [])
def ratio (T : Binary.Program) := 16^(2*spacing T)
def progressionAt (M I : Nat) (T : Binary.Program) (n : Nat) :=
  offset M I + scale M T * ratio T ^ n

variable {G : Nat → Rules} {F : Nat → Nat} {N M I : Nat}

theorem spacing_pos (T : Binary.Program) : 0<spacing T := Nat.pow_pos (by decide)
theorem offset_pos (h : I<M) : 0<offset M I := by unfold offset;omega
theorem scale_pos (h : I<M) (T : Binary.Program) : 0<scale M T :=
  Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
theorem ratio_gt (T : Binary.Program) : 1<ratio T := by
  have hp := spacing_pos T
  exact Nat.pow_lt_pow_right (by decide : 1<(16:Nat)) (show 0<2*spacing T by omega)

theorem factor_tail (h : I<M) (e : Nat) :
    tailIndex M I e=offset M I+(4*M*1310720)*16^(2*e) := by
  unfold tailIndex offset
  rw [Nat.add_mul,Nat.one_mul,Nat.sub_add_comm (Nat.le_of_lt h),Nat.add_mul,
    Nat.sub_add_comm (by omega : 599487≤(M-I)*1310720)]
  rw [Nat.mul_right_comm 4 _ M,Nat.mul_right_comm (4*M) _ 1310720]

theorem schedule (h : I<M) (T : Binary.Program) (w : Bits) :
    tailIndex M I (portNo T w)=progressionAt M I T (rankBits w) := by
  rw [factor_tail h,progression,Nat.mul_add,←Nat.mul_assoc 2 (spacing T),Nat.pow_add,
    Nat.pow_mul 16 (2*spacing T)]
  unfold progressionAt scale ratio
  rw [Nat.mul_assoc (4*M*1310720) (16^(2*portNo T []))]

theorem strict_schedule (h : I<M) (T : Binary.Program) {n m : Nat} (he : n<m) :
    progressionAt M I T n < progressionAt M I T m :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (ratio_gt T) he)
    (scale_pos h T)) _

theorem disjoint_name (h : I<M) {S T : Binary.Program} {n m : Nat}
    (he : progressionAt M I S n = progressionAt M I T m) :
    Source.name S=Source.name T ∧ n=m := by
  have he' : tailIndex M I (portNo S (unrank n))=tailIndex M I (portNo T (unrank m)) := by
    rw [schedule h,schedule h,rank_unrank,rank_unrank,he]
  have eq : portNo S (unrank n)=portNo T (unrank m) := by
    rcases Nat.lt_trichotomy (portNo S (unrank n)) (portNo T (unrank m)) with hu|hu|hu
    · exact False.elim (Nat.ne_of_lt (index_strict h hu) he')
    · exact hu
    · exact False.elim (Nat.ne_of_lt (index_strict h hu) he'.symm)
  have hp : pair (Source.name S) (unrank n)=pair (Source.name T) (unrank m) :=
    rankBits_inj (Nat.succ.inj eq)
  obtain ⟨hi,hj⟩ := (pair_inj _ _ _ _).mp hp
  exact ⟨hi,by rw [←rank_unrank n,hj,rank_unrank]⟩

def sampleWord (F : Nat → Nat) (N d : Nat) : OctalWord :=
  front F N ++ List.replicate (d-N-1) 0 ++ [2]

def Along (F : Nat → Nat) (N M I : Nat) (V : OctalWord → Prop)
    (A : Bits → Prop) (T : Binary.Program) : Prop :=
  ∀ n, N < progressionAt M I T n ∧
    (A (unrank n) ↔ V (sampleWord F N (progressionAt M I T n)))

theorem equal_of_intersection {A B : Bits → Prop} {V : OctalWord → Prop}
    {S T : Binary.Program} {n m : Nat}
    (h : I<M) (ha : Along F N M I V A S) (hb : Along F N M I V B T)
    (he : progressionAt M I S n=progressionAt M I T m) : A=B := by
  have hh := (disjoint_name h he).1
  have hs (w : Bits) : progressionAt M I S (rankBits w)=progressionAt M I T (rankBits w) := by
    rw [←schedule h,←schedule h]
    dsimp only [portNo,pairName]
    rw [hh]
  funext w
  apply propext
  have ha' := (ha (rankBits w)).2
  have hb' := (hb (rankBits w)).2
  rw [unrank_rank,hs w] at ha'
  rw [unrank_rank] at hb'
  exact ha'.trans hb'.symm

namespace Port
variable (p : Port G F N M I)
include p

theorem geometric (T : Binary.Program) (w : Bits) :
    literal G T w = sampleWord F N (progressionAt M I T (rankBits w)) := by
  unfold literal sampleWord
  rw [p.grammar (port_pos _ _),schedule p.lt]

theorem translate {A : Bits → Prop} {V : OctalWord → Prop} (T : Binary.Program)
    (ha : ∀ w, A w ↔ ∃ k, ¬Accepts T (Second.arg w k))
    (hv : ∀ w, V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k)) :
    Along F N M I V A T := by
  intro n
  have hg := p.gap _ (port_pos T (unrank n))
  rw [schedule p.lt,rank_unrank] at hg
  have he := (ha (unrank n)).trans (hv (unrank n)).symm
  rw [p.geometric,rank_unrank] at he
  exact ⟨hg,he⟩

theorem universality {V : OctalWord → Prop}
    (hv : ∀ (T : Binary.Program) (w : Bits),
      V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k))
    {A : Bits → Prop} (hA : Second.SigmaTwo A) :
    ∃ b c : Nat, 0<b ∧ 1<c ∧ ∀ n : Nat, N<offset M I+b*c^n ∧
      (A (unrank n) ↔ V (sampleWord F N (offset M I+b*c^n))) := by
  obtain ⟨T,hT⟩ := hA
  exact ⟨scale M T,ratio T,scale_pos p.lt T,ratio_gt T,p.translate T hT (hv T)⟩

/-- Different predicates occupy disjoint distance subsequences.
The mapping from a supplied machine witness T is explicit. Selecting
representatives for a family given only by existence is not asserted
to be effective. -/
theorem simultaneous {V : OctalWord → Prop}
    (hv : ∀ (T : Binary.Program) (w : Bits),
      V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k))
    {ι : Type} (A : ι → Bits → Prop) (hA : ∀ i, Second.SigmaTwo (A i)) :
    ∃ T : ι → Binary.Program, (∀ i, Along F N M I V (A i) (T i)) ∧
      (∀ i j, A i ≠ A j → ∀ n m : Nat,
        progressionAt M I (T i) n ≠ progressionAt M I (T j) m) := by
  let T := fun i => Classical.choose (hA i)
  have hh (i : ι) : Along F N M I V (A i) (T i) :=
    p.translate (T i) (Classical.choose_spec (hA i)) (hv _)
  exact ⟨T,hh,fun i j hij _ _ h => hij (equal_of_intersection p.lt (hh i) (hh j) h)⟩

end Port

/-- All tracks live on one and the same exponential ruler. -/
def ruler (M I n : Nat) : Nat := offset M I + (4*M*1310720*256)*256^n

def stream (F : Nat → Nat) (N M I : Nat) (V : OctalWord → Prop) (n : Nat) : Prop :=
  V (sampleWord F N (ruler M I n))

def route (T : Binary.Program) (n : Nat) : Nat := rankBits (pairName (T,[]))+spacing T*n

theorem ruler_eq (h : I<M) (n : Nat) : tailIndex M I (n+1)=ruler M I n := by
  rw [factor_tail h,Nat.mul_add,Nat.mul_one,Nat.add_comm (2*n),Nat.pow_add,Nat.pow_mul 16 2 n]
  change offset M I+(4*M*1310720)*(256*256^n)=ruler M I n
  rw [ruler,Nat.mul_assoc (4*M*1310720)]

theorem route_rank (T : Binary.Program) (w : Bits) :
    rankBits (pairName (T,w))=route T (rankBits w) := by
  have h := progression T w
  unfold portNo at h
  unfold route
  omega

theorem route_eq (h : I<M) (T : Binary.Program) (n : Nat) :
    ruler M I (route T n)=progressionAt M I T n := by
  have hr := route_rank T (unrank n)
  rw [rank_unrank] at hr
  rw [←ruler_eq h,←hr,← (show portNo T (unrank n)=rankBits (pairName (T,unrank n))+1 from rfl),
    schedule h,rank_unrank]

theorem route_inj {S T : Binary.Program} {n m : Nat} (he : route S n=route T m) :
    Source.name S=Source.name T ∧ n=m :=
  disjoint_name (by decide : 1<2)
    (show progressionAt 2 1 S n=progressionAt 2 1 T m by
      rw [←route_eq (by decide : 1<2),←route_eq (by decide : 1<2),he])

namespace Port
variable (p : Port G F N M I)
include p

theorem ruler_gap (n : Nat) : N<ruler M I n := by
  rw [←ruler_eq p.lt];exact p.gap _ (Nat.succ_pos _)

/-- An ordinary dyadic arithmetic subsequence of the same fixed
one-parameter truth word recovers *each* second-level predicate. -/
theorem subsequence {V : OctalWord → Prop}
    (hv : ∀ (T : Binary.Program) (w : Bits),
      V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k))
    {A : Bits → Prop} (hA : Second.SigmaTwo A) :
    ∃ r d : Nat, 0<d ∧ ∀ n : Nat,
      A (unrank n) ↔ stream F N M I V (r+2^d*n) := by
  obtain ⟨T,hT⟩ := hA
  refine ⟨rankBits (pairName (T,[])),2*(Source.name T).length+1,Nat.succ_pos _,fun n => ?_⟩
  change A (unrank n) ↔ V (sampleWord F N (ruler M I (route T n)))
  rw [route_eq p.lt]
  exact (p.translate T hT (hv T) n).2

end Port
end StopOctal.Marked
