import NormalPlay

/-! A unary-block encoding: true is x (the delimiter), false is o.
    The machine state is constrained to a listed finite invariant; no
    hypothesis is made on strings outside the promise of a valid code. -/
namespace HeapDFA
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def EP (f : Nat → Nat) := ∃ T p, 0<p ∧ ∀ n≥T, f (n+p)=f n
def Positive (s : List Nat) := ∀ i∈s, 0<i
def tokens (n : Nat) := List.replicate n false
def blocks (s : List Nat) := s.flatMap (fun n => tokens n ++ [true])
def code (s : List Nat) := true::blocks s

structure DFA where
  Q : Type
  states : List Q
  start : Q
  step : Q → Bool → Q
  accept : Q → Bool
  initial : start∈states
  closed : ∀ q∈states, ∀ c, step q c∈states

def DFA.run (A : DFA) (q : A.Q) (s : List Bool) := s.foldl A.step q
def DFA.reads (A : DFA) (heaps : List Nat) := A.accept (A.run A.start (code heaps))=true

theorem run_append (A : DFA) (q : A.Q) (s t : List Bool) :
    A.run q (s++t)=A.run (A.run q s) t := List.foldl_append

theorem reachable (A : DFA) (q : A.Q) (h : q∈A.states) (s : List Bool) :
    A.run q s∈A.states := by
  induction s generalizing q with
  | nil => exact h
  | cons c s ih => exact ih (A.step q c) (A.closed q h c)

theorem some_repeat {α : Type} (f : Nat → α) (s : List α) (h : ∀n, f n∈s) :
    ∃ i j : Nat, i<j ∧ f i=f j := by
  apply Classical.byContradiction; intro neg
  have nodup : ((List.range (s.length+1)).map f).Nodup :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun {i j} e a => neg ⟨i,j,e,a⟩))
  have sub : (List.range (s.length+1)).map f ⊆ s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h i
  have := nodup.length_le_of_subset sub
  simp at this;omega

theorem pair_loss (R : Rules) (n m : Nat) :
    losing R [n,m] ↔ game R n=game R m := by
  rw [zero_iff]
  simp only [value,Nat.xor_zero]
  constructor
  · intro e
    have h := congrArg (· ^^^ game R m) e
    simpa only [twice,Nat.zero_xor] using h
  · intro h; rw [h,Nat.xor_self]

def Decides (A : DFA) (R : Rules) := ∀ s, Positive s → (A.reads s ↔ losing R s)

def after (A : DFA) (n : Nat) := A.run A.start (true::tokens n)

theorem after_add (A : DFA) (n k : Nat) :
    after A (n+k)=A.run (after A n) (tokens k) := by
  have t : true::tokens (n+k)=(true::tokens n)++tokens k := by
    simp [tokens]
  unfold after
  rw [t,run_append]

theorem two_reads (A : DFA) (n m t : Nat) (e : after A n=after A m) :
    A.reads [n,t] ↔ A.reads [m,t] := by
  have enc (i : Nat) : code [i,t]=(true::tokens i)++(true::(tokens t++[true])) := by
    simp [code,blocks]
  unfold DFA.reads
  rw [enc,enc,run_append,run_append]
  unfold after at e
  rw [e]

theorem necessary {A : DFA} {R : Rules} (d : Decides A R) : EP (game R) := by
  obtain ⟨i,j,lt,eq⟩ := some_repeat (fun k => after A (k+1)) A.states
    (fun _ => reachable A _ A.initial _)
  refine ⟨i+1,j-i,by omega,?_⟩
  intro n hn
  have e : after A (n+(j-i))=after A n := by
    have h := congrArg (fun q => A.run q (tokens (n-(i+1)))) eq.symm
    change A.run (after A (j+1)) _=A.run (after A (i+1)) _ at h
    rw [←after_add,←after_add,show j+1+(n-(i+1))=n+(j-i) by omega,
        show i+1+(n-(i+1))=n by omega] at h
    exact h
  have pair (a : Nat) (ha : 0<a) : A.reads [a,n] ↔ game R a=game R n :=
    (d _ (by simp [Positive];omega)).trans (pair_loss R a n)
  exact (pair _ (by omega)).mp ((two_reads _ _ _ _ e).mpr ((pair n (by omega)).mpr rfl))

def clip (T p n : Nat) := if n<T then n else T+(n-T)%p

theorem clip_lt {T p : Nat} (hp : 0<p) (n : Nat) : clip T p n<T+p := by
  have := Nat.mod_lt (n-T) hp
  unfold clip; split <;> omega

theorem clip_zero (T p : Nat) : clip T p 0=0 := by
  cases T <;> simp [clip]

theorem clip_step (T p n : Nat) : clip T p (clip T p n+1)=clip T p (n+1) := by
  by_cases h : n<T
  · rw [show clip T p n=n by exact ite_eq_left h]
  · unfold clip
    rw [ite_eq_right h,ite_eq_right (show ¬T+(n-T)%p+1<T by omega),
        ite_eq_right (show ¬n+1<T by omega),
        show T+(n-T)%p+1-T=(n-T)%p+1 by omega,Nat.mod_add_mod,
        show n-T+1=n+1-T by omega]

theorem clip_correct {T p : Nat} {f : Nat → Nat} (hp : 0<p)
    (e : ∀ n≥T, f (n+p)=f n) (n : Nat) : f (clip T p n)=f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<T
    · rw [show clip T p n=n by exact ite_eq_left h]
    by_cases short : n<T+p
    · have hc : clip T p n=n := by
        unfold clip; rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega)];omega
      rw [hc]
    have hc : clip T p n=clip T p (n-p) := by
      unfold clip
      rw [ite_eq_right h,ite_eq_right (show ¬n-p<T by omega),
          Nat.mod_eq_sub_mod (show n-T≥p by omega),show n-T-p=n-p-T by omega]
    rw [hc,ih _ (by omega),←e (n-p) (by omega),show n-p+p=n by omega]

theorem bounded {f : Nat → Nat} (e : EP f) : ∃ K, ∀ n, f n<2^K := by
  obtain ⟨T,p,hp,h⟩ := e
  have bound (N : Nat) : ∃ K, ∀ n<N, f n<2^K := by
    induction N with
    | zero => exact ⟨0,by intro n hn;omega⟩
    | succ m ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+f m,?_⟩
      intro n hn
      by_cases eq : n=m
      · subst n
        exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.lt_of_lt_of_le (hk n (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨K,hK⟩ := bound (T+p)
  refine ⟨K,?_⟩
  intro n;rw [←clip_correct hp h n]
  exact hK _ (clip_lt hp n)

def states (a b : Nat) : List (Nat×Nat) :=
  (List.range a).flatMap (fun x => (List.range b).map (fun y => (x,y)))

theorem mem_states (a b : Nat) (q : Nat×Nat) :
    q∈states a b ↔ q.1<a ∧ q.2<b := by
  rcases q with ⟨x,y⟩
  simp [states]

abbrev build (f : Nat → Nat) (T p K : Nat) (hp : 0<p) (hb : ∀ n, f n<2^K) : DFA where
  Q := Nat × Nat
  states := states (T+p) (2^K)
  start := (0,0)
  step := fun q c => if c then (0,q.2 ^^^ f q.1) else (clip T p (q.1+1),q.2)
  accept := fun q => decide (q.2=0)
  initial := (mem_states _ _ _).mpr ⟨by simp;omega, by simp;exact Nat.two_pow_pos _⟩
  closed := by
    intro q h c
    obtain ⟨_,hh⟩ := (mem_states _ _ q).mp h
    apply (mem_states _ _ _).mpr
    cases c
    · exact ⟨clip_lt hp _,hh⟩
    · exact ⟨by simp;omega,Nat.xor_lt_two_pow hh (hb _)⟩

section
variable {f : Nat → Nat} {T p K : Nat} (hp : 0<p) (hb : ∀ n, f n<2^K)
local notation "M" => build f T p K hp hb

theorem read_tokens (acc n : Nat) :
    (M).run (0,acc) (tokens n)=(clip T p n,acc) := by
  induction n with
  | zero => rw [clip_zero];rfl
  | succ n ih =>
    rw [show tokens (n+1)=tokens n++[false] by exact List.replicate_succ',run_append,ih]
    change (clip T p (clip T p n+1),acc)=_
    rw [clip_step]

theorem read_one (ep : ∀ n≥T, f (n+p)=f n) (acc n : Nat) :
    (M).run (0,acc) (tokens n++[true])=(0,acc ^^^ f n) := by
  rw [run_append,read_tokens]
  change (0,acc ^^^ f (clip T p n))=_
  rw [clip_correct hp ep]

end

theorem sufficient {R : Rules} (e : EP (game R)) : ∃ A, Decides A R := by
  obtain ⟨K,hb⟩ := bounded e
  obtain ⟨T,p,hp,ep⟩ := e
  let M := build (game R) T p K hp hb
  have by_blocks (s : List Nat) (a : Nat) :
      M.run (0,a) (blocks s)=(0,a ^^^ value R s) := by
    induction s generalizing a with
    | nil => rw [show value R []=0 by rfl,Nat.xor_zero];rfl
    | cons n s ih =>
      rw [show blocks (n::s)=(tokens n++[true])++blocks s by rfl,run_append]
      have first : M.run (0,a) (tokens n++[true])=(0,a ^^^ game R n) := read_one hp hb ep a n
      rw [first,ih,Nat.xor_assoc]
      rfl
  refine ⟨M,?_⟩
  intro s _
  have begin_eq : M.run M.start [true]=(0,0) := by
    change (0,0 ^^^ game R 0)=(0,0)
    simp
  unfold DFA.reads
  rw [show code s=[true]++blocks s by rfl,run_append,begin_eq,by_blocks,zero_iff]
  change decide ((0 ^^^ value R s)=0)=true ↔ value R s=0
  simp

theorem equivalence (R : Rules) : (∃ A, Decides A R) ↔ EP (game R) :=
  ⟨fun ⟨_,d⟩ => necessary d,sufficient⟩

theorem singles {R : Rules} (e : EP (fun n => if game R n=0 then 0 else 1)) :
    ∃ A : DFA, ∀ n, A.reads [n] ↔ losing R [n] := by
  let f := fun n => if game R n=0 then 0 else 1
  obtain ⟨K,hb⟩ := bounded e
  obtain ⟨T,p,hp,ep⟩ := e
  let M := build f T p K hp hb
  refine ⟨M,?_⟩
  intro n
  have first : M.run M.start [true]=(0,0) := by
    change (0,0 ^^^ f 0)=(0,0)
    simp [f]
  have second : M.run (0,0) (tokens n++[true])=(0,0 ^^^ f n) := read_one hp hb ep _ _
  unfold DFA.reads
  rw [show code [n]=[true]++(tokens n++[true]) by simp [code,blocks],run_append,first,second,single]
  change decide ((0 ^^^ f n)=0)=true ↔ _
  simp [f]

theorem no_ep {R : Rules} (unbounded : ∀ b, ∃ n, 0<n ∧ b<game R n) : ¬ EP (game R) := by
  intro h
  obtain ⟨K,hK⟩ := bounded h
  obtain ⟨n,_,hn⟩ := unbounded (2^K)
  have := hK n
  omega

theorem every_two {R : Rules} (unbounded : ∀ b, ∃ n, 0<n ∧ b<game R n) (z : Nat) :
    ∃ s, Positive s ∧ s.length≤2 ∧ value R s=z := by
  obtain ⟨n,_,hn⟩ := unbounded z
  obtain ⟨s,h,e⟩ := (replacement_iff R n z).mp ((game_spec R n).2 z hn)
  refine ⟨s,?_,?_,e⟩
  · cases h with
    | take => simp [Positive]
    | keep _ hp => simp [Positive,hp]
    | split _ ha hb => simp [Positive,ha,hb]
  · cases h <;> simp

#print axioms every_two
#print axioms equivalence
#print axioms singles
end HeapDFA
