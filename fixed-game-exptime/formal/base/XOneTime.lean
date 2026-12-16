import XOneHead

set_option autoImplicit false
namespace FixedOctal.OneHead
open StopOctal Steps Listed FixedOctal Bits

/-! An output-blind configuration count bounds the multihead run.
This argument counts only bounded addresses and control labels: the
output tape may be arbitrarily long and is indeed excluded. -/

theorem pool_bound {A : Type} [DecidableEq A] {g : A → Option A} {x y : A}
    {t : Nat} (pool : List A) (run : iter g x t=some y) (stop : g y=none)
    (cover : ∀ i z, iter g x i = some z → z ∈ pool) : t+1 ≤ pool.length := by
  induction t generalizing pool x with
  | zero =>
    have v := cover 0 x rfl
    exact List.length_pos_of_mem v
  | succ t ih =>
    have v := cover 0 x rfl
    cases e : g x with
    | none =>
      rw [Nat.add_comm t 1,iter_add] at run
      have bad : iter g x 1=none := e
      rw [bad] at run
      contradiction
    | some a =>
      have now : iter g x 1=some a := e
      have rem : iter g a t=some y := by rwa [←iter_prefix now,Nat.add_comm 1]
      have done : iter g x (t+1+1)=none := by rw [iter,run,Option.bind_some,stop]
      have k : t+1 ≤ (pool.erase x).length := by
        apply ih _ rem
        intro i z hi
        have start : iter g x (1+i)=some z := (iter_prefix now i).trans hi
        have ne : z≠x := by
          rintro rfl
          have a1 := (suffix start done).1
          rw [show t+1+1=1+i+(t+1-i) by omega,iter_prefix start] at done
          have a2 := (suffix run done).1
          omega
        exact (List.mem_erase_of_ne ne).mpr (cover _ _ start)
      rw [List.length_erase_of_mem v] at k
      omega

theorem flat_length {A C : Type} (s : List A) (g : A → List C)
    (k : Nat) (h : ∀ x, (g x).length = k) :
    (s.flatMap g).length=s.length*k := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

variable {H : Nat} {B : Stream.Block H} {w : Word}

abbrev Shadow (B : Stream.Block H) := Option B.Q × (Fin H → Nat)

def hide {B : Stream.Block H} (s : Stream.State B) : Shadow B := (s.1,s.2.heads)

def delta (B : Stream.Block H) (w : Word) (a : Shadow B) :=
  (Stream.step B w (a.1,⟨a.2,[]⟩)).map (hide (B:=B))

theorem hide_step (B : Stream.Block H) (w : Word) (s : Stream.State B) :
    (Stream.step B w s).map (hide (B:=B))=delta B w (hide (B:=B) s) := by
  rcases s with ⟨_|q,m⟩
  · rfl
  · change (Stream.execute w m (B.code q)).map _ =
      (Stream.execute w ⟨m.heads,[]⟩ (B.code q)).map _
    cases B.code q <;> rfl

theorem hide_iter (B : Stream.Block H) (w : Word) (s : Stream.State B) (i : Nat) :
    (iter (Stream.step B w) s i).map (hide (B:=B)) =
      iter (delta B w) (hide (B:=B) s) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter,iter,←ih]
    cases iter (Stream.step B w) s i with
    | none => rfl
    | some y => exact hide_step B w y

def Valid (B : Stream.Block H) (w : Word) (a : Shadow B) :=
  ∀ h, a.2 h ≤ w.length+1

theorem delta_valid {a b : Shadow B} (h : Valid B w a) (e : delta B w a=some b) :
    Valid B w b := by
  obtain ⟨_|q,x⟩ := a
  · cases e
  change (Stream.execute w ⟨x,[]⟩ (B.code q)).map (hide (B:=B))=some b at e
  change ∀ i, x i ≤ w.length+1 at h
  cases hc : B.code q with
  | stop => simp [hc,Stream.execute] at e
  | move i d k =>
    simp only [hc,Stream.execute,Option.map_some,Option.some.injEq] at e
    subst b
    intro j
    simp [hide,Stream.replace,put]
    have hi := h i
    have hj := h j
    split <;> (try split) <;> omega
  | next _ | read _ _ _ _ _ | emit _ _ =>
    simp only [hc,Stream.execute,Option.map_some,Option.some.injEq] at e
    subst b
    exact h

theorem iter_valid (B : Stream.Block H) (w : Word) {i : Nat} {a : Shadow B}
    (e : iter (delta B w) (some B.start,fun _ => 0) i=some a) : Valid B w a := by
  induction i generalizing a with
  | zero => rw [iter,Option.some.injEq] at e; subst a; exact fun _ => Nat.zero_le _
  | succ i ih =>
    rw [iter] at e
    cases k : iter (delta B w) (some B.start,fun _ => 0) i with
    | none => rw [k] at e; contradiction
    | some b => rw [k,Option.bind_some] at e; exact delta_valid (ih k) e

def addresses (H N : Nat) :=
  assignments (β:=Fin (N+2)) (List.finRange H)

theorem address_count (H N : Nat) :
    (addresses H N).length = (N+2)^H := by
  have u (s : List (Fin H)) :
      (assignments (β:=Fin (N+2)) s).length = (N+2)^s.length := by
    induction s with
    | nil => simp [assignments]
    | cons x s ih =>
      rw [assignments,flat_length _ _ (N+2),ih,List.length_cons,Nat.pow_succ]
      intro y
      rw [List.length_map]
      exact List.length_finRange
  simpa [addresses] using u (List.finRange H)

def pool (B : Stream.Block H) (w : Word) : List (Shadow B) :=
  (all (α:=Option B.Q)).flatMap fun q =>
    (addresses H w.length).map fun x => (q,fun i => (x i).val)

theorem pool_size (B : Stream.Block H) (w : Word) :
    (pool B w).length = size (Option B.Q) * (w.length+2)^H := by
  unfold pool
  apply flat_length
  intro q
  rw [List.length_map,address_count]

theorem in_pool {a : Shadow B} (h : Valid B w a) : a ∈ pool B w := by
  let m : Fin H → Fin (w.length+2) := fun i => ⟨a.2 i,Nat.lt_succ_of_le (h i)⟩
  obtain ⟨g,hg,he⟩ := covers m (List.finRange H)
  have eq : g=m := funext (fun i => he i (List.mem_finRange i))
  subst g
  apply List.mem_flatMap.mpr
  exact ⟨a.1,mem _,List.mem_map.mpr ⟨m,hg,rfl⟩⟩

theorem source_time (w x : Word) {t : Nat}
    (h : iter (Stream.step B w) (Stream.start B (blank H)) t =
     some (Stream.finish B (Stream.mark (blank H) x))) :
    t+1 ≤ size (Option B.Q) * (w.length+2)^H := by
  have r := hide_iter B w (Stream.start B (blank H)) t
  rw [h] at r
  rw [←pool_size]
  refine pool_bound (pool B w) r.symm rfl ?_
  intro i a hi
  exact in_pool (iter_valid B w hi)


theorem macro_quadratic (w : Word) :
    macroTime w ≤ 20*(w.length+1)^2 := by
  have a : linear w ≤ 8*(w.length+1) := by
    unfold linear logWidth
    have e := Nat.log2_le_self (w.length+1)
    omega
  have b := Nat.mul_le_mul_left (w.length+1) a
  rw [Nat.mul_left_comm (w.length+1) 8 _,←Nat.pow_two] at b
  have c := Nat.pow_pos (n:=2) (by omega : 0<w.length+1)
  unfold macroTime
  omega

def cost (B : Stream.Block H) := size (Option B.Q) * 2^H * 20

theorem polynomial_time (w x : Word) {t : Nat}
    (h : iter (Stream.step B w) (Stream.start B (blank H)) t =
     some (Stream.finish B (Stream.mark (blank H) x))) :
    t*macroTime w ≤ cost B * (w.length+1)^(H+2) := by
  have v := source_time _ _ h
  have c := Nat.pow_le_pow_left (by omega : w.length+2 ≤ 2*(w.length+1)) H
  rw [Nat.mul_pow] at c
  have b := Nat.mul_le_mul_left (size (Option B.Q)) c
  rw [←Nat.mul_assoc] at b
  have m := Nat.mul_le_mul (Nat.le_trans (Nat.le_succ t) (Nat.le_trans v b))
    (macro_quadratic w)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add] at m
  exact m

/-- A single finite machine, a polynomial step bound, and one finite
set covering all work cells throughout every run. Each work cell is
charged two bits even when it is blank. -/
def PolyLogSpace (f : Word → Word) : Prop :=
  ∃ H, ∃ M : Machine H, ∃ C d K : Nat, ∀ w : Word,
   (∃ i ≤ C*(w.length+1)^d, ∃ u : State M,
      iter (step M w) (initial M) i=some u ∧ step M w u=none ∧ u.2.out=f w) ∧
   ∃ touched : List (Fin H × Nat), 2*touched.length ≤ K*logWidth w ∧
      ∀ i s, iter (step M w) (initial M) i=some s →
        ∀ h : Fin H, (h,(s.2.work h).past.length) ∈ touched

theorem poly_of_prints {f : Word → Word} (h : Stream.Prints 0 B f) :
    PolyLogSpace f := by
  refine ⟨H,compile B,cost B,H+2,4*H,?_⟩
  intro w
  obtain ⟨t,ht⟩ := h w (blank H) (fun _ _ => rfl)
  have r := exact_run w (f w) ht
  refine ⟨?_,cells H w,footprint B w (f w) r⟩
  obtain ⟨n,hn,e,_⟩ := r
  exact ⟨n,Nat.le_trans hn (polynomial_time _ _ ht),_,e,rfl,rfl⟩

end FixedOctal.OneHead
