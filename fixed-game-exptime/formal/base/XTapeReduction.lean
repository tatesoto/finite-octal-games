import XSingle
import XOneReduction

set_option autoImplicit false

/-! Constant-alphabet Turing transducer form of the reduction. -/
namespace FixedOctal.OneHead.Physical
open StopOctal Steps Listed FixedOctal Bits Standard

variable {H : Nat} {B : Stream.Block H} {w : Word}

def bitcode : Option Bool → Bool × Bool
  | none => (false,false)
  | some b => (true,b)

def cellcode (x : Cell H) : Fin H → Bool × Bool := fun h => bitcode (x h)

theorem cellcode_injective (x y : Cell H) (e : cellcode x=cellcode y) : x=y := by
  funext h
  have a := congrFun e h
  change bitcode (x h)=bitcode (y h) at a
  generalize x h = u at a ⊢
  generalize y h = v at a ⊢
  cases u <;> cases v <;> simp_all [bitcode]

theorem tick_laws {M : Machine H} {s t : Config M}
    (h : tick M w s = some t) (p : s.2.pos ≤ w.length+1) :
    t.2.pos ≤ w.length+1 ∧ t.2.head ≤ s.2.head+1 ∧ s.2.head ≤ t.2.head+1 ∧
    (t.2.out=s.2.out ∨ ∃ b,t.2.out=s.2.out++[b]) ∧
    ∀ j, j≠s.2.head → t.2.tape j=s.2.tape j := by
  change runIns w s.2 (M.code s.1) = some t at h
  cases op : M.code s.1 with
  | halt => rw [op,runIns] at h; contradiction
  | go a | read f =>
    rw [op,runIns,Option.some.injEq] at h
    subst t
    exact ⟨p,Nat.le_succ _,Nat.le_succ _,.inl rfl,fun _ _ => rfl⟩
  | emit b a =>
    rw [op,runIns,Option.some.injEq] at h
    subst t
    exact ⟨p,Nat.le_succ _,Nat.le_succ _,.inr ⟨b,rfl⟩,fun _ _ => rfl⟩
  | move d a =>
    rw [op,runIns,Option.some.injEq] at h
    subst t
    exact ⟨by cases d <;> simp <;> omega,Nat.le_succ _,Nat.le_succ _,.inl rfl,fun _ _ => rfl⟩
  | work i f =>
    rw [op,runIns,Option.some.injEq] at h
    subst t
    cases f (decide (s.2.head=0)) (s.2.tape s.2.head i) with
    | mk e q =>
      cases e <;> simp [changeCell,write,put,p] <;>
        (try constructor) <;> first | omega | (intro j hj; simp [hj])

theorem head_bound (B : Stream.Block H) (w x : Word) {T : Nat}
    (r : Run B w (initial (compile B)) (result B x) T)
    (i : Nat) (s : Config (compile B)) (hi : iter (tick (compile B) w) (init (compile B)) i=some s) :
    s.2.head ≤ logWidth w := by
  have ok := spaces B w x r
  obtain ⟨t,_,e,_⟩ := r
  have endAt := (tick_iter B e).2
  have stop : iter (tick (compile B) w) (init (compile B)) (t+1)=none := by
    rw [iter,endAt,Option.bind_some]
    rfl
  have le := (suffix hi stop).1
  cases sec : iter (step (compile B) w) (initial (compile B)) i with
  | none =>
    have bad := (suffix e sec).1
    omega
  | some y =>
    rw [(tick_iter B sec).2,Option.some.injEq] at hi
    subst s
    exact head_le B (ok _ _ sec)

/-- Input confinement, append-only time cost and the untouched
infinite suffix are consequences of the literal transitions. -/
theorem addresses (B : Stream.Block H) (w x : Word) {T : Nat}
    (r : Run B w (initial (compile B)) (result B x) T)
    (i : Nat) (s : Config (compile B)) (hi : iter (tick (compile B) w) (init (compile B)) i=some s) :
    s.2.pos ≤ w.length+1 ∧ s.2.out.length ≤ i ∧
      (∀ j, logWidth w < j → s.2.tape j=fun _ => none) := by
  induction i generalizing s with
  | zero =>
    rw [iter,Option.some.injEq] at hi
    subst s
    exact ⟨Nat.zero_le _,Nat.le_refl _,fun _ _ => rfl⟩
  | succ i ih =>
    rw [iter] at hi
    cases e : iter (tick (compile B) w) (init (compile B)) i with
    | none => rw [e] at hi; contradiction
    | some y =>
      rw [e,Option.bind_some] at hi
      obtain ⟨py,zy,cy⟩ := ih y e
      obtain ⟨p,_,_,out,free⟩ := tick_laws hi py
      refine ⟨p,?_,?_⟩
      · rcases out with q|⟨b,q⟩
        · rw [q]; omega
        · rw [q,List.length_append]; simp; exact zy
      · intro j hj
        have := head_bound B w x r _ _ e
        rw [free j (by omega)]
        exact cy j hj

/-- One input head, one work head over a fixed H-track alphabet,
one write-only output. Every visited work position, even if erased,
counts. The fixed absolute origin is marked structurally. -/
def Computes (M : Machine H) (f : Word → Word) (C d K : Nat) : Prop :=
  ∀ w : Word, ∃ t ≤ C*(w.length+1)^d, ∃ z : Config M,
    iter (tick M w) (init M) t=some z ∧ tick M w z=none ∧ z.2.out=f w ∧
    ∃ width : Nat, 2*H*width ≤ K * logWidth w ∧
      ∀ i y, iter (tick M w) (init M) i=some y →
         y.2.head < width ∧ y.2.pos ≤ w.length+1 ∧ y.2.out.length ≤ i ∧
         ∀ j, width ≤ j → y.2.tape j=fun _ => none

def LogReduction (f : Word → Word) : Prop :=
  ∃ H, ∃ M : Machine H, ∃ C d K, Computes M f C d K

theorem compiled {f : Word → Word} (h : Stream.Prints 0 B f) :
    Computes (compile B) f (cost B) (H+2) (4*H) := by
  intro w
  obtain ⟨t,ht⟩ := h w (blank H) (fun _ _ => rfl)
  have r := exact_run w (f w) ht
  have htBound := head_bound B w (f w) r
  have hcells := addresses B w (f w) r
  have count := (footprint B w (f w) r).1
  rw [cells_count,←Nat.mul_assoc] at count
  obtain ⟨i,hi,ei,_⟩ := r
  refine ⟨i,Nat.le_trans hi (polynomial_time w _ ht),_,(tick_iter B ei).2,
    rfl,rfl,logWidth w+1,count,?_⟩
  intro j y h
  exact ⟨Nat.lt_succ_of_le (htBound _ _ h),hcells _ _ h⟩

theorem of_prints {f : Word → Word} (h : Stream.Prints 0 B f) : LogReduction f :=
  ⟨_,_,_,_,_,compiled h⟩

def Hard (L : Word → Prop) : Prop :=
  ∀ f, Standard.EXP f → ∃ F : Word → Word,
    LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
    (∀ w, Bits.Valid (F w) ∧ (L (F w) ↔ f w=true))

variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop}
    (P : Port ed Z J S) (hc : 0<c) (hj : 65*J<FixedOctal.Block.Q c)
    (hz : Z<FixedOctal.Block.Q c)
    (b : Nat) (hS : Port.Selects c S (fun w => Mass.lang strict b w=true))
include P hc hj hz b hS

theorem reduce_game {f : Word → Bool} (h : Standard.EXP f) :
    ∃ F : Word → Word, LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      ∀ w, Bits.Valid (F w) ∧
        (FixedOctal.Wins (ed.rules true true) (F w) ↔ f w=true) ∧
        (FixedOctal.Loses (ed.rules true true) (F w) ↔ f w=false) := by
  rcases h with ⟨C,d,D,hD⟩
  let F := fun w => FixedOctal.Block.encode c Z J (completeInput D C d w)
  have p : Stream.Prints 0
      (Stream.octalReduction (Binary.encode (accepting D)) d C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  refine ⟨F,of_prints p,?_,?_⟩
  · intro x y hxy
    exact reduce_word_inj (FixedOctal.Block.encode_inj hc P.scale_pos hj hxy)
  · intro u
    refine ⟨FixedOctal.Block.canonical_encode P.scale_pos _,?_⟩
    have r := P.reduction hc hj hz hS (completeInput D C d u)
    rw [completeInput_law f D hD b u] at r
    simpa only [F,Bool.not_eq_true] using r

theorem hard_pair :
    Hard (FixedOctal.Wins (ed.rules true true)) ∧
    Hard (FixedOctal.Loses (ed.rules true true)) := by
  constructor
  · intro f hf
    obtain ⟨F,p,i,r⟩ := reduce_game P hc hj hz b hS hf
    exact ⟨F,p,i,fun w => ⟨(r w).1,(r w).2.1⟩⟩
  · intro f hf
    obtain ⟨F,p,i,r⟩ := reduce_game P hc hj hz b hS hf.compl
    exact ⟨F,p,i,fun w => ⟨(r w).1,by simpa using (r w).2.2⟩⟩

end FixedOctal.OneHead.Physical
