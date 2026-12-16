import XCostNat
import EffectivePair

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective List Stack Listed Assembler Timed
open FixedOctal Bits

variable {X : Type} {C : Context X} {f g : X → Word} {T U : X → Nat}

theorem prefix_pair (f g : Word) :
    f.reverse.foldl (fun (r : Word) b => true::b::r) (false::g)=pair f g := by
  induction f with
  | nil => rfl
  | cons b f ih => simp [Effective.pair_cons,ih,List.reverse_cons,List.foldl_append]

theorem pair_acc_len (v : Word) (g : Word) :
    (v.foldl (fun (r : Word) b => true::b::r) g).length=2*v.length+g.length := by
  induction v generalizing g with
  | nil => simp
  | cons b s ih => simp [ih];omega

theorem Runs.pair (hf : Runs C f T) (hg : Runs C g U) :
    Runs C (fun x => Effective.pair (f x) (g x))
      (fun x => U x+1+(T x+2*(f x).length+2)
        +(22*(f x).length+11*(g x).length+32)*(f x).length+2) := by
  have h := fold_bounded (repr:=id) (init:=fun x => false::g x) (step:=fun _ v b => true::b::v)
    hf.reverse (hg.cons false) (fun _ p => 5*p.2.length+6)
    (fun x => 22*(f x).length+11*(g x).length+32)
    (fun n _ b => (((current C (id : Word → Word) n).cons b).cons true).mono (by
           intro x;simp only [id];omega))
    (by
      intro x ys zs b e
      have h : ys.length≤(f x).length := by
        have h := congrArg List.length e
        simp at h
        omega
      simp only [id,List.length_cons,pair_acc_len]
      omega)
  simpa only [id,List.length_reverse,prefix_pair] using h

variable {r d : Nat} {s : Memory}

theorem split_time (hr : r≠d) (right : Bool) (x y : Word) (s : Memory) (hs : s r=Effective.pair x y) :
    InTime (splitPair r d right) s
      (put (put s r []) d ((if right then y else x).reverse++s d)) (3*x.length+2*y.length+5) := by
  induction x generalizing s with
  | nil =>
    rw [pair_nil] at hs
    have he := drain_done_time (set_here s r [])
      (saveTail r d right) (branch r skip (saveBit d right false) (saveBit d right true))
    cases right with
    | false =>
      have hx := clear_time r (put s r y)
      rw [overwrite,set_here] at hx
      apply (InTime.mono (drain_more_time hs hx he) (by simp;omega)).target
      simp [← set_other s r [] (Ne.symm hr),put_same]
    | true =>
      have hx := reverse_time hr (put s r y)
      rw [overwrite,set_here,set_other _ _ _ (Ne.symm hr)] at hx
      have hh := drain_done_time (r:=r) (s:=put (put s r []) d (y.reverse++s d))
        (by simp [hr]) (saveTail r d true) (branch r skip (saveBit d true false) (saveBit d true true))
      exact (drain_more_time hs hx hh).mono (by simp;omega)
  | cons b xs ih =>
    rw [pair_cons] at hs
    let t := put s r (Effective.pair xs y)
    have vr : put (put s r (b::Effective.pair xs y)) r (Effective.pair xs y)=t := overwrite _ _ _ _
    cases right with
    | true =>
      have hb : InTime (branch r skip (saveBit d true false) (saveBit d true true))
          (put s r (b::Effective.pair xs y)) t 2 := by
        have h := skip_time t
        have e (b : Bool) : (if b then saveBit d true true else saveBit d true false)=skip := by cases b <;> rfl
        exact branch_bit_time (Z:=saveBit d true false) (O:=saveBit d true true) (set_here s r (b::Effective.pair xs y)) (by rw [e,vr];exact h) skip
      apply (InTime.mono (drain_more_time hs hb (ih t (set_here _ _ _))) (by simp;omega)).target
      simp [t,Ne.symm hr]
    | false =>
      have hb : InTime (branch r skip (saveBit d false false) (saveBit d false true))
          (put s r (b::Effective.pair xs y)) (put t d (b::s d)) 2 := by
        have h := bit_time d b t
        rw [show t d=s d from set_other _ _ _ (Ne.symm hr)] at h
        have e (b : Bool) : (if b then saveBit d false true else saveBit d false false)=Assembler.push d b := by
          cases b <;> rfl
        exact branch_bit_time (Z:=saveBit d false false) (O:=saveBit d false true) (set_here s r (b::Effective.pair xs y)) (by rw [e,vr];exact h) skip
      apply (InTime.mono (drain_more_time hs hb (ih _ (by simp [t,hr]))) (by simp;omega)).target
      rw [commute t (b::s d) [] (Ne.symm hr)]
      simp [t]

theorem projection_pair (right : Bool) (h : Runs C (fun x => Effective.pair (f x) (g x)) T) :
    Runs C (fun x => if right then g x else f x)
      (fun x => T x+5*(f x).length+4*(g x).length+7) := by
  have hr : Runs C (fun x => (if right then g x else f x).reverse)
      (fun x => T x+(3*(f x).length+2*(g x).length+5)) := by
    intro n hn
    obtain ⟨B,hB⟩ := h (n+1) (by omega)
    refine ⟨Assembler.seq B (splitPair (n+1) n right),fun x s hx hs => ?_⟩
    apply ((hB x s hx (hs.above (by omega))).seq
      (split_time (by omega : n+1≠n) right (f x) (g x) _ (set_here _ _ _))).target
    rw [overwrite,restore (hs _ (by omega : n≤n+1))]
    simp [hs.absent]
  have a := (hr.reverse.eq (fun x => List.reverse_reverse _))
  cases right <;> apply a.mono <;> intro x <;> simp <;> omega

theorem fst (h : Runs C (fun x => Effective.pair (f x) (g x)) T) :
    Runs C f (fun x => T x+5*(f x).length+4*(g x).length+7) := projection_pair false h

theorem snd (h : Runs C (fun x => Effective.pair (f x) (g x)) T) :
    Runs C g (fun x => T x+5*(f x).length+4*(g x).length+7) := projection_pair true h

theorem pair_length (f g : Word) : (Effective.pair f g).length=2*f.length+g.length+1 := by
  induction f with
  | nil => simp [Effective.pair_nil]
  | cons b t ih => simp [Effective.pair_cons,ih];omega

end FixedOctal.Cost

