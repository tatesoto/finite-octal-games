import XTimeBase
import StackMemory

set_option autoImplicit false

/-! Time-aware forms of the relocatable, executable stack macros.
Their counters are natural numbers in the proof only; each counted step
is one command of a machine with finitely many Boolean stacks. -/
namespace FixedOctal.Timed
open StopOctal Steps Stack Listed Assembler

def InTime (B : Block) (s t : Memory) (T : Nat) :=
  Within (step B.flow) (B.entry s) (B.exit t) T

variable {B C : Block} {s t u : Memory} {T U : Nat}

theorem lift_iter {α β : Type} {f : α → Option α} {g : β → Option β}
    (m : α → β) (h : ∀ x y, f x=some y → g (m x)=some (m y))
    {n : Nat} {x y : α} (p : iter f x n=some y) :
    iter g (m x) n=some (m y) := by
  induction n generalizing y with
  | zero =>
    cases p
    rfl
  | succ n ih =>
    rw [iter] at p
    cases e : iter f x n with
    | none => simp [e] at p
    | some z =>
      rw [iter,ih e]
      exact h z y (by simpa [e] using p)

theorem InTime.embed (h : InTime B s t T) (C : Block) (f : B.Label → C.Label)
    (k : Option C.Label)
    (he : ∀ q, C.cmd (f q)=(B.cmd q).mapPC (link f k)) :
    Within (step C.flow) (some (f B.first),s) (k,t) T := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn,lift_iter (fun x : B.State => (link f k x.1,x.2)) (by
    rintro ⟨o,s⟩ y hy
    cases o with
    | none => cases hy
    | some q =>
      change act s (B.cmd q)=some y at hy
      change act s (C.cmd (f q))=_
      rw [he,relabel,hy]
      rfl) h⟩

theorem InTime.seq (h : InTime B s t T) (k : InTime C t u U) :
    InTime (Assembler.seq B C) s u (T+U) :=
  (h.embed (Assembler.seq B C) Sum.inl (some (.inr C.first)) (fun _ => rfl)).trans
    (k.embed (Assembler.seq B C) Sum.inr none (fun _ => rfl))

theorem InTime.mono (h : InTime B s t T) (e : T≤U) : InTime B s t U := Within.mono h e

theorem InTime.target (h : InTime B s t T) (e : t=u) : InTime B s u T := e ▸ h

theorem skip_time (s : Memory) : InTime skip s s 1 := ⟨1,Nat.le_refl _,rfl⟩

theorem bit_time (r : Nat) (b : Bool) (s : Memory) :
    InTime (Assembler.push r b) s (put s r (b::s r)) 1 := ⟨1,Nat.le_refl _,rfl⟩

variable {r d j : Nat} {E Z O : Block} {b : Bool} {xs : Binary.Bits}

theorem fork_end_time (h : s r=[]) (k : InTime E s t T) (Z O : Block) (a : Bool) :
    InTime (fork r E Z O a) s t (1+T) := by
  have e := k.embed (fork r E Z O a) (fun x => .inr (.inl x)) none (fun _ => rfl)
  apply Within.trans _ e
  apply Within.one
  simp [step,Block.entry,Block.flow,fork,act,h]

theorem fork_body_time (h : s r=b::xs) (k : InTime (if b then O else Z) (put s r xs) t T)
    (E : Block) (a : Bool) :
    let C := fork r E Z O a
    Within (step C.flow) (C.entry s) (if a then C.entry t else C.exit t) (1+T) := by
  cases b with
  | false =>
    have e := k.embed (fork r E Z O a) (fun x => .inr (.inr (.inl x)))
      (if a then some (.inl ()) else none) (fun _ => rfl)
    cases a <;> apply Within.trans _ e <;> apply Within.one <;>
      simp [step,Block.entry,Block.flow,fork,act,h]
  | true =>
    have e := k.embed (fork r E Z O a) (fun x => .inr (.inr (.inr x)))
      (if a then some (.inl ()) else none) (fun _ => rfl)
    cases a <;> apply Within.trans _ e <;> apply Within.one <;>
      simp [step,Block.entry,Block.flow,fork,act,h]

theorem drain_done_time (h : s r=[]) (Z O : Block) :
    InTime (drain r Z O) s s 2 :=
  fork_end_time h (skip_time s) Z O true

theorem drain_more_time (h : s r=b::xs)
    (k : InTime (if b then O else Z) (put s r xs) t T)
    (w : InTime (drain r Z O) t u U) :
    InTime (drain r Z O) s u ((1+T)+U) :=
  (fork_body_time h k skip true).trans w

theorem branch_done_time (h : s r=[]) (k : InTime E s t T) (Z O : Block) :
    InTime (branch r E Z O) s t (1+T) := fork_end_time h k Z O false

theorem branch_bit_time (h : s r=b::xs)
    (k : InTime (if b then O else Z) (put s r xs) t T) (E : Block) :
    InTime (branch r E Z O) s t (1+T) := fork_body_time h k E false

theorem clear_time (r : Nat) (s : Memory) :
    InTime (clear r) s (put s r []) (2*(s r).length+2) := by
  generalize he : s r=xs
  induction xs generalizing s with
  | nil => simpa [clear,restore he] using drain_done_time he skip skip
  | cons b xs ih =>
    have hb : InTime (if b then skip else skip) (put s r xs) (put s r xs) 1 := by
      simpa using skip_time (put s r xs)
    exact ((drain_more_time he hb (ih _ (set_here s r xs))).target
       (overwrite _ _ _ _)).mono (by simp;omega)

theorem reverse_time (h : r≠d) (s : Memory) :
    InTime (reverseTo r d) s (put (put s r []) d ((s r).reverse++s d))
      (2*(s r).length+2) := by
  generalize he : s r=xs
  induction xs generalizing s with
  | nil =>
    apply (drain_done_time he _ _).target
    simp [restore he,put_same]
  | cons b xs ih =>
    have hb : InTime (if b then Assembler.push d true else Assembler.push d false)
        (put s r xs) (put (put s r xs) d (b::s d)) 1 := by
      have hp := bit_time d b (put s r xs)
      rw [set_other _ _ _ (Ne.symm h)] at hp
      cases b <;> exact hp
    apply (InTime.mono (drain_more_time he hb (ih _ (by simp [h]))) (by simp;omega)).target
    rw [commute (put s r xs) (b::s d) [] (Ne.symm h)]
    simp

theorem twice_time (h : d≠j) (b : Bool) (s : Memory) :
    InTime (twice d j b) s (put (put s d (b::s d)) j (b::s j)) 2 := by
  have hp := bit_time j b (put s d (b::s d))
  rw [set_other _ _ _ (Ne.symm h)] at hp
  exact (bit_time d b s).seq hp

theorem duplicate_time (hr : r≠d) (hj : r≠j) (hd : d≠j) (s : Memory) :
    InTime (duplicateTo r d j) s
      (put (put (put s r []) d ((s r).reverse++s d)) j ((s r).reverse++s j))
      (3*(s r).length+2) := by
  generalize he : s r=xs
  induction xs generalizing s with
  | nil =>
    apply (drain_done_time he _ _).target
    simp [restore he,put_same]
  | cons b xs ih =>
    have hb : InTime (if b then twice d j true else twice d j false) (put s r xs)
        (put (put (put s r xs) d (b::s d)) j (b::s j)) 2 := by
      have e := twice_time hd b (put s r xs)
      rw [set_other _ _ _ (Ne.symm hr),set_other _ _ _ (Ne.symm hj)] at e
      cases b <;> exact e
    apply (InTime.mono (drain_more_time he hb (ih _ (by simp [hr,hj]))) (by simp;omega)).target
    funext i
    by_cases hij : i=j
    · subst i;simp
    by_cases hid : i=d
    · subst i;simp [hd]
    by_cases hir : i=r
    · subst i;simp [hr,hj]
    simp [hij,hid,hir]

theorem copy_time (hr : r≠d) (hj : r≠j) (hd : d≠j) (s : Memory)
    (hs : s d=[]) (ht : s j=[]) :
    InTime (copy r d j) s (put s d (s r)) (5*(s r).length+4) := by
  apply (InTime.mono ((reverse_time hj s).seq
    (duplicate_time (Ne.symm hj) (Ne.symm hd) hr _)) (by simp [ht];omega)).target
  funext i
  by_cases hi : i=r
  · subst i;simp [hr,hj,ht]
  by_cases hi' : i=d
  · subst i;simp [hd,Ne.symm hr,ht,hs]
  by_cases hi'' : i=j
  · subst i;simp [Ne.symm hd,Ne.symm hj,ht]
  simp [hi,hi',hi'']

theorem replace_time (hr : r≠d) (hj : r≠j) (hd : d≠j) (s : Memory) (ht : s j=[]) :
    InTime (replaceTo r d j) s (put (put s r []) d (s r))
      (2*(s d).length+4*(s r).length+6) := by
  apply (InTime.mono ((clear_time d s).seq ((reverse_time hj _).seq
    (reverse_time (Ne.symm hd) _))) (by simp [ht,hr,Ne.symm hd];omega)).target
  funext i
  by_cases hi : i=r
  · subst i;simp [hr,hj]
  by_cases hi' : i=d
  · subst i;simp [hr,hd,Ne.symm hr,Ne.symm hd,ht]
  by_cases hi'' : i=j
  · subst i;simp [Ne.symm hj,Ne.symm hd,ht]
  simp [hi,hi',hi'']

end FixedOctal.Timed

