import StackBlocks

/-!
Memory macros: clear, reverse-transfer, reverse-duplicate, copy and
replacement. No data are lost from registers not named by a macro.
-/
namespace StopOctal.Assembler
open StopOctal.Listed StopOctal.Binary
variable {r d j : Nat} {v u : Bits} {s : Memory}

@[simp] theorem set_here (s : Memory) (r : Nat) (x : Bits) : put s r x r=x := by
  simp [put]

@[simp] theorem set_other (s : Memory) (r : Nat) (x : Bits) (h : j≠r) :
    put s r x j=s j := by simp [put,h]

@[simp] theorem overwrite (s : Memory) (r : Nat) (x y : Bits) :
    put (put s r x) r y=put s r y := by
  funext i
  by_cases h : i=r <;> simp [h]

theorem commute (s : Memory) (x y : Bits) (h : r≠d) :
    put (put s r x) d y=put (put s d y) r x := by
  funext i
  by_cases hr : i=r
  · subst i
    simp [h]
  · by_cases hd : i=d <;> simp [hd,hr,Ne.symm h]

theorem restore (h : s r=v) : put s r v=s := by rw [← h,put_same]

theorem Block.Runs.target {B : Block} {s t u : Memory} (h : B.Runs s t) (he : t=u) :
    B.Runs s u := he ▸ h

def clear (r : Nat) := drain r skip skip

theorem clear_run (r : Nat) (s : Memory) : (clear r).Runs s (put s r []) := by
  generalize he : s r=xs
  induction xs generalizing s with
  | nil => exact (drain_empty he skip skip).target (restore he).symm
  | cons b xs ih =>
    have hb : (if b then skip else skip).Runs (put s r xs) (put s r xs) := by
      simp [skip_run]
    exact (drain_bit he hb (ih _ (set_here s r xs))).target (overwrite _ _ _ _)

def reverseTo (r d : Nat) := drain r (push d false) (push d true)

theorem reverse_run (h : r≠d) (s : Memory) :
    (reverseTo r d).Runs s (put (put s r []) d ((s r).reverse ++ s d)) := by
  generalize he : s r=xs
  induction xs generalizing s with
  | nil =>
    apply (drain_empty he _ _).target
    simp [restore he,put_same]
  | cons b xs ih =>
    have hb : (if b then push d true else push d false).Runs
        (put s r xs) (put (put s r xs) d (b::s d)) := by
      have hp := push_run d b (put s r xs)
      rw [set_other _ _ _ (Ne.symm h)] at hp
      cases b <;> exact hp
    apply (drain_bit he hb (ih _ (by simp [h]))).target
    rw [commute (put s r xs) (b::s d) [] (Ne.symm h)]
    simp

def twice (d j : Nat) (b : Bool) := seq (push d b) (push j b)

def duplicateTo (r d j : Nat) := drain r (twice d j false) (twice d j true)

theorem twice_run (h : d≠j) (b : Bool) (s : Memory) : (twice d j b).Runs s
    (put (put s d (b::s d)) j (b::s j)) := by
  have hp := push_run j b (put s d (b::s d))
  rw [set_other _ _ _ (Ne.symm h)] at hp
  exact (push_run d b s).seq hp

theorem duplicate_run (hr : r≠d) (hj : r≠j) (hd : d≠j) (s : Memory) :
    (duplicateTo r d j).Runs s
      (put (put (put s r []) d ((s r).reverse ++ s d)) j ((s r).reverse ++ s j)) := by
  generalize he : s r=xs
  induction xs generalizing s with
  | nil =>
    apply (drain_empty he _ _).target
    simp [restore he,put_same]
  | cons b xs ih =>
    have hb : (if b then twice d j true else twice d j false).Runs
        (put s r xs) (put (put (put s r xs) d (b::s d)) j (b::s j)) := by
      have hp := twice_run hd b (put s r xs)
      rw [set_other _ _ _ (Ne.symm hr),set_other _ _ _ (Ne.symm hj)] at hp
      cases b <;> exact hp
    apply (drain_bit he hb (ih _ (by simp [hr,hj]))).target
    funext i
    by_cases hij : i=j
    · subst i; simp
    by_cases hid : i=d
    · subst i; simp [hd]
    by_cases hir : i=r
    · subst i; simp [hr,hj]
    simp [hij,hid,hir]

/-- Copy source r to empty d using empty scratch j, preserving r. -/
def copy (r d j : Nat) := seq (reverseTo r j) (duplicateTo j r d)

theorem copy_run (hr : r≠d) (hj : r≠j) (hd : d≠j)
    (hs : s d=[]) (ht : s j=[]) :
    (copy r d j).Runs s (put s d (s r)) := by
  apply ((reverse_run hj s).seq (duplicate_run (Ne.symm hj) (Ne.symm hd) hr _)).target
  funext i
  by_cases hi : i=r
  · subst i
    simp [hr,hj,ht]
  by_cases hi' : i=d
  · subst i
    simp [hd,Ne.symm hr,ht,hs]
  by_cases hi'' : i=j
  · subst i
    simp [Ne.symm hd,Ne.symm hj,ht]
  simp [hi,hi',hi'']

/-- Overwrite d by r, leaving both r and scratch j empty. -/
def replaceTo (r d j : Nat) := seq (clear d) (seq (reverseTo r j) (reverseTo j d))

theorem replace_run (hr : r≠d) (hj : r≠j) (hd : d≠j) (ht : s j=[]) :
    (replaceTo r d j).Runs s (put (put s r []) d (s r)) := by
  apply ((clear_run d s).seq ((reverse_run hj _).seq (reverse_run (Ne.symm hd) _))).target
  funext i
  by_cases hi : i=r
  · subst i; simp [hr,hj]
  by_cases hi' : i=d
  · subst i; simp [hr,hd,Ne.symm hr,Ne.symm hd,ht]
  by_cases hi'' : i=j
  · subst i; simp [Ne.symm hd,Ne.symm hj,ht]
  simp [hi,hi',hi'']

end StopOctal.Assembler


