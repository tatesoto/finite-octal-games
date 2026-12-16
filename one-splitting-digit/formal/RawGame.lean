import RawOptions

/-! Evaluation of the SG sequence from the literal octal digits, including
the empty position. The prefix table is generated in increasing order. -/
namespace StopOctal.Effective.Ground
open Binary WordCode

def values (R : Rules) (n : Nat) := (List.range n).map (game R)
def pushValue (R : Rules) (xs : List Nat) (n : Nat) :=
  xs ++ [mex (options R (look xs) n)]

theorem look_values (R : Rules) (n m : Nat) :
    look (values R n) m = if m<n then game R m else 0 := by
  unfold look values
  rw [List.getElem?_map]
  by_cases hm : m<n
  · rw [List.getElem?_range hm,ite_eq_left hm]
    rfl
  · rw [List.getElem?_eq_none (by simp;omega),ite_eq_right hm]
    rfl

theorem values_succ (R : Rules) (n : Nat) :
    values R (n+1) = pushValue R (values R n) n := by
  have he : game R n=mex (options R (look (values R n)) n) := by
    conv => lhs;rw [game]
    have hl : look (values R n) = (fun m => if m<n then game R m else 0) :=
      funext (look_values R n)
    simp only [hl,dite_eq_ite]
  unfold pushValue
  rw [←he]
  simp [values,List.range_succ]

theorem fold_game (R : Rules) (n : Nat) :
    (List.range n).foldl (pushValue R) []=values R n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih,values_succ];rfl

variable {X : Type} {C : Context X} {w : X → OctalWord} {n : X → Nat}

theorem values_ready (h : Computes C (fun x => Raw.emit (w x))) (hn : Number C n) :
    Gets C (fun x => values (parse (w x)) (n x)) := by
  have hn' : Gets C n := hn
  have hf := hn'.range.foldl (B:=fun _ => List Nat) (.nil _) (fun x => pushValue (parse (w x))) (by
    intro Y D p e xs k hs hk
    have hm : Gets D (fun y =>
        mex (options (parse (w (p y))) (look (xs y)) (k y))) :=
      mex_ready (options_ready (h.weaken e) hs hk.nat)
    exact hs.append (hm.cons (.nil _)))
  exact hf.eq (fun x => fold_game _ _)

theorem game_ready (h : Computes C (fun x => Raw.emit (w x))) (hn : Number C n) :
    Number C (fun x => game (parse (w x)) (n x)) := by
  have hv := lookup_ready (values_ready h hn.inc) hn
  apply hv.eq
  intro x
  dsimp only
  rw [look_values,ite_eq_left (Nat.lt_succ_self _)]

end StopOctal.Effective.Ground
