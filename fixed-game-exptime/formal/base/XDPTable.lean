import XDPMex

/-! Program for the actual Grundy table. The induction is uniform in
the tape context and the size scale; no validity promise is used. -/
set_option autoImplicit false
namespace FixedOctal.DP
open StopOctal Effective Assembler Listed FixedOctal Bits Cost

theorem tab_size (R : Rules) (p i : Nat) (hi : i≤p) :
    (packed (Table.tab R i)).length ≤ i * (Table.budget R p+1) := by
  induction i with
  | zero => simp [packed,Table.tab]
  | succ i ih =>
    have a := ih (by omega)
    have b := Nat.le_trans (next_bound R (Table.tab R i) i)
      (Table.monotone_budget R (show i≤p by omega))
    unfold packed at *
    unfold Effective.num at a
    simp only [Table.tab,List.flatMap_append,List.length_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Effective.num,List.length_replicate,
      List.length_cons,List.length_nil,Nat.succ_mul]
    omega

variable {X : Type} {C : Context X} {s p : X → Nat}

theorem poly_tab (R : Rules) (l : Local C) (j : PolyN C s p) :
    Poly C s (fun x => packed (Table.tab R (p x))) := by
  let code := prodCode Effective.num packed
  have cur := Poly.current (C:=C) s code C.size
  have next := poly_next R (l.extends code C.size) cur.right cur.left
  let f := fun (_ : X) (i : Nat) (t : List Nat) => t ++ [mex (Table.seek R t i)]
  have step : Poly (C.extend code C.size) (wt s code)
      (fun x => packed (f x.1 x.2.1 x.2.2)) := by
    apply (cur.right.append (next.append (Poly.constant _ _ [false]))).eq
    intro x
    simp [packed,f]
  have g := j.as_num.mul ((poly_budget R j).as_num.addC 1)
  refine Poly.primitive (repr:=packed) l j (fun _ i => Table.tab R i)
    (Poly.constant _ _ []) f step _ g (fun _ _ => rfl) ?_
  intro x i hi
  exact Nat.le_trans (tab_size R _ i hi) (Nat.mul_le_mul_right _ hi)

theorem poly_game (R : Rules) (l : Local C) (j : PolyN C s p) :
    PolyN C s (fun x => game R (p x)) := by
  have t := poly_tab R l (j.plus (Poly.numeral _ _ 1))
  apply (poly_at l t j).eq
  intro x
  simp only [at_packed]
  exact congrArg Effective.num (Table.compute_spec R (p x))

end FixedOctal.DP
