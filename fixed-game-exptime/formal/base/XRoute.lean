import XPairFire
import ShortRun

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

def supportingShapes : Shape → Option (Shape × Shape)
  | .lane .Y r => some (.lane .padY r,.Q)
  | .lane .U r => some (.lane .Y r,.b .D)
  | .lane .T r => some (.lane .X r,.b .D)
  | .sum false src => some (.lane .T (firstInput src),.lane .T .aux)
  | .sum true src => some (.sum false src,.ra)
  | .Z => some (.lane .X (.fixed .final),.b .A)
  | .E j => some (.lane .T (.fixed (.reserve j)),.b .D)
  | .O j => some (.lane .U (.fixed (.reserve j)),.b .A)
  | _ => none

def routingTest (x y : Shape) : Bool :=
  let r := trigger x y
  (r==trigger y x) &&
  (match r with
  | none => true
  | some (c,_) =>
    match supportingShapes c with
    | none => true
    | some (u,v) => decide ((x=u ∧ y=v) ∨ (y=u ∧ x=v)))

set_option maxHeartbeats 5000000 in
theorem routing_ok (x y : Shape) :
    routingTest x y=true := by
  have v : (shapes.all fun x => shapes.all (routingTest x))=true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp v x (all_shapes x)) y (all_shapes y)

theorem trigger_comm (x y : Shape) : trigger x y=trigger y x := by
  have k := (Bool.and_eq_true_iff.mp (routing_ok x y)).1
  simpa using k

theorem exact_roles {x y c u v : Shape} {z : Nat}
    (f : trigger x y=some (c,z)) (h : supportingShapes c=some (u,v)) :
    (x=u ∧ y=v) ∨ (y=u ∧ x=v) := by
  have k := (Bool.and_eq_true_iff.mp (routing_ok x y)).2
  simpa [f,h] using k

def Fires.flip {w : Nat} {S : Signals w} {c : Site w} {u : Int} {v : Nat}
    (F : Fires S c u v) : Fires S c u v :=
  ⟨F.b,F.a,F.hb,F.ha,(trigger_comm _ _).trans F.names,by rw [Int.add_comm (addr w F.b) (addr w F.a)]; exact F.base,
    F.j,F.i,by rw [Int.add_comm];exact F.time,F.bVal,F.aVal,F.bp,F.ap,by rw [Nat.xor_comm];exact F.color⟩

theorem Fires.ordered {w : Nat} {S : Signals w} {c : Site w} {k : Int} {z : Nat}
    (f : Fires S c k z) {u v : Shape} (h : supportingShapes c.tag=some (u,v)) :
    ∃ g : Fires S c k z, g.a.tag=u ∧ g.b.tag=v := by
  rcases exact_roles f.names h with p|p
  · exact ⟨f,p⟩
  · exact ⟨f.flip,p⟩

end FixedOctal.Board
