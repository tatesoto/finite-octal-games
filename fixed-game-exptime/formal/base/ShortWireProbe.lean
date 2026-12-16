import ShortLift

/-! A possible wire difference with the same signature as a marked
    difference must join exactly its stated source and target shapes. -/

namespace Octal.Binary.Short.Board

def wired (z : Int) : Bool :=
  let n := key z
  ((0x20400000008000000800020004020002000000080000000081000002000040000004400040000800000100040000020400000009001000000100000020000000000000000800200000002100400408200000000000000008002000000000020000080000000000800001000002000000000040040008800000100 : Nat) >>> (n%997))%2 == 1 &&
  ((0x10000201000000001000008200000004400000000400000200000004000000000004000200080002000000008000800100080000000000000000801000800200008000200006000000000208000120100000000000004200000082000800008200000004402000400000000000020001000000000000200010080000 : Nat) >>> (n%1009))%2 == 1 &&
  ((0x21000008001000001020000000001000009000000000400000400000000000000000000000018000002000800000900000100000000004000000010a00002204002000000000100200100000000001800000000280000881000000000000000080002000080001100400100080000280020000000000000000 : Nat) >>> (n%1013))%2 == 1

def wd (x y : Shape) := paint probe y - paint probe x

def permit (s t : Option Bool) : Bool := s.isNone || s != t

def byShape (x y : Shape) : Bool :=
  (wire x y == wired (wd x y)) &&
  (!wire x y || ((paint par y - paint par x) % 2 == 1 &&
    permit (pSlot x) (pSlot y) && permit (aSlot x) (aSlot y)))

def outlets : List (Shape × Shape) :=
  shapes.flatMap fun x => (shapes.filter (wire x)).map (fun y => (x,y))

def sep (u v : Shape × Shape) : Bool :=
  wd u.1 u.2 != wd v.1 v.2 || u == v

set_option maxHeartbeats 12000000

theorem by_shape (x y : Shape) : byShape x y = true := by
  have h : (shapes.all fun a => shapes.all (byShape a)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h x (all_shapes x)) y (all_shapes y)

theorem sep_all : (outlets.all fun u => outlets.all (sep u)) = true := by decide +kernel

theorem awire {x y : Shape} (h : wire x y = true) : (x,y) ∈ outlets := by
  exact List.mem_flatMap.mpr ⟨x,all_shapes x,List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨all_shapes y,h⟩,rfl⟩⟩

theorem wire_probe (x y : Shape) : wire x y = wired (wd x y) :=
  beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (by_shape x y)).1

theorem wire_info {x y : Shape} (h : wire x y = true) :
    (paint par y - paint par x) % 2 = 1 ∧
    permit (pSlot x) (pSlot y) = true ∧ permit (aSlot x) (aSlot y) = true := by
  have hh := ((Bool.and_eq_true _ _).mp (by_shape x y)).2
  simp [h] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem unique_shape {s t x y : Shape} (h : wire s t = true) (e : wd s t = wd x y) :
    (s,t) = (x,y) := by
  have h' : wire x y = true := by rw [wire_probe,← e,← wire_probe,h]
  have g := List.all_eq_true.mp (List.all_eq_true.mp sep_all _ (awire h)) _ (awire h')
  simpa [sep,e] using g

end Octal.Binary.Short.Board
