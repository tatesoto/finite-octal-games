import Prefix466
/-! Complete code and support size of the second witness. A row has
    60 fractional digits; only the last row has fewer. -/
namespace Small466
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def part (lo len : Nat) (s : String) (w : Nat) : Prop :=
  s.toList = (List.range' lo len).map (fun d => Char.ofNat (48 + rules.digit d)) ∧
  ((List.range' lo len).filter (fun d => rules.digit d != 0)).length = w

theorem together {lo n m a b : Nat} {s t : String}
    (h : part lo n s a) (k : part (lo+n) m t b) :
    part lo (n+m) (s++t) (a+b) := by
  unfold part
  rw [← List.range'_append_1, List.map_append, List.filter_append,
    List.length_append, String.toList_append,h.1,k.1,h.2,k.2]
  exact ⟨rfl,rfl⟩

def row0 : String := "311001300100200100000001010000022100010001002000000000000000"
theorem check0 : part 1 60 row0 16 := by
  unfold part
  decide +kernel

def row1 : String := "000000010000000000000000000000000002000000000000000000000000"
theorem check1 : part 61 60 row1 2 := by
  unfold part
  decide +kernel

def row2 : String := "000000000000000000000000000000000000000000000000000000000000"
theorem check2 : part 121 60 row2 0 := by
  unfold part
  decide +kernel

def row3 : String := "000000000000010001400140000000000000000000000000000000000000"
theorem check3 : part 181 60 row3 5 := by
  unfold part
  decide +kernel

def row4 : String := "000000000000000000000000000000000000000000000000000000000000"
theorem check4 : part 241 60 row4 0 := by
  unfold part
  decide +kernel

def row5 : String := "000000000000000000000000000000000000000000000000000000000000"
theorem check5 : part 301 60 row5 0 := by
  unfold part
  decide +kernel

def row6 : String := "000000000000000000000000000000000000000000000000000000000000"
theorem check6 : part 361 60 row6 0 := by
  unfold part
  decide +kernel

def row7 : String := "0000000000000000000000000000000000000001010001"
theorem check7 : part 421 46 row7 3 := by
  unfold part
  decide +kernel

def printed : String := "0." ++ (row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6 ++ row7)

theorem all_rows : part 1 466 (row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6 ++ row7) 26 :=
  together (together (together (together (together (together (together (check0) check1) check2) check3) check4) check5) check6) check7

theorem printed_code : rules.digit 0 = 0 ∧ printed.toList = '0' :: '.' ::
    ((List.range' 1 rules.width).map (fun i => Char.ofNat (48 + rules.digit i))) := by
  refine ⟨by decide,?_⟩
  rw [printed,String.toList_append,all_rows.1]
  rfl

theorem code_size : rules.width = 466 ∧ rules.digit 466 = 1 ∧
    ((List.range' 1 rules.width).filter (fun n => rules.digit n != 0)).length = 26 :=
  ⟨rfl,by decide,all_rows.2⟩

#print axioms printed_code
#print axioms code_size
end Small466

