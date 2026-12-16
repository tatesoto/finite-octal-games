import ShortNeed

/-! Explicit one-bit colouring and a one-sided membership filter.
    The bit strings are ordinary numerals. They are untrusted: only
    their Lean kernel checks, not their construction, are used. -/

namespace Octal.Binary.Short.Board

def key (z : Int) : Nat := (z + power 27).toNat

def evenBit (z : Int) : Nat :=
  let n := key z
  let w : Nat := 0x7d4cfab0e1aed5ec8bf8cfb9514003633a395b28359756e34e2db74f0032ece9d78aca020ada5a6ae2d4793415a236b601ed58750172ed3de27d6e494928e05d48d6e91aa59172d93b26df446a987afa4e388348108549a2edde24129eed3495aac6f5a25c172de8000c0200220021002082000000000802018410000000003181202005220008000800a05020100400000010020000011001008110100010100000000100000001040008001008202000000640400001100000408444822084241294800004000000008310884000
  ((w >>> (n%827)) ^^^ (w >>> (827 + n%829))) % 2

/-- Any formal mark must hit all four masks. The particular masks need
    not be perfect outside the tested domain. -/
def marked (z : Int) : Bool :=
  let n := key z
  ((0x10000800220000000000000080020000000000220020001000000000000001b8000004008000400000000000008060008000000c0400008000400000804000000240080000108000400030000000000044000802000400001010040200040000000000000008000014044201040010020000008000008000004000040 : Nat) >>> (n%997))%2 == 1 &&
  ((0x40100000121040040000401000000100000400214000400000880000000014000000080100008040020000000000001000000020000000605000000001100000010000004200000140000000018000840004000000482000020000080280400000220004a04020008000000000002020000000000000000120000080000 : Nat) >>> (n%1009))%2 == 1 &&
  ((0x400000c0002020402000000000200000000020800004000000000004000000000002008200080000002209000400000004000000000000002000082000080028002020000000001000820200000000000900002000a000000040000440000900002001010400002000000200000005008001000060000080002011600000 : Nat) >>> (n%1013))%2 == 1 &&
  ((0x81802000088000002000200000000000000000000000000080008180210000000c00200201001040000020100004202000010000000200000600080000000408100000000040810022000000000100020000024050000000008000800000004001080000000000000000501002000000000080200000200001020108021 : Nat) >>> (n%1019))%2 == 1

def unambiguous (x y : Shape) : Bool :=
  paint probe x != paint probe y || x == y ||
    (x == .N && y == .Q) || (x == .Q && y == .N)

def correctLow (q : Op) (x y : Shape) (v : Nat) : Bool :=
  let z := q.point probe x y
  let p := (q.point par x y % 2).toNat
  let u := (q.point phase x y % 20000).toNat
  z != 0 && p == v%2 &&
  (if p == 0 then v == 2*evenBit z
   else if v == 1 then 0 < u && u < 10000 else v == 3 && 10000 < u && u < 20000)

def aim (z : Int) (m : Option Shape) : Bool :=
  match m with
  | none => !marked z
  | some t => z == paint probe t

def lowSingle (x : Shape) : Bool :=
  (x == .N || correctLow .base x x (defaultLow x)) &&
  (witness x).all fun (y,s) =>
    (!marked (Op.partner.point probe x y)) && correctLow .partner x y (donorNeed y s)

def lowPair (x y : Shape) : Bool :=
  (pairNeed x y).all (correctLow .pair x y) &&
  (mixedNeed x y).all (correctLow .partner x y)

def mixedAim (x y : Shape) : Bool :=
  let z := Op.partner.point probe x y
  if dormant x && dormant y then !marked z
  else if testMixed x y then aim z (protects x y <|> safeLow x y)
  else true

def pairAim (x y : Shape) : Bool :=
  aim (Op.pair.point probe x y) (target x y)

set_option maxHeartbeats 30000000

theorem mark_ok (x : Shape) : marked (paint probe x) = true := by
  have h : shapes.all (fun a => marked (paint probe a)) = true := by decide +kernel
  exact List.all_eq_true.mp h x (all_shapes x)

theorem single_ok (x : Shape) : lowSingle x = true := by
  have h : shapes.all lowSingle = true := by decide +kernel
  exact List.all_eq_true.mp h x (all_shapes x)

theorem probe_injective (x y : Shape) : unambiguous x y = true := by
  have h : (shapes.all fun a => shapes.all (unambiguous a)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h x (all_shapes x)) y (all_shapes y)

theorem pair_ok (x y : Shape) : lowPair x y = true := by
  have h : (shapes.all fun a => shapes.all (lowPair a)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h x (all_shapes x)) y (all_shapes y)

theorem mixed_aim_ok (x y : Shape) : mixedAim x y = true := by
  have h : (shapes.all fun a => shapes.all (mixedAim a)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h x (all_shapes x)) y (all_shapes y)

theorem pair_aim_ok (x y : Shape) : pairAim x y = true := by
  have h : (shapes.all fun a => shapes.all (pairAim a)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h x (all_shapes x)) y (all_shapes y)

end Octal.Binary.Short.Board
