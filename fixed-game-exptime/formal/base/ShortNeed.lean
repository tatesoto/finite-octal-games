import ShortSpec

/-! The pointwise table obligations of Appendix A. No reduction
    to the 85-mark fixture, finite tests or hashing is used here. -/
namespace Octal.Binary.Short.Board

def defaultLow (x : Shape) : Nat :=
  match x with
  | .lane .T _ | .sum true _ | .E _ => 2
  | .sum false _ | .O _ => 3
  | _ => ((paint par x)%2).toNat

def fromPrim : Role → Option (Option Bool)
  | .prim => some none
  | .fixed .master => some (some false)
  | .fixed .final => some (some true)
  | _ => none

def withQ : Shape → Option Shape
  | .padM => some .M
  | .padL b => some (.L b)
  | .lane .padY i => some (.lane .Y i)
  | _ => none

def triggerDir : Shape → Shape → Option (Shape × Nat)
  | x,.Q => (withQ x).map (fun t => (t,1))
  | .L b,.M => some (.b b,1)
  | .lane .X r,.b .D => some (.lane .T r,2)
  | .lane .Y r,.b .D => some (.lane .U r,1)
  | .lane .T i,.lane .T .aux => (fromPrim i).map fun l => (.sum false l,3)
  | .sum false l,.ra => some (.sum true l,2)
  | .lane .X (.fixed .final),.b .A => some (.Z,0)
  | .lane .T (.fixed (.reserve b)),.b .D => some (.E b,2)
  | .lane .U (.fixed (.reserve b)),.b .A => some (.O b,3)
  | _,_ => none

def trigger (x y : Shape) : Option (Shape × Nat) :=
  triggerDir x y <|> triggerDir y x

def tower : Shape → Shape → Option Shape
  | .N,y => withQ y
  | x,.N => withQ x
  | _,_ => none

def target (x y : Shape) : Option Shape :=
  (trigger x y).map Prod.fst <|> tower x y

def protects : Shape → Shape → Option Shape
  | .M,.Q => some .padM
  | .L b,.padL c => if b=c then some .Q else none
  | .lane .T i,.b .D => some (.lane .X i)
  | .lane .U i,.b .D => some (.lane .Y i)
  | _,_ => none

def safeLow : Shape → Shape → Option Shape
  | .L b,.N => some (.padL b)
  | .lane .T i,.lane .X j => if i=j then some (.b .D) else none
  | .lane .U i,.lane .Y j => if i=j then some (.b .D) else none
  | _,_ => none

def sameLow (x y : Shape) : List Nat :=
  (labels x).flatMap fun a => (labels y).filterMap fun b =>
    let s := a ^^^ b
    if s < 4 && s%2 == (Op.pair.point par x y % 2).toNat then some s else none

def suppress (x y : Shape) (s : Nat) : Nat :=
  2 ^^^ s ^^^ eta x ^^^ eta y

def nonFiring (x y : Shape) : List Nat :=
  (sameLow x y).filter fun s => (trigger x y).map Prod.snd != some s

def pairNeed (x y : Shape) : List Nat :=
  ((trigger x y).map Prod.snd).toList ++ (nonFiring x y).map (suppress x y)

def testMixed (x y : Shape) : Bool :=
  !dormant x && !tooLate x y && !(sameLow x y).isEmpty

def mixedNeed (x y : Shape) : List Nat :=
  if dormant x && dormant y then
    [if Op.partner.point par x y % 2 = 1 then 1 else 2]
  else if testMixed x y && (protects x y).isNone then
    (sameLow x y).map (suppress x y)
  else []

def donorNeed (y : Shape) (s : Nat) : Nat := donorValue y ^^^ s ^^^ eta y

/-- No indices enter a request. In particular a potential low child
    of T_i and X_j gives the *same* request when i and j differ. Only
    the explanation of a marked hit depends on index equality. -/
inductive Needs : Op → Shape → Shape → Nat → Prop
  | base {x} (h : x ≠ .N) : Needs .base x x (defaultLow x)
  | hh {x y v} (h : v ∈ pairNeed x y) : Needs .pair x y v
  | hl {x y v} (h : v ∈ mixedNeed x y) : Needs .partner x y v
  | witnessAt {x y s} (h : (y,s) ∈ witness x) : Needs .partner x y (donorNeed y s)

def clearCheck (x y : Shape) : Bool :=
  (match trigger x y with
   | none => true
   | some (_,s) => (sameLow x y).contains s &&
      ((labels x).headD 0 / 4 == (labels y).headD 0 / 4)) &&
  (match tower x y with
   | none => true
   | some _ => (trigger x y).isNone && labels x == [4] && labels y == [4] &&
       Op.pair.point par x y % 2 == 1) &&
  ((nonFiring x y).isEmpty || (target x y).isNone)

set_option maxHeartbeats 4000000 in
theorem clear_ok (x y : Shape) : clearCheck x y = true := by
  have h : (shapes.all fun a => shapes.all (clearCheck a)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h x (all_shapes x)) y (all_shapes y)

end Octal.Binary.Short.Board
