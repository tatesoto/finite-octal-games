import PartialCode

/-!
A self-delimiting binary encoding of finite deterministic partial
machines. State and alphabet dimensions are carried with the table;
the two input letters are designated explicitly. The parser is total
and is proved to recover the exact machine on every encoded input.
-/
namespace StopOctal.Binary
open StopOctal.Tape StopOctal.Partial

abbrev Bits := List Bool

structure Codec (α : Type) where
  encode : α → Bits
  read : Bits → Option (α × Bits)
  roundtrip : ∀ x tail, read (encode x ++ tail) = some (x,tail)

variable {α : Type} {q a n : Nat}

def getNat : Bits → Option (Nat × Bits)
  | [] => none
  | false :: t => some (0,t)
  | true :: t => (getNat t).map (fun p => (p.1+1,p.2))

def unary : Codec Nat where
  encode k := List.replicate k true ++ [false]
  read := getNat
  roundtrip k t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append,List.cons_append,getNat,ih]
      rfl

def readFinite (n : Nat) (w : Bits) : Option (Fin n × Bits) := do
  let (k,t) ← unary.read w
  if h : k<n then pure (⟨k,h⟩,t) else none

def finite (n : Nat) : Codec (Fin n) where
  encode i := unary.encode i.val
  read := readFinite n
  roundtrip i t := by
    simp [readFinite,Codec.roundtrip,i.isLt]

def movement : Codec Move where
  encode
    | .left => [false]
    | .stay => [true,false]
    | .right => [true,true]
  read
    | false::t => some (.left,t)
    | true::false::t => some (.stay,t)
    | true::true::t => some (.right,t)
    | _ => none
  roundtrip x t := by cases x <;> rfl

def actionRead (q a : Nat) (w : Bits) : Option (Action q a × Bits) := do
  let (s,w) ← (finite q).read w
  let (v,w) ← (finite a).read w
  let (d,w) ← movement.read w
  pure (⟨s,v,d⟩,w)

def instruction (q a : Nat) : Codec (Action q a) where
  encode d := (finite q).encode d.state ++ (finite a).encode d.write ++ movement.encode d.move
  read := actionRead q a
  roundtrip d t := by
    simp [actionRead,List.append_assoc,Codec.roundtrip]

def optional (c : Codec α) : Codec (Option α) where
  encode
    | none => [false]
    | some x => true :: c.encode x
  read
    | [] => none
    | false :: t => some (none,t)
    | true :: t => (c.read t).map (fun p => (some p.1,p.2))
  roundtrip x t := by
    cases x with
    | none => rfl
    | some x =>
      change (c.read (c.encode x ++ t)).map _ = _
      rw [c.roundtrip]
      rfl

def readList (c : Codec α) : Nat → Bits → Option (List α × Bits)
  | 0, t => some ([],t)
  | k+1,t => do
      let (x,t) ← c.read t
      let (xs,t) ← readList c k t
      pure (x::xs,t)

theorem readList_ok (c : Codec α) (xs : List α) (t : Bits) :
    readList c xs.length (xs.flatMap c.encode ++ t) = some (xs,t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readList,List.append_assoc,c.roundtrip,ih]

def readVector (c : Codec α) (n : Nat) (w : Bits) : Option (Vector α n × Bits) := do
  let (xs,t) ← readList c n w
  if h : xs.toArray.size=n then pure (⟨xs.toArray,h⟩,t) else none

def vector (c : Codec α) (n : Nat) : Codec (Vector α n) where
  encode v := v.toList.flatMap c.encode
  read := readVector c n
  roundtrip v t := by
    have h := readList_ok c v.toList t
    rw [Vector.length_toList] at h
    unfold readVector
    rw [h]
    simp [Vector.toList]

def matrix (q a : Nat) : Codec (Vector (Vector (Option (Action q a)) a) q) :=
  vector (vector (optional (instruction q a)) a) q

def readTable (q a : Nat) (w : Bits) : Option (Table q a × Bits) := do
  let (s,w) ← (finite q).read w
  let (b,w) ← (finite a).read w
  let (v,w) ← (matrix q a).read w
  pure (⟨s,b,v⟩,w)

def table (q a : Nat) : Codec (Table q a) where
  encode t := (finite q).encode t.start ++ (finite a).encode t.blank ++
    (matrix q a).encode t.instructions
  read := readTable q a
  roundtrip x t := by simp [readTable,List.append_assoc,Codec.roundtrip]

/-- No assumption of distinguishability is needed. In particular every
machine whose two input symbols and blank are distinct is included. -/
structure Program where
  q : Nat
  a : Nat
  control : Table q a
  low : Fin a
  high : Fin a

def readProgram (w : Bits) : Option (Program × Bits) := do
  let (q,w) ← unary.read w
  let (a,w) ← unary.read w
  let (m,w) ← (table q a).read w
  let (b,w) ← (finite a).read w
  let (c,w) ← (finite a).read w
  pure (⟨q,a,m,b,c⟩,w)

def program : Codec Program where
  encode T := unary.encode T.q ++ unary.encode T.a ++
    (table T.q T.a).encode T.control ++ (finite T.a).encode T.low ++
    (finite T.a).encode T.high
  read := readProgram
  roundtrip T t := by simp [readProgram,List.append_assoc,Codec.roundtrip]

def encode (T : Program) := program.encode T

def decode (w : Bits) : Option Program :=
  match program.read w with
  | some (T,[]) => some T
  | _ => none

theorem decode_encode (T : Program) : decode (encode T)=some T := by
  have h := program.roundtrip T []
  rw [List.append_nil] at h
  simp [encode,decode,h]

theorem encode_injective {T U : Program} (h : encode T=encode U) : T=U := by
  have hh := congrArg decode h
  rwa [decode_encode,decode_encode,Option.some.injEq] at hh

/-- Read a finite binary input under the program's own designation of
the two letters. To accept means to encounter an undefined instruction. -/
def Program.input (T : Program) (w : Bits) : List (Fin T.a) :=
  w.map (fun b => if b then T.high else T.low)

def Accepts (T : Program) (w : Bits) : Prop := Halts T.control.spec (T.input w)

theorem input_length (T : Program) (w : Bits) : (T.input w).length=w.length := by
  simp [Program.input]

end StopOctal.Binary


