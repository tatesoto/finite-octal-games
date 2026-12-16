import XOneHead

set_option autoImplicit false

/-! Physical work tape at absolute addresses. Unlike the auxiliary
zipper semantics in XOneTape there is only ONE work head, shared by
all H tracks. Each work transition sees a single selected track of
the current symbol, writes at most one track and moves by at most
one. The origin flag is permanent. Input and output heads are distinct.
-/

namespace FixedOctal.OneHead.Physical
open StopOctal Steps Listed FixedOctal Bits

abbrev Cell (H : Nat) := Fin H → Option Bool

structure Memory (H : Nat) where
  tape : Nat → Cell H
  head : Nat
  pos : Nat
  out : Word

variable {H : Nat} {Q : Type}

def write (m : Memory H) (h : Fin H) (b : Option Bool) : Memory H :=
  {m with tape := put m.tape m.head (put (m.tape m.head) h b)}

def changeCell (m : Memory H) (h : Fin H) : Edit → Memory H
  | .idle => m
  | .left => {m with head:=m.head-1}
  | .right b => {write m h (some b) with head:=m.head+1}
  | .replace b => write m h b

def runIns (w : Word) (m : Memory H) : Ins Q H → Option (Q × Memory H)
  | .halt => none
  | .go q => some (q,m)
  | .emit b q => some (q,{m with out:=m.out++[b]})
  | .move d q => some (q,{m with pos:=if d then min (m.pos+1) (w.length+1) else m.pos-1})
  | .read f => some (f (Stream.sym w m.pos),m)
  | .work h table =>
      let (e,q) := table (decide (m.head=0)) (m.tape m.head h)
      some (q,changeCell m h e)

abbrev Config (M : Machine H) := M.Q × Memory H

def tick (M : Machine H) (w : Word) (s : Config M) : Option (Config M) :=
  runIns w s.2 (M.code s.1)

def init (M : Machine H) : Config M :=
  (M.start,⟨fun _ _ => none,0,0,[]⟩)

/-- The symbols at and to the right of a work head are prefixed
by the reverse of its past, to express an absolute-address tape. -/
abbrev Contents := Nat → Option Bool

def add (b : Bool) (x : Contents) : Contents
  | 0 => some b
  | i+1 => x i

def cells : Word → Contents → Contents
  | [],x => x
  | b::l,x => cells l (add b x)

theorem cells_index (l : Word) (x : Contents) (j : Nat) :
    cells l x (l.length+j)=x j := by
  induction l generalizing x j with
  | nil => simp [cells]
  | cons b l ih =>
    rw [cells,List.length_cons,show l.length+1+j=l.length+(j+1) by omega,ih,add]

theorem add_put (b : Bool) (x : Contents) (j : Nat) (d : Option Bool) :
    add b (put x j d) = put (add b x) (j+1) d := by
  funext i
  cases i <;> simp [add,put]

theorem cells_put (l : Word) (x : Contents) (j : Nat) (d : Option Bool) :
    cells l (put x j d) = put (cells l x) (l.length+j) d := by
  induction l generalizing x j with
  | nil => simp [cells]
  | cons b l ih =>
    rw [cells,add_put,ih,cells,List.length_cons]
    congr 1
    omega

def absolute (z : Work) := cells z.past z.here

theorem current (z : Work) : absolute z z.past.length=z.here 0 :=
  cells_index z.past z.here 0

theorem abs_replace (z : Work) (b : Option Bool) :
    absolute (edit z (.replace b)) = put (absolute z) z.past.length b :=
  cells_put _ _ 0 _

theorem abs_right (z : Work) (b : Bool) :
    absolute (edit z (.right b)) = put (absolute z) z.past.length (some b) := by
  have e : add b (fun i => z.here (i+1)) = put z.here 0 (some b) := by
    funext i
    cases i <;> simp [add,put]
  change cells z.past (add b (fun i => z.here (i+1))) = _
  rw [e,cells_put]
  rfl

theorem abs_left (z : Work) :
    absolute (edit z .left) = absolute z ∧
    (edit z .left).past.length = z.past.length - 1 := by
  rcases z with ⟨_|⟨b,l⟩,x⟩ <;> exact ⟨rfl,rfl⟩

def pack (m : Mem H) (i : Nat) : Memory H :=
  ⟨fun p h => absolute (m.work h) p,i,m.pos,m.out⟩

def update (m : Mem H) (h : Fin H) (e : Edit) :=
  {m with work:=put m.work h (edit (m.work h) e)}

theorem update_here (m : Mem H) (h : Fin H) (e : Edit) :
    (update m h e).work h = edit (m.work h) e := by simp [update,put]

theorem pack_edit (m : Mem H) (h : Fin H) (e : Edit) :
    changeCell (pack m (m.work h).past.length) h e =
      pack (update m h e) ((update m h e).work h).past.length := by
  rw [update_here]
  cases e with
  | idle =>
    unfold update
    simp only [edit,put_same,changeCell]
  | replace b =>
    simp only [changeCell,write,pack,update,Memory.mk.injEq,and_true]
    refine ⟨?_,rfl⟩
    funext i j
    by_cases a : j=h
    · subst j
      by_cases hi : i = (m.work h).past.length <;> simp [put,abs_replace,hi]
    · by_cases hi : i = (m.work h).past.length <;> simp [put,a,hi]
  | right b =>
    simp only [changeCell,write,pack,update,Memory.mk.injEq,and_true]
    refine ⟨?_,rfl⟩
    funext i j
    by_cases a : j=h
    · subst j
      by_cases hi : i = (m.work h).past.length <;> simp [put,abs_right,hi]
    · by_cases hi : i = (m.work h).past.length <;> simp [put,a,hi]
  | left =>
    simp only [changeCell,pack,update,Memory.mk.injEq,and_true,(abs_left _).2]
    funext i j
    by_cases a : j=h
    · subst j; simp only [put,ite_true,(abs_left _).1]
    · simp [put,a]

end FixedOctal.OneHead.Physical
