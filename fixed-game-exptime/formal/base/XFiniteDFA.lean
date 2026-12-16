import XFinitePeriod
import ShortLeast

/-! Explicit finite automata, in a form needing only Lean Std. -/
namespace FixedOctal.FiniteRead
open Bits

structure Carrier where
  q : Type
  all : List q
  cover : ∀ x,x∈all

abbrev product (a b : Carrier) : Carrier where
  q := a.q × b.q
  all := a.all.flatMap fun x => b.all.map (fun y => (x,y))
  cover x := List.mem_flatMap.mpr ⟨x.1,a.cover _,List.mem_map.mpr ⟨x.2,b.cover _,rfl⟩⟩

structure DFA extends Carrier where
  start : q
  step : q→Bool→q
  yes : q→Prop

def walk (D : DFA) (q : D.q) (w : Word) : D.q := w.foldl D.step q

def accepts (D : DFA) (w : Word) := D.yes (walk D D.start w)

def Regular (L : Word→Prop) := ∃ D : DFA,∀ w,accepts D w↔L w

theorem walk_append (D : DFA) (q : D.q) (x y : Word) :
    walk D q (x++y)=walk D (walk D q x) y := by simp [walk,List.foldl_append]

def truth (a b : DFA) (F : Prop→Prop→Prop) : DFA where
  toCarrier := product a.toCarrier b.toCarrier
  start := (a.start,b.start)
  step q x := (a.step q.1 x,b.step q.2 x)
  yes q := F (a.yes q.1) (b.yes q.2)

theorem truth_walk (a b : DFA) (F : Prop→Prop→Prop) (x : a.q) (y : b.q) (w : Word) :
    walk (truth a b F) (x,y) w=(walk a x w,walk b y w) := by
  induction w generalizing x y with
  | nil => rfl
  | cons k w ih => exact ih (a.step x k) (b.step y k)

theorem boolean_closed {L K : Word→Prop} (F : Prop→Prop→Prop)
    (a : Regular L) (b : Regular K) : Regular (fun x => F (L x) (K x)) := by
  obtain ⟨A,p⟩ := a
  obtain ⟨B,q⟩ := b
  refine ⟨truth A B F,fun w => ?_⟩
  change (truth A B F).yes (walk (truth A B F) (A.start,B.start) w) ↔ _
  rw [truth_walk]
  change F (accepts A w) (accepts B w) ↔ F (L w) (K w)
  rw [p w,q w]

def framedPull (D : DFA) (u v : Word) (h : Bool→Word) : DFA where
  toCarrier := D.toCarrier
  start := walk D D.start u
  step q b := walk D q (h b)
  yes q := D.yes (walk D q v)

theorem pull_walk (D : DFA) (u v : Word) (h : Bool→Word) (q : D.q) (w : Word) :
    walk (framedPull D u v h) q w = walk D q (w.flatMap h) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [show walk (framedPull D u v h) q (b::w)=walk (framedPull D u v h) (walk D q (h b)) w from rfl,
      ih,List.flatMap_cons,walk_append]

theorem framed_inverse {L : Word→Prop} (u v : Word) (h : Bool→Word)
    (r : Regular L) : Regular (fun x => L (u++x.flatMap h++v)) := by
  obtain ⟨D,hD⟩ := r
  refine ⟨framedPull D u v h,fun w => ?_⟩
  change D.yes (walk D (walk (framedPull D u v h) (walk D D.start u) w) v) ↔ _
  rw [pull_walk,←walk_append,←walk_append]
  simpa [accepts,List.append_assoc] using hD (u++w.flatMap h++v)

theorem inverse_octal_win {e : Edits} {Z J c : Nat} {O : Nat→Prop} {L : Word→Prop}
    (p : Port e Z J O) (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (h : Port.Selects c O L) (q : Regular (Wins (e.rules true true))) :
    Regular L := by
  obtain ⟨D,d⟩ := framed_inverse (canonical (21*J)) (padded (Block.width c) J++padded (Block.width c) Z)
    (Block.block c J) q
  refine ⟨D,fun x => (d x).trans ?_⟩
  simpa [Block.encode,List.append_assoc] using (p.reduction hc hb hz h x).1

end FixedOctal.FiniteRead
