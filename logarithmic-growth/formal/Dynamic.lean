import PackedPulse

/-! Bounded interpretation of a variable finite table. Unlike a closure
argument with one fixed T, both dimensions, all instructions and the
reporting predicate may vary with the original binary word. -/
namespace StopOctal.Second.Dynamic
open Effective ZipTape
variable {q a : Nat}

abbrev Z (q a : Nat) := Fin q × List (Fin a) × List (Fin a)

def total (M : Tape.Machine q a) : Partial.Spec q a where
  start := M.start
  blank := M.blank
  transition i j := some (M.transition i j)

def view (v : Z q a) : View q a := ⟨v.1,v.2.1,v.2.2⟩
def base (M : Tape.Machine q a) : Z q a := (M.start,[],[])

def change (M : Tape.Machine q a) (v : Z q a) : Z q a :=
  let d := M.transition v.1 (v.2.2.headD M.blank)
  (d.state,if direction d.move=0 then
    (v.2.1.tail,v.2.1.headD M.blank::d.write::v.2.2.tail)
    else if direction d.move=1 then (v.2.1,d.write::v.2.2.tail)
    else (d.write::v.2.1,v.2.2.tail))

def evolve (M : Tape.Machine q a) (t : Nat) : Z q a :=
  (List.range t).foldl (fun z _ => change M z) (base M)

theorem preserves (M : Tape.Machine q a) {v : Z q a} {c : Tape.Config q a}
    (h : Describes (total M) c (view v)) :
    Describes (total M) (Tape.advance M c) (view (change M v)) := by
  let d := M.transition v.1 (v.2.2.headD M.blank)
  have he : Tape.action M c=d := by
    have hh := h.right 0
    rw [read_head,Int.ofNat_zero,Int.add_zero] at hh
    rw [Tape.action,h.state,hh]
    rfl
  have hv : view (change M v)=exec (total M) (view v) d := by
    unfold change
    change view (d.state,_)=_
    unfold exec
    cases hm : d.move <;> simp [direction,view,read_head,total,d]
  rw [hv]
  unfold Tape.advance
  rw [he]
  exact h.exec_ok d

theorem state_eq (M : Tape.Machine q a) (t : Nat) :
    (evolve M t).1=(Tape.run M t).state := by
  have h : Describes (total M) (Tape.run M t) (view (evolve M t)) := by
    induction t with
    | zero =>
      have he : Tape.initial M=Partial.initial (total M) [] := by
        unfold Tape.initial Partial.initial
        congr 1
        funext i
        simp [Partial.loaded,total]
      rw [Tape.run,he];exact initial_ok (total M) []
    | succ t ih =>
      have he : evolve M (t+1)=change M (evolve M t) := by
        rw [evolve,List.range_succ,List.foldl_append];rfl
      rw [he,Tape.run]
      exact preserves _ ih
  exact h.state.symm

variable {X : Type} {C : Context X} {F : Family X} {n : X → Nat}

theorem drop_head {A : X → Type} [∀ x, Serial (A x)] {f : ∀ x, List (A x)}
    (h : Gets C f) : Gets C (fun x => (f x).tail) := by
  apply list_cases h
  · intro Y D p e he
    exact (Gets.nil D (A:=fun y => A (p y))).eq (fun y => by rw [he];rfl)
  · intro Y D p e a t _ ht he
    exact ht.eq (fun y => by rw [he];rfl)

theorem get_head {A : X → Type} [∀ x, Serial (A x)] {f : ∀ x, List (A x)}
    {g : ∀ x, A x} (h : Gets C f) (k : Gets C g) :
    Gets C (fun x => (f x).headD (g x)) := by
  apply list_cases h
  · intro Y D p e he
    exact (k.weaken e).eq (fun y => by rw [he];rfl)
  · intro Y D p e a _ ha _ he
    exact ha.eq (fun y => by rw [he];rfl)

theorem change_ready (h : Observed C F) {v : ∀ x, Z (F.q x) (F.a x)}
    (hv : Gets C v) : Gets C (fun x => change (F.M x) (v x)) := by
  have hb : Gets C (fun x => (F.M x).blank) := h.blank
  have l := hv.snd.fst
  have r := hv.snd.snd
  have hr := get_head r hb
  let d := fun x => (F.M x).transition (v x).1 ((v x).2.2.headD (F.M x).blank)
  obtain ⟨hs,hw,hm⟩ := h.transition (Extends.refl C) _ _ hv.fst.enum.nat hr.enum.nat
  have hh : Gets C (fun x => (d x).state) := hs
  have ht : Gets C (fun x => (d x).write) := hw
  have he : Number C (fun x => direction (d x).move) := hm
  have h0 : Gets C (fun x => decide (direction (d x).move=0)) := he.equals (numer _ 0)
  have h1 : Gets C (fun x => decide (direction (d x).move=1)) := he.equals (numer _ 1)
  have dl := (drop_head l).prod ((get_head l hb).cons (ht.cons (drop_head r)))
  have ds := l.prod (ht.cons (drop_head r))
  have dr := (ht.cons l).prod (drop_head r)
  exact (hh.prod (h0.cond dl (h1.cond ds dr))).eq (fun _ => by simp [change,d])

theorem evolve_ready (h : Observed C F) (hn : Number C n) :
    Gets C (fun x => evolve (F.M x) (n x)) := by
  have hs : Gets C (fun x => (F.M x).start) := h.start
  have l : Gets C (fun x => ([] : List (Fin (F.a x)))) := .nil _
  have hg : Gets C n := hn
  exact hg.range.foldl (B:=fun x => Z (F.q x) (F.a x)) (hs.prod (l.prod l))
    (fun x v _ => change (F.M x) v) (fun e _ _ hv _ => change_ready (h.pull e) hv)

theorem report_ready (h : Observed C F) (hn : Number C n) :
    Boolean C (fun x => reports (F.M x) (n x)) := by
  have ht := (evolve_ready h hn).fst.enum.nat
  apply (h.report (Extends.refl C) (fun x => (evolve (F.M x) (n x)).1) ht).eq
  intro x
  simp [reports,state_eq]

end StopOctal.Second.Dynamic
