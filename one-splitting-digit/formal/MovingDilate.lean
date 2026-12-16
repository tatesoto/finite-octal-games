import MovingPace

/-! The ticket interpreter stretches time, not the order of output
operations. This remains true for zero-output programs and for every
quiescent tick after a halt. -/
namespace Moving.Lookup
open StopOctal Binary Serial Registry

def port (p : Test) (r : Nat) := Worker.clip (issue p 3) (issue p r)

variable {p : Test} {r s i j : Nat} {z : Bits}

theorem port_value (e : port p r z i=true) : right (contents i)=r :=
  of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp e).2).2

theorem exclusive (h : r≠s) (e : port p r z i=true) (d : port p s z i=true) : False :=
  h ((port_value e).symm.trans (port_value d))

theorem quiet (e : port p 3 z i=true) (h : i<j) : port p r z j=false :=
  Worker.off (e:=issue p 3) (Bool.and_eq_true _ _ |>.mp e).2 h

def universal (p : Test) (hp : Checks p) : Pulse where
  R := port p 1
  D := port p 2
  H := port p 3
  hr := Worker.clip_ready (computes hp 3) (computes hp 1)
  hd := Worker.clip_ready (computes hp 3) (computes hp 2)
  hh := Worker.clip_ready (computes hp 3) (computes hp 3)
  unique := fun _ _ => ⟨exclusive (by decide),exclusive (by decide),exclusive (by decide)⟩
  last := fun _ _ _ he h => ⟨quiet he h,quiet he h,quiet he h⟩

def Delay (f : Nat → Nat) (x y : Nat → Bool) :=
  ∀ n, y n=true ↔ ∃ i, f i=n ∧ x i=true

structure Sim (P : Pulse) (w : Bits) (Q : Pulse) (z : Bits) (f : Nat → Nat) : Prop where
  inc : Expands f
  recs : Delay f (P.R w) (Q.R z)
  dels : Delay f (P.D w) (Q.D z)
  halt : Delay f (P.H w) (Q.H z)

namespace Delay
variable {f : Nat → Nat} {x y H : Nat → Bool} {e q : Test}

theorem clip (h : Delay f x (q z)) (hh : Delay f H (e z)) (hf : Expands f)
    (hs : ∀ i j, H i=true → i<j → x j=false) :
    Delay f x (Worker.clip e q z) := by
  suffices eq : Worker.clip e q z=q z by rw [eq];exact h
  apply Worker.unaffected
  intro i j he hij
  apply Bool.eq_false_iff.mpr
  intro hq
  obtain ⟨a,rfl,ha⟩ := (hh i).mp he
  obtain ⟨b,rfl,hb⟩ := (h j).mp hq
  exact Bool.noConfusion (hb.symm.trans (hs a b ha (hf.reflect hij)))

theorem exists_iff (h : Delay f x y) : (∃ n, y n=true) ↔ ∃ i, x i=true :=
  ⟨fun ⟨n,e⟩ => let ⟨i,_,hi⟩ := (h n).mp e; ⟨i,hi⟩,
    fun ⟨i,hi⟩ => ⟨f i,(h _).mpr ⟨i,rfl,hi⟩⟩⟩

theorem pull (h : Delay f x y) (hf : Expands f) {k : Nat} {g : Nat → Nat}
    (hg : ∀ i, i<k → y (g i)=true) (hs : Spaced 0 k g) :
    ∃ a, (∀ i, i<k → f (a i)=g i ∧ x (a i)=true) ∧ Spaced 0 k a := by
  have choose (i : Nat) : ∃ j, i<k → f j=g i ∧ x j=true := by
    by_cases h1 : i<k
    · obtain ⟨j,hj⟩ := (h (g i)).mp (hg i h1)
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun e => False.elim (h1 e)⟩
  let a (i : Nat) := Classical.choose (choose i)
  have ha (i : Nat) (hi : i<k) : f (a i)=g i ∧ x (a i)=true :=
    Classical.choose_spec (choose i) hi
  refine ⟨a,ha,?_⟩
  intro i j hij hj
  have lt : g i<g j := hs i j hij hj
  rw [←(ha i (by omega)).1,←(ha j hj).1] at lt
  exact hf.reflect lt

theorem cardinal (h : Delay f x y) (hf : Expands f) :
    size (fun n => y n=true) = size (fun i => x i=true) := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨g,hg,hs⟩
    obtain ⟨a,ha,he⟩ := h.pull hf hg hs
    exact ⟨a,fun i hi => (ha i hi).2,he⟩
  · rintro ⟨g,hg,hs⟩
    exact ⟨fun i => f (g i),fun i hi => (h _).mpr ⟨g i,rfl,hg i hi⟩,
      fun i j hij hj => hf (hs i j hij hj)⟩

theorem early (h : Delay f x y) (hf : Expands f) (n : Nat) :
    hits y n ≤ hits x n := by
  obtain ⟨g,hg,hs⟩ := Hits.lower y n
  obtain ⟨a,ha,he⟩ := h.pull hf (g:=g) (fun i hi => (hg i hi).2) hs
  apply Hits.upper
  refine ⟨a,fun i hi => ⟨?_,(ha i hi).2⟩,he⟩
  exact Nat.lt_of_le_of_lt (hf.lower _) ((ha i hi).1.symm ▸ (hg i hi).1)

end Delay

variable {P Q : Pulse} {w : Bits} {f : Nat → Nat}

theorem Sim.equal (h : Sim P w Q z f) : Q.stats z=P.stats w :=
  same_stats h.halt.exists_iff (h.recs.cardinal h.inc) (h.dels.cardinal h.inc)

theorem Sim.timed (h : Sim P w Q z f) {base : Nat} {g : Nat → Nat} {S : Nat → Prop}
    (t : Timed Q z base g S) : Timed P w base g S := by
  constructor
  · intro n
    have := t.causal n
    have := h.recs.early h.inc (n+1)
    omega
  · obtain ⟨loc,hl,hd⟩ := t.expanded
    refine ⟨fun i => loc (f i),fun e => hl (h.inc e),?_⟩
    intro n hn
    obtain ⟨j,hj,he⟩ := hd n hn
    obtain ⟨i,rfl,hi⟩ := (h.dels j).mp hj
    exact ⟨i,hi,he⟩

theorem expands (hp : Checks p) {a : Nat} (h : serves p a P) (w : Bits) :
    ∃ f, Sim P w (universal p hp) (Registry.source a w) f := by
  obtain ⟨f,hi,hf⟩ := positions h w
  have raw (r : Nat) (x : Test) (eq : ∀ i, symbol P w i=r ↔ x w i=true) :
      Delay f (x w) (issue p r (Registry.source a w)) := by
    intro n
    rw [issued h w hf]
    exact exists_congr fun i => and_congr_right fun _ => eq i
  have hh := raw 3 P.H (fun i => (decodes P w i).2.2)
  exact ⟨f,hi,(raw 1 P.R (fun i => (decodes P w i).1)).clip hh hi
      (fun i j e lt => (P.last w i j e lt).1),
    (raw 2 P.D (fun i => (decodes P w i).2.1)).clip hh hi
      (fun i j e lt => (P.last w i j e lt).2.1),
    hh.clip hh hi (fun i j e lt => (P.last w i j e lt).2.2)⟩

end Moving.Lookup
