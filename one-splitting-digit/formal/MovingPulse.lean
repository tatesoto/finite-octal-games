import MovingStretch

/-! One machine-readable stream.  A worker may request a record and a
deletion at each round and may then ask to stop.  The fixed calendar
separates the three symbols and silences every subsequent round.  No
fairness, queue draining, timing or speed hypotheses on workers. -/
namespace Moving.Serial
open StopOctal Binary Effective

def unitClock : Calendar := ⟨id,fun _ => Nat.le_refl _,id,fun h => h⟩

structure Pulse where
  R : Test
  D : Test
  H : Test
  hr : Checks R
  hd : Checks D
  hh : Checks H
  unique : ∀ w i, (R w i=true → D w i=true → False) ∧
    (R w i=true → H w i=true → False) ∧ (D w i=true → H w i=true → False)
  last : ∀ w i j, H w i=true → i<j → R w j=false ∧ D w j=false ∧ H w j=false

namespace Pulse

def stats (P : Pulse) (w : Bits) : Stats where
  halt := ∃ t, P.H w t=true
  u := size (fun t => P.R w t=true)
  v := size (fun t => P.D w t=true)
  stopped := by
    rintro ⟨i,hi⟩
    exact ⟨(packing_finite _ _).mpr ⟨i+1,fun j hj => by rw [(P.last w i j hi hj).1];simp⟩,
      (packing_finite _ _).mpr ⟨i+1,fun j hj => by rw [(P.last w i j hi hj).2.1];simp⟩⟩

def packet (P : Pulse) (w : Bits) (t : Nat) :=
  pair (bit (P.R w t)) (pair (bit (P.D w t)) (bit (P.H w t)))

def realizes (M : Binary.Program) (P : Pulse) :=
  Transducer.Clean M ∧ (∀ x, ∃ y, Transducer.Writes M x y) ∧ ∀ w t,
    Transducer.Writes M (pair w (num t)) (P.packet w t)

/-- One actual finite table, clean tape. On input (w,t) it gives all
three flags; at most one can be true. Arbitrary inputs also terminate. -/
theorem table (P : Pulse) : ∃ M, realizes M P := by
  let f := fun z => P.packet (Transducer.base z) (Transducer.stageNo z)
  have z := Transducer.fields (input_value (id : Bits → Bits))
  have h : Transducer.Computes f := Transducer.of_effective
    ((P.hr z.1 z.2).pair ((P.hd z.1 z.2).pair (P.hh z.1 z.2)))
  obtain ⟨M,hc,hm⟩ := h
  refine ⟨M,hc,fun x => ⟨_,hm x⟩,fun w t => ?_⟩
  have e := hm (pair w (num t))
  simp only [f,(Transducer.decode_arg w t).1,(Transducer.decode_arg w t).2] at e
  exact e

end Pulse

structure Worker where
  R : Test
  D : Test
  H : Test
  hr : Checks R
  hd : Checks D
  hh : Checks H

namespace Worker

def active (e : Test) (w : Bits) (i : Nat) :=
  !(decide (0<i) && reached e w (i-1))

def clip (e p : Test) (w : Bits) (i : Nat) := active e w i && p w i

variable {e p : Test} {w : Bits} {i j : Nat}

theorem clip_ready (he : Checks e) (hp : Checks p) : Checks (clip e p) :=
  fun hw hi => (hi.positive.conj (reached_check he hw hi.pred)).neg.conj (hp hw hi)

theorem off (he : e w i=true) (hij : i<j) : clip e p w j=false := by
  have h : reached e w (j-1)=true := Cut.found he (by omega)
  simp [clip,active,h,show 0<j by omega]

theorem on (h : ¬∃ i, i<j ∧ e w i=true) : clip e p w j=p w j := by
  have hn : ¬(0<j ∧ e w (cut e w (j-1))=true) := fun ⟨hj,he⟩ =>
    h ⟨_,by have := Cut.le e w (j-1); omega,he⟩
  have he : (decide (0<j) && reached e w (j-1))=false := by
    apply Bool.eq_false_iff.mpr
    intro b
    exact hn ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp b).1,(Bool.and_eq_true _ _ |>.mp b).2⟩
  simp [clip,active,he]

theorem first (e : Test) (w : Bits) :
    (∃ n, clip e e w n=true) ↔ ∃ n, e w n=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,(Bool.and_eq_true _ _ |>.mp h).2⟩
  · rintro ⟨t,h⟩
    let i := cut e w t
    refine ⟨i,?_⟩
    have hn : ¬∃ j, j<i ∧ e w j=true := by
      rintro ⟨j,hj,he⟩
      have hi : i≤t := Cut.le e w t
      have eq : i=cut e w j := Cut.stays (Cut.found he (Nat.le_refl _)) (by omega)
      have := Cut.le e w j
      omega
    rw [on hn]
    exact Cut.found h (Nat.le_refl _)

theorem count (e p : Test) (w : Bits) :
    (size (fun i => clip e p w i=true)).finite ↔
      (∃ i, e w i=true) ∨ (size (fun i => p w i=true)).finite := by
  by_cases h : ∃ i, e w i=true
  · obtain ⟨i,hi⟩ := h
    exact iff_of_true ((packing_finite _ _).mpr
      ⟨i+1,fun j hj => by rw [off hi hj];simp⟩) (.inl ⟨i,hi⟩)
  · have h0 : clip e p w=p w := funext (fun _ => on (fun ⟨j,_,hj⟩ => h ⟨j,hj⟩))
    rw [h0,or_iff_right h]

theorem unaffected (h : ∀ i j, e w i=true → i<j → p w j=false) : clip e p w=p w := by
  funext j
  by_cases b : ∃ i, i<j ∧ e w i=true
  · obtain ⟨i,hi,he⟩ := b
    rw [off he hi,h i j he hi]
  · exact on b

def run (W : Worker) (d : Calendar) : Pulse where
  R := d.tick 0 (clip W.H W.R)
  D := d.tick 1 (clip W.H W.D)
  H := d.tick 2 (clip W.H W.H)
  hr := d.checked _ (clip_ready W.hh W.hr)
  hd := d.checked _ (clip_ready W.hh W.hd)
  hh := d.checked _ (clip_ready W.hh W.hh)
  unique := fun _ _ => ⟨d.no_overlap (by decide) (by decide) (by decide),
    d.no_overlap (by decide) (by decide) (by decide),
    d.no_overlap (by decide) (by decide) (by decide)⟩
  last := by
    intro w t u he htu
    obtain ⟨i,hi,h⟩ := (d.tick_iff _ _ _ _).mp he
    have hs := (Bool.and_eq_true _ _ |>.mp h).2
    have done (o : Nat) (ho : o≤2) (p : Test) :
        d.tick o (clip W.H p) w u=false := by
      apply Bool.eq_false_iff.mpr
      intro ha
      obtain ⟨j,hj,hq⟩ := (d.tick_iff _ _ _ _).mp ha
      have hlt := d.reflect (show d.time (3*i+2) < d.time (3*j+o) by omega)
      rw [off hs (by omega : i<j)] at hq
      contradiction
    exact ⟨done 0 (by decide) _,done 1 (by decide) _,done 2 (by decide) _⟩

theorem correct (W : Worker) (d : Calendar) (w : Bits) :
    (((W.run d).stats w).halt ↔ ∃ i, W.H w i=true) ∧
    ((W.run d).stats w).u=size (fun i => clip W.H W.R w i=true) ∧
    ((W.run d).stats w).v=size (fun i => clip W.H W.D w i=true) := by
  refine ⟨?_,d.count 0 _ w,d.count 1 _ w⟩
  rw [←first W.H w]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨j,_,hj⟩ := (d.tick_iff _ _ _ _).mp ht
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,(d.tick_iff _ _ _ _).mpr ⟨j,rfl,hj⟩⟩

end Worker
end Moving.Serial
