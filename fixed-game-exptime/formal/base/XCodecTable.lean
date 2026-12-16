import XCodecTimed

set_option autoImplicit false
namespace FixedOctal.Decode
open StopOctal Effective Assembler Timed Listed Tape Partial Binary
open FixedOctal Cost

def dq (w : Bits) := onesPrefix w
def da (w : Bits) := onesPrefix (tailU w)
def ds (w : Bits) := onesPrefix (tailU (tailU w))
def db (w : Bits) := onesPrefix (tailU (tailU (tailU w)))
def dt (w : Bits) := tailU (tailU (tailU (tailU w)))

def skip (n : Nat) (w : Bits) := Effective.recur w (fun _ => aTail) n
def itemsEnd (w : Bits) := skip (dq w*da w) (dt w)
def dlow (w : Bits) := onesPrefix (itemsEnd w)
def dhigh (w : Bits) := onesPrefix (tailU (itemsEnd w))

def okHeader (w : Bits) :=
  presentU w && presentU (tailU w) &&
  (presentU (tailU (tailU w)) && decide (ds w<dq w)) &&
  (presentU (tailU (tailU (tailU w))) && decide (db w<da w))

def okTail (w : Bits) :=
  let t := itemsEnd w
  presentU t && decide (dlow w<da w) &&
  presentU (tailU t) && decide (dhigh w<da w) && (tailU (tailU t)).isEmpty

def walkRep := prodCode Effective.bit (id : Bits → Bits)

def walk (q a n : Nat) (w : Bits) :=
  Effective.recur (true,w) (fun _ x => (x.1 && aValid q a x.2,aTail x.2)) n

def good (w : Bits) :=
  okHeader w && (walk (dq w) (da w) (dq w*da w) (dt w)).1 && okTail w

def select (w : Bits) (i v : Nat) := skip (i*da w+v) (dt w)

theorem skip_le (n : Nat) (w : Bits) : (skip n w).length≤w.length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (aTail_le _) ih

theorem walk_le (q a n : Nat) (w : Bits) : (walk q a n w).2.length≤w.length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (aTail_le _) ih

theorem walk_tail (q a n : Nat) (w : Bits) : (walk q a n w).2=skip n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold walk skip at *
    rw [Effective.recur,Effective.recur,←ih]

variable {X : Type} {C : Context X} {s : X → Nat} {w : X → Bits} {p q r : X → Nat}

theorem skip_poly (hc : Local C) (h : PolyN C s p) (hw : Poly C s w) :
    Poly C s (fun x => skip (p x) (w x)) :=
  Poly.iterate (repr:=id) (step:=fun _ => aTail) hc h hw (aTail_poly (Poly.current (C:=C) s (id : Bits → Bits) C.size))
    (fun x => (w x).length) hw.1 (fun x i _ => skip_le i (w x))

theorem walk_poly (hc : Local C) (hq : PolyN C s q) (ha : PolyN C s r)
    (h : PolyN C s p) (hw : Poly C s w) :
    Poly C s (fun x => walkRep (walk (q x) (r x) (p x) (w x))) := by
  have curr := Poly.current (C:=C) s walkRep C.size
  have W := curr.right
  have F := curr.left
  have q' := (hq.lift walkRep C.size).scale (scale_in s walkRep)
  have a' := (ha.lift walkRep C.size).scale (scale_in s walkRep)
  have b := (F.and (aValid_poly (hc.extends walkRep C.size) W q' a')).pair (aTail_poly W)
  have z := (Poly.flag C s true).pair hw
  have B (x : X) (i : Nat) :
      (walkRep (walk (q x) (r x) i (w x))).length≤(w x).length+3 := by
    unfold walkRep prodCode
    rw [pair_length]
    have h := walk_le (q x) (r x) i (w x)
    simp only [Effective.bit,List.length_cons,List.length_nil,id]
    omega
  exact Poly.iterate hc h z b (fun x => (w x).length+3) (hw.1.addC 3) (fun x i _ => B x i)

theorem dlow_poly (hc : Local C) (h : Poly C s w) : PolyN C s (fun x => dlow (w x)) := by
  have t1 := tailU_poly h
  have t2 := tailU_poly t1
  have t3 := tailU_poly t2
  have t4 := tailU_poly t3
  exact (skip_poly hc (h.onesPrefix.times hc t1.onesPrefix) t4).onesPrefix

theorem dhigh_poly (hc : Local C) (h : Poly C s w) : PolyN C s (fun x => dhigh (w x)) := by
  have t1 := tailU_poly h
  have t2 := tailU_poly t1
  have t3 := tailU_poly t2
  have t4 := tailU_poly t3
  exact (tailU_poly (skip_poly hc (h.onesPrefix.times hc t1.onesPrefix) t4)).onesPrefix

theorem select_poly (hc : Local C) (h : Poly C s w) (i : PolyN C s p) (v : PolyN C s q) :
    Poly C s (fun x => select (w x) (p x) (q x)) := by
  have t1 := tailU_poly h
  have t2 := tailU_poly t1
  have t3 := tailU_poly t2
  have t4 := tailU_poly t3
  exact skip_poly hc ((i.times hc t1.onesPrefix).plus v) t4

theorem good_poly (hc : Local C) (h : Poly C s w) : PolyB C s (fun x => good (w x)) := by
  have t1 := tailU_poly h
  have t2 := tailU_poly t1
  have t3 := tailU_poly t2
  have t4 := tailU_poly t3
  have pq := h.onesPrefix
  have pa := t1.onesPrefix
  have hd := ((presentU_poly hc h).and (presentU_poly hc t1)).and
    ((presentU_poly hc t2).and (t2.onesPrefix.lt pq)) |>.and
    ((presentU_poly hc t3).and (t3.onesPrefix.lt pa))
  have k := pq.times hc pa
  have ht := skip_poly hc k t4
  have walk := (walk_poly hc pq pa k t4).left
  have ft := tailU_poly (tailU_poly ht)
  have hEmpty : PolyB C s (fun x => (tailU (tailU (itemsEnd (w x)))).isEmpty) := by
    apply ((ft.wordLen hc).pos.not).eq
    intro x
    apply congrArg Effective.bit
    change (!decide (0<(tailU (tailU (itemsEnd (w x)))).length))=(tailU (tailU (itemsEnd (w x)))).isEmpty
    generalize tailU (tailU (itemsEnd (w x))) = z
    cases z <;> rfl
  have ret := (((presentU_poly hc ht).and (ht.onesPrefix.lt pa)).and
    (presentU_poly hc (tailU_poly ht))).and ((tailU_poly ht).onesPrefix.lt pa)
  exact (hd.and walk).and (ret.and hEmpty)

end FixedOctal.Decode

