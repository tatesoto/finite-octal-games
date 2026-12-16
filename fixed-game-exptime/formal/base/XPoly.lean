import XCostPair

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective List Assembler Timed
open FixedOctal Bits

def Growth {X : Type} (s f : X → Nat) : Prop :=
  ∃ a d, ∀ x, f x≤a*(s x+1)^d

variable {X Y : Type} {C : Context X} {D : Context Y} {s t : X → Nat}
variable {p q r : X → Nat} {u v w : X → Word} {b c : X → Bool}

theorem Growth.bound (h : Growth s p) (e : ∀ x,q x≤p x) : Growth s q := by
  rcases h with ⟨a,d,g⟩
  exact ⟨a,d,fun x => Nat.le_trans (e x) (g x)⟩

theorem Growth.scale (h : Growth s p) (e : ∀ x,s x≤t x) : Growth t p := by
  rcases h with ⟨a,d,g⟩
  exact ⟨a,d,fun x => Nat.le_trans (g x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := e x;omega) _))⟩

theorem Growth.pull (h : Growth s p) (f : Y → X) :
    Growth (fun y => s (f y)) (fun y => p (f y)) := by
  rcases h with ⟨a,d,g⟩
  exact ⟨a,d,fun x => g (f x)⟩

theorem Growth.base (s : X → Nat) : Growth s s :=
  ⟨1,1,fun x => by simp⟩

theorem Growth.const (s : X → Nat) (a : Nat) : Growth s (fun _ => a) :=
  ⟨a,0,fun _ => by simp⟩

theorem Growth.add (h : Growth s p) (g : Growth s q) : Growth s (fun x => p x+q x) := by
  rcases h with ⟨a,c,h⟩
  rcases g with ⟨b,d,g⟩
  refine ⟨a+b,max c d,fun x => ?_⟩
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact Nat.le_trans (h x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left c d)))
  · exact Nat.le_trans (g x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right c d)))

theorem Growth.mul (h : Growth s p) (g : Growth s q) : Growth s (fun x => p x*q x) := by
  rcases h with ⟨a,c,h⟩
  rcases g with ⟨b,d,g⟩
  refine ⟨a*b,c+d,fun x => ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul (h x) (g x)) (by rw [Nat.pow_add];grind only)

theorem Growth.addC (h : Growth s p) (i : Nat) :
    Growth s (fun x => p x+i) := h.add (Growth.const s i)

theorem Growth.mulC (i : Nat) (h : Growth s p) :
    Growth s (fun x => i*p x) := (Growth.const s i).mul h

theorem Growth.max (h : Growth s p) (g : Growth s q) :
    Growth s (fun x => max (p x) (q x)) := (h.add g).bound fun _ => by omega

def Poly (C : Context X) (s : X → Nat) (f : X → Word) :=
  Growth s (fun x => (f x).length) ∧ ∃ T, Runs C f T ∧ Growth s T

abbrev PolyN (C : Context X) (s : X → Nat) (p : X → Nat) :=
  Poly C s (fun x => num (p x))
abbrev PolyB (C : Context X) (s : X → Nat) (p : X → Bool) :=
  Poly C s (fun x => Effective.bit (p x))

theorem Poly.eq (h : Poly C s u) (e : ∀ x,u x=v x) : Poly C s v :=
  (funext e : u=v) ▸ h

theorem Poly.as_num (h : PolyN C s p) : Growth s p := by
  have e := h.1
  simpa only [num,List.length_replicate] using e

theorem Poly.num {T : X → Nat} (h : Quant C p T) (a : Growth s p) (g : Growth s T) :
    PolyN C s p := ⟨by change Growth s (fun x => (Effective.num (p x)).length);simpa only [Effective.num,List.length_replicate] using a,⟨T,h,g⟩⟩

theorem Poly.bool {T : X → Nat} (h : Flag C b T) (g : Growth s T) :
    PolyB C s b := ⟨Growth.const s 1,⟨T,h,g⟩⟩

theorem Poly.scale (h : Poly C s u) (e : ∀ x,s x≤t x) : Poly C t u := by
  rcases h with ⟨g,T,h,hT⟩
  exact ⟨g.scale e,T,h,hT.scale e⟩

theorem Poly.weaken (h : Poly C s u) {p : Y → X} (e : Extends C D p) :
    Poly D (fun x => s (p x)) (fun x => u (p x)) := by
  rcases h with ⟨g,T,h,hT⟩
  exact ⟨g.pull p,T ∘ p,h.weaken e,hT.pull p⟩

theorem Poly.lift (h : Poly C s u) (repr : Y → Word) (n : Nat) :
    Poly (C.extend repr n) (fun p => s p.1) (fun p => u p.1) :=
  h.weaken (extends_old _ _ _)

theorem Poly.current (s : X → Nat) (repr : Y → Word) (n : Nat) :
    Poly (C.extend repr n) (fun p => s p.1+(repr p.2).length) (fun p => repr p.2) := by
  have a : Growth (fun p : X×Y => s p.1+(repr p.2).length) (fun p => (repr p.2).length) :=
    (Growth.base _).bound (by intro _;omega)
  exact ⟨a,_,Cost.current C repr n,(a.mulC 5).addC 4⟩

theorem Poly.constant (C : Context X) (s : X → Nat) (w : Word) : Poly C s (fun _ => w) :=
  ⟨Growth.const s _,_,const C w,Growth.const s _⟩

theorem Poly.numeral (C : Context X) (s : X → Nat) (a : Nat) : PolyN C s (fun _ => a) :=
  Poly.constant C s (Effective.num a)

theorem Poly.flag (C : Context X) (s : X → Nat) (b : Bool) : PolyB C s (fun _ => b) :=
  Poly.constant C s [b]

theorem Poly.cons (h : Poly C s u) (b : Bool) : Poly C s (fun x => b::u x) := by
  rcases h with ⟨g,T,h,hT⟩
  exact ⟨g.addC 1,_,h.cons b,hT.addC 1⟩

theorem Poly.tail (h : Poly C s u) : Poly C s (fun x => (u x).tail) := by
  rcases h with ⟨g,T,h,hT⟩
  refine ⟨g.bound (fun x => ?_),_,h.tail,hT.addC 2⟩
  cases e : u x <;> simp [e]

theorem Poly.reverse (h : Poly C s u) : Poly C s (fun x => (u x).reverse) := by
  rcases h with ⟨g,T,h,hT⟩
  exact ⟨by simpa only [List.length_reverse] using g,_,h.reverse,(hT.add (g.mulC 2)).addC 2⟩

theorem Poly.append (h : Poly C s u) (k : Poly C s v) : Poly C s (fun x => u x++v x) := by
  rcases h with ⟨g,T,h,hT⟩
  rcases k with ⟨r,U,k,hU⟩
  exact ⟨by simpa only [List.length_append] using g.add r,_,h.append k,((hU.add hT).add (g.mulC 4)).addC 4⟩

theorem Poly.pair (h : Poly C s u) (k : Poly C s v) : Poly C s (fun x => Effective.pair (u x) (v x)) := by
  rcases h with ⟨g,T,h,hT⟩
  rcases k with ⟨r,U,k,hU⟩
  refine ⟨by simpa only [pair_length] using ((g.mulC 2).add r).addC 1,_,h.pair k,?_⟩
  exact (((hU.addC 1).add ((hT.add (g.mulC 2)).addC 2)).add ((((g.mulC 22).add (r.mulC 11)).addC 32).mul g)).addC 2

theorem Poly.proj (right : Bool) (h : Poly C s (fun x => Effective.pair (u x) (v x))) :
    Poly C s (fun x => if right then v x else u x) := by
  rcases h with ⟨g,T,h,hT⟩
  have a : Growth s (fun x => (u x).length) := g.bound fun x => by rw [pair_length];omega
  have b : Growth s (fun x => (v x).length) := g.bound fun x => by rw [pair_length];omega
  have tt := ((hT.add (a.mulC 5)).add (b.mulC 4)).addC 7
  exact ⟨g.bound (fun x => by rw [pair_length];cases right <;> simp <;> omega),
    _,projection_pair right h,tt⟩

theorem Poly.left (h : Poly C s (fun x => Effective.pair (u x) (v x))) : Poly C s u :=
  h.proj false

theorem Poly.right (h : Poly C s (fun x => Effective.pair (u x) (v x))) : Poly C s v :=
  h.proj true

theorem Poly.plus (h : PolyN C s p) (k : PolyN C s q) : PolyN C s (fun x => p x+q x) := by
  have gp := h.as_num
  have gq := k.as_num
  obtain ⟨_,T,h,hT⟩ := h
  obtain ⟨_,U,k,hU⟩ := k
  exact Poly.num (add h k) (gp.add gq) (((hU.add hT).add (gp.mulC 4)).addC 4)

theorem Poly.minus (h : PolyN C s p) (k : PolyN C s q) : PolyN C s (fun x => p x-q x) := by
  have gp := h.as_num
  have gq := k.as_num
  obtain ⟨_,T,h,hT⟩ := h
  obtain ⟨_,U,k,hU⟩ := k
  exact Poly.num (Cost.minus h k) (gp.bound fun _ => by omega)
    (((hT.add hU).add (((gp.mulC 11).addC 13).mul gq)).addC 2)

theorem Poly.drop (h : Poly C s u) (k : PolyN C s p) : Poly C s (fun x => (u x).drop (p x)) := by
  have gp := k.as_num
  obtain ⟨g,T,h,hT⟩ := h
  obtain ⟨_,U,k,hU⟩ := k
  exact ⟨g.bound (fun x => by simp),_,dest h k,
    (((hT.add hU).add (((g.mulC 11).addC 13).mul gp)).addC 2)⟩

theorem Poly.pos (h : PolyN C s p) : PolyB C s (fun x => decide (0<p x)) := by
  have gp := h.as_num
  obtain ⟨_,T,h,hT⟩ := h
  exact Poly.bool (positive h) (hT.add ((gp.mulC 2).addC 5))

theorem Poly.choose (h : Poly C s u) {f g k : X → Word}
    (a : Poly C s f) (b : Poly C s g) (c : Poly C s k) :
    Poly C s (fun x => Effective.choose (u x) (f x) (g x) (k x)) := by
  obtain ⟨hg,T,h,hT⟩ := h
  obtain ⟨hf,V,a,hV⟩ := a
  obtain ⟨hh,W,b,hW⟩ := b
  obtain ⟨hk,Z,c,hZ⟩ := c
  refine ⟨(hf.max (hh.max hk)).bound (fun x => ?_),_,h.choose a b c,
    hT.add (((hg.mulC 2).addC 3).add (hV.max (hW.max hZ)))⟩
  cases e : u x with
  | nil => simp [Effective.choose,e];omega
  | cons bit r => cases bit <;> simp [Effective.choose,e] <;> omega

theorem Poly.ite (h : PolyB C s b) (f : Poly C s u) (g : Poly C s v) :
    Poly C s (fun x => if b x then u x else v x) :=
  (h.choose g g f).eq (fun x => by cases b x <;> rfl)

theorem Poly.not (h : PolyB C s b) : PolyB C s (fun x => !b x) :=
  (h.ite (Poly.flag C s false) (Poly.flag C s true)).eq (fun x => by cases e : b x <;> simp [e])

theorem Poly.or (h : PolyB C s b) (k : PolyB C s c) : PolyB C s (fun x => b x || c x) :=
  (h.ite (Poly.flag C s true) k).eq (fun x => by cases e : b x <;> simp [e])

theorem Poly.and (h : PolyB C s b) (k : PolyB C s c) : PolyB C s (fun x => b x && c x) :=
  (h.ite k (Poly.flag C s false)).eq (fun x => by cases e : b x <;> simp [e])

theorem Poly.lt (h : PolyN C s p) (k : PolyN C s q) : PolyB C s (fun x => decide (p x<q x)) :=
  ((k.minus h).pos).eq (fun x => by apply congrArg Effective.bit;simp;omega)

theorem Poly.le (h : PolyN C s p) (k : PolyN C s q) : PolyB C s (fun x => decide (p x≤q x)) :=
  (k.lt h).not.eq (fun x => by
    apply congrArg Effective.bit
    by_cases e : p x≤q x
    · simp [e,show ¬q x<p x by omega]
    · simp [e,show q x<p x by omega])

theorem Poly.equals (h : PolyN C s p) (k : PolyN C s q) : PolyB C s (fun x => decide (p x=q x)) :=
  ((h.le k).and (k.le h)).eq (fun x => by
    apply congrArg Effective.bit
    by_cases e : p x=q x
    · simp [e]
    · by_cases he : p x≤q x
      · simp [e,he,show ¬q x≤p x by omega]
      · simp [e,he])

end FixedOctal.Cost

