import MovingMask
import MovingNumbers

/-! Fixed whole-removal and unary masks. The external holes in the
first two pages, the reserved column and the tower have no interaction
with the remaining pads. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Mask Moving.Bands
variable {n x j : Nat} {J W D : Nat → Prop} {G : Rules}

def ladder (n x : Nat) :=
  ∃ j, j≤head n ∧ x=start n+j*radix n ∧
    Cup (depth n) ((head n:Int)-j)

def whole (n : Nat) (J W : Nat → Prop) (x : Nat) :=
  (0<x ∧ x≤radix n ∧ (x%2=1 ∨ x%2=0 ∧ ¬(J x ↔ x=start n))) ∨
    ladder n x ∨ W x

def unary (n : Nat) (D : Nat → Prop) (x : Nat) :=
  x<2*radix n ∧ x%2=1 ∨ x=radix n ∨ x=depth n*radix n ∨ D x

structure Clear (n : Nat) (J W D : Nat → Prop) : Prop where
  second : ¬J 2
  fourth : J 4
  here : J (start n)
  pads : Limited W
  wires : Limited D
  outside : ∀ x, W x → 2*radix n<x
  two : ∀ j, ¬W (2+j*radix n)
  separate : ∀ j, ¬W (start n+j*radix n)
  odd : ∀ x, D x → x%2=1

theorem tower_iff : ladder n x ↔ x=crown n ∨
    ∃ i, i%2=1 ∧ depth n+2≤i ∧ i≤2*depth n+1 ∧ x+i*radix n=crown n := by
  have hh := (height n).1
  constructor
  · rintro ⟨j,hj,rfl,v⟩
    rcases v with v|v
    · left;rw [show j=head n by omega,crown]
    · refine .inr ⟨head n-j,by omega,by omega,by omega,?_⟩
      rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_cancel' hj,crown]
  · rintro (rfl|⟨i,io,ib,iu,eq⟩)
    · exact ⟨head n,Nat.le_refl _,rfl,.inl (by omega)⟩
    · refine ⟨head n-i,by omega,?_,.inr ⟨by omega,by omega,by omega⟩⟩
      have := Nat.mul_le_mul_right (radix n) (by omega : i≤head n)
      unfold crown at eq
      rw [Nat.sub_mul]
      omega

theorem tower_bound (h : ladder n x) : 2*radix n<x ∧ x≤crown n := by
  obtain ⟨j,hj,rfl,v⟩ := h
  have hh := (height n).1
  have hm := slope n
  have hw := wide n
  unfold Cup at v
  have := Nat.mul_le_mul_right (radix n) (show 3≤j by omega)
  have := Nat.mul_le_mul_right (radix n) hj
  unfold crown;omega

theorem column0 {a b i k : Nat} (ha : 0<a) (sa : a≤radix n)
    (hb : 0<b) (sb : b≤radix n) (eq : a+i*radix n=b+k*radix n) :
    a=b ∧ i=k := by
  rcases Nat.lt_trichotomy i k with lt|e|lt
  · have := Nat.mul_le_mul_right (radix n) (show i+1≤k from lt)
    rw [Nat.succ_mul] at this
    omega
  · subst k;omega
  · have := Nat.mul_le_mul_right (radix n) (show k+1≤i from lt)
    rw [Nat.succ_mul] at this
    omega

theorem opening {a : Nat} (pa : 0<a) (e : a+j*radix n≤radix n) :
    a+j*radix n=a := by
  by_cases h : j=0
  · simp [h]
  · have := Nat.le_mul_of_pos_left (radix n) (by omega : 0<j);omega

variable (h : Clear n J W D)
include h

theorem finite_whole : Limited (whole n J W) := by
  obtain ⟨w,u⟩ := h.pads
  refine ⟨w+radix n+crown n,fun x v => ?_⟩
  rcases v with ⟨_,_,_⟩|l|k
  · omega
  · have := tower_bound l;omega
  · have := u x k;omega

theorem finite_unary : Limited (unary n D) := by
  obtain ⟨w,u⟩ := h.wires
  refine ⟨w+2*radix n+depth n*radix n,fun x v => ?_⟩
  have hw := wide n
  have hm := Nat.mul_pos (by have := slope n;omega : 0<depth n)
    (by omega : 0<radix n)
  rcases v with ⟨_,_⟩|rfl|rfl|k
  · omega
  · omega
  · omega
  · have := u x k;omega

theorem reserved (j : Nat) : ¬whole n J W (2+j*radix n) := by
  have hw := wide n
  have hp := post n
  rintro (⟨_,s,v⟩|⟨i,_,e,_⟩|k)
  · rw [opening (by decide : 0<2) s] at v
    exact v.elim (by omega) (fun a => a.2 (iff_of_false h.second (by omega)))
  · have := column0 (by decide : 0<2) (by omega) (by omega) hp.2.1 e
    omega
  · exact h.two j k

theorem on_tower (j : Nat) (u : j≤head n) :
    whole n J W (start n+j*radix n) ↔ Cup (depth n) ((head n:Int)-j) := by
  have hp := post n
  have p : 0<start n := by omega
  constructor
  · rintro (⟨_,s,v⟩|⟨i,_,e,c⟩|k)
    · rw [opening p s] at v
      exact False.elim (v.elim (by omega) (fun a => a.2 (iff_of_true h.here rfl)))
    · rw [(column0 p hp.2.1 p hp.2.1 e).2]
      exact c
    · exact False.elim (h.separate j k)
  · exact fun t => .inr (.inl ⟨j,u,rfl,t⟩)

variable (e : Fixed (whole n J W) (unary n D) G 0)
include e

theorem deck : Plain.Deck G (radix n) (depth n) where
  wide := by have := wide n;omega
  even := even n
  slope := slope n
  odd := odd n
  none := fun k v => Nat.lt_irrefl _ ((e.two k).mp v).1
  short := fun k v b => (e.one k).mpr (.inl ⟨v,b⟩)
  steps := by
    intro k b
    rw [e.one]
    constructor
    · rintro (⟨_,a⟩|a|a|a)
      · omega
      · exact .inl a
      · exact .inr a
      · have := h.odd k a;omega
    · exact fun v => .inr (v.imp id Or.inl)
  opening := fun k v b => (e.zero k).mpr (.inl ⟨by omega,v,.inl b⟩)
  closed := fun j v => reserved h j ((e.zero _).mp v)
  four := (e.zero _).mpr (.inl ⟨by decide,by have := wide n;omega,
    .inr ⟨by decide,fun v => (by have := post n;omega : 4≠start n) (v.mp h.fourth)⟩⟩)

theorem signature : Plain.Ladder G (radix n) (depth n) (start n) (head n) where
  pos := by have := post n;omega
  bound := (post n).2.1
  even := (post n).2.2
  tall := (height n).1
  odd := (height n).2
  pins := fun j u => (e.zero _).trans (on_tower h j u)

theorem blank : Plain.Blank G (radix n) := by
  intro k l u w
  rcases (e.zero k).mp w with ⟨_,b,_⟩|b|b
  · omega
  · have := tower_bound b;omega
  · have := h.outside k b;omega

theorem simple :
    Paint G (game G) (radix n) (depth n*radix n) 0 ∧
    (∀ i, game G i≤5) ∧ game G (crown n)=5 :=
  ⟨Plain.paint (deck h e) (blank h e),Plain.maximum (deck h e) (signature h e)⟩

end Moving.AddressBook
