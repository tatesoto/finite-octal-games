import ShortLow
import ShortSlide
import XSignal

/-! One high child: both the four protected contacts and all three
    exceptional low columns, including the displaced tower, on the
    instantiated board. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

variable {w : Nat} {a b : Site w} {s u t : Shape} {v y j n : Nat}

theorem occurs_awake {R C k : Int} (h : Occurs R C t k) :
    dormant t=false := by
  cases t <;> first | rfl | exact False.elim h

theorem ordinary_contact (h : safeLow s u=some t) {r : Shape}
    (e : physical t=physical r) : ¬Changed r := by
  have ht : t=.b .D ∨ ∃b,t=.padL b := by
    unfold safeLow at h
    split at h <;> (try split at h) <;> simp_all
    exact .inr ⟨_,h.symm⟩
  rintro (rfl|hp)
  · rcases ht with rfl|⟨_,rfl⟩ <;> contradiction
  · rcases ht with rfl|⟨_,rfl⟩ <;>
      cases r <;> first | contradiction | exact Bool.false_ne_true hp

theorem same_of_labels {p q s : Nat}
    (ha : p∈labels a.tag) (hb : q∈labels b.tag)
    (e : s=p^^^q) (lo : s<4)
    (parity : s%2=(Op.pair.point par a.tag b.tag%2).toNat) :
    s∈sameLow a.tag b.tag := by
  refine List.mem_flatMap.mpr ⟨p,ha,List.mem_filterMap.mpr ⟨q,hb,?_⟩⟩
  simp [←e,lo,parity]

theorem same_nonempty {p : Nat} (h : p∈sameLow s u) :
    (sameLow s u).isEmpty=false := by
  cases e : sameLow s u with
  | nil => rw [e] at h;contradiction
  | cons => rfl

theorem unprotected (ha : legal a) (hb : legal b)
    (test : testMixed a.tag b.tag=true) (hp : protects a.tag b.tag=none)
    (hy : col w y = col w (addr w a-addr w b-removal w))
    (pos : 0<y) {l : Nat → Nat} (st : StableLow w l) :
    l y = nominal w y := by
  rcases st y pos with he|⟨z,hz,hc,he⟩
  · exact he
  · obtain ⟨r,hr,eq⟩ := mixed_hits w a b z ha hb hz test (hy.symm.trans he)
    simp only [hp] at hr
    exact False.elim (ordinary_contact hr eq hc)

theorem Paint.label_low (P : Paint w) {y : Nat} (hy : P.label y<4) :
    P.label y=P.low y := by
  apply P.unmarked
  rintro ⟨z,hz⟩
  rw [P.marked hz] at hy
  obtain ⟨x,_,vx⟩ := hz
  have := P.range _ _ _ vx
  omega

theorem mixed_bg {i j : Int}
    (ha : legal a) (hb : legal b)
    (hi : Occurs (layout w).R (layout w).C a.tag i)
    (hj : Occurs (layout w).R (layout w).C b.tag j)
    (hs : v∈sameLow a.tag b.tag)
    (hp : protects a.tag b.tag=none)
    (pos : 0<y)
    (e : (y:Int)=addr w a+i-(addr w b+j)-removal w)
    {l : Nat → Nat} (st : StableLow w l) :
    l y = 2^^^v := by
  have late := timely (Numerical.frame w) (Numerical.timed w a ha)
    (Numerical.timed w b hb) hi hj (by omega)
  have test : testMixed a.tag b.tag=true := by
    simp [testMixed,occurs_awake hi,late,same_nonempty hs]
  have req : suppress a.tag b.tag v ∈ mixedNeed a.tag b.tag := by
    simp only [mixedNeed,occurs_awake hi,Bool.false_and,Bool.false_eq_true,
      ite_false,test,hp]
    simpa using List.mem_map.mpr
      (⟨v,hs,rfl⟩ : ∃ x ∈ sameLow a.tag b.tag, suppress a.tag b.tag x = suppress a.tag b.tag v)
  have coly : col w y = col w (addr w a-addr w b-removal w) := by
    rw [e,col_partner hi hj]
  rw [unprotected ha hb test hp coly pos st,nominal,e,bg_partner ha hb hi hj (.hl req),
    suppress,Nat.xor_assoc _ (eta b.tag) (eta b.tag),Nat.xor_self,Nat.xor_zero,
    Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem protected_high (S : Signals w) (l : Nat → Nat)
    (h : ∀n,l n<4) (p : ∀n,l n%2=n%2) {i j : Int}
    (ha : legal a) (hb : legal b)
    (hi : Occurs (layout w).R (layout w).C a.tag i)
    (hj : Occurs (layout w).R (layout w).C b.tag j)
    (hp : protects a.tag b.tag=some s)
    (e : (y:Int)=addr w a+i-(addr w b+j)-removal w) :
    4≤(paint S l h p).label y := by
  obtain ⟨hm,hc,ho,_,he⟩ := Numerical.protected_partner w ha hb hp hi hj
  obtain ⟨z,vz⟩ := certain_high S (x:=retag a s) hc ho
  have hs := paint_high S l h p hm vz
  rw [←he,←e,Int.toNat_natCast] at hs
  rw [hs]
  exact (paintValue_range S vz).1

theorem paint_mixed (S : Signals w) (l : Nat → Nat)
    (h : ∀n,l n<4) (p : ∀n,l n%2=n%2) (st : StableLow w l)
    {n x y d : Nat} (hd : (d:Int)=removal w) (he : x+y+d=n) (pos : 0<y)
    (hn : 4≤(paint S l h p).label n)
    (hx : (paint S l h p).label x/4=(paint S l h p).label n/4)
    (hy : (paint S l h p).label y<4) :
    (paint S l h p).label y ≠ ((paint S l h p).label x ^^^ (paint S l h p).label n) := by
  let P := paint S l h p
  change 4≤P.label n at hn
  change P.label x/4=P.label n/4 at hx
  change P.label y<4 at hy
  obtain ⟨a,ha,va⟩ := P.label_high hn
  obtain ⟨b,hb,vb⟩ := P.label_high (show 4≤P.label x by omega)
  change paintValue S a _=some _ at va
  change paintValue S b _=some _ at vb
  have hi := paintValue_occ S va
  have hj := paintValue_occ S vb
  have ee : (y:Int)=addr w a+((n:Int)-addr w a)-
      (addr w b+((x:Int)-addr w b))-removal w := by omega
  intro eq
  change P.label y=P.label x^^^P.label n at eq
  rw [Nat.xor_comm] at eq
  have hp : P.label y%2 = (Op.pair.point par a.tag b.tag%2).toNat := by
    have := P.parity hy
    have := mark_parity w a ha
    have := mark_parity w b hb
    have := hi.even (layout w).r_even (Numerical.even_stride w)
    have := hj.even (layout w).r_even (Numerical.even_stride w)
    have := (Numerical.split_bounds w).2.2.2
    change P.label y%2 =
      ((Octal.Binary.Short.Board.paint par a.tag +
       Octal.Binary.Short.Board.paint par b.tag + 1)%2).toNat
    omega
  have hs := same_of_labels (pv_labels S va) (pv_labels S vb) eq hy hp
  cases heq : protects a.tag b.tag with
  | some s =>
    have ht : 4≤P.label y := protected_high S l h p ha hb hi hj heq ee
    omega
  | none =>
    have e1 := mixed_bg ha hb hi hj hs heq pos ee st
    have e2 : P.label y=l y := P.label_low hy
    rw [Nat.xor_comm] at e1
    exact (xor_two hy).2.2 (e1.symm.trans e2.symm)

end FixedOctal.Board
