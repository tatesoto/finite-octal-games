import XPolyData
import XRawFields
import XCostRun

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective Assembler Timed Listed
open FixedOctal Bits

variable {X A : Type} {C : Context X} {s : X → Nat} {u : X → Word} {p q : X → Nat}

theorem Poly.wordLen (hC : Local C) (h : Poly C s u) :
    PolyN C s (fun x => (u x).length) := by
  let add := fun (x : X) (n : Nat) (_ : Bool) => n+1
  have body (b : Bool) : PolyN (C.extend Effective.num C.size) (wt s Effective.num)
      (fun x => add x.1 x.2 b) :=
    (Poly.current (C:=C) s Effective.num C.size).plus (Poly.numeral _ _ 1)
  have eq (x : X) (n : Nat) (l : Word) : l.foldl (add x) n=n+l.length := by
    induction l generalizing n with
    | nil => simp
    | cons b l ih => simp [ih,add,Nat.add_assoc,Nat.add_comm 1]
  have e := Poly.fold hC h (Poly.numeral C s 0) body _ h.1 (by
    intro x a v e
    rw [eq x,e]
    simp [Effective.num])
  exact e.eq (fun x => by rw [eq x,Nat.zero_add])

theorem Poly.wordTake (hC : Local C) (h : Poly C s u) (k : PolyN C s p) :
    Poly C s (fun x => (u x).take (p x)) := by
  apply ((h.reverse.drop ((h.wordLen hC).minus k)).reverse).eq
  intro x
  rw [List.drop_reverse,List.reverse_reverse]
  by_cases e : p x≤(u x).length
  · rw [show (u x).length-((u x).length-p x)=p x by omega]
  · have a : (u x).length - p x=0 := by omega
    rw [a,Nat.sub_zero,List.take_length,List.take_of_length_le (by omega)]

theorem Poly.times (hC : Local C) (a : PolyN C s p) (b : PolyN C s q) :
    PolyN C s (fun x => p x*q x) := by
  have a' := (a.lift Effective.num C.size).scale (scale_in s Effective.num)
  have c := (Poly.current (C:=C) s Effective.num C.size).plus a'
  apply Poly.iterate_spec (step:=fun x a => a+p x) hC b (fun x i => p x*i) (Poly.numeral C s 0)
    c (fun x => p x*q x) (a.as_num.mul b.as_num)
  · intro x i
    exact Nat.mul_succ _ _
  · intro x i hi
    simpa only [Effective.num,List.length_replicate] using Nat.mul_le_mul_left (p x) hi

theorem Poly.twoPower (hC : Local C) (h : PolyN C s p) (g : Growth s (fun x => 2^p x)) :
    PolyN C s (fun x => 2^p x) := by
  have a := Poly.current (C:=C) s Effective.num C.size
  have c : PolyN (C.extend Effective.num C.size) (wt s Effective.num) (fun e : X×Nat => e.2*2) :=
    (a.plus a).eq (fun x => by dsimp only;rw [Nat.mul_two])
  apply Poly.iterate_spec (step:=fun _ a => a*2) hC h (fun x i => 2^i) (Poly.numeral C s 1) c _ g
  · intro _ _; exact Nat.pow_succ _ _
  · intro x i hi
    simpa only [Effective.num,List.length_replicate] using Nat.pow_le_pow_right (by decide : 0<2) hi

theorem Poly.bind {repr : A → Word} {v : X → A} {out : X×A → Word}
    (hC : Local C)
    (h : Poly C s (fun x => repr (v x)))
    (g : Poly (C.extend repr C.size) (wt s repr) out) :
    Poly C s (fun x => out (x,v x)) := by
  obtain ⟨a,T,h,gT⟩ := h
  obtain ⟨b,U,g,gU⟩ := g
  have q := (Growth.base s).add a
  have t : Growth s (fun x => U (x,v x)) := gU.comp (fun x => (x,v x)) q
  have l : Growth s (fun x => (out (x,v x)).length) := b.comp (fun x => (x,v x)) q
  refine ⟨l,fun x => T x+(U (x,v x)+(2*(repr (v x)).length+4*(out (x,v x)).length+6)),?_,
    gT.add (t.add ((((a.mulC 2).add (l.mulC 4)).addC 6)))⟩
  intro n hn
  obtain ⟨B,hB⟩ := h n hn
  obtain ⟨F,hF⟩ := uniform hC repr g n hn (n+1) (by change max C.size (n+1)≤n+1;omega)
  refine ⟨Assembler.seq B (Assembler.seq F (replaceTo (n+1) n (n+2))),fun x m hx hs => ?_⟩
  let a := repr (v x)
  let m1 := put m n a
  let f := out (x,v x)
  let m2 := put m1 (n+1) f
  have e : (C.extend repr n).holds (x,v x) m1 :=
    ⟨C.stable hx hn _,set_here _ _ _⟩
  have fr := (hs.after a).after f
  have r := replace_time (r:=n+1) (d:=n) (j:=n+2) (by omega) (by omega) (by omega) m2 fr.absent
  have ea : m2 n=a := by
    unfold m2 m1
    rw [set_other _ _ _ (by omega : n≠n+1),set_here]
  have eb : m2 (n+1)=f := set_here _ _ _
  have ec : put m2 (n+1) []=m1 := by
    unfold m2
    rw [overwrite,restore (hs.after _).absent]
  rw [ea,eb,ec] at r
  exact ((hB x m hx hs).seq ((hF (x,v x) m1 e (hs.after _)).seq r)).target (overwrite _ _ _ _)

theorem Poly.closedE {f : Word → Bool} (h : PolyB (inputCtx (id : Word → Word))
    (fun x => 2^(x.length+1)) f) : Standard.E f := by
  obtain ⟨_,T,h,g⟩ := h
  obtain ⟨D,run⟩ := timed_decider h
  obtain ⟨A,d,g⟩ := g
  let a := (A+1).log2+1
  let B := a+2*d
  refine ⟨2*B+3,D,fun w => ?_⟩
  obtain ⟨k,hk,c,he,hf,hg⟩ := run w
  refine ⟨k,Nat.le_trans hk ?_,c,he,hf,hg⟩
  let n := w.length+1
  have nn : 1≤n := by dsimp only [n];omega
  have hA : A+1 ≤ 2^a := Nat.le_of_lt <| (Nat.log2_lt (by omega)).mp (show (A+1).log2<a by dsimp [a];omega)
  have eA : a≤a*n := by simpa using Nat.mul_le_mul_left a nn
  have hA' := Nat.le_trans hA (Nat.pow_le_pow_right (show 0<(2:Nat) by decide) eA)
  have s2 : 2^n+1≤2^(2*n) := by
    have h := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show n+1≤2*n by omega)
    rw [Nat.pow_succ] at h
    have pos := Nat.pow_pos (n:=n) (show 0<(2:Nat) by decide)
    omega
  have s2' := Nat.pow_le_pow_left s2 d
  have a1 : T w+1≤(A+1)*(2^n+1)^d := by
    rw [Nat.add_mul,Nat.one_mul]
    have h := g w
    change T w≤A*(2^n+1)^d at h
    have pos : 0<((2:Nat)^n+1)^d := Nat.pow_pos (Nat.succ_pos _)
    omega
  have t1 := Nat.le_trans a1 (Nat.mul_le_mul hA' s2')
  rw [←Nat.pow_mul,←Nat.pow_add] at t1
  have k1 : a*n+(2*n)*d=B*n := by
    change a*n+(2*n)*d=(a+2*d)*n
    calc
      a*n+(2*n)*d = a*n+(2*d)*n := by
        have e : (2*n)*d=(2*d)*n := (Nat.mul_assoc 2 n d).trans
          ((congrArg (2*·) (Nat.mul_comm n d)).trans (Nat.mul_assoc 2 d n).symm)
        exact congrArg (a*n+·) e
      _ = (a+2*d)*n := (Nat.add_mul _ _ _).symm
  rw [k1] at t1
  have Bpos : 1≤B := by dsimp [B,a];omega
  have hN : n≤B*n := by simpa using Nat.mul_le_mul_right n Bpos
  have len := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n)))
    (Nat.pow_le_pow_right (show 0<(2:Nat) by decide) hN)
  have t2 : 2*(w.length+(T w+1))+2 ≤ 2^(B*n+2) := by
    rw [Nat.pow_add]
    change _≤2^(B*n)*4
    change w.length+1≤2^(B*n) at len
    omega
  have z := Nat.mul_le_mul t1 t2
  rw [←Nat.pow_add] at z
  have Spos : 0<2^(B*n+(B*n+2)) := Nat.pow_pos (by decide)
  have result : 1+(T w+1)*(2*(w.length+(T w+1))+2)≤2^(B*n+(B*n+2)+1) := by
    rw [Nat.pow_succ];omega
  apply Nat.le_trans result
  apply Nat.pow_le_pow_right (by decide)
  change B*n+(B*n+2)+1 ≤ (2*B+3)*n
  have mul : (2*B+3)*n = B*n+B*n+3*n := by
    calc
      _ = (2*B)*n+3*n := Nat.add_mul _ _ _
      _ = 2*(B*n)+3*n := congrArg (·+3*n) (Nat.mul_assoc 2 B n)
      _ = _ := congrArg (·+3*n) (Nat.two_mul (B*n))
  rw [mul]
  have := Nat.mul_le_mul_left 3 nn
  omega

theorem Poly.nIf {b : X → Bool} (h : PolyB C s b) (g : PolyN C s p) (k : PolyN C s q) :
    PolyN C s (fun x => if b x then p x else q x) :=
  (h.ite g k).eq (fun x => by cases e : b x <;> simp [e])

theorem Poly.bIf {b p q : X → Bool} (h : PolyB C s b) (g : PolyB C s p) (k : PolyB C s q) :
    PolyB C s (fun x => if b x then p x else q x) :=
  (h.ite g k).eq (fun x => by cases e : b x <;> simp [e])

end FixedOctal.Cost

