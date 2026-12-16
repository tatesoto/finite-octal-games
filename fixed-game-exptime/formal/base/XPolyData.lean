import XPolyFold

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective Assembler Timed Listed
open FixedOctal Bits

variable {X A : Type} {C : Context X} {s : X → Nat} {u : X → Word}

theorem Poly.primitive {p : X → Nat} {repr : A → Word} (hC : Local C)
    (h : PolyN C s p) (v : X → Nat → A)
    (z : Poly C s (fun x => repr (v x 0))) (f : X → Nat → A → A)
    (body : Poly (C.extend (prodCode Effective.num repr) C.size) (wt s (prodCode Effective.num repr))
      (fun x => repr (f x.1 x.2.1 x.2.2)))
    (L : X → Nat) (hL : Growth s L)
    (eq : ∀ x i,v x (i+1)=f x i (v x i))
    (good : ∀ x i,i≤p x → (repr (v x i)).length≤L x) :
    Poly C s (fun x => repr (v x (p x))) := by
  let out : Nat×A → Word := prodCode Effective.num repr
  have init : Poly C s (fun x => out (0,v x 0)) := (Poly.numeral C s 0).pair z
  have ix := (Poly.current (C:=C) s out C.size).left
  have inc := (ix.plus (Poly.numeral (C.extend out C.size) (wt s out) 1))
  have bs : Poly (C.extend out C.size) (wt s out)
      (fun x => out (x.2.1+1,f x.1 x.2.1 x.2.2)) := inc.pair body
  have eq' (x : X) (i : Nat) : (i+1,v x (i+1))=(i+1,f x i (v x i)) := by rw [eq]
  have hb (x : X) (i : Nat) (hi : i≤p x) :
      (out (i,v x i)).length ≤ 2*p x+L x+1 := by
    dsimp [out,prodCode]
    rw [pair_length]
    simp only [Effective.num,List.length_replicate]
    have a := good x i hi
    omega
  exact (Poly.iterate_spec (step:=fun x (a : Nat×A) => (a.1+1,f x a.1 a.2)) hC h (fun x i => (i,v x i)) init bs
      (fun x => 2*p x+L x+1) ((h.as_num.mulC 2).add hL |>.addC 1) eq' hb).right

def counterRep := prodCode Effective.num Effective.bit

theorem Poly.any_below {p : X → Nat} (hC : Local C) (h : PolyN C s p)
    (f : X → Nat → Bool)
    (test : PolyB (C.extend counterRep C.size) (wt s counterRep) (fun x => f x.1 x.2.1)) :
    PolyB C s (fun x => (List.range (p x)).any (f x)) := by
  let g := fun (x : X) (i : Nat) => (List.range i).any (f x)
  let body := fun (x : X) (i : Nat) (v : Bool) => v || f x i
  have hB := (Poly.current (C:=C) s counterRep C.size).right.or test
  exact Poly.primitive hC h g (Poly.flag C s false) body hB
    (fun _ => 1) (Growth.const s 1)
    (by intro x i;simp [g,body,List.range_succ,List.any_append])
    (by intro _ _ _;exact Nat.le_refl _)

theorem Poly.fixed_any {I : Type} (f : X → I → Bool) (items : List I)
    (h : ∀ i∈items, PolyB C s (fun x => f x i)) :
    PolyB C s (fun x => items.any (f x)) := by
  induction items with
  | nil => exact Poly.flag C s false
  | cons i t ih =>
    exact (h i List.mem_cons_self).or (ih (fun j e => h j (List.mem_cons_of_mem _ e)))

theorem Poly.fixed_num_mul {p : X → Nat} (h : PolyN C s p) (d : Nat) :
    PolyN C s (fun x => d*p x) := by
  induction d with
  | zero => simpa only [Nat.zero_mul] using Poly.numeral C s 0
  | succ d ih => simpa only [Nat.succ_mul] using ih.plus h

theorem Poly.rawInput :
    Poly (inputCtx (id : Word → Word)) (fun w => w.length) id := by
  have a : Runs (inputCtx (id : Word → Word)) (fun w => w.reverse) (fun w => 5*w.reverse.length+4) :=
    Runs.projection 0 (by decide) (fun _ _ h => h)
  have b := a.reverse.eq List.reverse_reverse
  exact ⟨Growth.base _,_,b,by
    simp only [List.length_reverse]
    exact ((((Growth.base _).mulC 5).addC 4).add ((Growth.base _).mulC 2)).addC 2⟩

theorem Poly.head (h : Poly C s u) : PolyB C s (fun x => (u x).headD false) :=
  (h.choose (Poly.flag C s false) (Poly.flag C s false) (Poly.flag C s true)).eq (fun x => by
    cases e : u x with
    | nil => simp [Effective.choose,Effective.bit,e]
    | cons b t => cases b <;> simp [Effective.choose,Effective.bit,e])

theorem Poly.take (h : Poly C s u) (k : Nat) : Poly C s (fun x => (u x).take k) := by
  induction k generalizing u with
  | zero => simpa only [List.take_zero] using Poly.constant C s []
  | succ k ih =>
    have p := ih h.tail
    apply (h.choose (Poly.constant C s []) (p.cons false) (p.cons true)).eq
    intro x
    cases e : u x with
    | nil => simp [Effective.choose]
    | cons b t => cases b <;> simp [Effective.choose,List.take_succ_cons]

theorem value_pre (w u : Word) :
    w.foldl (fun n b => n*2+b.toNat) (value u)=value (u++w) := by
  induction w generalizing u with
  | nil => simp
  | cons b w ih =>
    rw [List.foldl_cons,show value u*2+b.toNat=value (u++[b]) by
       cases b <;> simp [value_append,value],ih,List.append_assoc]
    rfl

theorem Poly.decodeNat (hC : Local C) (h : Poly C s u)
    (g : Growth s (fun x => value (u x))) : PolyN C s (fun x => value (u x)) := by
  have bv (b : Bool) : PolyN (C.extend Effective.num C.size) (wt s Effective.num)
      (fun p : X×Nat => p.2*2+b.toNat) := by
    have q := Poly.current (C:=C) s Effective.num C.size
    apply ((q.plus q).plus (Poly.numeral _ _ b.toNat)).eq
    intro p
    dsimp only
    rw [Nat.mul_two]
  apply (Poly.fold (repr:=Effective.num) (step:=fun _ n b => n*2+b.toNat)
    (init:=fun _ => 0) hC h (Poly.numeral C s 0) bv _ g ?_).eq
  · intro x
    exact congrArg Effective.num (value_pre (u x) [])
  · intro x a v e
    rw [show (0:Nat)=value [] by rfl,value_pre,List.nil_append]
    simp only [Effective.num,List.length_replicate]
    rw [e,value_append]
    have p : 0<2^v.length := Nat.pow_pos (by decide)
    have k := Nat.le_mul_of_pos_right (value a) p
    omega

end FixedOctal.Cost

