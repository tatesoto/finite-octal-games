import XCostFold
import XBits

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective List Stack Listed Assembler Timed
open FixedOctal Bits

variable {X Y : Type} {C : Context X} {f g : X → Word} {T U : X → Nat}
variable {p q : X → Nat}

theorem Runs.append (hf : Runs C f T) (hg : Runs C g U) :
    Runs C (fun x => f x++g x) (fun x => U x+T x+4*(f x).length+4) := by
  intro n hn
  obtain ⟨G,hG⟩ := hg n hn
  obtain ⟨F,hF⟩ := hf (n+1) (by omega)
  let B := Assembler.seq G (Assembler.seq F (Assembler.seq (reverseTo (n+1) (n+2)) (reverseTo (n+2) n)))
  refine ⟨B,fun x s hx hs => ?_⟩
  let m := put s n (g x)
  let t := put m (n+1) (f x)
  have a := hG x s hx hs
  have b := hF x m (C.stable hx hn _) (hs.after _)
  have j : t (n+2)=[] := ((hs.after (g x)).after (f x)).absent
  have u := reverse_time (r:=n+1) (d:=n+2) (by omega) t
  have e1 : t (n+1)=f x := set_here _ _ _
  have e2 : put t (n+1) []=m := by
    dsimp only [t]
    rw [overwrite,restore (hs.after _).absent]
  rw [e1,j,List.append_nil,e2] at u
  have v := reverse_time (r:=n+2) (d:=n) (by omega) (put m (n+2) (f x).reverse)
  have d : put (put m (n+2) (f x).reverse) (n+2) []=m := by
    rw [overwrite,restore ((hs.after (g x)) _ (by omega))]
  have e : put m (n+2) (f x).reverse n=g x := by
    rw [set_other _ _ _ (by omega : n≠n+2)]
    exact set_here _ _ _
  rw [set_here,d,e,List.reverse_reverse] at v
  dsimp only [m] at v
  rw [overwrite] at v
  exact ((a.seq (b.seq (u.seq v))).mono (by dsimp only;rw [List.length_reverse];omega))

abbrev Quant (C : Context X) (f : X → Nat) (T : X → Nat) := Runs C (fun x => num (f x)) T
abbrev Flag (C : Context X) (f : X → Bool) (T : X → Nat) := Runs C (fun x => Effective.bit (f x)) T

theorem numeral (C : Context X) (a : Nat) :
    Quant C (fun _ => a) (fun _ => a+1) := by simpa only [Quant,num,List.length_replicate] using const C (num a)

theorem flag (C : Context X) (b : Bool) :
    Flag C (fun _ => b) (fun _ => 2) := const C [b]

theorem quant_wr {f g : X → Nat} (h : Quant C f T) (he : ∀ x,f x=g x) : Quant C g T :=
  h.eq (fun x => congrArg num (he x))

theorem incr (h : Quant C p T) : Quant C (fun x => p x+1) (fun x => T x+1) :=
  (h.cons true).eq (fun x => by simp [num,List.replicate_succ])

theorem decr (h : Quant C p T) : Quant C (fun x => p x-1) (fun x => T x+2) :=
  h.tail.eq (fun _x => List.tail_replicate)

theorem add (hp : Quant C p T) (hq : Quant C q U) :
    Quant C (fun x => p x+q x) (fun x => U x+T x+4*p x+4) :=
  ((hp.append hq).eq (fun _ => List.replicate_append_replicate)).mono
    (fun x => by simp [num])

theorem dest (h : Runs C f T) (n : Quant C p U) :
    Runs C (fun x => (f x).drop (p x))
      (fun x => T x+U x+(11*(f x).length+13)*p x+2) := by
  have c : ∀ (j : Nat), C.size≤j → ∀ b : Bool,
      Runs (C.extend (id : Word → Word) j) (fun a => a.2.tail) (fun a => 5*a.2.length+6) := by
    intro j _ _
    simpa [id] using (current C (id : Word → Word) j).tail
  have he (a : Word) (l : Word) :
      l.foldl (fun (r : Word) _ => r.tail) a=a.drop l.length := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      rw [List.foldl_cons,ih]
      cases a <;> simp
  have ck (x : X) (ys zs : Word) (b : Bool) (_e : num (p x)=ys++b::zs) :
      (5*((ys.foldl (fun (r : Word) _ => r.tail) (f x))).length+6)+
        2*((ys.foldl (fun (r : Word) _ => r.tail) (f x))).length+
        4*(ys.foldl (fun (r : Word) _ => r.tail) (f x)).tail.length+7≤11*(f x).length+13 := by
    rw [he]
    have a : ((f x).drop ys.length).length≤(f x).length := by simp
    have d : ((f x).drop ys.length).tail.length≤((f x).drop ys.length).length := by
      cases ((f x).drop ys.length) <;> simp
    omega
  have a := (fold_bounded (repr:=id) (init:=f) (step:=fun _ v _ => v.tail) n h
     (fun _ a => 5*a.2.length+6) (fun x => 11*(f x).length+13) c ck)
  simp only [num,List.length_replicate] at a
  apply a.eq
  intro x
  simp only [id,he,List.length_replicate]

theorem minus (a : Quant C p T) (b : Quant C q U) :
    Quant C (fun x => p x-q x) (fun x => T x+U x+(11*p x+13)*q x+2) := by
  have e := dest a b
  simp only [num,List.length_replicate] at e
  change Runs C (fun x => num (p x-q x)) _
  exact e.eq (fun x => by simp [num,List.drop_replicate])

theorem anyBit (h : Runs C f T) :
    Flag C (fun x => !(f x).isEmpty) (fun x => T x+(2*(f x).length+5)) := by
  apply ((h.choose (flag C false) (flag C true) (flag C true)).mono (fun x => by simp)).eq
  intro x
  cases e : f x with
  | nil => simp [Effective.choose,Effective.bit,e]
  | cons b t => cases b <;> simp [Effective.choose,Effective.bit,e]

theorem positive (h : Quant C p T) :
    Flag C (fun x => decide (0<p x)) (fun x => T x+(2*p x+5)) := by
  have a := anyBit h
  simp only [num,List.length_replicate] at a
  apply a.eq
  intro x
  cases e : p x <;> simp [Effective.bit,e]

theorem cond {p : X → Bool} (h : Flag C p T) (a : Runs C f U)
    {V : X → Nat} (b : Runs C g V) :
    Runs C (fun x => if p x then f x else g x) (fun x => T x+5+max (U x) (V x)) := by
  apply ((h.choose b b a).mono (fun x => by simp [Effective.bit];omega)).eq
  intro x
  cases p x <;> rfl

theorem strictLess (a : Quant C p T) (b : Quant C q U) :
    Flag C (fun x => decide (p x<q x)) (fun x => U x+T x+(11*q x+13)*p x+2+(2*(q x-p x)+5)) :=
  ((positive (minus b a)).eq (fun x => by apply congrArg Effective.bit;simp;omega))

end FixedOctal.Cost

