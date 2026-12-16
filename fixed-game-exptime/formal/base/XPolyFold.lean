import XPoly
import XRelocate

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective List Assembler Timed
open FixedOctal Bits

variable {X A : Type} {C : Context X} {s : X → Nat}

theorem Growth.pow {f : X → Nat} (h : Growth s f) (k : Nat) :
    Growth s (fun x => f x^k) := by
  induction k with
  | zero => simpa only [Nat.pow_zero] using Growth.const s 1
  | succ k ih => simpa only [Nat.pow_succ] using ih.mul h

theorem Growth.comp {Y : Type} {p q : Y → Nat} (h : Growth p q) (f : X → Y)
    (g : Growth s (fun x => p (f x))) : Growth s (fun x => q (f x)) := by
  obtain ⟨a,d,h⟩ := h
  exact (((g.addC 1).pow d).mulC a).bound fun x => h (f x)

def wt (s : X → Nat) (repr : A → Word) (p : X×A) := s p.1+(repr p.2).length

theorem scale_in (s : X → Nat) (repr : A → Word) :
    ∀ p : X×A, s p.1≤wt s repr p := fun _ => Nat.le_add_right _ _

theorem Poly.fold {f : X → Word} {init : X → A} {repr : A → Word} {step : X → A → Bool → A}
    (localC : Local C)
    (h : Poly C s f) (z : Poly C s (fun x => repr (init x)))
    (body : ∀ b, Poly (C.extend repr C.size) (wt s repr) (fun p => repr (step p.1 p.2 b)))
    (L : X → Nat) (hl : Growth s L)
    (hi : ∀ x a v, f x=a++v → (repr (a.foldl (step x) (init x))).length≤L x) :
    Poly C s (fun x => repr ((f x).foldl (step x) (init x))) := by
  obtain ⟨g,U,h,hU⟩ := h
  obtain ⟨_,V,z,hV⟩ := z
  obtain ⟨_,T0,h0,g0⟩ := body false
  obtain ⟨_,T1,h1,g1⟩ := body true
  let cost : Bool → X×A → Nat := fun b => if b then T1 else T0
  have hbody (n : Nat) (hn : C.size≤n) (b : Bool) : Runs (C.extend repr n)
      (fun p => repr (step p.1 p.2 b)) (cost b) := by
    cases b
    · exact uniform localC repr h0 n hn
    · exact uniform localC repr h1 n hn
  obtain ⟨A,d,hg⟩ := g0.max g1
  let budget : X → Nat := fun x => A*(s x+L x+1)^d+6*L x+7
  have ck (x : X) (a v : Word) (b : Bool) (e : f x=a++b::v) :
      cost b (x,a.foldl (step x) (init x))
      +2*(repr (a.foldl (step x) (init x))).length
      +4*(repr (step x (a.foldl (step x) (init x)) b)).length+7 ≤ budget x := by
    have p := hi x a (b::v) e
    have q := hi x (a++[b]) v (by simpa [List.append_assoc] using e)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at q
    have a0 := hg (x,a.foldl (step x) (init x))
    have a1 : cost b (x,a.foldl (step x) (init x)) ≤
      max (T0 (x,a.foldl (step x) (init x))) (T1 (x,a.foldl (step x) (init x))) := by
        cases b
        · exact Nat.le_max_left _ _
        · exact Nat.le_max_right _ _
    have av : (wt s repr (x,a.foldl (step x) (init x))+1)^d≤(s x+L x+1)^d :=
      Nat.pow_le_pow_left (by dsimp only [wt];omega) _
    have a2 := Nat.le_trans (Nat.le_trans a1 a0) (Nat.mul_le_mul_left A av)
    dsimp only [budget];omega
  have new := fold_bounded h z cost budget hbody ck
  have growB : Growth s budget :=
    ((((((Growth.base s).add hl).addC 1).pow d).mulC A).add (hl.mulC 6)).addC 7
  exact ⟨hl.bound (fun x => hi x (f x) [] (List.append_nil _).symm),
    _,new,((hV.add hU).add (growB.mul g)).addC 2⟩

theorem fold_const_ign {A : Type} (f : A → A) (a : A) (w : Word) :
    w.foldl (fun v _ => f v) a=Effective.recur a (fun _ => f) w.length := by
  have p (a : A) (n : Nat) : Effective.recur (f a) (fun _ => f) n=
      f (Effective.recur a (fun _ => f) n) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Effective.recur,Effective.recur,ih]
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons,ih,List.length_cons,Effective.recur,p]

theorem Poly.iterate {init : X → A} {repr : A → Word} {step : X → A → A} {p : X → Nat}
    (hC : Local C) (h : PolyN C s p) (z : Poly C s (fun x => repr (init x)))
    (body : Poly (C.extend repr C.size) (wt s repr) (fun u => repr (step u.1 u.2)))
    (L : X → Nat) (hl : Growth s L)
    (good : ∀ x i, i≤p x → (repr (Effective.recur (init x) (fun _ => step x) i)).length≤L x) :
    Poly C s (fun x => repr (Effective.recur (init x) (fun _ => step x) (p x))) := by
  apply (Poly.fold (step:=fun x v _ => step x v) hC h z (fun _ => body) L hl ?_).eq
  · intro x
    rw [fold_const_ign,Effective.num,List.length_replicate]
  · intro x a v e
    rw [fold_const_ign]
    apply good
    have he := congrArg List.length e
    simp only [Effective.num,List.length_replicate,List.length_append] at he
    omega

theorem Poly.iterate_spec {repr : A → Word} {step : X → A → A} {p : X → Nat}
    (hC : Local C) (h : PolyN C s p) (v : X → Nat → A)
    (z : Poly C s (fun x => repr (v x 0)))
    (body : Poly (C.extend repr C.size) (wt s repr) (fun u => repr (step u.1 u.2)))
    (L : X → Nat) (hl : Growth s L) (eq : ∀ x i, v x (i+1)=step x (v x i))
    (good : ∀ x i, i≤p x → (repr (v x i)).length≤L x) :
    Poly C s (fun x => repr (v x (p x))) := by
  have a (x : X) (i : Nat) : Effective.recur (v x 0) (fun _ => step x) i=v x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Effective.recur,ih,eq]
  exact (Poly.iterate hC h z body L hl (by simpa only [a] using good)).eq
     (fun x => congrArg repr (a x (p x)))

end FixedOctal.Cost

