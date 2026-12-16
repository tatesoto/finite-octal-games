import XPolyFold

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective Assembler Timed Listed
open FixedOctal Bits

def rawPart (right : Bool) : Word → Word
  | false::rest => if right then rest else []
  | true::b::rest => if right then rawPart right rest else b::rawPart right rest
  | _ => []

theorem raw_length (b : Bool) : ∀ w : Word, (rawPart b w).length≤w.length
  | [] => by simp [rawPart]
  | false::w => by cases b <;> simp [rawPart]
  | [true] => by simp [rawPart]
  | true::a::w => by
    have h := raw_length b w
    cases b <;> simp [rawPart] <;> omega

theorem bits_rec2 (P : Word → Prop) (hnil : P [])
    (hfalse : ∀ ys, P (false::ys)) (htrue : P [true])
    (hcons : ∀ b ys, P ys → P (true::b::ys)) : ∀ w, P w
  | [] => hnil
  | false::ys => hfalse ys
  | [true] => htrue
  | true::b::ys => hcons b ys (bits_rec2 P hnil hfalse htrue hcons ys)

theorem split_raw_time {r d : Nat} (hr : r≠d) (right : Bool) (w : Word) (s : Memory) (hs : s r=w) :
    InTime (splitPair r d right) s
      (put (put s r []) d ((rawPart right w).reverse++s d)) (2*w.length+5) := by
  induction w using bits_rec2 generalizing s with
  | hnil =>
    exact (drain_done_time hs _ _).mono (by simp) |>.target
      (by simp [rawPart,restore hs,put_same])
  | hfalse ys =>
    have a := split_time hr right [] ys s hs
    exact a.mono (by simp;omega)
  | htrue =>
    have p : InTime (branch r skip (saveBit d right false) (saveBit d right true))
        (put s r []) (put s r []) 2 :=
      branch_done_time (set_here _ _ _) (skip_time _) _ _
    have q := drain_done_time (set_here s r [])
        (saveTail r d right) (branch r skip (saveBit d right false) (saveBit d right true))
    have e := (drain_more_time hs p q).mono (U:=2*(1:Nat)+5) (by omega)
    exact e.target (by simp only [rawPart,List.reverse_nil,List.nil_append]; exact (put_same (put s r []) d).symm.trans (congrArg (put (put s r []) d) (set_other s r [] (Ne.symm hr))))
  | hcons b xs ih =>
    let t := put s r xs
    have vr : put (put s r (b::xs)) r xs=t := overwrite _ _ _ _
    cases right with
    | true =>
      have hb : InTime (branch r skip (saveBit d true false) (saveBit d true true))
          (put s r (b::xs)) t 2 := by
        have e (b : Bool) : (if b then saveBit d true true else saveBit d true false)=skip := by cases b <;> rfl
        exact branch_bit_time (Z:=saveBit d true false) (O:=saveBit d true true)
          (set_here s r (b::xs)) (by rw [e,vr];exact skip_time _) skip
      apply (InTime.mono (drain_more_time hs hb (ih t (set_here _ _ _))) (by simp;omega)).target
      simp [t,Ne.symm hr,rawPart]
    | false =>
      have hb : InTime (branch r skip (saveBit d false false) (saveBit d false true))
          (put s r (b::xs)) (put t d (b::s d)) 2 := by
        have h := bit_time d b t
        rw [show t d=s d from set_other _ _ _ (Ne.symm hr)] at h
        have e (b : Bool) : (if b then saveBit d false true else saveBit d false false)=Assembler.push d b := by
          cases b <;> rfl
        exact branch_bit_time (Z:=saveBit d false false) (O:=saveBit d false true)
          (set_here s r (b::xs)) (by rw [e,vr];exact h) skip
      apply (InTime.mono (drain_more_time hs hb (ih _ (by simp [t,hr]))) (by simp;omega)).target
      rw [commute t (b::s d) [] (Ne.symm hr)]
      simp [t,rawPart]

variable {X : Type} {C : Context X} {s : X → Nat} {u : X → Word} {T : X → Nat}

theorem Runs.raw (h : Runs C u T) (right : Bool) :
    Runs C (fun x => rawPart right (u x)) (fun x => T x+4*(u x).length+7) := by
  have hr : Runs C (fun x => (rawPart right (u x)).reverse) (fun x => T x+(2*(u x).length+5)) := by
    intro n hn
    obtain ⟨B,hB⟩ := h (n+1) (by omega)
    refine ⟨Assembler.seq B (splitPair (n+1) n right),fun x s hx hs => ?_⟩
    apply ((hB x s hx (hs.above (by omega))).seq
      (split_raw_time (by omega : n+1≠n) right (u x) _ (set_here _ _ _))).target
    rw [overwrite,restore (hs _ (by omega : n≤n+1))]
    simp [hs.absent]
  apply (hr.reverse.eq (fun x => List.reverse_reverse _)).mono
  intro x
  have := raw_length right (u x)
  simp only [List.length_reverse]
  omega

theorem Poly.raw (h : Poly C s u) (b : Bool) : Poly C s (fun x => rawPart b (u x)) := by
  rcases h with ⟨g,T,h,hT⟩
  exact ⟨g.bound (fun x => raw_length b (u x)),_,h.raw b,(hT.add (g.mulC 4)).addC 7⟩

theorem raw_pair (right : Bool) (x y : Word) :
    rawPart right (Effective.pair x y)=if right then y else x := by
  induction x with
  | nil => simp [Effective.pair_nil,rawPart]
  | cons b xs ih => cases right <;> simp [Effective.pair_cons,rawPart] at * <;> simp [ih]

def onesPrefix : Word → Nat
  | true::xs => 1+onesPrefix xs
  | _ => 0

theorem prefix_length : ∀ x : Word, onesPrefix x≤x.length
  | [] => by simp [onesPrefix]
  | false::xs => by simp [onesPrefix]
  | true::xs => by have := prefix_length xs; simp [onesPrefix];omega

def takeNum (r d : Nat) := drain r (clear r) (Assembler.push d true)

theorem takeNum_time {r d : Nat} (hr : r≠d) (w : Word) (s : Memory) (h : s r=w) :
    InTime (takeNum r d) s (put (put s r []) d (Effective.num (onesPrefix w)++s d)) (2*w.length+4) := by
  induction w generalizing s with
  | nil =>
    exact (drain_done_time h _ _).mono (by simp) |>.target
      (by simp [onesPrefix,Effective.num,restore h,put_same])
  | cons b xs ih =>
    cases b with
    | false =>
      have e := clear_time r (put s r xs)
      rw [set_here,overwrite] at e
      have j := drain_done_time (set_here s r []) (clear r) (Assembler.push d true)
      exact (drain_more_time h e j).mono (by simp;omega) |>.target
        (by simp only [onesPrefix,Effective.num,List.replicate_zero,List.nil_append];rw [←set_other s r [] (Ne.symm hr)]; exact (put_same _ _).symm)
    | true =>
      let t := put (put s r xs) d (true::s d)
      have e := bit_time d true (put s r xs)
      rw [set_other _ _ _ (Ne.symm hr)] at e
      apply (InTime.mono (drain_more_time h e (ih t (by simp [t,hr]))) (by simp;omega)).target
      unfold t
      rw [commute (put s r xs) (true::s d) [] (Ne.symm hr),overwrite]
      simp only [set_here,overwrite,onesPrefix,Effective.num]
      rw [Nat.one_add,List.replicate_succ',List.append_assoc]
      rfl

theorem Runs.onesPrefix (h : Runs C u T) : Quant C (fun x => onesPrefix (u x)) (fun x => T x+(2*(u x).length+4)) := by
  intro n hn
  obtain ⟨B,hB⟩ := h (n+1) (by omega)
  refine ⟨Assembler.seq B (takeNum (n+1) n),fun x s hx hs => ?_⟩
  apply ((hB x s hx (hs.above (by omega))).seq
    (takeNum_time (by omega : n+1≠n) (u x) _ (set_here _ _ _))).target
  rw [overwrite,restore (hs _ (by omega : n≤n+1))]
  simp [hs.absent]

theorem Poly.onesPrefix (h : Poly C s u) : PolyN C s (fun x => onesPrefix (u x)) := by
  rcases h with ⟨g,T,h,hT⟩
  exact Poly.num h.onesPrefix (g.bound (fun x => prefix_length (u x))) (hT.add ((g.mulC 2).addC 4))

end FixedOctal.Cost

