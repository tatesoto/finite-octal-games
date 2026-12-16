import XPacketStart

/-! Exact agreement of every simulated initial tape site, including
negative addresses, padding and both trailer packets. -/
set_option autoImplicit false
namespace FixedOctal.Packet
open StopOctal Steps Listed FixedOctal Bits Standard Tape

variable (A : Format) (D : Decider)

theorem sym_start {x y : Word} {p : Int} (h : p<(x.length:Int)) :
    sym D (x++y) p = sym D x p := by
  unfold sym
  by_cases a : 0≤p
  · rw [ite_eq_left a,ite_eq_left a]
    rw [Binary.Program.input,List.map_append,List.getElem?_append_left
      (by rw [List.length_map];omega)]
    rfl
  · rw [ite_eq_right a,ite_eq_right a]

theorem sym_end (x y : Word) (n : Nat) :
    sym D (x++y) (↑(x.length+n:Nat)) = sym D y n := by
  simp only [sym,Int.natCast_nonneg,ite_true,Int.toNat_natCast,Binary.Program.input,List.map_append]
  rw [List.getElem?_append_right (by rw [List.length_map];omega),List.length_map,
    Nat.add_sub_cancel_left]

theorem sym_init (x : Word) (p : Int) :
    sym D x p =
      (Partial.initial D.machine.control.spec (D.machine.input x)).tape p := by
  unfold sym Partial.initial Partial.loaded
  simp only [Binary.input_length]
  by_cases g : 0≤p
  · by_cases h : p<(x.length:Int)
    · simp [h,g];rfl
    · have z : (D.machine.input x).length≤p.toNat := by rw [Binary.input_length];omega
      simp [h,g,List.getElem?_eq_none z];rfl
  · simp [g];rfl

def rest (w : Word) := w.flatMap A.data ++ A.data false ++ A.trail

theorem chunk {w : Word} (i : Nat) (j : Fin A.K) :
    sym D (rest A w) (↑(A.K*i+j.val:Nat)) =
      if i=w.length then sym D (A.data false) j.val
      else if i=w.length+1 then sym D A.trail j.val
      else ((w[i]?.map (fun b => raw A D (A.data b))).getD (blank A D)).2 j := by
  induction w generalizing i with
  | nil =>
    simp only [rest,List.flatMap_nil,List.nil_append,List.length_nil,List.getElem?_nil,
      Option.map_none,Option.getD_none]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,ite_true]
      exact sym_start D (by rw [A.exactData];omega)
    | succ i =>
      have e := sym_end D (A.data false) A.trail (A.K*i+j.val)
      rw [A.exactData,show A.K+(A.K*i+j.val)=A.K*(i+1)+j.val by rw [Nat.mul_succ];omega] at e
      rw [e]
      cases i with
      | zero => simp
      | succ i =>
        have hd : (D.machine.input A.trail).length ≤ A.K*(i+1)+j.val := by
          rw [Binary.input_length,A.exactTrail,Nat.mul_succ];omega
        simp only [sym,Int.natCast_nonneg,ite_true,Int.toNat_natCast,List.getElem?_eq_none hd]
        simp [blank]
  | cons b w ih =>
    have form : rest A (b::w) = A.data b ++ rest A w := by
      simp [rest,List.append_assoc]
    rw [form]
    cases i with
    | zero =>
      simp only [List.length_cons,Nat.zero_ne_add_one,ite_false,List.getElem?_cons_zero,
        Option.map_some,Option.getD_some,Nat.mul_zero,Nat.zero_add]
      exact sym_start D (by rw [A.exactData];omega)
    | succ i =>
      have e := sym_end D (A.data b) (rest A w) (A.K*i+j.val)
      rw [A.exactData,show A.K+(A.K*i+j.val)=A.K*(i+1)+j.val by rw [Nat.mul_succ];omega] at e
      rw [e,ih]
      simp

theorem slot_nat (m : Nat) (j : Fin A.K) :
    slot A m j = ↑(A.front.length+(A.K*m+j.val):Nat) := by
  simp [slot,Int.mul_comm (m:Int)]
  omega

theorem matchRight (w : Word) (m : Nat) (j : Fin A.K) :
    ((prepared A D w).tape m).2 j = sym D (encode A w) (slot A m j) := by
  rw [slot_nat,show encode A w=A.front++rest A w by simp [encode,rest,List.append_assoc],
    sym_end,chunk]
  change (put (extra A D w) (-1) (front A D) (m:Int)).2 j=_
  simp only [put,ite_eq_right (show (m:Int)≠ -1 by omega)]
  by_cases e : m=w.length
  · subst m
    simp [extra,put,show (w.length:Int)≠(w.length:Int)+1 by omega,raw]
  · by_cases h : m=w.length+1
    · subst m
      simp [extra,put,raw]
    · have a : (m:Int) ≠ (w.length:Int) := by omega
      have b : (m:Int) ≠ (w.length:Int)+1 := by omega
      simp only [extra,put,ite_eq_right a,ite_eq_right b,ite_eq_right e,ite_eq_right h]
      simp [tape,Single.initial,cpu]

theorem matchLeft (w : Word) (p : Int) (h : p<0) (j : Fin A.K) :
    ((prepared A D w).tape p).2 j = sym D (encode A w) (slot A p j) := by
  change (put (extra A D w) (-1) (front A D) p).2 j=_
  by_cases e : p= -1
  · subst p
    have a : slot A (-1) j < (A.front.length:Int) := by simp [slot];omega
    rw [show encode A w=A.front++rest A w by simp [encode,rest,List.append_assoc],
      sym_start _ a]
    simp [put,front]
  · have a := before A (show p< -1 by omega) j (first A)
    rw [origin] at a
    have k : p≠(w.length:Int) := by omega
    have y : p≠(w.length:Int)+1 := by omega
    simp [put,extra,e,k,y,gap _ _ _ p (.inl h),blank,sym,show ¬0≤slot A p j by omega]

theorem matchStart (w : Word) : Sim A D (prepared A D w)
    (Partial.initial D.machine.control.spec (D.machine.input (encode A w))) := by
  refine ⟨first A,rfl,origin A,fun p i => ?_⟩
  rw [←sym_init]
  by_cases h : p<0
  · exact matchLeft A D w p h i
  · exact (show (p.toNat:Int)=p by omega) ▸ matchRight A D w p.toNat i

end FixedOctal.Packet
