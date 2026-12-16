import XCode

set_option autoImplicit false
namespace FixedOctal.OneHead
open StopOctal Steps Listed FixedOctal Bits

variable {H : Nat} {B : Stream.Block H} {m : Mem H} {w : Word}
         {h : Fin H} {q : Option B.Q} {p : Nat}

/-- A carry changes only the low bits through the first zero or blank.
The work head returns to the entry position, including recursive calls
that started in the interior of the tape. -/
theorem increment (h : Fin H) (q : Option B.Q) (p : Nat)
    (hm : Parked m) (l r : Word) (hr : Normal r)
    (hl : l.length + r.length ≤ logWidth w) :
    ∃ t : Word, Normal t ∧ number t = number r + 1 ∧
      Run B w (loc m h q .inc p l r) (loc m h q .homeU p l t) (2*r.length+1) := by
  induction r generalizing l with
  | nil =>
    exact ⟨[true],trivial,rfl,work_step (e:=.replace (some true)) hm
        (by simpa using hl) rfl rfl (write_blank l true)⟩
  | cons x r ih =>
    simp only [List.length_cons] at hl
    cases x with
    | false =>
      refine ⟨true::r,hr.2,rfl,Path.mono (T:=1) ?_ (by omega)⟩
      exact work_step (e:=.replace (some true)) hm (by omega) rfl rfl
        (replace_bit l r false true)
    | true =>
      obtain ⟨t,ht,et,hk⟩ := ih (false::l) hr (by simp; omega)
      have hn : t≠[] := by intro a; rw [a,number] at et; omega
      refine ⟨false::t,⟨hn,ht⟩,by rw [number,number,et]; omega,?_⟩
      have go : Run B w (loc m h q .inc p l (true::r))
          (loc m h q .inc p (false::l) r) 1 :=
        work_step (e:=.right false) hm (by omega) rfl rfl (shift_right l r true false)
      have back : Run B w (loc m h q .homeU p (false::l) t)
          (loc m h q .homeU p l (false::t)) 1 :=
        work_step (e:=.left) hm (by simp; omega) rfl rfl (shift_left l t false)
      exact ((go.trans hk).trans back).mono (by simp; omega)

/-- Borrow through trailing zero bits. Inspect one more cell after
flipping the first one, deleting the new leading zero exactly when
this extra cell is blank. -/
theorem decrement (h : Fin H) (q : Option B.Q) (p : Nat)
    (hm : Parked m) (l r : Word) (hr : Normal r) (hn : r ≠ [])
    (hl : l.length + r.length ≤ logWidth w) :
    ∃ t : Word, Normal t ∧ number r = number t + 1 ∧
      Run B w (loc m h q .dec p l r) (loc m h q .homeD p l t) (2*r.length+1) := by
  induction r generalizing l with
  | nil => contradiction
  | cons x r ih =>
    simp only [List.length_cons] at hl
    cases x with
    | false =>
      obtain ⟨t,ht,et,hk⟩ := ih (true::l) hr.2 hr.1 (by simp; omega)
      refine ⟨true::t,ht,by rw [number,number,et]; omega,?_⟩
      have go : Run B w (loc m h q .dec p l (false::r))
          (loc m h q .dec p (true::l) r) 1 :=
        work_step (e:=.right true) hm (by omega) rfl rfl (shift_right l r false true)
      have back : Run B w (loc m h q .homeD p (true::l) t)
          (loc m h q .homeD p l (true::t)) 1 :=
        work_step (e:=.left) hm (by simp; omega) rfl rfl (shift_left l t true)
      exact ((go.trans hk).trans back).mono (by simp; omega)
    | true =>
      have go : Run B w (loc m h q .dec p l (true::r))
          (loc m h q .test p (false::l) r) 1 :=
        work_step (e:=.right false) hm (by omega) rfl rfl (shift_right l r true false)
      cases r with
      | nil =>
        have back : Run B w (loc m h q .test p (false::l) [])
            (loc m h q .erase p l [false]) 1 :=
          work_step (e:=.left) hm (by simp; omega) rfl rfl (shift_left l [] false)
        have trim : Run B w (loc m h q .erase p l [false])
            (loc m h q .homeD p l []) 1 :=
          work_step (e:=.replace none) hm (by omega) rfl rfl (erase_last l false)
        exact ⟨[],trivial,rfl,(go.trans back).trans trim⟩
      | cons b r =>
        have back : Run B w (loc m h q .test p (false::l) (b::r))
            (loc m h q .homeD p l (false::b::r)) 1 :=
          work_step (e:=.left) hm (by simp; omega) rfl rfl (shift_left l (b::r) false)
        exact ⟨false::b::r,⟨by simp,hr⟩,rfl,(go.trans back).mono (by simp; omega)⟩

end FixedOctal.OneHead
