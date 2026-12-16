import XCounter

set_option autoImplicit false
namespace FixedOctal.OneHead
open StopOctal Steps Listed FixedOctal Bits

variable {H : Nat} {B : Stream.Block H} {m : Mem H} {w : Word}

def linear (w : Word) := 2 * logWidth w + 4

/-- Each rightward input step consumes one unit of the selected
address. No second counter is needed. -/
theorem seek (h : Fin H) (q : Option B.Q) (hm : Parked m)
    (p : Nat) (r : Word) (hr : Normal r) (hp : p+number r ≤ w.length+1) :
    Run B w (loc m h q .seek p [] r) (loc m h q .arrive (p+number r) [] [])
      (number r * linear w + 1) := by
  generalize e : number r = n
  induction n generalizing p r with
  | zero =>
    obtain rfl := number_zero hr e
    simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] using
      (work_step (B:=B) (w:=w) (h:=h) (q:=q) (s:=.seek) (s':=.arrive)
        (p:=p) (l:=[]) (r:=[]) (l':=[]) (r':=[]) (e:=.idle) hm (by simp) rfl rfl rfl)
  | succ n ih =>
    have ne : r≠[] := by intro x; rw [x,number] at e; omega
    have le : r.length ≤ logWidth w := fits hr (by omega)
    obtain ⟨t,ht,et,hD⟩ := decrement (w:=w) h q p hm [] r hr ne (by simpa using le)
    have go : Run B w (loc m h q .seek p [] r) (loc m h q .dec p [] r) 1 :=
      work_step (e:=.idle) hm (by simp) rfl (by cases r <;> first | contradiction | rfl) rfl
    have home : Run B w (loc m h q .homeD p [] t) (loc m h q .ahead p [] t) 1 :=
      work_step (e:=.idle) hm (by simp) rfl rfl rfl
    have move : Run B w (loc m h q .ahead p [] t) (loc m h q .seek (p+1) [] t) 1 := by
      apply Path.one (local_safe hm (by simp))
      change some (call .seek h q,slot m h (min (p+1) (w.length+1)) [] t) = _
      rw [Nat.min_eq_left (by omega)]
      rfl
    have rest := ih (p+1) t ht (by omega) (by omega)
    rw [show p+1+n = p+(n+1) by omega] at rest
    apply ((((go.trans hD).trans home).trans move).trans rest).mono
    rw [Nat.succ_mul n (linear w)]
    unfold linear
    omega

/-- On the way back each input step to the left adds one unit to
the address. The returned counter is therefore the actual head
position *after* a read or move, including clamped endmarker moves. -/
theorem restore (h : Fin H) (q : Option B.Q) (hm : Parked m)
    (p : Nat) (r : Word) (hr : Normal r) (hp : number r+p ≤ w.length+1) :
    ∃ t : Word, Normal t ∧ number t = number r+p ∧
     Run B w (loc m h q .ret p [] r) (.inl q,slot m h 0 [] t)
       (p * linear w + 1) := by
  induction p generalizing r with
  | zero =>
    refine ⟨r,hr,rfl,?_⟩
    rw [Nat.zero_mul,Nat.zero_add]
    apply Path.one (local_safe hm (by simp))
    rfl
  | succ p ih =>
    have le : r.length ≤ logWidth w := fits hr (by omega)
    obtain ⟨t,ht,et,hU⟩ := increment (w:=w) h q p hm [] r hr (by simpa using le)
    have go : Run B w (loc m h q .ret (p+1) [] r) (loc m h q .back (p+1) [] r) 1 := by
      apply Path.one (local_safe hm (by simp))
      change some ((match Stream.sym w (p+1) with
             | .left => Sum.inl q
             | _ => call .back h q),slot m h (p+1) [] r) = _
      rw [Stream.sym_next]
      cases (w.drop p).head? <;> rfl
    have move : Run B w (loc m h q .back (p+1) [] r) (loc m h q .inc p [] r) 1 :=
      Path.one (local_safe hm (by simp)) rfl
    have home : Run B w (loc m h q .homeU p [] t) (loc m h q .ret p [] t) 1 :=
      work_step (e:=.idle) hm (by simp) rfl rfl rfl
    obtain ⟨u,hu,eu,rest⟩ := ih t ht (by omega)
    refine ⟨u,hu,by omega,?_⟩
    apply ((((go.trans move).trans hU).trans home).trans rest).mono
    rw [Nat.succ_mul p (linear w)]
    unfold linear
    omega

end FixedOctal.OneHead
