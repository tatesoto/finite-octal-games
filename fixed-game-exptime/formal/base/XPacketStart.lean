import XPacketSim

/-! Two endmarker-free initialization sweeps; the main payload is
present in the initial alphabet, so it never needs to be copied. -/
set_option autoImplicit false
namespace FixedOctal.Packet
open StopOctal Steps Listed FixedOctal Bits Standard Tape

variable (A : Format) (D : Decider) (w : Word)

def tape := (Single.initial (cpu A D) w).tape

def extra :=
  put (put (tape A D w) (w.length:Int) (raw A D (A.data false)))
    ((w.length:Int)+1) (raw A D A.trail)

def prepared : Conf A D :=
  ⟨.inr (D.machine.control.start,first A),-1,put (extra A D w) (-1) (front A D)⟩

def scanning (i : Nat) : Conf A D := ⟨.inl .scan,i,tape A D w⟩
def back (i : Int) : Conf A D := ⟨.inl .back,i,extra A D w⟩

theorem symbol (i : Nat) (h : i<w.length) :
    tape A D w (i:Int) = raw A D (A.data w[i]) := by
  simp [tape,Single.initial,cpu,h]

theorem gap (i : Int) (h : i<0 ∨ (w.length:Int)≤i) :
    tape A D w i = blank A D := by
  by_cases x : 0≤i
  · have y : w.length≤i.toNat := by omega
    simp [tape,Single.initial,cpu,x,List.getElem?_eq_none y]
  · simp [tape,Single.initial,cpu,x]

theorem advance_scan (n : Nat) (h : n≤w.length) :
    iter (Single.step (cpu A D)) (Single.initial (cpu A D) w) n =
      some (scanning A D w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih (by omega),Option.bind_some]
    have mark : (tape A D w (n:Int)).1=true := by rw [symbol A D w n h];rfl
    change Option.map (Single.act (scanning A D w n))
      (if (tape A D w (n:Int)).1 then some (.inl .scan,tape A D w n,.right)
       else some (.inl .last,raw A D (A.data false),.right)) = _
    rw [ite_eq_left mark,Option.map_some]
    simp [Single.act,scanning,put_same,delta]

theorem tails :
    iter (Single.step (cpu A D)) (Single.initial (cpu A D) w) (w.length+2) =
      some (back A D w w.length) := by
  let t := put (tape A D w) (w.length:Int) (raw A D (A.data false))
  let last : Conf A D := ⟨.inl .last,(w.length:Int)+1,t⟩
  have one : Single.step (cpu A D) (scanning A D w w.length) = some last := by
    simp [Single.step,cpu,scanning,gap A D w w.length (.inr (by omega)),
      blank,Single.act,last,t,delta]
  rw [iter,iter,advance_scan _ _ _ _ (by omega),Option.bind_some,one,Option.bind_some]
  simp [Single.step,cpu,Single.act,back,last,t,extra,delta];omega

theorem tag (i : Nat) (h : i≤w.length) : (extra A D w i).1=true := by
  have k : (i:Int)≠(w.length:Int)+1 := by omega
  by_cases y : i=w.length
  · subst i
    simp [extra,put,k,raw]
  · simp [extra,put,k,show (i:Int)≠(w.length:Int) by omega,symbol A D w i (by omega),raw]

theorem backstep (i : Nat) (h : i≤w.length) :
    Single.step (cpu A D) (back A D w i) = some (back A D w ((i:Int)-1)) := by
  change Option.map (Single.act (back A D w i))
    (if (extra A D w i).1 then some (.inl .back,extra A D w i,.left)
      else some (.inr (D.machine.control.start,first A),front A D,.stay)) = _
  rw [ite_eq_left (tag A D w i h),Option.map_some]
  simp [Single.act,back,put_same,delta,Int.sub_eq_add_neg]

theorem return_left (i : Nat) (h : i≤w.length) :
    iter (Single.step (cpu A D)) (back A D w i) (i+1) = some (back A D w (-1)) := by
  induction i with
  | zero => simpa [iter] using backstep A D w 0 h
  | succ i ih =>
    rw [show i+1+1=1+(i+1) by omega,iter_add]
    change (Single.step (cpu A D) (back A D w (i+1:Nat))).bind _ = _
    rw [backstep A D w _ h,show ((i+1:Nat):Int)-1=i by omega,Option.bind_some]
    exact ih (by omega)

theorem start :
    iter (Single.step (cpu A D)) (Single.initial (cpu A D) w) (2*w.length+4) =
      some (prepared A D w) := by
  have e : (extra A D w (-1)).1=false := by
    simp [extra,put,show (-1:Int)≠(w.length:Int)+1 by omega,
      show (-1:Int)≠(w.length:Int) by omega,gap A D w (-1) (.inl (by decide)),blank]
  rw [show 2*w.length+4=(w.length+2)+(w.length+1)+1 by omega,
    iter,iter_add,tails,Option.bind_some,return_left _ _ _ _ (by omega),Option.bind_some]
  change Option.map (Single.act (back A D w (-1)))
    (if (extra A D w (-1)).1 then some (.inl .back,extra A D w (-1),.left)
      else some (.inr (D.machine.control.start,first A),front A D,.stay)) = _
  rw [e]
  rfl

end FixedOctal.Packet
