import XPacketWord

/-! A literal deterministic decider for precomposition by a block code.
The additive overhead is exactly 2·|w|+4 moves, even for the empty word.
Only the fixed finite alphabet and the fixed finite control grow. -/
set_option autoImplicit false
namespace FixedOctal.Packet
open StopOctal Steps Listed FixedOctal Bits Standard Tape

variable (A : Format) (D : Decider)

theorem run_exact (w : Word) (t : Nat)
    (c : Config D.machine.q D.machine.a)
    (h : Partial.run D.machine.control.spec (D.machine.input (encode A w)) t=some c) :
    ∃ s,iter (Single.step (cpu A D)) (Single.initial (cpu A D) w) (2*w.length+4+t) =
      some s ∧ Sim A D s c := by
  rw [partial_iter] at h
  obtain ⟨s,a,b⟩ := sim_iter (matchStart A D w) h
  exact ⟨s,by rw [iter_add,start,Option.bind_some];exact a,b⟩

theorem run_halt (w : Word) (t : Nat)
    (c : Config D.machine.q D.machine.a)
    (h : Partial.run D.machine.control.spec (D.machine.input (encode A w)) t=some c)
    (z : Partial.instruction D.machine.control.spec c=none) :
    ∃ v, Partial.run (wrapperMachine A D).machine.control.spec
        ((wrapperMachine A D).machine.input w) (2*w.length+4+t)=some v ∧
      Partial.instruction (wrapperMachine A D).machine.control.spec v=none ∧
      (wrapperMachine A D).label v.state=D.label c.state := by
  obtain ⟨s,r,g⟩ := run_exact A D w t c h
  refine ⟨Single.pack s,?_,?_,?_⟩
  · change Partial.run (Single.machine (cpu A D)).table.spec
      ((Single.compile (cpu A D)).input w) _ = _
    rw [Partial.table_equiv,partial_iter,Single.packed_init,Single.packed_iter,r];rfl
  · have k := Single.packed_step (cpu A D) s
    rw [sim_halt g z] at k
    have e : Partial.tick (Single.machine (cpu A D)) (Single.pack s)=none := k
    change Partial.instruction (Single.machine (cpu A D)).table.spec (Single.pack s)=none
    rw [Partial.table_equiv]
    unfold Partial.tick at e
    cases u : Partial.instruction (Single.machine (cpu A D)) (Single.pack s)
    · rfl
    · rw [u] at e;contradiction
  · obtain ⟨j,hj,_,_⟩ := g
    change label A D (Listed.decode (Listed.code s.pc)) = _
    rw [Listed.decode_code,hj]
    rfl

theorem precompose (w : Word) (d : Bool) (t : Nat)
    (h : Life D (encode A w) d t) :
    Life (wrapperMachine A D) w d (2*w.length+4+t) := by
  obtain ⟨i,hi,c,r,z,e⟩ := h
  obtain ⟨v,a,b,f⟩ := run_halt A D w i c r z
  exact ⟨_,Nat.add_le_add_left hi _,v,a,b,f.trans e⟩

theorem wrapper {c Z J : Nat} (hc : 0<c) (hj : 65*J<Block.Q c) :
    ∀ D : Standard.Decider, ∃ M : Standard.Decider, ∀ w d t,
      Standard.Life D (Block.encode c Z J w) d t → Standard.Life M w d (2*w.length+4+t) :=
  fun D => ⟨wrapperMachine (octal c Z J hc hj) D,precompose (octal c Z J hc hj) D⟩

end FixedOctal.Packet
