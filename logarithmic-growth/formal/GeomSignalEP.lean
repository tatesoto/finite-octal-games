import GeomGap

namespace StopOctal.One17.Geo
variable {A B : Type} [DecidableEq A] [DecidableEq B] {c : Space A B}
  {P : Net c} {v : Nat}

theorem multiple_shift {g : Nat → Nat} {t p : Nat} (h : PeriodFrom g t p)
    (k j : Nat) (hk : t≤k) : g k=g (k+p*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (h _ (by omega))

namespace Net.Run
variable {r : P.Run v}

omit [DecidableEq A] [DecidableEq B] in
theorem through_signal {L W : Nat → Prop} {G : Rules} (h : Selects G L W)
    (he : EventuallyPeriodic (game G)) : EventuallyPeriodic L := by
  obtain ⟨t,p,hp,ht⟩ := he
  refine ⟨t+1,p,hp,fun k hk => propext ?_⟩
  have hs := multiple_shift ht (R+(k-1)*C+13*D) C (by unfold R C D;omega)
  have hq : R+(k-1)*C+13*D+p*C=R+(k+p-1)*C+13*D := by unfold C;omega
  rw [hq] at hs
  rw [←h.signal k (by omega),←h.signal (k+p) (by omega),hs]

theorem projected (r : P.Run v) (x : Lane A B) (h : EventuallyPeriodic r.L) :
    EventuallyPeriodic (r.val x) := by
  obtain ⟨t,p,hp,ht⟩ := h
  refine ⟨t+1,p,hp,fun i hi => propext ?_⟩
  have ha := c.at_pos x (by omega : 1≤i)
  have hb := ha.later p
  have he := repeat_prop ht _ c.M (ha.late hi)
  rw [←r.logical ha,←r.logical hb,he]

theorem detect (r : P.Run v) (hv : 32≤v) (x : Lane A B)
    (hx : ¬EventuallyPeriodic (r.val x)) : ¬EventuallyPeriodic (game (P.G v)) :=
  fun he => hx (r.projected x (through_signal (r.selects hv) he))

end Net.Run
end StopOctal.One17.Geo
