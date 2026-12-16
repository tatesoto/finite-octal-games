import MovingFrameNet
import MovingGridTime

/-! Express a finite vector in the coordinate convention used by the
game interface, padding unused coordinates by False. -/
namespace Moving.Assembly
open StopOctal Moving.Early Moving.Frame Moving.Frame.Network

def coord : List Prop → Nat → Prop
  | [], _ => False
  | x::_, 0 => x
  | _::xs, i+1 => coord xs i

def display (u : List Sig) (n : Nat) := coord (word u n)

theorem same (u : List Sig) (m n : Nat) :
    display u m=display u n ↔ word u m=word u n := by
  refine ⟨?_,congrArg coord⟩
  induction u with
  | nil => exact fun _ => rfl
  | cons X us ih =>
    intro h
    have hx : X m=X n := congrFun h 0
    have hh : display us m=display us n := funext fun i => congrFun h (i+1)
    change X m::word us m=X n::word us n
    rw [hx,ih hh]

theorem periods (u : List Sig) (p : Nat) :
    Per (display u) p ↔ Per (word u) p := by
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  apply forall_congr'
  intro n
  exact imp_congr_right fun _ => same u n (n+p)

theorem power : ¬EP (fun n => ∃ r : Nat, 51*16^r=n) := by
  have eq : (fun n => ∃ r : Nat, 51*16^r=n)=Tail 0
      (fun n => ∃ r : Nat, Grid.atStep 1 1 (16^r)=n) := by
    funext n
    apply propext
    refine Iff.trans ?_ (and_iff_right (Nat.zero_le n)).symm
    apply exists_congr
    intro r
    have := Nat.pow_pos (n:=r) (by decide : 0<(16:Nat))
    unfold Grid.atStep
    omega
  rw [eq]
  exact Grid.no_stop (by decide : 0<1) 1 0

variable {ι : Type} {A L b s β : Nat} {X : ι → Sig} {u : List Sig}

theorem verdict (h : Fits s β A L b) (hc : Contains A L b X u) {stop : Prop}
    (ends : stop → ∀ i, Per (X i) (256*L+1))
    (runs : ¬stop → ∃ i, X i=fun n => ∃ r : Nat, 51*16^r=n) :
    (EP (display u) ↔ stop) ∧ (stop → Least (display u) (256*L*(256*L+1))) := by
  have if_halt (e : stop) : Least (display u) (256*L*(256*L+1)) := by
    obtain ⟨hp,hl⟩ := exact_least h hc (ends e)
    exact ⟨(periods _ _).mpr hp,fun k hk => hl k ((periods _ _).mp hk)⟩
  refine ⟨⟨fun ep => Classical.byContradiction fun ne => ?_,
    fun e => ep_iff.mpr ⟨_,(if_halt e).1⟩⟩,if_halt⟩
  obtain ⟨i,hi⟩ := runs ne
  obtain ⟨p,hp⟩ := ep_iff.mp ep
  exact nonperiodic h hc i (by rw [hi];exact power) (ep_iff.mpr ⟨p,(periods _ _).mp hp⟩)

end Moving.Assembly
