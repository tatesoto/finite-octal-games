import XMachineGame
import XDPUniversal
import XMargin
import XFinitePeriod
import ShortLower
import XPacketWrapper

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal StopOctal.Tape Steps Listed Standard OneHead.Physical
open FixedOctal.Synthesis.Observation

structure CertifiedGame (q : Nat) where
  game : Rules
  control : Rules
  full : CompleteGame game
  lower : ∃ b c J, 0<b ∧ 0<c ∧ Mass.LengthBound game b c J
  all_digits : ∀ d, game.digit d<8
  control_digits : ∀ d, control.digit d<8
  split_free : ∀d,¬allow control 2 d
  rank : Nat
  rank_pos : 0<rank
  precision : q≤rank
  control_period : TailPeriod (fun n => NormalPlay.losing control [n])
  local_bound : ∀ a N, 0<N → ∀ xs : List Nat,xs.Nodup →
    (∀ n∈xs, a≤n ∧ n<a+N ∧
       ¬(NormalPlay.losing game [n] ↔ NormalPlay.losing control [n])) →
      xs.length^rank≤4^rank*N

theorem certify {L : Bits.Word→Prop} (b q : Nat) (bp : 0<b)
    {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hr : 3≤c)
    (hz : outputZ (Compile.widthOf N) < Block.Q c)
    (hb : 65*outputJ (Compile.widthOf N) < Block.Q c) (hq : q≤6*c)
    (sel : Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t o) L)
    (full : CompleteGame (selectedGame C o c hr))
    (lower : Mass.LengthBound (selectedGame C o c hr) b c (outputJ (Compile.widthOf N))) :
    Nonempty (CertifiedGame q) := by
  let G := selectedGame C o c hr
  let D := Compile.designPins C o
  let clock := Compile.designClock N (Block.threshold c) (Block.threshold_ok hr)
  let G₀ := (selectedEdits C o c hr).rules false false
  refine ⟨⟨G,G₀,full,?_,?_,?_,?_,6*c,by omega,hq,?_,?_⟩⟩
  · exact ⟨b,c,outputJ (Compile.widthOf N),bp,by omega,lower⟩
  · intro d
    exact digit_low _ _ _
  · intro d
    exact digit_low _ _ _
  · intro d e
    have h := ((selectedEdits C o c hr).split_iff false false d).mp e
    exact Bool.noConfusion h.1
  · have pr := control_least (D.board clock false)
    obtain ⟨n,h⟩ := pr.2.1
    refine ⟨n,_,pr.1,?_⟩
    intro t p
    dsimp only
    rw [NormalPlay.single,NormalPlay.single]
    change game ((D.board clock false).rules false) _=0 ↔
      game ((D.board clock false).rules false) _=0
    rw [←h t p]
  · exact fun a N pos xs hx => interval_integer (compiledPort C o (Block.threshold c) (Block.threshold_ok hr)) (by omega) hb hz sel pos xs hx


theorem from_selection {U : Mass.Simulator} (coded : Mass.Coded U) (b q : Nat) (bp : 0<b)
    {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hr : 3≤c)
    (hz : outputZ (Compile.widthOf N) < Block.Q c)
    (hb : 65*outputJ (Compile.widthOf N) < Block.Q c) (hq : q≤6*c)
    (sel : SelectsMachine C o c U b) : Nonempty (CertifiedGame q) := by
  let p := compiledPort C o (Block.threshold c) (Block.threshold_ok hr)
  have hc : 0<c := by omega
  exact certify b q bp C o c hr hz hb hq sel
    (machine_full coded C o c hr hb hz b sel)
    (Mass.length_target coded p hc hb hz b bp sel (Packet.wrapper hc hb))

theorem from_selections {U : Mass.Simulator} (coded : Mass.Coded U) (b q : Nat) (bp : 0<b)
    {N : Nat} (C : Circuit.Design N) (o : Fin N)
    (available : ∀ lower, ∃ c, lower≤c ∧ 3≤c ∧ SelectsMachine C o c U b) :
    Nonempty (CertifiedGame q) := by
  obtain ⟨c,m,hc,sel⟩ := available (3+65*outputJ (Compile.widthOf N)+outputZ (Compile.widthOf N)+q)
  have r : 6*c<Block.Q c := Nat.lt_two_pow_self
  exact from_selection coded b q bp C o c hc (by omega) (by omega) (by omega) sel

end FixedOctal.Board

