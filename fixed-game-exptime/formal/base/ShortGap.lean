import ShortGeometry
import ShortRoutes

/-! The uniform inequalities needed for all installed wires. -/
namespace Octal.Binary.Short.Board.Timing.Numerical
open Literal
variable (w : Nat)

private theorem gap_aux {τ C x y s t : Int} (p : 0 < τ) (c : C=100*τ)
    (hx : 100*(x-τ*s)<τ) (hy : -τ < 100*(y-τ*t)) (h : s+300≤t) :
    x+2*C<y := by
  have e := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p)
  rw [Int.mul_add] at e
  omega

theorem gap_bound {a b : Site w} (ha : legal a) (hb : legal b)
    (ht : time w a+300≤time w b) :
    addr w a+2*(layout w).C<addr w b :=
  gap_aux (layout w).tick_positive rfl (addr_time w a ha).2 (addr_time w b hb).1 ht

/-- The two special negative shifts are at worst -C; a sum wire with
    delay a makes no ordering assumption on source and target. -/
theorem offset_bounds {a b : Site w} (ha : legal a) (hb : legal b)
    (hv : wire a.tag b.tag=true) (δ : Int) (he : ∃ j : Int, δ=j*(layout w).R)
    (lo : -(layout w).C ≤ δ) (hi : δ ≤ origin w*(layout w).C)
    (ord : time w a+300≤time w b ∨ δ=origin w*(layout w).C) :
    removal w < addr w b+δ-addr w a ∧
    addr w b+δ-addr w a < 3*(origin w*(layout w).C) ∧
    (addr w b+δ-addr w a)%2=1 := by
  obtain ⟨j,hj⟩ := he
  have ho := wire_odd w a b ha hb hv j
  have ωs : 2*(layout w).C < addr w a ∧
      addr w a < origin w*(layout w).C := base_range w a ha
  have ωt : 2*(layout w).C < addr w b ∧
      addr w b < origin w*(layout w).C := base_range w b hb
  have := (frame w).scale
  rcases ord with q|q
  · have := gap_bound w ha hb q
    omega
  · omega

theorem period_offset (i : Int) :
    ∃ j : Int, i*(layout w).C=j*(layout w).R := by
  rw [span,←Int.mul_assoc]
  exact ⟨_,rfl⟩

private theorem ordinary_times (s : Port w) (hs : ordinary w s=true) :
    time w (lane w .U s)=22033+10000*(index w s:Int) ∧
    time w (lane w .T s)=25033+10000*(index w s:Int) := by
  cases s with
  | key k =>
    cases k with
    | master | reserve _ => contradiction
    | final =>
      have hh : 2 ≤ n₀ w := by unfold n₀; omega
      simp [time,lane,clock,evalAt_combine,index,value,core,laneBase,tExact,tData,score]
      <;> omega
  | prim _ | aux _ =>
    simp [time,lane,clock,evalAt_combine,index,value,core,laneBase,tExact,tData,score,
      yKind,regularT]
    <;> omega

private theorem target_times (t : Port w) (ht : t≠.key .master) :
    23000+10000*(index w t:Int) ≤ time w (lane w .X t) ∧
    20000+10000*(index w t:Int) ≤ time w (lane w .Y t) := by
  cases t with
  | key k =>
    cases k with
    | master => contradiction
    | final =>
      have hh : 2 ≤ n₀ w := by unfold n₀; omega
      simp [time,lane,clock,evalAt_combine,index,value,core,laneBase,tExact,score]
      <;> omega
    | reserve b =>
      cases b <;> simp [time,lane,clock,evalAt_combine,index,value,core,laneBase,tExact,score] <;> omega
  | prim _ | aux _ =>
    simp [time,lane,clock,evalAt_combine,index,value,core,laneBase,score,
      yKind,regularT]

theorem master_times :
    time w (lane w .U (.key .master))=6033 ∧
    time w (lane w .T (.key .master))=10033 ∧
    time w (lane w .X (.key .master))=8000 := by
  simp [time,lane,clock,evalAt_combine,value,core,laneBase,tExact,tData,score]

theorem take_gap (s t : Port w) (hs : ordinary w s=true)
    (ht : t≠.key .master) (ord : index w s ≤ index w t) :
    time w (lane w .U s)+300 ≤ time w (lane w .X t) := by
  have := (ordinary_times w s hs).1
  have := (target_times w t ht).1
  omega

theorem fire_gap (s t : Port w) (hs : isPrimary w s=true)
    (ht : t≠.key .master) (ord : s=.key .master ∨ index w s < index w t) :
    time w (lane w .T s)+300 ≤ time w (lane w .Y t) := by
  have := (target_times w t ht).2
  by_cases a : s=.key .master
  · subst s
    have := (master_times w).2.1
    omega
  · have h : ordinary w s=true := by
      cases s with
      | key k => cases k <;> first | rfl | contradiction
      | _ => rfl
    have := (ordinary_times w s h).2
    have := ord.resolve_left a
    omega

end Octal.Binary.Short.Board.Timing.Numerical

