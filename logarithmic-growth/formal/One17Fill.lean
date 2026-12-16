import One17Supply
import One17Shape
namespace StopOctal.One17
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {G : Rules} {f : Nat → Nat} {x y n m z t i : Nat}

theorem lift_one (ht : allow G 1 t) (hn : m+t=n) (hm : 0<m)
    (he : f m=z) : MoveValue G f n z := by
  refine .inr (.inl ⟨t,ht,by omega,?_⟩)
  rw [show n-t=m by omega,he]

theorem Shape.after (h : Shape f) (hx : Clock x) : f (x+18*D)<512 := by
  apply Nat.lt_of_not_ge
  intro hh
  have hc : (x+18*D)%128=6 ∨ (x+18*D)%128=8 := by
    unfold Clock C X Xf D at *;omega
  have hn := bg_bound (x+18*D)
  have hm := h.atClock (m:=x+18*D) (by omega) hc
  rcases hm with ⟨u,j,hu,hj,he⟩|⟨j,hj,he⟩
  · unfold Clock C X Xf D at *;omega
  · unfold Clock C X Xf D T at *;omega

theorem Shape.terminal_repair (h : Shape f) (hw : Hardware G) (hi : i≤16) :
    MoveValue G f (T+i*D+D) (bg (T+i*D)) := by
  refine lift_one (m:=32768+i*D) hw.endfix (by unfold T D;omega) (by omega) ?_
  have he : ¬Marked (32768+i*D) := by
    intro hh
    have := (hh.out (by unfold D;omega)).2.1
    unfold D at *;omega
  rw [h.stamps.ordinary he]
  unfold bg T D;omega

theorem Shape.fill_hole (h : Shape f) (hw : Hardware G) (hh : Hole f n z)
    (hl : z<f n) : MoveValue G f n z := by
  obtain ⟨m,rfl,rfl,hm,hc⟩ := hh
  rcases h.atClock hm hc with ⟨x,j,hx,hj,rfl⟩|⟨j,hj,rfl⟩
  · rw [hx.next hj,show x+j*D+D=x+(j+1)*D by rw [Nat.succ_mul,Nat.add_assoc]] at hl
    by_cases he : j≤16
    · rw [h.clocks x j hx he] at hl;omega
    · have : j=17 := by omega
      subst j
      have hm' := h.lt (h.after hx)
      have he : bg (x+18*D)=28 := by
        rcases hx with rfl|hx
        · decide
        · rw [←bg_wrap (x+18*D),Nat.add_mod,hx]
          decide
      rw [he] at hm'
      change 510 < f (x+18*D) at hl
      omega
  · exact h.terminal_repair hw hj

theorem Shape.carry (h : Shape f) (hw : Hardware G) (hx : Clock x) (hi : i≤16) :
    MoveValue G f (x+C+i*D) (30*i) :=
  lift_one (m:=x+(i+1)*D) hw.carry (by unfold C D;omega)
    (by unfold D;omega) (h.clocks x i hx hi)

theorem Shape.forced_hit (h : Shape f) (hw : Hardware G) (hc : Forced n) :
    MoveValue G f n (bg n) := by
  rcases hc with hx|⟨x,i,hx,hi,rfl⟩|⟨i,hi,rfl⟩
  · rw [hx.first_bg]
    rcases hx.either with rfl|rfl|⟨y,hy,rfl⟩
    · exact .inl ⟨(hw.whole _).mpr (by decide),rfl⟩
    · exact .inl ⟨(hw.whole _).mpr (by decide),rfl⟩
    · simpa using h.carry hw hy (i:=0) (by decide)
  · rw [hx.adjacent hi]
    exact lift_one ((hw.short 30860 (by decide)).mpr (by decide))
      (by unfold D;omega) (by unfold D;omega) (h.clocks x i hx hi)
  · have he : bg (T+i*D)=30*i := by unfold bg T D;omega
    rw [he]
    exact h.carry hw (x:=Xf) (.inl rfl) hi

theorem Fired.hit_bg (hh : Fired f n) (hw : Hardware G) : MoveValue G f n (bg n) := by
  obtain ⟨x,y,a,b,hx,hy,he,ha,hb,ex,ey,hh⟩ := hh
  refine .inr (.inr ⟨d,x,y,(hw.split _).mpr rfl,hx,hy,he,?_⟩)
  rw [ex,ey,ha.xor hb]
  exact ((ha.sum hb he).1.mpr hh).symm

/-- All low labels strictly below the asserted value are attained,
including the background label at every mandatory or activated high. -/
theorem Shape.fill (h : Shape f) (hw : Hardware G) (hn : 32768<n)
    (hz : z<512) (hl : z<f n) : MoveValue G f n z := by
  by_cases he : z=bg n
  · subst z
    have hu : 512≤f n :=
      Nat.le_of_not_gt (fun hx => Nat.not_le_of_gt hl (h.lt hx))
    rcases (h.high n).mp hu with hc|hh
    · exact h.forced_hit hw hc
    · exact hh.hit_bg hw
  rcases hw.toShort.supply h.stamps hw.repair hn hz he with hm|hh
  · exact hm
  · exact h.fill_hole hw hh hl

end StopOctal.One17
