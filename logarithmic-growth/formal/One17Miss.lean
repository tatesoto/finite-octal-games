import One17Fill

/-! The low target exclusion. At a shifted source and an ordinary low
target, exactly two even shifts could give the target background. Both
shift destinations are compelled to differ from that background. -/
namespace StopOctal.One17
variable {G : Rules} {f : Nat → Nat} {x y n m z t i j : Nat}
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem Hardware.bg_miss (hw : Hardware G) (ht : allow G 1 t) (he : m+t=n) :
    bg m≠bg n := by
  subst n
  rcases hw.kind t ht with hb|ha|rfl|rfl|rfl
  · exact base_miss hb
  all_goals unfold bg;omega

theorem Hardware.destinations (hw : Hardware G) (ht : allow G 1 t)
    (hx : Clock x) (he : bg (x+(i+1)*D+t)=30*i) :
    t=30860 ∨ t=1308800 := by
  have hh := hw.kind t ht
  unfold Base at hh
  unfold Clock C X Xf at hx
  unfold bg D at he
  omega

theorem Hardware.origin (hw : Hardware G) (ht : allow G 1 t)
    (hx : Clock x) (he : m+t=x+(i+1)*D) (hm : bg m=30*i) :
    t=D := by
  have hh := hw.kind t ht
  unfold Base at hh
  unfold Clock C X Xf at hx
  unfold bg at hm
  unfold D at he ⊢
  omega

theorem Hardware.no_copy (hw : Hardware G) (ht : allow G 1 t)
    (hx : Clock x) (hy : Clock y) (he : x+t=y) : False := by
  have hh := hw.kind t ht
  unfold Base at hh
  unfold Clock C X Xf at hx hy
  omega

theorem Shape.clock_changed (h : Shape f) (hx : Clock x) (hi : i≤16) :
    f (x+i*D) ≠ 30*i := by
  cases i with
  | zero =>
    have hh := h.forced (.inl hx)
    simpa using (show f x≠0 by omega)
  | succ j =>
    have hh := h.clocks x j hx (by omega)
    rw [hh]
    omega

theorem Shape.not_low_hit (h : Shape f) (hx : Clock x) (hi : i≤16) :
    f (x+C+i*D)≠30*i := by
  rcases hx with rfl|hx
  · have hh := h.forced (n:=Xf+C+i*D) (.inr (.inr ⟨i,hi,rfl⟩))
    omega
  · have hh : Clock (x+C) := .inr (by rw [Nat.add_mod_right,hx])
    exact h.clock_changed hh hi

theorem Shape.one_miss (h : Shape f) (hw : Hardware G) (ht : allow G 1 t)
    (hm : f m<512) (hn : f n<512) (he : m+t=n) : f m≠f n := by
  intro eq
  by_cases hv : f m=bg m
  · by_cases hu : f n=bg n
    · exact hw.bg_miss ht he ((hv.symm.trans eq).trans hu)
    obtain ⟨x,i,hx,hi,rfl,hi'⟩ := (h.shifted_exact n).mp ⟨hn,hu⟩
    have hh := hw.origin ht hx he ((hv.symm.trans eq).trans hi')
    have he' : m=x+i*D := by unfold D at *;omega
    exact h.clock_changed hx hi (he' ▸ eq.trans hi')
  obtain ⟨x,i,hx,hi,rfl,hi'⟩ := (h.shifted_exact m).mp ⟨hm,hv⟩
  by_cases hu : f n=bg n
  · have hh := hw.destinations ht hx (by rw [he,←hu,←eq,hi'])
    rcases hh with rfl|rfl
    · have hh := h.forced (n:=n) (.inr (.inl ⟨x,i,hx,hi,by unfold D at *;omega⟩))
      omega
    · have he' : n=x+C+i*D := by unfold C D at *;omega
      exact h.not_low_hit hx hi (he' ▸ eq.symm.trans hi')
  · obtain ⟨y,j,hy,hj,rfl,hj'⟩ := (h.shifted_exact n).mp ⟨hn,hu⟩
    exact hw.no_copy ht hx hy (by unfold D at *;omega)

theorem Shape.split_miss (h : Shape f) (hx : 0<x) (hy : 0<y)
    (he : x+y+d=n) (hn : f n<512) : (f x ^^^ f y) ≠ f n := by
  intro eq
  rcases h.stamps x with h1|⟨a,h1,e1⟩ <;> rcases h.stamps y with h2|⟨b,h2,e2⟩
  · exact h1.no_self h2 (h.low hn) he eq
  · have hh := Nat.xor_lt_two_pow (n:=9) h1.bound hn
    rw [←eq,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,e2] at hh
    change 512+b<512 at hh
    omega
  · have hh := Nat.xor_lt_two_pow (n:=9) hn h2.bound
    rw [←eq,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,e1] at hh
    change 512+a<512 at hh
    omega
  · rw [e1,e2,h1.xor h2] at eq
    obtain ⟨hb,hh⟩ := h1.sum h2 he
    by_cases hc : f n=bg n
    · have hz := (h.high n).mpr (.inr ⟨x,y,a,b,hx,hy,he,h1,h2,e1,e2,hb.mp (eq.trans hc)⟩)
      omega
    · have hs := (h.low hn).resolve_left hc
      rw [eq] at hh
      exact Bool.false_ne_true (hh.symm.trans hs)

theorem Shape.miss (h : Shape f) (hw : Hardware G) (hn : 32768<n)
    (hl : f n<512) : ¬MoveValue G f n (f n) := by
  rintro (⟨ht,_⟩|⟨t,ha,ht,he⟩|⟨t,u,v,ha,hu,hv,he,eq⟩)
  · have hc := (hw.whole n).mp ht
    have := h.forced (n:=n) (.inl (by unfold Take Clock Xf X C at *;omega))
    omega
  · exact h.one_miss hw ha (m:=n-t) (by omega) hl (by omega) he.symm
  · have ht : t=d := (hw.split t).mp ha
    exact h.split_miss hu hv (ht ▸ he) hl eq.symm

end StopOctal.One17
