import One17Pair

namespace StopOctal.One17.Plan
open Site Track
variable {s : Plan} {a b : Site} {i j x y n z : Nat}

theorem ytr_label (h : s.L i) : s.label .ytr i=10 ↔ s.W i := by
  rw [←s.sent i h]
  simp [label]

theorem output_event (ha : a.At i x) (hb : b.At j y) (hl : s.lit b j)
    (h1 : (x%C,s.label a i)=(Rf+10*D,10)) (h2 : (y%C,s.label b j)=(1115971,10)) :
    ∃ z, s.Event (x+y+d) z := by
  obtain ⟨rfl,_⟩ := (ha.flags (s.legal _ i)).2.2.2.1.mp h1
  obtain ⟨rfl,he⟩ := (hb.flags (s.legal _ j)).2.2.2.2.mp h2
  have hw : s.W j := (ytr_label hl).mp he
  have hi : i=0 := ha.1.2 rfl
  have hx := ha.2
  have hy := hb.2
  have ho : Site.out.At j (x+y+d) := by
    refine ⟨hb.1,?_⟩
    subst i
    change x+C=C+Rf+10*D+0*C at hx
    change y+C=C+1115971+j*C at hy
    change x+y+d+C=C+O+j*C
    unfold C d O D Rf at *;omega
  exact ⟨_,s.event_site ho hw⟩

theorem report_fired (h : s.W i) (ha : Site.out.At i n) : Fired s.word n := by
  have hx : (.row .first 10 : Site).At 0 (Rf+10*D) := by
    refine ⟨⟨Nat.zero_le _,fun _ => rfl⟩,?_⟩
    decide
  have hy : Site.ytr.At i (1115971+i*C) := ⟨ha.1,by simp only [offset];omega⟩
  have hu : s.Event (Rf+10*D) 10 := s.event_site hx (by simp [lit])
  have hv := s.event_site hy (s.sub _ h)
  rw [(ytr_label (s.sub _ h)).mpr h] at hv
  have hm := ha.2
  change n+C=C+O+i*C at hm
  have hn : Rf+10*D+(1115971+i*C)+d=n := by unfold C O Rf D d at *;omega
  refine ⟨_,_,10,10,Nat.lt_trans (by decide) hx.late,Nat.lt_trans (by decide) hy.late,
    hn,hu.alias,hv.alias,hu.word_eq,hv.word_eq,?_⟩
  rw [hx.res,hy.res]
  decide +kernel

theorem triggered (ha : a.At i x) (hb : b.At j y) (hl : s.lit b j)
    (hh : trigger (x%C,s.label a i) (y%C,s.label b j)=true) :
    ∃ z, s.Event (x+y+d) z := by
  rcases (Iff.of_eq (Bool.or_eq_true ..)).mp hh with he|he
  · obtain ⟨he1,he2⟩ := (Iff.of_eq (Bool.and_eq_true ..)).mp he
    exact pair_event ha hb he1 he2
  · obtain ⟨he1,he2⟩ := (Iff.of_eq (Bool.and_eq_true ..)).mp he
    exact output_event ha hb hl (eq_of_beq he1) (eq_of_beq he2)

theorem fired_event (h : Fired s.word n) : ∃ z, s.Event n z := by
  obtain ⟨x,y,u,v,_,_,rfl,_,_,hu,hv,hh⟩ := h
  obtain ⟨a,i,ha,h1,rfl⟩ := word_event hu
  obtain ⟨b,j,hb,h2,rfl⟩ := word_event hv
  rcases (Iff.of_eq (Bool.or_eq_true ..)).mp hh with he|he
  · exact triggered ha hb h2 he
  · rw [Nat.add_comm x y];exact triggered hb ha h1 he

theorem fixed_pos (ha : a.At i n) (hh : a.low=0) : i=0 ∧ n+C=a.offset := by
  have he := ha.2
  have hi := ha.1.2 hh
  rw [hi,Nat.zero_mul,Nat.add_zero] at he
  exact ⟨hi,he⟩

theorem clock_forced (ha : Site.clock.At i n) : Clock n := by
  right
  have he := ha.res
  exact he.trans (by decide)

theorem first_clock : Clock Xf := .inl rfl

theorem run_clock {p : Fin 17} (ha : (Site.row .run p).At i n) :
    ∃ x, Clock x ∧ n=x+32780+p.val*D := by
  have hu : 1≤i := ha.1.1
  have he := ha.2
  change n+C=R+p.val*D+i*C at he
  exact ⟨X+(i-1)*C,.inr (by rw [Nat.add_mul_mod_self_right];decide),
    by unfold C R X at *;omega⟩

theorem event_high (h : s.Event n z) : Forced n ∨ Fired s.word n := by
  obtain ⟨a,i,ha,hl,_⟩ := h
  cases a with
  | clock => exact .inl (.inl (clock_forced ha))
  | head =>
    have hh := (fixed_pos ha rfl).2
    change n+C=C+Xf at hh
    exact .inl (.inl (.inl (by omega)))
  | row t p =>
    left
    right
    cases t with
    | run =>
      obtain ⟨x,hx,he⟩ := run_clock ha
      exact .inl ⟨x,p.val,hx,by omega,he⟩
    | first =>
      have hh := (fixed_pos ha rfl).2
      change n+C=C+Rf+p.val*D at hh
      exact .inl ⟨Xf,p.val,first_clock,by omega,by unfold Xf Rf at *;omega⟩
    | terminal =>
      have hh := (fixed_pos ha rfl).2
      change n+C=C+T+p.val*D at hh
      exact .inr ⟨p.val,by omega,by omega⟩
  | y =>
    obtain ⟨u,v,h1,h2,rfl⟩ := hl
    exact .inr (pair_fired (t:=.run) (u:=.run) h1 h2 ha)
  | yfr =>
    exact .inr (pair_fired (t:=.run) (u:=.first) (i:=i) (j:=0) hl rfl ha)
  | ytr =>
    exact .inr (pair_fired (t:=.run) (u:=.terminal) (i:=i) (j:=0) hl rfl ha)
  | yf =>
    have hh := (fixed_pos ha rfl).1
    subst i
    exact .inr (pair_fired (t:=.first) (u:=.first) (i:=0) (j:=0) rfl rfl ha)
  | yft =>
    have hh := (fixed_pos ha rfl).1
    subst i
    exact .inr (pair_fired (t:=.first) (u:=.terminal) (i:=0) (j:=0) rfl rfl ha)
  | ytt =>
    have hh := (fixed_pos ha rfl).1
    subst i
    exact .inr (pair_fired (t:=.terminal) (u:=.terminal) (i:=0) (j:=0) rfl rfl ha)
  | out => exact .inr (report_fired hl ha)

theorem forced_event (s : Plan) (h : Forced n) : ∃ z, s.Event n z := by
  rcases h with (rfl|hx)|⟨x,j,hx,hj,rfl⟩|⟨j,hj,rfl⟩
  · have hh : Site.head.At 0 Xf := ⟨⟨Nat.zero_le _,fun _ => rfl⟩,by decide⟩
    exact ⟨_,s.event_site hh (by simp [lit])⟩
  · have hh : Site.clock.At (n/C+1) n := by
      refine ⟨⟨by simp [low],by simp [low]⟩,?_⟩
      change n+C=X+(n/C+1)*C
      unfold C X at *;omega
    exact ⟨_,s.event_site hh (by simp [lit])⟩
  · let p : Fin 17 := ⟨j,by omega⟩
    rcases hx with rfl|hx
    · have hh : (Site.row .first p).At 0 (Xf+32780+j*D) := by
        refine ⟨⟨Nat.zero_le _,fun _ => rfl⟩,?_⟩
        change Xf+32780+j*D+C=C+Rf+j*D+0*C
        unfold Xf Rf;omega
      exact ⟨_,s.event_site hh (by simp [lit])⟩
    · have hh : (Site.row .run p).At (x/C+1) (x+32780+j*D) := by
        refine ⟨⟨by simp [low],by simp [low]⟩,?_⟩
        change x+32780+j*D+C=R+j*D+(x/C+1)*C
        unfold C R X at *;omega
      exact ⟨_,s.event_site hh (by simp [lit])⟩
  · let p : Fin 17 := ⟨j,by omega⟩
    have hh : (Site.row .terminal p).At 0 (T+j*D) := by
      refine ⟨⟨Nat.zero_le _,fun _ => rfl⟩,?_⟩
      change T+j*D+C=C+T+j*D+0*C
      omega
    exact ⟨_,s.event_site hh (by simp [lit])⟩

theorem shape (s : Plan) : Shape s.word where
  stamps := s.stamps
  prefix_eq := fun _ => s.start
  shifted_exact := s.low_exact
  clocks x i hx hi := s.word_shift ⟨x,i,hx,hi,rfl,rfl⟩
  high n := by
    rw [word_high]
    exact ⟨fun ⟨_,h⟩ => event_high h,fun h => h.elim (forced_event s) fired_event⟩

end StopOctal.One17.Plan
