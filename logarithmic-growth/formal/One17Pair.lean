import One17Pattern

/-! The high-high trigger is exactly the disjoint union of an addition
of two live rows and the final report test. The two source indices of
an addition need not differ. -/
namespace StopOctal.One17.Plan
open Site Track

def live (s : Plan) : Track → Nat → Prop
  | .run,k => s.L k
  | _,k => k=0

def pairing : Track → Track → Site
  | .run,.run => .y
  | .first,.first => .yf
  | .terminal,.terminal => .ytt
  | .first,.run | .run,.first => .yfr
  | .terminal,.run | .run,.terminal => .ytr
  | .first,.terminal | .terminal,.first => .yft

variable {s : Plan} {a b : Site} {t u : Track} {i j k n m x y z : Nat}

theorem event_site (s : Plan) (ha : a.At i n) (hl : s.lit a i) :
    s.Event n (s.label a i) := ⟨a,i,ha,hl,rfl⟩

theorem live.valid (h : s.live t i) (p : Fin 17) : (.row t p : Site).valid i := by
  cases t with
  | run => exact ⟨Nat.le_trans (by decide : 1≤2) (s.late i h),by simp [low]⟩
  | _ => exact ⟨Nat.zero_le _,fun _ => h⟩

theorem live.labels (h : s.live t i) :
    s.label (.row t 13) i=13 ∧ s.label (.row t 16) i=16 := by
  cases t with
  | run => exact ⟨(Rows.thirteen _).mpr ((s.active i).mpr h),
      (Rows.sixteen _).mpr ((s.active i).mpr h)⟩
  | _ => exact ⟨rfl,rfl⟩

theorem seen13 (s : Plan) (ha : (.row t 13 : Site).At i x)
    (he : s.label (.row t 13) i=13) : s.live t i := by
  cases t with
  | run => exact (s.active i).mp ((Rows.thirteen _).mp he)
  | _ => exact ha.1.2 rfl

theorem seen16 (s : Plan) (ha : (.row t 16 : Site).At i x)
    (he : s.label (.row t 16) i=16) : s.live t i := by
  cases t with
  | run => exact (s.active i).mp ((Rows.sixteen _).mp he)
  | _ => exact ha.1.2 rfl

theorem origins (t u : Track) :
    (.row t 13 : Site).offset + (.row u 16 : Site).offset + d =
    (pairing t u).offset+C := by cases t <;> cases u <;> decide

theorem pair_live (h1 : s.live t i) (h2 : s.live u j) :
    (pairing t u).valid (i+j) ∧ s.lit (pairing t u) (i+j) := by
  cases t <;> cases u <;> simp only [live,pairing,valid,low,lit] at *
  · have := s.late i h1
    exact ⟨⟨by omega,by omega⟩,i,j,h1,h2,rfl⟩
  · subst j
    have := s.late i h1
    exact ⟨⟨by omega,by omega⟩,h1⟩
  · subst j
    have := s.late i h1
    exact ⟨⟨by omega,by omega⟩,h1⟩
  · subst i
    have := s.late j h2
    exact ⟨⟨by omega,by omega⟩,by simpa using h2⟩
  · exact ⟨⟨by omega,by omega⟩,trivial⟩
  · exact ⟨⟨by omega,by omega⟩,trivial⟩
  · subst i
    have := s.late j h2
    exact ⟨⟨by omega,by omega⟩,by simpa using h2⟩
  · exact ⟨⟨by omega,by omega⟩,trivial⟩
  · exact ⟨⟨by omega,by omega⟩,trivial⟩

theorem pair_at (h1 : s.live t i) (h2 : s.live u j)
    (ha : (.row t 13 : Site).At i x) (hb : (.row u 16 : Site).At j y) :
    (pairing t u).At (i+j) (x+y+d) := by
  refine ⟨(pair_live h1 h2).1,?_⟩
  have hx := ha.2
  have hy := hb.2
  have := origins t u
  rw [Nat.add_mul];omega

theorem pair_fired (h1 : s.live t i) (h2 : s.live u j)
    (hn : (pairing t u).At (i+j) n) : Fired s.word n := by
  have hx := (h1.valid 13).at_pos
  have hy := (h2.valid 16).at_pos
  have he := (pair_at h1 h2 hx hy).eq_pos.trans hn.eq_pos.symm
  have hu := s.event_site hx (by simp [lit])
  have hv := s.event_site hy (by simp [lit])
  rw [h1.labels.1] at hu
  rw [h2.labels.2] at hv
  refine ⟨_,_,13,16,Nat.lt_trans (by decide) hx.late,Nat.lt_trans (by decide) hy.late,
    he,hu.alias,hv.alias,hu.word_eq,hv.word_eq,?_⟩
  have h13 := hx.flags (s.legal _ i)
  have h16 := hy.flags (s.legal _ j)
  rw [h1.labels.1] at h13
  rw [h2.labels.2] at h16
  exact (Iff.of_eq (Bool.or_eq_true ..)).mpr (.inl ((Iff.of_eq (Bool.or_eq_true ..)).mpr (.inl
    ((Iff.of_eq (Bool.and_eq_true ..)).mpr ⟨h13.2.1.mpr ⟨⟨t,13,rfl,rfl⟩,rfl⟩,
      h16.2.2.1.mpr ⟨⟨u,16,rfl,rfl⟩,rfl⟩⟩))))

theorem pair_event (ha : a.At i x) (hb : b.At j y)
    (hs : slot 13 (x%C,s.label a i)=true)
    (ht : slot 16 (y%C,s.label b j)=true) : ∃ z, s.Event (x+y+d) z := by
  obtain ⟨⟨t,p,rfl,hp⟩,he⟩ := (ha.flags (s.legal _ _)).2.1.mp hs
  obtain ⟨⟨u,q,rfl,hq⟩,hf⟩ := (hb.flags (s.legal _ _)).2.2.1.mp ht
  have h13 : p=13 := Fin.ext hp
  have h16 : q=16 := Fin.ext hq
  subst p q
  have h1 := s.seen13 ha he
  have h2 := s.seen16 hb hf
  exact ⟨_,s.event_site (pair_at h1 h2 ha hb) (pair_live h1 h2).2⟩

end StopOctal.One17.Plan
