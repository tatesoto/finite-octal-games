import ShortWire

/-! Exact high-pair identities and mixed-partner restrictions. -/

namespace Octal.Binary.Short.Board

variable {P A V : Type}

def physical : Shape → Shape
  | .N => .Q
  | t => t

theorem physical_core (t : Shape) (v : Val) : core (physical t) v = core t v := by
  cases t <;> rfl

theorem physical_unique {x y : Shape} (h : paint probe x = paint probe y) :
    physical x = physical y := by
  have g := probe_injective x y
  simp [unambiguous,h] at g
  rcases g with (rfl|⟨rfl,rfl⟩)|⟨rfl,rfl⟩ <;> rfl

theorem mark_unique {x y : Mark P A} (hx : legal x) (hy : legal y) (h : SameMark x y) :
    physical x.tag = physical y.tag ∧ x.primary = y.primary ∧ x.auxiliary = y.auxiliary := by
  refine ⟨physical_unique ?_,score_inj ?_,score_inj ?_⟩
  · simpa only [paint_value probe x hx,paint_value probe y hy] using
      h probe.fixed (fun _ => probe.prim) (fun _ => probe.aux)
  · intro f
    simpa only [p_value] using h (fun _ => 0) f (fun _ _ => 0)
  · intro f
    simpa only [a_value] using h (fun _ => 0) (fun _ _ => 0) f

def Merge (x y z : Option (V × Bool)) : Prop :=
  (x=none ∨ y=none) ∧ (x <|> y) = z

theorem merge_score {x y z : Option (V × Bool)} :
    (∀ p, score x p + score y p = score z p) ↔ Merge x y z := by
  constructor
  · intro h
    cases x with
    | none =>
      refine ⟨.inl rfl,score_inj ?_⟩
      intro f
      simpa [score] using h f
    | some i =>
      cases y with
      | none =>
        refine ⟨.inr rfl,score_inj ?_⟩
        intro f
        simpa [score] using h f
      | some j =>
        have e := h (fun _ _ => 1)
        cases z <;> simp [score] at e
  · rintro ⟨h,rfl⟩ f
    rcases h with rfl|rfl
    · simp [score]
    · cases x <;> simp [score]

theorem onQ {x t : Shape} (h : withQ x = some t) (v : Val) :
    core x v + core .Q v + v .d = core t v := by
  unfold withQ at h
  split at h <;> cases h <;> simp [core,laneBase] <;> omega

theorem onPrim {i : Role} {l : Option Bool} (h : fromPrim i = some l) :
    firstInput l = i := by
  unfold fromPrim at h
  split at h <;> cases h <;> rfl

theorem onDir {x y t : Shape} {s : Nat} (h : triggerDir x y = some (t,s)) (v : Val) :
    core x v + core y v + v .d = core t v := by
  unfold triggerDir at h
  split at h
  · cases hp : withQ x with
    | none => simp [hp] at h
    | some b =>
      rw [hp] at h
      cases h
      exact onQ hp v
  · cases h
    simp [core]
    omega
  · cases h; rfl
  · cases h; rfl
  · rename_i i
    cases hc : fromPrim i with
    | none => simp [hc] at h
    | some l =>
      rw [hc] at h
      cases h
      simp [core,onPrim hc]
  · cases h; simp [core]; omega
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem onTower {x y t : Shape} (h : tower x y = some t) (v : Val) :
    core x v + core y v + v .d = core t v := by
  unfold tower at h
  split at h
  · rw [Int.add_comm (core .N v)]
    exact onQ h v
  · exact onQ h v
  · cases h

theorem onTarget {x y t : Shape} (h : target x y = some t) (v : Val) :
    core x v + core y v + v .d = core t v := by
  unfold target trigger at h
  cases he : triggerDir x y with
  | some z =>
    rcases z with ⟨b,s⟩
    rw [he] at h
    cases h
    exact onDir he v
  | none =>
    rw [he] at h
    cases hf : triggerDir y x with
    | some z =>
      rcases z with ⟨b,s⟩
      rw [hf] at h
      cases h
      rw [Int.add_comm (core x v)]
      exact onDir hf v
    | none =>
      rw [hf] at h
      exact onTower h v

theorem aim_sound {m : Option Shape} {t : Shape} {z : Int} (h : aim z m = true)
    (e : z = paint probe t) : ∃ t', m = some t' ∧ physical t' = physical t := by
  cases m with
  | none => simp [aim,e,mark_ok] at h
  | some u =>
    have he : z = paint probe u := by simpa [aim] using h
    exact ⟨u,rfl,physical_unique (he.symm.trans e)⟩

def PairHit (x y z : Mark P A) : Prop :=
    ∀ v p a, Op.pair.form x y v p a = value v p a z

def FormalJoin (x y z : Mark P A) : Prop :=
    (∃ t, target x.tag y.tag = some t ∧ physical t = physical z.tag) ∧
      Merge x.primary y.primary z.primary ∧ Merge x.auxiliary y.auxiliary z.auxiliary

/-- All identities x + y + d = z, including those at the displaced tower
    column. In particular, every listed activation is an actual identity
    once the slots at the target contain the two children's indices. -/
theorem exact_pair {x y z : Mark P A} (hx : legal x) (hy : legal y) (hz : legal z) :
    PairHit x y z ↔ FormalJoin x y z := by
  constructor
  · intro h
    refine ⟨aim_sound (pair_aim_ok x.tag y.tag) ?_,merge_score.mp ?_,merge_score.mp ?_⟩
    · simpa only [Op.point_eq hx hy,paint_value probe z hz] using
        h probe.fixed (fun _ => probe.prim) (fun _ => probe.aux)
    · intro f
      simpa only [Op.form,Op.run,p_value,Int.add_zero] using
        h (fun _ => 0) f (fun _ _ => 0)
    · intro f
      simpa only [Op.form,Op.run,a_value,Int.add_zero] using
        h (fun _ => 0) (fun _ _ => 0) f
  · rintro ⟨⟨t,ht,he⟩,hp,ha⟩ v p a
    have hc := onTarget ht v
    rw [←physical_core t v,he,physical_core] at hc
    have hp' := merge_score.mpr hp p
    have ha' := merge_score.mpr ha a
    simp only [Op.form,Op.run,value]
    omega

def PartnerHit (x y z : Mark P A) : Prop :=
    ∀ v p a, Op.partner.form x y v p a = value v p a z

theorem exact_partner {x y z : Mark P A} (hx : legal x) (hy : legal y) (hz : legal z) :
    PartnerHit x y z ↔ FormalJoin y z x := by
  rw [←exact_pair hy hz hx]
  unfold PartnerHit PairHit
  simp only [Op.form,Op.run]
  exact ⟨fun h v p a => by have := h v p a; omega,
    fun h v p a => by have := h v p a; omega⟩

theorem witness_safe {x y z : Mark P A} {s : Nat}
    (hx : legal x) (hy : legal y) (hz : legal z) (h : (y.tag,s) ∈ witness x.tag) :
    ¬ PartnerHit x y z := by
  intro hit
  have hh := hit probe.fixed (fun _ => probe.prim) (fun _ => probe.aux)
  rw [Op.point_eq hx hy,paint_value probe z hz] at hh
  have e := witness_unmarked h
  rw [hh,mark_ok] at e
  cases e

theorem dormant_safe {x y z : Mark P A} (hx : legal x) (hy : legal y) (hz : legal z)
    (dx : dormant x.tag = true) (dy : dormant y.tag = true) :
    ¬ PartnerHit x y z := by
  intro hit
  have hh := hit probe.fixed (fun _ => probe.prim) (fun _ => probe.aux)
  rw [Op.point_eq hx hy,paint_value probe z hz] at hh
  have e := mixed_aim_ok x.tag y.tag
  simp [mixedAim,dx,dy,hh,mark_ok] at e

/-- No mixed exclusion can reach an unlisted marked column. -/
theorem mixed_safe {x y z : Mark P A} (hx : legal x) (hy : legal y) (hz : legal z)
    (h : testMixed x.tag y.tag = true) (hit : PartnerHit x y z) :
    ∃ t, (protects x.tag y.tag <|> safeLow x.tag y.tag) = some t ∧
      physical t = physical z.tag := by
  have hh := hit probe.fixed (fun _ => probe.prim) (fun _ => probe.aux)
  rw [Op.point_eq hx hy,paint_value probe z hz] at hh
  have e := mixed_aim_ok x.tag y.tag
  have dx : dormant x.tag = false := by
    have a := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
    simpa using a
  apply aim_sound _ hh
  simpa [mixedAim,dx,h] using e

end Octal.Binary.Short.Board
