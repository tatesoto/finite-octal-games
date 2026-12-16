import One17Sets

namespace StopOctal.One17.Delays.Solution
variable {d : Delays} {x : d.Solution} {ws : List Wire} {k p z : Nat}

/-- A logical seed is allowed to use an ordinary lag to reach ancillary
slots 14/15. The primary slot must be driven by exactly the specified
seed/lag lists. Only the primary mask slot requires the reverse implication. -/
structure Wiring (x : d.Solution) (ws : List Wire) : Prop where
  cover : ∀ t, t∈d.E → ∀ q, Wire.seed t q∈ws ∨
    ∃ u j, Wire.lag u q∈ws ∧ x.L j ∧ t=j+u
  seeds : ∀ t, Wire.seed t 0∈ws → t∈d.E
  delays : ∀ t, t∈d.J → ∀ q, Wire.lag t q∈ws
  lags : ∀ t, Wire.lag t 0∈ws → t∈d.J
  masks : ∀ t, t∈d.B → ∀ q, Wire.mask t q∈ws
  primary : ∀ t, Wire.mask t 0∈ws → t∈d.B

theorem Wiring.blocked (h : x.Wiring ws) (hk : 1≤k)
    (he : x.on k=false) (hp : 13≤p) (hq : p≤15) : x.plan.block ws k p := by
  have hf : d.forbidden x.L k := by
    apply Classical.byContradiction;intro he'
    exact (x.dark k).mp he ((x.logic k).mpr ⟨hk,he'⟩)
  let q : Fin 3 := ⟨p-13,by omega⟩
  have hp' : p=13+q.val := by simp only [q];omega
  rcases hf with h1|⟨t,ht,rfl⟩|⟨t,j,ht,rfl,hl⟩
  · exact .inl h1
  · rcases h.cover t ht q with hs|⟨u,j,hu,hl,rfl⟩
    · exact .inr (.inl ⟨t,q,hs,hp',rfl⟩)
    · exact .inr (.inr ⟨u,q,j,hu,hp',rfl,hl⟩)
  · exact .inr (.inr ⟨t,q,j,h.delays t ht q,hp',rfl,hl⟩)

theorem Wiring.stop (h : x.Wiring ws) (hb : x.plan.block ws k 13) :
    x.on k=false := by
  apply (x.dark k).mpr
  intro hl
  apply ((x.logic k).mp hl).2
  rcases hb with hd|⟨t,q,hw,he,hk⟩|⟨t,q,j,hw,he,hk,hj⟩
  · exact .inl hd
  · have hq : q=0 := Fin.ext (by change q.val=0;omega)
    subst q
    exact .inr (.inl ⟨t,h.seeds t hw,hk⟩)
  · have hq : q=0 := Fin.ext (by change q.val=0;omega)
    subst q
    exact .inr (.inr ⟨t,j,h.lags t hw,hk,hj⟩)

theorem Wiring.deliver (h : x.Wiring ws) (hm : Plan.MaskHit (x.input k) z)
    (hp : p=10 ∨ p=11) : x.plan.shade ws k p z := by
  let q : Fin 2 := ⟨p-10,by omega⟩
  have hp' : p=10+q.val := by simp only [q];omega
  obtain ⟨b,hb,rfl⟩ := hm
  cases b with
  | true =>
    obtain ⟨t,j,ht,he,hw⟩ := (x.visible k).mp hb
    have hl := x.sub j hw
    exact ⟨t,q,j,h.masks t ht q,hp',he,hl,(Plan.ytr_label (s:=x.plan) hl).mpr hw⟩
  | false =>
    obtain ⟨t,j,ht,he,hl,hw⟩ := (x.hidden k).mp hb
    exact ⟨t,q,j,h.masks t ht q,hp',he,hl,x.hidden_label hl hw⟩

theorem Wiring.receive (h : x.Wiring ws) (hs : x.plan.shade ws k 10 z) :
    Plan.MaskHit (x.input k) z := by
  obtain ⟨t,q,j,hw,he,hk,hl,rfl⟩ := hs
  have hq : q=0 := Fin.ext (by change q.val=0;omega)
  subst q
  have ht := h.primary t hw
  by_cases hj : x.W j
  · exact ⟨true,(x.visible k).mpr ⟨t,j,ht,hk,hj⟩,(Plan.ytr_label hl).mpr hj⟩
  · exact ⟨false,(x.hidden k).mpr ⟨t,j,ht,hk,hl,hj⟩,x.hidden_label hl hj⟩

theorem Wiring.law (h : x.Wiring ws) : x.plan.Law ws := by
  intro k hk
  refine ⟨x.on k,x.input k,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro hb
    have he : k=1 := by
      by_cases he : k=1
      · exact he
      · simp [Plan.before,he] at hb
    subst k;exact x.start
  · exact x.transition hk
  · exact fun he _ hp hq => h.blocked hk he hp hq
  · exact h.stop
  · exact fun _ hm _ hp => h.deliver hm hp
  · exact fun _ hs => h.receive hs

end StopOctal.One17.Delays.Solution
