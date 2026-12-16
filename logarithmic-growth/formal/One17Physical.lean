import One17Programs

/-! The selector conclusion for literal, standard-start finite octal
rules. The only remaining inputs are equations (2), separation (3) and
the positive filler witness for the optional moving-seed form. -/
namespace StopOctal.One17.Delays.Solution
open Site Track
variable {d : Delays} {x : d.Solution} {ws : List Wire} {k : Nat}

theorem nonempty (x : d.Solution) : ∃ k, x.L k := by
  apply Classical.byContradiction
  intro h
  apply h
  refine ⟨d.E.sum+2,(x.logic _).mpr ⟨by omega,?_⟩⟩
  rintro (⟨i,_,hi,_⟩|⟨t,ht,he⟩|⟨_,j,_,_,hj⟩)
  · exact h ⟨i,hi⟩
  · have := mem_le_sum ht;omega
  · exact h ⟨j,hj⟩

theorem fall (x : d.Solution) : ∃ k, x.L k ∧ ¬x.L (k+1) := by
  obtain ⟨i,hi⟩ := x.nonempty
  apply Classical.byContradiction
  intro h
  have hs : ∀ q, x.L (i+q) := by
    intro q
    induction q with
    | zero => exact hi
    | succ q ih =>
      apply Classical.byContradiction;intro hn
      exact h ⟨i+q,ih,hn⟩
  exact ((x.logic _).mp (hs i)).2 (.inl ⟨i,i,hi,hi,rfl⟩)

theorem Wiring.realized (h : x.Wiring ws) : game (rules ws)=x.plan.word :=
  x.plan.shape.realized (hardware ws) h.law.labels

theorem Wiring.row (h : x.Wiring ws) (hk : 1≤k) (p : Fin 17) :
    game (rules ws) (R+(k-1)*C+p.val*D)=512+Rows.value (x.rows k) p.val := by
  rw [h.realized]
  have ha : (Site.row .run p).At k (R+(k-1)*C+p.val*D) :=
    ⟨Plan.run_ok hk p,by simp only [offset,C];omega⟩
  exact (x.plan.event_site ha (by simp [Plan.lit])).word_eq

theorem Wiring.signal (h : x.Wiring ws) (hk : 1≤k) :
    game (rules ws) (R+(k-1)*C+13*D)=525 ↔ x.L k := by
  have he := h.row hk 13
  change game _ (R+(k-1)*C+13*D)=512+Rows.value (x.rows k) 13 at he
  rw [he,show (525 : Nat)=512+13 by decide,Nat.add_left_cancel_iff,Rows.thirteen,x.active]

theorem Wiring.output (h : x.Wiring ws) (k : Nat) :
    (game (rules ws) (k*C+O)=512 ↔ x.W k) ∧
    (game (rules ws) (k*C+O)=0 ↔ ¬x.W k) := by
  rw [h.realized,x.plan.shape.output_read,x.plan.visible_iff]
  refine ⟨⟨fun he => (x.plan.visible_iff k).mp (by unfold One17.visible;omega),?_⟩,Iff.rfl⟩
  intro hw
  have hk := x.late k (x.sub k hw)
  have ha : Site.out.At k (k*C+O) :=
    ⟨⟨hk,by simp [low]⟩,by simp only [offset];omega⟩
  exact (x.plan.event_site ha hw).word_eq

theorem Wiring.maximum (h : x.Wiring ws) :
    (∀ n, game (rules ws) n≤529) ∧ ∃ n, game (rules ws) n=529 := by
  constructor
  · rw [h.realized];exact x.plan.shape.max
  obtain ⟨i,hi,hj⟩ := x.fall
  have hu := x.late i hi
  have hr := x.transition (k:=i+1) (by omega)
  change x.rows (i+1)=_ at hr
  have hp : x.plan.before (i+1)=some (x.rows i) := by
    simp [Plan.before,show i≠0 by omega,plan]
  rw [hp,(x.dark _).mpr hj] at hr
  have he := h.row (k:=i+1) (by omega) 15
  change game _ _=512+Rows.value (x.rows (i+1)) 15 at he
  rw [hr,Rows.max_label _ _ ((x.active i).mpr hi)] at he
  exact ⟨_,he⟩

theorem Wiring.periods (h : x.Wiring ws) (p : Nat) :
    HasPeriod (fun n => game (rules ws) n=0) p ↔
      ∃ k, p=k*C ∧ HasPeriod x.W k := by
  have hr : One17.visible x.plan.word=x.W :=
    funext fun k => propext (x.plan.visible_iff k)
  rw [h.realized,x.plan.shape.all_periods,hr]

theorem Wiring.ep (h : x.Wiring ws) :
    EventuallyPeriodic (fun n => game (rules ws) n=0) ↔ EventuallyPeriodic x.W := by
  have hr : One17.visible x.plan.word=x.W :=
    funext fun k => propext (x.plan.visible_iff k)
  rw [h.realized,x.plan.shape.equivalence,hr]

end StopOctal.One17.Delays.Solution
