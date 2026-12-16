import MovingStrokeLock

/-! Remaining same-column checks are restricted to ordinary marked
roots and heights above the longer even step. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Addr Moving.Uniform Moving.Early Moving.Catalogue
variable {n z x y j : Nat} {I : Ink} {G : Int → Prop} {F : Rules} {X : Mark} {p : Int}

theorem Page.not_tower (hn : 15≤n) (hx : X.valid n) (xq : X≠.Q) (xn : X≠.N)
    (q : Page n X z p) : ¬towerAt n z := by
  intro h
  have e := congrArg (fun x : Nat => (x:Int)) h.2
  simp only [Int.natCast_emod,radix_eq,crown_eq] at e
  exact Mark.noQ hn X hx xq xn (q.column.symm.trans e)

theorem Page.early (hn : 15≤n) (hx : X.valid n) (xq : X≠.Q) (xn : X≠.N)
    (q : Page n X z p) (hp : 0<z) (he : z≤depth n*radix n) :
    render n G I z=underlay n G z := by
  apply render_misc hp (q.not_tower hn hx xq xn)
  rintro ⟨c,hc⟩
  have := hc.far hn
  have := (rows (n:=n)).2
  omega

theorem short_window (hn : 15≤n) (hs : top n<I.s)
    (hw : ∀t,allow F 0 t → whole n (fun k => G k) (pad n) t)
    (hx : X.valid n) (xq : X≠.Q) (xn : X≠.N) (q : Page n X z p)
    (hz : 2*radix n<z) (he : z≤depth n*radix n) :
    Bands.Window F (render n G I) (radix n) (depth n*radix n) (move n+I.s*span n) z := by
  have f : render n G I z=underlay n G z := q.early hn hx xq xn (by omega) he
  have e : render n G I (z-radix n)=underlay n G (z-radix n) :=
    (q.left (by omega)).early hn hx xq xn (by omega) (by omega)
  have a := brightness n G z
  have b := brightness n G (z-radix n)
  have h : underlay n G z≠underlay n G (z-radix n) := by
    have l := bg_previous n G z 1 (by omega) rfl
    rw [Nat.one_mul] at l
    have m : bg (ell n) G z=1 → z%2=1 := by unfold bg;split <;> omega
    unfold underlay at a b ⊢
    omega
  have e₁ := even n
  refine .plain ⟨by omega,by omega,by omega,by omega,by omega⟩ (by omega) ?_
  rintro (⟨m,_⟩|⟨_,_,_,_,_,m,_⟩)
  · rcases hw _ m with ⟨_,m,_⟩|⟨i,_,rfl,_⟩|⟨z,i,v,t⟩
    · omega
    · have hq := q.column
      rw [Int.natCast_add,Int.natCast_mul,radix_eq,Int.add_mul_emod_self_right] at hq
      apply Mark.noQ hn X hx xq xn
      rw [←crown_eq,crown,Int.natCast_add,Int.natCast_mul,radix_eq,Int.add_mul_emod_self_right,hq]
    · have hh := (peg_ok v).1
      have h₀ : 3*span n<loc n z := (address (geometry hn) hh).1
      rw [←loc_ok hn hh,←radix_eq,←Int.natCast_mul] at t
      have := (rows (n:=n)).2
      omega
  · have := Nat.le_mul_of_pos_left (span n) (show 0<I.s by omega)
    have := (rows (n:=n)).2
    omega

def MarkWindows (n : Nat) (F : Rules) (I : Ink) :=
  ∀ x, depth n*radix n<x → ∀ z : Mark, z.valid n → z≠.N → z≠.Q →
    ∀ p, Page n z x p → Bands.Window F (render n (Demand.J n) I)
      (radix n) (depth n*radix n) (move n+I.s*span n) x

theorem windows_of_marks (hn : 15≤n) (ho : n%2=1) (ha : Awake I) (hs : top n<I.s)
    (hw : ∀t,allow F 0 t ↔ whole n (fun k => Demand.J n k) (pad n) t)
    (w : MarkWindows n F I) : Windows n F I := by
  intro x hx
  by_cases m : marked n (x%radix n)
  · obtain ⟨z,hz,v⟩ := m
    obtain ⟨p,d⟩ := Page.exists_page hn hz v
    by_cases zn : z=.N
    · subst z;exact tower_window hn ho ha (Demand.book hn ho) hw hx (p:=p) d
    by_cases zq : z=.Q
    · subst z;exact tower_window hn ho ha (Demand.book hn ho) hw hx (p:=p) d
    by_cases b : x≤depth n*radix n
    · exact short_window hn hs (fun k => (hw k).mp) hz zq zn d hx b
    exact w x (by omega) z hz zn zq p d
  exact free_window hn ho ha (fun k => (hw k).mp) hx m

variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Index K.erase (K.raise false) (K.raise true)}

def MarkCheck (K : Fabric D) (A : Index K.erase (K.raise false) (K.raise true))
    (L : Line) :=
  ∀ e V, Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V →
    MarkWindows A.n (parse (L.word e 4)) (system A (L.s e) V)

theorem local_from_marks (P : Plate K A (Demand.J A.n) L)
    (hs : ∀ e,top A.n<L.s e) (q : MarkCheck K A L) : LocalChecks K A L :=
  fun e _ h =>
    ⟨windows_of_marks A.many A.odd (awake A h) (hs e) (P.actual e).zero (q e _ h),
     mixed_check A.many A.odd (hs e) (awake A h)⟩

open Binary Moving.Serial Moving.Lattice

theorem fixed_marks :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
    ∃ (q a : Nat) (d : Device q a), d.Interpreter Q ∧
    ∃ (K : Fabric d.design) (A : Catalogue.Index K.erase (K.raise false) (K.raise true)),
      ∀ β (h : top A.n<β), ∃ U, Clean U ∧
      ∀ B, ∃ k₀, ∀ k, k₀≤k → ∃ L, Issued K A (Demand.J A.n) β h U B k L ∧
        (MarkCheck K A L → Feed.Conclusions Q L) := by
  obtain ⟨Q,M,u,f,q,a,d,p,K,A,g⟩ := canonical
  refine ⟨Q,M,u,f,q,a,d,p,K,A,fun β hb => ?_⟩
  obtain ⟨U,c,r⟩ := g β hb
  refine ⟨U,c,fun B => ?_⟩
  obtain ⟨k₀,t⟩ := r B
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨L,m,j⟩ := t k hk
  refine ⟨L,m,fun v => ?_⟩
  obtain ⟨P⟩ := m.1
  exact j (local_from_marks P (fun e => by have := m.2.2.2.2.2.2.1 e;omega) v)

end Moving.AddressBook
