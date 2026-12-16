import ClockGrid

/-!
Construct the unique board for an arbitrary deterministic local rule.
The feedback gate is synthesized from the board itself, without any
hypothesis that the machine already has a trajectory with those labels.
This is at the level of the grid circuit, not the physical octal moves.
-/
namespace StopOctal.Grid
open StopOctal.Clocks
open StopOctal.ClockPhase

variable {ι : Type} {table : Table ι} {keep : Word} {f : Board ι}
variable {n i j z : Nat}

def blank : Bits ι := fun _ => False

def plane (rule : Table ι) : Nat → Nat → Bits ι
  | 0,0 => rule blank blank
  | i+1,0 => rule (plane rule i 0) blank
  | 0,j+1 => rule blank (plane rule 0 j)
  | i+1,j+1 => rule (plane rule i (j+1)) (plane rule (i+1) j)
termination_by i j => i+j
decreasing_by all_goals omega

def model (keep : Word) (rule : Table ι) : Board ι :=
  fun n b => domain keep n ∧ ∃ i j, n=site i j ∧ plane rule i j b

theorem domain_repr :
    domain keep n ↔ ∃ i j, n=site i j ∧ keep (16^i) ∧ keep (16^j) := by
  constructor
  · rintro ⟨x,y,_,_,he,⟨a,⟨⟨i,hi⟩,ha⟩,hx⟩,⟨b,⟨⟨j,hj⟩,hb⟩,hy⟩⟩
    simp only [Nat.one_mul,coeff] at hi hj hx hy
    subst x; subst y; subst a; subst b
    exact ⟨i,j,he.symm,ha,hb⟩
  · rintro ⟨i,j,rfl,hi,hj⟩
    have h : 0<(16:Nat)^j := Nat.pow_pos (by decide)
    refine ⟨16^i,4*16^j,Nat.pow_pos (by decide),by omega,rfl,?_,?_⟩
    · exact ⟨16^i,⟨⟨i,by simp⟩,hi⟩,by simp [coeff]⟩
    · exact ⟨16^j,⟨⟨j,by simp⟩,hj⟩,rfl⟩

theorem domain_site : domain keep (site i j) ↔ keep (16^i) ∧ keep (16^j) := by
  rw [domain_repr]
  constructor
  · rintro ⟨u,v,he,h1,h2⟩
    obtain ⟨rfl,rfl⟩ := site_injective he
    exact ⟨h1,h2⟩
  · intro h; exact ⟨_,_,rfl,h⟩

theorem domain_full (h : domain keep n) : full n := by
  obtain ⟨i,j,he,_⟩ := domain_repr.mp h
  exact ⟨i,j,he⟩

theorem model_site (h : domain keep (site i j)) :
    model keep table (site i j) = plane table i j := by
  funext b
  apply propext
  constructor
  · rintro ⟨_,u,v,he,hb⟩
    obtain ⟨rfl,rfl⟩ := site_injective he
    exact hb
  · intro hb; exact ⟨h,_,_,rfl,hb⟩

theorem model_full (b : ι) (n : Nat) (h : model keep table n b) : full n :=
  domain_full h.1

theorem pred_keep (hk : Down keep) (hi : keep (16^(i+1))) :
    keep (16^i) ∧ keep (15*16^i) := by
  have h : 0<(16:Nat)^i := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at hi
  exact ⟨hk (by omega) hi,hk (by omega) hi⟩

def readLeft (keep : Word) (rule : Table ι) (i j : Nat) : Bits ι :=
  fun b => xRead keep (fun m => model keep rule m b) (site i j)

def readBack (keep : Word) (rule : Table ι) (i j : Nat) : Bits ι :=
  fun b => yRead keep (fun m => model keep rule m b) (site i j)

theorem left_empty :
    readLeft keep table 0 j = blank := by
  funext b
  apply propext
  simp [readLeft,blank,xRead_iff (model_full (keep:=keep) (table:=table) b)]

theorem back_empty :
    readBack keep table i 0 = blank := by
  funext b
  apply propext
  simp [readBack,blank,yRead_iff (model_full (keep:=keep) (table:=table) b)]

theorem left_step (hk : Down keep) (h : domain keep (site (i+1) j)) :
    readLeft keep table (i+1) j = plane table i j := by
  obtain ⟨hi,hj⟩ := domain_site.mp h
  obtain ⟨hi',hd⟩ := pred_keep hk hi
  have he := model_site (table:=table) (domain_site.mpr ⟨hi',hj⟩)
  funext b
  apply propext
  simp [readLeft,xRead_iff (model_full (keep:=keep) (table:=table) b),hd,he]

theorem back_step (hk : Down keep) (h : domain keep (site i (j+1))) :
    readBack keep table i (j+1) = plane table i j := by
  obtain ⟨hi,hj⟩ := domain_site.mp h
  obtain ⟨hj',hd⟩ := pred_keep hk hj
  have he := model_site (table:=table) (domain_site.mpr ⟨hi,hj'⟩)
  funext b
  apply propext
  simp [readBack,yRead_iff (model_full (keep:=keep) (table:=table) b),hd,he]

theorem model_local (hk : Down keep) (rule : Table ι) :
    Local keep rule (model keep rule) where
  live _ _ h := h.1
  eval n h := by
    obtain ⟨i,j,rfl⟩ := domain_full h
    change model keep rule (site i j) = rule (readLeft keep rule i j) (readBack keep rule i j)
    rw [model_site h]
    cases i <;> cases j
    · rw [left_empty,back_empty,plane]
    · rw [left_empty,back_step hk h,plane]
    · rw [left_step hk h,back_empty,plane]
    · rw [left_step hk h,back_step hk h,plane]

theorem local_unique {g : Board ι} (hf : Local keep table f) (hg : Local keep table g) :
    f=g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : domain keep n
    · have hread : ∀ (A : Word),
          (fun b => Sum (fun m => f m b) A n) = (fun b => Sum (fun m => g m b) A n) := by
        intro A
        funext b
        apply propext
        exact sum_congr (fun m h => by rw [ih m h]) (fun _ _ => Iff.rfl)
      rw [hf.eval _ hd,hg.eval _ hd]
      unfold xRead yRead
      rw [hread,hread]
    · funext b
      apply propext
      exact ⟨fun h => (hd (hf.live _ _ h)).elim,fun h => (hd (hg.live _ _ h)).elim⟩

theorem model_unique (hk : Down keep) (hf : Local keep table f) : f=model keep table :=
  local_unique hf (model_local hk table)

def before (f : Board ι) (b : ι) : Word :=
  fun n => ∀ m, 0<m → m<n → ¬f m b

theorem before_down (f : Board ι) (b : ι) : Down (before f b) := by
  intro x y hxy h m hm hmx
  exact h m hm (by omega)

theorem before_eq_guard {v : Word} (hv : ∀ m, v m ↔ 0<m) (b : ι) :
    before f b = guardFrom (fun m => f m b) v := by
  funext n
  apply propext
  constructor
  · rintro h ⟨x,y,hx,hy,he,hx',_⟩
    exact h x hx (by omega) hx'
  · intro h m hm hlt hh
    exact h ⟨m,n-m,hm,by omega,by omega,hh,(hv _).mpr (by omega)⟩

/-- At every still-enabled heap, both exponents of every grid point are
enabled. No report can destroy the cell which made it. -/
theorem model_at_kept (hk : Down keep) (hn : keep n) :
    model keep table n = model allOn table n := by
  have hd : domain keep n ↔ domain allOn n := by
    rw [domain_all]
    constructor
    · exact domain_full
    · rintro ⟨i,j,rfl⟩
      apply domain_site.mpr
      have hi : 0<(16:Nat)^i := Nat.pow_pos (by decide)
      have hj : 0<(16:Nat)^j := Nat.pow_pos (by decide)
      unfold site at hn
      exact ⟨hk (by omega) hn,hk (by omega) hn⟩
  funext b
  exact propext (and_congr hd Iff.rfl)

theorem model_sub {b : ι} (h : model keep table n b) : model allOn table n b :=
  ⟨domain_all.mpr (domain_full h.1),h.2⟩

def stopped (rule : Table ι) (b : ι) : Board ι :=
  model (before (model allOn rule) b) rule

/-- The guard calculated from the stopped output is exactly the one used
to construct it. Strong induction excludes an artificial earliest shutdown. -/
theorem stopped_before (rule : Table ι) (b : ι) :
    before (stopped rule b) b = before (model allOn rule) b := by
  funext n
  apply propext
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro h m hm hlt hfull
      have hm' := (ih m hlt).mp (before_down _ _ (Nat.le_of_lt hlt) h)
      have he : stopped rule b m = model allOn rule m :=
        model_at_kept (before_down _ b) hm'
      exact h m hm hlt (by rwa [he])
    · intro h m hm hlt hstop
      exact h m hm hlt (model_sub hstop)

/-- Existence of a self-consistent board for every local truth table. -/
theorem stopped_law {v : Word} (hv : ∀ m, v m ↔ 0<m) (rule : Table ι) (b : ι) :
    Local (guardFrom (fun m => stopped rule b m b) v) rule (stopped rule b) := by
  rw [←before_eq_guard hv,stopped_before]
  exact model_local (before_down _ _) _

/-- No second solution can be obtained by choosing a different history. -/
theorem stopped_unique {v : Word} (hv : ∀ m, v m ↔ 0<m) (b : ι)
    (hf : Local (guardFrom (fun m => f m b) v) table f) :
    f = stopped table b := by
  rw [←before_eq_guard hv] at hf
  have he := model_unique (before_down f b) hf
  have hg : before f b = before (model allOn table) b := by
    funext n
    apply propext
    constructor
    · intro h m hm hlt hfull
      have hkeep := before_down _ _ (Nat.le_of_lt hlt) h
      have hm' : f m = model allOn table m :=
        (congrFun he m).trans (model_at_kept (before_down f b) hkeep)
      exact h m hm hlt (by rwa [hm'])
    · intro h m hm hlt hf'
      exact h m hm hlt (model_sub ((congrFun he m) ▸ hf'))
  exact he.trans (congrArg (fun k => model k table) hg)

theorem reports_iff (rule : Table ι) (b : ι) :
    (∃ n, stopped rule b n b) ↔ (∃ n, model allOn rule n b) := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,model_sub h⟩
  · rintro ⟨n,h⟩
    by_cases hx : ∃ m, stopped rule b m b
    · exact hx
    have hn : before (stopped rule b) b n := fun m _ _ hh => hx ⟨m,hh⟩
    rw [stopped_before] at hn
    exact ⟨n,by unfold stopped; rwa [model_at_kept (before_down _ b) hn]⟩

theorem stopped_no_report {b : ι} (hr : ∀ n, ¬model allOn table n b) :
    stopped table b = model allOn table := by
  have h : before (model allOn table) b = allOn := by
    funext n
    exact propext ⟨fun _ => True.intro, fun _ m _ _ => hr m⟩
  unfold stopped
  rw [h]

theorem stopped_first_report {b : ι} (h : model allOn table z b)
    (hmin : ∀ n, model allOn table n b → z≤n) :
    stopped table b = model (through z) table := by
  have hz : 0<z := by
    obtain ⟨i,j,rfl⟩ := domain_full h.1
    exact site_pos i j
  have he : before (model allOn table) b = through z := by
    rw [before_eq_guard (v:=fun n => 0<n) (fun _ => Iff.rfl)]
    exact guard_cut (fun _ => Iff.rfl) hz h (fun n _ => hmin n)
  unfold stopped
  rw [he]

def line₀ (n : Nat) := n%2=1
def line₁ (n : Nat) := 0<n ∧ n%2=0

theorem lines_exist : LineLaws line₀ line₁ where
  left n := by
    cases n <;> simp [line₀,line₁,← and_assoc] <;> omega
  right n := by
    cases n <;> simp [line₀,line₁,← and_assoc] <;> omega

def carrier (n : Nat) := line₀ n ∨ line₁ n

theorem carrier_exact (n : Nat) : carrier n ↔ 0<n :=
  dense_carrier (v:=carrier) lines_exist (fun _ => Iff.rfl) n

def boardGuard (f : Board ι) (b : ι) := guardFrom (fun m => f m b) carrier

/-- Existence jointly with both clocks; only the cell rule is supplied.
The board is not a guessed externally initialized tape. -/
theorem board_and_clocks (rule : Table ι) (b : ι) :
    ∃ (f : Board ι) (c d : Trace),
      Local (boardGuard f b) rule f ∧
      Laws 1 (boardGuard f b) c ∧ Laws 15 (boardGuard f b) d ∧
      ((∃ n, f n b) ↔ ∃ n, model allOn rule n b) := by
  have hk : Down (boardGuard (stopped rule b) b) := by
    unfold boardGuard
    rw [←before_eq_guard carrier_exact]
    exact before_down _ _
  exact ⟨stopped rule b,solution 1 _,solution 15 _,
    stopped_law carrier_exact _ _,solution_laws (by decide) (by decide) hk,
    solution_laws (by decide) (by decide) hk,reports_iff _ _⟩

theorem no_report_main {b : ι} {t : Trace}
    (h : ∀ n, ¬model allOn table n b)
    (hf : Local (boardGuard f b) table f)
    (hl : Laws 1 (boardGuard f b) t) (n : Nat) (j : Bool) :
    (t.first p0 j n ∨ t.second p0 j n) ↔ ClockSupport n := by
  have he := (stopped_unique carrier_exact b hf).trans (stopped_no_report h)
  have hk : boardGuard f b = allOn := by
    rw [he]; exact guard_all fun m _ => h m
  rw [hk] at hl
  exact uninterrupted_main hl n j

theorem report_cut {b : ι} (h : model allOn table z b)
    (hmin : ∀ n, model allOn table n b → z≤n)
    (hf : Local (boardGuard f b) table f) :
    boardGuard f b = through z := by
  have he := (stopped_unique carrier_exact b hf).trans (stopped_first_report h hmin)
  rw [he]
  exact cutoff_consistent (model_local down_allOn table)
    (model_local (down_through z) table) carrier_exact b h hmin

end StopOctal.Grid
