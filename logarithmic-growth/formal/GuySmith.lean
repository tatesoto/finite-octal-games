import Octal

/-! Finite certificates for eventual Grundy periodicity. -/
namespace StopOctal

def PeriodFrom {α : Type} (g : Nat → α) (T p : Nat) : Prop :=
  ∀ n, T ≤ n → g n = g (n+p)

def EventuallyPeriodic {α : Type} (g : Nat → α) : Prop :=
  ∃ T p, 0 < p ∧ PeriodFrom g T p

theorem translate_options (R : Rules) (g : Nat → Nat) (T p n : Nat)
    (hT : 0 < T) (hp : 0 < p) (hn : 2*T+p+R.width ≤ n)
    (ih : ∀ m, m < n → T ≤ m → g m = g (m+p)) (z : Nat) :
    MoveValue R g n z ↔ MoveValue R g (n+p) z := by
  constructor
  · rintro (⟨hd,_⟩ | ⟨d,hd,lt,e⟩ | ⟨d,x,y,hd,hx,hy,eq,e⟩)
    · exfalso; have := hd.2.1; omega
    · have hd0 := hd.1
      have hd1 := hd.2.1
      have h := ih (n-d) (by omega) (by omega)
      have q : n-d+p = n+p-d := by omega
      rw [q] at h
      exact .inr (.inl ⟨d,hd,by omega,e.trans h⟩)
    · have hd1 := hd.2.1
      by_cases hxT : T ≤ x
      · rw [ih x (by omega) hxT] at e
        exact .inr (.inr ⟨d,x+p,y,hd,by omega,hy,by omega,e⟩)
      · rw [ih y (by omega) (by omega)] at e
        exact .inr (.inr ⟨d,x,y+p,hd,hx,by omega,by omega,e⟩)
  · rintro (⟨hd,_⟩ | ⟨d,hd,lt,e⟩ | ⟨d,x,y,hd,hx,hy,eq,e⟩)
    · exfalso; have := hd.2.1; omega
    · have hd0 := hd.1
      have hd1 := hd.2.1
      have h := ih (n-d) (by omega) (by omega)
      have q : n-d+p = n+p-d := by omega
      rw [q] at h
      exact .inr (.inl ⟨d,hd,by omega,e.trans h.symm⟩)
    · have hd1 := hd.2.1
      by_cases hxT : T+p ≤ x
      · have h := ih (x-p) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h
        rw [← h] at e
        exact .inr (.inr ⟨d,x-p,y,hd,by omega,hy,by omega,e⟩)
      · have h := ih (y-p) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h
        rw [← h] at e
        exact .inr (.inr ⟨d,x,y-p,hd,hx,by omega,by omega,e⟩)

theorem guy_smith (R : Rules) (T p : Nat) (hT : 0 < T) (hp : 0 < p)
    (h : ∀ n, T ≤ n → n < 2*T+p+R.width → game R n = game R (n+p)) :
    PeriodFrom (game R) T p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hTn
    by_cases hn : n < 2*T+p+R.width
    · exact h n hTn hn
    · have eq := translate_options R (game R) T p n hT hp (by omega) ih
      exact ((game_spec R n).convert eq).unique (game_spec R (n+p))

def checkPeriod (R : Rules) (T p : Nat) : Bool :=
  decide (0 < T ∧ 0 < p) &&
  (List.range (2*T+p+R.width)).all (fun n =>
    decide (T ≤ n → game R n = game R (n+p)))

theorem checkPeriod_iff (R : Rules) (T p : Nat) :
    checkPeriod R T p = true ↔
    0 < T ∧ 0 < p ∧ PeriodFrom (game R) T p := by
  simp only [checkPeriod, Bool.and_eq_true, decide_eq_true_eq,
             List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hT,hp⟩,h⟩
    exact ⟨hT,hp,guy_smith R T p hT hp (fun n a b => h n b a)⟩
  · rintro ⟨hT,hp,h⟩
    exact ⟨⟨hT,hp⟩,fun n _ hn => h n hn⟩

theorem finitely_certifiable (R : Rules) :
    EventuallyPeriodic (game R) ↔ ∃ T p, checkPeriod R T p = true := by
  constructor
  · rintro ⟨T,p,hp,h⟩
    exact ⟨T+1,p,(checkPeriod_iff R (T+1) p).mpr
      ⟨by omega,hp,fun n hn => h n (by omega)⟩⟩
  · rintro ⟨T,p,h⟩
    obtain ⟨_,hp,ht⟩ := (checkPeriod_iff R T p).mp h
    exact ⟨T,p,hp,ht⟩

end StopOctal

