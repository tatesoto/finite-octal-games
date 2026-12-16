import GuySmith

/-!
Threshold semantics for the extended naturals.  A value contains k precisely
when its size is at least k.  This covers zero and infinity without exception.
A spacing-s packing has gaps >= s+1; at spacing zero it counts ordinary points.
-/
namespace Moving
open StopOctal

structure Count where
  has : Nat → Prop
  zero : has 0
  down : ∀ {i j}, i ≤ j → has j → has i

namespace Count

theorem ext {u v : Count} (h : ∀ i, u.has i ↔ v.has i) : u=v := by
  cases u; cases v
  congr 1
  exact funext (fun i => propext (h i))

def finite (u : Count) := ∃ k, ∀ j, u.has j → j≤k

def of (k : Nat) : Count := ⟨fun j => j≤k,Nat.zero_le _,fun h h' => Nat.le_trans h h'⟩

def add (k : Nat) (u : Count) : Count where
  has j := u.has (j-k)
  zero := by simp [u.zero]
  down := fun h => u.down (Nat.sub_le_sub_right h k)

def sup (f : Nat → Nat) : Count where
  has k := ∃ n, k ≤ f n
  zero := ⟨0,Nat.zero_le _⟩
  down := by rintro i j h ⟨n,hn⟩; exact ⟨n,Nat.le_trans h hn⟩

theorem finite_sup (f : Nat → Nat) : (sup f).finite ↔ ∃ b, ∀ n, f n ≤ b := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun n => h _ ⟨n,Nat.le_refl _⟩⟩
  · rintro ⟨b,h⟩
    exact ⟨b, fun _ ⟨n,hn⟩ => Nat.le_trans hn (h n)⟩

theorem of_finite (k : Nat) : (of k).finite := ⟨k,fun _ h => h⟩

theorem has_all {u : Count} (h : ¬u.finite) (k : Nat) : u.has k := by
  apply Classical.byContradiction
  intro h'
  exact h ⟨k,fun i hi => Nat.le_of_not_lt fun hlt => h' (u.down (Nat.le_of_lt hlt) hi)⟩

theorem attained {u : Count} (h : u.finite) : ∃ k, u = of k := by
  obtain ⟨b,hb⟩ := h
  induction b with
  | zero => exact ⟨0,ext (fun i => ⟨hb i,fun hi => u.down hi u.zero⟩)⟩
  | succ b ih =>
    by_cases e : u.has (b+1)
    · exact ⟨b+1,ext (fun i => ⟨hb i,fun hi => u.down hi e⟩)⟩
    · exact ih (fun i hi => by
        have hne : i ≠ b+1 := fun q => e (q ▸ hi)
        have := hb i hi
        omega)

theorem add_finite (k : Nat) (u : Count) : (add k u).finite ↔ u.finite := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun j hj => ?_⟩
    have h' : u.has (j-k) := u.down (Nat.sub_le _ _) hj
    exact h j h'
  · rintro ⟨b,h⟩
    refine ⟨k+b,fun j hj => ?_⟩
    have := h (j-k) hj
    omega

end Count

def Spaced (s k : Nat) (f : Nat → Nat) :=
  ∀ i j, i<j → j<k → f i+s < f j

def packing (s : Nat) (P : Nat → Prop) : Count where
  has k := ∃ f : Nat → Nat, (∀ i, i<k → P (f i)) ∧ Spaced s k f
  zero := ⟨id,by intro i hi; omega,by intro i j _ hj; omega⟩
  down := by
    rintro i j hij ⟨f,hf,hs⟩
    exact ⟨f,fun x hx => hf x (by omega),fun a b hab hb => hs a b hab (by omega)⟩

abbrev size (P : Nat → Prop) := packing 0 P
abbrev Tail (T : Nat) (P : Nat → Prop) := fun n => T ≤ n ∧ P n
abbrev Window (a N : Nat) (P : Nat → Prop) := fun n => a ≤ n ∧ n < a+N ∧ P n

theorem Spaced.growth {s k : Nat} {f : Nat → Nat} (h : Spaced s k f)
    (i : Nat) (hi : i<k) : i ≤ f i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := h i (i+1) (by omega) hi
    have := ih (by omega)
    omega

theorem packing_mono {s : Nat} {P Q : Nat → Prop} (h : ∀ n, P n → Q n)
    {k : Nat} (hk : (packing s P).has k) : (packing s Q).has k := by
  obtain ⟨f,hf,hs⟩ := hk
  exact ⟨f,fun i hi => h _ (hf i hi),hs⟩

theorem packing_finite (s : Nat) (P : Nat → Prop) :
    (packing s P).finite ↔ ∃ a, ∀ n, a≤n → ¬P n := by
  constructor
  · rintro ⟨b,hb⟩
    by_cases done : ∃ a, ∀ n, a≤n → ¬P n
    · exact done
    exfalso
    have ha (a : Nat) : ∃ n, a≤n ∧ P n := by
      apply Classical.byContradiction
      exact fun h => done ⟨a,fun n h1 h2 => h ⟨n,h1,h2⟩⟩
    let pick (a : Nat) := Classical.choose (ha a)
    have good (a : Nat) : a≤pick a ∧ P (pick a) := Classical.choose_spec (ha a)
    let f : Nat → Nat := Nat.rec (motive := fun _ => Nat) (pick 0)
      (fun _ u => pick (u+s+1))
    have hf (i : Nat) : P (f i) := by
      cases i with
      | zero => exact (good 0).2
      | succ i => exact (good (f i+s+1)).2
    have hs (j : Nat) : ∀ i, i<j → f i+s < f j := by
      induction j with
      | zero => intro i hi; omega
      | succ j ih =>
        intro i hi
        have h1 : f j+s < f (j+1) := (good (f j+s+1)).1
        by_cases q : i=j
        · exact q.symm ▸ h1
        · have := ih i (by omega)
          omega
    exact Nat.not_succ_le_self b (hb (b+1) ⟨f,fun i _ => hf i,fun i j h _ => hs j i h⟩)
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rintro k ⟨f,hf,hs⟩
    apply Nat.le_of_not_lt
    exact fun h => ha _ (hs.growth a h) (hf a h)

theorem tail_finite (s T : Nat) (P : Nat → Prop) :
    (packing s (Tail T P)).finite ↔ (packing s P).finite := by
  rw [packing_finite,packing_finite]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a+T,fun n hn hp => h n (by omega) ⟨by omega,hp⟩⟩
  · rintro ⟨a,h⟩
    exact ⟨a,fun n hn hp => h n hn hp.2⟩

def Sparse (P : Nat → Prop) : Prop :=
  ∀ a N k : Nat, 1≤N → 0<k → (size (Window a N P)).has k → 16^(k-1) ≤ N+1

def Per {α : Type} (g : Nat → α) (p : Nat) := 0<p ∧ ∃ t, PeriodFrom g t p
def Least {α : Type} (g : Nat → α) (p : Nat) :=
  Per g p ∧ ∀ q, Per g q → p≤q
abbrev EP {α : Type} (f : Nat → α) := EventuallyPeriodic f

theorem ep_iff {α : Type} {g : Nat → α} : EP g ↔ ∃ p, Per g p := by
  constructor
  · rintro ⟨t,p,hp,h⟩; exact ⟨p,hp,t,h⟩
  · rintro ⟨p,hp,t,h⟩; exact ⟨t,p,hp,h⟩

theorem period_multiple {α : Type} {g : Nat → α} {t p : Nat}
    (h : PeriodFrom g t p) (n : Nat) (hn : t≤n) (i : Nat) : g n=g (n+i*p) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (h _ (by omega))

private theorem pow16 (i : Nat) : (i+1)*(i+1) ≤ 16^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul_right 16 ih
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢
    omega

theorem Sparse.finite_of_ep {P : Nat → Prop} (h : Sparse P) (he : EP P) :
    (size P).finite := by
  obtain ⟨t,p,hp,hper⟩ := he
  rw [packing_finite]
  refine ⟨t,?_⟩
  intro n hn ha
  have hi : (size (Window n (p*p+1) P)).has (p+1) := by
    refine ⟨fun i => n+i*p,?_,?_⟩
    · intro i hlt
      have := Nat.mul_le_mul_right p (show i≤p by omega)
      exact ⟨by dsimp only; omega,by dsimp only; omega,(period_multiple hper n hn i) ▸ ha⟩
    · intro i j hij _
      have := Nat.mul_lt_mul_of_pos_right hij hp
      dsimp only
      omega
  have hu := h n (p*p+1) (p+1) (by omega) (by omega) hi
  rw [Nat.add_sub_cancel] at hu
  have hl := pow16 p
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hl
  omega

end Moving
