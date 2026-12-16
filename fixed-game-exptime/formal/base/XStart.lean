import XRules

/-! The ordinary start for the first two pages, with the distinguished
column already incorporated in the even first-page mask. -/
namespace FixedOctal.Start
open StopOctal

structure Caps (G : Rules) (R : Nat) (M : Nat → Bool) : Prop where
  many : 4≤R
  even : R%2=0
  on_even : ∀ n,M n=true → n%2=0
  zero2 : M 2=false
  two4 : M 4=true
  whole : ∀ d,d≤2*R →
    (allow G 0 d ↔ 0<d ∧ d≤R ∧ (d%2=1 ∨ M d=true))
  unary : ∀ d,d≤2*R →
    (allow G 1 d ↔ (0<d ∧ d<2*R ∧ d%2=1) ∨ d=R)
  no_split : ∀ d,d≤2*R → ¬allow G 2 d

def first (M : Nat → Bool) (n : Nat) : Nat :=
  if n%2=1 then 1 else if M n then 2 else 0

def chart (R : Nat) (M : Nat → Bool) (n : Nat) : Nat :=
  if n=0 then 0 else if n≤R then first M n else
  if n%2=1 then 3 else if M (n-R) then 0 else 2

variable {G : Rules} {R : Nat} {M : Nat → Bool} (a : Caps G R M)

theorem parity (R : Nat) (M : Nat → Bool) (n : Nat) : chart R M n%2=n%2 := by
  unfold chart first
  repeat' split
  all_goals omega

theorem first_page {n : Nat} (pos : 0<n) (h : n≤R) : chart R M n=first M n := by
  simp [chart,show n≠0 by omega,h]

namespace Caps
include a

theorem odd_one : chart R M 1=1 := by
  rw [first_page (by decide) (by have := a.many;omega)]
  simp [first]

theorem start_two : chart R M 2=0 := by
  rw [first_page (by decide) (by have := a.many;omega)]
  simp [first,a.zero2]

theorem start_four : chart R M 4=2 := by
  rw [first_page (by decide) a.many]
  simp [first,a.two4]

theorem page_alt {n : Nat} (p : R<n) (t : n≤2*R) :
    chart R M n≠chart R M (n-R) := by
  have z := a.even
  have q : 0<n-R := by omega
  have h : n-R≤R := by omega
  rw [first_page q h]
  unfold chart first
  have e : (n-R)%2=n%2 := by omega
  simp only [ite_eq_right (show n≠0 by omega),ite_eq_right (show ¬n≤R by omega),e]
  by_cases k : n%2=1 <;> simp [k] <;> cases M (n-R) <;> decide

theorem odd_step {n x : Nat} (h : n≤2*R) (p : 0<x) (q : x<n) (e : x%2≠n%2) :
    MoveValue G (chart R M) n (chart R M x) := by
  refine .inr (.inl ⟨n-x,?_ ,by omega,?_⟩)
  · exact (a.unary _ (by omega)).mpr (.inl ⟨by omega,by omega,by omega⟩)
  · rw [show n-(n-x)=x by omega]

theorem long_step {n : Nat} (_h : n≤2*R) (p : R<n) :
    MoveValue G (chart R M) n (chart R M (n-R)) :=
  .inr (.inl ⟨R,(a.unary R (by omega)).mpr (.inr rfl),p,rfl⟩)

theorem whole_step {n : Nat} (h : n≤2*R) (p : 0<n) (q : n≤R) (e : n%2=1 ∨ M n=true) :
    MoveValue G (chart R M) n 0 :=
  .inl ⟨(a.whole n h).mpr ⟨p,q,e⟩,rfl⟩

theorem no_hit {n : Nat} (h : n≤2*R) :
    ¬MoveValue G (chart R M) n (chart R M n) := by
  rintro (⟨p,e⟩|⟨d,p,lt,e⟩|⟨d,u,v,p,pu,pv,z,_⟩)
  · obtain ⟨k,l,b⟩ := (a.whole n h).mp p
    rw [first_page k l,first] at e
    rcases b with j|m
    · simp [j] at e
    · have j := a.on_even _ m
      simp [j,m] at e
  · rcases (a.unary d (by omega)).mp p with ⟨_,_,k⟩|rfl
    · have r := congrArg (·%2) e
      rw [parity,parity] at r
      omega
    · exact a.page_alt lt h e
  · exact a.no_split d (by omega) p

theorem every_lower {n z : Nat} (h : n≤2*R) (lt : z<chart R M n) :
    MoveValue G (chart R M) n z := by
  have p : 0<n := by
    by_cases q : n=0
    · subst n;simp [chart] at lt
    · omega
  by_cases j : n≤R
  · rw [first_page p j,first] at lt
    by_cases u : n%2=1
    · rw [ite_eq_left u] at lt
      have e : z=0 := by omega
      subst z;exact a.whole_step h p j (.inl u)
    · rw [ite_eq_right u] at lt
      by_cases k : M n=true
      · rw [ite_eq_left k] at lt
        by_cases g : z=0
        · subst z;exact a.whole_step h p j (.inr k)
        · have v : z=1 := by omega
          subst z
          rw [←a.odd_one]
          exact a.odd_step h (by decide) (by omega) (by omega)
      · rw [ite_eq_right k] at lt
        omega
  · simp only [chart,ite_eq_right (show n≠0 by omega),ite_eq_right j] at lt
    by_cases u : n%2=1
    · rw [ite_eq_left u] at lt
      have large := a.many
      have ev := a.even
      by_cases q : z=0
      · subst z;rw [←a.start_two]
        exact a.odd_step h (by decide) (by omega) (by omega)
      by_cases r : z=2
      · subst z;rw [←a.start_four]
        exact a.odd_step h (by decide) (by omega) (by omega)
      have e : z=chart R M (n-R) := by
        rw [first_page (by omega) (by omega),first,ite_eq_left (by omega : (n-R)%2=1)]
        omega
      rw [e]
      exact a.long_step h (by omega)
    · rw [ite_eq_right u] at lt
      by_cases k : M (n-R)=true
      · rw [ite_eq_left k] at lt
        omega
      rw [ite_eq_right k] at lt
      by_cases q : z=0
      · subst z
        have ev := a.even
        rw [show (0:Nat)=chart R M (n-R) by
          rw [first_page (by omega) (by omega),first,ite_eq_right (by omega : (n-R)%2≠1),ite_eq_right k]]
        exact a.long_step h (by omega)
      have v : z=1 := by omega
      subst z
      rw [←a.odd_one]
      have := a.many
      exact a.odd_step h (by decide) (by omega) (by omega)

theorem ordinary_start (n : Nat) (h : n≤2*R) : game G n=chart R M n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have g : ∀ z, MoveValue G (chart R M) n z ↔ MoveValue G (game G) n z :=
      move_congr G _ _ n (fun j hj => (ih j hj (by omega)).symm)
    have h' : IsMex (MoveValue G (chart R M) n) (chart R M n) :=
      ⟨a.no_hit h,fun z hz => a.every_lower h hz⟩
    exact ((h'.convert g).unique (game_spec G n)).symm

end Caps
end FixedOctal.Start

