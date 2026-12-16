import Octal

/-! The actual normal-play semantics on lists of heaps. Losing is defined
by well-founded recursion on legal plays, before the XOR calculation.
Zero heaps are harmless: there is no removal of zero tokens. -/
namespace StopOctal.NormalPlay

inductive Replacement (R : Rules) : Nat → List Nat → Prop where
  | take {d} (hd : allow R 0 d) : Replacement R d []
  | keep {d m} (hd : allow R 1 d) (hm : 0<m) : Replacement R (m+d) [m]
  | split {d u v} (hd : allow R 2 d) (hu : 0<u) (hv : 0<v) :
      Replacement R (u+v+d) [u,v]

def Legal (R : Rules) (x y : List Nat) :=
  ∃ pre post n rest, x = pre ++ (n::post) ∧ y = pre ++ rest ++ post ∧
    Replacement R n rest

variable {R : Rules} {x y : List Nat} {n : Nat}

theorem Replacement.smaller (h : Replacement R n y) : y.sum<n := by
  cases h with
  | take hd => exact hd.1
  | keep hd _ | split hd _ _ =>
    have := hd.1
    simp only [List.sum_cons,List.sum_nil]
    omega

theorem Legal.smaller (h : Legal R x y) : y.sum<x.sum := by
  obtain ⟨p,s,n,t,rfl,rfl,hr⟩ := h
  have := hr.smaller
  simp only [List.sum_append,List.sum_cons]
  omega

def losing (R : Rules) (x : List Nat) : Prop :=
  ∀ y : List Nat, (h : Legal R x y) → ¬losing R y
termination_by x.sum
decreasing_by exact h.smaller

theorem losing_iff (R : Rules) (x : List Nat) :
    losing R x ↔ ∀ y, Legal R x y → ¬losing R y := by
  conv => lhs;rw [losing]

def value (R : Rules) : List Nat → Nat
  | [] => 0
  | n::s => game R n ^^^ value R s

theorem value_append (R : Rules) (x y : List Nat) :
    value R (x++y)=value R x ^^^ value R y := by
  induction x with
  | nil => simp [value]
  | cons n x ih => simp [value,ih,Nat.xor_assoc]

theorem replacement_iff (R : Rules) (n z : Nat) :
    MoveValue R (game R) n z ↔ ∃ t, Replacement R n t ∧ value R t=z := by
  constructor
  · rintro (⟨hd,rfl⟩|⟨d,hd,lt,rfl⟩|⟨d,u,v,hd,hu,hv,rfl,rfl⟩)
    · exact ⟨[],.take hd,rfl⟩
    · refine ⟨[n-d],?_,by simp [value]⟩
      have hh := Replacement.keep hd (show 0<n-d by omega)
      rwa [Nat.sub_add_cancel (by omega : d≤n)] at hh
    · exact ⟨[u,v],.split hd hu hv,by simp [value]⟩
  · rintro ⟨t,hr,rfl⟩
    cases hr with
    | take hd => exact .inl ⟨hd,rfl⟩
    | @keep d m hd hm =>
      have := hd.1
      exact .inr (.inl ⟨d,hd,by omega,by simp [value]⟩)
    | @split d u v hd hu hv => exact .inr (.inr ⟨d,u,v,hd,hu,hv,rfl,by simp [value]⟩)

theorem twice (a b : Nat) : a ^^^ b ^^^ b=a := by
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem cancel (a b c : Nat) (h : a ^^^ b=a ^^^ c) : b=c := by
  rw [Nat.xor_comm a b,Nat.xor_comm a c] at h
  exact (twice b a).symm.trans ((congrArg (· ^^^ a) h).trans (twice c a))

theorem last_bit (a b : Nat) : (a ^^^ b)%2=a%2 ^^^ b%2 :=
  Nat.xor_mod_two_pow (n:=1)

/-- Delete the low bit. If the resulting words differ, recurse on
the shorter words. Otherwise only the low bit needs changing. -/
theorem xor_drop (a b z : Nat) (h : z<a ^^^ b) :
    z ^^^ b<a ∨ z ^^^ a<b := by
  by_cases hh : z/2<(a ^^^ b)/2
  · rw [Nat.xor_div_two] at hh
    have h' := xor_drop (a/2) (b/2) (z/2) hh
    rw [←Nat.xor_div_two,←Nat.xor_div_two] at h'
    omega
  · have hm : (a ^^^ b)%2=1 := by omega
    have hz : z%2=0 := by omega
    have he : z/2=(a ^^^ b)/2 := by omega
    rw [last_bit] at hm
    rw [Nat.xor_div_two] at he
    by_cases ha : a%2=0
    · right
      rw [ha,Nat.zero_xor] at hm
      have hd : (z ^^^ a)/2=b/2 := by rw [Nat.xor_div_two,he,Nat.xor_comm (a/2),twice]
      have ht : (z ^^^ a)%2=0 := by rw [last_bit,hz,ha,Nat.xor_zero]
      omega
    · left
      have hb : b%2=0 := by
        apply Classical.byContradiction;intro h'
        rw [show a%2=1 by omega,show b%2=1 by omega,Nat.xor_self] at hm
        contradiction
      have hd : (z ^^^ b)/2=a/2 := by rw [Nat.xor_div_two,he,twice]
      have ht : (z ^^^ b)%2=0 := by rw [last_bit,hz,hb,Nat.xor_zero]
      omega
termination_by a+b
decreasing_by
  have h0 : a≠0 ∨ b≠0 := by
    by_cases ha : a=0
    · right;intro hb;rw [ha,hb,Nat.xor_self] at h;omega
    · exact .inl ha
  omega

theorem Legal.changed (h : Legal R x y) : value R y≠value R x := by
  obtain ⟨p,s,n,t,rfl,rfl,hr⟩ := h
  rw [List.append_assoc,value_append,value_append,value_append,value]
  intro he
  have ht := cancel _ _ _ he
  rw [Nat.xor_comm _ (value R s),Nat.xor_comm (game R n)] at ht
  exact (game_spec R n).1 ((replacement_iff R n _).mpr ⟨t,hr,cancel _ _ _ ht⟩)

theorem Legal.cons (h : Legal R x y) (a : Nat) : Legal R (a::x) (a::y) := by
  obtain ⟨p,s,n,t,rfl,rfl,hr⟩ := h
  exact ⟨a::p,s,n,t,rfl,rfl,hr⟩

theorem smaller_option (R : Rules) (x : List Nat) (z : Nat) (h : z<value R x) :
    ∃ y, Legal R x y ∧ value R y=z := by
  induction x generalizing z with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons n s ih =>
    rcases xor_drop (game R n) (value R s) z h with hk|hk
    · obtain ⟨t,hr,ht⟩ := (replacement_iff R n _).mp ((game_spec R n).2 _ hk)
      exact ⟨t++s,⟨[],s,n,t,rfl,rfl,hr⟩,by rw [value_append,ht,twice]⟩
    · obtain ⟨t,hr,ht⟩ := ih _ hk
      exact ⟨n::t,hr.cons n,by rw [value,ht,Nat.xor_comm (game R n),twice]⟩

theorem position_mex (R : Rules) (x : List Nat) :
    IsMex (fun z => ∃ y, Legal R x y ∧ value R y=z) (value R x) :=
  ⟨fun ⟨_,h,e⟩ => h.changed e,smaller_option R x⟩

theorem zero_iff (R : Rules) (x : List Nat) : losing R x ↔ value R x=0 := by
  rw [losing_iff]
  constructor
  · intro hl
    by_cases h : value R x=0
    · exact h
    obtain ⟨y,hy,he⟩ := smaller_option R x 0 (by omega)
    exact (hl y hy ((zero_iff R y).mpr he)).elim
  · intro he y hy hl
    exact hy.changed (((zero_iff R y).mp hl).trans he.symm)
termination_by x.sum
decreasing_by all_goals exact hy.smaller

theorem single (R : Rules) (n : Nat) : losing R [n] ↔ game R n=0 := by
  rw [zero_iff]
  simp [value]

end StopOctal.NormalPlay
