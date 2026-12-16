import Std

/-! Standard finite normal-play octal rules, from the empty heap.
Only removal amounts d=1,...,width are used. Digit bits 0,1,2 specify
zero, one or two positive remainders. Equal halves are not excluded.
All lists below are executable; no arbitrary initial values are inputs. -/
namespace StopOctal

structure Rules where
  width : Nat
  digit : Nat → Nat

def allow (R : Rules) (k d : Nat) : Prop :=
  0 < d ∧ d ≤ R.width ∧ (R.digit d).testBit k = true

instance (R : Rules) (k d : Nat) : Decidable (allow R k d) := by
  unfold allow
  infer_instance

def MoveValue (R : Rules) (g : Nat → Nat) (n z : Nat) : Prop :=
  (allow R 0 n ∧ z = 0) ∨
  (∃ d, allow R 1 d ∧ d < n ∧ z = g (n-d)) ∨
  (∃ d x y, allow R 2 d ∧ 0 < x ∧ 0 < y ∧ x + y + d = n ∧
             z = (g x ^^^ g y))

def IsMex (S : Nat → Prop) (z : Nat) : Prop :=
  ¬ S z ∧ ∀ w, w < z → S w

theorem IsMex.unique {S : Nat → Prop} {a b : Nat}
    (ha : IsMex S a) (hb : IsMex S b) : a = b := by
  have h1 : ¬ a < b := fun e => ha.1 (hb.2 a e)
  have h2 : ¬ b < a := fun e => hb.1 (ha.2 b e)
  omega

theorem IsMex.convert {S T : Nat → Prop} {z : Nat}
    (h : IsMex S z) (hST : ∀ w, S w ↔ T w) : IsMex T z :=
  ⟨fun e => h.1 ((hST z).mpr e), fun w hw => (hST w).mp (h.2 w hw)⟩

-- Supply the direct constructive instance rather than a generic order instance.
local instance (priority := high) : LawfulBEq Nat where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true (Eq.refl _)

def mexAt (xs : List Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if xs.contains k then mexAt xs (k+1) fuel else k

theorem mexAt_correct (xs : List Nat) (k fuel : Nat)
    (bound : ∀ z ∈ xs, z < k + fuel) :
    mexAt xs k fuel ∉ xs ∧ ∀ z, k ≤ z → z < mexAt xs k fuel → z ∈ xs := by
  induction fuel generalizing k with
  | zero =>
    rw [mexAt]
    constructor
    · intro h; exact Nat.lt_irrefl k (bound k h)
    · intro z hz h; exact False.elim (Nat.not_lt_of_ge hz h)
  | succ fuel ih =>
    rw [mexAt]
    by_cases hk : xs.contains k = true
    · rw [ite_eq_left hk]
      obtain ⟨h1,h2⟩ := ih (k+1) (by intro z h; simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using bound z h)
      refine ⟨h1, ?_⟩
      intro z hz hz'
      by_cases he : z = k
      · exact he ▸ List.contains_iff_mem.mp hk
      · exact h2 z (Nat.lt_of_le_of_ne hz (Ne.symm he)) hz'
    · rw [ite_eq_right hk]
      exact ⟨fun h => hk (List.contains_iff_mem.mpr h), by intro z hz hz'; exact False.elim (Nat.not_lt_of_ge hz hz')⟩

theorem mem_le_sum {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := ih h; omega

def mex (xs : List Nat) : Nat := mexAt xs 0 (xs.sum + 1)

theorem mex_correct (xs : List Nat) : IsMex (fun x => x ∈ xs) (mex xs) := by
  have h := mexAt_correct xs 0 (xs.sum + 1) (by
    intro z hz; have := mem_le_sum hz; omega)
  exact ⟨h.1, fun w => h.2 w (Nat.zero_le w)⟩

def oneIf (P : Prop) [Decidable P] (a : Unit → Nat) : List Nat := if P then [a ()] else []

@[simp] theorem mem_oneIf {P : Prop} [Decidable P] {a : Unit → Nat} {z : Nat} :
    z ∈ oneIf P a ↔ P ∧ z = a () := by
  by_cases hp : P <;> simp [oneIf, hp]

def options (R : Rules) (g : Nat → Nat) (n : Nat) : List Nat :=
  oneIf (allow R 0 n) (fun _ => 0) ++
  ((List.range (R.width+1)).flatMap fun d =>
    oneIf (allow R 1 d ∧ d < n) (fun _ => g (n-d))) ++
  ((List.range (R.width+1)).flatMap fun d =>
     (List.range n).flatMap fun x =>
       oneIf (allow R 2 d ∧ 0 < x ∧ x + d < n) (fun _ => g x ^^^ g (n-d-x)))

theorem options_correct (R : Rules) (g : Nat → Nat) (n z : Nat) :
    z ∈ options R g n ↔ MoveValue R g n z := by
  simp only [options, List.mem_append, mem_oneIf, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((h | ⟨d, _, ⟨hd,lt⟩, e⟩) | ⟨d, _, x, _, ⟨hd,hx,lt⟩, e⟩)
    · exact .inl h
    · exact .inr (.inl ⟨d,hd,lt,e⟩)
    · exact .inr (.inr ⟨d,x,n-d-x,hd,hx,by omega,by omega,e⟩)
  · rintro (h | ⟨d,hd,lt,e⟩ | ⟨d,x,y,hd,hx,hy,eq,e⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨d,Nat.lt_succ_of_le hd.2.1,⟨hd,lt⟩,e⟩)
    · have h' : n-d-x = y := by omega
      exact .inr ⟨d,Nat.lt_succ_of_le hd.2.1,x,by omega,⟨hd,hx,by omega⟩,
        by rw [h']; exact e⟩

theorem move_congr (R : Rules) (g f : Nat → Nat) (n : Nat)
    (h : ∀ m, m < n → g m = f m) (z : Nat) :
    MoveValue R g n z ↔ MoveValue R f n z := by
  have unary (d : Nat) (hd : allow R 1 d) (lt : d < n) : g (n-d) = f (n-d) := by
    have := hd.1
    exact h _ (by omega)
  constructor
  · rintro (a | ⟨d,hd,lt,e⟩ | ⟨d,x,y,hd,hx,hy,eq,e⟩)
    · exact .inl a
    · exact .inr (.inl ⟨d,hd,lt,e.trans (unary d hd lt)⟩)
    · rw [h x (by omega), h y (by omega)] at e
      exact .inr (.inr ⟨d,x,y,hd,hx,hy,eq,e⟩)
  · rintro (a | ⟨d,hd,lt,e⟩ | ⟨d,x,y,hd,hx,hy,eq,e⟩)
    · exact .inl a
    · exact .inr (.inl ⟨d,hd,lt,e.trans (unary d hd lt).symm⟩)
    · rw [← h x (by omega), ← h y (by omega)] at e
      exact .inr (.inr ⟨d,x,y,hd,hx,hy,eq,e⟩)

def game (R : Rules) (n : Nat) : Nat :=
  mex (options R (fun m => if _hm : m < n then game R m else 0) n)
termination_by n

theorem game_spec (R : Rules) (n : Nat) :
    IsMex (MoveValue R (game R) n) (game R n) := by
  let f := fun m => if m < n then game R m else 0
  have hs : ∀ m, m < n → f m = game R m := by intro m h; simp [f,h]
  have eq : game R n = mex (options R f n) := by
    conv => lhs; rw [game]
    simp [f]
  rw [eq]
  exact (mex_correct _).convert fun z =>
    (options_correct R f n z).trans (move_congr R f (game R) n hs z)

@[simp] theorem game_zero (R : Rules) : game R 0 = 0 := by
  apply (game_spec R 0).unique
  constructor
  · rintro (⟨hd,_⟩ | ⟨d,_,lt,_⟩ | ⟨d,x,y,_,hx,hy,eq,_⟩)
    · exact Nat.lt_irrefl 0 hd.1
    · exact Nat.not_lt_zero _ lt
    · omega
  · intro z h; exact False.elim (Nat.not_lt_zero _ h)

theorem game_unique (R : Rules) (f : Nat → Nat)
    (h : ∀ n, IsMex (MoveValue R f n) (f n)) : ∀ n, f n = game R n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact ((h n).convert (move_congr R f (game R) n ih)).unique (game_spec R n)

end StopOctal
