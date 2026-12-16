import SmallRows

/-! The physical port of the fixed-game EXPTIME construction.  Theorem
    small_collision reduces formal contacts to 85 named rows.  This file
    covers relabeling, not the numerical realization or the mex proof. -/
namespace Octal.Binary.Short.Board

inductive Feed where
  | A | D | P | H | G
deriving DecidableEq, Repr

inductive Key where
  | master | final | reserve (j : Bool)
deriving DecidableEq, Repr

inductive Role where
  | fixed (k : Key) | prim | aux
deriving DecidableEq, Repr

inductive Kind where
  | X | Y | T | U | padY
deriving DecidableEq, Repr

/-- Static primitives: all symbols except ordinary nondistinguished X, Y. -/
inductive Symbol where
  | d | Q | M | f (b : Feed) | J | I | ra | rb | rc
  | X (k : Key) | Y (k : Key)
deriving DecidableEq, Repr

/-- For a sum, none means an ordinary primary; some false and some true
    mean master and distinguished primary. The other summand is auxiliary. -/
inductive Shape where
  | Q | N | M | b (t : Feed) | J | I | ra | rb | rc
  | L (t : Feed) | padM | padL (t : Feed)
  | lane (kind : Kind) (role : Role)
  | sum (finalStep : Bool) (source : Option Bool)
  | Z | E (j : Bool) | O (j : Bool)
deriving DecidableEq, Repr

def yKind : Kind → Bool
  | .Y | .U | .padY => true
  | .X | .T => false

def pSlot : Shape → Option Bool
  | .lane k .prim => some (yKind k)
  | .sum _ none => some false
  | _ => none

def aSlot : Shape → Option Bool
  | .lane k .aux => some (yKind k)
  | .sum _ _ => some false
  | _ => none

variable {P A S T : Type}
abbrev Mark (P A : Type) := Row Shape P A

def legal (m : Mark P A) : Prop :=
  m.primary.map Prod.snd = pSlot m.tag ∧ m.auxiliary.map Prod.snd = aSlot m.tag

theorem legal_rekey {f : P → S} {g : A → T} {m : Mark P A} :
    legal (rename f g m) ↔ legal m := by
  simp [legal,rename,rekey,Option.map_map,Function.comp_def]

abbrev Val := Symbol → Int

def laneBase (k : Kind) (r : Role) (v : Val) : Int :=
  let x := match r with | .fixed t => v (.X t) | _ => 0
  let y := match r with | .fixed t => v (.Y t) | _ => 0
  match k with
  | .X => x
  | .Y => y
  | .T => x + v (.f .D) + v .d
  | .U => y + v (.f .D) + v .d
  | .padY => y - v .Q - v .d

def firstInput : Option Bool → Role
  | none => .prim
  | some false => .fixed .master
  | some true => .fixed .final

/-- Formula in the address data, suppressing the two mutable symbols. -/
def core (t : Shape) (v : Val) : Int :=
  match t with
  | .Q | .N => v .Q
  | .M => v .M
  | .b f => v (.f f)
  | .J => v .J
  | .I => v .I
  | .ra => v .ra
  | .rb => v .rb
  | .rc => v .rc
  | .L f => v (.f f) - v .M - v .d
  | .padM => v .M - v .Q - v .d
  | .padL f => v (.f f) - v .M - v .d - v .Q - v .d
  | .lane k r => laneBase k r v
  | .sum finalStep src =>
      laneBase .T (firstInput src) v + laneBase .T .aux v + v .d +
        (if finalStep then v .ra + v .d else 0)
  | .Z => v (.X .final) + v (.f .A) + v .d
  | .E j => laneBase .T (.fixed (.reserve j)) v + v (.f .D) + v .d
  | .O j => laneBase .U (.fixed (.reserve j)) v + v (.f .A) + v .d

def value (v : Val) (p : P → Bool → Int) (a : A → Bool → Int) (r : Mark P A) : Int :=
  core r.tag v + score r.primary p + score r.auxiliary a

def eval (v : Val) (p : P → Bool → Int) (a : A → Bool → Int)
    (L : List (Mark P A)) : Int := (L.map (value v p a)).sum

def hit (k : Int) (L R : List (Mark P A)) : Prop :=
  ∀ v p a, eval v p a L = eval v p a R + k * v .d

private theorem core_zero (t : Shape) : core t (fun _ => 0) = 0 := by
  cases t with
  | lane k r => cases k <;> cases r <;> rfl
  | sum b s => cases b <;> cases s with
    | none => rfl
    | some x => cases x <;> rfl
  | _ => rfl

private theorem expanded (v : Val) (p : P → Bool → Int) (a : A → Bool → Int)
    (L : List (Mark P A)) :
    eval v p a L = (L.map fun x => core x.tag v).sum +
      total Row.primary L p + total Row.auxiliary L a := by
  induction L with
  | nil => simp [eval,total]
  | cons x xs ih =>
    simp only [eval,total,List.map_cons,List.sum_cons] at *
    rw [ih]
    unfold value at *
    omega

private theorem null_total {X Y : Type} (s : X → Option (Y × Bool)) (l : List X) :
    total s l (fun _ _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    cases s x <;> rfl

private theorem null_core (l : List (Mark P A)) :
    (l.map fun x => core x.tag (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,core_zero]; rfl

theorem hit_iff {L R : List (Mark P A)} {k : Int} :
    hit k L R ↔ EqualForm core (fun v => k * v .d) L R := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro v
      simpa only [expanded,null_total,Int.add_zero] using h v (fun _ _ => 0) (fun _ _ => 0)
    · intro p
      simpa only [expanded,null_total,null_core,Int.mul_zero,Int.zero_add,Int.add_zero] using
        h (fun _ => 0) p (fun _ _ => 0)
    · intro a
      simpa only [expanded,null_total,null_core,Int.mul_zero,Int.zero_add,Int.add_zero] using
        h (fun _ => 0) (fun _ _ => 0) a
  · intro h v p a
    rw [expanded,expanded,h.1 v,h.2.1 p,h.2.2 a]
    simp only [Int.add_comm, Int.add_left_comm]


def feeds : List Feed := [.A,.D,.P,.H,.G]
def kinds : List Kind := [.X,.Y,.T,.U,.padY]
def roles : List Role :=
  [.fixed .master,.fixed .final,.fixed (.reserve false),.fixed (.reserve true),.prim,.aux]
def leads : List (Option Bool) := [none,some false,some true]
def shapes : List Shape :=
  [.Q,.N,.M,.J,.I,.ra,.rb,.rc,.padM,.Z,.E false,.E true,.O false,.O true] ++
  feeds.map Shape.b ++ feeds.map Shape.L ++ feeds.map Shape.padL ++
  kinds.flatMap (fun k => roles.map (Shape.lane k)) ++
  leads.map (Shape.sum false) ++ leads.map (Shape.sum true)

theorem all_shapes (x : Shape) : x ∈ shapes := by
  cases x with
  | b t | L t | padL t => cases t <;> decide
  | lane k r =>
    cases r with
    | fixed a =>
      cases a with
      | reserve b => cases b <;> cases k <;> decide
      | _ => cases k <;> decide
    | _ => cases k <;> decide
  | sum b s =>
    cases s with
    | none => cases b <;> decide
    | some c => cases c <;> cases b <;> decide
  | E j | O j => cases j <;> decide
  | _ => decide

def slots : Option Bool → List (Option (Bool × Bool))
  | none => [none]
  | some b => [some (false,b),some (true,b)]

def variants (x : Shape) : List (Mark Bool Bool) :=
  (slots (pSlot x)).flatMap fun p => (slots (aSlot x)).map fun a => ⟨x,p,a⟩

def table : List (Mark Bool Bool) := shapes.flatMap variants

theorem table_size : table.length = 85 := by decide

set_option maxHeartbeats 1000000 in
theorem table_nodup : table.Nodup := by decide

private theorem mem_slots (p : Option (Bool × Bool)) (b : Option Bool) :
    p ∈ slots b ↔ p.map Prod.snd = b := by
  cases p with
  | none => cases b <;> simp [slots]
  | some t =>
    rcases t with ⟨u,v⟩
    cases u <;> cases v <;> cases b <;> simp [slots]

theorem table_spec (m : Mark Bool Bool) : m ∈ table ↔ legal m := by
  rcases m with ⟨t,p,a⟩
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,hq'⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hb,hb'⟩ := List.mem_map.mp hq'
    cases hb'
    exact ⟨(mem_slots _ _).mp hq,(mem_slots _ _).mp hb⟩
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨t,all_shapes t, List.mem_flatMap.mpr ⟨p,(mem_slots _ _).mpr h.1,?_⟩⟩
    exact List.mem_map.mpr ⟨a,(mem_slots _ _).mpr h.2,rfl⟩

theorem on_table {L : List (Mark P A)} (h : ∀ x ∈ L, legal x) (f : P → Bool) (g : A → Bool) :
    ∀ x ∈ L.map (rename f g), x ∈ table := by
  intro x hx
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
  exact (table_spec _).mpr (legal_rekey.mpr (h _ hm))

/-- A compact certificate: both sides of a genuine contact can be renamed
into the eight-slot catalogue, the equality still holds, and applying the
decoders recovers the full lists, including order and repetitions. -/
theorem small_collision [Inhabited P] [Inhabited A] (L R : List (Mark P A)) (k : Int)
    (goodL : ∀ x ∈ L, legal x) (goodR : ∀ x ∈ R, legal x)
    (bound : L.length + R.length ≤ 4) (eq : hit k L R) :
    ∃ s : Local L R,
      (∀ x ∈ L.map (rename s.f s.g), x ∈ table) ∧
      (∀ x ∈ R.map (rename s.f s.g), x ∈ table) ∧
      hit k (L.map (rename s.f s.g)) (R.map (rename s.f s.g)) := by
  obtain ⟨s⟩ := four (hit_iff.mp eq) bound
  exact ⟨s,on_table goodL s.f s.g,on_table goodR s.f s.g,
    hit_iff.mpr ((hit_iff.mp eq).map s.f s.g)⟩

theorem small_request [Inhabited P] [Inhabited A] (L R : List (Mark P A))
    (goodL : ∀ x ∈ L, legal x) (goodR : ∀ x ∈ R, legal x)
    (bound : L.length + R.length ≤ 2) :
    ∃ s : Local L R,
      (∀ x ∈ L.map (rename s.f s.g), x ∈ table) ∧
      (∀ x ∈ R.map (rename s.f s.g), x ∈ table) ∧
      ∀ k, hit k (L.map (rename s.f s.g)) (R.map (rename s.f s.g)) ↔ hit k L R := by
  obtain ⟨s⟩ := two L R bound
  refine ⟨s,on_table goodL s.f s.g,on_table goodR s.f s.g,fun k => ?_⟩
  rw [hit_iff,hit_iff,s.iff_form]

end Octal.Binary.Short.Board

