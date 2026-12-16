import MovingLattice

/-! The actual logical register index and Boolean truth function.
Only finite data (a local rule and label tests) occur in the table.
The 15·51 filter has its own seed, formed by (3+4)+(4+4). -/
namespace Moving.Lattice
open Moving.Early Moving.Frame Moving.PowFilter

inductive Key (α : Type) where
  | src : Reader.Key → Key α
  | always | seven | eight | start | offer
  | pos : Fin 4 → Key α
  | bad : Fin 4 → Key α
  | cell : α → Key α
  | out : Fin 3 → Key α

variable {α : Type} {L n : Nat}
abbrev Flags (α : Type) := Fin 3 → α → Prop
abbrev Pins (α : Type) := Port (Key α) Bool → Prop

def keys (l : List α) : List (Key α) :=
  Reader.keys.map .src ++ [.always,.seven,.eight,.start,.offer] ++
  (List.finRange 4).map .pos ++ (List.finRange 4).map .bad ++
  l.map .cell ++ (List.finRange 3).map .out

theorem covers {l : List α} (h : Network.Covers l) : Network.Covers (keys l) := by
  intro i
  cases i <;> simp [keys,h _,Reader.covers _]

def query (P : α → Prop) (r : Rule α) (y : Pins α) :=
  y (.add (.src (.pos 0)) (.src (.pos 2))) ∧
  ∃ l m : Option α, (∀ v, y (.add (.cell v) (.pos 0)) ↔ l=some v) ∧
    (∀ v, y (.add (.cell v) (.pos 2)) ↔ m=some v) ∧
    P (r l m (fun u => Reader.table (.lane u) (Reader.rename .src y)))

def attempt (y : Pins α) (i : Fin 4) :=
  y (.add (.pos (Reader.before i)) (.pos (Reader.before i)))

def failed (y : Pins α) (i : Fin 4) :=
  y (.add (.bad (Reader.before i)) (.bad (Reader.before i))) ∨
  (i.val=1 ∧ y (.add .offer .start))

def raw (r : Rule α) (h : Flags α) : System.Table (Key α)
  | .src i => fun y => Reader.table i (Reader.rename .src y)
  | .always => fun _ => True
  | .seven => fun y => y (.add (.src .three) (.src .four))
  | .eight => fun y => y (.add (.src .four) (.src .four))
  | .start => fun y => y (.add .seven .eight)
  | .offer => fun y => attempt y 0
  | .pos i => fun y => (attempt y i ∧ ¬failed y i) ∨ (i.val=0 ∧ y (.add .seven .eight))
  | .bad i => fun y => attempt y i ∧ failed y i
  | .cell v => query (fun x => x=v) r
  | .out j => query (h j) r

def immune : Key α → Prop
  | .src i => i=.bit
  | .always => True
  | _ => False

def table (r : Rule α) (h : Flags α) : System.Table (Key α) :=
  fun k y => (immune k ∨ ¬y (.add (.out 2) .always)) ∧ raw r h k y

theorem embedded (r : Rule α) (h : Flags α) :
    Reader.InTable (table r h) Key.src (.out 2) .always :=
  ⟨fun _ => ⟨Or.inl trivial,trivial⟩,fun _ _ => Iff.rfl⟩

def value (r : Rule α) (h : Flags α) (L : Nat) : Key α → Sig
  | .src i => Reader.value L i
  | .always => fun n => 51≤n
  | .seven => fun n => n=357
  | .eight => fun n => n=408
  | .start => fun n => n=765
  | .offer => T (pure 765) 0
  | .pos i => pure 765 i.val
  | .bad i => mixed 765 i.val
  | .cell v => mark r L (fun x => x=v)
  | .out j => mark r L (h j)

variable {r : Rule α} {h : Flags α}

theorem late (k : Key α) (a : value r h L k n) : 51≤n := by
  have base (i u : Nat) (e : pure 765 i u) : 51≤u := by
    obtain ⟨j,_,rfl⟩ := e
    have := Nat.two_pow_pos j
    unfold atom
    omega
  cases k with
  | src i => exact Reader.late i a
  | always => exact a
  | seven | eight | start => simp only [value] at a;omega
  | pos _ => exact base _ _ a
  | offer =>
    obtain ⟨u,_,hu,_,e⟩ := a
    have := base _ _ hu
    omega
  | bad i =>
    obtain ⟨u,_,_,_,_,e⟩ := a
    have := Nat.two_pow_pos u
    unfold atom at e
    omega
  | cell _ | out _ =>
    obtain ⟨i,j,rfl,_⟩ := a
    exact at_ge i j

def pins (r : Rule α) (h : Flags α) (L n : Nat) := localArg L (value r h L) n

theorem source (r : Rule α) (h : Flags α) (L n : Nat) :
    Reader.rename .src (pins r h L n)=Reader.pins L n := by
  funext p
  cases p with
  | tap d => cases d <;> rfl
  | prev _ | add _ _ => rfl

theorem trim (r : Rule α) (h : Flags α) (L : Nat) (k : Key α) :
    Tail 51 (value r h L k)=value r h L k :=
  funext fun _ => propext ⟨And.right,fun e => ⟨late k e,e⟩⟩

theorem add (i j : Key α) :
    pins r h L n (.add i j) ↔ both (value r h L i) (value r h L j) n := by
  simp only [pins,localArg,trim]

theorem offer_eq (r : Rule α) (h : Flags α) (L n : Nat) (i : Fin 4) :
    attempt (pins r h L n) i ↔ T (pure 765) i.val n :=
  add _ _

theorem failed_eq (r : Rule α) (h : Flags α) (L n : Nat) (i : Fin 4) :
    failed (pins r h L n) i ↔ reject 765 (pure 765) (mixed 765) i.val n := by
  simp only [failed,add,value,Reader.shift,reject]
  exact Iff.rfl

theorem same_option {x y : Option α} (h : ∀ v, x=some v ↔ y=some v) : x=y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v => exact False.elim (Option.not_mem_none v ((h v).mpr rfl))
  | some v => exact ((h v).mp rfl).symm

theorem query_eq (r : Rule α) (h : Flags α) (P : α → Prop) (n : Nat) :
    query P r (pins r h L n) ↔ mark r L P n := by
  have go : pins r h L n (.add (.src (.pos 0)) (.src (.pos 2))) ↔
      ∃ i j, n=site i j := (add _ _).trans grid
  by_cases e : ∃ i j, n=site i j
  · obtain ⟨i,j,rfl⟩ := e
    have a (v : α) : pins r h L (site i j) (.add (.cell v) (.pos 0)) ↔
        left r L i j=some v := (add _ _).trans (horizontal r L v i j)
    have b (v : α) : pins r h L (site i j) (.add (.cell v) (.pos 2)) ↔
        right r L i j=some v := (add _ _).trans (vertical r L v i j)
    have d : (fun u => Reader.table (.lane u)
        (Reader.rename .src (pins r h L (site i j))))=byte L (site i j) := by
      rw [source]
      exact funext fun u => propext (Reader.line _ _ u).symm
    rw [at_mark,recurrence,query,and_iff_right (go.mpr ⟨i,j,rfl⟩),d]
    constructor
    · rintro ⟨l,m,hl,hm,v⟩
      have l' := same_option (fun t => (hl t).symm.trans (a t))
      have m' := same_option (fun t => (hm t).symm.trans (b t))
      rwa [l',m'] at v
    · exact fun v => ⟨_,_,a,b,v⟩
  · exact iff_of_false (fun u => e (go.mp u.1)) (fun ⟨i,j,w,_⟩ => e ⟨i,j,w⟩)

theorem agrees (r : Rule α) (h : Flags α) (hl : 0<L) (hn : 51≤n) (k : Key α) :
    value r h L k n ↔ raw r h k (pins r h L n) := by
  cases k with
  | src i => simp only [raw,source];exact Reader.agrees hl hn i
  | always => exact iff_of_true hn trivial
  | seven | eight | start => simp only [raw,add,value,Reader.value,Reader.singleton]
  | offer => exact (offer_eq _ _ _ _ 0).symm
  | pos i =>
    simp only [value,raw,add,Reader.singleton,offer_eq,failed_eq]
    exact (partition (by decide : 0<765) i.isLt n).1
  | bad i =>
    simp only [value,raw,offer_eq,failed_eq]
    exact (partition (by decide : 0<765) i.isLt n).2
  | cell _ | out _ => simp only [value,raw,query_eq]

theorem solved (r : Rule α) (h : Flags α) (hl : 0<L) :
    System.Logic L (raw r h) (value r h L) :=
  fun i _ => ⟨fun e => ⟨late i e,(agrees r h hl (late i e) i).mp e⟩,
     fun ⟨hn,e⟩ => (agrees r h hl hn i).mpr e⟩

end Moving.Lattice
