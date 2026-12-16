import Rails

namespace StopOctal.One17.Port
open Geo Atom Lane Listed
variable {I : Type}

def lines (w : States I) (v : Nat) : Cell I → Nat → Prop
  | .single (.point (.fill _)),_ => True
  | .single (.point .input),n => n≠v
  | .single (.point (.delay b d)),n => ¬observe w v n (.lag b d)
  | .single (.point (.pos s)),n => observe w v n s
  | .single (.point (.test q)),n => observe w v n=fromBits q
  | .single (.point (.neg b)),n => ¬w b n
  | .single (.point (.state b)),n => w b n
  | .single (.pin t s),n => w (which t s) n
  | .twin t,n => ¬observe w v n (.pair t)

variable {w : States I} {F : Table I} {v n : Nat} {r : I}
  {p : Part I} {x : Cell I} {q : Assignment I}

theorem dark (s : Sense I) : lines w v (negPort s) n ↔ ¬observe w v n s := by
  cases s <;> rfl

theorem mismatch_at (s : Sense I) :
    lines w v (mismatch q s) n ↔ ¬(observe w v n s ↔ fromBits q s) := by
  unfold mismatch
  cases h : q s with
  | false => simp [lines,fromBits,norm,h]
  | true => simp [dark,fromBits,h]

theorem test_row : lines w v (norm (.test q)) n ↔
    ¬∃ y, (∃ s, y=mismatch q s) ∧ lines w v y n := by
  constructor
  · intro he
    change observe w v n=fromBits q at he
    rintro ⟨y,⟨s,rfl⟩,hy⟩
    exact (mismatch_at s).mp hy (Iff.of_eq (congrFun he s))
  · intro h
    change observe w v n=fromBits q
    funext s
    apply propext
    exact Classical.byContradiction fun he => h ⟨_,⟨s,rfl⟩,(mismatch_at s).mpr he⟩

theorem test_output (h : Law F v w) (hn : 0<n) (b : I) :
    lines w v (norm (.neg b)) n ↔
    ¬∃ y, (∃ q, y=norm (.test q) ∧ F (fromBits q) b) ∧ lines w v y n := by
  change (¬w b n) ↔ _
  rw [h n hn b]
  constructor
  · rintro he ⟨y,⟨q,rfl,hq⟩,hy⟩
    change observe w v n=fromBits q at hy
    rw [hy] at he;exact he hq
  · intro he hb
    classical
    let q : Assignment I := fun s => decide (observe w v n s)
    have hq : observe w v n=fromBits q := by funext s;simp [fromBits,q]
    rw [hq] at hb
    exact he ⟨_,⟨q,rfl,hb⟩,hq⟩

def RouteIn (F : Table I) (w : States I) (v n : Nat) (x : Cell I) :=
  ∃ y j l, edge F y x l ∧ 1≤j ∧ j+l=n ∧ lines w v y j

def correct (F : Table I) (w : States I) (v n : Nat) (x : Cell I) :=
  lines w v x n ↔ ¬(x=norm .input ∧ n=v) ∧ ¬RouteIn F w v n x ∧
    ¬Net.PairIn (lines w v) x n

theorem noPair (p : Part I) : ¬Net.PairIn (lines w v) (.single p) n := by
  rintro ⟨_,_,_,he,_⟩;contradiction

theorem combinational (hn : 0<n) (hp : p≠.point .input) (r : Cell I → Prop)
    (he : ∀ y l, edge F y (.single p) l ↔ r y ∧ l=0)
    (hv : lines w v (.single p) n ↔ ¬∃ y, r y ∧ lines w v y n) :
    correct F w v n (.single p) := by
  have hq : RouteIn F w v n (.single p) ↔ ∃ y, r y ∧ lines w v y n := by
    constructor
    · rintro ⟨y,j,l,hed,_,hle,hval⟩
      obtain ⟨hr,rfl⟩ := (he y l).mp hed
      rw [Nat.add_zero] at hle;subst j
      exact ⟨y,hr,hval⟩
    · rintro ⟨y,hr,hv'⟩
      exact ⟨y,n,0,(he y 0).mpr ⟨hr,rfl⟩,hn,rfl,hv'⟩
  simp only [correct,hq,norm,Lane.single.injEq,hp,false_and,not_false_eq_true,
    true_and,noPair,and_true,hv]

theorem invert (hn : 0<n) (hp : p≠.point .input) (b : Cell I)
    (he : ∀ y l, edge F y (.single p) l ↔ y=b ∧ l=0)
    (hv : lines w v (.single p) n ↔ ¬lines w v b n) :
    correct F w v n (.single p) :=
  combinational hn hp (·=b) he (by simpa using hv)

end StopOctal.One17.Port
