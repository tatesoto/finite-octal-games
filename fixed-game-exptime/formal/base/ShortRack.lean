import ShortRails

/-! Routing a finite acyclic-by-time NOR table. The index type may be
arbitrary as long as its elements have distinct ordered physical seats.
Each node has a paired auxiliary copy, so every sum is available. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing.Numerical

structure Rack (w : Nat) (I : Type) where
  seat : I → P w
  inj : ∀ i j,seat i=seat j → i=j
  zero : I
  switch : I
  inverted : I
  pulse : Nat → I → Prop
  arrow : I → I → Prop
  join : I → I → I → Prop
  order : ∀ i j,arrow i j → (seat i).val < (seat j).val
  bounded : ∀ u i,pulse u i → u≤1

namespace Rack

variable {w : Nat} {I : Type} (D : Rack w I)

def source (i : I) : Port w := .prim (D.seat i)

def liftSeat (p : P w) : A w := ⟨p.val,by omega⟩
def copy (i : I) : A w := liftSeat (D.seat i)
def spare (w : Nat) : A w := ⟨w+4,by omega⟩

def owner : Port w → Port w
  | .key (.reserve _) => D.source D.zero
  | .aux j => if h : j.val<w+4 then .prim ⟨j.val,h⟩ else .aux j
  | i => i

theorem copy_owner (i : I) : D.owner (.aux (D.copy i))=D.source i := by
  rw [owner,dite_eq_left (show (D.copy i).val<w+4 from (D.seat i).isLt)]
  rfl

theorem spare_owner : D.owner (.aux (spare w))=.aux (spare w) := by
  rw [owner,dite_eq_right (by simp [spare])]

theorem ordinary_owner (t : Port w) (h : t≠.key .master) :
    ordinary w (D.owner t)=true ∧ index w (D.owner t)≤index w t := by
  cases t with
  | key k =>
    cases k with
    | master => contradiction
    | final => exact ⟨rfl,Nat.le_refl _⟩
    | reserve j =>
      refine ⟨rfl,?_⟩
      simp only [owner,source,index,pNum,n₀]; split <;> omega
  | aux j =>
    rw [owner]
    split
    · refine ⟨rfl,?_⟩
      simp only [index,pNum,aNum];split <;> omega
    · exact ⟨rfl,Nat.le_refl _⟩
  | prim i => exact ⟨rfl,Nat.le_refl _⟩

theorem before {i j : I} (a : D.arrow i j) :
    index w (D.source i)<index w (D.source j) := by
  have h := D.order i j a
  simp only [source,index,pNum]
  split <;> split <;> omega

theorem before_out (i : I) : index w (D.source i)<index w (.key .final) := by
  simp only [source,index,pNum,n₀]
  split <;> omega

/-- Only the primary gates receive data. Two kinds of support remain:
inverting the chosen output and holding both reserve rows false. -/
def feed (s t : Port w) (u : Nat) : Prop :=
  (∃ x, t=D.source x ∧
    ((s=.key .master ∧ D.pulse u x) ∨ (∃ y,s=D.source y ∧ u=0 ∧ D.arrow y x))) ∨
  (t=.key .final ∧ s=D.source D.inverted ∧ u=0) ∨
  (∃ j, t=.key (.reserve j) ∧ s=.key .master ∧ u=0)

def sums (s : Port w) (j : A w) (t : Port w) : Prop :=
  ∃ x y z,t=D.source x ∧ s=D.source y ∧ j=D.copy z ∧ D.join y z x

def pins : CircuitPins w where
  take s t := t≠.key .master ∧ s=D.owner t
  fire := D.feed
  add := D.sums
  take_ok s t e := by
    obtain ⟨h,rfl⟩ := e
    obtain ⟨a,b⟩ := D.ordinary_owner t h
    exact ⟨a,h,b⟩
  fire_ok s t u h := by
    have o := origin_size w
    rcases h with ⟨x,rfl,⟨rfl,a⟩|⟨y,rfl,rfl,a⟩⟩|⟨rfl,rfl,rfl⟩|⟨j,rfl,rfl,rfl⟩
    · have := D.bounded u x a
      exact ⟨rfl,(by intro e;cases e),.inl rfl,by omega⟩
    · exact ⟨rfl,(by intro e;cases e),.inr (D.before a),by omega⟩
    · exact ⟨rfl,(by intro e;cases e),.inr (D.before_out _),by omega⟩
    · exact ⟨rfl,(by intro e;cases e),.inl rfl,by omega⟩
  add_ok s j t h := by
    obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := h
    exact ⟨rfl,by intro e;cases e⟩

def clock (τ : Nat) (h : 32≤τ) : Clock w :=
  ⟨D.source D.switch,τ,(by intro e;cases e),h⟩

variable (p : I → Nat → Prop)

def y : Port w → Nat → Prop
  | .prim i,n => ∀ j : I,D.seat j=i → p j n
  | .key .final,n => ¬p D.inverted n
  | .key (.reserve _),_ => False
  | _,_ => True

def x (s : Port w) := D.y p (D.owner s)

theorem y_source (i : I) (n : Nat) : D.y p (D.source i) n ↔ p i n := by
  constructor
  · exact fun q => q i rfl
  · intro h j hj
    exact (D.inj _ _ hj).symm ▸ h

theorem x_source (i : I) (n : Nat) : D.x p (D.source i) n ↔ p i n :=
  D.y_source p i n

theorem x_copy (i : I) (n : Nat) : D.x p (.aux (D.copy i)) n ↔ p i n := by
  rw [x,D.copy_owner,D.y_source]

noncomputable def signals := Rails.signals (D.x p) (D.y p)

theorem run (off : ∀ n,¬p D.zero n) : Run (D.signals p) := by
  apply Rails.run
  · intro n; trivial
  · intro j n
    exact fun h => off n ((D.y_source p D.zero n).mp h)
  · intro j n h;exact h
  · refine ⟨spare w,?_⟩
    rw [x,D.spare_owner];trivial

theorem output (n : Nat) : (D.signals p).on (outputSite w) n=true ↔ ¬p D.inverted n :=
  Rails.onZ (D.x p) (D.y p) n


def Sum (a : Nat) (f g : Nat → Prop) (n : Nat) :=
  ∃ i j : Nat,i+j+a=n ∧ f i ∧ g j

def data (i : I) (n : Nat) :=
  (∃ u,D.pulse u i ∧ u≤n) ∨ (∃ j,D.arrow j i ∧ p j n) ∨
    ∃ j k,D.join j k i ∧ Sum (origin w).toNat (p j) (p k) n

theorem copy_ok (t : Port w) (n : Nat) (h : t≠.key .master) :
    (D.signals p).bit (lane w .X t) n=true ↔ D.pins.copyInput (D.signals p) t n := by
  rw [signals,Rails.bx]
  constructor
  · intro v
    exact ⟨D.owner t,⟨h,rfl⟩,(Rails.onU _ _ _ _).mpr v⟩
  · rintro ⟨s,hs,v⟩
    obtain ⟨_,rfl⟩ := hs
    exact (Rails.onU (D.x p) (D.y p) (D.owner t) n).mp v

theorem sum_on (i j : I) (n : Nat) :
    (D.signals p).on (joinSite w (D.source i) (D.copy j)) n=true ↔
      ∃ h l : Nat,h+l=n ∧ p i h ∧ p j l := by
  rw [signals,Rails.onB _ _ _ _ _ rfl]
  simp only [cross,D.x_source,D.x_copy]

theorem direct_on (i : I) (n : Nat) :
    (D.signals p).on (lane w .T (D.source i)) n=true ↔ p i n :=
  (Rails.onT (D.x p) (D.y p) _ _).trans (D.x_source p i n)

theorem gate_iff (t : Port w) (n : Nat) :
    D.pins.gateInput (D.signals p) t n ↔
    (∃ i,t=D.source i ∧ D.data p i n) ∨
    (t=.key .final ∧ p D.inverted n) ∨ (∃ j,t=.key (.reserve j)) := by
  constructor
  · rintro (⟨s,u,k,h,e,v⟩|⟨s,j,k,h,e,v⟩)
    · change D.feed s t u at h
      rcases h with ⟨i,ht,⟨rfl,a⟩|⟨j,rfl,rfl,a⟩⟩|⟨rfl,rfl,rfl⟩|⟨j,rfl,rfl,rfl⟩
      · exact .inl ⟨i,ht,.inl ⟨u,a,by omega⟩⟩
      · have q := v.resolve_left (by intro g;cases g)
        rw [Nat.add_zero] at e
        subst k
        exact .inl ⟨i,ht,.inr (.inl ⟨j,a,(D.direct_on p j _).mp q⟩)⟩
      · have q := v.resolve_left (by intro g;cases g)
        rw [Nat.add_zero] at e
        subst k
        exact .inr (.inl ⟨rfl,(D.direct_on p D.inverted _).mp q⟩)
      · exact .inr (.inr ⟨j,rfl⟩)
    · obtain ⟨i,q,r,rfl,rfl,rfl,edge⟩ := h
      obtain ⟨a,b,o,ha,hb⟩ := (D.sum_on p q r k).mp v
      exact .inl ⟨i,rfl,.inr (.inr ⟨q,r,edge,a,b,by omega,ha,hb⟩)⟩
  · rintro (⟨i,rfl,⟨u,g,m⟩|⟨j,g,a⟩|⟨j,k,g,h,l,e,r,t⟩⟩|⟨rfl,g⟩|⟨j,rfl⟩)
    · exact .inl ⟨.key .master,u,n-u,.inl ⟨i,rfl,.inl ⟨rfl,g⟩⟩,by omega,.inl rfl⟩
    · exact .inl ⟨D.source j,0,n,.inl ⟨i,rfl,.inr ⟨j,rfl,rfl,g⟩⟩,rfl,
        .inr ((D.direct_on p j n).mpr a)⟩
    · exact .inr ⟨D.source j,D.copy k,h+l,⟨i,j,k,rfl,rfl,rfl,g⟩,e,
        (D.sum_on p _ _ _).mpr ⟨h,l,rfl,r,t⟩⟩
    · exact .inl ⟨D.source D.inverted,0,n,.inr (.inl ⟨rfl,rfl,rfl⟩),rfl,
        .inr ((D.direct_on p _ n).mpr g)⟩
    · exact .inl ⟨.key .master,0,n,.inr (.inr ⟨j,rfl,rfl,rfl⟩),rfl,.inl rfl⟩

def Law (τ : Nat) (b : Bool) : Prop :=
  ∀ i n, ¬p i n ↔ D.data p i n ∨
    (b=true ∧ i=D.switch ∧ (τ-1)*(origin w).toNat≤n)

theorem flow (τ : Nat) (hτ : 32≤τ) (b : Bool) (ok : D.Law p τ b) :
    Flow (D.pins.board (D.clock τ hτ) b) (D.signals p) := by
  apply CircuitPins.clock_flow
  · exact D.copy_ok p
  · intro t n nt
    rw [D.gate_iff]
    unfold signals
    rw [Rails.byOff]
    change (¬D.y p t n) ↔ _ ∨ (b=true ∧ t=D.source D.switch ∧ (τ-1)*(origin w).toNat≤n)
    cases t with
    | aux j => simp [y,source]
    | key k =>
      cases k with
      | master => contradiction
      | _ => simp [y,source]
    | prim j =>
      simp only [y,source,Port.prim.injEq,reduceCtorEq,
        false_and,exists_const,or_false]
      constructor
      · intro g
        by_cases v : ∃ i, D.seat i=j
        · obtain ⟨i,rfl⟩ := v
          have d : ¬p i n := fun hi => g ((D.y_source p i n).mpr hi)
          rcases (ok i n).mp d with k|⟨z,rfl,r⟩
          · exact .inl ⟨i,rfl,k⟩
          · exact .inr ⟨z,rfl,r⟩
        · exact False.elim (g fun i e => False.elim (v ⟨i,e⟩))
      · rintro (⟨i,rfl,g⟩|⟨d,rfl,g⟩) f
        · exact (ok i n).mpr (.inl g) (f i rfl)
        · exact (ok D.switch n).mpr (.inr ⟨d,rfl,g⟩) (f _ rfl)
end Rack
end FixedOctal.Board

