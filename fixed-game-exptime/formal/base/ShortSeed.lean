import ShortStencil

/-! A circuit reading bit floor(i/2) of the input index r at all grid
points. Two predecessors on the i axis carry one binary carry step. -/
namespace FixedOctal.Synthesis.Seed
open Pack Region

def zeros (r k : Nat) : Prop := ∀ j,j<k → bit r j=0
def carryIn (x : Point) := zeros x.r (x.i/2)
def stream (x : Point) := bit x.r (x.i/2)=1

theorem zeros_next (r k : Nat) :
    zeros r (k+1) ↔ zeros r k ∧ bit r k≠1 := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega),by have := h k (by omega);omega⟩
  · rintro ⟨h,e⟩ j hj
    by_cases a : j=k
    · subst j;have := bit_bound r k;omega
    · exact h _ (by omega)

theorem read_next (r n : Nat) :
    bit (r+1) n=1 ↔
    (bit r n=1 ∧ ¬zeros (r+1) n) ∨ (zeros (r+1) n ∧ bit r n≠1) := by
  obtain ⟨k,h⟩ := change_bit r
  have low (j : Nat) (u : j<k) : bit (r+1) j=0 ∧ bit r j=1 := by
    have q := h j
    rw [coef_lt u] at q
    have a := bit_bound r j
    have b := bit_bound (r+1) j
    omega
  have mid : bit (r+1) k=1 ∧ bit r k=0 := by
    have q := h k
    rw [coef_eq] at q
    have a := bit_bound r k
    have b := bit_bound (r+1) k
    omega
  have z : zeros (r+1) n ↔ n≤k := by
    constructor
    · intro u
      by_cases f : k<n
      · have := u k f;omega
      · omega
    · exact fun u j hj => (low j (by omega)).1
  rw [z]
  rcases Nat.lt_trichotomy n k with t|t|t
  · have := low n t;omega
  · subst n;omega
  · have q := h n
    rw [coef_gt t] at q
    omega

variable {P : Type} {τ : P → Nat} {Γ : List (Lang P)}

theorem carry_ready (H : World τ) (h : mark stream∈Γ) : Region τ Γ carryIn := by
  apply loop
  let L := mark carryIn::Γ
  have c := prevI H (A:=carryIn) (Γ:=L) (.inl (by simp [L]))
  have b := prevI H (A:=stream) (Γ:=L) (.inl (.tail _ h))
  have tiny := Region.not H (prevI H (Γ:=L) (.inr (positiveI H)))
  apply Region.congr (Region.or tiny (Region.diff (prevI H (.inr c)) (prevI H (.inr b))))
  intro x
  simp only [ShiftI,carryIn,stream]
  by_cases f : 2≤x.i
  · have hp : 0<x.i := by omega
    have hs : 0<x.i-1 := by omega
    have e : x.i/2=(x.i-1-1)/2+1 := by omega
    rw [e,zeros_next]
    simp [hp,hs]
  · have e : x.i/2=0 := by omega
    simp [e,zeros,show ¬(0<x.i ∧ 0<x.i-1) by omega]

theorem stream_ready (H : World τ) : Region τ Γ stream := by
  apply loop
  have h : mark stream∈(mark stream::Γ) := by simp
  have c := carry_ready H h
  have b := prevR H (.inl h)
  apply Region.congr (Region.and (positiveR H) (Region.or (Region.diff b c) (Region.diff c b)))
  intro x
  simp only [ShiftR,carryIn,stream]
  by_cases e : 0<x.r
  · have f := read_next (x.r-1) (x.i/2)
    rw [Nat.sub_add_cancel e] at f
    simpa [e] using f.symm
  · simp [show x.r=0 by omega,bit]

theorem reader (H : World τ) : Region τ Γ (fun x => x.r.testBit (x.i/2)=true) := by
  apply Region.congr (stream_ready H)
  intro x
  unfold stream bit
  cases x.r.testBit (x.i/2) <;> decide

theorem evenI (H : World τ) : Region τ Γ (fun x => x.i%2=0) := by
  apply loop
  let F : Point → Prop := fun x => x.i%2=0
  have e := prevI H (A:=F) (Γ:=mark F::Γ) (.inl (by simp))
  exact Region.congr (Region.not H e) (fun x => by simp only [ShiftI,F];omega)

theorem evenJ (H : World τ) : Region τ Γ (fun x => x.j%2=0) := by
  apply loop
  let F : Point → Prop := fun x => x.j%2=0
  have e := prevJ H (A:=F) (Γ:=mark F::Γ) (.inl (by simp))
  exact Region.congr (Region.not H e) (fun x => by simp only [ShiftJ,F];omega)

theorem checker (H : World τ) : Region τ Γ (fun x => (x.i+x.j)%2=0) :=
  Region.congr (Region.or (Region.and (evenI H) (evenJ H))
    (Region.and (Region.not H (evenI H)) (Region.not H (evenJ H)))) (fun _ => by omega)

end FixedOctal.Synthesis.Seed

