import MovingInput
import MovingReset
import MovingOnset

/-!
The three-wire reset calculation gives the record height and the last
deletion without an initial packing assumption. To locate the last deletion,
`last_candidates` and `exact_onset` assume the readout formula from heap
size 13sC onwards. The formula for heaps of size at least Z + 30sC alone
does not cover this range.
-/
namespace Moving.Reset
open StopOctal Moving.Early

variable {a : Parameters} {s A L b k : Nat} {V : Signals}
  {g : Nat → Nat} {p X : Sig}

theorem frame_gt (a : Parameters) (s : Nat) : s<a.F s := by
  have h := Nat.le_mul_of_pos_left (s+a.beta) a.multiplier
  have := a.offset
  rw [Parameters.F,Nat.mul_assoc]
  omega

theorem reset_height {t : Nat} (h : Compiled a s V g p)
    (e : Align s a.beta A L b k (a.W s))
    (hx : ∀ n, X n → A≤n) (eq : V.recs=controller A L b k X)
    (hslot : ∀ i, Tail (a.W s) (neg A L X) i → ∃ q, i=q*a.F s+t) :
    Height 49 g (size (Tail (a.W s) (neg A L X))) := by
  intro i
  rw [h.height,eq,controller_packing e hx (frame_gt a s) hslot]
  constructor
  · rintro (h1|⟨j,hj,hk⟩)
    · exact ⟨0,Count.zero _,by omega⟩
    · exact ⟨j-9,hj,by omega⟩
  · rintro ⟨m,hm,hk⟩
    exact .inr ⟨m+9,by change (size _).has (m+9-9);rwa [Nat.add_sub_cancel],by omega⟩

def lastAddress (a : Parameters) (s : Nat) :=
  a.Z+(16*s+8*a.beta-1)*a.C

theorem final_startup (e : Align s a.beta A L b k (a.W s)) :
    lastAddress a s=addr a.Z (19*s) a.C (A+L-1) ∧
    13*s*a.C≤lastAddress a s ∧ lastAddress a s<a.T s := by
  have ha := e.ha
  have hl := e.hl
  have hb := e.hβ
  have hw := e.hw
  have h0 : lastAddress a s=addr a.Z (19*s) a.C (A+L-1) := by
    unfold lastAddress addr
    rw [show A+L-1-19*s=16*s+8*a.beta-1 by omega]
  refine ⟨h0,?_,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (show 13*s≤16*s+8*a.beta-1 by omega))
      (Nat.le_add_left _ _)
  · rw [h0]
    exact addr_lt _ a.pos (by omega) (by omega)

def Last (P : Sig) (m : Nat) := P m ∧ ∀ n, P n → n≤m
def Candidates (a : Parameters) (s : Nat) (p y : Sig) :=
  fun n => n=lastAddress a s ∨ diff p y (a.T s) n

/-- The whole early readout is only used at and after the last address. -/
theorem last_candidates {y : Sig} (e : Align s a.beta A L b k (a.W s))
    (hx : ∀ n, X n → A≤n)
    (initial : ∀ n, 13*s*a.C≤n → (¬(p n ↔ y n) ↔
      image a.Z (19*s) a.C (controller A L b k X) n)) :
    (∀ n, Candidates a s p y n → ¬(p n ↔ y n)) ∧
    ∀ n, lastAddress a s ≤ n → ¬(p n ↔ y n) → Candidates a s p y n := by
  obtain ⟨hz,he,_⟩ := final_startup e
  have hl := e.hl
  have hb := e.hβ
  have ha := e.ha
  constructor
  · rintro n (rfl|hn)
    · apply (initial _ he).mpr
      exact ⟨A+L-1,by omega,(controller_iff e hx _).mpr (.inl ⟨by omega,by omega⟩),hz⟩
    · exact hn.2
  · intro n hn hq
    obtain ⟨w,hw,hu,rfl⟩ := (initial _ (Nat.le_trans he hn)).mp hq
    rcases (controller_iff e hx w).mp hu with h|h
    · have hle := addr_mono a.Z (19*s) a.C (show w≤A+L-1 by omega)
      exact .inl (Nat.le_antisymm (Nat.le_trans hle (Nat.le_of_eq hz.symm)) hn)
    · exact .inr ⟨addr_mono _ _ _ h.1,hq⟩

theorem exact_onset {y : Sig} (e : Align s a.beta A L b k (a.W s))
    (hx : ∀ n, X n → A≤n)
    (initial : ∀ n, 13*s*a.C≤n → (¬(p n ↔ y n) ↔
      image a.Z (19*s) a.C (controller A L b k X) n))
    (hp : PeriodFrom p 0 a.C) (hy : Per y a.C)
    (hf : (size (diff p y (a.T s))).finite) :
    ∃ m, Last (Candidates a s p y) m ∧ Onset y (m+1) := by
  obtain ⟨i,hi⟩ := earliest (ep_iff.mpr ⟨_,hy⟩)
  obtain ⟨ca,cb⟩ := last_candidates e hx initial
  have late (n : Nat) (h : Candidates a s p y n) : n<i :=
    (hi.after n).mp ((late_diff a.pos hp hy hf n).mpr ⟨n,Nat.le_refl _,ca _ h⟩)
  have h0 := late (lastAddress a s) (.inl rfl)
  cases i with
  | zero => omega
  | succ m =>
    obtain ⟨n,hn,hq⟩ := (late_diff a.pos hp hy hf m).mp ((hi.after m).mpr (by omega))
    have h1 := cb n (by omega) hq
    have h2 := late _ h1
    exact ⟨m,⟨(show n=m by omega) ▸ h1,fun j hj => Nat.le_of_lt_succ (late _ hj)⟩,hi⟩

end Moving.Reset
