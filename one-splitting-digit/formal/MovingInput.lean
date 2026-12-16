import MovingProgression
import InputRead
import MovingEarly

/-! Interface checks against the two independent arithmetic modules.
Recovery below starts with the tap law, not with an unverified physical
circuit. The guard theorem uses the reset and spacing conditions explicitly. -/
namespace Moving
open StopOctal

namespace Input

def peel (n : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 => if n%2=1 then (0,n/2)
    else let r := peel (n/2) k; (r.1+1,r.2)

theorem peel_law (a x k : Nat) (h : a<k) : peel (2^a*(2*x+1)) k=(a,x) := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_zero,Nat.one_mul,peel,ite_eq_left (by omega),show (2*x+1)/2=x by omega]
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_comm (2^a) 2,Nat.mul_assoc,peel,
        ite_eq_right (by omega),Nat.mul_div_cancel_left _ (by decide : 0<2),ih k (by omega)]

def unpackCode (e : Nat) := peel (e+1) (e+1)

theorem unpack_code (a x : Nat) : unpackCode (code a x)=(a,x) := by
  unfold unpackCode
  rw [code_decode]
  exact peel_law _ _ _ (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

def inverseIndex (f : Nat → Nat) (y : Nat) := (y-1-f 0)/(f 1-f 0)

theorem inverse_index {f : Nat → Nat} (h : Affine f) (e : Nat) :
    inverseIndex f (f e+1)=e := by
  obtain ⟨off,k,hk,he⟩ := h
  unfold inverseIndex
  rw [he e,he 0,he 1,Nat.mul_zero,Nat.add_zero off,Nat.mul_one,Nat.add_sub_cancel,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hk]

def frameIndex (L : Line) (e : Nat) := L.a.F (L.s e)

def decode? (L : Line) (b : Nat → Nat) (k : Nat) :=
  (recover? b k).map fun y => unpackCode (inverseIndex (frameIndex L) y)

theorem decode_exact {L : Line} {a x : Nat} {b : Nat → Nat}
    (hd : frameIndex L (code a x) % 256 = 0)
    (hb : IsLatch (frameIndex L (code a x)) b) :
    (∃ k, decode? L b k=some (a,x)) ∧
    ∀ k p, decode? L b k=some p → p=(a,x) := by
  let n := code a x
  have hp : 0<frameIndex L n := (L.a.frame _).1
  have hf : Affine (frameIndex L) := L.a.scale.compose L.progression
  have he (k y : Nat) (hy : recover? b k=some y) : decode? L b k=some (a,x) := by
    have h := recover_sound hp hd hb hy
    rw [decode?,hy,h,Option.map_some,inverse_index hf]
    exact congrArg some (unpack_code a x)
  constructor
  · obtain ⟨k,hk⟩ := recover_complete hp hd hb
    exact ⟨k,he k _ hk⟩
  · intro k p h
    cases hq : recover? b k with
    | none => simp [decode?,hq] at h
    | some y => exact Option.some.inj (h.symm.trans (he k y hq))

end Input

namespace Early

variable {a : Parameters} {s : Nat} {V : Signals} {E : Stats}
  {g : Nat → Nat} {p : Nat → Prop}

theorem large_frame (a : Parameters) (s : Nat) : 39*(8*(s+a.beta)) ≤ a.W s := by
  have h := Nat.le_mul_of_pos_left (s+a.beta) a.multiplier
  unfold Parameters.W Parameters.F
  rw [Nat.mul_assoc]
  omega

theorem accurate_guard {P : Sig} (h9 : a.seed=9) (hb : 1<a.beta) (hs : 8*a.beta<s)
    (eq : V.recs=guarded (27*s) (8*(s+a.beta)) P)
    (hstart : ∀ n, n<27*s+8*(s+a.beta) → (P n ↔ 27*s≤n))
    (hreset : ∀ n, 34*(8*(s+a.beta))≤n → n<a.W s → ¬P n)
    (ht : ∀ i j, Tail (a.W s) P i → Tail (a.W s) P j → i<j → i+s<j)
    (hp : size (Tail (a.W s) P)=E.u) :
    size (Tail (a.W s) V.recs)=E.u ∧ packing s V.recs=Count.add a.seed E.u := by
  rw [eq,h9]
  have hw := large_frame a s
  have he : Tail (a.W s) (guarded (27*s) (8*(s+a.beta)) P) = Tail (a.W s) P := by
    ext n
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h =>
      ⟨h.1,(after rfl rfl hb hs hw n h.1).mpr h.2⟩⟩
  rw [he,startup_packing rfl rfl hb hs hw hstart hreset ht,hp]
  exact ⟨rfl,rfl⟩

/-- No assumed startup packing constant in this specialization. -/
theorem guarded_height {P : Sig} (h : Compiled a s V g p)
    (hb : 1<a.beta) (hs : 8*a.beta<s)
    (eq : V.recs=guarded (27*s) (8*(s+a.beta)) P)
    (hstart : ∀ n, n<27*s+8*(s+a.beta) → (P n ↔ 27*s≤n))
    (hreset : ∀ n, 34*(8*(s+a.beta))≤n → n<a.W s → ¬P n)
    (ht : ∀ i j, Tail (a.W s) P i → Tail (a.W s) P j → i<j → i+s<j) :
    Height 49 g (size (Tail (a.W s) P)) := by
  have hw := large_frame a s
  intro k
  rw [h.height,eq,startup_packing rfl rfl hb hs hw hstart hreset ht]
  constructor
  · rintro (h1|⟨j,hj,hk⟩)
    · exact ⟨0,Count.zero _,by omega⟩
    · exact ⟨j-9,hj,by omega⟩
  · rintro ⟨m,hm,hk⟩
    exact .inr ⟨m+9,by change (size _).has (m+9-9);rwa [Nat.add_sub_cancel],by omega⟩

end Early
end Moving
