import ClockGrid
import GeomPrefix

/-! A positive grid report cannot be regularly repeated into the large
intervals between shells. Copied arithmetic from the original gap
proof, with no reference to a large-palette game. -/
namespace StopOctal.One17.Geo
open Grid
variable {E L : Nat → Prop} {p T : Nat}

def FiniteEvents (E : Nat → Prop) := ∃ N, ∀ v, E v → v<N

theorem grid_gap {n k : Nat} (hlo : 5*16^k<n) (hhi : n<16*16^k) :
    ¬full n := by
  rintro ⟨i,j,rfl⟩
  unfold site at *
  have bound (a : Nat) (ha : 16^a < 16*16^k) : 16^a≤16^k := by
    apply Nat.pow_le_pow_right (by decide : 0<(16:Nat))
    apply Nat.le_of_not_gt
    intro h
    have he := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (show k+1≤a by omega)
    rw [Nat.pow_succ] at he
    omega
  have := bound i (by omega)
  have := bound j (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<4 by decide)) (Nat.le_add_left _ _)) hhi)
  omega

theorem repeat_prop (h : PeriodFrom L T p) (v k : Nat) (hv : T≤v) :
    L v = L (v+p*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (h _ (by omega))

/-- A single late E-event would be repeated into a completely empty gap.
Strict increase of consecutive reporting gaps is not assumed. -/
theorem finite_of_grid (hs : ∀ v, E v → full v) (h : EventuallyPeriodic E) :
    FiniteEvents E := by
  obtain ⟨T,p,hp,hh⟩ := h
  refine ⟨T,fun v hv => Nat.lt_of_not_ge (fun htv => ?_)⟩
  let k := v+p
  have hk : v+p<16^k := Nat.lt_pow_self (by decide)
  let n := 6*16^k
  have hm : n%p<p := Nat.mod_lt n hp
  have he := Nat.mod_add_div n p
  have hu := (repeat_prop hh v (n/p) htv).mp hv
  apply grid_gap (k:=k) _ _ (hs _ hu) <;> unfold n at * <;> omega


namespace Space
variable {A B : Type} [DecidableEq A] {c : Space A B} {x : Lane A B} {n i : Nat}

theorem At.big (h : c.At x i n) (ht : T*c.M≤n) : T≤i := by
  apply Nat.le_of_not_gt
  intro hi
  have hh := Nat.mul_lt_mul_of_pos_right hi (by have := c.width;omega : 0<c.M)
  have := h.2
  omega

theorem At.late (h : c.At x i n) (ht : T<i) : T≤n := by
  have hh := Nat.mul_le_mul_right c.M (by omega : T+1≤i)
  rw [Nat.add_mul,Nat.one_mul] at hh
  have := h.2;have := c.range x;have := Nat.le_mul_of_pos_right T (by have := c.width;omega : 0<c.M)
  omega

theorem At.later (h : c.At x i n) (p : Nat) : c.At x (i+p) (n+p*c.M) := by
  have := h.1;have := h.2
  exact ⟨by omega,by rw [Nat.add_mul];omega⟩

end Space

namespace Net.Run
variable {A B : Type} [DecidableEq A] [DecidableEq B] {c : Space A B}
  {P : Net c} {v : Nat} {r : P.Run v}

def events (r : P.Run v) := r.val (norm P.out)

theorem project (h : PeriodFrom r.W T p) : PeriodFrom r.events (T+1) p := by
  intro i hi
  have ha := c.at_pos (norm P.out) (by omega : 1≤i)
  have hb := ha.later p
  have he := repeat_prop h _ c.M (ha.late hi)
  apply propext
  unfold events
  have hv : P.Visible (norm P.out) := .inr rfl
  have hh := Iff.of_eq he
  rw [r.output ha,r.output hb,and_iff_left hv,and_iff_left hv] at hh
  exact hh

omit [DecidableEq B] in
theorem tail (h : ∀ i, r.events i → i<T) {n : Nat} (hn : T*c.M≤n) :
    r.W n ↔ c.Meets n (norm c.f) := by
  constructor
  · rintro ⟨x,i,ha,hx,hf|ho⟩
    · subst x;exact ha.meets
    · subst x;exact (Nat.not_lt_of_ge (ha.big hn) (h i hx)).elim
  · intro he
    obtain ⟨i,hi⟩ := he.index
    exact ⟨_,_,hi,r.fillers _ (.inl rfl) _ hi.1,.inl rfl⟩

omit [DecidableEq B] in
theorem mask_period (hf : FiniteEvents r.events) : HasPeriod r.W c.M := by
  obtain ⟨N,hN⟩ := hf
  refine ⟨N*c.M,fun n hn => propext ?_⟩
  rw [tail hN hn,tail hN (by omega : N*c.M≤n+c.M)]
  unfold Space.Meets
  have he : EqM c.M (n+c.M+c.dist (norm c.f)) (n+c.dist (norm c.f)) :=
    ⟨0,1,by rw [Nat.zero_mul,Nat.one_mul];omega⟩
  exact ⟨fun e => he.trans e,fun e => he.symm.trans e⟩

omit [DecidableEq B] in
theorem mask_least (hf : FiniteEvents r.events) (hp : HasPeriod r.W p) : c.M∣p := by
  obtain ⟨N,hN⟩ := hf
  obtain ⟨t,ht⟩ := hp
  let i := N*c.M+t+1
  let n := c.posn (norm c.f) i
  have ha := c.at_pos (norm c.f) (by unfold i;omega : 1≤i)
  have hn : N*c.M+t≤n := ha.late (by unfold i;omega)
  have he : r.W (n+p) := (ht n (by omega)).mp (r.filler i ha.1)
  obtain ⟨j,hj⟩ := ((tail hN (by omega : N*c.M≤n+p)).mp he).index
  have h1 : n+c.dist (norm c.f)=i*c.M := ha.2
  have h2 : n+p+c.dist (norm c.f)=j*c.M := hj.2
  have hd : EqM c.M p 0 := ⟨i,j,by omega⟩
  exact ⟨p/c.M,by rw [Nat.mul_comm];exact hd.quotient⟩

theorem iff_finite (hs : ∀ i, r.events i → Grid.full i) :
    EventuallyPeriodic r.W ↔ FiniteEvents r.events := by
  constructor
  · rintro ⟨T,p,hp,h⟩
    exact finite_of_grid hs ⟨_,p,hp,project h⟩
  · intro hf
    obtain ⟨T,hT⟩ := mask_period hf
    exact ⟨T,c.M,by have := c.width;omega,hT⟩

theorem iff_game (r : P.Run v) (hv : 32≤v)
    (hs : ∀ i, r.events i → Grid.full i) :
    EventuallyPeriodic (fun n => NormalPlay.losing (P.G v) [n]) ↔ FiniteEvents r.events :=
  (r.selects hv).outcome.trans (iff_finite hs)

theorem least_game (r : P.Run v) (hv : 32≤v) (hf : FiniteEvents r.events) :
    HasPeriod (fun n => NormalPlay.losing (P.G v) [n]) (c.M*C) ∧
    ∀ p, HasPeriod (fun n => NormalPlay.losing (P.G v) [n]) p → c.M*C∣p := by
  have h := r.selects hv
  refine ⟨(h.periods _).mpr ⟨_,rfl,mask_period hf⟩,fun p hp => ?_⟩
  obtain ⟨q,rfl,hq⟩ := (h.periods p).mp hp
  obtain ⟨d,hd⟩ := mask_least hf hq
  exact ⟨d,by rw [hd,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm d C]⟩

end Net.Run
end StopOctal.One17.Geo
