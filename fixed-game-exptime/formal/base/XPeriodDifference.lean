import XInterval
import ShortLeast

namespace FixedOctal
open StopOctal

def TailPeriod (p : Nat → Prop) : Prop :=
  ∃ B t : Nat, 0<t ∧ ∀ n,B≤n → (p (n+t) ↔ p n)

def TailEmpty (p : Nat → Prop) : Prop :=
  ∃ B : Nat,∀ n,B≤n → ¬p n

theorem period_mul {p : Nat→Prop} {B t : Nat} (h : ∀ n,B≤n → (p (n+t) ↔ p n))
    (n k : Nat) (b : B≤n) : p (n+t*k) ↔ p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem difference_period {p q : Nat→Prop} (h : TailPeriod p) (g : TailPeriod q) :
    TailPeriod (fun n => ¬(p n↔q n)) := by
  obtain ⟨B,t,tpos,h⟩ := h
  obtain ⟨C,u,upos,g⟩ := g
  refine ⟨B+C,t*u,Nat.mul_pos tpos upos,?_⟩
  intro n z
  have a := period_mul h n u (by omega)
  have b := period_mul g n t (by omega)
  rw [Nat.mul_comm u t] at b
  exact not_congr (iff_congr a b)

theorem sparse_tail_empty {p : Nat→Prop} {k : Nat} (hk : 2≤k)
    (sparse : ∀ a N,0<N → ∀ xs : List Nat,xs.Nodup →
      (∀ n∈xs, a≤n ∧ n<a+N ∧ p n) → xs.length^k ≤ 4^k*N)
    (per : TailPeriod p) : TailEmpty p := by
  obtain ⟨B,t,tpos,step⟩ := per
  refine ⟨B,?_⟩
  intro n hn hp
  let m := 4^k*t+1
  let f := fun k => n+t*k
  let xs := (List.range m).map f
  have xlen : xs.length=m := by simp [xs]
  have tm : 0<t*m := Nat.mul_pos tpos (by dsimp [m];omega)
  have inj : ∀ x y, f x=f y → x=y := by
    intro x y e
    dsimp [f] at e
    apply Nat.eq_of_mul_eq_mul_left tpos
    omega
  have nd' : (List.range m).Nodup := List.nodup_range
  have nd : xs.Nodup := by
    unfold xs
    rw [List.Nodup,List.pairwise_map]
    exact nd'.imp (fun e q => e (inj _ _ q))
  have incl : ∀ x∈xs,n≤x ∧ x<n+t*m ∧ p x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have a := List.mem_range.mp hj
    have b := Nat.mul_lt_mul_of_pos_left a tpos
    exact ⟨by dsimp [f];omega,by dsimp [f];omega,(period_mul step n j hn).mpr hp⟩
  have w := sparse n (t*m) tm xs nd incl
  rw [xlen] at w
  have e := Nat.pow_le_pow_right (by dsimp [m];omega : 0<m) hk
  rw [Nat.pow_two] at e
  have q := Nat.le_trans e w
  rw [←Nat.mul_assoc] at q
  have r := Nat.le_of_mul_le_mul_right q (by dsimp [m];omega : 0<m)
  dsimp [m] at r
  omega

theorem selected_has_finite_difference {e : Edits} {Z J c : Nat}
    {L : Bits.Word→Prop} {O : Nat→Prop} (P : Port e Z J O)
    (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c) (S : Port.Selects c O L)
    (per : TailPeriod (fun n => NormalPlay.losing (e.rules true true) [n]))
    (ctl : TailPeriod (fun n => NormalPlay.losing (e.rules false false) [n])) :
    TailEmpty (fun n => ¬(NormalPlay.losing (e.rules true true) [n] ↔
      NormalPlay.losing (e.rules false false) [n])) := by
  exact sparse_tail_empty (by omega : 2≤6*c)
    (fun _ _ pos xs hd => interval_integer P hc hb hz S pos xs hd)
    (difference_period per ctl)

end FixedOctal
