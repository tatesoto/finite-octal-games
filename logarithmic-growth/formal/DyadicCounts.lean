import FibonacciCount

/-! Counting translated finite patterns on exponentially spaced intervals.
    We count physical heap sizes n=1,...,N. A finite initial segment is
    followed by intervals beginning at A·2^j-d. -/
namespace DyadicCounts
open OctalGap
set_option maxHeartbeats 4000000

def start (A d j : Nat) := A*2^j-d
def before (A d j : Nat) := A*2^j-(d+1)
def idx (A d N : Nat) := ((N+d)/A).log2
def prefixLen (V : List Nat) (n : Nat) :=
  ((List.range n).filter (fun t => decide (t∈V))).length
def Windowed (g v : Nat → Nat) (A d : Nat) (V : List Nat) :=
  ∀ j n, A*2^j≤n+d → n+d<A*2^(j+1) →
    (g n≠v n ↔ n+d-A*2^j∈V)

variable {g v u w : Nat → Nat} {V : List Nat} {A d j N : Nat}

theorem congr {N : Nat} (eq : ∀ n, 0<n → n≤N → (g n≠v n ↔ u n≠w n)) :
    count g v N=count u w N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [count,count,ih (by intro i hi hn; exact eq i hi (by omega))]
    have e := eq (n+1) (by omega) (by omega)
    by_cases h : g (n+1)=v (n+1)
    · have hu : u (n+1)=w (n+1) := Classical.byContradiction fun he => (e.mpr he) h
      simp [h,hu]
    · simp [h,e.mp h]

theorem prefix_step (V : List Nat) (l : Nat) :
    prefixLen V (l+1)=prefixLen V l + if l∈V then 1 else 0 := by
  unfold prefixLen
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases h : l∈V <;>simp [h]

theorem segment (a l : Nat)
    (eq : ∀ t<l, g (a+t+1)≠v (a+t+1) ↔ t∈V) :
    count g v (a+l)=count g v a + prefixLen V l := by
  induction l with
  | zero => simp [prefixLen]
  | succ l ih =>
    have e := eq l (by omega)
    rw [←Nat.add_assoc,count,ih (by intro t ht; exact eq t (by omega)),prefix_step]
    by_cases h : g (a+l+1)=v (a+l+1)
    · have : l∉V := fun hi => (e.mpr hi) h
      simp [h,this]
    · rw [ite_eq_right h,ite_eq_left (e.mp h),Nat.add_assoc]

theorem prefix_after (hv : ∀ t∈V, t<20) {n : Nat} (hn : 20≤n) :
    prefixLen V n=prefixLen V 20 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n+1=20
    · rw [e]
    have hm : n∉V := fun ht => (by have := hv n ht;omega)
    rw [prefix_step,ite_eq_right hm,Nat.add_zero,ih (by omega)]

theorem center_bd (ha : 256+d≤A) (j : Nat) : 256+d ≤ A*2^j :=
  Nat.le_trans ha (by have := Nat.mul_le_mul_left A (Nat.two_pow_pos j);omega)

theorem center_step (A j : Nat) : A*2^(j+1)=2*(A*2^j) := by
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]

theorem count_block (ha : 256+d≤A) (win : Windowed g v A d V)
    (hv : ∀ t∈V, t<20) (j : Nat) :
    count g v (before A d j)=count g v (A-(d+1)) + j*prefixLen V 20 := by
  induction j with
  | zero => simp [before]
  | succ j ih =>
    have h := center_bd ha j
    have es : before A d (j+1)=before A d j+A*2^j := by
      unfold before; rw [center_step];omega
    rw [es,segment (V:=V) (a:=before A d j) (l:=A*2^j) ?_,
        prefix_after hv (by omega : 20≤A*2^j),ih,Nat.succ_mul,Nat.add_assoc]
    intro t ht
    have e := win j (before A d j+t+1) (by unfold before; omega)
      (by rw [center_step];unfold before;omega)
    rw [show before A d j+t+1+d-A*2^j=t by unfold before;omega] at e
    exact e

theorem index_range (ha : 256+d≤A) (hn : A≤N+d) :
    A*2^(idx A d N)≤N+d ∧ N+d<A*2^(idx A d N+1) := by
  have pos : 0<A := by omega
  have h : 0<(N+d)/A := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have hl := Nat.log2_self_le (Nat.ne_of_gt h)
  have hu := Nat.lt_log2_self (n:=(N+d)/A)
  unfold idx
  rw [Nat.mul_comm A, Nat.mul_comm A]
  exact ⟨(Nat.le_div_iff_mul_le pos).mp hl,(Nat.div_lt_iff_lt_mul pos).mp hu⟩

theorem index_logs (ha : 256+d≤A) (hb : A≤1024) (hn : A≤N+d) :
    idx A d N + 8 ≤ N.log2 ∧ N.log2 ≤ idx A d N + 10 := by
  obtain ⟨le,lt⟩ := index_range ha hn
  let j := idx A d N
  change A*2^j≤N+d at le
  change N+d<A*2^(j+1) at lt
  change j+8≤N.log2 ∧ N.log2≤j+10
  have hl := Nat.mul_le_mul_right (2^j) ha
  rw [Nat.add_mul] at hl
  have hd := Nat.mul_le_mul_left d (Nat.two_pow_pos j)
  have hu := Nat.mul_le_mul_right (2^(j+1)) hb
  rw [Nat.pow_succ] at hu lt
  constructor
  · rw [Nat.le_log2 (by omega),Nat.pow_add,show 2^8=256 by decide];omega
  · have e : N.log2<j+11 := by
      rw [Nat.log2_lt (by omega),Nat.pow_add,show 2^11=2048 by decide];omega
    omega

/-- Exact count, including the partial group. -/
theorem exact_count (ha : 256+d≤A) (win : Windowed g v A d V)
    (hv : ∀ t∈V, t<20) (hn : A≤N+d) :
    count g v N=count g v (A-(d+1)) + idx A d N*prefixLen V 20 +
      prefixLen V (N-before A d (idx A d N)) := by
  let j := idx A d N
  obtain ⟨le,lt⟩ := index_range ha hn
  change A*2^j≤N+d at le
  change N+d<A*2^(j+1) at lt
  have h := center_bd ha j
  have eq : ∀ t<N-before A d j, g (before A d j+t+1)≠v (before A d j+t+1) ↔ t∈V := by
    intro t ht
    have e := win j (before A d j+t+1) (by unfold before;omega)
      (by unfold before at *;omega)
    rw [show before A d j+t+1+d-A*2^j=t by unfold before;omega] at e
    exact e
  have e := segment (before A d j) (N-before A d j) eq
  rw [show before A d j+(N-before A d j)=N by unfold before;omega,count_block ha win hv] at e
  exact e

theorem bracket (ha : 256+d≤A) (win : Windowed g v A d V)
    (hv : ∀ t∈V, t<20) (hn : A≤N+d) :
    count g v (A-(d+1))+idx A d N*prefixLen V 20 ≤ count g v N ∧
    count g v N ≤ count g v (A-(d+1))+(idx A d N+1)*prefixLen V 20 := by
  obtain ⟨le,lt⟩ := index_range ha hn
  rw [←count_block ha win hv,←count_block ha win hv]
  exact ⟨count_le _ _ (by unfold before;omega),count_le _ _ (by unfold before;omega)⟩

end DyadicCounts
