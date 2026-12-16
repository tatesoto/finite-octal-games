import ShortCycle

/-! A single X column detects the least eventual period. The key
    arithmetic property of the layout is that C/R is a multiple
    of 4R. Thus an arbitrary period can first be lifted to an
    even vertical displacement, then tested directly. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing.Numerical
open Moving.Bands (center)
open StopOctal

variable {w N P n : Nat}

theorem large_stride (w : Nat) : periodIndex w+1 = 1000000*(layout w).R := by
  have h := (layout w).constants.1
  unfold periodIndex
  have u : cent ((layout w).last+1+8)=1000000*cent ((layout w).last+1+5) := by
    have k (i : Nat) : cent (i+1+1+1)=1000000*cent i := by rw [cent_succ,cent_succ,cent_succ];omega
    exact k ((layout w).last+1+5)
  omega

def sampleX (w : Nat) : Site w := lane w .X (.key .master)

theorem sample_legal (w : Nat) : legal (sampleX w) := lane_legal _ _ _

theorem sample_away (w : Nat) : col w (addr w (sampleX w))≠crownCol w := by
  intro e
  have u : (Shape.lane .X (.fixed .master))=.Q ∨ (Shape.lane .X (.fixed .master))=.N := (crown_confined (sample_legal w) e).1
  rcases u with k|k <;> cases k

theorem sample_odd {i : Int} (e : (n:Int)=addr w (sampleX w)+i*(layout w).R)
    (odd : i%2=1) (pos : 0≤i) :
    raw w n=0 ↔ periodIndex w+1 ∣ i+1 := by
  have p := (base_range w _ (sample_legal w)).1
  have s := (frame w).scale
  have := Int.mul_nonneg pos (Int.le_of_lt (layout w).rpos)
  have x := (raw_cell (emptySignals w) (by omega) (sample_legal w) rfl e (sample_away w)).2 odd
  constructor
  · intro u
    by_cases h : periodIndex w+1 ∣ i+1
    · exact h
    · have f := x.2 (fun v => h v.2.2)
      omega
  · exact fun q => x.1 ⟨rfl,pos,q⟩

def lossShift (w N P : Nat) := ∀n,N≤n → raw w n=0 → raw w (n+P)=0

theorem lossShift.scale (e : lossShift w N P) (k : Nat) : lossShift w N (k*P) := by
  intro n h z
  induction k with
  | zero => simpa using z
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact e _ (by omega) ih

theorem lossShift.vertical (e : lossShift w N P) {j : Int} (par : j%2=0)
    (eq : (P:Int)=j*(layout w).R) : periodIndex w+1 ∣ j := by
  let m := periodIndex w
  have h : 5≤m ∧ m%2=1 := period_size w
  have s := (frame w).scale
  have p := (base_range w _ (sample_legal w)).1
  have r := (layout w).rpos
  have jpos : 0≤j := (Int.mul_le_mul_right r).mp (by rw [Int.zero_mul,←eq];omega)
  let i := m+(m+1)*(N:Int)
  have odd : i%2=1 := by
    have u : ((m+1)*(N:Int))%2=0 := by
      rw [Int.mul_emod,show (m+1)%2=0 by omega,Int.zero_mul];decide
    unfold i
    omega
  have dv : periodIndex w+1 ∣ i+1 := by
    refine ⟨(N:Int)+1,?_⟩
    change m+(m+1)*(N:Int)+1=(m+1)*((N:Int)+1)
    rw [Int.mul_add,Int.mul_one];omega
  have il : (N:Int)≤i := by
    have u := Int.mul_le_mul_of_nonneg_right (by omega : 1≤m+1) (by omega : 0≤(N:Int))
    rw [Int.one_mul] at u
    unfold i
    omega
  have hi : i≤i*(layout w).R := by
    have u := Int.mul_le_mul_of_nonneg_left (by omega : 1≤(layout w).R) (by omega : 0≤i)
    rwa [Int.mul_one] at u
  let a := addr w (sampleX w)+i*(layout w).R
  have he : (a.toNat:Int)=addr w (sampleX w)+i*(layout w).R :=
    Int.toNat_of_nonneg (by unfold a;omega)
  have x := e _ (by omega) ((sample_odd he odd (by omega)).mpr dv)
  have y : (↑(a.toNat+P):Int)=addr w (sampleX w)+(i+j)*(layout w).R := by
    rw [Int.natCast_add,he,eq,Int.add_mul i j,Int.add_assoc]
  have u := (sample_odd y (by omega) (by omega)).mp x
  have v := Int.dvd_sub u dv
  rwa [show i+j+1-(i+1)=j by omega] at v

theorem lossShift.divides (e : lossShift w N P) : (layout w).C.toNat ∣ P := by
  have r := (layout w).rpos
  have s := (frame w).scale
  have rr : ((layout w).R.toNat:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have q := (e.scale (2*(layout w).R.toNat)).vertical (j:=2*(P:Int)) (by omega)
    (by rw [Int.natCast_mul,Int.natCast_mul,rr]; change 2*(layout w).R*(P:Int)=_;ac_rfl)
  rw [large_stride] at q
  obtain ⟨a,ha⟩ := q
  let j := 500000*a
  have eq : (P:Int)=j*(layout w).R := by
    rw [Int.mul_assoc] at ha
    unfold j
    rw [Int.mul_assoc,Int.mul_comm a]
    omega
  have h := e.vertical (j:=j) (by unfold j;omega) eq
  obtain ⟨b,eb⟩ := h
  have u : (P:Int)=(layout w).C*b := by
    rw [eq,eb,span]
    rw [Int.mul_assoc (periodIndex w+1),Int.mul_comm b,←Int.mul_assoc]
  have bp : 0≤b := (Int.mul_le_mul_left s.2.1).mp (by rw [Int.mul_zero,←u];omega)
  refine ⟨b.toNat,Int.ofNat_inj.mp ?_⟩
  rw [Int.natCast_mul,Int.toNat_of_nonneg bp,Int.toNat_of_nonneg (by omega : 0≤(layout w).C),u]

theorem raw_least (w : Nat) :
    0<(layout w).C.toNat ∧
    (∃ N,∀ n,N≤n → raw w n=raw w (n+(layout w).C.toNat)) ∧
    (∀ N P,lossShift w N P → (layout w).C.toNat ∣ P) := by
  have p := (frame w).scale
  exact ⟨by omega,⟨(origin w*(layout w).C+(layout w).C).toNat,
    fun n hn => raw_period w n (by omega)⟩,fun _ _ h => h.divides⟩

theorem control_least (W : Wires w) :
    0<(layout w).C.toNat ∧
    (∃ N,∀ n,N≤n → game (W.rules false) n=game (W.rules false) (n+(layout w).C.toNat)) ∧
    (∀ N P,(∀n,N≤n → game (W.rules false) n=0 → game (W.rules false) (n+P)=0) →
      (layout w).C.toNat ∣ P) := by
  rw [←raw_game W]
  exact raw_least w

end FixedOctal.Board
