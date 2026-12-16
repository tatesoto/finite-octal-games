import ShortTower
import XAt

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands StopOctal


theorem early_label {w n : Nat} (S : Signals w) (h : n≤2*Wires.radius w) :
    lab S n=low w n := by
  apply (paint S (low w) (low_lt w) (low_par w)).unmarked
  rintro ⟨z,t⟩
  have late := (paint S (low w) (low_lt w) (low_par w)).high_past t
  have rp := (layout w).rpos
  have e : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have b := (frame w).scale
  omega

theorem early_center {w n : Nat} (h : n≤2*Wires.radius w) : ¬Center w n := by
  rintro ⟨a,k,ha,_,hk,e⟩
  have m := (base_range w a ha).1
  have rp := (layout w).rpos
  have r : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have b := (frame w).scale
  have g := Int.mul_le_mul_of_nonneg_right hk (show 0≤(layout w).C by omega)
  rw [Int.one_mul] at g
  omega

theorem early_crown {w n : Nat} (h : n≤2*Wires.radius w) :
    EarlyQ w n ↔ col w n=crownCol w := by
  constructor
  · rintro ⟨i,_,u⟩
    exact crown_rail_col u
  · intro u
    obtain ⟨i,v⟩ := crown_rail u
    refine ⟨i,?_,v⟩
    apply Classical.byContradiction
    intro q
    have rp := (layout w).rpos
    have hw : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
    have bu := (crown_bounds w).1
    have g := Int.mul_le_mul_of_nonneg_right (by omega : i≤periodIndex w+1) (by omega : 0≤(layout w).R)
    rw [←span w] at g
    have := (frame w).scale
    omega

theorem early_formula {w n : Nat} (S : Signals w) (p : 0<n)
    (h : n≤2*Wires.radius w) :
    lab S n=nominal w n ^^^ (2*(decide (col w n=crownCol w)).toNat) := by
  classical
  rw [early_label S h,low,ite_eq_right (by omega : n≠0),ite_eq_right (early_center h),early_crown h]
  by_cases e : col w n=crownCol w <;> simp [e]


private theorem one_page {w k : Nat} (p : 0<k) (q : k≤Wires.radius w) :
    col w k=k ∧ nominal w k=k%2+2*(J w k).toNat := by
  have rp := (layout w).rpos
  have r : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have c : (k:Int)-1<(layout w).R := by omega
  have e : col w k=k := by
    unfold col column
    rw [Int.emod_eq_of_lt (by omega) c]
    omega
  refine ⟨e,?_⟩
  unfold nominal Phase.background
  have pg : Phase.page (layout w).R k=0 := Int.ediv_eq_zero_of_lt (by omega) c
  change Phase.column (layout w).R k=k at e
  rw [pg,e,show ((k:Int)%2).toNat=k%2 by omega]
  simp

private theorem odd_no_mask {w k : Nat} (h : k%2=1) :
    J w k=false ∧ (k:Int)≠crownCol w := by
  refine ⟨?_,?_⟩
  · cases q : J w k
    · rfl
    · have := (column_ledger w).2.2.1 k q;omega
  · have := (crown_bounds w).2.2.2.1;omega

theorem initial_chart {w n : Nat} (S : Signals w) (h : n≤2*Wires.radius w) :
    lab S n=FixedOctal.Start.chart (Wires.radius w) (mask w) n := by
  by_cases z : n=0
  · subst n
    rw [early_label S h]
    simp [low,FixedOctal.Start.chart]
  have npos : 0<n := by omega
  rw [early_formula S npos h]
  by_cases b₀ : n≤Wires.radius w
  · obtain ⟨c,j⟩ := one_page npos b₀
    rw [c,j,FixedOctal.Start.first_page npos b₀]
    unfold FixedOctal.Start.first mask
    rcases Nat.mod_two_eq_zero_or_one n with b|b
    · rw [b]
      have e (x y : Bool) :
        0+2*x.toNat ^^^ (2*y.toNat)=(if 0=1 then 1 else if x^^y then 2 else 0) := by
        cases x <;> cases y <;> decide
      exact e _ _
    · obtain ⟨g,u⟩ := odd_no_mask (w:=w) b
      simp [b,g,u]
  · let k := n-Wires.radius w
    have p : 0<k := by dsimp [k];omega
    have t : k≤Wires.radius w := by dsimp [k];omega
    obtain ⟨c,j⟩ := one_page p t
    have r : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by have := (layout w).rpos;omega)
    have en : (n:Int)=(k:Int)+1*(layout w).R := by dsimp [k];omega
    have col : col w n=k := by rw [en,translate_col,c]
    have shift : nominal w n=nominal w k^^^2 := by
      unfold nominal
      rw [en,Phase.slide (layout w).rpos (layout w).r_even]
      rfl
    rw [col,shift,j]
    have ep : k%2=n%2 := by have := (layout w).r_even;dsimp [k];omega
    change ((k%2+2*(J w k).toNat)^^^2)^^^(2*(decide ((k:Int)=crownCol w)).toNat) =
      FixedOctal.Start.chart (Wires.radius w) (mask w) n
    rw [ep]
    simp only [FixedOctal.Start.chart,ite_eq_right z,ite_eq_right b₀]
    change ((n%2+2*(J w k).toNat)^^^2)^^^(2*(decide ((k:Int)=crownCol w)).toNat) =
      if n%2=1 then 3 else if mask w k then 0 else 2
    unfold mask
    rcases Nat.mod_two_eq_zero_or_one n with b|b
    · rw [b]
      have e (x y : Bool) :
        (0+2*x.toNat ^^^ 2)^^^(2*y.toNat)=(if 0=1 then 3 else if x^^y then 0 else 2) := by
        cases x <;> cases y <;> decide
      exact e _ _
    · obtain ⟨g,u⟩ := odd_no_mask (w:=w) (ep.trans b)
      simp [b,g,u]

theorem lab_start {w : Nat} (W : Wires w) (S : Signals w) (s : Bool) :
    Moving.Bands.Start (W.rules s) (lab S) (Wires.radius w) := by
  let p := W.caps s
  have rp := (layout w).rpos
  have rr : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact initial_chart S (by omega)
  · intro n z h k
    refine ⟨(p.whole _ (by omega)).mpr ⟨z,h,.inl k⟩,?_⟩
    rw [initial_chart S (by omega),FixedOctal.Start.first_page z h]
    simp [FixedOctal.Start.first,k]
  · intro n z h k
    have f := initial_chart S (n:=n) (by omega)
    rw [FixedOctal.Start.first_page z h] at f
    cases b : mask w n with
    | false =>
      refine .inr ⟨?_,by simp [f,FixedOctal.Start.first,k,b]⟩
      intro q
      simpa [k,b] using ((p.whole _ (by omega)).mp q).2.2
    | true =>
      exact .inl ⟨(p.whole _ (by omega)).mpr ⟨z,h,.inr b⟩,by simp [f,FixedOctal.Start.first,k,b]⟩
  · have c := p.many
    exact (initial_chart S (by omega)).trans p.start_four
  · intro n p₀ h
    have n0 : n≠0 := by omega
    have n1 : ¬n≤Wires.radius w := by omega
    refine ⟨fun q => n1 ((p.whole _ h).mp q).2.1,?_⟩
    rw [initial_chart S h,initial_chart S (by omega),
      FixedOctal.Start.first_page (n:=n-Wires.radius w) (by omega) (by omega)]
    simp only [FixedOctal.Start.chart,ite_eq_right n0,ite_eq_right n1,FixedOctal.Start.first]
    have ev := p.even
    have e : (n-Wires.radius w)%2=n%2 := by omega
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one n with k|k
    · rw [k]
      cases mask w (n-Wires.radius w) <;> decide
    · simp [k]

end FixedOctal.Board
