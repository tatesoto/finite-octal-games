import MovingDonorGeometry
import MovingDemandPalette
import MovingStrokeFace
import MovingShell

/-! Lift the witness table to the concrete rendered game. No timing bound
or no-collision statement is assumed. -/
namespace Moving.Addr.Demand
variable {n : Nat} {x y z : Mark}
open Moving.AddressBook
variable {k s i j m : Nat} {b : Role} {I : Ink}

def atSize (n s : Nat) (b : Role) :=
  loc n (donor b)+(info b).lead*s*span n

def lag (n s : Nat) := move n+s*span n

theorem lag_pos (n s : Nat) : 0<lag n s := by
  have := move_size n
  unfold lag;omega

theorem donor_active (hn : 15≤n) (ho : n%2=1) (hf : fixed b) (I : Ink) :
    0<atSize n I.s b ∧ render n (J n) I (atSize n I.s b)=label b := by
  obtain ⟨hv,_,_⟩ := fixed_sound n b hf
  constructor
  · unfold atSize
    have h : 3*span n<loc n (donor b) := (address (geometry hn) hv).1
    omega
  by_cases hq : donor b=.Q
  · have h : (info b).lead=0 ∧ label b=5 := by
      cases b <;> try contradiction
      all_goals exact ⟨rfl,rfl⟩
    rw [atSize,hq,h.1,h.2,Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
    have e : loc n .Q=crown n := by rw [loc,←crown_eq];simp
    rw [e];exact render_Q hn _ _
  have h : donor b≠.N ∧ paired (donor b)=none ∧
      singles (donor b)=some ((info b).lead,label b) := by
    cases b <;> try contradiction
    all_goals exact ⟨of_decide_eq_true rfl,rfl,rfl⟩
  rw [atSize,(book hn ho).main hn hv h.1 hq]
  exact I.single h.2.1 h.2.2 _

theorem first_gap (hn : 15≤n) (hx : x.valid n) (hy : y.valid n)
    (ht : y.time n+110≤x.time n) : loc n y+span n < loc n x := by
  have a := x.close hn hx
  have b := y.close hn hy
  have g := (pos (ell n)).2.2.2.2.1
  have w := Int.mul_le_mul_of_nonneg_right ht (Int.le_of_lt g)
  rw [Int.add_mul] at w
  have : y.addr n+C (ell n)<x.addr n := by unfold C at *;omega
  rw [←loc_ok hn hx,←loc_ok hn hy,←span_eq] at this
  omega

theorem before (hn : 15≤n) (hs : top n<s) (hx : x.valid n)
    (he : (k,b)∈supply (role n x)) (hi : whenNeeded (role n x) k*s≤i)
    (hj : j≤2) (hm : m+j*radix n=loc n x+i*span n) :
    atSize n s b+lag n s<m := by
  obtain ⟨hf,hw,_⟩ := entry_ok _ _ he
  obtain ⟨hb,_,_⟩ := fixed_sound n b hf
  have hmove := move_size n
  have hspan := AddressBook.size n
  have hjr := Nat.mul_le_mul_right (radix n) hj
  have hmul := Nat.mul_le_mul_right (span n) hi
  unfold atSize lag
  rcases Nat.eq_or_lt_of_le (show (info b).lead+1≤whenNeeded (role n x) k from hw) with h|h
  · have hp := first_gap hn hx hb (close_entry hn hx he h.symm)
    rw [←h,Nat.succ_mul,Nat.add_mul] at hmul
    omega
  · have hq : loc n (donor b)<top n*span n := (address (geometry hn) hb).2
    have htop := Nat.mul_le_mul_right (span n) (Nat.le_of_lt hs)
    have hlow : 3*span n<loc n x := (address (geometry hn) hx).1
    have heq := Nat.mul_le_mul_right (span n) (Nat.mul_le_mul_right s h)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_mul,Nat.add_mul] at heq
    omega


theorem partner (hn : 15≤n) (ho : n%2=1) (hx : x.valid n)
    (he : (k,b)∈supply (role n x)) (hmk : x=.X 1 → k≤7)
    (hj : j=0 ∨ j=2) (hm : m+j*radix n=loc n x+i*span n)
    (ht : atSize n I.s b+lag n I.s<m) :
    (render n (J n) I (m-(atSize n I.s b+lag n I.s)) : Int)=request k b := by
  have hd := (fixed_sound n b (entry_ok _ _ he).1).1
  let a := m-(atSize n I.s b+lag n I.s)
  let p : Int := i-↑((info b).lead*I.s)-I.s
  have e : (a:Int) = x.addr n-(donor b).addr n-split n + p*C (ell n)
      + (-(j:Int))*R (ell n) := by
    have ex := congrArg (fun t : Nat => (t:Int)) hm
    simp only [Int.natCast_add,Int.natCast_mul,loc_ok hn hx,span_eq,radix_eq] at ex
    unfold a p
    rw [Int.natCast_sub (Nat.le_of_lt ht)]
    simp only [atSize,lag,Int.natCast_add,Int.natCast_mul,span_eq,loc_ok hn hd,split_eq]
    rw [Int.sub_mul,Int.sub_mul,Int.neg_mul]
    omega
  have ha : ¬marked n (a%radix n) := by
    rintro ⟨z,hz,hp⟩
    have eq : (↑(a%radix n):Int) = (↑(loc n z%radix n):Int) := congrArg Nat.cast hp
    rw [Int.natCast_emod,Int.natCast_emod,loc_ok hn hz,radix_eq,e,
        Int.add_mul_emod_self_right,(formula (ell n)).2,←Int.mul_assoc,
        Int.add_mul_emod_self_right] at eq
    exact free_entry hn ho hx hz he eq
  have hv := render_ordinary n (J n) I a (Nat.sub_pos_of_lt ht) ha
  have hj' : (-(j:Int))%2=0 := by omega
  rw [e,translate,ite_eq_left hj',periodic] at hv
  exact hv.trans (at_donor hn ho hx he hmk)

theorem fed (hn : 15≤n) (ho : n%2=1) (hs : top n<I.s) (hx : x.valid n)
    (he : (k,b)∈supply (role n x)) (hmk : x=.X 1 → k≤7)
    (hi : whenNeeded (role n x) k*I.s≤i) (hj : j=0 ∨ j=2)
    (hm : m+j*radix n=loc n x+i*span n) :
    Bands.Feed (render n (J n) I) (lag n I.s) m k := by
  have ht := before hn hs hx he hi (show j≤2 by omega) hm
  have hp := partner (I:=I) hn ho hx he hmk hj hm ht
  obtain ⟨h₁,h₂⟩ := donor_active hn ho (entry_ok _ _ he).1 I
  have hc := (entry_ok _ _ he).2.2
  have hl : request k b≤3 := hc.2.1
  unfold request at hl hp
  have hg : label b ^^^ k<2^2 := by rw [Nat.xor_comm];omega
  refine ⟨_,h₁,lag_pos _ _,ht,?_,?_⟩
  · rw [h₂]; exact (Bands.same_band 2 _ _).mp hg
  · rw [h₂,Nat.xor_comm];omega


def xy : Role → Bool
  | .Xp | .Xa | .Xs | .Yp | .Ys | .Yz => true
  | _ => false

theorem xy_of_early (h : earlyX (role n x)) : ∃ i, x=.X i := by
  cases x <;> try contradiction
  case X i => exact ⟨i,rfl⟩
  case L e | pL e | E0 e => cases e <;> contradiction
  case Y i | U i | T i | pX i =>
    simp only [role,catX,catY] at h;split at h <;> try contradiction
    split at h <;> contradiction
  case K i j | B i j | S i | R i =>
    simp only [role] at h;split at h <;> contradiction
  case phase c | phase2 c | pPhase2 c =>
    cases c
    · contradiction
    · simp only [role,catY] at h
      split at h <;> try contradiction
      split at h <;> contradiction

theorem xy_of_role (h : xy (role n x)) : ∃ i, x=.X i ∨ x=.Y i := by
  cases x <;> try contradiction
  case X i => exact ⟨i,.inl rfl⟩
  case Y i => exact ⟨i,.inr rfl⟩
  case L e | pL e | E0 e => cases e <;> contradiction
  case U i | T i | pX i =>
    simp only [role,catX,catY] at h;split at h <;> try contradiction
    split at h <;> contradiction
  case K i j | B i j | S i | R i =>
    simp only [role] at h;split at h <;> contradiction
  case phase c | phase2 c | pPhase2 c =>
    cases c
    · contradiction
    · simp only [role,catY] at h
      split at h <;> try contradiction
      split at h <;> contradiction


theorem role_Q (h : role n x=.Q) : x=.Q := by
  cases x <;> try contradiction
  case Q => rfl
  case L e | pL e | E0 e => cases e <;> contradiction
  case X i | Y i | U i | T i | pX i =>
    simp only [role,catX,catY] at h;split at h <;> try contradiction
    split at h <;> contradiction
  case K i j | B i j | S i | R i =>
    simp only [role] at h;split at h <;> contradiction
  case phase c | phase2 c | pPhase2 c =>
    cases c
    · contradiction
    · simp only [role,catY] at h
      split at h <;> try contradiction
      split at h <;> contradiction

theorem lower_alt (a : Role) {u : Nat} (h : u∈(info a).labels)
    (h1 : 4≤k) (h2 : k<16) (h3 : k<u) :
    desired a k ∨ (a=.Q ∧ k=4) ∨ (xy a ∧ u=11 ∧ k=8) := by
  have aux : ∀ r : Role, (info r).labels.all fun v => (List.range 16).all fun z =>
      decide (4≤z → z<v →
        desired r z ∨ (r=.Q ∧ z=4) ∨ (xy r ∧ v=11 ∧ z=8)) := by
    intro r
    cases r <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (aux a) u h) k
    (List.mem_range.mpr h2)) h1 h3

theorem raised {u : Nat} (hu : labelled n x u) (hx : earlyX (role n x))
    (hk : 8<k) (hku : k<u) : ∃ i, x=.X i ∧ u=11 := by
  obtain ⟨i,rfl⟩ := xy_of_early hx
  refine ⟨i,rfl,?_⟩
  have h := hu.1
  simp only [role,catX] at h
  split at h
  · simp [info] at h;omega
  · split at h <;> simp [info] at h <;> omega

end Moving.Addr.Demand
