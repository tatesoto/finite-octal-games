import MovingDonorWires
import MovingStamp

/-! Positive contacts on Y use the true INPUT to the gate. A false
NOR output in the allocated main interval has a live input wire. -/
namespace Moving.Addr.Demand
variable {n : Nat} {x y z : Mark}
open Moving.AddressBook StopOctal
variable {k s i j m : Nat} {I : Ink}
variable {F : Rules} {ι : Type} {d r t : ι} {A : Catalogue.Index d r t}
  {β : Nat} {N : Switch.Program ι} {V : ι → Early.Sig}

theorem copy_of (h : i<A.n ∧ i≠1) : ∃ b u, A.atGate b u=i := by
  by_cases p : i=0 ∨ i%2=1
  · obtain ⟨u,hu⟩ := (A.primary i).mp (by unfold Catalogue.Primary;omega)
    exact ⟨false,u,hu⟩
  · obtain ⟨u,hu⟩ := (A.auxiliary i).mp (by unfold Catalogue.Auxiliary;omega)
    exact ⟨true,u,hu⟩

theorem input_time (h : Switch.Solves (27*s) (8*(s+β)) N V)
    {a : Switch.Source ι} (v : Switch.read V a i) : 27*s ≤ i := by
  cases a
  case one u => exact ((h u i).mp v).1
  case sum u w =>
    obtain ⟨l,b,hl,_,e⟩ := v
    have := ((h u l).mp hl).1
    omega

theorem input_value (A : Catalogue.Index d r t) {a : Switch.Source ι}
    (v : Switch.read V a (i+14*s)) :
    render A.n (J A.n) (system A s V) (loc A.n (origin A a)+i*span A.n)=8 := by
  cases a with
  | one u =>
    have hz : Mark.valid A.n (.T (A.atGate false u)) := same_site A false u
    rw [origin,(book A.many A.odd).main A.many hz (by simp) (by simp)]
    change dropInk ((system A s V).bit (A.atGate false u) (i+14*s)) 2
      (if 0<A.atGate false u ∧ A.atGate false u%2=0 then 11 else 8)=8
    rw [selected,ite_eq_right (fun h => Bool.false_ne_true ((auxiliary A false u).mp h))]
    exact dropInk.true_at v _ _
  | sum u w =>
    have hz : Mark.valid A.n (.B (A.atGate false u) (A.atGate true w)) :=
      (src_valid A (.sum u w)).1
    rw [origin,(book A.many A.odd).main A.many hz (by simp) (by simp)]
    change dropInk (Early.both ((system A s V).bit (A.atGate false u))
      ((system A s V).bit (A.atGate true w)) (i+14*s)) 2 8=8
    rw [selected,selected]
    exact dropInk.true_at v _ _

theorem read_wire (hc : Control F A β N) (hb : top A.n<β) {c : Bool} {u : ι}
    {a : Switch.Source ι} {δ : Nat} (ha : (a,δ)∈N u)
    (hr : Switch.read V a (i+14*s)) (hm : m=loc A.n (target A c u)+(i+(8*β+δ))*span A.n) :
    Bands.Wire F (render A.n (J A.n) (system A s V)) m 8 := by
  have hs := (src_valid A a).1
  have ht := (tgt_valid A c u).1
  have h : 3*span A.n<loc A.n (origin A a) ∧ loc A.n (origin A a)<top A.n*span A.n :=
    address (geometry A.many) hs
  have hq := Nat.mul_le_mul_right (span A.n) (show top A.n≤8*β+δ by omega)
  rw [Nat.add_mul] at hm
  have hv : loc A.n (origin A a)+i*span A.n ≤ m := by omega
  apply wire_from _ (by omega) hv (input_value A hr)
  apply hc
  refine .inr (.inr (.inr (.inr ⟨c,u,a,δ,ha,?_⟩)))
  rw [Int.natCast_sub hv,Int.natCast_add,←loc_ok A.many ht,←loc_ok A.many hs,←span_eq,
    ←Int.natCast_mul]
  omega

theorem from_Y (hc : Control F A β N) (hb : top A.n<β)
    (h : Switch.Solves (27*s) (8*(s+β)) N V) {a : Nat}
    (spot : HighSpot A.n (system A s V) m 11 (.Y a) i j) :
    Bands.Wire F (render A.n (J A.n) (system A s V)) m 8 := by
  obtain ⟨hi,hj⟩ := Y_form (A:=A) spot
  rcases hj with rfl|⟨rfl,hn⟩
  · exact from_twin hc spot
  obtain ⟨c,u,rfl⟩ := copy_of (A:=A) (i:=a) spot.valid
  rw [selected] at hn
  change 5*s≤i at hi
  change ¬V u (i+22*s) at hn
  have hp : Switch.fired V (8*(s+β)) N u (i+22*s) := by
    apply Classical.byContradiction
    exact fun hf => hn ((h u _).mpr ⟨by omega,hf⟩)
  obtain ⟨src,δ,ha,q,hr,heq⟩ := hp
  have ht := input_time h hr
  let y := q-14*s
  have eq : q=y+14*s := by unfold y;omega
  rw [eq] at hr
  have ei : i=y+(8*β+δ) := by omega
  have hm : m=loc A.n (target A c u)+i*span A.n := by
    have hv := spot.coord
    rw [Nat.zero_mul,Nat.add_zero] at hv
    exact hv
  exact read_wire hc hb ha hr (by rw [←ei]; exact hm)

theorem fill_spot (hc : Control F A β N) (hb : top A.n<β) (hs : top A.n<s)
    (h : Switch.Solves (27*s) (8*(s+β)) N V)
    (spot : HighSpot A.n (system A s V) m (render A.n (J A.n) (system A s V) m) x i j)
    (hk : 4≤k) (h16 : k<16) (hval : k<render A.n (J A.n) (system A s V) m) :
    Bands.Wire F (render A.n (J A.n) (system A s V)) m k ∨
      Bands.Feed (render A.n (J A.n) (system A s V)) (move A.n+s*span A.n) m k := by
  rcases wire_or_feed A.many A.odd hs spot hk h16 hval with h'|⟨hm,rfl⟩|⟨⟨a,ha⟩,hu,rfl⟩
  · exact .inr h'
  · rw [hm]; exact .inl (from_Q hc _)
  · rw [hu] at spot
    rcases ha with rfl|rfl
    · exact .inl (from_X hc spot)
    · exact .inl (from_Y hc hb h spot)


theorem fill_all (hc : Control F A β N) (hb : top A.n<β) (hs : top A.n<s)
    (h : Switch.Solves (27*s) (8*(s+β)) N V) (m k : Nat)
    (hk : 4≤k) (h16 : k<16) (hval : k<render A.n (J A.n) (system A s V) m) :
    Bands.Wire F (render A.n (J A.n) (system A s V)) m k ∨
      Bands.Feed (render A.n (J A.n) (system A s V)) (move A.n+s*span A.n) m k := by
  obtain ⟨x,i,j,spot⟩ := high_spot A.many A.odd (awake A h)
    (Nat.le_trans hk (Nat.le_of_lt hval))
  exact fill_spot hc hb hs h spot hk h16 hval

open Uniform WordCode

theorem supply_actual {D : Design ι} {K : Fabric D} {L : Line}
    {A : Catalogue.Index K.erase (K.raise false) (K.raise true)}
    {V : K.κ → Early.Sig} (P : Plate K A (J A.n) L) {e : Nat}
    (hb : top A.n<L.a.beta) (hs : top A.n<L.s e)
    (h : Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V) :
    ∀ m k, 4≤k → k<16 → k<render A.n (J A.n) (system A (L.s e) V) m →
    Bands.Wire (parse (L.word e 4)) (render A.n (J A.n) (system A (L.s e) V)) m k ∨
      Bands.Feed (render A.n (J A.n) (system A (L.s e) V))
        (move A.n+L.s e*span A.n) m k :=
  fill_all (A:=A) (fun k => ((P.actual e).one k).mpr) hb hs h


end Moving.Addr.Demand
