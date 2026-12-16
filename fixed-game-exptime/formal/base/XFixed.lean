import XMarkedWindow

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands

def fixedMark : Shape → Bool
  | .M | .b _ | .L _ | .padM | .padL _ | .J | .I | .ra | .rb | .rc => true
  | _ => false

def fixedWhole : Shape → Bool
  | .padM | .padL _ | .J | .I | .ra | .rb | .rc => true
  | _ => false

def fixedPair : Shape → Option (Shape × Shape)
  | .M => some (.padM,.Q)
  | .L b => some (.padL b,.Q)
  | .b b => some (.L b,.M)
  | _ => none

def oneSpot : Shape → Bool
  | .Q | .M | .b _ | .L _ | .padM | .padL _ | .J | .I | .ra | .rb | .rc => true
  | _ => false

theorem one_occ {w : Nat} {a : Shape} {k : Int}
    (h : oneSpot a=true) :
    Occurs (layout w).R (layout w).C a k ↔ k=0 := by
  cases a <;> simp_all [oneSpot,Occurs]

def fixedIn (a b : Shape) : Bool :=
  match trigger a b with
  | none => true
  | some (c,_) => !fixedMark c || (oneSpot a && oneSpot b)

set_option maxHeartbeats 5000000 in
theorem fixed_inputs {a b c : Shape} {v : Nat} (t : trigger a b=some (c,v))
    (h : fixedMark c=true) : oneSpot a=true ∧ oneSpot b=true := by
  have u : (shapes.all fun a => shapes.all (fixedIn a))=true := by decide +kernel
  have k := List.all_eq_true.mp (List.all_eq_true.mp u a (all_shapes a)) b (all_shapes b)
  simpa [fixedIn,t,h,Bool.and_eq_true_iff] using k

theorem fixed_ready {a : Shape} (h : oneSpot a=true) :
    ready a=true ∧ pSlot a=none ∧ aSlot a=none ∧ a≠.N := by
  cases a <;> simp_all [oneSpot,ready,single,pSlot,aSlot]

theorem fixed_active {w : Nat} (S : Signals w) {a : Site w} {i : Int}
    (h : fixedMark a.tag=true) : Active S a i ↔ i=0 := by
  have one : oneSpot a.tag=true := by cases k : a.tag <;> simp_all [fixedMark,oneSpot]
  constructor
  · rintro ⟨z,hz⟩
    have e := (one_occ one).mp (paintValue_occ S hz)
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos) (by rw [Int.zero_mul];exact e)
  · rintro rfl
    rw [Active,Int.zero_mul]
    have u := (fixed_ready one).1
    have p : chosen (layout w).R a.tag=0 := by simp [chosen,(fixed_ready one).2.2.2]
    exact ⟨_,p ▸ ready_value S u⟩

theorem fixed_slots {w : Nat} {a : Site w} (ha : legal a) (h : oneSpot a.tag=true) :
    a.primary=none ∧ a.auxiliary=none := by
  obtain ⟨_,p,q,_⟩ := fixed_ready h
  obtain ⟨s,t⟩ := ha
  rw [p] at s
  rw [q] at t
  exact ⟨by simpa using s,by simpa using t⟩

theorem fixed_fire_right {w : Nat} {S : Signals w} {a : Site w} {i : Int}
    (hh : fixedMark a.tag=true) (h : FireAt S a i) : i=0 := by
  rcases h with h|m
  · have e : i*(layout w).R=0 := by
      have s := a.tag
      cases es : a.tag <;> simp_all [fixedMark,WholeAt,AtOffset,physical]
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos) (by rw [Int.zero_mul];exact e)
  · obtain ⟨m⟩ := m
    obtain ⟨p,q⟩ := fixed_inputs m.names hh
    have p₀ := (one_occ p).mp (paintValue_occ S m.ap)
    have q₀ := (one_occ q).mp (paintValue_occ S m.bp)
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos) (by rw [Int.zero_mul,m.time,p₀,q₀,Int.zero_add])

theorem fixed_pair_info {c a b : Shape} (h : fixedPair c=some (a,b)) :
    oneSpot a=true ∧ oneSpot b=true ∧ trigger a b=some (c,defaultLow c) ∧
    donorValue a^^^donorValue b=defaultLow c := by
  cases c <;> simp [fixedPair] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals first | decide | (rename_i c; cases c <;> decide)

theorem fixed_fire_start {w : Nat} (S : Signals w) {c : Site w} (hc : legal c)
    (h : fixedMark c.tag=true) : FireAt S c 0 := by
  rw [FireAt,Int.zero_mul]
  by_cases p : fixedWhole c.tag=true
  · left
    cases es : c.tag <;> simp_all [fixedWhole,WholeAt,AtOffset,physical]
  · right
    have q : ∃ a b,fixedPair c.tag=some (a,b) := by
      cases e : c.tag <;> simp_all [fixedMark,fixedWhole,fixedPair]
    obtain ⟨t,u,tup⟩ := q
    obtain ⟨ha,hb,hz,hv⟩ := fixed_pair_info tup
    let a : Site w := ⟨t,none,none⟩
    let b : Site w := ⟨u,none,none⟩
    have aok : legal a := ⟨(fixed_ready ha).2.1.symm,(fixed_ready ha).2.2.1.symm⟩
    have bok : legal b := ⟨(fixed_ready hb).2.1.symm,(fixed_ready hb).2.2.1.symm⟩
    have cs : oneSpot c.tag=true := by cases k : c.tag <;> simp_all [fixedMark,oneSpot]
    obtain ⟨ps,as⟩ := fixed_slots hc cs
    have hr : target a.tag b.tag=some c.tag := by change target t u=some c.tag; simp [target,hz]
    have ba := ((exact_pair aok bok hc).mpr ⟨⟨c.tag,hr,rfl⟩,⟨.inl rfl,ps.symm⟩,⟨.inl rfl,as.symm⟩⟩)
      (fun s => (layout w).address (.fixed s))
      (fun i b => (layout w).address (.prim i b))
      (fun j b => (layout w).address (.aux j b))
    change Op.pair.form a b _ _ _ = _ at ba
    unfold Op.form Op.run at ba
    simp only [←evalAt_combine] at ba
    have aa := ready_value S (x:=a) (fixed_ready ha).1
    have bb := ready_value S (x:=b) (fixed_ready hb).1
    rw [chosen,ite_eq_right (fixed_ready ha).2.2.2] at aa
    rw [chosen,ite_eq_right (fixed_ready hb).2.2.2] at bb
    exact ⟨⟨a,b,aok,bok,hz,ba,0,0,by decide,_,_,aa,bb,hv.symm⟩⟩


theorem fixed_row {w : Nat} (S : Signals w) {a : Site w} (ha : legal a)
    (h : fixedMark a.tag=true) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  have md := period_size w
  have same : FireAt S a=Active S a := by
    funext i
    apply propext
    rw [fixed_active S h]
    exact ⟨fixed_fire_right h,fun e => e.symm ▸ fixed_fire_start S ha h⟩
  have nop : paired a.tag=false := by cases c : a.tag <;> simp_all [fixedMark,paired]
  have center_none : (fun j => paired a.tag=true ∧ center (periodIndex w) j)=NoneAt := by
    funext j
    simp [nop,NoneAt]
  rw [same,center_none]
  exact isolated md.1 md.2 (fun i p => by rw [(fixed_active S h).mp p];exact Int.dvd_zero _)

end FixedOctal.Board
