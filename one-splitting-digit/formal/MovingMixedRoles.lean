import MovingDemandCheck

/-! Allowed high/low tests cannot point to a paired column or to Q.
These are the only columns whose low values can differ from bg. -/
namespace Moving.Addr.Demand
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

def risky : Role → Bool
  | .Q | .N | .Xp | .Xa | .Xs | .Yp | .Yz | .Ys
  | .FYp | .FYz | .FYs | .FFYp | .FFYz | .FFYs
  | .pFFYp | .pFFYz | .pFFYs => true
  | _ => false

def danger : List Int := (roles.filter risky).map fun a => (info a).phi

theorem risky_in {c : Role} (h : risky c) : (info c).phi ∈ danger :=
  List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨roles_all _,h⟩,rfl⟩

def avoids (a b : Role) :=
  !permitted false a b || !((info a).labels.any fun u => (info b).labels.any fun v =>
    relevant a b u v) || decide ((info a).phi-(info b).phi-15000∉danger)

set_option maxHeartbeats 3000000 in
theorem avoids_all (a : Role) : roles.all (avoids a) := by
  cases a <;> decide +kernel

theorem nonrisk {a b c : Role} {u v : Nat} (ha : u∈(info a).labels)
    (hb : v∈(info b).labels) (hp : permitted false a b) (hr : relevant a b u v)
    (hc : (info a).phi-(info b).phi-15000=(info c).phi) : ¬risky c := by
  intro h
  have hv : (info a).labels.any (fun p => (info b).labels.any fun q => relevant a b p q) :=
    List.any_eq_true.mpr ⟨_,ha,List.any_eq_true.mpr ⟨_,hb,hr⟩⟩
  have t := List.all_eq_true.mp (avoids_all a) b (roles_all b)
  have l : (info a).phi-(info b).phi-15000∉danger := by
    simpa only [avoids,hp,hv,Bool.not_true,Bool.false_or,decide_eq_true_eq] using t
  exact l (by rw [hc]; exact risky_in h)

theorem no_end {a : Role} {v : Nat} (ha : v∈(info a).labels) (h : v<16) :
    ¬endRole a := by
  cases a <;> try intro e <;> try contradiction
  all_goals simp [info] at ha;omega


def lock : Mark → Option Mark
  | .M => some .Q
  | .L e => some (.pL e)
  | .W => some (.L .V)
  | .WW => some (.L .H)
  | .phase _ | .phase2 _ => some (.L .D)
  | .U _ | .T _ => some (.E0 .D)
  | _ => none

def toMark : Role → Option Mark
  | .Q => some .Q
  | .pLD => some (.pL .D)
  | .pLG => some (.pL .G)
  | .pLH => some (.pL .H)
  | .pLV => some (.pL .V)
  | .pLC => some (.pL .C₀)
  | .D => some (.E0 .D)
  | .LD => some (.L .D)
  | .LH => some (.L .H)
  | .LV => some (.L .V)
  | _ => none

def mate : Role → Option Mark
  | .M => some .Q
  | .LD => some (.pL .D)
  | .LG => some (.pL .G)
  | .LH => some (.pL .H)
  | .LV => some (.pL .V)
  | .LC => some (.pL .C₀)
  | .W => some (.L .V)
  | .WW => some (.L .H)
  | .FO | .FFO | .FYs | .FYz | .FYp | .FFYs | .FFYz | .FFYp => some (.L .D)
  | .Ts | .Tp | .Ta | .Uz | .Up | .Us => some (.E0 .D)
  | _ => none

theorem restriction (n : Nat) (x : Mark) : mate (role n x)=lock x ∧
    (toMark (role n x)=none ∨ toMark (role n x)=some x) := by
  cases x
  all_goals try exact ⟨rfl,.inl rfl⟩
  all_goals try exact ⟨rfl,.inr rfl⟩
  case L e | pL e | E0 e =>
    cases e <;> first | exact ⟨rfl,.inl rfl⟩ | exact ⟨rfl,.inr rfl⟩
  case X i | Y i | U i | T i | pX i =>
    simp only [role,catX,catY];split <;> try exact ⟨rfl,.inl rfl⟩
    split <;> exact ⟨rfl,.inl rfl⟩
  case K i j | B i j | S i | R i =>
    simp only [role];split <;> exact ⟨rfl,.inl rfl⟩
  case phase c | phase2 c | pPhase2 c =>
    cases c
    · exact ⟨rfl,.inl rfl⟩
    · simp only [role,catY];split <;> try exact ⟨rfl,.inl rfl⟩
      split <;> exact ⟨rfl,.inl rfl⟩

set_option maxHeartbeats 2000000 in
theorem insured_roles (a : Role) :
    roles.all (fun b => !insured a b || decide (mate a=toMark b ∧ toMark b≠none)) := by
  cases a <;> decide +kernel

theorem locked (h : insured (role n x) (role n y)) : lock x=some y := by
  have e := List.all_eq_true.mp (insured_roles (role n x)) (role n y) (roles_all _)
  simp only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq] at e
  rw [←(restriction n x).1,e.1]
  exact (restriction n y).2.resolve_left e.2


theorem shift_rule (n : Nat) (x : Mark) :
    shift (role n x)=if x=.N then 2 else 0 := by
  cases x <;> try rfl
  case L e | pL e | E0 e => cases e <;> rfl
  case X i | Y i | U i | T i | pX i =>
    simp only [role,catX,catY];split <;> try rfl
    split <;> rfl
  case K i j | B i j | S i | R i =>
    simp only [role];split <;> rfl
  case phase c | phase2 c | pPhase2 c =>
    cases c
    · rfl
    · simp only [role,catY];split <;> try rfl
      split <;> rfl

end Moving.Addr.Demand
