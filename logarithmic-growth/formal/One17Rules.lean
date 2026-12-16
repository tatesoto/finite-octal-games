import One17Period
import One17Labels

/-! Literal finite rules of the 17-slot selector. The variable argument
is a finite list of wires; an optional wire can be included individually.
The set circuit must separately justify that any supplied wires produce
the desired high-label pattern. -/
namespace StopOctal.One17

inductive Wire where
  | seed (km1 : Nat) (s : Fin 3)
  | lag (jm1 : Nat) (s : Fin 3)
  | mask (tm2 : Nat) (s : Fin 2)
deriving DecidableEq

def amount : Wire → Nat
  | .seed u i => 686273+u*C+(13+i.val)*D
  | .lag u i => 1112259+u*C+(13+i.val)*D
  | .mask u i => 1145039+u*C+(10+i.val)*D

def fixed : List Nat := [1308800,1312648,65664,2735141] ++
  (List.range 3).map (fun i => 227525+(13+i)*D) ++
  (List.range 13).map (fun i => 1083195-i*D) ++
  (List.range 13).map (fun i => 198461-i*D) ++
  ((List.range 13).filter (· != 10)).map (fun i => 1476401-i*D)

theorem fixed_check :
    fixed.length=45 ∧ fixed.all (fun t => decide (
      32768<t ∧ t<3000000 ∧ (t%2=1 ∨ t=65664 ∨ t=1308800 ∨ t=1312648)))=true := by
  decide +kernel

theorem wire_check (w : Wire) : 32768<amount w ∧ amount w%2=1 := by
  cases w <;> simp only [amount,C,D] <;> omega

def One (ws : List Wire) (t : Nat) :=
  Base t ∨ t∈fixed ∨ t∈ws.map amount

instance (ws : List Wire) (t : Nat) : Decidable (One ws t) := by unfold One;infer_instance

def digit (ws : List Wire) (t : Nat) :=
  (if Take t then 1 else 0) + (if One ws t then 2 else 0) + (if t=d then 4 else 0)

def rules (ws : List Wire) : Rules where
  width := 3000000 + (ws.map amount).sum
  digit := digit ws

variable {t p a : Nat} {ws : List Wire}

theorem literal (ws : List Wire) (t : Nat) :
    (rules ws).digit t<8 ∧
    ((rules ws).digit t |>.testBit 0)=decide (Take t) ∧
    ((rules ws).digit t |>.testBit 1)=decide (One ws t) ∧
    ((rules ws).digit t |>.testBit 2)=decide (t=d) := by
  simp only [rules,digit]
  by_cases h0 : Take t <;> by_cases h1 : One ws t <;>
    simp only [h0,h1,ite_true,ite_false,decide_true,decide_false] <;>
    by_cases h2 : t=d <;> simp only [h2,ite_true,ite_false,decide_true,decide_false] <;> decide

theorem take_iff (ws : List Wire) (t : Nat) : allow (rules ws) 0 t ↔ Take t := by
  unfold allow
  rw [(literal ws t).2.1,decide_eq_true_eq]
  exact ⟨fun e => e.2.2, fun e => ⟨by unfold Take at e;omega,
    by unfold Take at e;simp only [rules];omega,e⟩⟩

theorem split_iff (ws : List Wire) (t : Nat) : allow (rules ws) 2 t ↔ t=d := by
  unfold allow
  rw [(literal ws t).2.2.2,decide_eq_true_eq]
  exact ⟨fun e => e.2.2,fun e => ⟨by rw [e];decide,by rw [e];simp only [rules,d];omega,e⟩⟩

theorem one_iff (ws : List Wire) (t : Nat) : allow (rules ws) 1 t ↔ One ws t := by
  unfold allow
  rw [(literal ws t).2.2.1,decide_eq_true_eq]
  refine ⟨fun e => e.2.2,fun e => ?_⟩
  have h : 0<t ∧ t≤(rules ws).width := by
    simp only [rules]
    rcases e with h|h|h
    · have := base_bounds h;omega
    · have := of_decide_eq_true (List.all_eq_true.mp fixed_check.2 t h)
      omega
    · have := mem_le_sum h
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      have := wire_check w
      omega
  exact ⟨h.1,h.2,e⟩

theorem hardware (ws : List Wire) : Hardware (rules ws) where
  whole := take_iff ws
  split := split_iff ws
  short t ht := by
    rw [one_iff]
    refine ⟨?_,fun h => .inl h⟩
    rintro (h|h|h)
    · exact h
    · have := of_decide_eq_true (List.all_eq_true.mp fixed_check.2 t h)
      omega
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      have := wire_check w
      omega
  repair := (one_iff _ _).mpr (.inr (.inl (by decide)))
  carry := (one_iff _ _).mpr (.inr (.inl (by decide)))
  endfix := (one_iff _ _).mpr (.inr (.inl (by decide)))
  kind t ht := by
    rcases (one_iff ws t).mp ht with h|h|h
    · exact .inl h
    · exact .inr (of_decide_eq_true (List.all_eq_true.mp fixed_check.2 t h)).2.2
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      exact .inr (.inl (wire_check w).2)

/-- A moving seed uses the single slot 13, with one-based index k.
The displayed quantity is the *amount*, not a claim of disjointness
from an arbitrary pre-existing list. -/
theorem moving (k : Nat) (hk : 1≤k) :
    amount (.seed (k-1) 0) = k*C-599487 := by
  simp only [amount,C,D,Fin.val_zero]
  omega

theorem selective {f : Nat → Nat} (ws : List Wire) (h : Shape f)
    (hl : Labels (rules ws) f) :
    (∀ n, game (rules ws) n=f n) ∧
    (∀ n, game (rules ws) n≤529) ∧
    (∀ p, HasPeriod (fun n => game (rules ws) n=0) p ↔
      ∃ k, p=k*C ∧ HasPeriod (visible f) k) ∧
    (EventuallyPeriodic (fun n => game (rules ws) n=0) ↔
      EventuallyPeriodic (visible f)) := by
  rw [h.realized (hardware ws) hl]
  exact ⟨fun _ => rfl,h.max,h.all_periods,h.equivalence⟩

end StopOctal.One17
