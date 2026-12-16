import One17Wiring

namespace StopOctal.One17.Delays

def seeds (d : Delays) :=
  d.E.flatMap fun t => (List.finRange 3).map (Wire.seed t)
def lags (d : Delays) :=
  d.J.flatMap fun t => (List.finRange 3).map (Wire.lag t)
def masks (d : Delays) :=
  d.B.flatMap fun t => (List.finRange 2).map (Wire.mask t)
def full (d : Delays) := d.seeds ++ d.lags ++ d.masks
def extra (d : Delays) (u : Nat) := Wire.lag u 1 :: Wire.lag u 2 :: d.full
def augmented (d : Delays) (t : Nat) := {d with E:=t::d.E}
def moving (d : Delays) (u t : Nat) := Wire.seed t 0 :: d.extra u

variable {d : Delays} {u t : Nat}

@[simp] theorem full_seed (q : Fin 3) : Wire.seed t q∈d.full ↔ t∈d.E := by
  simp [full,seeds,lags,masks]

@[simp] theorem full_lag (q : Fin 3) : Wire.lag t q∈d.full ↔ t∈d.J := by
  simp [full,seeds,lags,masks]

@[simp] theorem full_mask (q : Fin 2) : Wire.mask t q∈d.full ↔ t∈d.B := by
  simp [full,seeds,lags,masks]

theorem direct (x : d.Solution) : x.Wiring d.full where
  cover _ ht q := .inl ((full_seed q).mpr ht)
  seeds _ ht := (full_seed _).mp ht
  delays _ ht q := (full_lag q).mpr ht
  lags _ ht := (full_lag _).mp ht
  masks _ ht q := (full_mask q).mpr ht
  primary _ ht := (full_mask _).mp ht

theorem one_digit (x : (d.augmented t).Solution) (hf : ∃ j, x.L j ∧ t=j+u) :
    x.Wiring (d.moving u t) where
  cover b hb q := by
    rcases List.mem_cons.mp hb with rfl|he
    · by_cases hq : q=0
      · subst q;exact .inl (.head _)
      obtain ⟨j,hj,hk⟩ := hf
      have h12 : q=1 ∨ q=2 := by omega
      exact .inr ⟨u,j,by rcases h12 with rfl|rfl <;> simp [moving,extra],hj,hk⟩
    · exact .inl (by simp [moving,extra,he])
  seeds b hb := by simpa [moving,extra,augmented] using hb
  delays b hb q := by
    change b∈d.J at hb
    simp [moving,extra,hb]
  lags b hb := by simpa [moving,extra,augmented] using hb
  masks b hb q := by
    change b∈d.B at hb
    simp [moving,extra,hb]
  primary b hb := by simpa [moving,extra,augmented] using hb

end StopOctal.One17.Delays
