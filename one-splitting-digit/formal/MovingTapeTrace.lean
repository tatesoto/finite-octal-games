import MovingTapePlane

/-! Strictly increasing frame addresses and exact event support.
There is no reset-time assumption about the simulated head movement. -/
namespace Moving.Lattice.Device
open StopOctal.Tape Moving.Serial Moving.Assembly Moving.Early

variable {q a : Nat} (d : Device q a) (L : Nat)

theorem motion {i j : Nat} (h : i≤j) :
    (d.run L i).head-((j:Int)-i) ≤ (d.run L j).head ∧
    (d.run L j).head ≤ (d.run L i).head+((j:Int)-i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := step_bound (action d.M (d.run L (i+m))).move
    rw [Nat.add_succ,run]
    simp only [advance]
    omega

def path : Grid.Head where
  I t := ((t:Int)+(d.run L t).head).toNat
  J t := ((t:Int)-(d.run L t).head).toNat
  diag t := by have := d.head L t;omega
  upI := by
    intro i j h
    have := d.motion L h
    dsimp only
    omega
  upJ := by
    intro i j h
    have := d.motion L h
    dsimp only
    omega

theorem coordinates (t : Nat) :
    ((d.path L).I t:Int)-t=(d.run L t).head := by
  have := d.head L t
  simp only [path]
  omega

theorem indexed (u : Fin 3) (n : Nat) :
    mark d.update L (d.flags u) n ↔
    ∃ t, 51*(d.path L).address t=n ∧ d.report L u t=true := by
  constructor
  · rintro ⟨i,j,rfl,h⟩
    obtain ⟨t,he,hx,v⟩ := (d.report_plane L u i j).mp h
    have a := (d.path L).diag t
    have b := d.coordinates L t
    have ei : (d.path L).I t=i := by omega
    have ej : (d.path L).J t=j := by omega
    exact ⟨t,by rw [Grid.Head.address,ei,ej];rfl,v⟩
  · rintro ⟨t,rfl,v⟩
    exact ⟨_,_,rfl,(d.report_plane L _ _ _).mpr
      ⟨t,(d.path L).diag t,d.coordinates L t,v⟩⟩

theorem trace (u : Fin 3) {f : Nat → Nat} (hf : Expands f)
    (x : Nat → Bool) (h : Lookup.Delay f x (d.report L u)) :
    mark d.update L (d.flags u) = Path.logical ⟨d.path L,f,hf⟩ x := by
  funext n
  apply propext
  rw [d.indexed]
  constructor
  · rintro ⟨t,he,v⟩
    obtain ⟨i,rfl,hi⟩ := (h t).mp v
    exact ⟨i,he,hi⟩
  · rintro ⟨i,he,hi⟩
    exact ⟨f i,he,(h (f i)).mpr ⟨i,rfl,hi⟩⟩

theorem first_stop {f : Nat → Nat} (hf : Expands f) {u : Fin 3}
    {x y : Nat → Bool} (stop : Lookup.Delay f y (d.report L 2))
    (event : Lookup.Delay f x (d.report L u))
    (last : ∀ i j, y i=true → i<j → x j=false)
    (a b : Nat) (ha : mark d.update L (d.flags 2) a)
    (hb : mark d.update L (d.flags u) b) : b≤a := by
  obtain ⟨m,rfl,hm⟩ := (d.indexed L 2 a).mp ha
  obtain ⟨n,rfl,hn⟩ := (d.indexed L u b).mp hb
  obtain ⟨i,rfl,hi⟩ := (stop _).mp hm
  obtain ⟨j,rfl,hj⟩ := (event _).mp hn
  have hj' : j≤i := Nat.le_of_not_lt (fun e => Bool.false_ne_true ((last i j hi e).symm.trans hj))
  have l := hf.gap hj'
  have g := Expands.gap (Grid.Rapid.strict (d.path L).increasing) (show f j≤f i by omega)
  omega

end Moving.Lattice.Device
