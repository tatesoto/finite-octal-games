import ShortChunks

/-! Synthesis of the complete three-coordinate grid and all carry strides. -/
namespace FixedOctal.Synthesis
open Pack
variable {P : Type}

def runs (d:Nat) : Lang P := fun _ n => ∃ k,(n:Int)=(d:Int)*ones 64 k

theorem runs_built (τ:P→Nat) (d:Nat) (hd:0<d) : Built τ (runs d) := by
  have h := chunks_built τ d hd
  have u := extra_ready (.inr h) (const_power τ (d*63) (by omega))
  apply (h.diff u).congr
  intro p n hn
  rw [extra_power hd (by decide : 0<63) p hn,chunks_iff]
  constructor
  · rintro ⟨⟨x,hx,e⟩,h⟩
    obtain ⟨k,rfl⟩ := ascend_ones hx (fun a=>h ⟨x,a,e⟩)
    exact ⟨k,e⟩
  · rintro ⟨k,e⟩
    refine ⟨⟨_,binary_ones k,e⟩,?_⟩
    rintro ⟨y,hy,f⟩
    rw [←scaled_unique hd e f] at hy
    exact not_gap_ones k hy

theorem deltas_nat (τ:P→Nat) (d:Nat) (hd:0<d) : Built τ (deltas d) := by
  have b : Built τ (fun _ n => n=d) := Ready.single d
  have r := runs_built τ (d*62) (by omega)
  have u (k:Nat) : (d:Int)*delta 64 k=d+((d*62:Nat):Int)*ones 64 k := by
    rw [delta_ones,Int.mul_add,Int.mul_one,Int.natCast_mul,Int.mul_assoc];rfl
  apply (b.or (b.plus r)).congr
  intro p n _
  constructor
  · rintro (rfl|⟨a,v,_,_,e,rfl,⟨k,ev⟩⟩)
    · exact ⟨0,by rw [delta,Int.mul_one]⟩
    · exact ⟨k,by rw [u,←ev];omega⟩
  · rintro ⟨k,e⟩
    rw [u] at e
    have g := Int.mul_nonneg (Int.natCast_nonneg (d*62)) (binary_ones k).nonneg
    by_cases h : n=d
    · exact .inl h
    · exact .inr ⟨d,n-d,hd,by omega,by omega,rfl,k,by omega⟩

theorem deltas_built (τ:P→Nat) (d:Int) (hd:0<d) : Built τ (deltas d) := by
  have h := deltas_nat τ d.toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega : 0≤d)] at h

theorem floorGrid_built (τ:P→Nat) : Built τ floorGrid := by
  have add (d:Nat) (h:0<d) {A : Lang P} (g : Built τ A) :=
    extra_ready (.inr (chunks_built τ d h)) g
  apply (add 16 (by decide) (add 4 (by decide) (add 1 (by decide) Ready.unit))).congr
  intro p n hn
  rw [extra_iff _ _ _ hn]
  constructor
  · rintro ⟨_,⟨r,rfl⟩,v,hv,fv,ev⟩
    rw [extra_iff _ _ _ hv] at fv
    obtain ⟨_,⟨j,rfl⟩,u,hu,fu,eu⟩ := fv
    rw [extra_iff _ _ _ hu] at fu
    obtain ⟨_,⟨i,rfl⟩,_,_,rfl,ei⟩ := fu
    exact ⟨⟨i,j,r⟩,trivial,by simp only [grid];omega⟩
  · rintro ⟨⟨i,j,r⟩,_,e⟩
    simp only [grid] at e
    have fi := spread_nonnegative i
    have fj := spread_nonnegative j
    let u := (1+spread i).toNat
    let v := (1+spread i+4*spread j).toNat
    have hu : 0<u := by unfold u;omega
    have hv : 0<v := by unfold v;omega
    refine ⟨_,⟨r,rfl⟩,v,hv,?_,by unfold v;omega⟩
    rw [extra_iff _ _ _ hv]
    refine ⟨_,⟨j,rfl⟩,u,hu,?_,by unfold u v;omega⟩
    rw [extra_iff _ _ _ hu]
    exact ⟨_,⟨i,rfl⟩,1,by decide,rfl,by unfold u;omega⟩

end FixedOctal.Synthesis
