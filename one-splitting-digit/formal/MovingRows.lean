import MovingTerminal

/-!
Number of distinct two-heap losing rows. This uses the terminal ledger
and the separately displayed list of twelve nonterminal values; neither
of these board-level inputs is silently assumed as an axiom.
-/
namespace Moving.Terminal.Rows
open StopOctal
variable {s i j k n z : Nat} {E : Nat → Prop} {R : Rules} {l : Layout}

def occurs (R : Rules) (z : Nat) := ∃ n, game R n=z
def low (R : Rules) := ∀ z, z<16 →
  (occurs R z ↔ z∈[0,1,2,3,4,5,6,8,9,11,12,14])

def code (i : Nat) :=
  if i≤6 then i else if i≤8 then i+1 else if i≤10 then i+2 else
  if i=11 then 14 else 16+4*((i-12)/2)+(i-12)%2

def live (u : Count) (i : Nat) := i<12 ∨ u.has ((i-12)/2+1)

def row (R : Rules) (n : Nat) := fun m => game R n=game R m
def key (R : Rules) (i : Nat) := fun m => code i=game R m

theorem row_eq : row R n=key R i ↔ game R n=code i := by
  constructor
  · intro h
    have eq : row R n n := rfl
    rw [h] at eq
    exact Eq.symm eq
  · intro h
    unfold row key
    rw [h]

theorem strict (h : i<j) : code i<code j := by
  unfold code
  repeat' first | omega | split

theorem injective (h : code i=code j) : i=j := by
  rcases Nat.lt_trichotomy i j with h'|h'|h'
  · have := strict h'
    omega
  · exact h'
  · have := strict h'
    omega

theorem codes : z∈[0,1,2,3,4,5,6,8,9,11,12,14] ↔
    ∃ i, i<12 ∧ code i=z := by
  constructor
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
    · exact ⟨4,by decide,rfl⟩
    · exact ⟨5,by decide,rfl⟩
    · exact ⟨6,by decide,rfl⟩
    · exact ⟨7,by decide,rfl⟩
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨9,by decide,rfl⟩
    · exact ⟨10,by decide,rfl⟩
    · exact ⟨11,by decide,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold code
    repeat' first | omega | split

private theorem upper (hi : 12≤i) : code i=16+4*((i-12)/2)+(i-12)%2 := by
  unfold code
  repeat' first | omega | split

private theorem lower (hi : i<12) : code i<16 := by
  have h := strict hi
  change code i < 16 at h
  exact h

private theorem encode (h : Ledger l s E R) (hl : low R) (n : Nat) :
    ∃ i, live (packing s E) i ∧ code i=game R n := by
  by_cases ht : game R n<16
  · obtain ⟨i,hi,he⟩ := codes.mp ((hl _ ht).mp ⟨n,rfl⟩)
    exact ⟨i,.inl hi,he⟩
  obtain ⟨w,r,u,hw,rfl⟩ := h.outside n (by omega)
  let j := capacity s E w
  have hj : (packing s E).has (j+1) := spectrum.mpr ⟨w,hw,rfl⟩
  have hu : offset u≤1 := by cases u <;> decide
  refine ⟨12+2*j+offset u,Or.inr ?_,?_⟩
  · have eq : (12+2*j+offset u-12)/2=j := by omega
    rw [eq]
    exact hj
  · rw [upper (by omega)]
    change _ = val l s R w r u
    rw [labels h hw]
    change _ = 4*(4+j)+offset u
    omega

private theorem decode (h : Ledger l s E R) (hl : low R) (ht : live (packing s E) i) :
    occurs R (code i) := by
  by_cases hi : i<12
  · exact (hl _ (lower hi)).mpr (codes.mpr ⟨i,hi,rfl⟩)
  have hp := ht.resolve_left hi
  have off : offset (decide ((i-12)%2=1)) = (i-12)%2 := by
    unfold offset
    by_cases he : (i-12)%2=1
    · simp [he]
    · have he' : (i-12)%2=0 := by omega
      simp [he']
  obtain ⟨n,hn⟩ := attained h hp (decide ((i-12)%2=1))
  refine ⟨n,?_⟩
  rw [hn,upper (by omega),word,off]
  omega

def Bijection (R : Rules) (liveIndex : Nat → Prop) :=
  (∀ i, liveIndex i → ∃ n, row R n=key R i) ∧
  (∀ i j, liveIndex i → liveIndex j → key R i=key R j → i=j) ∧
  (∀ n, ∃ i, liveIndex i ∧ row R n=key R i)

theorem row_index (h : Ledger l s E R) (hl : low R) :
    Bijection R (live (packing s E)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨n,hn⟩ := decode h hl hi
    exact ⟨n,row_eq.mpr hn⟩
  · intro i j hi _ he
    obtain ⟨n,hn⟩ := decode h hl hi
    exact injective (hn.symm.trans (row_eq.mp ((row_eq.mpr hn).trans he)))
  · intro n
    obtain ⟨i,hi,he⟩ := encode h hl n
    exact ⟨i,hi,row_eq.mpr he.symm⟩

theorem finite_count (h : Ledger l s E R) (hl : low R)
    (hc : packing s E = Count.add 9 (Count.of k)) :
    Bijection R (fun i => i<30+2*k) := by
  have eq : live (packing s E) = fun i => i<30+2*k := by
    funext i
    rw [hc]
    change (i<12 ∨ (i-12)/2+1-9≤k) = (i<30+2*k)
    exact propext (by omega)
  rw [←eq]
  exact row_index h hl

theorem infinite_count (h : Ledger l s E R) (hl : low R)
    (hc : ¬(packing s E).finite) :
    Bijection R (fun _ => True) := by
  have eq : live (packing s E) = fun _ => True := by
    funext i
    exact propext (iff_true_intro (Or.inr (Count.has_all hc _)))
  rw [←eq]
  exact row_index h hl


end Moving.Terminal.Rows
