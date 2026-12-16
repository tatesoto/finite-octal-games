import ShortContacts

/-! Constructive reading of the activation table. -/
namespace Octal.Binary.Short.Board

variable {P A V : Type}

def cleanSlots (x y t : Option Bool) : Bool :=
  (x.isNone || y.isNone) && (x <|> y) == t

def joinCheck (x y : Shape) : Bool :=
  match target x y with
  | none => true
  | some t =>
    cleanSlots (pSlot x) (pSlot y) (pSlot t) &&
    cleanSlots (aSlot x) (aSlot y) (aSlot t) &&
    t != .N && t != .Q &&
    (labels x).all (fun i => (labels y).all fun j => i/4==j/4)

set_option maxHeartbeats 4000000 in
theorem join_ok (x y : Shape) : joinCheck x y = true := by
  have h : (shapes.all fun s => shapes.all (joinCheck s)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h x (all_shapes x)) y (all_shapes y)

theorem join_info {x y t : Shape} (h : target x y=some t) :
    cleanSlots (pSlot x) (pSlot y) (pSlot t)=true ∧
    cleanSlots (aSlot x) (aSlot y) (aSlot t)=true ∧
    t ≠ .N ∧ t ≠ .Q ∧
    ∀ i ∈ labels x, ∀ j ∈ labels y,i/4=j/4 := by
  have f := join_ok x y
  simp [joinCheck,h,List.all_eq_true] at f
  exact ⟨f.1.1.1.1,f.1.1.1.2,f.1.1.2,f.1.2,f.2⟩

def fuse (x y : Mark P A) (t : Shape) : Mark P A :=
  ⟨t,x.primary <|> y.primary,x.auxiliary <|> y.auxiliary⟩

private theorem establish {x y : Option (V × Bool)} {t : Option Bool}
    (h : cleanSlots (x.map Prod.snd) (y.map Prod.snd) t=true) :
    (x <|> y).map Prod.snd = t ∧ Merge x y (x <|> y) := by
  cases x <;> cases y <;> simp [cleanSlots,Merge] at h ⊢ <;> assumption

theorem fuse_activation {x y : Mark P A} {t : Shape} (hx : legal x) (hy : legal y)
    (h : target x.tag y.tag = some t) :
    legal (fuse x y t) ∧ PairHit x y (fuse x y t) := by
  obtain ⟨hp,ha,_⟩ := join_info h
  rw [←hx.1,←hy.1] at hp
  rw [←hx.2,←hy.2] at ha
  obtain ⟨ep,mp⟩ := establish hp
  obtain ⟨ea,ma⟩ := establish ha
  have hv : legal (fuse x y t) := ⟨ep,ea⟩
  exact ⟨hv,(exact_pair hx hy hv).mpr ⟨⟨t,h,rfl⟩,mp,ma⟩⟩

theorem exact_target {x y z : Mark P A} (h : FormalJoin x y z) :
    target x.tag y.tag=some z.tag ∧ z = fuse x y z.tag := by
  obtain ⟨⟨t,ht,he⟩,hp,ha⟩ := h
  obtain ⟨_,_,n,q,_⟩ := join_info ht
  have e : t=z.tag := by
    have e₁ (s : Shape) (a : s≠.N) : physical s=s := by cases s <;> first | rfl | contradiction
    rw [e₁ t n] at he
    by_cases hz : z.tag=.N
    · have u : t=.Q := he.trans (congrArg physical hz)
      contradiction
    · rwa [e₁ _ hz] at he
  exact ⟨e ▸ ht,row_eq rfl hp.2.symm ha.2.symm⟩

theorem same_band {x y z : Mark P A} (h : FormalJoin x y z) :
    ∀ i ∈ labels x.tag, ∀ j ∈ labels y.tag,i/4=j/4 :=
  (join_info (exact_target h).1).2.2.2.2

theorem spill_unmarked {x y z : Mark P A} {s : Nat}
    (h : s ∈ nonFiring x.tag y.tag) : ¬ FormalJoin x y z := by
  intro hit
  have t := (exact_target hit).1
  have k := ((Bool.and_eq_true _ _).mp (clear_ok x.tag y.tag)).2
  simp [t] at k
  simp [k] at h

namespace Literal
variable (w : Nat)

theorem fused_sum (x y : Site w) (hx : legal x) (hy : legal y) {t : Shape}
    (h : target x.tag y.tag=some t) :
    legal (fuse x y t) ∧
      addr w x + addr w y + removal w=addr w (fuse x y t) := by
  have g := fuse_activation hx hy h
  exact ⟨g.1,g.2 (fun s => (layout w).address (.fixed s))
      (fun i b => (layout w).address (.prim i b)) (fun j b => (layout w).address (.aux j b))⟩

theorem listed_hit (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z) :
    col w (addr w x + addr w y + removal w) = col w (addr w z) ↔
      target x.tag y.tag=some z.tag ∧ z=fuse x y z.tag := by
  constructor
  · exact fun e => exact_target ((pair_col w x y z hx hy hz).mp e)
  · rintro ⟨ht,hz'⟩
    exact congrArg (col w) ((fused_sum w x y hx hy ht).2.trans (congrArg (addr w) hz'.symm))

theorem listed_partner (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z) :
    col w (addr w x - addr w y - removal w) = col w (addr w z) ↔
      target y.tag z.tag=some x.tag ∧ x=fuse y z x.tag := by
  rw [partner_col w x y z hx hy hz,←pair_col w y z x hy hz hx,
      listed_hit w y z x hy hz hx]

theorem spill_clear (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z)
    (s : Nat) (h : s ∈ nonFiring x.tag y.tag) :
    col w (addr w x + addr w y + removal w) ≠ col w (addr w z) :=
  fun e => spill_unmarked h ((pair_col w x y z hx hy hz).mp e)

end Literal
end Octal.Binary.Short.Board
