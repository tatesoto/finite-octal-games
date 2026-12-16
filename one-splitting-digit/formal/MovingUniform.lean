import MovingSwitch
import MovingFrameNet
/-! Finite closure of a family of delayed NOR equations.
The positions, topology, and number of inputs are fixed before β and s
are chosen. The extra delays are functions of β, never s.
Construction by extensional signal labels; not an executable compiler. -/
namespace Moving.Uniform
open Moving.Early Moving.Clock Moving.Frame Moving.Frame.Network Moving.Frame.Timing
open Moving.Switch (Source)
structure Epoch where
  s : Nat
  β : Nat
  good : Fits s β (27*s) (8*(s+β)) (27*β+1)
namespace Epoch
def A (e : Epoch) := 27*e.s
def L (e : Epoch) := 8*(e.s+e.β)
def b (e : Epoch) := 27*e.β+1
theorem fits (e : Epoch) : Fits e.s e.β e.A e.L e.b := e.good
theorem pos (e : Epoch) : 0 < e.L := by have := e.fits.hbound;omega
end Epoch

abbrev Wave := Epoch → Sig
abbrev Slot (u : List Wave) := {X : Wave // X∈u}
abbrev Bias := Nat → Nat
abbrev Wires (u : List Wave) := List (Source (Slot u) × Bias)
variable {u v : List Wave} {X Y Z : Wave} {ι : Type} {B : Frame.System.Table ι}
def eval (e : Epoch) (i : Slot u) := i.val e
def ring (e : Epoch) (r : Wires u) : Sig := fun n =>
  ∃ p, p∈r ∧ wire (p.2 e.β) (Switch.read (eval e) p.1) n
def Raw (u : List Wave) (X : Wave) :=
  ∃ r : Wires u, ∀ e n, X e n ↔ ring e r n
def nor (X : Wave) : Wave := fun e => neg e.A e.L (X e)
def join (X Y : Wave) : Wave := fun e n => X e n ∨ Y e n
def gap (δ : Bias) (X : Wave) : Wave := fun e => wire (δ e.β) (X e)
def plus (X Y : Wave) : Wave := fun e => both (X e) (Y e)
def Timed (B : Frame.System.Table ι) (X : Wave) :=
  ∀ e, Gate e.A e.L e.b (Frame.System.evolve e.L B) (X e)
def Row (u : List Wave) (X : Wave) := ∃ Y, Raw u Y ∧ X=nor Y
def Pending (B : Frame.System.Table ι) (S u : List Wave) :=
  ∀ X, X∈u → Timed B X ∧ (X∈S ∨ Row u X)
def Built (B : Frame.System.Table ι) (S : List Wave) (X : Wave) :=
  ∃ u, Pending B S u ∧ X∈u
def Feed (B : Frame.System.Table ι) (S : List Wave) (Y : Wave) :=
  Timed B Y ∧ ∃ u, Pending B S u ∧ Raw u Y
def Root (B : Frame.System.Table ι) (S : List Wave) (X : Wave) :=
  ∃ Y, Feed B S Y ∧ X=nor Y
variable {S : List Wave}

def mapSource {κ : Type} (f : ι → κ) : Source ι → Source κ
  | .one i => .one (f i)
  | .sum i j => .sum (f i) (f j)
def castSource (h : u ⊆ v) := mapSource (fun i : Slot u => (⟨i.val,h i.property⟩ : Slot v))

theorem cast_read (h : u ⊆ v) (e : Epoch) (p : Source (Slot u)) :
    Switch.read (eval e) (castSource h p)=Switch.read (eval e) p := by
  cases p <;> rfl

theorem Raw.mono (h : u ⊆ v) (r : Raw u X) : Raw v X := by
  obtain ⟨a,ha⟩ := r
  refine ⟨a.map (fun p => (castSource h p.1,p.2)),fun e n => ?_⟩
  rw [ha]
  constructor
  · rintro ⟨p,hp,hw⟩
    exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,by dsimp only; rwa [cast_read]⟩
  · rintro ⟨p,hp,hw⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨q,hq,by dsimp only at hw; rwa [cast_read] at hw⟩

theorem Raw.union (x : Raw u X) (y : Raw u Y) : Raw u (join X Y) := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  refine ⟨a++b,fun e n => ?_⟩
  rw [join,ha,hb]
  constructor
  · rintro (⟨p,hp,hw⟩|⟨p,hp,hw⟩)
    · exact ⟨p,List.mem_append_left _ hp,hw⟩
    · exact ⟨p,List.mem_append_right _ hp,hw⟩
  · rintro ⟨p,hp,hw⟩
    exact (List.mem_append.mp hp).elim (fun h => .inl ⟨p,h,hw⟩) (fun h => .inr ⟨p,h,hw⟩)

theorem Row.mono (h : u ⊆ v) (r : Row u X) : Row v X := by
  obtain ⟨Y,hY,hx⟩ := r
  exact ⟨Y,hY.mono h,hx⟩

theorem Pending.part (h : Pending B S u) (hr : u ⊆ v) (hx : X∈u) :
    Timed B X ∧ (X∈S ∨ Row v X) :=
  ⟨(h X hx).1,Or.imp_right (Row.mono hr) (h X hx).2⟩

theorem Pending.merge (x : Pending B S u) (y : Pending B S v) :
    Pending B S (u++v) := by
  intro X hx
  exact (List.mem_append.mp hx).elim (x.part (List.subset_append_left _ _))
    (y.part (List.subset_append_right _ _))

theorem Built.seed (h : Timed B X) (hx : X∈S) : Built B S X := by
  refine ⟨[X],?_,by simp⟩
  intro Y hy
  obtain rfl := List.mem_singleton.mp hy
  exact ⟨h,.inl hx⟩

theorem Built.timed (h : Built B S X) : Timed B X := by
  obtain ⟨u,hu,hx⟩ := h
  exact (hu _ hx).1

theorem Root.output (h : Root B S X) : ∃ u, Pending B S u ∧ X∈u ∧ Row u X := by
  obtain ⟨Y,⟨ht,u,hu,hy⟩,rfl⟩ := h
  have hsub : u ⊆ nor Y :: u := List.subset_cons_of_subset _ (fun _ h => h)
  have hr : Row (nor Y :: u) (nor Y) := ⟨Y,hy.mono hsub,rfl⟩
  refine ⟨nor Y :: u,?_,by simp,hr⟩
  intro Z hz
  rcases List.mem_cons.mp hz with rfl|he
  · exact ⟨fun e => neg_gate (ht e) _,.inr hr⟩
  · exact hu.part hsub he

theorem Root.built (h : Root B S X) : Built B S X := by
  obtain ⟨u,hu,hx,_⟩ := h.output
  exact ⟨u,hu,hx⟩

theorem Built.direct (h : Built B S X) (δ : Bias) : Feed B S (gap δ X) := by
  refine ⟨fun e => .delay _ (h.timed e),?_⟩
  obtain ⟨u,hu,hx⟩ := h
  let i : Slot u := ⟨X,hx⟩
  refine ⟨u,hu,[(.one i,δ)],fun e n => ?_⟩
  exact ⟨fun he => ⟨_,List.mem_singleton.mpr rfl,he⟩,fun ⟨_,hi,he⟩ =>
    by obtain rfl := List.mem_singleton.mp hi;exact he⟩

theorem Built.sum (x : Built B S X) (y : Built B S Y) (δ : Bias) :
    Feed B S (gap δ (plus X Y)) := by
  refine ⟨fun e => .delay _ (.sum (x.timed e) (y.timed e)),?_⟩
  obtain ⟨u,hu,hx⟩ := x
  obtain ⟨v,hv,hy⟩ := y
  let i : Slot (u++v) := ⟨X,List.mem_append_left _ hx⟩
  let j : Slot (u++v) := ⟨Y,List.mem_append_right _ hy⟩
  refine ⟨u++v,hu.merge hv,[(.sum i j,δ)],fun e n => ?_⟩
  exact ⟨fun he => ⟨_,List.mem_singleton.mpr rfl,he⟩,fun ⟨_,hi,he⟩ =>
    by obtain rfl := List.mem_singleton.mp hi;exact he⟩

theorem gap_zero (X : Wave) : gap (fun _ => 0) X=X := by
  funext e n
  exact propext ⟨fun ⟨t,ht,he⟩ => he.symm ▸ ht,fun h => ⟨n,h,rfl⟩⟩

theorem Built.feed (h : Built B S X) : Feed B S X :=
  gap_zero X ▸ h.direct (fun _ => 0)

theorem Built.add (x : Built B S X) (y : Built B S Y) : Feed B S (plus X Y) :=
  gap_zero (plus X Y) ▸ x.sum y (fun _ => 0)

theorem Feed.merge (x : Feed B S X) (y : Feed B S Y) : Feed B S (join X Y) := by
  obtain ⟨h1,u,hu,hx⟩ := x
  obtain ⟨h2,v,hv,hy⟩ := y
  exact ⟨fun e => .combine Or (h1 e) (h2 e),u++v,hu.merge hv,
    (hx.mono (List.subset_append_left _ _)).union (hy.mono (List.subset_append_right _ _))⟩

theorem Feed.empty : Feed B S (fun _ _ => False) := by
  refine ⟨fun e => .combine (fun _ _ => False) (.start 0) (.start 0),[],?_,[],?_⟩
  · simp [Pending]
  · simp [ring]

theorem Feed.invert (h : Feed B S X) : Root B S (nor X) := ⟨_,h,rfl⟩

theorem Feed.unary (h : Feed B S X) : Built B S (nor X) := h.invert.built

theorem Built.high : Built B S (fun e => always e.A) := by
  rw [show (fun e : Epoch => always e.A)=nor (fun _ _ => False) by
    funext e n; exact propext (by simp [always,nor,neg,wire])]
  exact Feed.empty.unary

theorem feed_if (h : Feed B S X) (p : Prop) :
    Feed B S (fun e n => p ∧ X e n) := by
  by_cases hp : p
  · simp only [hp,true_and];exact h
  · simp only [hp,false_and];exact Feed.empty

theorem Feed.union {κ : Type} {U : κ → Wave} (h : ∀ i, Feed B S (U i))
    {l : List κ} (hl : Covers l) : Feed B S (fun e n => ∃ i, U i e n) := by
  have hs (t : List κ) : Feed B S (fun e n => ∃ i, i∈t ∧ U i e n) := by
    induction t with
    | nil => simp only [List.not_mem_nil,false_and,exists_false];exact Feed.empty
    | cons i t ih =>
      have he : (fun e n => ∃ j, j∈i::t ∧ U j e n)=
          join (U i) (fun e n => ∃ j, j∈t ∧ U j e n) := by
        funext e n
        apply propext
        simp only [join,List.mem_cons]
        constructor
        · rintro ⟨j,rfl|hj,hj'⟩
          · exact .inl hj'
          · exact .inr ⟨j,hj,hj'⟩
        · rintro (h'|⟨j,hj,hj'⟩)
          · exact ⟨i,.inl rfl,h'⟩
          · exact ⟨j,.inr hj,hj'⟩
      rw [he]
      exact (h i).merge ih
  simpa only [hl _,true_and] using hs l

theorem merge_inputs (X Y : Wave) (e : Epoch) (n : Nat) :
    wire e.L (join X Y e) n ↔ wire e.L (X e) n ∨ wire e.L (Y e) n := by
  constructor
  · rintro ⟨j,h|h,he⟩
    · exact .inl ⟨j,h,he⟩
    · exact .inr ⟨j,h,he⟩
  · rintro (⟨j,h,he⟩|⟨j,h,he⟩)
    · exact ⟨j,.inl h,he⟩
    · exact ⟨j,.inr h,he⟩

theorem root_add (x : Root B S X) (y : Feed B S Y) :
    Root B S (fun e n => X e n ∧ ¬wire e.L (Y e) n) := by
  obtain ⟨Z,z,rfl⟩ := x
  refine ⟨_,z.merge y,?_⟩
  funext e n
  apply propext
  rw [nor,nor,neg,neg,merge_inputs]
  exact ⟨fun h => ⟨h.1.1,fun q => q.elim h.1.2 h.2⟩,
    fun h => ⟨⟨h.1,fun q => h.2 (.inl q)⟩,fun q => h.2 (.inr q)⟩⟩

theorem wire_gap (L d : Nat) (X : Sig) : wire L (wire d X)=wire (L+d) X := by
  funext n
  apply propext
  constructor
  · rintro ⟨i,⟨j,hj,rfl⟩,rfl⟩;exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,rfl⟩;exact ⟨j+d,⟨j,hj,rfl⟩,by omega⟩

theorem root_gap (x : Root B S X) (δ : Bias) (y : Feed B S (gap δ Y)) :
    Root B S (fun e n => X e n ∧ ¬wire (e.L+δ e.β) (Y e) n) := by
  have h := root_add x y
  simp only [gap,wire_gap] at h
  exact h

def atBias {κ : Type} (β : Nat) (N : κ → List (Source κ × Bias)) :
    Switch.Program κ := fun i => (N i).map (fun p => (p.1,p.2 β))

theorem row_equation {i : Slot u} {r : Wires u} {N : Slot u → Wires u}
    (h : ∀e n, X e n ↔ ring e r n) (h0 : i.val=nor X) (h1 : N i=r)
    (e : Epoch) (n : Nat) :
    eval e i n ↔ e.A≤n ∧ ¬Switch.fired (eval e) e.L (atBias e.β N) i n := by
  rw [eval,h0,nor,neg]
  apply and_congr_right
  intro _
  apply not_congr
  simp only [Switch.fired,atBias,h1]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨p,hp,b,hb,hb'⟩ := (h _ _).mp ha
    exact ⟨_,_,List.mem_map.mpr ⟨p,hp,rfl⟩,b,hb,by omega⟩
  · rintro ⟨x,δ,hx,b,hb,he⟩
    obtain ⟨⟨x',δ'⟩,hp,hp'⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
    dsimp only at he
    exact ⟨b+δ' e.β,(h _ _).mpr ⟨_,hp,b,hb,rfl⟩,by omega⟩

structure Loom (B : Frame.System.Table ι) (S : List Wave) where
  κ : Type
  keys : List κ
  covers : Covers keys
  outputs : κ → Wave
  program : κ → List (Source κ × Bias)
  solves : ∀ e : Epoch, Switch.Solves e.A e.L (atBias e.β program) (fun i => outputs i e)
  timed : ∀ i, Timed B (outputs i)
  marked : ∀ X, X∈S → ∃ i, X=outputs i

theorem closure (h : ∀ X, X∈S → Root B S X) :
    ∃ u, Pending B S u ∧ ∀ X, X∈S → X∈u ∧ Row u X := by
  suffices ∀ v : List Wave, v ⊆ S → ∃ u, Pending B S u ∧
      ∀ X, X∈v → X∈u ∧ Row u X from this S (fun _ hx => hx)
  intro v
  induction v with
  | nil => exact fun _ => ⟨[],by simp [Pending]⟩
  | cons X v ih =>
    intro hs
    obtain ⟨u,hu,hx,hr⟩ := (h X (hs (by simp))).output
    obtain ⟨w,hw,hv⟩ := ih (fun _ hj => hs (List.mem_cons.mpr (.inr hj)))
    refine ⟨u++w,hu.merge hw,?_⟩
    intro Y hy
    rcases List.mem_cons.mp hy with rfl|he
    · exact ⟨List.mem_append_left _ hx,hr.mono (List.subset_append_left _ _)⟩
    · obtain ⟨he',hr'⟩ := hv Y he
      exact ⟨List.mem_append_right _ he',hr'.mono (List.subset_append_right _ _)⟩

theorem compile (h : ∀ X, X∈S → Root B S X) : Nonempty (Loom B S) := by
  obtain ⟨u,hu,hv⟩ := closure h
  have row (i : Slot u) : ∃ r : Wires u, ∃ X,
      (∀ e n, X e n ↔ ring e r n) ∧ i.val=nor X := by
    have hw : Row u i.val :=
      (hu _ i.property).2.elim (fun hi => (hv _ hi).2) id
    obtain ⟨X,⟨r,he⟩,eq⟩ := hw
    exact ⟨r,X,he,eq⟩
  let N := fun i => Classical.choose (row i)
  refine ⟨⟨Slot u,u.attach,List.mem_attach _,Subtype.val,N,?_,
    fun i => (hu _ i.property).1,fun X hx => ⟨⟨X,(hv X hx).1⟩,rfl⟩⟩⟩
  intro e i n
  obtain ⟨X,hX,he⟩ := Classical.choose_spec (row i)
  exact row_equation (N:=N) hX he rfl e n


end Moving.Uniform
