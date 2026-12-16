import MovingSupply
/-! Name the two distinguished outputs and provide extra copies.
The two different raise slots have exactly the same incoming list,
not just equal outputs. Their agreement holds even before reset ends.
Every node belongs to the finite observed family and conversely. -/
namespace Moving.Uniform
open Moving.Early Moving.Frame Moving.Frame.Network Moving.Frame.Timing
open Moving.Switch (Source Program Solves)
variable {ι κ θ : Type} {B : Frame.System.Table ι} {l : List ι}
variable {S : List Wave} {A L : Nat}

abbrev Topology (κ : Type) := κ → List (Source κ × Bias)
def liftNet (f : κ → θ) (p : θ → κ) (N : Topology κ) : Topology θ :=
  fun i => (N (p i)).map (fun q => (mapSource f q.1,q.2))

theorem liftRead (f : κ → θ) (p : θ → κ) (h : ∀ i, p (f i)=i)
    (X : κ → Sig) (c : Source κ) :
    Switch.read (fun i => X (p i)) (mapSource f c)=Switch.read X c := by
  cases c <;> simp only [Switch.read,mapSource,h]

theorem liftSolves {X : κ → Sig} {β : Nat} {N : Topology κ}
    (f : κ → θ) (p : θ → κ) (h : ∀ i, p (f i)=i)
    (g : Solves A L (atBias β N) X) :
    Solves A L (atBias β (liftNet f p N)) (fun i => X (p i)) := by
  intro i n
  apply Iff.trans (g (p i) n)
  apply and_congr_right
  intro _
  apply not_congr
  simp only [Switch.fired,atBias,liftNet,List.map_map]
  constructor
  · rintro ⟨x,δ,hx,w,hw,he⟩
    obtain ⟨⟨x',δ'⟩,hp,hp'⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
    exact ⟨mapSource f x',δ' β,List.mem_map.mpr ⟨_,hp,rfl⟩,w,by rwa [liftRead f p h],he⟩
  · rintro ⟨x,δ,hx,w,hw,he⟩
    obtain ⟨⟨x',δ'⟩,hp,hp'⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
    exact ⟨x',δ' β,List.mem_map.mpr ⟨_,hp,rfl⟩,w,by rwa [liftRead f p h] at hw,he⟩

def aliases (d r : κ) : κ ⊕ Fin 7 → κ
  | .inl i => i
  | .inr j => if j.val=0 then d else r

def twin (j : Bool) : κ ⊕ Fin 7 := .inr (if j then 2 else 1)
def head : κ ⊕ Fin 7 := .inr 0

def expand (K : Loom B S) (d r : K.κ) : Loom B S where
  κ := K.κ ⊕ Fin 7
  keys := K.keys.map .inl ++ (List.finRange 7).map .inr
  covers := by
    intro i
    cases i with
    | inl j => exact List.mem_append_left _ (List.mem_map.mpr ⟨j,K.covers j,rfl⟩)
    | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,by simp,rfl⟩)
  outputs := fun i => K.outputs (aliases d r i)
  program := liftNet .inl (aliases d r) K.program
  solves := fun e => liftSolves _ _ (fun _ => rfl) (K.solves e)
  timed := fun i => K.timed _
  marked := by
    intro X h
    obtain ⟨i,hi⟩ := K.marked X h
    exact ⟨.inl i,hi⟩

structure Weave (B : Frame.System.Table ι) (l : List ι) (D R : ι) extends Loom B (init B l) where
  erase : κ
  raise : Bool → κ
  eraseCoincidence : ∀ r, erase ≠ raise r
  distinct : raise false ≠ raise true
  spare : ∃ f : Fin 7 → κ, ∀ i j, f i=f j → i=j
  deletion : outputs erase=copy B 128 D
  record : outputs (raise false)=copy B 128 R
  same : program (raise false)=program (raise true)

theorem weave (B : Frame.System.Table ι) (h : Covers l) (D R : ι) :
    Nonempty (Weave B l D R) := by
  obtain ⟨K⟩ := supply B h
  have mem (i : ι) : copy B 128 i ∈ init B l :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,h i,rfl⟩))
  obtain ⟨d,hd⟩ := K.marked _ (mem D)
  obtain ⟨r,hr⟩ := K.marked _ (mem R)
  refine ⟨⟨expand K d r,head,twin,?_,?_,?_,hd.symm,hr.symm,rfl⟩⟩
  · intro j
    change (head : K.κ ⊕ Fin 7)≠twin j
    cases j <;> simp [head,twin]
  · change (twin false : K.κ ⊕ Fin 7)≠twin true
    simp [twin]
  · exact ⟨Sum.inr,fun _ _ => Sum.inr.inj⟩

namespace Weave
variable {D R : ι} (K : Weave B l D R) (e : Epoch)
def pulse (i : K.κ) : Sig := K.outputs i e
def extra := K.keys.map (K.pulse e)
def run := observe e.A e.L e.b l (fun i => copy B 128 i e)
  (fun i => copy B 129 i e) (K.extra e)

theorem gate (X : Sig) (h : X∈K.extra e) :
    Gate e.A e.L e.b (Frame.System.evolve e.L B) X := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact K.timed i e

theorem coincide : atBias e.β K.program (K.raise false) =
    atBias e.β K.program (K.raise true) := by
  rw [atBias,atBias,K.same]

theorem contains (h : Covers l) (X : Sig) :
    X∈K.run e ↔ ∃ i, X=K.pulse e i := by
  constructor
  · have used (Y : Wave) (hy : Y∈init B l) : ∃ i, Y e=K.pulse e i := by
      obtain ⟨i,rfl⟩ := K.marked _ hy
      exact ⟨i,rfl⟩
    intro hx
    simp only [run,observe,List.mem_cons,List.mem_append,List.mem_map] at hx
    rcases hx with rfl|rfl|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|hx)
    · exact used (clk 2008 0) (by simp [init])
    · exact used (clk 2008 1) (by simp [init])
    · exact used (copy B 128 i) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i,h i,rfl⟩)))
    · exact used (copy B 129 i) (List.mem_append_right _
        (List.mem_map.mpr ⟨i,h i,rfl⟩))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_append_right _
      (List.mem_map.mpr ⟨i,K.covers i,rfl⟩)))))

end Weave


end Moving.Uniform
