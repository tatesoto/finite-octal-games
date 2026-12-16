import XPhysical

set_option autoImplicit false
namespace FixedOctal.OneHead.Physical
open StopOctal Steps Listed FixedOctal Bits

variable {H : Nat} {Q : Type} {B : Stream.Block H}

def active {T U : Type} : Sum T (Phase × Fin H × U) → Option (Fin H)
  | .inl _ => none
  | .inr (p,h,_) =>
    match p with
    | .inc | .dec | .test | .erase | .homeU | .homeD => some h
    | _ => none

/-- If a phase has an active track, only it need not be at the
origin. Leaving such a phase for a phase with no active track is
allowed only when the work head is at the origin. -/
def Disciplined (track : Q → Option (Fin H)) (q : Q) : Ins Q H → Prop
  | .work h f =>
      (track q=none ∨ track q=some h) ∧
      ∀ a b, track (f a b).2=some h ∨
      (track (f a b).2=none ∧ (track q=none ∨ a=true) ∧ (f a b).1=.idle)
  | _ => track q = none

theorem discipline (B : Stream.Block H) (q : Control B) :
    Disciplined active q (instr B q) := by
  rcases q with (_|⟨p,h,q⟩)
  · rename_i q
    cases q with
    | none => rfl
    | some i => rw [instr]; cases B.code i <;> rfl
  · cases p with
    | arrive =>
      cases q with
      | none => rfl
      | some i => rw [instr]; cases B.code i <;> rfl
    | ahead | ret | back => rfl
    | seek | inc | dec | test | erase | homeU | homeD =>
      constructor
      · first | exact Or.inl rfl | exact Or.inr rfl
      · rintro (_|_) (_|(_|_)) <;>
          first | exact Or.inl rfl | exact Or.inr ⟨rfl,Or.inl rfl,rfl⟩ |
            exact Or.inr ⟨rfl,Or.inr rfl,rfl⟩

variable (track : Q → Option (Fin H))

def Good (x : Q × Mem H) : Prop :=
  ∀ h, track x.1 ≠ some h → (x.2.work h).past.length=0

def address (q : Q) (m : Mem H) :=
  match track q with
  | none => 0
  | some h => (m.work h).past.length

def image (x : Q × Mem H) := (x.1,pack x.2 (address track x.1 x.2))

theorem home (m : Mem H) (q : Q)
    (h : ∀ i, (m.work i).past.length=0) : address track q m=0 := by
  unfold address
  cases track q with
  | none => rfl
  | some i => exact h i

theorem clean_image (q : Q) (m : Mem H) (h : ∀ i, (m.work i).past.length=0) :
    Good track (q,m) ∧ image track (q,m) = (q,pack m 0) :=
  ⟨fun i _ => h i,by simp [image,home track _ q h]⟩

theorem work_successor (w : Word) (m : Mem H) (q : Q) (h : Fin H)
    (f : Bool → Option Bool → Edit × Q) (hg : Good track (q,m))
    (hd : Disciplined track q (.work h f)) :
    let op := f (m.work h).past.isEmpty ((m.work h).here 0)
    let y := (op.2, update m h op.1)
    Good track y ∧ runIns w (image track (q,m)).2 (.work h f)=some (image track y) := by
  obtain ⟨a,b⟩ := hd
  let op := f (m.work h).past.isEmpty ((m.work h).here 0)
  let m' := update m h op.1
  have others (i : Fin H) (ne : i≠h) : (m'.work i).past.length=0 := by
    have r := hg i (by change track q≠_; rcases a with e|e <;> simp [e,ne.symm])
    simpa [m',update,put,ne] using r
  have atIn : address track q m=(m.work h).past.length := by
    rcases a with e|e
    · have r := hg h (by change track q≠_; simp [e])
      simpa only [address,e] using r.symm
    · simp [address,e]
  have new : Good track (op.2,m') ∧ address track op.2 m'=(m'.work h).past.length := by
    rcases b (m.work h).past.isEmpty ((m.work h).here 0) with u|⟨u,ha,he⟩
    · change track op.2=some h at u
      constructor
      · intro i hi
        apply others
        intro ee
        subst i
        exact hi u
      · simp [address,u]
    · change track op.2=none at u
      change op.1=.idle at he
      have rest : (m'.work h).past.length=0 := by
        unfold m'
        rw [update_here,he]
        rcases ha with ha|ha
        · exact hg h (by change track q≠_; simp [ha])
        · simpa [edit] using ha
      constructor
      · intro i _
        by_cases ei : i=h
        · subst i; exact rest
        exact others i ei
      · simp [address,u,rest]
  refine ⟨new.1,?_⟩
  have sym : decide ((m.work h).past.length=0)=(m.work h).past.isEmpty := by
    cases (m.work h).past <;> rfl
  change runIns w (pack m (address track q m)) (.work h f) =
    some (op.2,pack m' (address track op.2 m'))
  rw [atIn,new.2]
  simp only [runIns,show (pack m (m.work h).past.length).head=(m.work h).past.length from rfl,
    show (pack m (m.work h).past.length).tape (m.work h).past.length h=
      (m.work h).here 0 from current _,sym,pack_edit]
  rfl


theorem next (w : Word) (m : Mem H) (q : Q)
    (c : Ins Q H) (hg : Good track (q,m)) (hd : Disciplined track q c)
    {y : Q × Mem H} (h : act w m c = some y) :
    Good track y ∧ runIns w (image track (q,m)).2 c = some (image track y) := by
  cases c with
  | halt => cases h
  | work i f =>
    have u := work_successor track w m q i f hg hd
    rw [←Option.some.inj h]
    exact u
  | go a | emit b a | move d a | read f =>
    change track q=none at hd
    have p : ∀ i, (m.work i).past.length=0 :=
      fun i => hg i (by change track q≠_; simp [hd])
    simp only [act,Option.some.injEq] at h
    subst y
    refine ⟨fun i _ => p i,?_⟩
    simp only [image,home track _ q p]
    rw [home track]
    · rfl
    · exact p

def translate (B : Stream.Block H) (s : State (compile B)) : Config (compile B) :=
  image (Q:=Control B) active s

def aligned (B : Stream.Block H) (s : State (compile B)) :=
  Good (Q:=Control B) active s

theorem tick_lift (B : Stream.Block H) {w : Word} {x y : State (compile B)}
    (hx : aligned B x) (h : step (compile B) w x=some y) :
    aligned B y ∧ tick (compile B) w (translate B x) = some (translate B y) :=
  next (Q:=Control B) active w x.2 x.1 (instr B x.1) hx (discipline B x.1) h

theorem tick_iter (B : Stream.Block H) {w : Word} {n : Nat} {y : State (compile B)}
    (h : iter (step (compile B) w) (initial (compile B)) n=some y) :
    aligned B y ∧ iter (tick (compile B) w) (init (compile B)) n = some (translate B y) := by
  induction n generalizing y with
  | zero =>
    rw [iter,Option.some.injEq] at h
    subst y
    exact ⟨fun _ _ => rfl,rfl⟩
  | succ n ih =>
    rw [iter] at h
    cases e : iter (step (compile B) w) (initial (compile B)) n with
    | none => rw [e] at h; contradiction
    | some x =>
      obtain ⟨ax,ex⟩ := ih e
      rw [e,Option.bind_some] at h
      obtain ⟨ay,ey⟩ := tick_lift B ax h
      exact ⟨ay,by rw [iter,ex,Option.bind_some,ey]⟩

theorem head_le (B : Stream.Block H) {s : State (compile B)} {L : Nat}
    (ok : Safe L (compile B) s) :
    (translate B s).2.head ≤ L := by
  change address (Q:=Control B) active s.1 s.2 ≤ L
  unfold address
  cases active (T:=Option B.Q) (U:=Option B.Q) s.1 with
  | none => exact Nat.zero_le _
  | some h => exact ok h

end FixedOctal.OneHead.Physical
