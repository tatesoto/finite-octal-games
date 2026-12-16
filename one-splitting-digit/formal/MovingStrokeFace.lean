import MovingStrokeValues

/-! Evaluation of the prescribed Boolean values on the seven kinds
of changing main sites. This is a reading lemma for the candidate;
it does not suppose the actual nim sequence has these values. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Catalogue
variable {ι : Type} {d r t : ι} {A : Index d r t} {G : Int → Prop}

def gate (A : Index d r t) (V : ι → Sig) (k : Nat) : Sig :=
  fun y => ∃ b i, A.atGate b i=k ∧ V i y

def system (A : Index d r t) (s : Nat) (V : ι → Sig) : Ink :=
  ⟨s,gate A V,V r⟩

theorem selected (A : Index d r t) (s : Nat) (V : ι → Sig) (u : Bool) (i : ι) :
    (system A s V).bit (A.atGate u i)=V i := by
  funext y
  apply propext
  constructor
  · rintro ⟨b,j,h,e⟩
    have := (A.different b u j i h).2
    exact this ▸ e
  · exact fun e => ⟨u,i,rfl,e⟩

theorem auxiliary (A : Index d r t) (u : Bool) (i : ι) :
    (0<A.atGate u i ∧ A.atGate u i%2=0) ↔ u=true := by
  cases u
  · have h := (A.primary _).mpr ⟨i,rfl⟩
    unfold Primary at h
    exact ⟨fun v => False.elim (by omega),fun v => False.elim (Bool.false_ne_true v)⟩
  · exact ⟨fun _ => rfl,fun _ => by
      have h := (A.auxiliary _).mpr ⟨i,rfl⟩
      unfold Auxiliary at h
      omega⟩

theorem main_face (g : Book A.n G) (s : Nat) (V : ι → Sig) :
    Bands.Face V (places A) s (loc A.n .Z) d (render A.n G (system A s V)) where
  y u i y h := by
    let k := A.atGate u i
    change Bands.Ink (render A.n G (system A s V) (loc A.n (.Y k)+y*span A.n)) _ _ _
    rw [g.main A.many (show Mark.valid A.n (.Y k) from same_site A u i) (by simp) (by simp)]
    change Bands.Ink ((system A s V).pairInk (.Y k) 5 11 y 0 1) _ _ _
    rw [Ink.pairInk,ite_eq_left rfl,ite_eq_left (show 5*(system A s V).s≤y from h)]
    change Bands.Ink (dropInk ((system A s V).bit k (y+22*s)) 11 8) _ _ _
    rw [selected]
    exact lit _ _ _
  u b i y _ := by
    let k := A.atGate b i
    change Bands.Ink (render A.n G (system A s V) (loc A.n (.U k)+(y+4*s)*span A.n)) _ _ _
    rw [g.main A.many (show Mark.valid A.n (.U k) from same_site A b i) (by simp) (by simp)]
    change Bands.Ink (dropInk ((system A s V).bit k (y+4*s+18*s)) 1 8) _ _ _
    rw [selected,show y+4*s+18*s=y+22*s by omega]
    exact lit _ _ _
  x b i y h := by
    let k := A.atGate b i
    have v := same_site A b i
    change Bands.Ink (render A.n G (system A s V) (loc A.n (.X k)+(y+4*s)*span A.n)) _ _ _
    rw [g.main A.many (show Mark.valid A.n (.X k) from v.1) (by simp) (by simp)]
    change Bands.Ink ((system A s V).pairInk (.X k) 2 8 (y+4*s) 0 0) _ _ _
    rw [Ink.pairInk,ite_eq_left rfl,ite_eq_left (show 2*(system A s V).s≤y+4*s from
      (show 2*s≤y+4*s by omega))]
    change Bands.Ink (dropInk (k≠1 ∧ (system A s V).bit k (y+4*s+18*s)) 8 11) _ _ _
    rw [and_iff_right v.2,selected,show y+4*s+18*s=y+22*s by omega]
    exact lit _ _ _
  t b i y _ := by
    let k := A.atGate b i
    change Bands.Ink (render A.n G (system A s V) (loc A.n (.T k)+y*span A.n)) _ _ _
    rw [g.main A.many (show Mark.valid A.n (.T k) from same_site A b i) (by simp) (by simp)]
    change Bands.Ink (dropInk ((system A s V).bit k (y+14*s)) 2 (if 0<k ∧ k%2=0 then 11 else 8)) _ _ _
    simp only [k,selected,auxiliary]
    exact lit _ _ _
  k i j y := by
    let l := A.atGate false i
    let k := A.atGate true j
    change Bands.Ink (render A.n G (system A s V) (loc A.n (.K l k)+y*span A.n)) _ _ _
    rw [g.main A.many (show Mark.valid A.n (.K l k) from
      ⟨(A.primary _).mpr ⟨i,rfl⟩,(A.auxiliary _).mpr ⟨j,rfl⟩⟩) (by simp) (by simp)]
    change Bands.Ink (dropInk (both ((system A s V).bit l) ((system A s V).bit k) (y+27*s)) 3 4) _ _ _
    rw [selected,selected]
    exact lit _ _ _
  b i j y := by
    let l := A.atGate false i
    let k := A.atGate true j
    change Bands.Ink (render A.n G (system A s V) (loc A.n (.B l k)+(y+13*s)*span A.n)) _ _ _
    rw [g.main A.many (show Mark.valid A.n (.B l k) from
      ⟨(A.primary _).mpr ⟨i,rfl⟩,(A.auxiliary _).mpr ⟨j,rfl⟩⟩) (by simp) (by simp)]
    change Bands.Ink (dropInk (both ((system A s V).bit l) ((system A s V).bit k) (y+13*s+14*s)) 2 8) _ _ _
    rw [selected,selected,show y+13*s+14*s=y+27*s by omega]
    exact lit _ _ _
  z y _ := by
    change Bands.Ink (render A.n G (system A s V) (loc A.n .Z+(y+3*s)*span A.n)) _ _ _
    rw [g.main A.many (show Mark.valid A.n .Z from trivial) (by decide) (by decide)]
    change Bands.Ink (dropInk ((system A s V).bit 0 (y+3*s+19*s)) 0 4) _ _ _
    have he := selected A s V false d
    rw [A.erase] at he
    rw [he,show y+3*s+19*s=y+22*s by omega]
    exact lit _ _ _

end Moving.AddressBook
