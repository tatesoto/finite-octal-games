import MovingStrokeSync

/-! The complete odd direct exclusion uses only the solution equation
of the Boolean network and the literal distance of each unary step. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Addr Moving.Catalogue Moving.Early Moving.Uniform
variable {n i j a b x y v w k δ τ s β : Nat} {z t : Mark} {I : Ink}
variable {ι : Type} {d r t' : ι} {A : Index d r t'} {N : Switch.Program ι} {V : ι → Sig}

theorem HighSpot.input (u : Switch.Source ι)
    (q : HighSpot A.n (system A s V) y w (origin A u) a b) :
    b=0 ∧ w=8 ∧ Switch.read V u (a+14*s) := by
  have hw := q.high
  cases u with
  | one c =>
    obtain ⟨l,hl,h⟩ := q.data (by simp [origin]) (by simp [origin])
    change w=(if b=0 then dropInk ((system A s V).bit (A.atGate false c) (a+14*s)) l
      (if 0<A.atGate false c ∧ A.atGate false c%2=0 then 11 else 8) else l) at h
    have he : ¬(0<A.atGate false c ∧ A.atGate false c%2=0) := fun g => Bool.false_ne_true ((auxiliary A false c).mp g)
    rw [selected,ite_eq_right he] at h
    unfold dropInk at h
    split at h
    · split at h
      · exact ⟨by assumption,h,by assumption⟩
      · omega
    · omega
  | sum c e =>
    obtain ⟨l,hl,h⟩ := q.data (by simp [origin]) (by simp [origin])
    change w=(if b=0 then dropInk
      (both ((system A s V).bit (A.atGate false c)) ((system A s V).bit (A.atGate true e))
        (a+14*s)) l 8 else l) at h
    rw [selected,selected] at h
    unfold dropInk at h
    split at h
    · split at h
      · exact ⟨by assumption,h,by assumption⟩
      · omega
    · omega

theorem HighSpot.fixed_link (hn : 15≤n) (p : HighSpot n I x v z i j)
    (q : HighSpot n I y w t a b) (e : x=y+k) (hlt : v<16)
    (f : FixedLink n z t δ) (hk : (k:Int)=z.addr n-t.addr n-(δ:Int)*R (ell n)) : v≠w := by
  have eq : (k:Int)=z.addr n-t.addr n+(↑(0:Nat):Int)*C (ell n)-(δ:Int)*R (ell n) := by simpa using hk
  have sd := fixed_ok hn f
  cases f with
  | master c hc ec =>
    obtain ⟨_,m⟩ := p.sync hn q e (by simp) (by simp) sd.2.2.1 eq
    have := p.normal (by simp)
    have ob := q.label.2 rfl
    subst j
    have h : b=0 := by omega
    subst b
    have := p.y_twin
    omega
  | gate c hc ec =>
    obtain ⟨f,m⟩ := p.sync hn q e (by simp) (by simp) sd.2.2.1 eq
    obtain ⟨rfl,wg,u⟩ := q.u_wire
    rw [Nat.add_zero] at f m
    subst j;subst i
    have := p.x_wire ec u
    omega
  | top =>
    have l : v∈[17] := p.label.1
    simp at l;omega
  | mid =>
    have l : v∈[17] := p.label.1
    simp at l;omega

theorem HighSpot.program_link (h : Switch.Solves (27*s) (8*(s+β)) N V)
    (c : Bool) (m : ι) (u : Switch.Source ι) (tr : (u,δ)∈N m)
    (p : HighSpot A.n (system A s V) x v (target A c m) i j)
    (q : HighSpot A.n (system A s V) y w (origin A u) a b) (e : x=y+k)
    (hk : (k:Int)=(target A c m).addr A.n-(origin A u).addr A.n+
      (↑(8*β+δ):Int)*C (ell A.n)) : v≠w := by
  have eq := p.sync (τ:=8*β+δ) (δ:=0) A.many q e (by simp [target])
    (by cases u <;> simp [origin]) (by decide) (by simpa using hk)
  obtain ⟨rfl,we,t⟩ := q.input u
  have hj : j=0 := eq.2
  subst j
  have ne : ¬ V m (i+22*s) :=
    fun hv => ((h m _).mp hv).2 ⟨u,δ,tr,a+14*s,t,by omega⟩
  have hf : ¬ (system A s V).bit (A.atGate c m) (i+22*s) := by rw [selected];exact ne
  have := HighSpot.y_off p hf
  omega

theorem HighSpot.odd (h : Switch.Solves (27*s) (8*(s+β)) N V)
    (p : HighSpot A.n (system A s V) x v z i j)
    (q : HighSpot A.n (system A s V) y w t a b) (e : x=y+k) (ho : k%2=1)
    (hk : unary A.n (leads A β N) k) (hlt : v<16) : v≠w := by
  rcases p.link q e ho hk with ⟨δ,f,eq⟩|⟨c,m,u,δ,tr,rfl,rfl,eq⟩
  · exact p.fixed_link A.many q e hlt f eq
  · exact program_link h c m u tr p q e eq

variable {D : Design ι} {K : Fabric D} {L : Line}
  {A' : Index K.erase (K.raise false) (K.raise true)} {G : Int → Prop} {e : Nat}

theorem Plate.odd_direct (P : Plate K A' G L) {W : K.κ → Sig}
    (h : Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) W)
    (x : Nat) (hx : 4≤render A'.n G (system A' (L.s e) W) x)
    (hu : render A'.n G (system A' (L.s e) W) x<16)
    (k : Nat) (hk : allow (parse (L.word e 4)) 1 k) (ht : k<x) (ho : k%2=1)
    (hy : 4≤render A'.n G (system A' (L.s e) W) (x-k)) :
    render A'.n G (system A' (L.s e) W) x≠render A'.n G (system A' (L.s e) W) (x-k) := by
  obtain ⟨_,_,_,p⟩ := high_spot A'.many A'.odd (awake A' h) hx
  obtain ⟨_,_,_,q⟩ := high_spot A'.many A'.odd (awake A' h) hy
  exact p.odd h q (by omega) ho (((P.actual e).one k).mp hk) hu

end Moving.AddressBook
