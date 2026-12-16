import One17Sound
import GuySmith

/-! Extraction of the one-heap outcome, including the factor 40P in
every period. Only the dynamic membership of the output column is left
to the circuit. -/
namespace StopOctal.One17
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {f : Nat → Nat} {m n x p k : Nat}

def visible (f : Nat → Nat) (k : Nat) := 512≤f (k*C+O)

theorem Fired.when_zero (h : Fired f n) (hz : bg n=0) : n%C=O := by
  obtain ⟨x,y,a,b,_,_,he,ha,hb,_,_,hh⟩ := h
  have hu := (ha.sum hb he).1.mpr hh
  rw [hz] at hu
  simp only [hit,trigger,slot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Prod.mk.injEq] at hh
  rcases hh with ((⟨⟨rfl,_⟩,rfl,_⟩|hh)|(⟨⟨rfl,_⟩,rfl,_⟩|hh))
  · exact False.elim ((by decide : (13 ^^^ (16 : Nat))≠0) hu)
  · unfold d C O Rf D at *;omega
  · exact False.elim ((by decide : (16 ^^^ (13 : Nat))≠0) hu)
  · unfold d C O Rf D at *;omega

theorem Forced.when_zero (h : Forced n) (hz : bg n=0) :
    Clock n ∨ (∃ x, Clock x ∧ n=x+32780) ∨ n=T := by
  rcases h with h|⟨x,i,hx,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact .inl h
  · have hh := hx.adjacent hi
    right;left;exact ⟨x,hx,by unfold D;omega⟩
  · right;right
    unfold bg T D at *;omega

theorem read_visible (h : n%C=O) : n=n/C*C+O := by unfold C O at *;omega

theorem Shape.loss_exact (h : Shape f) (n : Nat) :
    f n=0 ↔
    (∃ x, Clock x ∧ n=x+D) ∨
    (bg n=0 ∧ ¬Clock n ∧ ¬(∃ x, Clock x ∧ n=x+32780) ∧ n≠T ∧
      ¬(n%C=O ∧ visible f (n/C))) := by
  constructor
  · intro hz
    by_cases hb : bg n=0
    · have hn : ¬Forced n := fun hc => Nat.not_le_of_gt (by omega : f n<512) (h.forced hc)
      refine .inr ⟨hb,fun hc => hn (.inl hc),?_,?_,?_⟩
      · rintro ⟨x,hx,he⟩
        exact hn (.inr (.inl ⟨x,0,hx,by decide,by simpa using he⟩))
      · intro he
        exact hn (.inr (.inr ⟨0,by decide,by simpa using he⟩))
      · rintro ⟨hr,hh⟩
        unfold visible at hh
        rw [←read_visible hr] at hh
        omega
    · obtain ⟨x,i,hx,hi,he,hf⟩ := (h.shifted_exact n).mp ⟨by omega,by omega⟩
      exact .inl ⟨x,hx,by unfold D at he ⊢;omega⟩
  · rintro (⟨x,hx,rfl⟩|⟨hb,hc,ha,ht,hw⟩)
    · simpa using h.clocks x 0 hx (by decide)
    · by_cases hh : f n<512
      · have := h.lt hh;omega
      rcases (h.high n).mp (by omega) with hu|hu
      · exact False.elim ((hu.when_zero hb).elim hc (fun hx => hx.elim ha ht))
      · have hr := hu.when_zero hb
        exact False.elim (hw ⟨hr,by unfold visible;rw [←read_visible hr];omega⟩)

def tail (f : Nat → Nat) (n : Nat) :=
  n%C=X+D ∨
    (n%P<128 ∧ n%2=0 ∧ n%C≠X ∧ n%C≠R ∧ ¬(n%C=O ∧ visible f (n/C)))

theorem Shape.loss_tail (h : Shape f) (hn : 3*C≤n) : f n=0 ↔ tail f n := by
  rw [h.loss_exact]
  have h1 : (∃ x, Clock x ∧ n=x+D) ↔ n%C=X+D := by
    constructor
    · rintro ⟨x,hx,he⟩
      unfold Clock C X Xf D at *;omega
    · intro h0;exact ⟨n-D,.inr (by unfold C X D at *;omega),by unfold C D at *;omega⟩
  have h2 : (∃ x, Clock x ∧ n=x+32780) ↔ n%C=R := by
    constructor
    · rintro ⟨x,hx,he⟩
      unfold Clock C X R Xf at *;omega
    · intro h0;exact ⟨n-32780,.inr (by unfold C X R at *;omega),by unfold C at *;omega⟩
  have h3 : Clock n ↔ n%C=X := by unfold Clock Xf C at *;omega
  have h4 : bg n=0 ↔ n%P<128 ∧ n%2=0 := by unfold bg P;omega
  have h5 : n≠T := by unfold C T at *;omega
  rw [h1,h2,h3,h4,and_iff_right h5]
  simp only [tail,and_assoc,Ne]

theorem Shape.output_read (h : Shape f) (k : Nat) :
    f (k*C+O)=0 ↔ ¬visible f k := by
  have hh : bg (k*C+O)=0 := by unfold bg C O;omega
  unfold visible
  constructor
  · intro h0;omega
  · intro hn;have := h.lt (n:=k*C+O) (by omega);omega

end StopOctal.One17
