import MovingFeedControl

/-! An arc is a finite run with no signal on its half-open interval.
Endpoints need not be silent. All eventual outputs will be obtained at
successive endpoints, not merely as a subsequence of the machine run. -/
namespace Moving.Feed
open StopOctal Binary Listed

variable {T : Program} {c d e : Config T}

theorem add (T : Program) (c : Config T) (m n : Nat) :
    run T c (m+n)=run T (run T c m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,run,ih];rfl

def Silent (c : Config T) := ∀ j, signal T j c.pc=false
def Walk (c d : Config T) (n : Nat) :=
  run T c n=d ∧ ∀ i, i<n → Silent (run T c i)
def Arc (c d : Config T) := ∃ n, Walk c d n

theorem Arc.same (c : Config T) : Arc c c := ⟨0,rfl,fun _ h => False.elim (by omega)⟩

theorem Arc.one (hx : Silent c) (he : step T c=d) : Arc c d :=
  ⟨1,he,fun i hi => by rw [show i=0 by omega];exact hx⟩

theorem Arc.trans (u : Arc c d) (v : Arc d e) : Arc c e := by
  obtain ⟨m,hm,hu⟩ := u
  obtain ⟨n,hn,hv⟩ := v
  refine ⟨m+n,by rw [add,hm,hn],?_⟩
  intro i hi
  by_cases h : i<m
  · exact hu i h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m≤i by omega)
    rw [add,hm]
    exact hv j (by omega)

def zip (T : Program) (L n : Nat) (w : Int → Fin T.a) : Int → Symbol T :=
  fun x => (w x,mark L n x)

def setup (T : Program) (w : Bits) := (Partial.initial T.control.spec (T.input w)).tape

def ready (T : Program) (w : Bits) (z : Fin T.a) : Int → Fin T.a :=
  fun i => if i=0 then z else setup T w (i-1)

theorem blanks (T : Program) :
    ready T [] T.control.spec.blank=(fun _ => T.control.spec.blank) := by
  funext x
  simp [ready,setup,Transducer.input_tape]

theorem put_cons (T : Program) (x : Bool) (w : Bits) :
    ready T w (Transducer.symbol T x)=setup T (x::w) := by
  funext i
  by_cases hi : i=0
  · subst i;simp [ready,setup,Transducer.input_tape]
  · by_cases pos : 0<i
    · have ix : i.toNat=(i-1).toNat+1 := by omega
      simp only [ready,hi,ite_false,setup,Transducer.input_tape,
        ite_eq_left (show 0≤i-1 by omega),ite_eq_left (show 0≤i by omega),
        ix,List.getElem?_cons_succ]
    · simp only [ready,hi,ite_false,setup,Transducer.input_tape,
        ite_eq_right (show ¬0≤i-1 by omega),ite_eq_right (show ¬0≤i by omega)]

theorem overwrite (T : Program) (L n : Nat) (w : Bits) (z : Fin T.a) (b : Bool) :
    Listed.put (zip T L n (ready T w z)) 0 (Transducer.symbol T b,home) =
    zip T L n (setup T (b::w)) := by
  rw [←put_cons]
  funext x
  by_cases h : x=0
  · subst x;rfl
  · simp [Listed.put,h,zip,ready]

end Moving.Feed
