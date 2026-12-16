import TapeStep
import ClockBoard

/-!
Diagonal simulation of the bi-infinite tape. The wire index none denotes
reporting; the input record none denotes an absent neighbor. Every actual
cell emits exactly one record in addition to the report bit.
-/
namespace StopOctal.Tape
open StopOctal.Grid
open StopOctal.Clocks
open StopOctal.ClockPhase

abbrev Wire (q a : Nat) := Option (Record q a)

variable {q a t i j : Nat}

def encode (M : Machine q a) (v : Record q a) : Bits (Wire q a)
  | none => isReport M v = true
  | some u => u=v

def input (M : Machine q a) : Option (Record q a) → Bits (Wire q a)
  | none => blank
  | some v => encode M v

def matchesInput (x : Bits (Wire q a)) : Option (Record q a) → Prop
  | none => ∀ v ∈ records q a, ¬x (some v)
  | some u => x (some u)

/-- A finite disjunction over the two predecessor records, using only
tests of individual input bits or absence of any record. -/
def machineTable (M : Machine q a) : Table (Wire q a) :=
  fun x y b => ∃ u ∈ choices q a, ∃ v ∈ choices q a,
    matchesInput x u ∧ matchesInput y v ∧ encode M (update M u v) b

theorem matches_input (M : Machine q a) (u v : Option (Record q a)) :
    matchesInput (input M u) v ↔ v=u := by
  cases u <;> cases v <;> simp [matchesInput,input,blank,encode,records_complete]

theorem table_input (M : Machine q a) (u v : Option (Record q a)) :
    machineTable M (input M u) (input M v) = encode M (update M u v) := by
  funext b
  apply propext
  constructor
  · rintro ⟨x,_,y,_,hx,hy,h⟩
    rwa [←(matches_input M u x).mp hx,←(matches_input M v y).mp hy]
  · intro h
    exact ⟨_,choices_complete u,_,choices_complete v,
      (matches_input _ _ _).mpr rfl,(matches_input _ _ _).mpr rfl,h⟩

theorem table_00 (M : Machine q a) :
    machineTable M blank blank = encode M (.single (M.blank,some M.start)) :=
  table_input M none none

theorem table_01 (M : Machine q a) (v : Record q a) :
    machineTable M blank (encode M v) = encode M (update M none (some v)) :=
  table_input M none (some v)

theorem table_10 (M : Machine q a) (u : Record q a) :
    machineTable M (encode M u) blank = encode M (update M (some u) none) :=
  table_input M (some u) none

theorem table_11 (M : Machine q a) (u v : Record q a) :
    machineTable M (encode M u) (encode M v) =
      encode M (update M (some u) (some v)) :=
  table_input M (some u) (some v)

def EvenDiag (M : Machine q a) (t : Nat) : Prop :=
  ∀ i j : Nat, i+j=2*t →
    plane (machineTable M) i j =
      encode M (.single (cell (run M t) ((i:Int)-t)))

def OddDiag (M : Machine q a) (t : Nat) : Prop :=
  ∀ i j : Nat, i+j=2*t+1 →
    plane (machineTable M) i j =
      encode M (.pair (cell (run M t) ((i:Int)-t-1)) (cell (run M t) ((i:Int)-t)))

theorem even_zero (M : Machine q a) : EvenDiag M 0 := by
  intro i j h
  have hi : i=0 := by omega
  have hj : j=0 := by omega
  subst i; subst j
  rw [plane,table_00]
  simp [run,initial,cell]

theorem odd_step (M : Machine q a) (he : EvenDiag M t) : OddDiag M t := by
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [plane,he 0 j (by omega),table_01]
      have hf := cell_far M t ((0:Nat)- (t:Int)-1) (by omega)
      rw [hf]
      rfl
  | succ i =>
    cases j with
    | zero =>
      rw [plane,he i 0 (by omega),table_10]
      have hf := cell_far M t ((i.succ:Int)-t) (by omega)
      rw [hf,show (i.succ:Int)-t-1=(i:Int)-t by omega]
      rfl
    | succ j =>
      rw [plane,he i (j+1) (by omega),he (i+1) j (by omega),table_11]
      rw [show (i.succ:Int)-t-1=(i:Int)-t by omega]
      rfl

theorem even_step (M : Machine q a) (ho : OddDiag M t) : EvenDiag M (t+1) := by
  intro i j h
  rw [run,←step_cell]
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [plane,ho 0 j (by omega),table_01]
      simp only [update]
      have hf := cell_far M t ((0:Nat)-((t+1:Nat):Int)-1) (by omega)
      rw [hf,show (0:Nat)-((t+1:Nat):Int)=(0:Nat)-(t:Int)-1 by omega,
        show (0:Nat)-(t:Int)-1+1=(0:Nat)-(t:Int) by omega]
  | succ i =>
    cases j with
    | zero =>
      rw [plane,ho i 0 (by omega),table_10]
      simp only [update]
      have hf := cell_far M t ((i.succ:Int)-((t+1:Nat):Int)+1) (by omega)
      rw [hf,show (i.succ:Int)-((t+1:Nat):Int)=(i:Int)-t by omega]
    | succ j =>
      rw [plane,ho i (j+1) (by omega),ho (i+1) j (by omega),table_11]
      simp only [update]
      rw [show (i.succ:Int)-((t+1:Nat):Int)=(i:Int)-t by omega,
        show (i.succ:Int)-t=(i:Int)-t+1 by omega]

theorem diagonal (M : Machine q a) (t : Nat) : EvenDiag M t ∧ OddDiag M t := by
  induction t with
  | zero => exact ⟨even_zero M,odd_step M (even_zero M)⟩
  | succ t ih =>
    have he := even_step M ih.2
    exact ⟨he,odd_step M he⟩

theorem plane_report (M : Machine q a) (i j : Nat) :
    plane (machineTable M) i j none ↔
      ∃ t : Nat, i+j=2*t ∧ (i:Int)-t=(run M t).head ∧
        M.report (run M t).state=true := by
  let t := (i+j)/2
  by_cases he : i+j=2*t
  · rw [(diagonal M t).1 i j he]
    change isReport M (.single (cell (run M t) ((i:Int)-t)))=true ↔ _
    rw [report_cell]
    constructor
    · intro h; exact ⟨t,he,h⟩
    · rintro ⟨u,hu,h⟩
      have : u=t := by omega
      rwa [←this]
  · have ho : i+j=2*t+1 := by omega
    rw [(diagonal M t).2 i j ho]
    constructor
    · intro h; exact (Bool.false_ne_true h).elim
    · rintro ⟨u,hu,_⟩; omega

theorem model_report (M : Machine q a) (n : Nat) :
    model allOn (machineTable M) n none ↔
      ∃ i j t : Nat, n=site i j ∧ i+j=2*t ∧ (i:Int)-t=(run M t).head ∧
        M.report (run M t).state=true := by
  constructor
  · rintro ⟨_,i,j,he,h⟩
    obtain ⟨t,h'⟩ := (plane_report M i j).mp h
    exact ⟨i,j,t,he,h'⟩
  · rintro ⟨i,j,t,rfl,h⟩
    exact ⟨domain_all.mpr ⟨i,j,rfl⟩,i,j,rfl,(plane_report M i j).mpr ⟨t,h⟩⟩

theorem report_equiv (M : Machine q a) :
    (∃ n, model allOn (machineTable M) n none) ↔ Reports M := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨i,j,t,_,_,_,hr⟩ := (model_report M n).mp h
    exact ⟨t,hr⟩
  · rintro ⟨t,h⟩
    let i := ((t:Int)+(run M t).head).toNat
    let j := ((t:Int)-(run M t).head).toNat
    have hb := head_bound M t
    exact ⟨site i j,(model_report M _).mpr ⟨i,j,t,rfl,by omega,by omega,h⟩⟩


def simulated (M : Machine q a) : Board (Wire q a) :=
  model allOn (machineTable M)

def signal (M : Machine q a) (n : Nat) := simulated M n none

theorem signal_pos (M : Machine q a) {n : Nat} (h : signal M n) : 0<n := by
  obtain ⟨i,j,rfl⟩ := domain_full h.1
  exact site_pos i j

end StopOctal.Tape
