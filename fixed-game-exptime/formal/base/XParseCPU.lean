import XBitCursor
import XTimeBlocks
import ShortParseMacros

set_option autoImplicit false
namespace FixedOctal.ParseCPU
open StopOctal Steps Listed Tape Timed
open FixedOctal Parse

abbrev PC (Q : Type) := Sum (Stack.Control Q) (Q × Cursor.Phase)
abbrev A (R : Type) := Cursor.Cell (Stack.Cell R)

instance {B : Type} [Listed B] : Listed (Cursor.Cell B) :=
  let encode : Bool × (Bool × (Bool × B)) → Cursor.Cell B := fun ⟨b,o,k,v⟩ => ⟨b,o,k,v⟩
  ⟨(Listed.all (α := Bool × (Bool × (Bool × B)))).map encode,
    fun ⟨b,o,k,v⟩ => List.mem_map.mpr ⟨(b,o,k,v),Listed.mem _,rfl⟩⟩

variable {Q R : Type} [DecidableEq R]

def ordinary (M : Parse.Code Q R) (input : R) : Stack.Program Q R :=
  ⟨M.start,fun q => (M.code q).getD .halt,input⟩

def instr (M : Parse.Code Q R) (r : R) (pc : PC Q) (a : A R) :
    Option (PC Q × A R × Tape.Move) :=
  match pc with
  | .inl p =>
    if p.1=.scan ∧ (M.code p.2).isNone then
      some (.inr (p.2,.seek),a,.stay)
    else
      (Stack.instr (ordinary M r) p a.work).map (fun ⟨q,v,d⟩ => (.inl q,{a with work:=v},d))
  | .inr (q,.done b) => some (.inl (.scan,M.read q b),a,.stay)
  | .inr (q,p) =>
    (Cursor.instr p a).map (fun ⟨p',v,d⟩ => (.inr (q,p'),v,d))

def cpu (M : Parse.Code Q R) (r : R) : Single.CPU (PC Q) (A R) :=
  ⟨.inl (.scan,M.start),⟨false,false,false,Stack.blank⟩,
    fun b => ⟨b,false,false,Stack.blank⟩,instr M r⟩

def liftWork (b : Int → Bool) (p : Nat) (c : Stack.CellState Q R) :
    Single.Conf (PC Q) (A R) :=
  ⟨.inl c.pc,c.pos,Cursor.model b c.tape (some p)⟩

def liftRead (q : Q) (c : Single.Conf Cursor.Phase (A R)) :
    Single.Conf (PC Q) (A R) :=
  ⟨.inr (q,c.pc),c.pos,c.tape⟩

def represent (b : Int → Bool) (z : Parse.State Q R) : Single.Conf (PC Q) (A R) :=
  liftWork b z.2.1 (Stack.represent (z.1,z.2.2))

omit [DecidableEq R] in
theorem put_work (b : Int → Bool) (p : Nat) (u : Int → Stack.Cell R) (i : Int) (s : Stack.Cell R) :
    put (Cursor.model b u (some p)) i {(Cursor.model b u (some p) i) with work:=s} =
      Cursor.model b (put u i s) (some p) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [put,Cursor.model]
  · simp [put,Cursor.model,h]

theorem lift_work (M : Parse.Code Q R) (r : R) (b : Int → Bool) (p : Nat)
    {x y : Stack.CellState Q R} (h : Single.step (Stack.cpu (ordinary M r)) x=some y) :
    Single.step (cpu M r) (liftWork b p x)=some (liftWork b p y) := by
  have n : ¬(x.pc.1=.scan ∧ (M.code x.pc.2).isNone=true) := by
    intro e
    have j : M.code x.pc.2=none := by simpa using e.2
    simp [Single.step,Stack.cpu,Stack.instr,ordinary,e.1,j] at h
  change (Stack.instr (ordinary M r) x.pc (x.tape x.pos)).map (Single.act x)=some y at h
  cases e : Stack.instr (ordinary M r) x.pc (x.tape x.pos) with
  | none => simp [e] at h
  | some a =>
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst y
    obtain ⟨q,a,d⟩ := a
    simp only [Single.step,cpu,liftWork,instr,n,ite_false,Cursor.model,e,Option.map_some,Single.act]
    simpa only [Cursor.model] using congrArg (fun t => some (⟨Sum.inl q,x.pos+Tape.delta d,t⟩ : Single.Conf (PC Q) (A R)))
      (put_work b p x.tape x.pos a)

theorem lift_read (M : Parse.Code Q R) (r : R) (q : Q)
    {x y : Single.Conf Cursor.Phase (A R)} (h : Single.step (Cursor.cpu Stack.blank) x=some y) :
    Single.step (cpu M r) (liftRead q x)=some (liftRead q y) := by
  change (Cursor.instr x.pc (x.tape x.pos)).map (Single.act x) = some y at h
  cases hp : x.pc <;> simp only [Single.step,cpu,liftRead,instr,hp]
  · cases e : Cursor.instr .seek (x.tape x.pos) with
    | none => simp [hp,e] at h
    | some a =>
      obtain ⟨p,a,d⟩ := a
      simp only [hp,e,Option.map_some,Option.some.injEq] at h
      subst y
      simp [Single.act]
  · simp only [hp,Cursor.instr,Option.map_some,Option.some.injEq] at h
    subst y
    rfl
  · cases e : Cursor.instr (.back _) (x.tape x.pos) with
    | none => simp [hp,e] at h
    | some a =>
      obtain ⟨p,a,d⟩ := a
      simp only [hp,e,Option.map_some,Option.some.injEq] at h
      subst y
      simp [Single.act]
  · simp [hp,Cursor.instr] at h

theorem macro_step (M : Parse.Code Q R) (r : R) (b : Int → Bool) (x y : Parse.State Q R)
    (h : Parse.step M (fun i => b i) x=some y) (L : Nat)
    (hs : ∀ s,(x.2.2 s).length≤L) (hp : x.2.1≤L) :
    Within (Single.step (cpu M r)) (represent b x) (represent b y) (2*L+5) := by
  obtain ⟨q,p,s⟩ := x
  change p≤L at hp
  change (match M.code q with
    | none => some (M.read q (b p),p+1,s)
    | some cmd => (Stack.act s cmd).map (fun v => (v.1,p,v.2)))=some y at h
  cases e : M.code q with
  | none =>
    simp only [e,Option.some.injEq] at h
    subst y
    have a : Single.step (cpu M r) (represent b (q,p,s))=
        some (liftRead q (Cursor.posAt b (Stack.image s) (some p) .seek 0)) := by
      simp [Single.step,cpu,instr,represent,liftWork,liftRead,Stack.represent,Stack.atPos,
        Cursor.posAt,e,Single.act,Tape.delta,put_same]
    have c : Single.step (cpu M r)
        (liftRead q (Cursor.posAt b (Stack.image s) (some (p+1)) (.done (b p)) 0))=
        some (represent b (M.read q (b p),p+1,s)) := by
      simp [Single.step,cpu,instr,represent,liftWork,liftRead,Stack.represent,Stack.atPos,
        Cursor.posAt,Single.act,Tape.delta,put_same]
    have E := FixedOctal.Timed.lift_iter (liftRead (R:=R) q) (fun _ _ => lift_read M r q)
      (Cursor.read_next b (Stack.image s) Stack.blank p)
    exact (((Within.one a).trans ⟨_,Nat.le_refl _,E⟩).trans (Within.one c)).mono (by omega)
  | some cmd =>
    cases z : Stack.act s cmd with
    | none => simp [e,z] at h
    | some v =>
      simp only [e,z,Option.map_some,Option.some.injEq] at h
      subst y
      have V : Stack.step (ordinary M r) (q,s)=some v := by simp [Stack.step,ordinary,e,z]
      obtain ⟨n,hn,en⟩ := Timed.macro_cost (ordinary M r) (q,s) v L hs V
      exact ⟨n,by omega,FixedOctal.Timed.lift_iter (liftWork b p) (fun _ _ => lift_work M r b p) en⟩

theorem run_time (M : Parse.Code Q R) (r : R) (b : Int → Bool) {x y : Parse.State Q R}
    {n L : Nat} (h : iter (Parse.step M (fun i => b i)) x n=some y)
    (hs : ∀ s,(x.2.2 s).length≤L) (hp : x.2.1≤L) :
    Within (Single.step (cpu M r)) (represent b x) (represent b y) (n*(2*(L+n)+5)) := by
  induction n generalizing y with
  | zero =>
    cases h
    exact ⟨0,by simp,rfl⟩
  | succ n ih =>
    rw [iter] at h
    cases e : iter (Parse.step M (fun i => b i)) x n with
    | none => simp [e] at h
    | some z =>
      simp only [e,Option.bind_some] at h
      have hl : ∀ s,(z.2.2 s).length≤L+n := fun s =>
        Nat.le_trans (Parse.iter_growth e s).2 (Nat.add_le_add_right (hs s) n)
      have hpos : z.2.1≤L+n := Nat.le_trans (Parse.iter_growth e r).1 (Nat.add_le_add_right hp n)
      have a := ih e
      have c := macro_step M r b z y h (L+n) hl hpos
      rw [Nat.succ_mul]
      apply (a.trans c).mono
      have j : 2*(L+n)+5≤2*(L+(n+1))+5 := by omega
      exact Nat.add_le_add (Nat.mul_le_mul_left _ j) j

end FixedOctal.ParseCPU
