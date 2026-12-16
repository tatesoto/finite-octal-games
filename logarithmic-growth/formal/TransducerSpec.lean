import EffectiveSearch

/-!
An ordinary total binary transducer is a single finite transition
table, one head and a two-way tape. An undefined transition halts.
At that point the head must be back on cell zero and the entire tape
must literally equal a fresh binary input tape for the answer. In
particular no output decoder, bound on the answer length, external
track, sentinel or residual work symbol is allowed.
-/
namespace StopOctal.Transducer
open Binary Steps Listed Assembler

def Clean (T : Binary.Program) :=
  T.low≠T.high ∧ T.low≠T.control.spec.blank ∧ T.high≠T.control.spec.blank

def Writes (T : Binary.Program) (u v : Bits) :=
  ∃ (n : Nat) (c : Tape.Config T.q T.a),
    Partial.run T.control.spec (T.input u) n=some c ∧
    Partial.instruction T.control.spec c=none ∧ c.head=0 ∧
    c.tape=(Partial.initial T.control.spec (T.input v)).tape

def Computes (f : Bits → Bits) :=
  ∃ T : Binary.Program, Clean T ∧ ∀ w, Writes T w (f w)

def ReducesTo (A B : Bits → Prop) :=
  ∃ f : Bits → Bits, Computes f ∧ ∀ w, A w ↔ B (f w)

variable {Q A : Type} {u v : Bits}

def Final (M : Single.CPU Q A) (p : Q) (w : Bits) : Single.Conf Q A :=
  ⟨p,0,(Single.initial M w).tape⟩

theorem packed {M : Single.CPU Q A} [Listed Q] [DecidableEq Q]
    [Listed A] [DecidableEq A] {p : Q}
    (hr : Reach (Single.step M) (Single.initial M u) (Final M p v))
    (hh : Single.step M (Final M p v)=none) : Writes (Single.compile M) u v := by
  obtain ⟨n,hn⟩ := hr
  refine ⟨n,Single.pack (Final M p v),?_,?_,rfl,?_⟩
  · change Partial.run (Single.machine M).table.spec _ _=_
    rw [Partial.table_equiv,partial_iter,Single.packed_init,Single.packed_iter,hn]
    rfl
  · change Partial.instruction (Single.machine M).table.spec _=_
    rw [Partial.table_equiv]
    have he := Single.packed_step M (Final M p v)
    rw [hh,Partial.tick] at he
    exact Option.map_eq_none_iff.mp he
  · change _=(Partial.initial (Single.machine M).table.spec _).tape
    rw [Partial.table_equiv,Single.packed_init]
    rfl

theorem code_inj [Listed A] [DecidableEq A] {x y : A} (h : code x=code y) : x=y :=
  (decode_code x).symm.trans ((congrArg Listed.decode h).trans (decode_code y))

theorem clean_of_letters (M : Single.CPU Q A) [Listed Q] [DecidableEq Q]
    [Listed A] [DecidableEq A]
    (hd : M.letter false≠M.letter true)
    (hb : ∀ b, M.letter b≠M.blank) :
    Clean (Single.compile M) := by
  unfold Clean
  change code (M.letter false)≠code (M.letter true) ∧
    code (M.letter false)≠(Single.machine M).table.spec.blank ∧
    code (M.letter true)≠(Single.machine M).table.spec.blank
  rw [Partial.table_equiv]
  exact ⟨fun h => hd (code_inj h),fun h => hb false (code_inj h),fun h => hb true (code_inj h)⟩

def symbol (T : Binary.Program) (b : Bool) := if b then T.high else T.low

def interpret (T : Binary.Program) (x : Fin T.a) : Option Bool :=
  if x=T.low then some false else if x=T.high then some true else none

variable {T : Binary.Program} {z : Bits}

theorem blank (h : Clean T) : interpret T T.control.spec.blank=none := by
  simp [interpret,Ne.symm h.2.1,Ne.symm h.2.2]

theorem letter (h : Clean T) (b : Bool) : interpret T (symbol T b)=some b := by
  cases b <;> simp [interpret,symbol,Ne.symm h.1]

theorem input_tape (T : Binary.Program) (w : Bits) (i : Int) :
    (Partial.initial T.control.spec (T.input w)).tape i =
      if 0≤i then (w[i.toNat]?.map (symbol T)).getD T.control.spec.blank
      else T.control.spec.blank := by
  change Partial.loaded _ (w.map (symbol T)) (w.map (symbol T)).length _=_
  rw [Partial.loaded,List.length_map,List.getElem?_map]
  by_cases hp : 0≤i
  · by_cases hi : i.toNat<w.length
    · simp [hp,show i<(w.length:Int) by omega]
    · simp [hp,show ¬i<(w.length:Int) by omega]
  · simp [hp]

theorem input_read (h : Clean T) (w : Bits) (i : Nat) :
    interpret T ((Partial.initial T.control.spec (T.input w)).tape i)=w[i]? := by
  rw [input_tape,ite_eq_left (by omega),Int.toNat_natCast]
  cases w[i]? with
  | none => exact blank h
  | some b => exact letter h b

theorem last_step {α : Type} {f : α → Option α} {x y : α} {n : Nat}
    (h : iter f x n=some y) (hh : f y=none) : iter f x (n+1)=none := by
  rw [iter,h]; exact hh

theorem terminal_unique {α : Type} {f : α → Option α} {x y z : α}
    {n m : Nat} (hy : iter f x n=some y) (hy' : f y=none)
    (hz : iter f x m=some z) (hz' : f z=none) : y=z := by
  have hn := (suffix hy (last_step hz hz')).1
  have hm := (suffix hz (last_step hy hy')).1
  rw [show n=m by omega,hz] at hy
  exact (Option.some.inj hy).symm

theorem Writes.functional (h : Clean T) (hv : Writes T u v) (hz : Writes T u z) : v=z := by
  obtain ⟨n,c,hn,hc,_,ht⟩ := hv
  obtain ⟨m,d,hm,hd,_,hs⟩ := hz
  rw [partial_iter] at hn hm
  have he : c=d := terminal_unique hn (by rw [Partial.tick,hc];rfl) hm
    (by rw [Partial.tick,hd];rfl)
  subst d
  exact List.ext_getElem? (fun i => by rw [← input_read h v i,←input_read h z i,←ht,←hs])

end StopOctal.Transducer

