import XSeek

set_option autoImplicit false
namespace FixedOctal.OneHead
open StopOctal Steps Listed FixedOctal Bits

variable {H : Nat} {B : Stream.Block H} {m : Mem H} {w : Word}
         {a : Stream.Mem H}

/-- Between source steps the sole physical input head and all work
heads are at their origins. Work tape h contains a least-significant-
bit-first address without high zeroes. -/
structure Encodes (w : Word) (a : Stream.Mem H) (m : Mem H) : Prop where
  beginPos : m.pos=0
  output : m.out=a.out
  bounded : ∀ h, a.heads h ≤ w.length+1
  tracks : ∀ h, ∃ r : Word, Normal r ∧ number r = a.heads h ∧ m.work h = tape [] r

theorem Encodes.parked (e : Encodes w a m) : Parked m := by
  intro i
  obtain ⟨r,_,_,hr⟩ := e.tracks i
  rw [hr]
  rfl

theorem Encodes.safe (e : Encodes w a m) (q : Control B) :
    Safe (logWidth w) (compile B) (q,m) := by
  intro i
  change (m.work i).past.length ≤ _
  simp [e.parked i]

theorem Encodes.restore (e : Encodes w a m) (h : Fin H)
    (p : Nat) (hp : p ≤ w.length+1) (r : Word) (hr : Normal r) (et : number r=p) :
    Encodes w (Stream.replace a h p) (slot m h 0 [] r) := by
  refine ⟨rfl,e.output,?_,?_⟩
  · intro i
    by_cases hi : i=h
    · subst i
      simpa
    rw [Stream.replaced_other _ _ _ _ hi]
    exact e.bounded _
  · intro i
    by_cases hi : i=h
    · subst i
      exact ⟨r,hr,by simpa,by simp [slot]⟩
    obtain ⟨t,ht,kt,rt⟩ := e.tracks i
    exact ⟨t,ht,by rwa [Stream.replaced_other _ _ _ _ hi],by simp [slot,put,hi,rt]⟩

def macroTime (w : Word) := 2*((w.length+1)*linear w)+4

theorem serve (e : Encodes w a m) (q : B.Q) (h : Fin H) (k : Option B.Q)
    (p : Nat) (hp : p ≤ w.length+1)
    (enter : instr B (.inl (some q)) = .go (call .seek h (some q)))
    (actAt : step (compile B) w (loc m h (some q) .arrive (a.heads h) [] []) =
      some (loc m h k .ret p [] [])) :
    ∃ u : Mem H, Encodes w (Stream.replace a h p) u ∧
      Run B w (.inl (some q),m) (.inl k,u) (macroTime w) := by
  obtain ⟨r,hr,er,mr⟩ := e.tracks h
  have go : Run B w (.inl (some q),m) (loc m h (some q) .seek 0 [] r) 1 := by
    apply Path.one (e.safe _)
    have eq : slot m h 0 [] r=m := by
      unfold slot
      rw [←mr,put_same,←e.beginPos]
    change act w m (instr B (.inl (some q))) = _
    rw [enter]
    simp [act,loc,eq]; rfl
  have find := seek (w:=w) h (some q) e.parked 0 r hr (by simpa [er] using e.bounded h)
  rw [er,Nat.zero_add] at find
  have arrive : Run B w (loc m h (some q) .arrive (a.heads h) [] [])
        (loc m h k .ret p [] []) 1 := Path.one (local_safe e.parked (by simp)) actAt
  obtain ⟨t,ht,et,last⟩ := restore (w:=w) h k e.parked p [] trivial (by simpa [number] using hp)
  refine ⟨_,e.restore h p hp t ht (by simpa [number] using et),?_⟩
  apply (((go.trans find).trans arrive).trans last).mono
  have p1 := Nat.mul_le_mul_right (linear w) (e.bounded h)
  have p2 := Nat.mul_le_mul_right (linear w) hp
  unfold macroTime
  omega

theorem advance (e : Encodes w a m) {q k : Option B.Q} {b : Stream.Mem H}
    (hp : Stream.step B w (q,a) = some (k,b)) :
    ∃ u : Mem H, Encodes w b u ∧ Run B w (.inl q,m) (.inl k,u) (macroTime w) := by
  cases q with
  | none => cases hp
  | some q =>
    change Stream.execute w a (B.code q) = some (k,b) at hp
    cases hc : B.code q with
    | stop => simp [hc,Stream.execute] at hp
    | next u =>
      simp only [hc,Stream.execute,Option.some.injEq,Prod.mk.injEq] at hp
      obtain ⟨rfl,rfl⟩ := hp
      refine ⟨m,e,Path.mono (T:=1) ?_ (by unfold macroTime; omega)⟩
      apply Path.one (e.safe _)
      change act w m (instr B (.inl (some q))) = _
      simp [instr,hc,act]; rfl
    | emit d u =>
      simp only [hc,Stream.execute,Option.some.injEq,Prod.mk.injEq] at hp
      obtain ⟨rfl,rfl⟩ := hp
      refine ⟨{m with out:=m.out++[d]},
         ⟨e.beginPos,by simp [Stream.mark,e.output],e.bounded,e.tracks⟩,
         Path.mono (T:=1) ?_ (by unfold macroTime; omega)⟩
      apply Path.one (e.safe _)
      change act w m (instr B (.inl (some q))) = _
      simp [instr,hc,act]; rfl
    | move h d u =>
      simp only [hc,Stream.execute,Option.some.injEq,Prod.mk.injEq] at hp
      obtain ⟨rfl,rfl⟩ := hp
      apply serve e q h
      · have := e.bounded h
        split <;> omega
      · simp [instr,hc]
      · change act w _ (instr B (call .arrive h (some q)))=_
        simp [call,instr,hc,act,loc,slot]; rfl
    | read h l f t z =>
      simp only [hc,Stream.execute,Option.some.injEq,Prod.mk.injEq] at hp
      obtain ⟨rfl,rfl⟩ := hp
      have ep := serve e q h
        (match Stream.sym w (a.heads h) with
         | .left => l | .digit false => f | .digit true => t | .right => z)
        (a.heads h) (e.bounded h) (by simp [instr,hc]) (by
          change act w _ (instr B (call .arrive h (some q)))=_
          simp [call,instr,hc,act,loc,slot]; rfl)
      rwa [Stream.replace_same a h rfl] at ep

theorem simulate (e : Encodes w a m) {q k : Option B.Q} {b : Stream.Mem H}
    {t : Nat} (hp : iter (Stream.step B w) (q,a) t = some (k,b)) :
    ∃ u : Mem H, Encodes w b u ∧
      Run B w (.inl q,m) (.inl k,u) (t*macroTime w) := by
  induction t generalizing k b with
  | zero =>
    simp [iter] at hp
    obtain ⟨rfl,rfl⟩ := hp
    rw [Nat.zero_mul]
    exact ⟨m,e,Path.id _ _ _⟩
  | succ i ih =>
    rw [iter] at hp
    cases he : iter (Stream.step B w) (q,a) i with
    | none => rw [he] at hp; contradiction
    | some s =>
      obtain ⟨p,c⟩ := s
      rw [he,Option.bind_some] at hp
      obtain ⟨v,ev,hv⟩ := ih he
      obtain ⟨u,eu,hu⟩ := advance ev hp
      rw [Nat.succ_mul]
      exact ⟨u,eu,hv.trans hu⟩

end FixedOctal.OneHead
