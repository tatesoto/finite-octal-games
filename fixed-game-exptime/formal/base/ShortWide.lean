import ShortParseTime

set_option autoImplicit false

/-! A stride-aware parser. The extra two finite states make a unary
copy of the measured width before restoring the data in stream order.
Nothing in the control table depends on the stride or on the simulated
machine. -/
namespace FixedOctal.Parse
open StopOctal Listed Bits Timed Block

variable {R : Type}

def packet (c : Nat) (x : Word) : Word := count (c-2) ++ false::x

private def left : Stack.Command Q R → Stack.Command (Q ⊕ Bool) R
  | .halt => .halt
  | .goto q => .goto (.inl q)
  | .push i b q => .push i b (.inl q)
  | .pop i z a b => .pop i (.inl z) (.inl a) (.inl b)

def wide (r : Registers R) : Code (Q ⊕ Bool) R where
  start := .inl .boot
  code
    | .inl q => if q=.clear then some (.pop r.mirror (.inr false) (.inr true) (.inr true))
      else ((parser r).code q).map left
    | .inr b => some (.push r.width b (.inl (if b then .clear else .finish)))
  read
    | .inl q,b => .inl ((parser r).read q b)
    | .inr _,_ => .inl .done

theorem wide_halted (r : Registers R) : (wide r).code (.inl .done)=some .halt := rfl

variable [DecidableEq R] (r : Registers R) (f : Nat → Bool)

private def emb (s : State Q R) : State (Q ⊕ Bool) R := (.inl s.1,s.2)

private def early : Q → Bool
  | .clear | .finish | .write _ | .done => false
  | _ => true

private theorem prev {x y : State Q R} (h : step (parser r) f x = some y) (e : early y.1=true) :
    early x.1=true := by
  rcases x with ⟨q,p,m⟩
  cases q <;> try rfl
  all_goals simp only [step,parser,Stack.act,Option.map_some,Option.map_none] at h
  all_goals try split at h
  all_goals simp only [Option.map_some,Option.some.injEq,reduceCtorEq] at h
  all_goals subst y; try split at e
  all_goals cases e

private theorem compat {x y : State Q R} (h : step (parser r) f x=some y)
    (e : early x.1=true) : step (wide r) f (emb x)=some (emb y) := by
  have n : x.1≠.clear := by intro a;rw [a] at e;cases e
  simp only [step,emb,wide,n,↓reduceIte]
  unfold step at h
  cases u : (parser r).code x.1 with
  | none => rw [u] at h;cases h;rfl
  | some cmd =>
    rw [u] at h
    cases cmd
    case halt => cases h
    case goto => cases h;rfl
    case push => cases h;rfl
    case pop i z a b =>
      simp only [left,Stack.act,Option.map_some] at h ⊢
      cases v : x.2.2 i with
      | nil => rw [v] at h;cases h;rfl
      | cons bit xs => rw [v] at h;cases bit <;> cases h <;> rfl

private theorem lift {x y : State Q R} {t : Nat} (h : Go r f x y t) (e : early y.1=true) :
    Within (step (wide r) f) (emb x) (emb y) t := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n,hn,?_⟩
  clear hn
  induction n generalizing y with
  | zero => cases h;rfl
  | succ n ih =>
    rw [Steps.iter] at h ⊢
    cases u : Steps.iter (step (parser r) f) x n with
    | none => simp [u] at h
    | some z =>
      rw [u,Option.bind_some] at h
      have d := prev r f h e
      rw [ih d u,Option.bind_some]
      exact compat r f h d

private theorem transfer_end (p w m : Nat) (t : Word) :
    Within (step (wide r) f) (emb (atQ r .clear p w m t))
      (.inl .finish,p,mem r (false::count (w+m)) [] t) (2*m+2) := by
  induction m generalizing w with
  | zero =>
    refine ⟨2,Nat.le_refl _,?_⟩
    simp [Steps.iter,step,wide,Stack.act,emb,atQ]
  | succ m ih =>
    have a : Within (step (wide r) f) (emb (atQ r .clear p w (m+1) t))
        (emb (atQ r .clear p (w+1) m t)) 2 := by
      refine ⟨2,Nat.le_refl _,?_⟩
      simp [Steps.iter,step,wide,Stack.act,emb,atQ]
    have h := a.trans (ih (w+1))
    rw [show w+1+m=w+(m+1) by omega] at h
    exact h.mono (by omega)

private theorem copy_end (p : Nat) (w d : Word) :
    Within (step (wide r) f) (.inl .finish,p,mem r w [] d)
      (.inl .done,p,mem r (d.reverse++w) [] []) (2*d.length+1) := by
  induction d generalizing w with
  | nil =>
    apply Within.one
    simp [step,wide,parser,left,Stack.act]
  | cons b d ih =>
    have a : Within (step (wide r) f) (.inl .finish,p,mem r w [] (b::d))
        (.inl .finish,p,mem r (b::w) [] d) 2 := by
      refine ⟨2,Nat.le_refl _,?_⟩
      cases b <;> simp [Steps.iter,step,wide,parser,left,Stack.act]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.trans (ih (b::w))).mono (by omega)

private theorem wide_close (p w : Nat) (t : Word) (h : f (p+1+w)=false) :
    Within (step (wide r) f) (emb (atQ r (.first true) p w 0 t))
      (.inl .done,p+(w+2),Stack.load r.width (packet (w+2) t)) (5*w+6+2*t.length) := by
  let v := save true (f p)
  have a : Within (step (wide r) f) (emb (atQ r (.last v) (p+1+w) 0 w t))
      (emb (atQ r .clear (p+1+w+1) 0 w t)) 1 := by
    apply Within.one
    simp [step,wide,emb,parser,atQ,h]
  have u := ((lift r f (mark r f true p w t) rfl).trans a).trans (transfer_end r f _ 0 w t)
  have b := copy_end r f (p+1+w+1) (false::count (0+w)) t
  rw [show t.reverse++false::count (0+w)=(packet (w+2) t).reverse by simp [packet,count],mem_loaded] at b
  rw [show p+(w+2)=p+1+w+1 by omega]
  exact (u.trans b).mono (by omega)

theorem wide_ok {c : Nat} (hc : 3≤c) (x : Word) :
    Within (step (wide r) (tape c x).testBit) ((wide r).start,0,fun _ => [])
      (.inl .done,c*(x.length+3),Stack.load r.width (packet c x)) (10*(c*(x.length+3)+1)) := by
  have g := (start r hc x).trans (words r hc x x.length (Nat.le_refl _))
  rw [List.take_of_length_le (by rw [List.length_reverse];exact Nat.le_refl _),
    List.reverse_reverse] at g
  have t := wide_close r (tape c x).testBit ((x.length+2)*c) (c-2) x
    (Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl _ ((marker hc x _).mp h)))
  rw [show (x.length+2)*c+(c-2+2)=c*(x.length+3) by
    rw [Nat.mul_comm c (x.length+3),Nat.succ_mul (x.length+2) c];omega,
    Nat.sub_add_cancel (by omega : 2≤c)] at t
  apply ((lift r _ g rfl).trans t).mono
  rw [Nat.mul_comm c (x.length+3),Nat.add_mul]
  have s := Nat.mul_le_mul_left x.length hc
  omega

#print axioms wide_ok
end FixedOctal.Parse

