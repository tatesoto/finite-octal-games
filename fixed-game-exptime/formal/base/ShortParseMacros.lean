import ShortParse
import ShortValid

set_option autoImplicit false
namespace FixedOctal.Parse
open StopOctal Listed Bits Timed

variable {R : Type} [DecidableEq R] (r : Registers R) (f : Nat → Bool)

def mem (w m d : Word) : Stack.Store R :=
  fun x => if x=r.width then w else if x=r.mirror then m else if x=r.temp then d else []

@[simp] theorem w_get (w m d : Word) : mem r w m d r.width=w := by simp [mem]
@[simp] theorem m_get (w m d : Word) : mem r w m d r.mirror=m := by simp [mem,Ne.symm r.wm]
@[simp] theorem d_get (w m d : Word) : mem r w m d r.temp=d := by
  simp [mem,Ne.symm r.wt,Ne.symm r.mt]

@[simp] theorem w_put (w m d x : Word) : put (mem r w m d) r.width x=mem r x m d := by
  funext i
  by_cases e : i=r.width <;> simp [put,e,mem]

@[simp] theorem m_put (w m d x : Word) : put (mem r w m d) r.mirror x=mem r w x d := by
  funext i
  by_cases e : i=r.mirror <;> simp [put,e,mem,Ne.symm r.wm]

@[simp] theorem d_put (w m d x : Word) : put (mem r w m d) r.temp x=mem r w m x := by
  funext i
  by_cases e : i=r.temp <;> simp [put,e,mem,Ne.symm r.wt,Ne.symm r.mt]

theorem mem_blank : mem r [] [] [] = fun _ => [] := by
  funext i
  simp [mem]

theorem mem_loaded (x : Word) : mem r x.reverse [] []=Stack.load r.width x := by
  funext i
  simp [mem,Stack.load,put]

def count (n : Nat) : Word := List.replicate n true

@[simp] theorem count_succ (n : Nat) : count (n+1)=true::count n := List.replicate_succ

@[simp] theorem count_nil : count 0=[] := rfl

abbrev Go := Within (step (parser r) f)

def atQ (q : Q) (p w m : Nat) (t : Word) : State Q R :=
  (q,p,mem r (count w) (count m) t)

theorem scan_one (v : Option Bool) (p w m : Nat) (t : Word) :
    Go r f (atQ r (.scan v) p (w+1) m t) (atQ r (.scan v) (p+1) w (m+1) t) 3 := by
  refine ⟨3,Nat.le_refl _,?_⟩
  simp [Steps.iter,step,parser,Stack.act,atQ]

theorem scan_full (v : Option Bool) (w p m : Nat) (t : Word) :
    Go r f (atQ r (.scan v) p w m t) (atQ r (.last v) (p+w) 0 (m+w) t) (3*w+1) := by
  induction w generalizing p m with
  | zero =>
    apply Within.one
    simp [step,parser,Stack.act,atQ]
  | succ w ih =>
    have u := (scan_one r f v p w m t).trans (ih (p+1) (m+1))
    rw [show p+1+w=p+(w+1) by omega,show m+1+w=m+(w+1) by omega] at u
    exact u.mono (by omega)

theorem restore_one (v : Option Bool) (p w m : Nat) (t : Word) :
    Go r f (atQ r (.restore v) p w (m+1) t) (atQ r (.restore v) p (w+1) m t) 2 := by
  refine ⟨2,Nat.le_refl _,?_⟩
  simp [Steps.iter,step,parser,Stack.act,atQ]

theorem restore_full (v : Option Bool) (p w m : Nat) (t : Word) :
    Go r f (atQ r (.restore v) p w m t) (atQ r (.emit v) p (w+m) 0 t) (2*m+1) := by
  induction m generalizing w with
  | zero =>
    apply Within.one
    simp [step,parser,Stack.act,atQ]
  | succ m ih =>
    have u := (restore_one r f v p w m t).trans (ih (w+1))
    rw [show w+1+m=w+(m+1) by omega] at u
    exact u.mono (by omega)

theorem clear_full (p m : Nat) (t : Word) :
    Go r f (atQ r .clear p 0 m t) (atQ r .finish p 0 0 t) (m+1) := by
  induction m with
  | zero =>
    apply Within.one
    simp [step,parser,Stack.act,atQ]
  | succ m ih =>
    have a : Go r f (atQ r .clear p 0 (m+1) t) (atQ r .clear p 0 m t) 1 := by
      apply Within.one
      simp [step,parser,Stack.act,atQ]
    exact (a.trans ih).mono (by omega)

theorem finish_full (p : Nat) (w d : Word) :
    Go r f (.finish,p,mem r w [] d) (.done,p,mem r (d.reverse++w) [] []) (2*d.length+1) := by
  induction d generalizing w with
  | nil =>
    apply Within.one
    simp [step,parser,Stack.act]
  | cons b d ih =>
    have a : Go r f (.finish,p,mem r w [] (b::d)) (.finish,p,mem r (b::w) [] d) 2 := by
      refine ⟨2,Nat.le_refl _,?_⟩
      cases b <;> simp [Steps.iter,step,parser,Stack.act]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.trans (ih (b::w))).mono (by omega)

theorem measure (p w n : Nat) (zeros : ∀ j,j<n → f (p+j)=false)
    (endBit : f (p+n)=true) :
    Go r f (atQ r .measure p w 0 []) (atQ r (.first false) (p+n+1) (w+n) 0 []) (2*n+1) := by
  induction n generalizing p w with
  | zero =>
    apply Within.one
    simp only [Nat.add_zero] at endBit
    simp [step,parser,atQ,endBit]
  | succ n ih =>
    have a : Go r f (atQ r .measure p w 0 []) (atQ r .measure (p+1) (w+1) 0 []) 2 := by
      have b := zeros 0 (by omega)
      rw [Nat.add_zero] at b
      refine ⟨2,Nat.le_refl _,?_⟩
      simp [Steps.iter,step,parser,Stack.act,atQ,b]
    have u := ih (p+1) (w+1) (fun j h => by
      rw [show p+1+j=p+(j+1) by omega]
      exact zeros _ (by omega)) (by rw [show p+1+n=p+(n+1) by omega];exact endBit)
    rw [show p+1+n=p+(n+1) by omega,show w+1+n=w+(n+1) by omega] at u
    exact (a.trans u).mono (by omega)

def save (keep : Bool) (b : Bool) : Option Bool := if keep then some b else none

def extend (keep : Bool) (b : Bool) (t : Word) := if keep then b::t else t

theorem mark (keep : Bool) (p w : Nat) (t : Word) :
    Go r f (atQ r (.first keep) p w 0 t)
      (atQ r (.last (save keep (f p))) (p+1+w) 0 w t) (3*w+2) := by
  have g : Go r f (atQ r (.first keep) p w 0 t)
      (atQ r (.scan (save keep (f p))) (p+1) w 0 t) 1 := Within.one rfl
  have u := g.trans (scan_full r f _ w _ 0 t)
  rw [Nat.zero_add] at u
  exact u.mono (by omega)

theorem collect (keep : Bool) (p w : Nat) (t : Word) (h : f (p+1+w)=true) :
    Go r f (atQ r (.first keep) p w 0 t)
      (atQ r (.first true) (p+(w+2)) w 0 (extend keep (f p) t)) (5*w+5) := by
  let v := save keep (f p)
  have a : Go r f (atQ r (.last v) (p+1+w) 0 w t)
      (atQ r (.restore v) (p+1+w+1) 0 w t) 1 := by
    apply Within.one
    simp [step,parser,atQ,h]
  have b : Go r f (atQ r (.emit v) (p+1+w+1) w 0 t)
      (atQ r (.first true) (p+1+w+1) w 0 (extend keep (f p) t)) 1 := by
    apply Within.one
    cases keep <;> simp [step,parser,Stack.act,atQ,extend,v,save]
  have u := ((mark r f keep p w t).trans a).trans (restore_full r f v _ 0 w t)
  rw [Nat.zero_add] at u
  rw [show p+(w+2)=p+1+w+1 by omega]
  exact (u.trans b).mono (by omega)

theorem close (p w : Nat) (t : Word) (h : f (p+1+w)=false) :
    Go r f (atQ r (.first true) p w 0 t)
      (.done,p+(w+2),Stack.load r.width t) (4*w+5+2*t.length) := by
  let v := save true (f p)
  have a : Go r f (atQ r (.last v) (p+1+w) 0 w t)
      (atQ r .clear (p+1+w+1) 0 w t) 1 := by
    apply Within.one
    simp [step,parser,atQ,h]
  have u := ((mark r f true p w t).trans a).trans (clear_full r f _ w t)
  have b := finish_full r f (p+1+w+1) [] t
  rw [List.append_nil,mem_loaded] at b
  rw [show p+(w+2)=p+1+w+1 by omega]
  exact (u.trans b).mono (by omega)

section Bound
variable {Q₁ : Type} {M : Code Q₁ R} {bits : Nat → Bool}
variable {x y : State Q₁ R}

theorem growth (h : step M bits x=some y) (j : R) :
    y.2.1≤x.2.1+1 ∧ (y.2.2 j).length≤(x.2.2 j).length+1 := by
  unfold step at h
  cases e : M.code x.1 with
  | none =>
    rw [e] at h
    cases h
    simp
  | some cmd =>
    rw [e] at h
    cases e' : Stack.act x.2.2 cmd with
    | none => simp [e'] at h
    | some t =>
      simp only [e',Option.map_some,Option.some.injEq] at h
      subst y
      have z : Stack.step (⟨x.1,fun _ => cmd,j⟩ : Stack.Program Q₁ R) (x.1,x.2.2)=some t := e'
      exact ⟨Nat.le_succ _,Timed.grows _ z j⟩

theorem iter_growth {n : Nat} (h : Steps.iter (step M bits) x n=some y) (j : R) :
    y.2.1≤x.2.1+n ∧ (y.2.2 j).length≤(x.2.2 j).length+n := by
  induction n generalizing y with
  | zero => cases h;simp
  | succ n ih =>
    rw [Steps.iter] at h
    cases e : Steps.iter (step M bits) x n with
    | none => simp [e] at h
    | some z =>
      rw [e,Option.bind_some] at h
      have p := ih e
      have q := growth h j
      omega

end Bound

end FixedOctal.Parse

