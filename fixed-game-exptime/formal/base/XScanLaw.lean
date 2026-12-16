import XReadOnly

set_option autoImplicit false
namespace FixedOctal.Stream
open StopOctal Steps Listed
open FixedOctal Bits

variable {H : Nat} {E F T : Block H} {w : Word} {p : Nat}

@[simp] theorem replaced_here (m : Mem H) (h : Fin H) (p : Nat) :
    (replace m h p).heads h=p := by simp [replace,put]

@[simp] theorem replaced_other (m : Mem H) (h k : Fin H) (p : Nat) (he : k≠h) :
    (replace m h p).heads k=m.heads k := by simp [replace,put,he]

@[simp] theorem replaced_twice (m : Mem H) (h : Fin H) (p q : Nat) :
    replace (replace m h p) h q=replace m h q := by
  unfold replace
  congr 1
  funext k
  by_cases e : k=h <;> simp [put,e]

theorem replace_same (m : Mem H) (h : Fin H) (e : m.heads h=p) :
    replace m h p=m := by
  subst p
  cases m
  simp [replace,put_same]

@[simp] theorem commute_mark (m : Mem H) (x : Word) (h : Fin H) (p : Nat) :
    mark (replace m h p) x=replace (mark m x) h p := rfl

@[simp] theorem mark_twice (m : Mem H) (x y : Word) :
    mark (mark m x) y=mark m (x++y) := by
  cases m
  simp [mark,List.append_assoc]

theorem rewind_done (h : Fin H) (E F T : Block H) (w : Word) (m : Mem H) (p : Nat) :
    Reach (step (sweep h E F T) w) (some (.inl .rewind),replace m h p)
      (none,replace m h 0) := by
  induction p with
  | zero =>
    apply Jump.reach
    apply Jump.one
    simp [step,sweep,execute,sym]
  | succ p ih =>
    apply Reach.trans _ ih
    apply Jump.reach
    apply Reach.jump (y:=(some (.inl .leftward),replace m h (p+1)))
    · apply Jump.reach
      apply Jump.one
      simp only [step,sweep,execute,replaced_here]
      have hn : p+1≠0 := by omega
      cases hb : w[p]? with
      | none => simp [sym,hb]
      | some b => cases b <;> simp [sym,hb]
    · apply Jump.one
      change some (some (Sum.inl Phase.rewind : Loc E F T),
        replace (replace m h (p+1)) h ((replace m h (p+1)).heads h-1))=_
      simp <;> rfl

theorem sym_next (w : Word) (p : Nat) :
    sym w (p+1)=((w.drop p).head?.map Char.digit).getD .right := by
  rw [List.head?_eq_getElem?,List.getElem?_drop]
  simp only [Nat.add_zero,sym,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  cases w[p]? <;> rfl

def datum (zero one : Word) (b : Bool) : Word := if b then one else zero

def Ready (first : Nat) {H : Nat} (m : Mem H) : Prop :=
  ∀ h : Fin H, first≤h.val → m.heads h=0

def Prints (first : Nat) {H : Nat} (B : Block H) (f : Word → Word) :=
  ∀ w m, Ready first m → Does B w m (mark m (f w))

theorem ready_mark (first : Nat) (m : Mem H) (x : Word) (h : Ready first m) :
    Ready first (mark m x) := h

theorem ready_replace {h : Fin H} {m : Mem H} {p : Nat}
    (e : Ready (h.val+1) m) : Ready (h.val+1) (replace m h p) := by
  intro i hi
  have hn : i≠h := by rintro rfl;omega
  rw [replaced_other _ _ _ _ hn]
  exact e i hi

theorem sweep_cont (h : Fin H) {E F T : Block H}
    {ep fp tp : Word → Word}
    (he : Prints (h.val+1) E ep) (hf : Prints (h.val+1) F fp) (ht : Prints (h.val+1) T tp)
    (w : Word) (m : Mem H) (hm : Ready (h.val+1) m) (p : Nat) (hp : p≤w.length) :
    Reach (step (sweep h E F T) w) (some (.inl .visit),replace m h (p+1))
      (none,replace (mark m ((w.drop p).flatMap (datum (fp w) (tp w))++ep w)) h 0) := by
  generalize hk : w.length-p=k
  induction k using Nat.strongRecOn generalizing m p with
  | ind k ih =>
    by_cases eq : p=w.length
    · subst p
      have go : (step (sweep h E F T) w) (some (.inl .visit),replace m h (w.length+1)) =
          some (some (.inr (.inl E.start)),replace m h (w.length+1)) := by
        simp [step,sweep,execute,sym_next]
      have done := embed (he w (replace m h (w.length+1)) (ready_replace hm))
        (sweep h E F T) (fun z => .inr (.inl z)) (some (.inl .rewind)) (fun _ => rfl)
      have r := rewind_done h E F T w (mark m (ep w)) (w.length+1)
      simpa using ((Jump.one go).reach.trans done).trans r
    · have hlt : p<w.length := by omega
      let b := w[p]
      have hb : w.drop p = b::w.drop (p+1) := List.drop_eq_getElem_cons hlt
      have hr : w.length-(p+1)<k := by omega
      have go := ih (w.length-(p+1)) hr
          (mark m (datum (fp w) (tp w) b))
          (ready_mark _ _ _ hm) (p+1) (by omega) rfl
      rw [hb,List.flatMap_cons,List.append_assoc,←mark_twice]
      have resume : (step (sweep h E F T) w)
          (some (.inl .more),replace (mark m (datum (fp w) (tp w) b)) h (p+1)) =
          some (some (.inl .visit),replace (mark m (datum (fp w) (tp w) b)) h (p+1+1)) := by
        simp [step,sweep,execute,Nat.min_eq_left (by omega : p+1+1≤w.length+1)]
      apply Reach.trans _ ((Jump.one resume).reach.trans go)
      cases bit : b with
      | false =>
        have e : (step (sweep h E F T) w) (some (.inl .visit),replace m h (p+1)) =
            some (some (.inr (.inr (.inl F.start))),replace m h (p+1)) := by
          simp [step,sweep,execute,sym_next,hb,bit]
        have done := embed (hf w (replace m h (p+1)) (ready_replace hm))
          (sweep h E F T) (fun z => .inr (.inr (.inl z))) (some (.inl .more)) (fun _ => rfl)
        simpa [datum,bit] using (Jump.one e).reach.trans done
      | true =>
        have e : (step (sweep h E F T) w) (some (.inl .visit),replace m h (p+1)) =
            some (some (.inr (.inr (.inr T.start))),replace m h (p+1)) := by
          simp [step,sweep,execute,sym_next,hb,bit]
        have done := embed (ht w (replace m h (p+1)) (ready_replace hm))
          (sweep h E F T) (fun z => .inr (.inr (.inr z))) (some (.inl .more)) (fun _ => rfl)
        simpa [datum,bit] using (Jump.one e).reach.trans done

theorem sweep_print (h : Fin H) {E F T : Block H} {ep fp tp : Word → Word}
    (he : Prints (h.val+1) E ep) (hf : Prints (h.val+1) F fp) (ht : Prints (h.val+1) T tp) :
    Prints h.val (sweep h E F T) (fun w => w.flatMap (datum (fp w) (tp w))++ep w) := by
  intro w m hm
  have mh : m.heads h=0 := hm h (Nat.le_refl _)
  have go : (step (sweep h E F T) w) (start (sweep h E F T) m) =
      some (some (.inl .visit),replace m h 1) := by
    have e : 1≤w.length+1 := by omega
    simp [step,start,sweep,execute,Nat.min_eq_left e,mh]
  have res := sweep_cont h he hf ht w m (fun k hk => hm k (by omega)) 0 (by omega)
  have done := (Jump.one go).reach.trans res
  simpa [Does,finish,replace_same _ _ (show (mark m _).heads h=0 from mh)] using done

theorem literal_print (first H : Nat) (x : Word) :
    Prints first (literal H x) (fun _ => x) := fun w m _ => literal_done H x w m

theorem seq_print {B C : Block H} {f g : Word → Word} {i : Nat}
    (hf : Prints i B f) (hg : Prints i C g) :
    Prints i (seq B C) (fun w => f w++g w) := fun w m h => by
  simpa using seq_done (hf w m h) (hg w (mark m _) h)

theorem seq_print_list (i : Nat) {f : Word → Word} :
    ∀ x : List (Block H), (∀ B ∈ x, Prints i B f) →
      Prints i (x.foldr seq (skip H)) (fun w => (List.replicate x.length (f w)).flatten) := by
  intro x
  induction x with
  | nil =>
    intro h
    exact literal_print i H []
  | cons B x ih =>
    intro h
    simp only [List.foldr_cons,List.length_cons,List.replicate_succ,List.flatten_cons]
    exact seq_print (h B (List.mem_cons_self ..)) (ih (fun C hC => h C (List.mem_cons_of_mem _ hC)))

end FixedOctal.Stream

