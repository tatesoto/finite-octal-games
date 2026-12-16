import XDFAPrefix

namespace FixedOctal.FiniteRead
open Bits

abbrev ChunkState (D : DFA) (k : Nat) := Option (D.q × {v : Word // v.length<k})

def chunkStep (D : DFA) (h : Bool→Word) (k : Nat) (p : 0<k) :
    ChunkState D k → Bool → ChunkState D k
  | none,_ => none
  | some (q,u),b =>
    let v := u.val++[b]
    if a : v.length<k then some (q,⟨v,a⟩)
    else if v=h false then some (D.step q false,⟨[],p⟩)
    else if v=h true then some (D.step q true,⟨[],p⟩)
    else none

abbrev chunkDFA (D : DFA) (h : Bool→Word) (k : Nat) (p : 0<k) : DFA where
  toCarrier := option (product D.toCarrier (small k))
  start := some (D.start,⟨[],p⟩)
  step := chunkStep D h k p
  yes q := match q with | some (q,u) => D.yes q ∧ u.val=[] | _ => False

theorem chunk_short (D : DFA) (h : Bool→Word) {k : Nat} (p : 0<k)
    (q : D.q) {u v : Word} (b : (u++v).length<k) (a : u.length<k) :
    walk (chunkDFA D h k p) (some (q,⟨u,a⟩)) v=some (q,⟨u++v,b⟩) := by
  induction v using snocInduction with
  | nil => simp [walk]
  | append_singleton v e ih =>
    have t : (u++v).length<k := by simp [List.length_append] at b ⊢;omega
    rw [walk_append,ih t]
    change chunkStep D h k p (some (q,⟨u++v,t⟩)) e=_
    have t' : ((u++v)++[e]).length<k := by simpa [List.append_assoc] using b
    rw [chunkStep,dite_eq_left t']
    simp [List.append_assoc]

theorem chunk_block {D : DFA} {h : Bool→Word} {k : Nat} (p : 0<k)
    (hl : ∀ b,(h b).length=k) (hd : h false≠h true) (q : D.q) (b : Bool) :
    walk (chunkDFA D h k p) (some (q,⟨[],p⟩)) (h b)=some (D.step q b,⟨[],p⟩) := by
  rw [show h b=(h b).take (k-1)++[(h b)[k-1]'(by rw [hl];omega)] by
    rw [←List.take_succ_eq_append_getElem (by rw [hl];omega),List.take_of_length_le (by rw [hl];omega)]]
  rw [walk_append,chunk_short D h p q (by simp [hl];omega)]
  change chunkStep D h k p (some (q,⟨[]++(h b).take (k-1),_⟩)) ((h b)[k-1]'(by rw [hl];omega))=_
  have z : ([]++(h b).take (k-1))++[(h b)[k-1]'(by rw [hl];omega)]=h b := by
    rw [List.nil_append,←List.take_succ_eq_append_getElem (by rw [hl];omega),List.take_of_length_le (by rw [hl];omega)]
  simp only [chunkStep,z,hl,dite_eq_right (Nat.lt_irrefl k)]
  cases b <;> simp [Ne.symm hd]

theorem chunk_encoded {D : DFA} {h : Bool→Word} {k : Nat} (p : 0<k)
    (hl : ∀ b,(h b).length=k) (hd : h false≠h true) (q : D.q) (x : Word) :
    walk (chunkDFA D h k p) (some (q,⟨[],p⟩)) (x.flatMap h)=some (walk D q x,⟨[],p⟩) := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => rw [List.flatMap_cons,walk_append,chunk_block p hl hd,ih];rfl

theorem chunk_parse {D : DFA} {h : Bool→Word} {k : Nat} (p : 0<k)
    (w : Word) {q : D.q} {buf : {v : Word // v.length<k}}
    (e : walk (chunkDFA D h k p) (some (D.start,⟨[],p⟩)) w=some (q,buf)) :
    ∃ x,w=x.flatMap h++buf.val ∧ q=walk D D.start x := by
  induction w using snocInduction generalizing q buf with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e).symm
    exact ⟨[],rfl,rfl⟩
  | append_singleton w b ih =>
    rw [walk_append] at e
    cases f : walk (chunkDFA D h k p) (some (D.start,⟨[],p⟩)) w with
    | none => rw [f] at e;contradiction
    | some ab =>
      obtain ⟨a,t⟩ := ab
      rw [f] at e
      obtain ⟨x,hx,rfl⟩ := ih f
      change chunkStep D h k p (some (walk D D.start x,t)) b=some (q,buf) at e
      simp only [chunkStep] at e
      split at e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e).symm
        exact ⟨x,by rw [hx,List.append_assoc],rfl⟩
      · split at e
        · rename_i q₀
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e).symm
          exact ⟨x++[false],by simp [hx,List.append_assoc,q₀],
            by rw [walk_append];rfl⟩
        · split at e
          · rename_i q₀
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e).symm
            exact ⟨x++[true],by simp [hx,List.append_assoc,q₀],
              by rw [walk_append];rfl⟩
          · contradiction

theorem uniform_image {L : Word→Prop} (r : Regular L) {h : Bool→Word} {k : Nat}
    (p : 0<k) (hl : ∀ b,(h b).length=k) (hd : h false≠h true) :
    Regular (fun w => ∃ x,L x ∧ w=x.flatMap h) := by
  obtain ⟨D,he⟩ := r
  refine ⟨chunkDFA D h k p,fun y => ?_⟩
  constructor
  · intro a
    change (chunkDFA D h k p).yes (walk (chunkDFA D h k p) (some (D.start,⟨[],p⟩)) y) at a
    cases g : walk (chunkDFA D h k p) (some (D.start,⟨[],p⟩)) y with
    | none => rw [g] at a;contradiction
    | some z =>
      obtain ⟨q,buf⟩ := z
      rw [g] at a
      obtain ⟨x,e,b⟩ := chunk_parse p y g
      change D.yes q ∧ buf.val=[] at a
      exact ⟨x,(he x).mp (by rw [accepts,←b];exact a.1),by simpa [a.2] using e⟩
  · rintro ⟨x,h,rfl⟩
    change (chunkDFA D _ k p).yes (walk (chunkDFA D _ k p) (some (D.start,⟨[],p⟩)) _)
    rw [chunk_encoded p hl hd]
    exact ⟨(he x).mpr h,rfl⟩

end FixedOctal.FiniteRead
