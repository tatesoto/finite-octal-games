import XCodecCanonical

set_option autoImplicit false
namespace FixedOctal.Decode
open StopOctal Effective Tape Partial Binary
open FixedOctal Bits Cost

def rotateWalk (q a : Nat) (w : Bool×Word) := (w.1 && aValid q a w.2,aTail w.2)

theorem iter_rotate (q a : Nat) (z : Bool×Word) (n : Nat) :
    Effective.recur (rotateWalk q a z) (fun _ => rotateWalk q a) n =
    Effective.recur z (fun _ => rotateWalk q a) (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Effective.recur,Effective.recur,ih]

theorem walk_bool (q a n : Nat) (w : Word) (b : Bool) :
    Effective.recur (b,w) (fun _ => rotateWalk q a) n =
    (b && (walk q a n w).1,(walk q a n w).2) := by
  induction n with
  | zero => simp [Effective.recur,walk]
  | succ i ih =>
    change rotateWalk q a (Effective.recur (b,w) (fun _ => rotateWalk q a) i) =
      (b && (rotateWalk q a (walk q a i w)).1,(rotateWalk q a (walk q a i w)).2)
    rw [ih]
    simp [rotateWalk,Bool.and_assoc]

theorem walk_step (q a n : Nat) (w : Word) :
    walk q a (n+1) w =
      (aValid q a w && (walk q a n (aTail w)).1,(walk q a n (aTail w)).2) := by
  change Effective.recur (true,w) (fun _ => rotateWalk q a) (n+1)=_
  rw [←iter_rotate]
  change Effective.recur (aValid q a w,aTail w) (fun _ => rotateWalk q a) n=_
  exact walk_bool q a n (aTail w) (aValid q a w)

theorem encode_unary (w : Word) (h : presentU w=true) :
    w=unary.encode (onesPrefix w)++tailU w := by
  induction w with
  | nil => cases h
  | cons b w ih =>
    cases b with
    | false => rfl
    | true =>
      have ho : presentU w=true := by
        have e : 1+onesPrefix w<w.length+1 ↔ onesPrefix w<w.length := by omega
        simpa only [presentU,onesPrefix,List.length_cons,e] using h
      have te : tailU (true::w)=tailU w := by
        unfold tailU
        simp only [onesPrefix]
        rw [show 1+onesPrefix w+1=onesPrefix w+1+1 by omega,List.drop_succ_cons]
      rw [te]
      change true::w=(List.replicate (1+onesPrefix w) true++[false])++tailU w
      rw [Nat.one_add,List.replicate_succ,List.cons_append,List.cons_append]
      exact congrArg (true :: ·) (ih ho)

theorem encode_instruction (q a : Nat) (w : Word) (h : aValid q a w=true) :
    ∃ d, w=(oc q a).encode d++aTail w := by
  cases w with
  | nil => cases h
  | cons b w =>
    cases b with
    | false => exact ⟨none,rfl⟩
    | true =>
      change (presentU w && decide (onesPrefix w<q) &&
        presentU (tailU w) && decide (onesPrefix (tailU w)<a) &&
        (if (tailU (tailU w)).headD false then decide (0<(tailU (tailU w)).tail.length)
          else decide (0<(tailU (tailU w)).length)))=true at h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
      obtain ⟨d,e⟩ : ∃ d, tailU (tailU w)=Binary.movement.encode d++
        (if (tailU (tailU w)).headD false then (tailU (tailU w)).tail.tail else (tailU (tailU w)).tail) := by
        generalize g : tailU (tailU w)=v at *
        cases v with
        | nil => cases h4
        | cons b t =>
          cases b with
          | false => exact ⟨.left,rfl⟩
          | true =>
            cases t with
            | nil => cases h4
            | cons b t => cases b; exact ⟨.stay,rfl⟩; exact ⟨.right,rfl⟩
      refine ⟨some ⟨⟨onesPrefix w,h1⟩,⟨onesPrefix (tailU w),h3⟩,d⟩,?_⟩
      change true::w=true::((unary.encode (onesPrefix w)++
          unary.encode (onesPrefix (tailU w))++movement.encode d)++
            (if (tailU (tailU w)).headD false then (tailU (tailU w)).tail.tail else (tailU (tailU w)).tail))
      congr 1
      calc
        w = unary.encode (onesPrefix w)++tailU w := encode_unary w h0
        _ = unary.encode (onesPrefix w)++(unary.encode (onesPrefix (tailU w))++tailU (tailU w)) :=
          congrArg (unary.encode (onesPrefix w) ++ ·) (encode_unary (tailU w) h2)
        _ = _ := by
          simpa only [List.append_assoc] using
            (congrArg (fun x => unary.encode (onesPrefix w)++(unary.encode (onesPrefix (tailU w))++x)) e)

theorem encode_walk (q a n : Nat) (w : Word) (h : (walk q a n w).1=true) :
    ∃ ds : List (Option (Action q a)), ds.length=n ∧
      w=ds.flatMap (oc q a).encode++(walk q a n w).2 := by
  induction n generalizing w with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    rw [walk_step] at h ⊢
    simp only [Bool.and_eq_true] at h
    obtain ⟨d,hd⟩ := encode_instruction q a w h.1
    obtain ⟨ds,L,e⟩ := ih (aTail w) h.2
    refine ⟨d::ds,by simp [L],?_⟩
    simp only [List.flatMap_cons,List.append_assoc]
    exact hd.trans (congrArg ((oc q a).encode d ++ ·) e)

theorem typed_chunks {A : Type} (q a : Nat) (xs : List A) (h : xs.length=q*a) :
    ∃ v : Vector (Vector A a) q, v.toList.flatMap (fun row=>row.toList)=xs := by
  induction q generalizing xs with
  | zero =>
    refine ⟨#v[],?_⟩
    have e : xs=[] := List.length_eq_zero_iff.mp (show xs.length=0 by simpa using h)
    subst xs
    rfl
  | succ q ih =>
    have e : xs.length=q*a+a := by simpa only [Nat.succ_mul] using h
    have ha : (xs.take a).length=a := by simp [List.length_take,Nat.min_eq_left (by omega : a≤xs.length)]
    have hd : (xs.drop a).length=q*a := by simp [List.length_drop,e]
    obtain ⟨r,hr⟩ := ih (xs.drop a) hd
    let row : Vector A a := ⟨(xs.take a).toArray,by simpa using ha⟩
    let mat : Vector (Vector A a) (q+1) := ⟨(row::r.toList).toArray,by simp⟩
    refine ⟨mat,?_⟩
    change (row::r.toList).flatMap (fun row=>row.toList)=xs
    rw [List.flatMap_cons,hr]
    exact List.take_append_drop _ _

theorem present_prev {w : Word} (h : presentU (tailU w)=true) : presentU w=true := by
  by_cases e : onesPrefix w<w.length
  · simp [presentU,e]
  · have w0 : tailU w=[] := by
      apply List.drop_of_length_le
      omega
    rw [w0] at h
    cases h

/-- The direct validator accepts exactly the syntactically valid
finite-machine descriptions, not merely a superset of the canonical
descriptions used in reductions. -/
theorem valid_description (w : Word) : good w=true ↔ ∃ P : Binary.Program, Binary.encode P=w := by
  constructor
  · intro h
    simp only [good,okHeader,okTail,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hq,ha⟩,hs,hsv⟩,hblank,hb⟩,hw⟩,⟨⟨⟨⟨hl,hlv⟩,hh⟩,hhv⟩,he⟩⟩
    obtain ⟨xs,L,hxs⟩ := encode_walk (dq w) (da w) _ (dt w) hw
    obtain ⟨v,hv⟩ := typed_chunks _ _ xs L
    let P : Binary.Program := ⟨dq w,da w,⟨⟨ds w,hsv⟩,⟨db w,hb⟩,v⟩,⟨dlow w,hlv⟩,⟨dhigh w,hhv⟩⟩
    refine ⟨P,?_⟩
    rw [enc_flat]
    have hv' : entries P=xs := hv
    rw [hv']
    change _ = w
    symm
    rw [walk_tail] at hxs
    have xt : tailU (tailU (itemsEnd w))=[] := by
      change (tailU (tailU (itemsEnd w))).isEmpty=true at he
      generalize e : tailU (tailU (itemsEnd w))=q at he ⊢
      cases q
      · rfl
      · cases he
    have a0 : w=unary.encode (dq w)++tailU w := encode_unary w hq
    have a1 : tailU w=unary.encode (da w)++tailU (tailU w) := encode_unary _ ha
    have a2 : tailU (tailU w)=unary.encode (ds w)++tailU (tailU (tailU w)) := encode_unary _ hs
    have a3 : tailU (tailU (tailU w))=unary.encode (db w)++dt w := encode_unary _ hblank
    have a4 : itemsEnd w=unary.encode (dlow w)++tailU (itemsEnd w) := encode_unary _ hl
    have a5 : tailU (itemsEnd w)=unary.encode (dhigh w) := by
      have r := encode_unary _ hh
      rw [xt,List.append_nil] at r
      exact r
    change w=unary.encode (dq w)++unary.encode (da w)++unary.encode (ds w)++
      unary.encode (db w)++xs.flatMap (oc (dq w) (da w)).encode++unary.encode (dlow w)++unary.encode (dhigh w)
    calc
      w = unary.encode (dq w)++tailU w := a0
      _ = unary.encode (dq w)++(unary.encode (da w)++tailU (tailU w)) := congrArg (_ ++ ·) a1
      _ = unary.encode (dq w)++(unary.encode (da w)++(unary.encode (ds w)++tailU (tailU (tailU w)))) :=
        congrArg (fun t=>_++(_++t)) a2
      _ = unary.encode (dq w)++(unary.encode (da w)++(unary.encode (ds w)++(unary.encode (db w)++dt w))) :=
        congrArg (fun t=>_++(_++(_++t))) a3
      _ = unary.encode (dq w)++(unary.encode (da w)++(unary.encode (ds w)++(unary.encode (db w)++
          (xs.flatMap (oc (dq w) (da w)).encode++itemsEnd w)))) :=
        congrArg (fun t=>_++(_++(_++(_++t)))) hxs
      _ = _ := by
        have r : itemsEnd w=unary.encode (dlow w)++unary.encode (dhigh w) :=
          a4.trans (congrArg (_ ++ ·) a5)
        simpa only [List.append_assoc] using
          (congrArg (fun t=>unary.encode (dq w)++(unary.encode (da w)++(unary.encode (ds w)++
            (unary.encode (db w)++(xs.flatMap (oc (dq w) (da w)).encode++t))))) r)
  · rintro ⟨P,rfl⟩
    exact good_code P

end FixedOctal.Decode

