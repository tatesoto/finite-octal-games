import XCodecTable

set_option autoImplicit false
namespace FixedOctal.Decode
open StopOctal Tape Partial Binary Effective
open FixedOctal Cost

theorem unary_bits (k : Nat) (t : Bits) :
    onesPrefix (unary.encode k++t)=k ∧ tailU (unary.encode k++t)=t ∧ presentU (unary.encode k++t)=true := by
  have h : onesPrefix (unary.encode k++t)=k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change onesPrefix ((List.replicate (k+1) true++[false])++t)=k+1
      rw [List.replicate_succ]
      simp only [List.cons_append,onesPrefix]
      change 1+onesPrefix (unary.encode k++t)=k+1
      rw [ih,Nat.one_add]
  have e := parsedU (unary.encode k++t)
  have r : Binary.getNat (unary.encode k++t)=some (k,t) := unary.roundtrip k t
  rw [r,h] at e
  have ok : presentU (unary.encode k++t)=true := by
    generalize hr : presentU (unary.encode k++t) = b at *
    cases b with
    | true => rfl
    | false => simp only [Bool.false_eq_true,ite_false] at e; contradiction
  simp only [ok,ite_true] at e
  exact ⟨h,(congrArg Prod.snd (Option.some.inj e)).symm,ok⟩

@[simp] theorem prefix_enc (k : Nat) (w : Bits) :
    onesPrefix (unary.encode k++w)=k := (unary_bits k w).1
@[simp] theorem tail_enc (k : Nat) (w : Bits) :
    tailU (unary.encode k++w)=w := (unary_bits k w).2.1
@[simp] theorem ok_enc (k : Nat) (w : Bits) :
    presentU (unary.encode k++w)=true := (unary_bits k w).2.2

def oc (q a : Nat) := Binary.optional (Binary.instruction q a)

def dirCode : Move → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

theorem act_ok {q a : Nat} (d : Option (Action q a)) (w : Bits) :
    aValid q a ((oc q a).encode d++w)=true := by
  cases d with
  | none => rfl
  | some d =>
    have h₁ := d.state.isLt
    have h₂ := d.write.isLt
    cases e : d.move <;>
      simp [oc,Binary.optional,Binary.instruction,finite,aValid,aNext,aWrite,directionWord,firstArgument,
        secondArgument,List.append_assoc,movement,e,h₁,h₂]

theorem act_rest {q a : Nat} (d : Option (Action q a)) (w : Bits) :
    aTail ((oc q a).encode d++w)=w := by
  cases d with
  | none => rfl
  | some d =>
    cases e : d.move <;>
      simp [oc,Binary.optional,Binary.instruction,finite,aTail,directionWord,firstArgument,
        secondArgument,List.append_assoc,movement,e]

theorem act_stop {q a : Nat} (d : Option (Action q a)) (w : Bits) :
    aStop ((oc q a).encode d++w)=d.isNone := by cases d <;> rfl

theorem act_fields {q a : Nat} (d : Action q a) (w : Bits) :
    let z := (oc q a).encode (some d)++w
    aNext z=d.state.val ∧ aWrite z=d.write.val ∧ aDir z=dirCode d.move := by
  cases e : d.move <;>
    simp [oc,Binary.optional,Binary.instruction,finite,aNext,aWrite,aDir,directionWord,firstArgument,
        secondArgument,List.append_assoc,movement,e,dirCode]

theorem skip_head (n : Nat) (w : Bits) : skip n (aTail w)=skip (n+1) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change aTail (skip n (aTail w))=aTail (skip (n+1) w)
    rw [ih]

theorem skip_list {q a : Nat} (ds : List (Option (Action q a))) (t : Bits) (n : Nat) (h : n≤ds.length) :
    skip n (ds.flatMap (oc q a).encode++t)= (ds.drop n).flatMap (oc q a).encode++t := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      rw [List.flatMap_cons,List.append_assoc,←skip_head,act_rest,List.drop_succ_cons]
      exact ih ds (by simp at h;omega)

theorem walk_rest {q a : Nat} (ds : List (Option (Action q a))) (t : Bits) :
    walk q a ds.length (ds.flatMap (oc q a).encode++t)=(true,t) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons,List.append_assoc,List.length_cons]
    have f (n : Nat) (v : Bool×Bits) :
        Effective.recur ((v.1 && aValid q a v.2,aTail v.2) : Bool×Bits)
          (fun _ x => (x.1 && aValid q a x.2,aTail x.2)) n =
        Effective.recur v (fun _ x => (x.1 && aValid q a x.2,aTail x.2)) (n+1) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Effective.recur,Effective.recur,ih]
    unfold walk at ih ⊢
    rw [←f]
    simp only [act_ok,act_rest,Bool.and_true,ih]

def entries (P : Program) : List (Option (Action P.q P.a)) :=
  P.control.instructions.toList.flatMap (fun row => row.toList)

theorem uniform_length {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ v∈l,(f v).length=k) : (l.flatMap f).length=l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,h a List.mem_cons_self,
      ih (fun b e => h b (List.mem_cons_of_mem _ e)),List.length_cons,Nat.succ_mul]
    omega

theorem entries_len (P : Program) : (entries P).length=P.q*P.a := by
  unfold entries
  rw [uniform_length _ _ P.a (fun _ _ => Vector.length_toList),Vector.length_toList]

theorem enc_flat (P : Program) :
    encode P =
      unary.encode P.q++unary.encode P.a++unary.encode P.control.start.val++
      unary.encode P.control.blank.val++(entries P).flatMap (oc P.q P.a).encode++
      unary.encode P.low.val++unary.encode P.high.val := by
  simp [encode,program,table,finite,matrix,vector,entries,oc,List.flatMap_assoc,List.append_assoc]


theorem q_code (P : Program) : dq (encode P)=P.q := by
  rw [enc_flat]
  simp [dq,List.append_assoc]

theorem a_code (P : Program) : da (encode P)=P.a := by
  rw [enc_flat]
  simp [da,List.append_assoc]

theorem s_code (P : Program) : ds (encode P)=P.control.start.val := by
  rw [enc_flat]
  simp [ds,List.append_assoc]

theorem b_code (P : Program) : db (encode P)=P.control.blank.val := by
  rw [enc_flat]
  simp [db,List.append_assoc]

theorem t_code (P : Program) : dt (encode P)=(entries P).flatMap (oc P.q P.a).encode++
    unary.encode P.low.val++unary.encode P.high.val := by
  rw [enc_flat]
  simp [dt,List.append_assoc]

theorem end_code (P : Program) :
    itemsEnd (encode P)=unary.encode P.low.val++unary.encode P.high.val := by
  simp only [itemsEnd,q_code,a_code,t_code,List.append_assoc]
  rw [←entries_len P,skip_list _ _ _ (Nat.le_refl _),List.drop_length]
  rfl

theorem low_code (P : Program) : dlow (encode P)=P.low.val := by
  simp [dlow,end_code]

theorem high_code (P : Program) : dhigh (encode P)=P.high.val := by
  unfold dhigh
  rw [end_code,tail_enc]
  simpa only [List.append_nil] using prefix_enc P.high.val []

theorem good_code (P : Program) : good (encode P)=true := by
  unfold good
  have hv := walk_rest (entries P) (unary.encode P.low.val++unary.encode P.high.val)
  rw [entries_len] at hv
  simp only [q_code,a_code,t_code,List.append_assoc] at *
  rw [hv]
  have h : okHeader (encode P)=true := by
    rw [enc_flat]
    simp [okHeader,List.append_assoc,ds,db,dq,da,P.control.start.isLt,P.control.blank.isLt]
  rw [h]
  have hi : presentU (unary.encode P.high.val) = true := by simpa only [List.append_nil] using ok_enc P.high.val []
  have ht : tailU (unary.encode P.high.val) = [] := by simpa only [List.append_nil] using tail_enc P.high.val []
  simp [okTail,end_code,low_code,high_code,a_code,hi,P.low.isLt,P.high.isLt,ht]

theorem get_flat_const {α β : Type} (l : List α) (f : α → List β) (Q : Nat)
    (h : ∀ x∈l,(f x).length=Q) (i : Nat) (hi : i<l.length)
    (j : Nat) (hj : j<Q) :
    (l.flatMap f)[i*Q+j]?=(f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons z l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rw [h z List.mem_cons_self]; exact hj)];rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [h z List.mem_cons_self,Nat.succ_mul];omega)]
      rw [h z List.mem_cons_self,show (i+1)*Q+j-Q=i*Q+j by rw [Nat.succ_mul];omega]
      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) i (by simp at hi;omega)

theorem select_code (P : Program) (i : Fin P.q) (j : Fin P.a) :
    ∃ t, select (encode P) i.val j.val=
      (oc P.q P.a).encode (P.control.spec.transition i j)++t := by
  have e : (entries P)[i.val*P.a+j.val]?=some (P.control.spec.transition i j) := by
    unfold entries
    have w := get_flat_const P.control.instructions.toList (fun z => z.toList) P.a
      (fun _ _ => Vector.length_toList) i.val (by simp) j.val j.isLt
    rw [w]
    simp [Table.spec,j.isLt]
  have h : i.val*P.a+j.val < (entries P).length := by
    by_cases hn : i.val*P.a+j.val < (entries P).length
    · exact hn
    · rw [List.getElem?_eq_none (by omega)] at e
      cases e
  let n := i.val*P.a+j.val
  have eq : (entries P).drop n = P.control.spec.transition i j::(entries P).drop (n+1) := by
    rw [List.drop_eq_getElem_cons h]
    exact congrArg (fun y => y::(entries P).drop (n+1))
      (Option.some.inj ((List.getElem?_eq_getElem h).symm.trans e))
  rw [select,a_code,t_code,List.append_assoc,skip_list _ _ _ (by omega)]
  change ∃ t, ((entries P).drop n).flatMap _++_ =_
  rw [eq,List.flatMap_cons,List.append_assoc]
  exact ⟨_,rfl⟩

end FixedOctal.Decode

