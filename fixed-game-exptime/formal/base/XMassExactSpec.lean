import XMassGuarded
import XCodecInverse

set_option autoImplicit false
namespace FixedOctal.Universal
open StopOctal Bits Decode

theorem extract_name {w n v : Word} (h : Mass.extract w=some (n,v)) : recName w=n := by
  rw [extraction] at h
  split at h
  · exact congrArg Prod.fst (Option.some.inj h)
  · contradiction

/-- Exact language specification in the diagonal branch, including
malformed descriptions, without assumptions on the unused suffix. -/
theorem checked_diagonal_spec (b : Nat) (r : Word) :
    let w := true::true::r
    checkedMass b w=true ↔ ∃ (P : Binary.Program) (suffix : Word),
      Mass.extract r=some (Binary.encode P,suffix) ∧
      Standard.strict (Binary.encode P) w (2^(b*w.length))=false := by
  intro w
  cases h : Mass.extract r with
  | none => simp [w,checkedMass,Mass.lang,h]
  | some p =>
    obtain ⟨n,v⟩ := p
    have en := extract_name h
    have f : diagonalValid w=good n := by
      change good (recName r)=good n
      rw [en]
    have L : Mass.lang universal b w= !(universal n w (2^(b*w.length))) := by
      change (match Mass.extract r with | some (name,_) => !(universal name w (2^(b*w.length))) | none => false)=_
      rw [h]
    have eqnot (u : Bool) : ((!u)=true) ↔ u=false := by cases u <;> decide
    rw [checkedMass,f,L,Bool.and_eq_true,eqnot]
    constructor
    · rintro ⟨z,g⟩
      obtain ⟨P,hP⟩ := (valid_description n).mp g
      have r : some (n,v)=some (Binary.encode P,v) := congrArg (fun p=>some (p,v)) hP.symm
      refine ⟨P,v,r,?_⟩
      rw [←universal_coded P, hP]
      exact z
    · rintro ⟨P,s,e,z⟩
      have ep : n=Binary.encode P := congrArg Prod.fst (Option.some.inj e)
      rw [ep]
      exact ⟨(universal_coded P w _).trans z,good_code P⟩

/-- Exact auxiliary language specification in the positive branch. -/
theorem checked_positive_spec (b : Nat) (r : Word) :
    checkedMass b (true::false::r)=true ↔
      ∃ (P : Binary.Program) (u x clock : Word),
        Mass.extract r=some (Binary.encode P,u) ∧ Mass.extract u=some (x,clock) ∧
        clock.all id=true ∧ Standard.strict (Binary.encode P) x (2^clock.length)=true := by
  have q : diagonalValid (true::false::r)=true := rfl
  rw [checkedMass,q,Bool.and_true]
  change (match Mass.extract r with
    | some (name,tail) =>
      match Mass.extract tail with
      | some (x,clock) => clock.all id && universal name x (2^clock.length)
      | none => false
    | none => false)=true ↔ _
  cases h : Mass.extract r with
  | none => simp
  | some p =>
    obtain ⟨n,u⟩ := p
    change (match Mass.extract u with
      | some (x,clock) => clock.all id && universal n x (2^clock.length)
      | none => false)=true ↔ _
    cases e : Mass.extract u with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨P,u',x,clock,h',e',_⟩
        have r : u=u' := congrArg Prod.snd (Option.some.inj h')
        rw [←r,e] at e'
        cases e'
    | some t =>
      obtain ⟨x,clock⟩ := t
      change (clock.all id && universal n x (2^clock.length))=true ↔ _
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨ac,au⟩
        have g : good n=true := by
          have j := au
          change (good n && (run n x (2^clock.length+1)).1)=true at j
          simp only [Bool.and_eq_true] at j
          exact j.1
        obtain ⟨P,hP⟩ := (valid_description n).mp g
        subst n
        exact ⟨P,u,x,clock,rfl,e,ac,(universal_coded _ _ _).symm.trans au⟩
      · rintro ⟨P,u',x',clock',h',e',ac,au⟩
        have j := Option.some.inj h'
        have l : n=Binary.encode P := congrArg Prod.fst j
        have r : u=u' := congrArg Prod.snd j
        subst n
        subst u'
        have p := Option.some.inj (e.symm.trans e')
        have v : x=x' := congrArg Prod.fst p
        have k : clock=clock' := congrArg Prod.snd p
        subst x'
        subst clock'
        exact ⟨ac,(universal_coded _ _ _).trans au⟩

example : checkedMass 1 [true,true,false]=false := by decide

#print axioms checked_diagonal_spec
#print axioms checked_positive_spec

end FixedOctal.Universal

