import XScanLaw
import XDiag

set_option autoImplicit false

namespace FixedOctal.Stream
open StopOctal Steps Listed
open FixedOctal Bits

def concatCopies (n : Nat) (x : Word) : Word := (List.replicate n x).flatten

@[simp] theorem repeat_zero (x : Word) : concatCopies 0 x=[] := rfl
@[simp] theorem repeat_succ (n : Nat) (x : Word) :
    concatCopies (n+1) x=x++concatCopies n x := by simp [concatCopies,List.replicate_succ]

theorem repeat_add (m n : Nat) (x : Word) :
    concatCopies (m+n) x=concatCopies m x++concatCopies n x := by
  induction m with
  | zero => simp
  | succ m ih => simpa [Nat.succ_add,List.append_assoc] using congrArg (x++·) ih

theorem repeat_mul (m n : Nat) (x : Word) :
    concatCopies m (concatCopies n x)=concatCopies (m*n) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [repeat_succ,ih,Nat.succ_mul,Nat.add_comm (m*n) n,repeat_add]

theorem const_map (x w : Word) : w.flatMap (fun _ => x)=concatCopies w.length x := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

theorem repeat_map (n : Nat) (x : Word) (f : Bool → Word) :
    (concatCopies n x).flatMap f=concatCopies n (x.flatMap f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem replicate_map (n : Nat) (b : Bool) (f : Bool → Word) :
    (List.replicate n b).flatMap f=concatCopies n (f b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

def scan {H : Nat} (h : Fin H) (zero one : Word) : Block H :=
  sweep h (skip H) (literal H zero) (literal H one)

theorem scan_print {H : Nat} (h : Fin H) (zero one : Word) :
    Prints h.val (scan h zero one) (fun w => w.flatMap (datum zero one)) := by
  have e := sweep_print h (literal_print (h.val+1) H [])
    (literal_print (h.val+1) H zero) (literal_print (h.val+1) H one)
  simpa [scan,literal] using e

def clock {H : Nat} (x : Word) (r : Nat) :
    (d : Nat) → (h : r+d≤H) → Block H
  | 0,_ => literal H x
  | d+1,h =>
    let B := clock x (r+1) d (by omega)
    sweep ⟨r,by omega⟩ B B B

theorem clock_print {H : Nat} (x : Word) (r d : Nat) (h : r+d≤H) :
    Prints r (clock x r d h) (fun w => concatCopies ((w.length+1)^d) x) := by
  induction d generalizing r with
  | zero => simpa [clock] using literal_print r H x
  | succ d ih =>
    let i : Fin H := ⟨r,by omega⟩
    have p := ih (r+1) (by omega)
    have z := sweep_print i p p p
    unfold clock
    have eq : (fun w : Word => w.flatMap
      (datum (concatCopies ((w.length+1)^d) x) (concatCopies ((w.length+1)^d) x)) ++
      concatCopies ((w.length+1)^d) x) = (fun w => concatCopies ((w.length+1)^(d+1)) x) := by
          funext w
          have a : datum (concatCopies ((w.length+1)^d) x) (concatCopies ((w.length+1)^d) x)
                    = fun _ => concatCopies ((w.length+1)^d) x := by
            funext b
            cases b <;> rfl
          rw [a,const_map,repeat_mul,←repeat_add,Nat.pow_succ]
          congr 1
          rw [Nat.mul_comm ((w.length+1)^d) (w.length+1)]
          rw [Nat.add_mul,Nat.one_mul]
    exact eq ▸ z

def encodeBlock (name : Word) (d C : Nat) (u v : Word) (phi : Bool → Word) :
    Block (d+1) :=
  let l : Fin (d+1) := ⟨0,by omega⟩
  seq (literal _ (u++((true::false::Mass.record name).flatMap phi))) <|
    seq (scan l (phi true) (phi true)) <|
    seq (literal _ (phi false)) <|
    seq (scan l (phi false) (phi true)) <|
    seq (clock (concatCopies C (phi true)) 0 d (by omega)) <|
        literal _ v

theorem encodeBlock_print (name : Word) (d C : Nat) (u v : Word) (phi : Bool → Word) :
    Prints 0 (encodeBlock name d C u v phi)
      (fun w => u ++ (Mass.reduce name w (C*(w.length+1)^d)).flatMap phi ++ v) := by
  let h : Fin (d+1) := ⟨0,by omega⟩
  have p := seq_print (literal_print 0 (d+1) (u++((true::false::Mass.record name).flatMap phi)))
      (seq_print (scan_print h (phi true) (phi true))
      (seq_print (literal_print 0 (d+1) (phi false))
      (seq_print (scan_print h (phi false) (phi true))
      (seq_print (clock_print (H:=d+1) (concatCopies C (phi true)) 0 d (by omega))
        (literal_print 0 (d+1) v)))))
  have k : ∀ w : Word, w.flatMap (datum (phi true) (phi true))=concatCopies w.length (phi true) := by
    intro w
    rw [show datum (phi true) (phi true) = fun _ => phi true by funext b;cases b <;> rfl]
    exact const_map _ _
  have e : datum (phi false) (phi true)=phi := by
    funext b
    cases b <;> rfl
  intro w m hm
  have q := p w m hm
  unfold encodeBlock
  simpa only [k,e,Mass.reduce,Mass.record,List.flatMap_append,List.flatMap_cons,
    List.append_assoc,replicate_map,repeat_mul,Nat.mul_comm (C : Nat) ((w.length+1)^d)]
    using q

/-- Explicit fixed-code padding, directly as a composed machine, rather
than invoking closure under arbitrary substitutions. -/
def octalReduction (name : Word) (d C c Z J : Nat) : Block (d+1) :=
  encodeBlock name d C (canonical (21*J))
    (padded (FixedOctal.Block.width c) J++padded (FixedOctal.Block.width c) Z)
    (FixedOctal.Block.block c J)

theorem octalReduction_print (name : Word) (d C c Z J : Nat) :
    Prints 0 (octalReduction name d C c Z J)
      (fun w => FixedOctal.Block.encode c Z J (Mass.reduce name w (C*(w.length+1)^d))) := by
  simpa only [octalReduction,FixedOctal.Block.encode,List.append_assoc] using
    encodeBlock_print name d C (canonical (21*J))
      (padded (FixedOctal.Block.width c) J++padded (FixedOctal.Block.width c) Z)
      (FixedOctal.Block.block c J)

theorem octalReduction_exact (name : Word) (d C c Z J : Nat) (w : Word) :
    Does (octalReduction name d C c Z J) w ⟨fun _ => 0,[]⟩
      ⟨fun _ => 0,FixedOctal.Block.encode c Z J (Mass.reduce name w (C*(w.length+1)^d))⟩ :=
  octalReduction_print name d C c Z J w ⟨fun _ => 0,[]⟩ (fun _ _ => rfl)

end FixedOctal.Stream

