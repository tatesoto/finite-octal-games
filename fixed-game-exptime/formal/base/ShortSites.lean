import ShortSynthesis
import XCarryGrid

namespace FixedOctal.Synthesis
open Pack
variable {P : Type}

def power (d:P→Nat) : Lang P := fun p t => ∃k : Nat,t=d p*64^k
def chunks (d:Nat) : Lang P := fun _ t => ∃j,(t:Int)=(d:Int)*spread j
def deltas (d:Int) : Lang P := fun _ t=>∃k,(t:Int)=d*delta 64 k
def sites (F:P→Point→Prop) : Lang P := fun p t =>∃i,F p i ∧ (t:Int)=grid i
def pend (F:P→Point→Prop) (a:Axis) : P→Point→Prop := fun p i=>∃j,F p j ∧ i=j.next a
def floorGrid : Lang P := sites (fun _ _=>True)

end FixedOctal.Synthesis
