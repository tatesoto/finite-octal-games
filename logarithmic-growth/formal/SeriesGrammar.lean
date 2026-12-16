import SeriesComplete

namespace StopOctal.One17
open Binary WordCode Raw Effective Second

/-- Ordinary finite octal words in a single regular language u (0^P)* 2.
The digit at index 1 is written first. -/
def rulerWord (u : OctalWord) (P t : Nat) : OctalWord :=
  u ++ List.replicate (t*P) 0 ++ [2]

def cylinder (u : OctalWord) (P : Nat) (b : Bits) :=
  ∃ t, emit (rulerWord u P t)=b

def restricted (u : OctalWord) (P : Nat) (b : Bits) := cylinder u P b ∧ Outcome b

def shoulder (F : Nat → Nat) (N M I : Nat) : OctalWord :=
  Marked.front F N ++ List.replicate ((32*M-I)*C-599487-N-1) 0

namespace Series
open StopOctal.Marked (front front_length)
variable {H : Nat → Rules} {F : Nat → Nat} {N M I : Nat}
variable (s : Series H F N M I)
include s

theorem grammar {v : Nat} (hv : 32≤v) :
    WordCode.digits (H v) = front F N ++ List.replicate ((H v).width-N-1) 0 ++ [2] := by
  have hg := s.gap v hv
  rw [←s.width v hv] at hg
  let D := (H v).width
  have hl : (front F N ++ List.replicate (D-N-1) 0).length=D-1 := by
    simp only [List.length_append,front_length,List.length_replicate]
    unfold D;omega
  apply List.ext_getElem
  · simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,
      front_length,WordCode.digits,List.length_ofFn]
    omega
  intro i hi hj
  have hi' : i<(H v).width := by simpa [WordCode.digits] using hi
  by_cases hn : i<N
  · rw [List.getElem_append_left (by rw [hl];unfold D;omega),
        List.getElem_append_left (by rw [front_length];exact hn)]
    unfold WordCode.digits at hi ⊢
    unfold front
    rw [List.getElem_ofFn,List.getElem_ofFn]
    apply Fin.ext
    change (H v).digit (i+1)%8 = F (i+1)%8
    rw [s.digits v hv,ite_eq_right (show i+1≠(H v).width by omega),ite_eq_left (show i+1≤N by omega)]
  · by_cases ht : i+1=(H v).width
    · rw [List.getElem_append_right (by rw [hl];unfold D;omega)]
      unfold WordCode.digits at hi ⊢
      rw [List.getElem_ofFn]
      rw [List.getElem_singleton]
      apply Fin.ext
      change (H v).digit (i+1)%8 = 2
      rw [s.digits v hv,ite_eq_left ht]
    · rw [List.getElem_append_left (by rw [hl];unfold D;omega),
          List.getElem_append_right (by rw [front_length];omega),List.getElem_replicate]
      unfold WordCode.digits at hi ⊢
      rw [List.getElem_ofFn]
      apply Fin.ext
      change (H v).digit (i+1)%8 = 0
      rw [s.digits v hv,ite_eq_right ht,ite_eq_right (show ¬i+1≤N by omega)]


theorem exact_parse {v : Nat} (hv : 32≤v) : parse (WordCode.digits (H v))=H v := by
  have hg := s.gap v hv
  rw [←s.width v hv] at hg
  have hd : (parse (WordCode.digits (H v))).digit=(H v).digit := by
    funext n
    by_cases hz : n=0
    · subst n
      rw [s.digits v hv,ite_eq_right (show 0≠(H v).width by omega),
        ite_eq_left (Nat.zero_le _),s.clean]
      rfl
    by_cases h : n≤(H v).width
    · rw [parse_digit _ n (by omega) h,Nat.mod_eq_of_lt (s.octal v hv n)]
    · have hl : (WordCode.digits (H v)).length ≤ n-1 := by
        rw [WordCode.digits,List.length_ofFn];omega
      simp only [parse,ite_eq_right hz,List.getElem?_eq_none hl,Option.getD_none]
      rw [s.digits v hv,ite_eq_right (show n≠(H v).width by omega),
        ite_eq_right (show ¬n≤N by omega)]
      rfl
  exact (show ∀ R S : Rules, R.width=S.width → R.digit=S.digit → R=S by
    rintro ⟨a,b⟩ ⟨c,d⟩ h k
    change a=c at h
    change b=d at k
    subst c;subst d;rfl) _ _ (parse_width _) hd

theorem linear (t : Nat) :
    (H (32+t)).width-N-1=((32*M-I)*C-599487-N-1)+t*(M*C) := by
  have hp := s.half
  have hg := s.gap 32 (Nat.le_refl _)
  rw [s.width _ (by omega),Nat.add_mul,show 32*M+t*M-I=(32*M-I)+t*M by omega,
    Nat.add_mul,Nat.mul_assoc t M C]
  omega

theorem literal (t : Nat) : WordCode.digits (H (32+t))=rulerWord (shoulder F N M I) (M*C) t := by
  rw [s.grammar (by omega : 32≤32+t),s.linear]
  unfold rulerWord shoulder
  rw [List.append_assoc (Marked.front F N) _ (List.replicate (t*(M*C)) 0),
    List.replicate_append_replicate]

theorem actual (t : Nat) :
    parse (rulerWord (shoulder F N M I) (M*C) t)=H (32+t) := by
  rw [←s.literal];exact s.exact_parse (by omega)

theorem admissible {v : Nat} (hv : 32≤v) :
    cylinder (shoulder F N M I) (M*C) (emit (WordCode.digits (H v))) := by
  exact ⟨v-32,by rw [←s.literal,show 32+(v-32)=v by omega]⟩

theorem on_member {v : Nat} (hv : 32≤v) :
    restricted (shoulder F N M I) (M*C) (emit (WordCode.digits (H v))) ↔
      EventuallyPeriodic (Loss (H v)) := by
  rw [restricted,on_raw,WinningProblem,s.exact_parse hv,and_iff_right (s.admissible hv)]

end Series
end StopOctal.One17
