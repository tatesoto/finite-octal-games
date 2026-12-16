import One17Gates

/-! Contacts at a moving row: preceding slots, one slot on the previous
row, a label-13 blocker from a sum/seed/lag and the two mask labels. -/
namespace StopOctal.One17.Plan
open Site Track

def before (s : Plan) (k : Nat) := if k=1 then none else some (s.rows (k-1))

def block (s : Plan) (ws : List Wire) (k p : Nat) :=
  s.double k ∨
  (∃ t q, Wire.seed t q∈ws ∧ p=13+q.val ∧ k=t+1) ∨
  (∃ t q j, Wire.lag t q∈ws ∧ p=13+q.val ∧ k=j+t+1 ∧ s.L j)

def shade (s : Plan) (ws : List Wire) (k p z : Nat) :=
  ∃ t q j, Wire.mask t q∈ws ∧ p=10+q.val ∧ k=j+t+2 ∧ s.L j ∧ s.label .ytr j=z

variable {s : Plan} {ws : List Wire} {k n z : Nat} {p : Fin 17}

theorem row_fixed (s : Plan) (hk : 1≤k) (p : Fin 17) (z : Nat) :
    s.FixedIn (.row .run p) k z ↔
    z∈(List.range p.val).map (Rows.value (s.rows k)) ∨
    z∈Rows.prior (s.before k) p.val ∨
    (13≤p.val ∧ p.val≤15 ∧ z=13 ∧ s.double k) := by
  constructor
  · rintro ⟨b,j,r,hv,hl,rfl,hr,he⟩
    cases b <;> try contradiction
    · simp only [link] at hr
      split at hr <;> try contradiction
      rename_i hp
      have := Option.some.inj hr
      have hj : j=k := by omega
      subst j
      exact .inr (.inr ⟨hp.1,hp.2,rfl,hl⟩)
    rename_i t q
    cases t <;> simp only [link] at hr <;> try simp at hr
    split at hr
    · rename_i hp
      have := Option.some.inj hr
      have hj : j=k := by omega
      subst j
      exact .inl (List.mem_map.mpr ⟨q.val,List.mem_range.mpr hp,rfl⟩)
    split at hr <;> try contradiction
    rename_i hp
    have := Option.some.inj hr
    have hj : 1≤j := hv.1
    have hq : p.val<16 := by omega
    have hk' : k≠1 := by omega
    have he' : j=k-1 := by omega
    right;left
    simp [Rows.prior,before,hk',hq,label,he',hp]
  · rintro (hz|hz|⟨hp,hq,rfl,hl⟩)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have hi' := List.mem_range.mp hi
      let q : Fin 17 := ⟨i,by omega⟩
      exact ⟨_,k,4,run_ok hk q,by simp [lit],rfl,by simp [link,q,hi'],rfl⟩
    · by_cases hk' : k=1
      · simp [before,hk',Rows.prior] at hz
      by_cases hp : p.val<16
      · let q : Fin 17 := ⟨p.val+1,by omega⟩
        simp [before,hk',Rows.prior,hp] at hz
        exact ⟨_,k-1,5,run_ok (by omega) q,by simp [lit],hz.symm,
          by simp [link,q],by omega⟩
      · simp [before,hk',Rows.prior,hp] at hz
    · have hk' : 2≤k := by
        obtain ⟨i,j,hi,_,rfl⟩ := hl
        have := s.late i hi;omega
      exact ⟨.y,k,4,⟨hk',by simp [low]⟩,hl,rfl,by simp [link,hp,hq],rfl⟩

theorem run_iff (s : Plan) (ws : List Wire) (ha : (Site.row .run p).At k n) (z : Nat) :
    Unary (rules ws) s.word n z ↔
    z∈(List.range p.val).map (Rows.value (s.rows k)) ∨
    z∈Rows.prior (s.before k) p.val ∨
    (13≤p.val ∧ p.val≤15 ∧ z=13 ∧ s.block ws k p.val) ∨ s.shade ws k p.val z := by
  rw [unary s ws ha,row_fixed s ha.1.1]
  constructor
  · rintro ((hz|hz|⟨hp,hq,hz,hd⟩)|⟨b,j,w,_,hl,rfl,hw,hr⟩)
    · exact .inl hz
    · exact .inr (.inl hz)
    · exact .inr (.inr (.inl ⟨hp,hq,hz,.inl hd⟩))
    right;right
    cases w <;> cases b <;> simp only [route] at hr <;> try contradiction
    · exact .inl ⟨by omega,by omega,rfl,.inr (.inl ⟨_,_,hw,hr⟩)⟩
    · exact .inl ⟨by omega,by omega,rfl,.inr (.inr ⟨_,_,j,hw,hr.1,hr.2,hl⟩)⟩
    · exact .inr ⟨_,_,j,hw,hr.1,hr.2,hl,rfl⟩
  · rintro (hz|hz|⟨hp,hq,rfl,hd|⟨t,q,hw,he,hk⟩|⟨t,q,j,hw,he,hk,hl⟩⟩|
      ⟨t,q,j,hw,he,hk,hl,rfl⟩)
    · exact .inl (.inl hz)
    · exact .inl (.inr (.inl hz))
    · exact .inl (.inr (.inr ⟨hp,hq,rfl,hd⟩))
    · exact .inr ⟨.yf,0,_,⟨Nat.zero_le _,fun _ => rfl⟩,by simp [lit],rfl,hw,
        by simp only [route];exact ⟨he,hk⟩⟩
    · exact .inr ⟨.yfr,j,_,⟨s.late _ hl,by simp [low]⟩,hl,rfl,hw,
        by simp only [route];exact ⟨he,hk⟩⟩
    · exact .inr ⟨.ytr,j,_,⟨s.late _ hl,by simp [low]⟩,hl,rfl,hw,
        by simp only [route];exact ⟨he,hk⟩⟩

end StopOctal.One17.Plan
