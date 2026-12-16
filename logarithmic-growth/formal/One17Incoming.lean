import One17Activation
import One17Static
import One17Wires

/-! The full high unary option set. This equivalence includes arbitrarily
long wire delays; there is no upper bound on the indices of the rows. -/
namespace StopOctal.One17.Plan
open Site Track

def FixedIn (s : Plan) (a : Site) (i z : Nat) :=
  ∃ b j r, Site.valid b j ∧ s.lit b j ∧ s.label b j=z ∧
    link a b=some r ∧ j+r=i+4

def WiredIn (s : Plan) (ws : List Wire) (a : Site) (i z : Nat) :=
  ∃ b j w, Site.valid b j ∧ s.lit b j ∧ s.label b j=z ∧
    w∈ws ∧ route w a b i j

variable {s : Plan} {a b : Site} {ws : List Wire} {i j n m z r : Nat}

theorem unary (s : Plan) (ws : List Wire) (ha : a.At i n) (z : Nat) :
    Unary (rules ws) s.word n z ↔ s.FixedIn a i z ∨ s.WiredIn ws a i z := by
  constructor
  · rintro ⟨t,m,ht,_,he,hz⟩
    obtain ⟨b,j,hb,hl,hf⟩ := word_event hz
    have hp : permanent t ∨ t∈ws.map amount := by
      simpa only [permanent,or_assoc,One] using (one_iff ws t).mp ht
    rcases hp with hp|hw
    · obtain ⟨r,hr,hi⟩ := (linked ha hb).mp ⟨t,hp,he⟩
      exact .inl ⟨b,j,r,hb.1,hl,hf,hr,hi⟩
    · obtain ⟨w,hw1,rfl⟩ := List.mem_map.mp hw
      exact .inr ⟨b,j,w,hb.1,hl,hf,hw1,(wire ha hb w).mp he⟩
  · rintro (⟨b,j,r,hv,hl,rfl,hr,hi⟩|⟨b,j,w,hv,hl,rfl,hw,hw'⟩)
    · have hb := hv.at_pos
      obtain ⟨t,ht,he⟩ := (linked ha hb).mpr ⟨r,hr,hi⟩
      have ht' : One ws t := ht.elim Or.inl (fun h => .inr (.inl h))
      exact ⟨t,_,(one_iff ws t).mpr ht',Nat.lt_trans (by decide) hb.late,he,
        (s.event_site hb hl).word_eq⟩
    · have hb := hv.at_pos
      have ht : One ws (amount w) :=
        .inr (.inr (List.mem_map.mpr ⟨w,hw,rfl⟩))
      exact ⟨_,_,(one_iff ws _).mpr ht,Nat.lt_trans (by decide) hb.late,
        (wire ha hb w).mpr hw',(s.event_site hb hl).word_eq⟩

theorem WiredIn.target (h : s.WiredIn ws a i z) : ∃ p, a=.row .run p := by
  obtain ⟨b,j,w,_,_,_,_,h⟩ := h
  unfold route at h
  split at h <;> try contradiction
  all_goals exact ⟨_,rfl⟩

theorem isolated (s : Plan) (ws : List Wire) (ha : a.At i n)
    (h : ∀ p, a≠.row .run p) : Unary (rules ws) s.word n=s.FixedIn a i := by
  funext z
  apply propext
  rw [unary s ws ha]
  exact ⟨fun hh => hh.elim id (fun e => by obtain ⟨p,hp⟩ := e.target;exact (h p hp).elim),
    Or.inl⟩

theorem zero (s : Plan) (ws : List Wire) (ha : a.At i n)
    (h : a=.clock ∨ a=.head ∨ a=.out) :
    IsMex (Unary (rules ws) s.word n) (s.label a i) := by
  rw [isolated s ws ha (by rcases h with rfl|rfl|rfl <;> simp)]
  constructor
  · rintro ⟨b,j,r,_,_,_,hr,_⟩
    rcases h with rfl|rfl|rfl <;> simp [link] at hr
  · rcases h with rfl|rfl|rfl <;> simp [label]

end StopOctal.One17.Plan
