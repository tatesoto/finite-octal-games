import One17Incoming

namespace StopOctal.One17.Plan
open Site Track
variable {s : Plan} {a b : Site} {ws : List Wire} {i j k n z r : Nat}

theorem run_ok (hi : 1≤i) (p : Fin 17) : (Site.row .run p).valid i :=
  ⟨hi,by simp [low]⟩

theorem gate_fwd (hr : link a b=some r) (he : j+r=i+4)
    (h : a=.y ∧ i=k+1 ∨ a=.yfr ∧ i=k) :
    ∃ p : Fin 17, b=.row .run p ∧ p.val<13 ∧ j=k := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases b <;> try contradiction
  all_goals
    rename_i t p
    cases t <;> try contradiction
    simp only [link] at hr
    split at hr <;> try contradiction
    have hr' := Option.some.inj hr
    exact ⟨p,rfl,by omega,by omega⟩

theorem gate_rev (h : a=.y ∧ i=k+1 ∨ a=.yfr ∧ i=k) (p : Fin 17) (hp : p.val<13) :
    ∃ r, link a (.row .run p)=some r ∧ k+r=i+4 := by
  have hm : p.val≤12 := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨5,by simp [link,hm],by omega⟩
  · exact ⟨4,by simp [link,hm],rfl⟩

theorem gate (s : Plan) (ws : List Wire) (ha : a.At i n)
    (h : a=.y ∧ i=k+1 ∨ a=.yfr ∧ i=k) :
    IsMex (Unary (rules ws) s.word n) (s.label a i) := by
  have hi : 2≤i := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact ha.1.1
  have hk : 1≤k := by omega
  rw [isolated s ws ha (by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp),
    show s.label a i=13 by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl]
  apply Rows.checked (Rows.gate_cert (s.rows k)).1
  constructor
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have hu := List.mem_range.mp hp
    let q : Fin 17 := ⟨p,by omega⟩
    obtain ⟨r,hr,he⟩ := gate_rev h q hu
    exact ⟨_,_,r,run_ok hk q,by simp [lit],rfl,hr,he⟩
  · rintro z ⟨b,j,r,_,_,rfl,hr,he⟩
    obtain ⟨p,rfl,hp,rfl⟩ := gate_fwd hr he h
    rw [List.append_nil]
    exact List.mem_map.mpr ⟨p.val,List.mem_range.mpr hp,rfl⟩

theorem reporter (s : Plan) (ws : List Wire) (ha : Site.ytr.At i n) :
    IsMex (Unary (rules ws) s.word n) (s.label .ytr i) := by
  have hi : 2≤i := ha.1.1
  rw [isolated s ws ha (by simp)]
  apply Rows.checked (Rows.gate_cert (s.rows i)).2.1
  constructor
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨.clock,i+1,3,⟨by simp [low],by simp [low]⟩,by simp [lit],rfl,rfl,by omega⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    simp only [List.mem_filter,List.mem_range,bne_iff_ne] at hp
    let q : Fin 17 := ⟨p,by omega⟩
    exact ⟨_,i,4,run_ok (by omega) q,by simp [lit],rfl,
      by simp only [link,q];rw [ite_eq_left (by omega)],rfl⟩
  · rintro z ⟨b,j,r,_,_,rfl,hr,he⟩
    rw [List.append_nil]
    cases b <;> try contradiction
    · exact .head _
    rename_i t p _ _
    cases t <;> try contradiction
    simp only [link] at hr
    split at hr <;> try contradiction
    have hr' := Option.some.inj hr
    have hj : j=i := by omega
    subst j
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨p.val,by
      simp only [List.mem_filter,List.mem_range,bne_iff_ne]
      omega,rfl⟩))

end StopOctal.One17.Plan
