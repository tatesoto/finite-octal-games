import One17Padding

namespace StopOctal.One17

theorem allow_any {i width : Nat} {D : Nat → Nat}
    (hi : i≤width) (hz : ∀ n, i<n → D n=0) (j n : Nat) :
    allow ⟨i,D⟩ j n ↔ allow ⟨width,D⟩ j n := by
  refine ⟨fun e => ⟨e.1,Nat.le_trans e.2.1 hi,e.2.2⟩,fun e => ⟨e.1,?_,e.2.2⟩⟩
  apply Nat.le_of_not_lt
  intro hn
  have he : (D n).testBit j=true := e.2.2
  rw [hz _ hn] at he
  simp at he

theorem agree {R S : Rules} (h : ∀ j n, allow R j n ↔ allow S j n) :
    game R=game S := by
  have he : allow R = allow S := funext fun j => funext fun n => propext (h j n)
  apply funext
  refine game_unique S (game R) ?_
  intro i
  exact (game_spec R i).convert (by intro z;unfold MoveValue;rw [he])

theorem capAllow {w : Wire} {ws : List Wire} (h : span ws<amount w) :
    ∀ j n, allow ⟨amount w,digit (w::ws)⟩ j n ↔ allow (rules (w::ws)) j n := by
  have hr : amount w≤(rules (w::ws)).width :=
    ((one_iff (w::ws) (amount w)).mpr (.inr (.inr (.head _)))).2.1
  have hz : ∀ k, amount w<k → digit (w::ws) k=0 := by
    intro k hk
    have he : span (w::ws)=max (amount w) (span ws) := rfl
    rw [Nat.max_eq_left (Nat.le_of_lt h)] at he
    exact (blank (show span (w::ws)<k by rw [he];exact hk)).2.2.2
  exact allow_any hr hz

end StopOctal.One17
