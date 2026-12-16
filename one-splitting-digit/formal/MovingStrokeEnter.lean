import MovingStrokeShape

namespace Moving.AddressBook
open Moving.Addr Moving.Addr.Demand Moving.Catalogue
variable {n : Nat} {X Y : Mark} {a b : Role}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem start_case (hx : X.valid n) (hy : Y.valid n) (ax : shape n X a) (ay : shape n Y b)
    (h : starts a b) : Enters n X Y ∨ X=.E0 .D ∧ Y=.X 1 := by
  unfold starts at h
  split at h
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.P,trivial,.inr ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.RR,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl,py⟩ := ay
    exact .inl ⟨.S j,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.UV,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    by_cases hg : j=1
    · exact .inr ⟨rfl,by rw [hg]⟩
    exact .inl ⟨.T j,⟨hy,hg⟩,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    by_cases hg : j=1
    · exact .inr ⟨rfl,by rw [hg]⟩
    exact .inl ⟨.T j,⟨hy,hg⟩,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    by_cases hg : j=1
    · exact .inr ⟨rfl,by rw [hg]⟩
    exact .inl ⟨.T j,⟨hy,hg⟩,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.U j,hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.U j,hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.U 0,hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.phase .origin,trivial,.inr ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.phase (.gate i),hx,.inr ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.phase (.gate i),hx,.inr ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.phase (.gate i),hx,.inr ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.O,trivial,.inr ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.Y i,hx,.inr ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.Y i,hx,.inr ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.Y i,hx,.inr ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.Z,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,j,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.B i j,hx,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,j,rfl⟩ := ax
    obtain rfl := ay
    exact .inl ⟨.B i j,hx,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.E0 .C₀,trivial,.inl (.inr ⟨rfl,rfl⟩)⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.E0 .D,trivial,.inl (.inr ⟨rfl,rfl⟩)⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.phase2 .origin,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.phase2 (.gate j),hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.phase2 (.gate j),hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.phase2 (.gate j),hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.I,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.J,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.X j,hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.X j,hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.X j,hy,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.E0 .G,trivial,.inl (.inr ⟨rfl,rfl⟩)⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.E,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.E0 .H,trivial,.inl (.inr ⟨rfl,rfl⟩)⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.WW,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.E0 .V,trivial,.inl (.inr ⟨rfl,rfl⟩)⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.A,trivial,.inl ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.W,trivial,.inr ⟨rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.L .C₀,trivial,.inl ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.L .D,trivial,.inl ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.L .G,trivial,.inl ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.L .H,trivial,.inl ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.L .V,trivial,.inl ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain rfl := ay
    exact .inl ⟨.M,trivial,.inl ⟨.inl rfl,rfl⟩⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl,px⟩ := ax
    obtain ⟨j,rfl,py⟩ := ay
    exact .inl ⟨.K j i,⟨py,px⟩,.inl (.inr (.inl ⟨rfl,rfl⟩))⟩
  · simp only [shape] at ax ay
    obtain ⟨i,rfl,px⟩ := ax
    obtain ⟨j,rfl,py⟩ := ay
    exact .inl ⟨.K i (chosen n j),⟨px,py⟩,.inl (.inl ⟨rfl,rfl⟩)⟩
  · simp only [shape] at ax ay
    obtain rfl := ax
    obtain ⟨j,rfl⟩ := ay
    exact .inl ⟨.R j,trivial,.inl ⟨rfl,rfl⟩⟩
  · contradiction

end Moving.AddressBook
