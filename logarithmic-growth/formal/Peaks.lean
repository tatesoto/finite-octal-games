import PairCounts
open StopOctal DyadicCounts
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Small286

theorem peak_log (N : Nat) (hn : 276≤N) : 4*N.log2≤peak N+32 ∧ peak N+23≤4*N.log2 := by
  have := index_logs (by decide) (by decide) (show 400≤N+124 by omega)
  change 4*N.log2 ≤ 4*(idx 400 124 N+2)+(if C (idx 400 124 N)+6≤N+124 then 1 else 0)+32 ∧
    4*(idx 400 124 N+2)+(if C (idx 400 124 N)+6≤N+124 then 1 else 0)+23 ≤ 4*N.log2
  split <;>omega

end Small286

#print axioms Small286.peak_log
