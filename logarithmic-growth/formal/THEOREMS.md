# Logarithmic growth and nonperiodic outcomes in finite octal games

## Scope and reference

This package covers the pair with last nonzero digits at 286 and 466.
English manuscript SHA-256

    5344e962d67e4a9d4ccc583137a55a42308ab27b3b625390893e1ade5c622f5f

Both complete octal codes
are checked against Lean literals, and both families are proved for all
parameters in their stated domains.

## Replay targets

Run `python3 verify.py --core` for the two families, fixed summands,
sparse level sets and the general bounds. Run `python3 verify.py` to
include the five-profile theorem and its alternative witnesses.
Both commands check the full source manifest.

## Finding the statements

Begin with **PaperStatements.lean**. It gives the full value and loss
formulas directly on physical heap sizes, including every positive size,
not merely the finite tables used in the proof. The two namespaces are
`Shift286` and `Shift466`. A theorem with a hypothesis `S%40=0` or
`S%64=0` quantifies over every nonnegative permitted shift. For the fixed
games use S=0; the equalities `base_rules` are definitional.

| Paper | Lean declarations | Content |
|---|---|---|
| Rules | StopOctal.game_zero, game_spec; NormalPlay.position_mex, NormalPlay.single | Positive removals and positive pieces, including equal splits. Losing is recursively defined on actual legal moves, not assumed to be XOR zero. |
| Profiles, §1 | StopOctal.Profile.five, row_yes, row286, row466, adjacent | Exactly five possible triples. The two bounded nonperiodic rows are proved with alternate witnesses. The three other codes are the ones in the paper. |
| Codes, §1.1 and Appendix B | Small286.printed_code, Small286.code_size; Small466.printed_code, Small466.code_size | Literal digits and counts of 21 and 26 nonzero digits, respectively. |
| Families | ShiftRules and ShiftRules466 files; bit0, bit1, bit2 in each Shift namespace | Only the last three take-all amounts and the two split amounts move. |
| Theorem 2, §§2–3 | Both: exact_word, physical_formula | Full formula. See the coordinate conventions below. |
| Theorem 1 (maximum), §4 | Both: unbounded, running_max, peak_log | Exact maxima, including partial groups, and explicit logarithmic bounds. |
| Discrepancies | Both: sg_exact_count, sg_log_count; Shift286.pn_exact_count, pn_log_count | Exact counts for positive sizes at most N, including partial groups. |
| Theorem 1(iii), §4.1 | Both families: finite_level, indicator_tail, indicator_nonperiodic, fixed_sum; FixedFollower.Side.family286, family466 | All shifts, every value and any fixed finite impartial summand. |
| Sparse deviations, §4.1 | SparseLevels.excludes_progression, level_criterion, detectable | With infinitely many discrepancies of density zero, at least one background level is not ultimately periodic. |
| Losses | Both: physical_losses; Shift286.nonperiodic_outcomes; Shift466.exact_outcomes | In the second family the least eventual period is 64 and the least onset is 467+S. The ten lost zeros are listed in Shift466.holes. |
| Split controls | Shift466.Controls.shadow, Shift466.single_labels, Shift466.controls_all | Removing both splits preserves all one-heap outcomes and leaves maximum five, attained at 194. Either single split left alone changes the outcome at the same heap 862+2S. The two intermediate values at 461+S and 465+S are five. The hypotheses Early and LateLoss of the auxiliary comparison lemmas are discharged. |
| Add a heap of 6 | Shift466.with_six | The first heap of every group k≥3, paired with 6, loses without splits and wins in the original game. |
| Corollary 3 | Both: first, position_lower, displacement, no_translation | For distinct shifts in a family and any fixed a,b,N, some n≥N satisfies g_s(n+a)≠g_t(n+b). |
| Sums, §5 | HeapDFA.every_two; both: consequences | Every nonnegative value on at most two positive heaps, allowing the empty sum. No individual heap realizes 6. |
| Unary-block DFA, §5 | HeapDFA.equivalence; both: consequences; Shift466.singles_automaton | The full equivalence for arbitrary ordinary rules; neither family admits this all-position DFA, although the second admits a single-heap DFA. |
| General discrepancy bound, §5 | OctalGap.local_bound, count_list, fibonacci_lower_bound, integer_background, golden_lower_bound | Infinite discrepancies from a periodic background imply a logarithmic lower bound. The mex recurrence includes an optional zero-removal split. OctalGap.ordinary connects standard play to this recurrence. |

## Coordinates and exact arithmetic

The internal proof keeps m=n+d₀ with d₀=107 or 199. The manuscript instead
uses m′=m+S. Thus the split equation in the Lean induction is x+y+δ+S=m.
Let (A,D)=(400,124) or (672,212) and j=k−2. The internal center is
C(S,j)=(A+2S)·2^j−S, and the offset t exceeds the signed paper offset
by 17 or 13. The direct group equation in PaperStatements.lean is
n+D+S=(A+2S)·2^j+t. The first site of a group moves by (2^(j+1)−1)S.
The special low sites, first high group and background do not move in
physical heap sizes.

For N≥A−D+S put L=floor(log₂ N), H=floor(log₂(A+2S)) and
j=floor(log₂((N+D+S)/(A+2S))). In either game the maximum starts at
4(j+2) in that group. In the first game it rises by one after six heaps.
In the second it rises by one after one heap and again after thirteen.
The following explicit inequalities imply the asymptotic statements:

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| First maximum | 4L−4H | 4L−23 |
| Second maximum | 4L−4H | 4L−22 |
| First Grundy discrepancy count | 6L−6H | 6L−33 |
| Second Grundy discrepancy count | 7L−7H | 7L−36 |
| First outcome discrepancy count | 3L−3H | 3L−16 |

The initial counts before group 2 are 9, 13 and 5 in the order of the last
three rows. Bounds are for each fixed S, not uniform error terms over all S.
The finite-state result uses a finite invariant containing the initial state
and closed under both transitions. True denotes x and false denotes o.
Every list of positive heaps is covered, including the empty list; malformed
encodings are unrestricted. This is not binary numeral automaticity.

The lower bound uses exact integer algebra. For F₀=0,F₁=1, the kernel
proves N<C·F_{M(N)+3}, and N<φ^{M(N)+c} via φ^k=a+bφ, updated by
(a,b)↦(b,a+b). With a,b≥0, compare 2N with 2a+b+b√5 by testing whether
2N<2a+b or (max(0,2N−2a−b))²<5b². Passing to real logarithms is the
elementary interpretation of this exact comparison, not a separate Lean
real-analysis development.

## Fixed summands and sparse deviations

**FixedFollower.lean** classifies the indicators g(n) = z for every
nonnegative integer z and every admissible shift. Nonperiodicity occurs
exactly at z = 0, 1 in the first family and z = 2, 3 in the second. For any
other z the indicator agrees with the background beyond C(S,z+1) in the
internal coordinates; in particular, every z ≥ 4 occurs only finitely often.
The bound is not asserted minimal. The result also holds directly for the
sum with a fixed list of heaps under the same rules.

**FixedSide.lean** allows a different game as the fixed summand, specified
by finite option lists and a natural rank that strictly decreases at every
move. Its nim-value and the outcome of the sum are defined recursively
from the options. The theorem FixedFollower.Side.equal characterizes loss
by equality of values. Theorems family286 and family466 then give the two
parts of Theorem 1(iii), with the same generality for shifts as Corollary 3.

**SparseLevels.lean** is independent of any game rules. Density zero means
that for every positive integer c, eventually c times the number of
discrepancies in [0,n) is strictly less than n. This excludes any infinite
arithmetic progression of discrepancies. Under that exclusion alone, a
level indicator is ultimately periodic if and only if it agrees eventually
with its background indicator. The theorem detectable gives the conclusion
of the final paragraph of §4.1: an infinite discrepancy set of density zero
forces nonperiodicity at a value that occurs in the periodic background.
In game language the fixed summand can have that value, for instance a
Nim heap of the corresponding size.

## Boundaries

The five-profile classification uses alternative witnesses for the two
bounded nonperiodic rows. It does not verify the companion paper's
particular H₀ and H₂. The other three witnesses are the paper's codes
0.3, G286 and G466, and both shifted families are included as well.
The historical discussion, priority, bibliography
and external review are not kernel claims. Proof steps sometimes differ:
the verifier proves the mathematical statements, not the text or every
illustrative intermediate table. See README.md for the direct local proof
of the general discrepancy bound.
