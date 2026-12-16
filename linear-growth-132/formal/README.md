# One splitting digit and linear growth

Lean 4.36.0 · Std only · G132 + the full parameter family

## Replay

In the extracted directory, with Python 3.9+ and the official Lean 4.36.0 installed:

    python3 -B verify.py

To use a particular Lean binary or restrict parallelism, e.g. on Linux:

    LEAN=/path/to/lean LEAN_JOBS=1 python3 -B verify.py

The script discovers the import closure from Verify.lean, builds all 23 sources in a fresh temporary directory, treats warnings as errors, then checks all 156 axiom reports. No compiled Lean objects are distributed. The terminal line is

    PASS 23 source files, 156 axiom checks.

See replay.txt for the recorded verification; SHA256SUMS lists hashes. Only Lean's standard propext, Classical.choice and Quot.sound are permitted. Finite checks use kernel reduction, not native_decide. There is no postulated mex or periodicity assumption.

## The family

For a positive index k the only splitting amount is 216k − 87. Index zero in the Lean code denotes the split-free game with values h(n). For k ≥ 1 the exact value at size n is

    g_k(n) = h(n) + 4 floor(max(0,n−94)/(216k)) [h(n)≥4]
                    + [n=216k−14 or n=216k−12].

The loss indicators coincide from the start and have least eventual period 216 with onset 4. For k = 1 and n ≥ 205, increasing n by 216 adds four to the value on sixteen residue classes and preserves the other two hundred. The games already differ on the pair (202,154).

## Statement map

All entries below are in namespace Linear132 unless marked otherwise. The recurrence of StopOctal in Octal.lean starts from an empty heap, with neither a supplied history nor a custom initial prefix. NormalPlay.lean proves the value of a sum directly from the rules of play.

| File | Declarations and coverage |
|---|---|
| Frame132 | printed_code checks all 132 literal digits and the count 13. whole, unary, split_rule and bits recover the actual rules for every k. A, h, band, extra and g are the formulas. The ordinary low-column expression uses addition modulo 2, equivalent to XOR of the two bits. |
| Control132 | table certifies the direct mex for 0 through 351. h_mex and control extend it to all heaps. |
| Sites132 | site, place, g_exact constrain exact values and positions inside each band. |
| Low132, High132 | direct_avoid and split_avoid rule out a hit on the proposed mex, including a child of size 3 and equal halves. |
| Donors132, Exact132 | earlier supplies every tag in each lower band. present_zero and present_one fill the current band. predicted_mex, exact_word and family_formula prove the ordinary game formula for all k≥1 and n≥0. formula132 specializes it to k=1. |
| Periods132 | low_values, same_outcome, outcome_periods, control_periods and max_h. For any positive p, (N,p) is a valid tail pair exactly when N≥4 and 216 divides p. Four test positions 4,24,60,8 separate every nonzero shift modulo 216. |
| Growth132, Examples132 | count_classes, in_class, affine, growing, affine132, sharp132, distinguish132. For n>216k−12, shifting by 216k adds 4 exactly on the 16 high residues modulo 216. |
| Range132 | sparsity, no_split_bound, range_iff, two_heaps, higher, finite_level, running_max. The range for k≥1 is 0 through 6 together with all 4m and 4m+1 for m≥2. Any nimber is the value of two positive heaps. A game with no split is bounded by one plus the number of unary removals. |
| Main132 | paper132 combines central assertions for the 132-digit game. family_no_period, level_tail and fixed_sum prove that g_k is not eventually periodic but every level set and every fixed-list outcome probe is. linear132 gives the maximum bounds with k=1. |

## Arithmetic supplement

See ARITHMETIC.md for the explicit five-atom multiplication formula, its positive object syntax, translation of natural polynomial systems and the exact formalization boundary.

No claim is made about minimal code length or support, historical priority, or optimality of the formula. This package establishes the all-size game results, not just a numerical test.
