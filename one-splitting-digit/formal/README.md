# One splitting digit: a universal progression of finite octal games

## What is proved

Read **MovingUniversalLine.lean** first.

* **Moving.AddressBook.joint_normal**: there exists one fixed finite prefix and one fixed arithmetic progression of positions of a sole split digit 4. On its affine subprogressions, the possible triples of input predicates are exactly

      eventual periodicity of the Grundy sequence     A in Σ⁰₁
      boundedness of the Grundy sequence              B in Σ⁰₂
      eventual periodicity of one-heap losses         D in Σ⁰₂
      compatibility                                  A ⊆ B ∩ D.

  Loss is recursively defined on the actual positions and legal moves. Only the position of the last digit varies, not the prefix or the starting condition.
* **Moving.AddressBook.universal_line** gives the quantitative realization and further conclusions on the same progression. In particular the prefix without the split attains maximum 5, and substituting 5, 6 or 7 for the final 4 preserves the whole Grundy sequence.
* **Moving.AddressBook.universal_board** is the full construction, including the common source and the proof that the explicit board passes all move tests. Its conclusions include **MarkCheck**, **Checks**, **Specification**, **Physical**, **Implements** and **Feed.Conclusions**, not implications assuming them. Earlier modules retain intermediate lemmas with hypotheses, and their comments describe the proof stage of the individual file only.

The simulation has two output counts u and v. On each input, the Grundy sequence is eventually periodic exactly on halting and its supremum is 49+4u. From an affine cutoff, its one-heap loss word differs from a fixed periodic reference at exactly v positions, all erasures. Here counts may be infinite. The least periods, the admissible numerical profiles, the sparse-window estimate, related onset results and the distinct two-heap loss-row count are detailed in THEOREMS.md.

## Replay

From the extracted directory, with Lean 4.36.0 and Python 3.9 or later installed:

    sha256sum -c SHA256SUMS
    python3 -B verify.py

You can also set LEAN to the absolute path of the Lean executable. LEAN_JOBS=1 gives a serial replay; the default is two workers. The verifier loads every local module from source into a new temporary directory, treats compiler warnings as errors and checks the axiom reports in Verify.lean. It requires no mathlib, network access or precompiled local objects. The expected final line is:

    PASS 270 source files, 1683 axiom checks.

The supplied replay.txt is a record of a clean run. The only permitted axiom dependencies are propext, Classical.choice and Quot.sound. Replay checks the formal propositions, not that every sentence of another document is their exact translation.
