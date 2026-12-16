# Logarithmic growth and nonperiodic outcomes in finite octal games

## Lean 4.36.0 verification: two fixed codes, both infinite families and general consequences

See **THEOREMS.md** for the correspondence between the paper and the Lean
declarations, the exact finite inequalities, and the limits of this proof.
The scope includes the 286- and 466-digit games, both infinite shift
families of Sections 2–4 and the general consequences of Section 5.
Start with `PaperStatements.lean` for the direct, physical-coordinate formulas.
For Theorem 1(iii) and Section 4.1 see FixedFollower.lean (all levels
and all shifts), FixedSide.lean (any fixed finite impartial game with a
decreasing rank), and SparseLevels.lean (the density-zero observation).
The five-profile theorem is included in `Profile.lean`. See below for
the distinction between verifying profiles and verifying specific witnesses.

With Lean 4.36.0 installed and Python 3.9+, run this from the extracted
directory:

    python3 verify.py

If needed use `LEAN=/full/path/to/lean python3 verify.py` on a POSIX shell.
The verifier checks the file manifest, both printed octal strings, and the
compiler version, then copies only the source modules into a fresh temporary
build. No precompiled proof objects, network services, Lake dependencies,
external solvers, or Mathlib are required. The documented compiler is the
Linux x86-64 Lean 4.36.0 release, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Verification compiles the dependency graph in a fresh temporary directory.
Set LEAN_JOBS=1 for serial builds (default: two parallel compiler jobs).
On slower machines compilation of the full profile proof may take several
minutes. No additional work is needed to check the two shorter examples.

The verifier checks each named axiom report against the allowed set
`propext`, `Classical.choice`, `Quot.sound`. Some theorems use only a subset.
The expected result is 180 Lean sources and 105 axiom reports.
The exact reports are in replay.txt. SHA256SUMS excludes itself and the
recorded log. All finite tabulations used as proof steps are reduced in the
kernel. The separate textual examples in the paper are not additional axioms.

## Why the discrepancy argument differs from the paper

Write e for a discrepancy, K for the maximum removal and p for the
background period. A background option using at least one matching heap can
be transferred along its residue class. There are only finitely many target
labels at or below the background mex, so whenever such a transfer is
possible a witness of bounded lag suffices.

Assume that e has neither a nearby earlier discrepancy nor two distinct
earlier discrepancies whose sum is within a fixed additive constant below e.
If the actual value is too large, transfer the option equal to the background
to e−p; in the equal-split case, use e−2p instead. If it is too small, seek
that missing option at both e−p and e−(K+2)p. A transferable option would
also occur at e. Otherwise, each reference heap must be the result of an
equal split into discrepant heaps. Their common child sizes must coincide:
different sizes would supply the two forbidden earlier discrepancies.
But the two reference heaps are more than K apart, impossible with the same
child sizes. This proves a local Fibonacci bound directly. The argument
also works when splitting without removal is allowed.

# Finite octal games: the five possible profiles

The classification theorem is `StopOctal.Profile.five` in `Profile.lean`.
For Boolean flags in the order (eventual periodicity of Grundy values,
boundedness of Grundy values, eventual periodicity of one-heap losses),
an ordinary finite octal code realizes the flags if and only if a true
first flag implies both remaining flags. Every code is a finite list of
octal digits after the point. Play is normal, from the usual empty
position, with positive removals, positive split parts and equal splits
allowed. No clipping of values or prescribed initial history is used.

| Grundy EP | Bounded | Loss EP | Witness | Lean declaration in StopOctal.Profile |
|---|---|---|---|---|
| yes | yes | yes | 0.3, value n mod 2 | row_yes |
| no | yes | yes | t+1 in the family below | adjacent |
| no | yes | no | t in the same family | adjacent |
| no | no | yes | G466 | row466 |
| no | no | no | G286 | row286 |

`adjacent` proves more than mere existence: there are a finite prefix u
and a positive integer M such that with P = 1310720 M, arbitrarily large
adjacent **parameters** t and t+1 give the two bounded nonperiodic rows
using codes 0.u followed by tP or (t+1)P zero digits and then a final 2.
For every parameter the only splitting amount is 77225 and the maximum
Grundy value is exactly 529. When the loss word is eventually periodic,
its least eventual period is P. See `One17.Facts` for the precise conditions. The parameter is not the heap size.

The two bounded nonperiodic rows have alternative witnesses in this
archive. This is **not** a formalization of the moving-final-4 examples
H₀ and H₂ of the companion manuscript. The other three witnesses are the
article's own codes. The separate declarations row286_family and row466_family cover all
allowed shifts as well.
