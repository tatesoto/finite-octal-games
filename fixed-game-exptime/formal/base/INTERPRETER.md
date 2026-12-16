# Clocked finite interpreter and exact target language

This module family uses the ordinary deterministic single-tape binary-input
Turing model. `Standard.Decider` is a literal finite transition table. A
running-time claim is `Standard.Life D w bit T`, which checks a reached
configuration, the halting transition test and its output bit with at most
`T` actual transitions.  `E` is deterministic time `2^(C*(m+1))` and
`EXP` is deterministic time `2^(C*(m+1)^d)` for fixed constants.  No
unbounded-instruction or evaluator is treated as an individual time step.

| Source | Verified role |
|---|---|
| `XTimeBase`, `XTimeBlocks`, `XCostRun` | Elementary operations and timed register compiler, actual single-head transitions with origin termination. |
| `XCodecTimed`, `XCodecTable`, `XCodecCanonical`, `XCodecInverse` | Binary transition-table syntax, bounded parser, indexed row lookup for every genuine machine, and validity iff a word is the exact encoding of a finite machine. |
| `XUniversalMachine`, `XUniversalCorrect` | Program-independent interpreter using two finite unary-encoded tape halves. A simulated step updates the exact symbolic configuration. The full evaluation has a polynomial overhead in encoded name/input/step bound. |
| `XBitCursor`, `XParseCPU` | Finite control for a moving cursor on a genuine read-only input track; converts each ideal parser instruction into finitely many one-head steps with a global time bound. |
| `XStackOrigin` | Generic source-code-to-machine extraction retaining its time scale and output at tape origin. |
| `ShortParseTime`, `ShortCPUJoin`, `ShortAbsorb`, `ShortSeen` | Parse packed initial tape; join decoder and interpreter on one tape; absorbing terminal answer; selection by the actual finite uniform tape observation circuit. |
| `XClockedPoly` | A fixed finite circuit for any fixed E evaluation, for arbitrarily large radix. |
| `XMassGuarded` | The guarded diagonal target; the 11 branch checks the exact machine grammar before taking the complement. A malformed machine is not an automatic positive instance. |
| `XFixedCodeConverse` | E upper bound for the inverse image of game-outcome disagreement under arbitrary fixed binary block morphisms and fixed framing. |

`Verify.lean` prints the principal theorem dependencies. It is
not the main game-theoretic theorem: the final board uses the physical mex
compiler and exact interval certificates, and the distinct reduction and
all-length lower-bound files use the standard read-only-input logspace
model. For a single common prefix realizing **all** E languages, the wider
parser and valuation-based tokenizer in `FixedOctal.Dial.all_E` (defined in `ShortDialSelect.lean`) replace
the one-language specialization. All code in this note is Lean 4.36.0.

