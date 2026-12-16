# Verification guide

Run these commands from the root of the distribution. The Python scripts use only the standard library and require Python 3.10 or later. Leave assertions enabled.

| Command | What it checks or builds |
| --- | --- |
| `sha256sum -c SHA256SUMS` | Files in the five research directories |
| `make check` | Finite calculations for all five papers |
| `make check-extended` | Longer sequences for G286 and G466 and a second circuit size |
| `make formal` | Five Lean projects using Lean 4.36.0 and its standard library |
| `make formal-core` | 42 modules and 94 axiom reports for the logarithmic examples and general bounds |
| `make papers` | Five papers in English and Japanese under `build/`. The English sources use pdfLaTeX and the Japanese sources use LuaLaTeX with LuaTeX-ja and the Harano Aji fonts. Install the packages listed in each preamble. |
| `make dist` | Finite checks, manifest verification, ZIP and SHA-256 under `dist/` |

For Japanese typesetting on Debian or Ubuntu, include both `texlive-luatex` and `texlive-lang-japanese`. The former supplies `luatexbase` and `luaotfload`.

To build one paper in both languages, run `make papers PAPERS=logarithmic-growth`, for example. Add `LANGUAGES=ja` or `LANGUAGES=en` to select a single language. PDF bytes can depend on the TeX installation and build date. The build leaves the distributed PDFs untouched.

## Lean proofs

Run `python3 -B verify.py` in any of the five proof directories below to check a single project. Counts include shared modules in each project.

| Project | Sources | Axiom reports | Scope |
| --- | ---: | ---: | --- |
| [One splitting digit](one-splitting-digit/formal/) | 270 | 1,683 | [Theorems 1 and 4](one-splitting-digit/formal/THEOREMS.md) under the stated machine model |
| [Logarithmic growth](logarithmic-growth/formal/) | 180 | 105 | [Two families and general bounds](logarithmic-growth/formal/THEOREMS.md) |
| [Logarithmic growth, Appendix C](logarithmic-growth/level-sets/formal/) | 5 | 14 | [Two level sets](logarithmic-growth/level-sets/formal/TwoSignals.lean) and integer bounds |
| [Three-heap arithmetic](linear-growth-132/formal/) | 23 | 156 | [All positive indices](linear-growth-132/formal/README.md) and [multiplication with five tests](linear-growth-132/formal/ARITHMETIC.md) |
| [Fixed-game EXPTIME](fixed-game-exptime/formal/) | 256 | 59 | [Fixed rules, exact coding and deterministic multitape bounds](fixed-game-exptime/formal/README.md) |

The first project uses a particular tape-machine model. The equivalence with other models of computation and the rewrite-game application are outside its scope. For the two bounded nonperiodic rows of Table 1 in the logarithmic paper, Lean uses different witnesses from the games in the text. Appendix C derives the real limit and logarithmic corrections on paper.

For three-heap arithmetic, Lean checks the translation of polynomial systems using unrestricted indices. The argument for two nonproportional indices, the complexity classification and the cited DPRM theorem are outside that proof. G350 has a paper proof. The fixed-game package uses Lean 4.36.0 to verify Theorem 1 (fixed rules) and Theorem 2 (exact coding). It includes the concrete interpreter and game, both EXPTIME-completeness proofs, and the separate exponential lower bound on a fixed progression of binary input lengths. The original single-tape statements are under [base/](fixed-game-exptime/formal/base/README.md); the combined replay also proves the statements for the deterministic multitape model defined there. The sparsity estimates are stated using integer powers. The separate [positive-rational-exponent lemma](fixed-game-exptime/formal/rational/Power.lean) is not counted in the table. These certificates do not verify separate publications.

From the repository root, run `(cd fixed-game-exptime/formal && python3 -B verify.py)` to replay the combined proof. For the base proof only, run `(cd fixed-game-exptime/formal/base && python3 -B verify.py)`. For the separate arithmetic lemma, run `(cd fixed-game-exptime/formal && lean -DwarningAsError=true rational/Power.lean)`. See the [proof guide](fixed-game-exptime/formal/README.md) to set `LEAN` when the executable is outside PATH.

## Finite calculations

- [One splitting digit](one-splitting-digit/en/anc/README.txt). Two calculations agree on all 11,662 columns at size 15. The extended test compares 16,483 columns at size 17. [Small examples](one-splitting-digit/en/anc/examples.py) play four games directly. The local checks of pair propagation, switches, sums and terminal ranks assume the background options established in the proof.
- [Sharp bounds](rank-two-periodicity/en/main.tex). [Block checks](rank-two-periodicity/check_blocks.py) verify the first 18 heaps, 32 cases in the block lemma, the residue calculations modulo 73 and every digit of [G630](rank-two-periodicity/game630.octal). Direct play agrees with the greedy recurrence and the interval formula through 2,338 positive heaps. [Appendix B](rank-two-periodicity/check_dyadic.py) checks separation and coverage modulo 210,000. The [small examples](rank-two-periodicity/verify.py) check periods eight and seven through 4,096 tokens. The infinite arguments, including the rank-two criterion, are proved on paper only.
- [Logarithmic growth](logarithmic-growth/en/anc/README.txt). The scripts compare both printed codes with the digit strings and check the tables and split restrictions. The extended test evaluates the recurrence through 14,000 at shift zero and 7,000 at shifts $P,2P,3P,5P$, with $P=40$ or $64$.
- [Three-heap arithmetic](linear-growth-132/verify.py). An [independent recurrence](linear-growth-132/independent/INDEPENDENT.md) checks 100,812 nonempty heaps across 15 games. [Arithmetic tests](linear-growth-132/independent/AFFINE_AUDIT.md) cover shifts and multiplication. For [G350](linear-growth-132/g350/verify.py), the two implementations compute through 4,096 and [6,200](linear-growth-132/g350/independent/INDEPENDENT.md).
- [Fixed-game EXPTIME](fixed-game-exptime/en/anc/README.txt). The scripts check the size-11 address certificate, the edits to the game and the binary coding. The proof of relabelling and the time inequalities extend the certificate to larger circuits.
