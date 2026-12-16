# Fixed finite octal games: verified EXPTIME and exact coding

Lean 4.36.0 with the standard library only. This is a source-only certificate for the fixed-game paper. Run `python3 -B verify.py` (set `LEAN` to a Lean 4.36.0 executable if needed). The verifier checks every SHA-256, copies the sources into a fresh directory, rebuilds with warnings as errors, and reports the dependencies on axioms of the named statements. It uses no downloaded mathematical libraries.

## Main theorem

`FixedOctal.Board.fixed_EXPTIME_guarded` in `XCompleteGuarded.lean` is unconditional. For each desired integer reciprocal precision it constructs actual finite normal-play octal rules (splitting into two positive parts, including equal parts), precisely one splitting permission at a pure digit 4, exact maximum single-heap Grundy value 14, a fixed ultimately periodic split-free comparison, an all-interval sparsity bound, and completeness of both canonical binary Win and Lose under deterministic logspace reductions. The membership upper bound is single exponential in binary input length. `Mass.LengthBound` gives a fixed arithmetic progression and a separate exponential lower bound on a hard input at each sufficiently large admissible length, covering winner, loser, and exact Grundy value. `XDPGuarded` uses the finite verifier from `XMassGuarded` that rejects malformed machine descriptions in the auxiliary language; both final game languages separately reject noncanonical binary words.

Sparsity is expressed without real-number libraries: if `D` distinct exceptions lie in an interval of `N>0` integers, `D^r ≤ 4^r*N` for an integer `r=6c>0` as large as requested. This implies the manuscript's `O(N^ε)` for any positive real ε by choosing `1/r≤ε`. It is the stricter constant 4 form of the paper's exact-coding bound.

The theorem `FixedOctal.Board.unified` in `ShortUnified.lean` links both principal results to a single concrete prefix family; the source language is selected through its affine final move rather than swapping to a different base witness.

## Implementation correspondence

The [English manuscript](../../en/main.tex) and [Japanese manuscript](../../ja/main.tex) specify the interpreter and octal prefix by construction. The [repository manifest](../../../SHA256SUMS) lists the SHA-256 digests of both files.

Lean verifies one concrete implementation of this construction, including the locations of the marks, the mex conditions and the encoding of words as heap sizes. It makes no claim of bitwise agreement with an independently chosen machine table or octal prefix.

The time bounds in this directory apply to deterministic single-tape machines. The reductions use a read-only input tape, one work tape and a write-only output tape. The [multitape proof](../README.md) gives the simulation overhead explicitly. The lower bound remains exponential, although the factor `2^(b*m-1)` depends on the machine model.

## 日本語

`XCompleteGuarded.lean` の `FixedOctal.Board.fixed_EXPTIME_guarded` が固定ゲームの主定理です。通常ルールの実際の有限8進ゲーム（等分割を許す）に対し、一箇所だけ純粋な分割桁4、最大Grundy値は厳密に14、勝ち・負けの両方が対数領域帰着でEXPTIME完全であることを、仮定なしで検証します。勝敗の判定と Grundy 値の計算については、入力長の等差数列を一つ固定し、その数列に属する十分大きな各入力長で指数時間の下界を示しています。有限区間内の変更数は実数の冪を持ち込まず、整数不等式 `D^r ≤ 4^r*N` で検証します。補助言語は不正な機械記述を拒否し、ゲーム側も先頭ゼロなど正規形でない二進入力を別に拒否します。

論文中の有限万能機械について、その仕様を満たす一つの具体的実装を構成しています。別に指定された機械表や巨大な8進桁の実物とのバイト一致を主張するものではありません。時間下界はここで定義した有限単一テープ機械、対数領域は読取専用入力・作業テープ・書出専用出力のモデルです。別のモデルでは多項式シミュレーションによる時間指数の調整が必要です。

## Entry points

| Paper component | Lean entry point |
| --- | --- |
| Finite physical address/mex compiler | `FixedOctal.Board.compiledPort`, `exact_of_run`, `compiled_maximum` |
| Program recognition and bounded interpretation | `FixedOctal.Decode.valid_description`, `FixedOctal.Universal.checked_selections` |
| All-heap exact 4/0 and disagreement | `FixedOctal.Port.probe`, `exact_words` |
| Full fixed-game complexity + exponential lower | `FixedOctal.Board.fixed_EXPTIME_guarded` |
| Fixed universal prefix (all E languages), affine last digit and controls | `FixedOctal.Board.exact_coding`, `FixedOctal.Board.unified` |
| E completeness via injective linear-length logspace reductions | `FixedOctal.Mass.Agrees.linear_complete` |
| All-interval sparsity | `FixedOctal.interval_integer` |
| Finite-exception iff eventual periodicity | `FixedOctal.exact_finite_words` |
| Regularity iff the encoded language is regular | `FixedOctal.FiniteRead.regular_iff` |
| Reverse logspace for nontrivial languages | `FixedOctal.Board.selected_mutual` |
| Converse inclusion for fixed block-coded languages | `FixedOctal.FixedCode.converse` |
| True exception count and time in that measure | `FixedOctal.Universal.checked_count_exists`, `FixedOctal.cylinder_density` |
