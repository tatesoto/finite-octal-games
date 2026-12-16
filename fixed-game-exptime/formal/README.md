# Deterministic multitape extension for the fixed octal game
# 固定8進ゲームの決定性多テープ機械への拡張

## 再検証

Lean 4.36.0 と Python 3 を用意し、このディレクトリで次のコマンドを実行してください。Lean の標準ライブラリだけを使います。

```sh
python3 -B verify.py
```

Lean が検索パスにない場合は環境変数 `LEAN` に実行ファイルの絶対パスを指定します。並列度は `LEAN_JOBS` で指定でき、既定は 2 です。検証プログラムは SHA-256 を照合し、新しい一時ディレクトリで全ソースをコンパイルします。警告はエラーとして扱います。公理監査で許すのは `propext`、`Classical.choice`、`Quot.sound` のみです。

[`base/`](base/README.md) では、単一テープ機械について計算量の上界と下界を証明しています。このディレクトリでは、テープが有限本あり、各テープが両方向に無限に延びる決定性多テープ機械でも同じ計算量クラスが得られることを示し、シミュレーションに伴う時間下界の指数の変化を求めます。

## 結論と範囲

最終定理は `ShortMultiUnified.lean` の `FixedOctal.Multi.unified` です。ゲーム族の接頭辞を一つ固定した後、多テープ機械で判定できる任意の E 言語について、最後の単独除去桁の位置を変えるだけで、比較ゲームと勝敗が異なる山の集合をその言語の符号化像にできます。逆方向は `FixedOctal.Multi.converse` です。

任意の正整数 k と下限 q を指定すると、この族の中に幅パラメータ c ≥ q を持つ以下のゲームが存在します。**ゲームを選んでから**入力、還元元の言語、判定器を量化します。

- 山の大きさを標準的な二進表記で与えると、勝ちの判定も負けの判定も決定性多テープ機械に関して EXPTIME 完全です。還元は単射・対数領域で、E の任意の言語に対しては出力長が厳密に A + Bn（B > 0）になります。0 の表現は 1 文字の 0 で、空語や余分な先頭ゼロを持つ入力は両方の言語で拒否します。
- 十分大きな各 m ごとに、長さ n = |bin(21J)| + 6c(m+2) の正規入力 w があり、その一山の Grundy 値は 0 または 4 です。0 と 4 を区別できる指定された出力関数を、指定された機械がこの入力について正しく報告するなら、そのステップ数 t は同時に下の三式を満たします。入力は機械・出力関数・m に依存してよく、全長での下界とは主張しません。

```text
t > 2^floor(n/(24c)),    t > 2^(km-2),    D(H)^k < 2^(5k+2) t.
```

区間あたりの変更数については、任意の正の有理数 u/v に対し、精度 q を v 以上に選べば D^v ≤ 4^v N^u となります。この算術補題だけを独立に確認するには `lean -DwarningAsError=true rational/Power.lean` を実行してください。上記の本体の検証（256 ソース、59 件の公理監査）とは別です。

ここで H は w の二進値、D(H) は 0 から H まで（両端を含む）で実際に勝敗が変わる山の個数です。形式的な比較対象は分割と末尾桁をともに削除したゲームです。`LiteralEdits.controls` により、分割だけを削除した比較ゲームの勝敗も全山で同じです。k を変えると選択したゲームは変わり得ます。

## Verification and proof structure

Run `python3 -B verify.py` from this directory with Lean 4.36.0 and Python 3. Only the Lean standard library is required. Set `LEAN` to the absolute path of the executable if needed. `LEAN_JOBS` sets the number of parallel jobs (default 2).

The verifier checks the digest of [`base/SHA256SUMS`](base/SHA256SUMS) and the files listed in both manifests. It compiles the [single-tape proofs](base/README.md) and the multitape proofs together in a fresh directory, treating warnings as errors. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. For a manual build, place the Lean sources from both directories in a single directory and build `MultiAudit` with its dependencies.

| Source | Content in namespace `FixedOctal.Multi` |
|---|---|
| `ShortMulti` | Finite, deterministic, two-way multitape machine. All tapes read, write and move simultaneously. One initially holds the binary input; the others are blank. A physical column stores offsets −1−j and j relative to each head. |
| `ShortSweep` | An outward sweep pushes the growing halves and a return sweep pops the shrinking halves. The represented strip grows from r to r+1 in exactly 2r+3 steps. |
| `ShortSolo` | One setup step, then an exact clock `slow m t = 1+t(2 max(1,m)+t+2)` for every finite run of t steps on m input bits. The control is compiled to the base's finite binary machine. No halting or time assumption is imposed on the machine. |
| `ShortClasses` | The reverse embedding has no overhead. `e_iff` and `exp_iff` prove both class equalities on all Boolean-valued binary-word functions. `progression_slow` explicitly adjusts the exponents for hard lengths. |
| `ShortMultiGame` | `fixed_game`, `one_prefix`, `converse` and hardness transfer. The logspace transducer is exactly the base model, not a new transducer axiom. |
| `ShortMultiUnified` | `unified` uses the very same family as `Board.unified` and, at a guarded specialization, the same game for both complete languages, positive-slope affine output lengths on E, and both kinds of lower bound. |
| `MultiAudit` | Imports the base audit and the multitape theorem; prints dependencies for 36 extension declarations. |

For arbitrary k > 0 choose the guarded diagonal clock with exponent 2k before fixing the game. Its one-tape budget is 2^(2km−1). On the indicated progression of input lengths the quadratic simulation maps any successful report in at most 2^(km−2) multitape steps inside that budget, for all sufficiently large m. The same hard input w therefore satisfies all three displayed inequalities. The last uses the interval bound and D(H) ≤ 2^(m+5), where H is the binary value of w and D(H) counts actual changed outcomes through H inclusive. The hard input may depend on the tested machine, terminal observer and m. The assertion is for a progression, not for every binary length; the chosen game may depend on k. The proof transfers the exponential scale and does not assert that a model change preserves the one-tape time constants.

For any real ε > 0 choose a positive integer q with 1/q ≤ ε. The integer sparsity estimate for all intervals of length N > 0 is D^(6c) ≤ 4^(6c)N, where c ≥ q. Taking positive roots gives D ≤ 4N^ε. This last interpretation over the reals is elementary and is separate from the integer Lean statements.

The optional `rational/Power.lean` is a separate, standalone arithmetic check, not part of the main run's 256 sources and 59 axiom reports. Run `lean -DwarningAsError=true rational/Power.lean` to verify the integer-power version for an arbitrary positive rational exponent u/v: choose q ≥ v in the main theorem and apply `FixedOctal.Multi.rational` with r = 6c. This gives D^v ≤ 4^v N^u. The main replay log and the separate arithmetic log are supplied as `REPLAY.txt` and `RATIONAL.txt`.

