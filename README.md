# Periodicity and computation in finite octal games

Yuya Yokouchi

**The author is checking the results. None of the five manuscripts has been peer reviewed.**

[日本語版の論文と解説](README.ja.md) · [Verification guide](VERIFICATION.md) · [BibTeX](papers.bib)

Download the papers and verification materials from the [CC0 edition on GitHub Releases](https://github.com/tatesoto/finite-octal-games/releases/tag/2026-12-18-cc0).

Two players take turns removing a permitted number of tokens from one heap. The player who cannot move loses. With finitely many removal amounts and no splitting, the winners for heaps of size $1,2,3,\ldots$ eventually repeat in a cycle.

**What changes if a player who takes exactly $r$ tokens may split the remainder into any two nonempty heaps?**

| Input | Question | Result |
| --- | --- | --- |
| The removal amount $r$ for a split | Do the one-heap outcomes eventually repeat? | [Undecidable](one-splitting-digit/en/one-splitting-digit-en.pdf) for a suitable fixed choice of all other moves |
| One heap size in binary | Can the first player win? | [EXPTIME-complete](fixed-game-exptime/en/fixed-game-exptime-en.pdf) for a fixed game, including the choice of $r$ |

Every individual position can be solved by working up from smaller heaps. The two questions concern the long-term behavior of the resulting sequence and the time needed to compute a single entry.

In an octal game, one digit for each removal amount records which moves may take the whole heap, leave one heap or leave two. Write $g(n)$ for the Grundy value of a heap of size $n$. The first player loses on a single heap if $g(n)=0$ and on a pair if $g(n)=g(m)$.

## Papers

### [Periodicity and boundedness in finite octal games with one splitting digit](one-splitting-digit/en/one-splitting-digit-en.pdf)

[日本語 PDF](one-splitting-digit/ja/one-splitting-digit-ja.pdf)

Guy conjectured that the Grundy values of every finite octal game eventually repeat in a cycle. [Eggimann and Grigoruk](https://hexagonmath.org/2612.02164v1) report a bounded counterexample and [Gu](https://zenodo.org/records/25230944) gives an unbounded one.

#### Which combinations occur?

If the Grundy values are ultimately periodic, they are bounded and the one-heap outcomes are ultimately periodic. **All five combinations allowed by these implications occur.**

| Ultimately periodic values | Bounded values | Ultimately periodic one-heap outcomes | Example (Thm. 1) |
| :---: | :---: | :---: | :---: |
| ○ | ○ | ○ | $0.U$ |
| × | ○ | ○ | $H_0$ |
| × | ○ | × | $H_2$ |
| × | × | ○ | $H_1$ |
| × | × | × | $H_3$ |

○ holds · × fails

The game $0.U$ in the first row has no splits. Adding one splitting rule and varying only the number of tokens removed before the split gives all four remaining rows.

How many distinct values recur infinitely often in $H_0$ and $H_2$? At least four in each. [The rank-two criterion](rank-two-periodicity/en/rank-two-periodicity-en.pdf) implies that in any finite octal game, if at most three distinct values occur from some point onward, the sequence is ultimately periodic.

Theorem 1 has a stronger consequence. Take any computable family of finite octal games indexed by $x$. One common list of nonsplitting moves suffices to reproduce all three answers at every $x$. For each family we need only choose constants $a,b$ and allow splitting after removing $r=ax+b$ tokens.

#### How hard are the three decision problems?

The one-heap outcome records just one bit of information about each Grundy value, namely whether it is zero. Yet **deciding ultimate periodicity is harder for the outcomes than for the full sequence of Grundy values.**

For each problem in the family constructed in Theorem 1, the only input is the number $r$ of tokens removed before splitting.

| Decision problem | Arithmetical hierarchy | Decidable with a halting oracle? |
| --- | :---: | :---: |
| Ultimate periodicity of Grundy values | $\Sigma^0_1$-complete | ○ |
| Boundedness of Grundy values | $\Sigma^0_2$-complete | × |
| Ultimate periodicity of one-heap outcomes | $\Sigma^0_2$-complete | × |

All three problems are undecidable. Even with unlimited access to an oracle that answers whether a given program halts, only the first becomes decidable.

[Long](https://hexagonmath.org/2612.02207v1) proved the $\Sigma^0_1$-completeness result in the first row using several splitting digits. We show that **all three completeness results hold in a single family with just one splitting digit**.

Theorem 2 treats binary rewrite games. Theorem 4 classifies the attainable maxima and counts of exceptional outcomes.

### [Sharp bounds for nonperiodic nim-sequences in finite octal games](rank-two-periodicity/en/rank-two-periodicity-en.pdf)

[日本語 PDF](rank-two-periodicity/ja/rank-two-periodicity-ja.pdf) · [TeX](rank-two-periodicity/en/main.tex) · [630-digit code](rank-two-periodicity/game630.octal) · [Finite checks](rank-two-periodicity/check_blocks.py)

If the only Grundy values are $0,1,2,3$, the sequence must eventually repeat. **Replace 3 by 4 and even the winners can fail to repeat.** In our 630-digit game all four values $0,1,2,4$ recur infinitely often.

| For a bounded nim-sequence that is not ultimately periodic | Minimum |
| --- | :---: |
| Number of distinct values occurring infinitely often | 4 |
| Limit superior of the Grundy values | 4 |

The same game attains both minima. The lower bounds follow from a periodicity criterion. If the vectors $g(n+2)\oplus g(n)$ eventually lie in a common two-dimensional subspace over $\mathbb F_2$, the sequence is ultimately periodic. This covers any three tail values. Appendix A gives a direct proof for three values, and Appendix B constructs a second game attaining both minima.

### [Logarithmic growth and nonperiodic outcomes in finite octal games](logarithmic-growth/en/logarithmic-growth-en.pdf)

[日本語 PDF](logarithmic-growth/ja/logarithmic-growth-ja.pdf)

In G466 the Grundy values are unbounded. Removing both splitting rules brings the maximum down to five and **preserves the winner at every single heap size**. Removing either rule alone turns a loss at size 862 into a win.

In G286 and G466 the values differ from a periodic sequence at only $\Theta(\log N)$ of the first $N$ indices. This is the smallest possible order for infinitely many discrepancies in a finite octal game. Adding a fixed position exposes nonperiodic outcomes for exactly two values of that position, 0 and 1 in G286 or 2 and 3 in G466. Appendix C shows why two is the minimum when the values are unbounded and agree with a periodic sequence on arbitrarily long intervals.

### [One splitting digit and three-heap arithmetic in finite octal games](linear-growth-132/en/linear-growth-132-en.pdf)

[日本語 PDF](linear-growth-132/ja/linear-growth-132-ja.pdf)

In G132, allowing a split after removing 129 tokens changes the values of the pair $(202,154)$ from $(5,5)$ to $(6,5)$ and turns a loss into a win. Let the split remove $216k-87$ tokens, so $k=1$ gives G132. On one progression of heap sizes the quotient on division by $k$ appears in the Grundy value.

$$g_k(216x+94)=4(1+\lfloor x/k\rfloor).$$

Can we choose $k$ and the heap sizes to satisfy a list of additive equations and tests for losing triples? With the same index $k$ throughout, this is decidable. Letting each test use $k$ or $k+1$ makes it possible to express multiplication, and satisfiability becomes undecidable. With at most two heaps per test, both indices can be used and the problem remains decidable. Appendix C gives G350, with three values in each high band.

#### A 132-digit counterexample to Guy’s conjecture

Here is the [octal code for G132](linear-growth-132/linear132.octal) ($k=1$), with 44 digits per line after the point.

```text
0.10003020200200200000001000000000000000000020
  20000000000000000000000000000000000000020000
  00000000000000000002000000000000000000004002
```

The `4` in the final `4002` is the only splitting digit. A player may split the remainder into two heaps only after taking 129 tokens.

Starting at 94 tokens and adding 216 at a time gives Grundy values $4,8,12,16,\ldots$. We [prove](linear-growth-132/en/linear-growth-132-en.pdf) that for every integer $x\ge 0$,

$$g(94+216x)=4(x+1).$$

An ultimately periodic sequence is bounded, so these values rule out every eventual period.

Changing that `4` to `0` brings the maximum Grundy value down to five. Yet **the winner stays the same at every single heap size**. In both games the one-heap outcomes repeat with period 216 from size 4 onward.

### [EXPTIME-complete winner prediction in a fixed octal game with one splitting digit](fixed-game-exptime/en/fixed-game-exptime-en.pdf)

[日本語 PDF](fixed-game-exptime/ja/fixed-game-exptime-ja.pdf)

For a single fixed game with maximum Grundy value 14, every deterministic solver takes $2^{\Omega(n)}$ time on some input of each sufficiently large bit length $n$ in a fixed arithmetic progression.

A finite automaton gives the split-free outcome. It remains to decide whether splitting changes the winner at the given heap size. For any $\epsilon>0$ we can choose the game so that every interval of $N$ sizes contains only $O(N^\epsilon)$ such exceptions. Theorem 2 identifies exactly which languages can occur as exception sets when we replace the two bits by distinct blocks of equal length and add fixed end strings, with the prefix starting in 1. They are the languages decidable in time $2^{O(m)}$ on inputs of length $m$.

[Lean 4.36.0 proofs of the fixed-game theorem and exact coding](fixed-game-exptime/formal/base/README.md), including [the deterministic multitape extension](fixed-game-exptime/formal/README.md).

## Explicit codes

The G286, G466 and G630 files include the leading `0.`. The G132 and G350 files contain only the digits after the point. In each case the first digit after the point specifies the moves that remove one token.

| Digits after the point | Tokens removed before a split | Maximum through $N$ | Least eventual outcome period |
| --- | --- | --- | --- |
| [G630](rank-two-periodicity/game630.octal) | 6, 54, 150, 246, 262, 358, 438, 486, 518, 534, 566, 630 | 4 for $N\ge 21$ | None |
| [G286](logarithmic-growth/en/anc/game286.octal) | 107, 115 | $4\log_2 N+O(1)$ | None |
| [G466](logarithmic-growth/en/anc/game466.octal) | 199, 203 | $4\log_2 N+O(1)$ | 64 |
| [G132](linear-growth-132/linear132.octal) | 129 | $N/54+O(1)$ | 216 |
| [G350](linear-growth-132/g350/linear350.octal) | 179 | $N/56+O(1)$ | 224 |

All five papers include English and Japanese TeX sources and PDFs. The [verification guide](VERIFICATION.md) describes the Python checks, Lean proofs and build commands.

## Use of generative AI

The author used ChatGPT 6.3 Astra to develop the constructions and proofs, draft the manuscripts, write verification code, check the calculations and critically review the arguments. The author takes responsibility for the results and their presentation.

## Public domain dedication

Yuya Yokouchi dedicates the papers, documentation, Lean proofs, code and verification materials to the public domain under [CC0 1.0 Universal](LICENSES/CC0-1.0.txt) to the extent he holds the relevant rights. See [LICENSE](LICENSE) for the scope and third-party terms.
