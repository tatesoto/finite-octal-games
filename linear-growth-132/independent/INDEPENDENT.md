# Independent audit: a fixed family, moving probes, and arithmetic

The mathematical check below is independent of the program that found the examples. Run python3 -B verify_family.py without -O. The numerical replay checks 100,812 nonempty heaps in 15 finite games and 800 heaps without a split, then probes, distinguishing totals, arithmetic identities and a parameter separation. The proofs, not those finite ranges, justify general statements. No code-length optimality, priority or formalization is asserted.

## 1. Game and all-size check

Play is ordinary normal play, starting with nim-value 0 at the empty heap. Take-all amounts: 1,5,23. Unary amounts: 5,7,9,12,15,43,45,84,108,132. Fix an integer k≥1, put P=216k and M=18k−7, and add the one splitting amount d=P−87=12M−3 with every positive split legal, including equal parts. Thus there are 13 nonzero digits, the last at max(132,d). Let g_k denote this sequence and h the no-split one.

Write n=12t+r with 1≤r≤12. Apart from h(3)=0 and columns 10,12, h(n) is the parity of r plus twice the XOR of t mod 2 and [r∈{3,8}]. In columns 10,12 it is A[t mod 18], where

    A=(2,0,2,4,0,2,0,4,2,0,2,4,5,4,0,4,5,4).

The first 48 positions are the four rows 100010121212, 321232303030, 103010121212 and 321232303434. Above 48 the odd steps 7,43 offer both opposite-parity low values except in columns 5,7, where steps 9,45 and 5,15 respectively do the same. Other odd steps miss the proposed target. The even steps remove 1,7,9 or 11 rows, toggling bit 1 outside the special columns, except that reaching 3 is harmless at odd targets. Inside the special columns taking the least unrepresented element of 0,2,4,5,... among the four earlier row values at those lags (ignoring nonexistent rows) gives A, as checked on rows 4,...,28, the last 18 covering a full cycle. This proves h by induction.

The proposed formula is g_k(n)=h(n) for h(n)<4, and otherwise

    g_k(n)=h(n)+4 max(0,floor((n−94)/P))+[n=P−14 or n=P−12].

Call a value ≥4 high, with band b=floor(g_k/4) and tag g_k mod 4. For b≥1, its high positions are exactly (b−1)P+216i+B for 0≤i<k, plus 46,48 in band 1 alone. Here

    B={94,96,142,144,154,156,166,168,190,192,202,204,214,216,262,264}.

The tags are 0 in odd rows t and 1 in even rows, except that row M+5 has tag 2. Prove the formula by induction on n. Direct options have unchanged values whenever below four, so they supply all necessary low values and do not give a low target.

In a low-low split the XOR has the opposite parity to n unless a child is 3. In that case the remaining size is y=n−12M. For y≥4, h(y)=h(n−132) by periodicity, so any low option obtained is already supplied by the direct step 132. For y=1,2,3 the parent values are 3,2,1 versus options 1,0,0. Different bands give high XOR. A split into two children of the same positive band has parent column 5,7 or 9 with row t₁+t₂+M+1. Since M is odd, parent value 1 or 3 depends only on whether the row sum is even or odd. Tag XOR 1 requires tags 0,1 and an odd row sum; tag XOR 3 requires 1,2 and an even row sum. Thus no split gives a low target.

At high targets, parity excludes two high children. The band of any high option is the band of its unique high child. For donors in the target band, direct high steps change row parity and thus change tag. Every positive tag target has a tag-zero donor one row earlier. A within-band split needs row separation at least M. In band 1 this allows only target rows M+4,M+5,M+6,M+10 with donors from rows 3 or 7; in another band only its last pair and first pair can combine. To see this, in local rows the band ranges from 7 through 18k+3=M+10, with next row after 7 equal to 11; in band 1 also allow 3. In every case the donor has tag 0 and the other child is odd of size at least 13. The target has even tag, so there is no collision. For the exceptional tag 2, the row-3 alternatives have partners 25,27 or 27,29, giving tag 1 among the options.

Finally, at any target (b−1)P+c in band b≥2, use the pair of offsets 94,96 (tag 0) and the pair 154,156 (tag 1) in each band b−z, 1≤z<b. The partners have sizes (z−1)P+c−e+87≥25 for donor offset e; within each pair they lie in columns 1 and 3 or 3 and 5 of the same row. Their values are 1 and 3, in some order. Both pairs supply all four tags, completing the induction.

## 2. Probes

Clipping at four yields exactly the same sequence for all k, including h. Each fixed higher value occurs finitely often in each g_k. Thus one heap plus any fixed finite impartial position of index-independent value has, across all finite k, a common 216-periodic outcome tail for that probe, not necessarily a uniform onset. A fixed probe of value 4 or 5 distinguishes h at arbitrarily late heaps, since 4 and 5 recur in h. A probe of value at least 6 does not. The running maximum for g_k is N/(54k)+O(1); only 16 classes per 216 grow.

For e≥1 consider the two heaps n,n+216e. Ignore a finite prefix. Their sum is winning exactly at n=216q+c, c∈B, for which floor(q/k)<floor((q+e)/k). This follows by comparison of the tags and bands. The density is (2/27)min(1,e/k). For e<k, one period consists of e consecutive active 216-blocks and k−e inactive blocks. The gap from the final active position to the next first active one, 216(k−e)+46, is the unique largest gap per period 216k, proving minimality. For e≥k, the word with period 216 has 16 ones per period, excluding period 72, and its residues 0 and 108 differ, excluding 108. Every smaller possible eventual period would reduce by gcd with the displayed period.

For k<l, also allowing l=∞ to mean h, the first changed heap is N=P−14. The only changes before N+108 are N,N+2, switching 5 to 6. At N+108 the change is 4 to 8. Two changed heaps already cost more than N+154. A single change at N or N+2 requires another heap of value 5 or 6 to distinguish the two-heap outcomes; this costs at least 154. A change at or after N+108 requires another high heap of cost at least 46. The pair N,154 attains N+154. With arbitrarily many heaps one still needs another high heap (XOR of low values is low). Cost 46 by itself yields value 4, so at least N+47 is necessary. Heaps N,46,1 attain it. Thus these are the exact minima for at most two and at most r≥3 heaps, respectively, not necessarily for exactly r positive heaps.

## 3. Arithmetic relations

Let P_r(k,n₁,...,nᵣ) assert a zero XOR. Work over nonnegative integers with addition, order and 0,1; k is positive. All witnesses can use positive physical heap sizes.

For fixed k, the preceding piecewise-affine graph is Presburger definable. Binary synchronized encodings recognize it and XOR. Finite Boolean operations and projections therefore decide first-order statements about any fixed arities. P₂ uses equality and is Presburger definable. P₃ is not: at heap a(t)=216k(t−1)+94 the value is 4t for t≥1. On a(t),a(t+1),a(2t+1) the loss condition is t XOR (t+1)=2t+1, equivalent to t+1 being a power of two. This slice is not ultimately periodic.

If k is a variable, P₂ and its complement are existentially definable in addition and divisibility. For two high heaps choose for each the unique multiple z of 216k such that z≤max(0,n−94)<z+216k. Equality of bands is equality of z, and tag tests are Presburger. The low and mixed cases are immediate. Conversely k|a for a≥1 is equivalent to NOT P₂(k,216a−122,216a+94); zero cases are trivial. Thus the existential theories are interreducible with polynomial-size translations, decidable by the Bel'tyukov–Lipshitz theorem on addition and divisibility (L. Lipshitz, Trans. AMS 235 (1978), DOI 10.1090/S0002-9947-1978-0469886-1). Full first-order P₂ already defines multiplication via lcm(x,x+1)=x(x+1), squares and polarization.

For three heaps put T(k,a,b,c)=P₃(k,216a+94,216b+94,216c+94). It says F_k(a) XOR F_k(b)=F_k(c), where F_k(a)=floor(a/k)+1. For a≥1 the identity T(k,2a−1,2a,0) means k|a: the consecutive quotients must change and 2a/k must be even. For A≥2, T(1,A−2,A−1,2A−2) tests powers of two. For such powers P,Q, take k=P−1 and L=Q−1. Require k|L, L≥3k, and T(k,L−3k,L−2k,2L−4k). The last atom requires L/k−1 to be a power of two. The divisibility means Q=P^e; then L/k−1=P(1+...+P^{e−2}), which qualifies exactly for e=2. This gives a positive conjunctive test Sq(P,Q) with no negation.

For x,y,z≥1, choose B>x,y,z, Sq(B,P), Sq(P,Q), y<w<Q and impose P|w, (P−1)|(w−y), (P+x)|(w+z). Writing w=Pj gives 1≤j<P and j≡y mod (P−1), so j=y. Then (P+x)|(z−xy) and |z−xy|<P; equivalently z=xy. Conversely, when z=xy a sufficiently large power B and w=Py work. All subtractions can be replaced by additive equalities, and inequalities by positive additive slack. This gives positive existential multiplication. The Davis–Putnam–Robinson–Matiyasevich theorem therefore gives c.e.-completeness; membership is witnessed by enumeration.

## 4. A common parameter

When the splitting parameters in all atoms are fixed positive integer multiples c of one external parameter k, every first-order formula in heap variables has a rectangular representation. Write each n=216k q+r, 0≤r<216k. The pieces are finite unions of products of a synchronized binary-regular relation on the quotient tuple and a Presburger relation on k and the remainder tuple. For addition split according to the carry. For h use h(r) at q=0, h(216+r) otherwise. For high heaps the band is 1+max(0,floor((q−[r<94])/c)); the exceptional tag applies exactly when q=c−1 and r∈{216k−14,216k−12}. After finitely many tag cases, the XOR test is binary-regular on the quotients. Complement inside the valid domains, intersection, and existential projection preserve these finite unions; the remainder bound is independent of q. Hence with no heap variables left the truth set of k is effectively Presburger, in particular ultimately periodic. This statement requires the common multiplicative parameter. Adding a separate fixed T(1,...) allows the nonperiodic test that k divides a positive power of two.

