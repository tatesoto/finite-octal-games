# Independent check of the 350-digit one-split example

The recurrence below checks the 350-digit game in Appendix C of One splitting digit and three-heap arithmetic in finite octal games.
The script `verify350.py` was not generated from the searcher's program. Run `python3 verify350.py` (without -O) in this directory. Digits in `linear350.octal` follow the initial `0.`.

## Assumptions and candidates

Normal play, empty heap value zero, positive remainders, all positive splits including equal parts. The take-all amounts are 1,82,84,110,112,180,182,348,350; the one-remainder amounts are 3,5,9,11,13,14,42,182,210; the only splitting amount is 179. Let G,H be the split and split-free candidate functions, respectively. The function `direct_formula` specifies them completely by 14 columns, a finite initial table and a 16-row tail. `actual` independently computes the true values from ordinary mex.

For size n=14t+r with 1≤r≤14, outside r=12,14 and n=3 the common value is the parity of r plus twice the XOR of t mod 2 and the indicator of r∈{3,6,8}. Both candidates are zero at 3. Columns 12 and 14 agree. In those columns G up to row 24 is

    2 0 2 0 2 4 2 4 0 4 0 2 5 4 5 0 2 0 2 0 2 4 2 4 6

and H has 5 instead of that last 6. For t=16m−7+j, m≥2 and 0≤j<16, the respective rows are

    G: 4m 0 2 4m+1 4m 4m+1 0 2 0 2 0 2 0 2 4m 4m+2
    H: 4  0 2 5    4  5    0 2 0 2 0 2 0 2 4  5

Thus H is 224-periodic from 309, and G gains 4 there on exactly the positions where G≥4. This follows directly for t≥25; the three partial rows t=22,23,24 are checked too. Further, min(G,4)=min(H,4) pointwise.

## All-size proof using physical offsets

The direct check through 6200 is more than needed. Through 742 suffices for H: above that, compare the option sets at n and n−224. All predecessors of the latter are at least 309 and no take-all is possible. Hence H is exact by induction. Through 350 suffices for G. Assume now n>350 and the G formula through n−1.

Call the quotient floor(G/4) a band and G mod 4 a tag. By the table, band m≥1 contains each position 224m+c, with c and its tag q(c) given below.

    c    −86 −84 −44 −42 −30 −28 −16 −14 110 112 124 126
    q(c)   0   0   1   1   0   0   1   1   0   0   2   2

The displayed offsets form C. Only band 1 has extra offsets, −142, −140, −114, −112, 82, 84; their tags are all zero. Write C₁ for the enlarged set. All sites in positive bands are even.

The direct moves supply exactly the required low values below G(n) and omit G(n) if low: options below 4 are unchanged by switching H to G. For a split, child 3 contributes the other child's value already reached by the one-remainder move 182. All other low values match their sizes in parity, so two low children cannot supply a low target. Two different bands give XOR at least 4. For two equal positive bands the target has size n=448m+c+e+179, which is odd and larger than 3. Hence the target value depends only on its residue mod 28, independent of m. Testing the 18² offset pairs from C₁ at m=1 excludes q(c) XOR q(e) in all cases (`hits` in the script). This proves every low target by induction.

For a high target n=224m+c, m≥2, two high children are impossible by parity. One high child, either a unary remainder or one part of a split, contributes a value in its own band: the other split part is odd and hence low. Later bands cannot be reached since 224−86>126. In band m−z use a donor at offset e in C. The possible direct and split tags are exactly

* q(e) when 224z+c−e is a permitted one-remainder amount;
* q(e) XOR G(y) for y=224z+c−e−179>0.

The table in `run.log` evaluates these expressions at z=0,1,2. For z=0 the donor list is exhaustive because m≥2, and the tag mex equals q(c). At z=1 the two tag sets together cover all four labels. For z≥2, y≥448−86−126−179=57 and y is odd, so its value agrees with that at z=2 by periodicity in the odd columns. The split tags alone then cover every label. Extra donors in band 1 need not be used and cannot affect the current band. This proves the candidate for every n.

## Consequences and limits

The outcome tail has period 224. The tests at 334 against shift 112 and 310 against shift 32 rule out all proper divisors; the observed mismatches recur forever on the displayed periodic tail. Any period of the tail reduces by gcd with 224. At 308 the common value is 4; at 532 the value is 0, and so is the value at 308 plus any positive multiple of 224. Thus the least onset is 309. At (348,180) the split and split-free values of the sum are 6 XOR 5 and 5 XOR 5 respectively.

The running maximum is n/56+O(1), since each band m≥2 first occurs at 224m−86. This is not a lower bound on every individual heap. There are 12 growing residues out of 224; the other 212 are eventually constant. Every fixed-value fiber is ultimately periodic, hence so is the outcome on adding any fixed finite impartial position. This construction uses the smallest possible number of splitting digits for unbounded growth. No minimum code length or support size is inferred. This is an internal mathematical audit, not a Lean mechanization or a literature-priority certificate.

