# Affine indices and existential complexity

The [game formula](INDEPENDENT.md) supplies the quotient used in these reductions. The complexity bounds for arithmetic theories are cited results. Run python3 -B verify_affine.py in this directory for finite checks.

## Signature

A predicate P_r(k,n₁,…,nᵣ) tests zero XOR for one game G_k, i.e. all heaps in an atom have the same index. The base structure uses nonnegative integers with addition, constants 0,1, and binary-encoded coefficients (or repeated doubling). Parameters are positive. In the fixed affine rows of the table the list of permitted affine functions is fixed, all are eventually positive, and all atoms refer to the same existential t through this list. Assume arities up to the stated column; for exactly r≥3 allowing zero heaps gives the same lower bounds by padding. If only positive heaps are allowed, pad with a fixed losing size such as 3. All lower bounds use positive conjunctions. Each upper bound also permits Boolean combinations in an existential formula.

|Allowed indices|1 heap|2 heaps|≥3 heaps|
|---|---|---|---|
|Fixed proportional affine list|NP|NP|PSPACE|
|Fixed affine pair not proportional|NP|NP|c.e.|
|Independent index variables|NP|NEXP*|c.e.|

Entries are completeness under polynomial-time reductions for decidable bounds, and computable many-one reductions for c.e. The starred lower bound relies on a recent preprint cited below.

## Primitive-positive multiplication using two nonproportional scales

The progression 216a+94 has value 4(1+floor(a/j)) at scale j. Let T(j,a,b,c) be its ternary zero-XOR relation. On a physical representative U of u, membership j|U is tested by T(j,2(U+j)−1,2(U+j),0). For A>0 the two consecutive inputs 2A−1,2A give quotient-plus-one values whose XOR is 1 exactly if 2A is a multiple of j and the quotient is even. Thus zero representatives are also admitted. On multiples U,V,W, the atom T(j,4U,4V+j,4W+2j) uses trailing binary tags 1,2,3 and imposes u XOR v=w. Addition gives AND through u+v=(u XOR v)+2(u AND v), and hence a positive power-of-two test. All uses of digit arithmetic below take place inside these scaled copies.

When both slopes are positive, renaming the two affine functions if necessary gives c f(t)=AT+B, a g(t)=AT+D with A>0, D−B>0 fixed and T=t−t₀≥1. Taking the fixed t₀ large gives B>A+D−B and BD>A²+2A(B+D). Choose fixed H=2^u>(A+B)(A+D). Passing between the two copies uses only the physical linear equality aY=cZ; in decoded coordinates this is (AT+D)y=(AT+B)z.

For paired y=As+B and z=As′+D with s,s′ positive powers of H exceeding 1, the ratio z/y must lie strictly between 1 and 2. A single step in either direction would give z/y<1 or z/y>2, so s=s′ and cancellation forces T=s. A mask R with (H−1)R+1 a power of two is precisely a string of base-H ones, since 2^u−1 divides 2^v−1 iff u divides v. Insisting on R≥1 and x AND R=x tests that x has only digits 0 or 1.

The sparse pairing y=Aα+Bβ, z=Aγ+Dδ has digit equation

    A²(α_old−γ_old)+ABβ_old−ADδ_old
       +ADα−ABγ+BD(β−δ)=0,

where “old” means W positions earlier and T=H^W. Each side before subtraction is nonnegative with no carry by the choice of H. Comparing the last term against the rest forces β=δ at every digit, not just their totals. After division by A the earlier digits contribute in absolute value at most A+D−B<B, forcing α=γ. Since D−B≠0, the remaining equation is α=β_old. This proves an exact shift by T for one sparse input, with the reverse assignment immediate. Splitting arbitrary numbers into the u fixed bit planes completes the construction.

With one constant index make it the g-copy, say g=d>0. There T=t−t₀ is represented by d(t−t₀). The equation Aα+Bβ=(AT+B)δ is linear on representatives after multiplying both sides by d. For H>A+B and B>A, comparison gives β=δ and α=Tδ, exactly as required. This case does not rely on interchanging two positive slopes to get the determinant sign.

For q=T let Q=1+(q−1)M be a power of two, M≥1. Then Q=q^h. Packet bounds U<Q and U AND (qM/2)=0 keep every digit below q/2. Neither 2D+R nor E+C can carry, and doubling each digit of B while shifting one position also incurs no carry. Thus the equations of the file force the low-to-high bits of x, the successive double values of y, the selected partial products and their suffix sums. The decoded output is xy. Conversely with z=xy<q/2, choose h=max(1,bitlength(x)); each nonempty doubled product digit and suffix sum is ≤z for x>0, and only B₀=y is needed for x=0. This checks the zero case as well as the truncation at the last digit. The parameter q can be chosen arbitrarily large *once for the entire finite system*. The multiplication construction is therefore uniform and primitive positive. The standard DPRM theorem and enumeration yield c.e.-completeness.

## Remaining complexity checks

The one-heap outcome is independent of k and ultimately periodic. Hardness of existential addition alone follows by binary variables x_i+y_i=1 and positive clause sums ≥1. This supplies NP hardness in every column.

For two heaps use the closed form to distinguish low values, the finitely described exceptions and each high tag. Comparing the remaining bands reduces to comparisons of floor quotients by k after the fixed offset and scaling. In the affine case each quotient is introduced with a witness u≥0, (at+b)u≤x<(at+b)(u+1); this is one-parameter existential Presburger arithmetic, also for several fixed affine functions. The NP bound is [Mansutti–Starchak, Theorem 3](https://arxiv.org/pdf/2506.23730). With independent scales use the unique preceding multiple z satisfying k|z and z≤x<z+k. Equality or disequality of these preceding multiples determines equality or disequality of the quotients within one atom. This yields a polynomial-size existential Presburger-with-divisibility formula, including negative atoms.

For the converse k|x iff P₂(k,216x+94,216(x+k−1)+94) for k≥1, x≥0. Positive systems with signed linear forms are encoded by representing integer variables as differences; split a form F as F⁺−F⁻ with F⁺F⁻=0. For nonnegative u,v the constraint uv=0 abbreviates (u+1)|v and (v+1)|u. Set |F|=F⁺+F⁻ and similarly for G. With b∈{0,1}, b≤|F|, (1−b)|F|=0 and (1−b)|G|=0 (here juxtaposition is the zero-product gadget), impose (|F|+1−b) divides |G|. This handles 0|0 and excludes 0|G with G≠0. The construction is polynomial. The NEXP classification uses [Barros–Cadilhac–Pérez, arXiv:2606.14167v4, Theorem 1.1 and Corollary 2.3](https://arxiv.org/pdf/2606.14167v4).

For proportional scales write all as c k with c positive fixed integers, using a primitive common integer affine form k. Resolve each heap number into 216k q+r, 0≤r<216k. Flatten base addition into ternary relations first. Choose local carries, residue flags, initial exceptions and comparison branches nondeterministically. For each atom the quotient component is synchronized binary regular while the remainder component is Presburger in k,t and the remainders; see INDEPENDENT.md §4. There is a polynomial-space test: the conjunction of the selected quotient automata has an implicit product with a polynomial-bit state vector (fixed divisors, constant carries, one finite XOR accumulator per digit). Reachability is in PSPACE, and the remainder consistency check is existential Presburger. For fixed scales, if the shared parameter t is also used as an ordinary heap variable, it is just another digit track; for nonconstant affine scales t is at most a fixed multiple of k up to a constant, and one can split its bounded quotient explicitly.

For PSPACE hardness use a fixed accepting polynomial-space deterministic Turing machine, with a polynomial-size Boolean next-configuration circuit. In any one copy require M≥1 with M+1 a power of two, encode each configuration bit through time as U_i≤M, and implement circuit gates by AND, OR and NOT relative to M. For each state bit impose

    ((2 F_i(U)+initial_i) AND M)=U_i,

and require the accept test to be positive on some tracked digit. A window of length h where M=2^h−1 encodes precisely the prefix of h configurations; the last transition is discarded. The required time horizon is existential and costs no unrolling. The encoded input fixes the initial bits, so this is a polynomial reduction even at just one scale. Adding further proportional scales only affects the upper-bound construction.

No claim of a fixed-level complexity bound on arbitrary quantifier alternation is needed for this table.

## Digit induction and the five-test formula

The shift induction needs only A<B<D<2B. At digit i, using agreement at i−W<i, the scaled equation is

    A(Dα_i−Bγ_i−(D−B)β_{i−W})+BD(β_i−δ_i)=0.

The parenthesis has magnitude ≤D, so A<B already forces β_i=δ_i; the remaining equation gives α_i=γ_i=β_{i−W}. The extra D<2B is available for the ratio argument.

For a cap b=j+1≥2, q=a+3j+1, and T(j,a,a+j,2a+2j), write a=js+r. The two numbers on the left are consecutive and hence their XOR is odd; this forces 2r<j on the right. The XOR equals their sum exactly when A=s+2 is a power of two. Therefore q=b+(b−1)A+r. If q too is a power of two then A divides b+r. If A>b, necessarily A=b+r and q=bA; b would then be a power of two strictly between A/2 and A, impossible. Hence A≤b, with r=0 if equality holds. When A<b use r≤b−2 to obtain q≤b²−1, and when A=b get q=b². Conversely b a power of two and a=(b−1)(b−2) produce q=b².

Take X=2x+1, Y=2y+2 and Z=4z+4x+2y+2. If u=max(X,Y), v=min(X,Y), b≤u≤2b, Z≤4q, the two tests

    D(4u,4Z),    D(4u+1,4Z+v),     D(k,c):=T(k,2c−1,2c,0)

force Z=ut and t≡v mod 4u+1. Since t≤4u and v≤u, t=v. Conversely choose b the largest power of two at most u and q=b². The atom T(1,q−2,q−1,2q−2) with q≥2 forces q to be a power of two. The atom T(u,X,Y,2u) with X,Y≤u and u+v=X+Y forces u=max(X,Y), since the two quotient-plus-one values belong to {1,2} and must have XOR 3. Distinctness follows from parity. This proves the five-test formula.
