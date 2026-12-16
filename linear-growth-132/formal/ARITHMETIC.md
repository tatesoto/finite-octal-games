# Five losing tests for multiplication

## Exact language and formula

The variables range over the natural numbers including zero. Each occurrence
of T uses one game; different occurrences can use different parameter values.
The predicate is

    T(k,a,b,c) ⇔ k>0 and (216a+94,216b+94,216c+94) is losing in G_k.

All heaps are positive, even when the corresponding argument is zero.
G_k is the ordinary one-split game in README.md, not an oracle chosen to
encode arithmetic. For k>0 the all-size game theorem and the XOR rule give

    F_k(a) = ⌊a/k⌋+1,
    g_k(216a+94) = 4 F_k(a),
    T(k,a,b,c) ⇔ F_k(a) XOR F_k(b) = F_k(c).

In the following definitions, expand macros using fresh bound variables.
All numerical coefficients denote repeated addition. Write u≤v for
∃s, u+s=v. Products of two variables occur in the proof only, never
in the expanded formula.

    D(k,a) := ∃ t, t+1=2a ∧ T(k,t,t+1,0).

    W(a) := ∃ c, a=c+2 ∧ T(1,c,c+1,2c+2).

    Cap(b,q) := ∃ k,a,
        b=k+1 ∧ W(q) ∧ q=a+3k+1 ∧ T(k,a,a+k,2a+2k).

    Order(X,Y,u,v) :=
        X≤u ∧ Y≤u ∧ u+v=X+Y ∧ T(u,X,Y,2u).

    Ordered(u,v,Z) := ∃ b,q,
        Cap(b,q) ∧ b≤u ∧ u≤2b ∧ Z≤4q ∧
        D(4u,4Z) ∧ D(4u+1,4Z+v).

    X=2x+1,  Y=2y+2,  Z=4z+4x+2y+2.
    M(x,y,z) := ∃ u,v, Order(X,Y,u,v) ∧ Ordered(u,v,Z).

There is no primitive divisibility, order, subtraction, multiplication,
negation, universal quantification, implication or disjunction in M.
The relation M is equivalent to z=xy for all x,y,z including zero.

## Proof

1. D(k,a) says k,a>0 and k divides a. The consecutive quotients at
   2a-1 and 2a can differ only if k divides 2a; their F-values then have
   XOR 1 exactly when 2a/k is even. W(a) says a≥2 is a power of two.
   The underlying identity is (a−1) XOR a = 2a−1 iff a is a power of
   two, for a>0. Deleting the last bit reduces an even a to a/2;
   for odd a equality forces a=1.
2. Cap(b,q) implies b≥2 and q≤b². Write a=kt+r with 0≤r<k. The last
   T atom says (t+1) XOR (t+2) equals 2t+3+⌊2r/k⌋. The left side
   is odd, so ⌊2r/k⌋=0. Thus A=t+2 is a power of two. We have
   q=b+(b−1)A+r. If A<b, then q<b². If A≥b, the two powers of two
   q>A imply A divides q, hence A divides b+r. Since 0<b+r<2b≤2A,
   we have b+r=A and q=bA. The case A>b would give b<A<2b even
   though b=q/A and A are both powers of two. Thus A=b and q=b².
   Conversely, whenever b≥2 is a power of two, q=b² works: take
   k=b−1 and a=k(b−2).
3. Given X,Y≤u and u>0, F_u(X),F_u(Y) are 1 or 2 according as their
   arguments are below u or equal to u. Their XOR is F_u(2u)=3 exactly
   when one argument equals u and the other is smaller. X and Y have
   opposite parity, so Order chooses u=max(X,Y) and v=min(X,Y).
4. For u≥2 and 0<v≤u, Ordered is equivalent to Z=uv. Indeed the first
   D atom gives Z=ut for a positive integer t. Since Z≤4q≤4b²≤4u²,
   we have t≤4u. The second D atom gives t≡v modulo 4u+1, hence t=v.
   Conversely, take b to be the largest power of two not exceeding u
   and q=b². Then Z=uv≤u²≤4q and both D atoms hold.
5. Finally XY=Z iff xy=z. The encoding automatically supplies u≥2,
   0<v≤u, and strictly positive Z. This avoids a zero-case disjunction.

## Lean map (namespace Linear132.Arithmetic)

- Sample132: sample, read, two_reads_divisibility, div_iff.
- Power132: xor_mask and power_iff. It also contains an independent
  exact squaring lemma used for completeness of Cap, not as an extra
  test in its object formula.
- Cap132: truncated_step, cap_estimate, cap_sound and cap_complete.
- Five132: order_iff, choose_cap, ordered_iff, chosen_iff and five_iff.
- SyntaxFive132: Term and Form are explicit object syntax. Form.mul_ok
  proves semantic correctness after eliminating all the abbreviations.
- ReductionFive132: Form.ordered_atoms, Form.mul_atoms, Poly.graph_ok,
  Poly.translate_ok, Poly.translate_atoms, Poly.polynomial_reduction.
  A polynomial uses natural constants, variables, addition and
  multiplication. A system is a finite list of equations.
- SearchFive132: Form.stage, Form.recognized and Form.search_translation.
  A finite Boolean test with a bound B on all variables recognizes
  satisfiability as the existence of a successful stage. The checker
  computes its atomic queries arithmetically using the game theorem.
- Boundary132: pair_yes and pair_no give two-heap outcomes via two
  bucket witnesses with positive divisibility tests and elementary
  tag comparisons. slice_nonperiodic exhibits a nonperiodic affine
  slice of the three-heap relation for each fixed k>0.

The equations-to-formulas translation and finite-stage procedure are
formalized. The usual hardness consequence additionally invokes the
external DPRM theorem. The package does not formalize that theorem or
a Gödel numbering, and does not claim a result for adjacent or otherwise
restricted parameter sets. Nor does it claim optimality of the atom count.
