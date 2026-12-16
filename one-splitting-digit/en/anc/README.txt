Periodicity and boundedness in finite octal games with one splitting digit
Ancillary finite arithmetic checks

Run from this directory, with Python 3.10 or newer (standard library only).
Do not use -O or PYTHONOPTIMIZE; the checks include assert statements.

    python3 -B kernel.py 15
    python3 -B timing.py
    python3 -B check_addresses.py 15

The concatenation of these three standard outputs is expected.txt.
The formal and direct-integer constructions both obtain an 11,662-element J.
For the comma-separated sorted decimal elements (no final newline) its SHA-256
is f21f4b27221892d98d38b3cc035ab919408086fd7b9c1d96470d3e4d06a9712e.

SCOPE

kernel.py enumerates all contacts, low phase prescriptions and witnesses of
Appendix A for the representative size n_0=15. This size is used for the
finite comparison proof, not as the number of gates in a universal machine.
The argument for arbitrary larger odd n_0 is in Appendix A.5. Additional odd
sizes may be given to the scripts, but are not needed for that proof.

timing.py checks the reset and clock boundaries, the two storage slots,
the reading of previous bits and sums, Boolean tables and the parity bit.
check_addresses.py independently constructs the integer addresses without
importing kernel.py, tests the sampled X_1 column and startup inequalities,
models the input decoder and compares terminal ranks with mex computations.
See Sections 6.4, 6.5, 7.1-7.4 and 8.3.

No program builds the astronomical full digit word or purports to test
infinitely many heaps. The reduction, causal simulation and induction over
all heaps are proved in the paper.

KEY TO SHORT IDENTIFIERS

The first twelve primitive keys c,o,w,e,d,q,m,r,h,g,j,i in kernel.py
correspond respectively to C_0,O,W_0,V,d,Q,M_0,D,H,G,J_0,I in Table 1.
The mark labels C,W,M,J,A,P mean C_0,W_0,M_0,J_0,A_1,P_1.
FO, FFO, FYi, FFYi are the one- and two-stage Phi marks.
A leading p means a pad, L a named relay, and Ts/Tt in the donor table
mean an ordinary/selected auxiliary T. Ut is a selected U.
The parameter b in the timing scripts is b_0=27 beta+1 in the paper.

Run python3 -B examples.py separately for small calculations. It evaluates
0.ab2204 by the ordinary recurrence, then checks the paired columns,
8/11 switches, sums and four-site counter locally (Sections 6.2–6.4).
The local tests assume the background options and the isolation conditions.
They do not realize the universal circuit as a short octal code.
