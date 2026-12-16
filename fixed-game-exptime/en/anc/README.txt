EXPTIME-complete winner prediction in a fixed octal game with one splitting digit
Finite arithmetic certificate and regression tests

Run from this directory with Python 3.10+; no third-party packages.
Do not use -O: the checks rely on assertions.

    python3 -B kernel.py
    python3 -B audit_edits.py
    python3 -B binary_checks.py

The concatenated standard output for these three commands is expected.txt.
The default physical test size is n0=11. The numerical checker also accepts
an odd integer >=11 as its sole argument, e.g. python3 -B audit_edits.py 13.

kernel.py:
    Appendix A, formal expression and exact integer implementation. In the
    code the primitive keys r, j, ra, rb, rc denote D, J_0, r_a, r_b, r_c.
    Enumerates allowed and forbidden high contacts, lower witnesses, wire
    differences and requirements on the background.
audit_edits.py:
    Appendix A, separate implementation using numerical physical addresses.
    Also checks finite parity subdivisions for the starting configurations
    and examples of derivative tests on the loss indicator.
binary_checks.py:
    In the block encoding, Q denotes the radix B^c (capital Lambda in the
    paper) and J denotes K/4 (K prime). The Q in kernel.py is an address.
    Sections 3-5. Exercises selected finite cases of the integer-set
    equations, packed coordinates, boundary cells, stride paths, masks and
    block addresses. It checks the two direction sets in Section 5.1
    against a direct walk at every point, including both turning lines. Its test names and sizes do not instantiate a universal
    decider as an explicit digit string.

The argument for all circuit sizes uses the role-preserving renaming and
uniform inequalities in Appendix A. The all-heap induction, all-word
reductions and asymptotic time bounds are in the manuscript, not inferred
from simulation. There is no formal proof-assistant verification of this
specific theorem. These files need not be executed to typeset the paper.

