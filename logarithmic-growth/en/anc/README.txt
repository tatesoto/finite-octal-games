Logarithmic growth and nonperiodic outcomes in finite octal games
Numeric supplement

Only main.tex is needed for typesetting:
run pdfLaTeX on it until references stabilize (three passes suffice). Neither the
tests nor any external figure files are needed to compile the paper.

The text files game286.octal and game466.octal are the literal octal codes.
Position h after the point describes removal of h counters. Its low, middle
and high bits permit leaving zero, one and two nonempty heaps respectively.

For the numerical checks use Python 3.9 or later (standard library only).
Keep the two .octal files next to verify_pair.py. From the directory
containing main.tex run:

    python3 anc/verify_pair.py main.tex

The script checks the printed move sets against the digit strings, derives
the two finite patterns, and tests identities used in the induction. As a
separate consistency check it evaluates the ordinary game recurrence up
to heap size 706 and 1162, respectively, and checks the split restrictions
in the second game. With main.tex supplied, it also cross-checks numerical
tables in the manuscripts, including the 104 witnesses and the plotted values.
The TeX parser expects this particular layout. For a formatting-independent
run, omit main.tex. The checks do not replace the proof for all heap sizes.

For the printed codes and the shifted examples, also run:

    python3 anc/verify_codes.py main.tex

This compares both literal codes in Appendix B with the .octal files and
checks the examples with shift s in {0,P,2P,5P}, for P=40 and P=64. It
also accepts the text output of pdftotext -layout instead of a TeX file.
Only finite prefixes are checked by these scripts. The two bounded examples
H_0 and H_2 in Table 1 refer to the companion manuscript cited there.


With --extended, verify_codes.py also checks shift 3P. It computes
through 14,000 for the two unshifted games and 7,000 for all positive
sample shifts. The default checks use the limits in the paper.
