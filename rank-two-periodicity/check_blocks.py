#!/usr/bin/env python3
"""Finite proof checks and a direct literal-digit mex comparison. Standard Python."""
from itertools import combinations_with_replacement, product
if not __debug__:
    raise RuntimeError("Run without -O: assertions are part of this verifier.")

BLOCK = {True: "1212010101021212", False: "1242420102424212"}
BASE = ["0", "01", "02", "01", "02", "01", "2", "0", "13",
        "0", "13", "0", "13", "01", "023", "013", "023", "013"]
WITNESSES = {
    -7: {0: 9}, -5: {0: 18, 2: 15, 3: 7}, -3: {1: 14, 2: 17, 3: 9},
     3: {1: 18, 2: 15, 3: 23}, 5: {0: 14, 2: 17, 3: 9}, 7: {0: 7},
    -6: {1: 9}, -4: {1: 19}, 4: {1: 13}, 6: {1: 7}, 8: {1: 7},
}
TEST = {3: (0, -2, 5), 5: (1, 2, 3), 2: (1, -3, 5)}

def code(D):
    assert 0 in D and min(D) == 0
    return "0.311115" + "".join("0"*15 + ("4" if d in D else "0")
                                for d in range(1, max(D)+1))

def label(j, bit):
    return int(BLOCK[bit][j+7])

def mex(options):
    return next(k for k in range(len(options)+1) if k not in options)

def literal(code, N):
    moves = [(i, int(c)) for i,c in enumerate(code[2:],1) if int(c)]
    g = [0]
    for n in range(1,N+1):
        opts = set()
        for i,c in moves:
            if c & 1 and n == i:
                opts.add(0)
            if c & 2 and n > i:
                opts.add(g[n-i])
            if c & 4:
                for j in range(1,(n-i)//2+1):
                    opts.add(g[j] ^ g[n-i-j])
        yield opts
        g.append(mex(opts))

def predicted(D, blocks):
    S = set()
    out = '12'
    for k in range(1, blocks+1):
        if all(k-a-d not in S for d in D for a in S):
            S.add(k)
        out += BLOCK[k in S]
    return out

def finite_proof():
    # d>0 cannot occur in these moves: t>=7+7+16=30
    base = list(literal(code({0}), 18))
    assert ["".join(map(str,sorted(o))) for o in base] == BASE
    g = [None]*7 + [mex(o) for o in base]
    assert "".join(map(str,g[7:])) == '12'+BLOCK[True]
    offsets = range(-7,9)
    cases = 0
    for j in offsets:
        possible = []
        for i,h,b,c in product(offsets,offsets,(False,True),(False,True)):
            if (i+h-j)%16 == 0:
                possible.append((label(i,b)^label(h,c),i,h,b,c))
        unary = {label(8 if j==-7 else j-1,b) for b in (False,True)}
        supplied = set()
        if j%2 == 0:
            supplied.add(0) # t/2>=7
        for value,x in WITNESSES.get(j,{}).items():
            assert 7 <= x < 25 and 32+j-x >= 7
            y = (j-x+7)%16-7
            for c in (False,True):
                assert g[x]^label(y,c) == value, (j,x,y,value,c)
            supplied.add(value)
        if abs(j) in TEST:
            value,u,v = TEST[abs(j)]
            if j < 0:
                u,v = -u,-v
            assert u+v == j
            assert value not in unary
            assert {(i,h,b,c) for w,i,h,b,c in possible if w==value} == {
                (u,v,True,True),(v,u,True,True)}
        for bit in (False,True):
            target = label(j,bit)
            allowed = unary | {w for w,*_ in possible}
            lower = supplied.copy()
            if abs(j) in TEST:
                value = TEST[abs(j)][0]
                if bit:
                    allowed.remove(value)
                else:
                    lower.add(value)
            assert target not in allowed
            assert set(range(target)) <= lower
            cases+=1
    print("proof tables pass:", cases, "offset/bit cases; 18 base heaps")

def compare(D,blocks):
    want = predicted(D,blocks)
    got = "".join(str(mex(o)) for o in literal(code(D), len(want)))
    assert got == want, D


# Residues modulo 73
M=73
A={1,8,10}
R=(3,15,30)
Q=A|set(R)
D={0,3,9,15,16,22,27,30,32,33,35,39}
contacts={(x,y,d,x+y+d) for x,y in combinations_with_replacement(sorted(Q),2) for d in D if (x+y+d)%M in Q}
assert contacts=={(3,3,9,15),(15,15,0,30),(30,30,16,76)}
Q0=Q-{15}
first={x+y+d for x in Q0 for y in Q0 for d in D}
later={x+y+d for x in A|{M+a for a in A} for y in Q0|{M+15} for d in D}
assert all(n in Q or n in first for n in range(1,M+1))
assert all(n%M in Q or n in later or n%M==69 for n in range(M+1,2*M+1))
assert 15+15+39==30+30+9==69 and {9,39}<=D
print("Residue checks PASS",len(contacts),len(D),6+16*max(D))

def hit(y, q):
    if y==0 and q==0 or y==2 and q in (0,1):
        return True
    a=1
    while a<=q+1:
        if (y==0 and 4*a<=q<8*a or
            y==1 and 2*a-1<=q<4*a or
            y==2 and 8*a-1<=q<16*a):
            return True
        a*=8
    return False

def closed(k):
    q,i=divmod(k,M)
    return i in A or (i in R and hit(R.index(i),q))

if __name__ == "__main__":
    from pathlib import Path
    finite_proof()
    digits=code(D)
    assert len(digits)==632 and digits.startswith("0.311115")
    f=Path(__file__).with_name("game630.octal")
    assert f.read_text(encoding="ascii").strip()==digits
    # Supplementary regression, not the proof of an infinite identity.
    m=2*M
    obtained=''.join(str(mex(o)) for o in literal(digits,2+16*m))
    expected='12'+''.join(BLOCK[closed(k)] for k in range(1,m+1))
    assert obtained==expected==predicted(D,m)
    print("Literal recurrence, greedy rule, interval formula agree on",
          len(obtained),"positive heaps.")
    print("PASS: finite tables and regression only; see paper for proofs.")

