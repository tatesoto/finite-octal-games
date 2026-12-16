"""Finite certificate for the 350-digit one-split game. Python 3, no packages."""
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O.")

D0 = {1, 82, 84, 110, 112, 180, 182, 348, 350}
D1 = {3, 5, 9, 11, 13, 14, 42, 182, 210}
d = 179
assert len(D0 | D1 | {d}) == 18 and d not in D0 | D1
word = ''.join(str((i in D0) + 2*(i in D1) + 4*(i == d)) for i in range(1,351))
assert Path(__file__).with_name("linear350.octal").read_bytes() == word.encode()
assert [i for i,c in enumerate(word,1) if int(c) & 4] == [d]
assert {z for z in D1 if z % 2 == 0} == {14,42,182,210} and d+3 in D1

def mex(S):
    v = 0
    while v in S:
        v += 1
    return v

def raw(L, split):
    v = [0]
    for n in range(1,L+1):
        S = {v[n-k] for k in D1 if k<n}
        if n in D0:
            S.add(0)
        if split:
            S.update(v[x]^v[n-d-x] for x in range(1,(n-d)//2+1))
        v.append(mex(S))
    return v

start = [2,0,2,0,2,4,2,4,0,4,0,2,5,4,5,0,2,0,2,0,2,4,2,4,6]
js = [0,3,4,5,14,15]
aa = [0,1,0,1,0,2]

def formula(n, split):
    if n == 0 or n == 3:
        return 0
    t,r = divmod(n-1,14)
    r += 1
    if r%2:
        return 1+2*((t%2)^(r==3))
    if r in (2,4,6,8,10):
        return 2*((t%2)^(r in (6,8)))
    if t<25:
        return 5 if t==24 and not split else start[t]
    m,j = divmod(t+7,16)
    if j not in js:
        return [None,0,2,None,None,None,0,2,0,2,0,2,0,2,None,None][j]
    return 4*m+aa[js.index(j)] if split else 4+js.index(j)%2

G = lambda n: formula(n, True)
H = lambda n: formula(n, False)

assert raw(350,True) == list(map(G,range(351)))
assert raw(742,False) == list(map(H,range(743)))
assert 743-max(D1)-224 >= 309 and 743-224 > max(D0)
assert all(H(n) == H(n+224) for n in range(309,309+224))
assert max(map(H,range(743))) == 5
assert all(min(4,G(n)) == min(4,H(n)) for n in range(743))
print("Ordinary mex through 350; control through 742 and predecessor window: PASS")

def sigma(z):
    return (z%2)^(z//2)
for t,v in enumerate(start):
    if v>=4:
        assert t%2 == 1^sigma(v%4)
for j,a in zip(js,aa):
    assert ((j-7)%2) == 1^sigma(a)
for r,s in product([12,14],repeat=2):
    assert r+s+d == 14*14 + (r+s-17) and r+s-17 in (7,9,11)
for a,b in product(range(4),repeat=2):
    assert sigma(a)^sigma(b) == sigma(a^b)
    assert 1+2*sigma(a^b) != a^b
for r in (12,14):
    for z in (0,1,2):
        mates = {14*z+3+r-s for s in (12,14)}
        assert {G(n) for n in mates} == ({0,1} if z==0 else {1,3})
print("High pairs, exceptional heap, and complementary columns: PASS")

def offered(delta,a):
    out = {a} if delta in (1,3,13,15) else set()
    if delta == 13:
        out |= {a,a^1}
    if delta >= 14:
        out |= {a^1,a^3}
    return out
assert {(a^i) for i in (1,3) for a in (0,1)} == {0,1,2,3}
assert all(offered(k,0)|offered(13,1)|offered(1,2)==set(range(4)) for k in (16,20))
assert start[5] == 4 and start[12] == 5 and start[24] == 6
for j,a in zip(js,aa):
    S = set().union(*(offered(j-k,b) for k,b in zip(js,aa) if k<j))
    assert mex(S)==a
print("Earlier bands and six current-band mex identities: PASS")

T = sorted(n%224 for n in range(309,309+224) if G(n)>=4)
assert T == [110,112,124,126,138,140,180,182,194,196,208,210]
assert all(G(n+224)==G(n)+4*(G(n)>=4) for n in range(309,309+224))
assert all(bool(H(n))!=bool(H(n+p)) for n,p in [(334,112),(310,32)])
assert G(308)==H(308)==4 and G(532)==H(532)==0
assert sum(H(n)==0 for n in range(309,309+224))==50
assert (G(348),G(180),H(348),H(180)) == (6,5,5,5)
print("Period 224, onset 309, 50 losing positions per cycle, growth residues:", T)
print("Supplementary direct regression through 4096 (not the infinite proof):")
for split in [False,True]:
    assert raw(4096,split) == [formula(n,split) for n in range(4097)]
print("PASS")

