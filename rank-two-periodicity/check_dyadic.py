"""Finite separation and covering checks, standard Python 3. No sample extrapolation."""
from itertools import product, combinations_with_replacement

B=30000
M=7*B
A=(3,8,20,45)
r=((-21476,-15068,-14105,-16167,-21830,-20822,-13544),
   (-16736,-13430,-18283,-16071,-15643,-18178,-22351),
   (-15452,-13149,-16873,-12415,-22113,-22490,-14611))
p=(0,0,1,0,2,2,1)
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
for b in [1,3]:
    for t in range(3):
        assert p[b*(2**t)%7]==t
assert all(-B<x<0 for row in r for x in row)
def pos(t,i):
    return (B*i+r[t][i])%M
Y=set(A)|{pos(t,i) for t in range(3) for i in range(7)}
X=Y|{1}
assert len(X)==26
H={}
for y in Y:
    for a,b in combinations_with_replacement(sorted(X),2):
        H.setdefault((y-a-b)%M,[]).append((y,a,b))
assert 0 not in H
extras=set()
def gate(d,y,a,b):
    assert 0<=d<M and d not in extras
    assert H[d]==[(y,min(a,b),max(a,b))]
    extras.add(d)
for t,i,j in product(range(3),range(7),range(7)):
    a,b,k=(t+1)%3,(t+2)%3,(i+j)%7
    gate(r[t][k]-r[a][i]-r[b][j],pos(t,k),pos(a,i),pos(b,j))
for i,t in product(range(7),range(3)):
    if t!=p[i]:
        gate(r[t][i]-r[p[i]][i]-1,pos(t,i),pos(p[i],i),1)
assert len(extras)==161
pairs=list(combinations_with_replacement((1,)+A,2))
def cover(n):
    for a,b in pairs:
        if n>M+1 and b==1:continue
        d=n-a-b
        if d>=M and b in A: d-=M  # use b+M instead of b
        if 0<=d<M and d not in H:return True
    return False
for n in range(2,2*M+2):
    if n%M not in Y:assert cover(n),n
D=(set(range(M))-H.keys())|extras
print('PASS','M',M,'H',len(H),'extras',len(extras),'D',len(D),'last',max(D),'last octal digit position',6+16*max(D))

