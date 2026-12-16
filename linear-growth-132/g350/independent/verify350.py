"""Independent direct play and shifted-factor audit. No imports from the searcher."""
D0={1,82,84,110,112,180,182,348,350}
D1={3,5,9,11,13,14,42,182,210}
D2={179}
def code():
    return '0.'+''.join(str(int(d in D0)+2*(d in D1)+4*(d in D2)) for d in range(1,351))
def row(n):
    t,i=divmod(n-1,14)
    return t,i+1
def colour(n,t,r):
    return r%2 + 2*((t%2)^(r in (3,6,8)))
def direct_formula(n,split=True):
    if n in (0,3): return 0
    t,r=row(n)
    if r not in (12,14):return colour(n,t,r)
    if t<25:
        if t==24 and not split:return 5
        return [2,0,2,0,2,4,2,4,0,4,0,2,5,4,5,0,2,0,2,0,2,4,2,4,6][t]
    m,j=divmod(t+7,16)
    return ([4*m,0,2,4*m+1,4*m,4*m+1,0,2,0,2,0,2,0,2,4*m,4*m+2] if split
           else [4,0,2,5,4,5,0,2,0,2,0,2,0,2,4,5])[j]

def actual(N,split):
    g=[0]
    for n in range(1,N+1):
        s={g[n-d] for d in D1 if d<n}
        if n in D0:s.add(0)
        if split:
            m=n-179
            s.update(g[t]^g[m-t] for t in range(1,m//2+1))
        v=0
        while v in s:v+=1
        assert v==direct_formula(n,split),(n,row(n),v,direct_formula(n,split),s)
        g.append(v)
    return g

# Geometric argument in physical heap sizes. Column q at band m is 224*m+offset.
C={-86:0,-84:0,-44:1,-42:1,-30:0,-28:0,-16:1,-14:1,
   110:0,112:0,124:2,126:2}
C1=C | {x:0 for x in [-142,-140,-114,-112,82,84]}
G=direct_formula
H=lambda n:G(n,False)
def mex(S):
    v=0
    while v in S:v+=1
    return v
def alln_cert():
    # One high-band shape (plus six extra offsets of band 1), symmetric at all scales.
    assert {n-224:G(n)-4 for n in range(1,362) if G(n)>=4}==C1
    assert {n-448:G(n)-8 for n in range(362,586) if G(n)>=4}==C
    assert all((G(n)>=4 or G(n)%2==n%2) for n in range(1,586) if n!=3)
    assert G(3)==0 and 179+3 in D1
    for n in range(309,586):
        assert G(n+224)==G(n)+4*(G(n)>=4)
        assert H(n+224)==H(n)
    assert max(H(n) for n in range(0,586))==5
    assert all(min(G(n),4)==min(H(n),4) for n in range(0,586))
    print('Initial shape, affine tails and clipping: PASS')
    # If two high children have equal quotient, exact low targets for odd n.
    # Every pair of offsets tested here also serves every subsequent quotient.
    hits=0
    for c,q in C1.items():
        for e,w in C1.items():
            n=448+c+e+179
            assert n>3 and n%2==1
            assert G(n)!=q^w
            hits+=1
    print('All same-band high pairs:',hits,'PASS')
    # For an even high target c, using donor e exactly z bands back,
    # its complement is odd, at positive y=224*z+c-e-179 when legal.
    def tags(c,z):
        direct={q for e,q in C.items() if 224*z+c-e in D1}
        mixed={q^G(y) for e,q in C.items() if (y:=224*z+c-e-179)>0}
        return direct,mixed
    for c,q in C.items():
        D,M=tags(c,0)
        assert mex(D|M)==q
        D1_,M1=tags(c,1)
        assert D1_|M1==set(range(4))
        D2_,M2=tags(c,2)
        assert M2==set(range(4))
        assert min(448+c-e-179 for e in C)>3
        print('target %4d : own U=%-4s S=%-4s ; previous U=%-4s S=%-4s ; older S=%s ; mex=%d'%
              (c,*[''.join(map(str,sorted(s))) or '-' for s in (D,M,D1_,M1,M2)],q))
    loss=lambda n:G(n)==0
    assert all(loss(n)==loss(n+224) for n in range(309,586))
    for p,w in [(112,334),(32,310)]:
        assert not (loss(w)==loss(w+p))
    assert G(308)==H(308)==4 and G(532)==H(532)==0
    assert H(348)==H(180)==G(180)==5 and G(348)==6
    print('Least period and onset witnesses PASS. Pair (348,180) PASS.')
if __name__=='__main__':
    from pathlib import Path
    print('digits=%d weight=%d'%(len(code())-2,sum(i!='0' for i in code()[2:])))
    Q=Path(__file__).with_name('linear350.octal')
    if Q.exists():
        assert ''.join(Q.read_text().split())==code()[2:]
        print('Literal code PASS')
    g=actual(6200,True)
    h=actual(6200,False)
    print('Ordinary and split-free games, 0..6200 by direct mex: PASS, maxima',max(g),max(h))
    assert all((x==0)==(y==0) for x,y in zip(g,h))
    alln_cert()

