"""Independent finite regression for the logical construction and readout (Python 3.10+).
Checks exact integer sets, not an extrapolation of Grundy prefixes.
The last test uses layout-size examples, not an explicit universal-machine code.
"""
from itertools import product
B=64
if not __debug__: raise RuntimeError("run with assertions")

def pack(x):
    assert x>=0
    y=0
    while x:
        t=x&-x
        y |= 1<<(6*(t.bit_length()-1))
        x-=t
    return y

def add(a,b,limit):
    return {x+y for x in a for y in b if x+y<=limit}

def phase(d,K):
    lim=(d<<K)-1
    D=[{d<<j for j in range(i,K,6)} for i in range(6)]
    T=[add(D[i-1],D[i-1],lim) for i in range(6)]
    Q=[T[i]|({d} if not i else set()) for i in range(6)]
    F=[Q[i]-D[i] for i in range(6)]
    for i in range(6):
        pred=add(F[i-1],T[i-1],lim)
        if i==1: pred |=add({d},T[0],lim)
        assert D[i]==Q[i]-pred
        assert F[i]=={x+y for x in D[i-1] for y in D[i-1] if x!=y and x+y<=lim}
    assert D[0]=={d*B**k for k in range((K+5)//6)}

def packed_sets(d,K):
    lim=d*B**K-1
    p={d*B**j for j in range(K)}
    C={d*pack(x) for x in range(1,2**K)}
    twop={2*x for x in p}
    assert C==(p|add(C,p,lim))-(twop|add(C,twop,lim))
    R=C-add(C,{63*x for x in p},lim)
    assert R=={d*(B**i-1)//63 for i in range(1,K+1)}
    delta={d}|{d+62*x for x in R}
    assert delta=={d*(pack(n+1)-pack(n)) for n in range(2**K)}

def grid(K):
    side=1<<K
    out={p:1+sum(d*pack(t) for t,d in zip(p,(1,4,16)))
         for p in product(range(side),repeat=3)}
    gamma=set(out.values())
    assert len(gamma)==side**3
    seed={1}
    for d in (1,4,16):
        seed={x+d*pack(t) for x in seed for t in range(side)}
    assert seed==gamma
    shifts=[]
    for idx,d in enumerate((1,4,16)):
        S={d*(B**j-(B**j-1)//63) for j in range(K+2)}
        nxt={}
        for p,g in out.items():
            hit={g+s for s in S if g+s in gamma}
            if p[idx]==side-1:
                assert not hit
            else:
                t=list(p);t[idx]+=1
                assert hit=={out[tuple(t)]}
                nxt[g]=hit.pop()
        shifts.append(nxt)
    for b in (1,2):
        expected={g for (i,j,r),g in out.items() if i<=b*r}
        seen={g for (i,j,r),g in out.items() if not i}
        for step in range(side):
            T={shifts[2][v] for v in seen if v in shifts[2]}
            seen |= T
            for _ in range(b):
                T={shifts[0][v] for v in T if v in shifts[0]}
                seen |= T
        assert seen==expected
    print("grid:",len(gamma),"sites;",len(gamma)*3*(K+2),"tested increments")

def tape(N,K):
    old=[0]*K
    for r in range(N):
        cur=[];a=1
        for k in range(K):
            b=(old[k]^a) if r else 0
            cur.append(b)
            a&=1-b
        assert sum(b<<k for k,b in enumerate(cur))==r%(1<<K)
        assert a==int(r%(1<<K)==0)
        old=cur
    # A sample head visits the growing right edge and returns. The immutable
    # bit convention is independently tested against the explicit tape.
    for r in range(73):
        W=10;cells={}
        for t in range(2*W+1):
            if not t:
                cells={0:(r&1,1,0)}
            else:
                blank=(-1,0,0)
                pairs={x:(cells.get(x-1,blank),cells.get(x,blank)) for x in range(-t+1,t+1)}
                new={}
                for x in range(-t,t+1):
                    l,u=pairs.get(x,(blank,blank));v,h=pairs.get(x+1,(blank,blank))
                    assert u==v
                    bit=(r>>t)&1 if x==t else u[0]
                    head=total=0
                    for z,step in ((l,1),(h,-1)):
                        if z[1]==step:
                            total=z[2]+z[0]
                            head=-1 if x==W else z[1]
                    new[x]=(bit,head,total)
                cells=new
            x=min(t,2*W-t)
            assert [i for i,v in cells.items() if v[1]]==[x]
            for i,v in cells.items():
                assert v[0]==((r>>i)&1 if i>=0 else -1)
            if t==2*W:
                assert cells[0][2]==sum((r>>i)&1 for i in list(range(W))+list(range(W,0,-1)))
    print("read-only input:",N*K,"boundary bits; 73 right-edge return traces")

def oscillator(c,K):
    w=(B**(c-1)-1)//63
    P=63*w+1; Q=64*P
    limit=K*c
    U=[B**k for k in range(limit+1)]
    grid={x+4*y for x in U for y in U}
    diag={5*x for x in U}
    high={(Q+4)*x for x in U}
    S={}
    for s in (0,c-1):
        z=5*B**s
        hit=set()
        step=1
        path_x, path_y = set(), set()
        while True:
            if z in diag:
                step=1; hit.add(z)
            if z in high: step=4
            (path_x if step == 1 else path_y).add(z)
            u={z+63*step*p for p in U if z+63*step*p in grid}
            if not u:break
            assert len(u)==1
            z=u.pop()
        assert hit=={5*B**j for j in range(s,limit+1,c)}
        # Evaluate the two set equations independently of the path above.
        # Each round propagates just the newly reached points.
        horizontal, vertical = {5*B**s}, set()
        dx, dy = {63*p for p in U}, {252*p for p in U}
        seen_x, seen_y = set(), set()
        while horizontal or vertical:
            seen_x.update(horizontal)
            seen_y.update(vertical)
            I = {x+d for x in horizontal for d in dx} & grid
            J = {y+d for y in vertical for d in dy} & grid
            horizontal = ((I-high) | (J & diag)) - seen_x
            vertical = ((I & high) | (J-diag)) - seen_y
        assert (seen_x, seen_y) == (path_x, path_y)
        assert seen_x.isdisjoint(seen_y)
        assert seen_x & diag == hit
        assert seen_y & high == {(Q+4)*B**j for j in range(s,limit-c+1,c)}
        S[s]=hit
    def M(s,D):
        Z={D*p for p in U}
        result={z+(D-5)*p for z in S[s] for p in U if z+(D-5)*p in Z}
        assert result=={D*B**j for j in range(s,limit+1,c)}
        return result
    bad=({16*p for p in U}-(M(0,16)|M(c-1,16))) | {16,16*Q}|M(c-1,16*(Q-1))
    return bad,S[0]-{5,5*Q}

def mask(c,k):
    bad,active=oscillator(c,k)
    L=c*k
    C={16*pack(r) for r in range(1<<L)}
    candidates=set()
    for v in C:
        if v and all(v-u not in C for u in bad if u<=v):
            candidates.add(v)
    allcodes=0
    for t in range(L+1):
        if 5*B**t not in active: continue
        expected=set()
        for bits in product((0,1),repeat=t//c-2):
            u=(0,0)+bits
            r=sum((bit+(1<<(c-1)))<<(c*j) for j,bit in enumerate(u))
            expected.add(r)
        actual={r for r in range(1<<(t-1),1<<t) if 16*pack(r) in candidates}
        assert expected==actual
        allcodes+=len(actual)
    print("mask:",c,"all",1<<L,"tapes;",allcodes,"valid candidates")
    return allcodes

def block_probe(n):
    # n labels a test of the address formula, not the final circuit size.
    l=13+2*(n+2)
    R=2*100**(l+5); C=2*100**(l+8)*R
    def primitive(s,t,u,p):
        return (C//100)*t+C//100**(s+5)+u*(R//10000)+2*100**s+p
    Z=(primitive(1,10,15000,1)+primitive(4,2037,7554,1)
       +primitive(14+n-2,23000+10000*(n-2),2880,0))
    K=10000*(n+5)*C;J=K//4
    ha=max(65*J,Z).bit_length()
    c=(ha+5)//6
    Q=B**c
    assert max(65*J,Z)<Q
    field=lambda x:format(x,'0%db'%(6*c))
    total=0
    for m in range(11):
        for x in product((0,1),repeat=m):
            payload=(0,0)+x[::-1]
            r=sum((bit+(1<<(c-1)))<<(j*c) for j,bit in enumerate(payload))
            t=1<<(c*(m+2))
            assert r<t<=2*r
            logical=1+5*pack(t)+16*pack(r)
            assert logical>(B**(c-1)-1)//63
            address=Z+K*(logical-1)
            coded=(bin(21*J)[2:]+''.join(field(J*(1+64*bit)) for bit in x)+field(J)+field(Z))
            assert coded.startswith("1") and coded==bin(address)[2:]
            assert len(coded)==6*c*(m+2)+(21*J).bit_length()
            total+=1
    print("address substitution: n0 =",n,"c =",c,"words =",total)

if __name__=="__main__":
    for d in (1,4,16,62,63,16*(64**9-1)-5):
        phase(d,144)
    for d in (1,4,16,62,248,992):
        packed_sets(d,13)
    print("six seeds: powers through 144 binary places and packed sets through 13 digits")
    grid(5);tape(4096,18)
    for c in (3,4,5,8,19,32):
        oscillator(c,6)
    print("two-direction walks: c=3,4,5,8,19,32; six complete strides from 0")
    for c,k in [(3,5),(4,4),(5,3),(6,2),(7,2),(8,2)]:mask(c,k)
    for n in (11,15,23):block_probe(n)
    print("PASS finite regressions; see manuscript for the unbounded-parameter proof.")
