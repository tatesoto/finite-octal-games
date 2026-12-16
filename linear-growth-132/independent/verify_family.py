"""Independent family audit; Python 3.10+, run without -O. No other files needed."""
from itertools import product
from math import gcd
D0=(1,5,23)
D1=(5,7,9,12,15,43,45,84,108,132)
A=(2,0,2,4,0,2,0,4,2,0,2,4,5,4,0,4,5,4)
B=(94,96,142,144,154,156,166,168,190,192,202,204,214,216,262,264)
def h(n):
    if n==0 or n==3:return 0
    t,r=divmod(n-1,12);r+=1
    return A[t%18] if r in (10,12) else r%2+2*((t%2)^int(r==3 or r==8))
def g(k,n):
    z=h(n)
    if z<4 or k is None:return z
    return z+4*(max(0,n-94)//(216*k))+int(n in (216*k-14,216*k-12))
def block(k,n):
    """Full address of high n for a variable divisor parameter."""
    return ((n-94)//(216*k) if n>=94 else 0), h(n)-4+int(n in (216*k-14,216*k-12))
def actual(k,N):
    vals=[0];d=216*k-87 if k else N
    first=None
    for n in range(1,N+1):
        s={vals[n-j] for j in D1 if j<n}
        if n in D0:s.add(0)
        s.update(vals[i]^vals[n-d-i] for i in range(1,(n-d)//2+1))
        v=0
        while v in s:v+=1
        assert v==g(k,n),(k,n,v,g(k,n))
        assert min(v,4)==min(h(n),4)
        if v!=h(n) and first is None:first=n
        vals.append(v)
    assert first==(216*k-14 if k else None)
    return max(vals)

def N(k,i):return 216*k*(i-1)+94
def T(k,a,b,c):
    assert k>0 and min(a,b,c)>=0
    return g(k,216*a+94)^g(k,216*b+94)==g(k,216*c+94)
def div(k,a):return T(k,2*a-1,2*a,0)
def power(A):return A>=2 and T(1,A-2,A-1,2*A-2)
def square(P,Q):
    if not power(P) or not power(Q):return False
    k,L=P-1,Q-1
    return div(k,L) and L>=3*k and T(k,L-3*k,L-2*k,2*L-4*k)
def mult(B0,P,Q,x,y,z,w):
    return (1<=min(x,y,z) and max(x,y,z)<B0 and square(B0,P) and
        square(P,Q) and y<w<Q and div(P,w) and div(P-1,w-y) and div(P+x,w+z))
def logic():
    for k,t in product(range(1,16),range(1,400)):
        assert g(k,N(k,t))==4*t
        assert (g(k,N(k,t))^g(k,N(k,t+1))==g(k,N(k,2*t+1)))==((t&(t+1))==0)
        assert div(k,t)==(t%k==0)==(g(k,216*t-122)!=g(k,216*t+94))
    for i in range(1,5001):assert power(i)==(i>=2 and i&(i-1)==0)
    for a,b in product(range(1,25),range(1,52)):
        assert square(2**a,2**b)==(b==2*a)
    for B0 in [2,4,8]:
        P,Q=B0**2,B0**4
        for x,y,z in product(range(1,B0),repeat=3):
            # P | w forces w to lie in this list.
            out=[w for w in range(P,Q,P) if mult(B0,P,Q,x,y,z,w)]
            assert out==([P*y] if x*y==z else [])
    print('Fixed parameter Mersenne witness, divisibility, powers, square and product: PASS')
    # Rectangular decomposition for c*k; zero exceptions and exact boundary residues included.
    for k,c,q in product(range(1,9),range(1,6),range(0,10)):
        for r in range(216*k):
            n=216*k*q+r
            base=h(r if not q else 216+r)
            assert base==h(n)
            if base<4:
                assert g(c*k,n)==base
                continue
            band=1+max(0,(q-(r<94))//c)
            tag=base-4+int(q==c-1 and r in (216*k-14,216*k-12))
            assert g(c*k,n)==4*band+tag
            assert block(c*k,n)==(band-1,tag)
    print('Common-parameter rectangles: 388800 mark evaluations PASS')

def probes():
    for k in range(1,10):
        L=216*k
        for e in range(1,k+3):
            x0=L+94
            win=[i for i in range(L) if g(k,x0+i)!=g(k,x0+i+216*e)]
            exp=[216*q+c-94 for q in range(k) for c in B if q+e>=k]
            assert win==exp
            assert len(win)==16*min(e,k)
            S=set(win)
            period=next(u for u in range(1,L+1) if L%u==0 and all((i+u)%L in S for i in S))
            assert period==(L if e<k else 216)
            if e<k:
                gaps=[v-u for u,v in zip(win,win[1:]+[win[0]+L])]
                assert max(gaps)==216*(k-e)+46 and gaps.count(max(gaps))==1
    print('Moving two-heap probes and exact least periods: 63 cases PASS')
    for k in range(1,13):
        for ell in (k+1,k+4,None):
            N=216*k-14
            lim=N+154
            changes=[i for i in range(lim+1) if g(k,i)!=g(ell,i)]
            assert changes[:3]==[N,N+2,N+108]
            best=min(i+j for i in changes for j in range(1,lim-i+1)
                    if (g(k,i)==g(k,j))!=(g(ell,i)==g(ell,j)))
            assert best==lim
            # Native equality of all tuples smaller than the first change.
            # Test all residual XORs obtainable with any number of positive heaps.
            common=[{0}]
            for cost in range(1,48):
                common.append({v^h(a) for a in range(1,cost+1) for v in common[cost-a]})
            best=min(i+t for i in changes if i<=N+47 for t in range(N+48-i)
                     if any((g(k,i)==v)!=(g(ell,i)==v) for v in common[t]))
            assert best==N+47
            assert g(k,N)!=g(ell,N)==g(k,46)^g(k,1)==g(k,154)
    print('Minimum distinguishing totals with 2 or any number of heaps: 36 pairs PASS')
if __name__=='__main__':
    assert actual(None,800)==5
    cnt=0
    for k in [*range(1,13),16,21,29]:
        N0=max(3000,648*k+180)
        print('k=%2d n<=%5d max=%3d first change=%4d'%(k,N0,actual(k,N0),216*k-14))
        cnt+=N0
    print('Independent mex count',cnt,'plus 800 no-split heaps PASS')
    probes()
    logic()

