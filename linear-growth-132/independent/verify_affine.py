"""Finite checks for the affine reduction. No reliance on pre-existing scripts."""
from itertools import product
def T(k,a,b,c):
    assert k>0 and min(a,b,c)>=0
    return ((1+a//k)^(1+b//k))==1+c//k
def D(k,x):
    return T(k,2*x-1,2*x,0)
def dy(x):
    return x>0 and not x&(x-1)
def cap(b,q):
    k=b-1;a=q-3*k-1
    return k>=1 and a>=0 and T(k,a,a+k,2*a+2*k)
def pp(x,y,z,u,b,q):
    X,Y,Z=2*x+1,2*y+2,4*z+4*x+2*y+2
    v=X+Y-u
    if not (u>=max(X,Y) and v>=1 and b<=u<=2*b and Z<=4*q):return False
    return T(u,X,Y,2*u) and q>=2 and T(1,q-2,q-1,2*q-2) and cap(b,q) and D(4*u,4*Z) and D(4*u+1,4*Z+v)
def sparse(x,h):
    while x:
        x,a=divmod(x,h)
        if a>1:return False
    return True
def test():
    count=0
    for k in range(1,37):
        for u in range(400):
            assert D(k,u+k)==(u%k==0)
            assert (((1+u//k)==(1+(u+k-1)//k)))==(u%k==0)
            for v in range(12):
                for w in [v^u,(v^u)+1]:
                    assert T(k,4*k*u,4*k*v+k,4*k*w+2*k)==((u^v)==w)
                    count+=1
    print('copy and divisibility',count)
    count=0
    for A in range(1,7):
        for B in range(A+1,15):
            for R in range(B+1,2*B):
                H=1<<((A+B)*(A+R)).bit_length()
                masks=[x+y*H+z*H*H for x,y,z in product((0,1),repeat=3)]
                for W in (1,2):
                    t=H**W
                    for a,b,c,d in product(masks,repeat=4):
                        ok=(A*t+R)*(A*a+B*b)==(A*t+B)*(A*c+R*d)
                        assert ok==(a==c==t*b and b==d)
                        count+=1
    print('paired sparse shifts',count)
    count=0
    for q in (4,8,16,32,64,128):
        for x,y in product(range(q//2),repeat=2):
            z=x*y
            if z>=q//2:continue
            h=max(1,x.bit_length())
            Q=q**h;M=(Q-1)//(q-1)
            A=sum((x>>i)*q**i for i in range(h))
            B=sum((y<<i)*q**i for i in range(h))
            Div=A//q;R=A-2*Div;C=B&(q*R-R)
            S=sum(((z%(q//2))-(x%(2**i))*y)*q**i for i in range(h))
            E=S//q
            assert A==x+q*Div and R&M==R and B==(2*q*B+y)&(Q-1)
            assert S==z+q*E and S==E+C
            assert all(0<=w<Q and not w&(q*M//2) for w in (A,B,C,Div,E,R,S))
            count+=1
    print('packet witnesses',count)
    count=0
    for b in range(2,500):
        for i in range(1,24):
            q=2**i
            if cap(b,q):assert q<=b*b
        if dy(b):assert cap(b,b*b)
    count=0
    for x,y in product(range(100),repeat=2):
        X,Y=2*x+1,2*y+2
        u=max(X,Y);b=1<<(u.bit_length()-1)
        assert pp(x,y,x*y,u,b,b*b)
        for z in (0,x*y+1,2*x*y+1):
            assert pp(x,y,z,u,b,b*b)==(z==x*y)
        count+=1
    print('five-atom product witnesses',count)
    count=0
    for x,y in product(range(5),repeat=2):
        X,Y=2*x+1,2*y+2
        for u in range(max(X,Y),X+Y+1):
            for b in range(max(2,(u+1)//2),u+1):
                for q in range(2,300):
                    if not (cap(b,q) and dy(q) and T(u,X,Y,2*u)):continue
                    for z in range(300):
                        if pp(x,y,z,u,b,q):assert z==x*y
                        count+=1
    print('five-atom residual checks',count)
    print('PASS')
if __name__=='__main__':test()
