"""Independent arithmetic checks for the timing and extraction lemmas.
Run with python3 -B timing.py (assertions enabled). Does not import kernel.py.
This is not a numerical simulation of the enormous games.
"""
from itertools import product
from functools import lru_cache

def merge(L):
    o=[]
    for x,y in sorted(L):
        assert x<=y
        if o and o[-1][1]+1>=x: o[-1]=(o[-1][0],max(o[-1][1],y))
        else:o.append((x,y))
    return o

def check_timing(beta,q,e):
    M=256
    k=8*(50*M+1)//51
    assert k==2008 and 51*k==8*(50*M+1)
    s=(1<<q)*(2*e+1)-beta
    A,L=27*s,8*(s+beta)
    F=M*L
    W=50*F
    b=27*beta+1
    assert k*b*10<L
    # Successive gate outputs by interval Minkowski addition and two negations.
    q1=[(A,A+L-1)]
    p=q1
    saved={1:p}
    for i in range(2,k+1):
        p=merge(q1+[(a+A+2*L,c+A+3*L-1) for a,c in p])
        assert len(p)==min(6,i)
        assert p[-1][1]==(51*i-16)*(L//8)-i*b
        if i in (5,k,k-8,k-16):saved[i]=p
    def Q(j,t):return any(a<=t<=c for a,c in saved[j])
    # Check the two nonlinear clock boundary gates by their actual delay chains.
    def reset(j,t):return Q(j,t-L-j*b+1)
    def trigger(j,t):return Q(j-8,t-52*L-(j-8)*b)
    @lru_cache(None)
    def clk(j,f,t):
        if reset(j,t):return False
        assert t-f>=34*L and t-52*L-(j-8)*b>A
        return not (not(trigger(j,t) or clk(j,f,t-f)))
    samples=0
    for j in [k,k-8]:
        w0=W-((k-j)//8)*51*L
        assert saved[j][-1][0]+L+j*b-1<=34*L
        assert reset(j,w0-1) and not reset(j,w0)
        assert trigger(j,w0) and not trigger(j,w0+1)
        for f in [F,F+1]:
            for i in range(4):
                for d in [-1,0,1,L-1,L,f-1,f]:
                    t=w0+i*f+d
                    assert clk(j,f,t)==(t>=w0 and (t-w0)%f==0)
                    samples+=1
    for j in range(M+1):
        for f in [F,F+1]:
            for t in [W-L,W,W+j*L,W+j*L+1,W+j*L+f]:
                a=clk(k,f,t-j*L)^(j%2)
                c=clk(k-8,f,t-(j+51)*L)^((j+51)%2)
                assert a!=c
                assert (a^(j%2))==(t>=W+j*L and (t-W-j*L)%f==0)
                samples+=1
    # The parity reader samples the fast clock without any delayed taps.
    # It resets on coincident pulses and flips on all other frames.
    y=F+1
    bit=True  # arbitrary prior state: the first pulse forces zero
    for frame in range(19):
        t=W+frame*F
        assert clk(k,F,t)
        bit=False if clk(k,y,t) else not bit
        assert bit==(frame%y)%2
    def odd(x):return x//(x&-x)
    assert (odd(y-1)-1)//2==e
    # First-frame marker and masks for both positive copies.  The
    # complementary shifted pulse comes from the opposite-parity chain.
    for h in range(6):
        an=W+h*F
        assert (not clk(k,F,an-F))==(h==0)
        for slot in range(M):
            for eps in (0,1,L-1):
                t=an+slot*L+eps
                for delay in (127,128):
                    twin=(delay%2==0)
                    t0=t-L-(delay+51*twin)*L
                    blocked=not clk(k-8*twin,F,t0)
                    assert blocked==(slot!=delay+1 or eps!=0)
    # P_r and Q'_r: two positive copies one slot apart.  The integer
    # check below includes boundary samples from the startup interval.
    def start(n):return (n-1)*F
    def u(n):return start(n)+128*L
    bad={A,A+1,A+L//2,A+L-1}
    def outputs(word,j):
        return {u(n)+j*L for n in word}|bad
    p={51,52,54,60,61}
    q={51,57,58,65}
    for word in (p,q,set()):
        x,x1=outputs(word,0),outputs(word,1)
        for n in range(51,140):
            at=u(n)-2*L
            a=at-254*L in x
            bb=at-253*L not in x1
            assert a==(n-1 in word) and bb!=a
        for other in (p,q,set()):
            y=outputs(other,0)
            direct={i+j for i in word for j in other}
            raw={i+j for i in x for j in y}
            late={i+j for i in x1 for j in y}
            assert {t//F+1 for t in raw if t>=W and t%F==0}==direct
            assert {t//F+1 for t in late if t>=W and t%F==L}==direct
            for n in range(51,140):
                at=u(n)-2*L
                a=at-126*L in raw
                bb=at-125*L not in late
                assert a==(n in direct) and bb!=a
    resets=[(a+L+k*b-1,c+L+k*b-1) for a,c in saved[k]]
    # Startup. S+S starts at 2*A; an extra unit makes the new NOR
    # support inclusive of 2*A+L. Reuse the actual Q5 intervals.
    lo,hi=A,2*A+L
    guard=[(lo+L,hi+L)]
    guard.extend((lo+a+L,hi+c+L) for a,c in saved[5])
    assert merge(guard)==[(A+L,7*A+15*L-5)]
    assert merge(resets+guard)==[(A+L,W-1)]
    assert 2*(A+L)<10*L<W
    assert 131*L<128*L+A<129*L+(A+L)<135*L<F
    assert A+8*(s+1)<A+L<=A+9*(s+1)
    assert 13+4*9==49 and 13+4*(9+1)==53
    # The last startup discrepancy in the readout column precedes
    # every genuine deletion and is later than any isolated single.
    z0=A+L-1-19*s
    assert 13*s<z0==16*s+8*beta-1<W-19*s
    return samples

def table_check():
    # Truth tables of three input bits: prior, sum, tap.  Compute the
    # actual NORs of mismatches, rejecting rows and accepting rows.
    def nor(it): return not any(it)
    states=list(product((0,1),repeat=3))
    count=0
    for i,values in enumerate(states):
        rails=[(v,1-v) for v in values]
        row=[nor(rails[j][bit] for j,bit in enumerate(test)) for test in states]
        assert sum(row)==1 and row[i]
        for table in product((0,1),repeat=len(states)):
            stored=nor(r for r,v in zip(row,table) if not v)
            intermediate=nor(r for r,v in zip(row,table) if v)
            duplicate=nor([intermediate])
            assert stored==duplicate==table[i]
            count+=1
    return count

def clock_bits():
    # Read the coincidence latch literally on consecutive frame indices.
    checks=0
    for F in (256,512,768,1024,2048,4096):
        y=F+1
        bit=True
        for frame in range(3*y):
            t=frame*F
            bit=False if t%y==0 else not bit
            assert bit==(frame%y)%2
            checks+=1
        # Powers delayed to h_k=51(2^k+4). Bit zero is not used.
        P={51*(1<<j) for j in range(129)}
        H={p+204 for p in P}
        history=[{h for h in H if ((h-153-51)%y)%2}]
        for j in range(7):
            history.append(H & {h+p for h in history[-1] for p in P})
        prefix=0
        for t in range(1,17):
            z=51*(256**t+4)
            byte=sum((z in history[j])<<j for j in range(8))
            assert byte==51*256**t//y%256
            prefix=256*prefix+byte
            if F==256 and t<=2: assert byte==(50,205)[t-1]
            if prefix and 51*256**t//prefix==1+51*256**t//(prefix+1):
                assert y==51*256**t//prefix
                break
        else:
            raise RuntimeError('denominator not recovered')
    return checks

if __name__=='__main__':
    print('timing boundary cases:',sum(check_timing(*c) for c in [(11,49,0),(9973,57,7),(1<<39,91,130)]))
    print('Boolean table inputs and outputs:',table_check())
    print('parity-latch frames:',clock_bits())
