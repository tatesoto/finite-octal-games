"""Check integer addresses for the one-splitting-digit construction.
No generator/verifier imports. Python 3.10+ with assertions enabled.
Usage: python3 -B check_addresses.py [odd n >= 5]  (default 15).
"""
from itertools import product, combinations_with_replacement
from collections import defaultdict,Counter
from hashlib import sha256
import sys

if not __debug__:raise ValueError("enable assertions")
n=int(sys.argv[1]) if len(sys.argv)>1 else 15
assert n>=5 and n%2
regular=tuple(j for j in range(n) if j!=1)
primary,aux=regular[::2],regular[1::2]
report=aux[-2:]
assert report==(n-3,n-1)
count=2*n+11
R=2*100**(count+5)
C=2*100**(count+8)*R
m=C//R-1
assert m%2 and (m+1)*R==C
col=lambda z:(z-1)%R+1
q=lambda z:(z-1)//R
x,g,lead={},{},{}
paired=set()
singles=set()
two=set()
pulse=set()
i=0
def primitive(time,phase,p):
    global i
    i+=1
    return time*C//100+C//100**(i+5)+phase*R//10000+2*100**i+p
def row(name,where,label,t,shape=singles):
    assert name not in x
    x[name]=where
    g[name]=label if isinstance(label,tuple) else (label,)
    lead[name]=t
    shape.add(name)
row("C",primitive(2500,3600,1),8,3)
row("O",primitive(10000,2400,1),12,5)
row("W",primitive(10000,1830,0),4,2)
row("V",primitive(3000,2710,1),8,3)
d=primitive(10,15000,1)
for a,time,phase,odd,label,t in [
    ("Q",500,16670,0,5,0),("M",1100,5150,1,5,1),
    ("D",2500,9674,1,9,3),("H",2500,6650,1,8,3),
    ("G",2500,7560,1,8,3),("J",2000,7220,0,8,2),
    ("I",2100,5109,0,8,2)]:
    row(a,primitive(time,phase,odd),label,t)
row('N',x['Q']-3*R,4,0)  # last actual tower donor, not formal Q
tt={j:10000*(n+5)+2*k for k,j in enumerate(report)}
for j in range(n):
    t=tt[j]-5020 if j in report else 5000 if j==1 else 24000+10000*j
    row("X"+str(j),primitive(t,2860 if j in report else 3100,0),8 if j==1 else (8,11),2,paired)
for j in regular:
    t=tt[j]+1-8030 if j in report else 20000+10000*j
    row("Y"+str(j),primitive(t,2960 if j in report else 2663,1),(8,11),5,paired)
assert i==count
contacts={}
def relation(a,b,c,activation):
    key=frozenset((a,b))
    assert key not in contacts
    assert x[a]+x[b]+d==x[c]
    contacts[key]=c,activation
def pre(a,b,kind=singles):
    row('p'+a,x[a]-x[b]-d,4,0,kind)
    relation('p'+a,b,a,1 if b=='Q' else 0)
def post(a,b,c,val,t,activation):
    row(c,x[a]+x[b]+d,val,t,singles if c in {"UV","WW","A","E","P","RR"} else pulse)
    relation(a,b,c,activation)
pre('M','Q')
for a in 'DHGVC':
    row('L'+a,x[a]-x['M']-d,4,1)
    relation('L'+a,'M',a,1)
    pre('L'+a,'Q')
for a in 'JI':pre(a,'LD')
for j in range(n):
    a='X'+str(j);pre(a,'LD',two)
    if j==1:continue
    b='Y'+str(j)
    row('F'+b,x[b]-x['Q']-d,4,4,paired)
    relation('F'+b,'Q',b,1)
    row('FF'+b,x['F'+b]-x['LD']-d,4,2,paired)
    relation('FF'+b,'LD','F'+b,0)
    pre('FF'+b,'LD',paired)
    post(a,'D','T'+str(j),11 if j in aux else 8,13,2)
    post(b,'D','U'+str(j),8,9,1)
row("FO",x["O"]-x["Q"]-d,4,4)
relation("FO","Q","O",1)
row("FFO",x["FO"]-x["LD"]-d,4,2)
relation("FFO","LD","FO",0)
pre("FFO","LD")
pre("W","LV")
post("W","LH","WW",4,4,0)
post("W","LG","E",12,4,0)
post("WW","LV","A",14,6,0)
post("A","O","P",6,12,2)
post("Y0","J","Z",4,8,0)
for j,k in product(primary,aux):
    h=str(j)+'_'+str(k)
    post('T'+str(j),'T'+str(k),'K'+h,4,27,3)
    post('K'+h,'P','B'+h,8,40,2)
post('V','D','UV',11,7,1)
post('C','D','RR',12,7,1)
terminals=['S0','R0','S1','R1']
for j,k in enumerate(report):
    post('T'+str(k),'D','S'+str(j),16+j,17,2)
    post('U'+str(k),'UV','R'+str(j),16+j,17,3)
assert [x[r] for r in terminals]==sorted(x[r] for r in terminals)
assert 0<x['R1']-x['S0']<d<C-(x['R1']-x['S0'])
assert len(x)==len(singles)+len(two)+len(paired)+len(pulse)
Dstar=1000+200*n
assert 99*C//1000<d<101*C//1000
marks=defaultdict(set)
for a,b in x.items():
    assert 3*C<b<Dstar*C and col(b) not in {1,2,4}
    marks[col(b)].add(a)
assert [v for v in marks.values() if len(v)>1]==[{'Q','N'}]
assert col(d) not in marks
assert x['Q']-(2*m+1)*R>2*C
for a,b in product(x,repeat=2):
    if col(x[a])!=col(x[b]):assert (x[a]-x[b])%C>100*R
assert all(x[a]%2==0 for a in x if lead[a]==0)
# Nominal values from the proposed rule, instantiated without coefficient vectors.
def nominal(a):
    if a=='N':return 2
    if a[0] in 'TBPS':return 2
    if a in {'R0','R1'}:return 3
    if a[0]=='K':return 3
    return x[a]%2
requirements={2:False,4:True}
def prescribe(z,v):
    assert 0<=v<=3 and z%2==v%2
    j=col(z)
    assert j not in {1,2,4}
    flip=bool((q(z)%2)^(v//2))
    if j%2:assert not flip
    else:assert requirements.setdefault(j,flip)==flip
for name in x:prescribe(x[name],nominal(name))
hits=Counter()
for a,b in combinations_with_replacement(x,2):
    hits['HH']+=1
    z=x[a]+x[b]+d
    found=marks.get(col(z),set())
    rule=contacts.get(frozenset((a,b)))
    if rule:
        c,r=rule
        assert found=={c} and z==x[c] and nominal(c)==r
        # T requires X=11, so this activation starts later than the
        # unconditional glider; all other earliest coefficients match.
        assert lead[c]-(lead[a]+lead[b]+1)==(7 if c[0]=='T' else 0)
        hits['HH assigned']+=1
    elif found and (a in terminals or b in terminals):
        zt,xx=(a,b) if a in terminals else (b,a)
        assert zt[0]=='S' and xx.startswith('X') and int(xx[1:]) in primary
        assert found=={'K'+xx[1:]+'_'+str(report[int(zt[1:])])}
        assert max(g[xx])<16<=min(g[zt])
        hits['HH harmless high to K']+=1
    elif found:
        assert 'N' in (a,b)
        pad=b if a=='N' else a
        assert found=={pad[1:]} and pad[0] in 'Fp'
        assert z%2 and g[pad]==g['N']==(4,)
        hits['HH harmless']+=1
    for va,vb in product(g[a],g[b]):
        y=va^vb
        if rule:
            match=True
            if c.startswith('T'):match=(va if a[0]=='X' else vb)==11
            elif c=='Z' or c.startswith('U') and c!='UV':match=(va if a[0]=='Y' else vb)==8
            assert (y==r)==match
            assert match or (y%2!=z%2)
        if y>3 or y%2!=z%2 or rule:continue
        assert not found
        prescribe(z,y^2)
        hits['HH low exclusions']+=1
assert len(contacts)==hits['HH assigned']

for a,b in product(x,repeat=2):
    hits['HL ordered']+=1
    if a in terminals and b in terminals:continue
    # Include all UV targets, even unreachable ones, to reproduce the
    # stronger certificate (intentional overcoverage).
    if a in singles|two and a!="UV" and lead[a]<lead[b]+1:
        first=x['Q']-(2*m+1)*R if b=='N' else x[b]
        last=x[a]+(C-2*R if a in two else 0)
        assert last-first-d < (Dstar+10)*C
        continue
    z=x[a]-x[b]-d
    for u,v in product(g[a],g[b]):
        req=u^v
        if req>3 or req%2!=z%2:continue
        found=marks.get(col(z),set())
        if found:
            if a=='W' and b=='LV':partner='pW'
            elif a=='WW' and b=='LH':partner='W'
            elif a=='M' and b=='Q':partner='pM'
            elif a[0]=='L' and b=='p'+a:partner='Q'
            elif a.startswith('F') and b=='LD':partner=('p'+a if a.startswith('FF') else 'F'+a)
            elif a[0] in 'UT' and b=='D':partner=('V' if a=='UV' else ('X' if a[0]=='T' else 'Y')+a[1:])
            else:partner=None
            if partner:
                assert b in singles and b!='N'
                assert z==x[partner] and partner in found
                assert contacts[frozenset((partner,b))][0]==a
                margin=lead[a]-lead[b]-1-lead[partner]
                if a in singles:
                    assert partner in singles and not margin
                elif a in paired:
                    assert partner in paired and not margin
                else:
                    assert a in pulse and partner in paired and margin>=0
                hits['HL guaranteed pair']+=1
                continue
            if b=='N' and a.startswith('L'):
                assert found=={'p'+a} and z==x['p'+a]+3*R
            else:
                assert found=={'D'} and z==x['D']
                assert (a.startswith('T') and b=='X'+a[1:]) or (a.startswith('U') and b=='Y'+a[1:]) or (a=='UV' and b=='V')
            hits['HL marked ordinary']+=1
        prescribe(z,req^2)
        hits['HL exclusions']+=1

for a,b in product(terminals,repeat=2):
    z=x[a]-x[b]-d
    assert col(z) not in marks and -C<z<0
    prescribe(z,1 if a[0]==b[0] else 2)
    hits['HL interterminal']+=1

table={
    'V':'pM LH pLD LD','D':'pM LH pLD LV J','J':'LV M LH pM','I':'LV pJ LH pM',
    'H':'pM LV pLD Q','G':'pM LD pLD Q','M':'pLD','C':'pM LV pLD LD',
    'X':'LV pI LH pM J V','T':'LV M LD pM','Ts':'LV M LD pM V J H','Tt':'LV pJ LD pM V J H',
    'Y':'pM LV pLD LD V J','U':'pM LV pLD Q','Ut':'pM LD pLD LV',
    'O':'pM LV pLD LD J V I G','A':'LD pLD LH pM V I H J O E',
    'E':'LD pI LV pM V J H D','P':'LV pM','B':'LV pI LD pM',
    'UV':'pM LV pLD Q J H I','RR':'pM LD pLD LV J H I V',
    'S':'LV pM LD pLD V J H I O A RR E','R':'pM LD pLD LV J H I V E RR A O'}
for a,labels in g.items():
    low=set(range(4,min(16,max(labels))))-set(labels)
    if a=='Q':
        assert low=={4} and 3<=m<=2*m+1 and m%2
        continue
    key=a[0] if a[0] in 'XTUYB' else a
    if key=='T' and labels==(11,):key='Ts'
    if a in ('UV','RR'):key=a
    elif key in ('T','U','Ts') and int(a[1:]) in report:key=a[0]+'t'
    elif a in terminals:key=a[0]
    spec=table.get(key,'').split()
    if a=='X1':spec=spec[:4]
    assert len(spec)==len(low)
    for option,b in zip(sorted(low),spec):
        assert b in singles
        z=x[a]-x[b]-d
        assert col(z) not in marks
        t=9 if a[0]=='X' and option>8 else lead[a]
        assert t>lead[b]
        if t==lead[b]+1:assert z>4*R
        assert z+(t-lead[b]-1)*(Dstar+10)*C>4*R
        prescribe(z,option^g[b][0])
        hits['Table cover']+=1
J={r for r,b in requirements.items() if b}
def bg(z):
    return z%2+2*((q(z)%2)^int(col(z) in J))
assert 4 in J and 2 not in J and bg(x['N'])==2
assert bg(d)==3
# Build witness options forward from every fixed donor, without using table.
for a in x:
    if a=='Q':continue
    for t in ([2,9] if a[0]=="X" else [lead[a]]):
        found=set()
        for b in singles:
            z=x[a]-x[b]-d
            if col(z) in marks:continue
            if (t-lead[b]-1)*(Dstar+10)*C+z<=2*R:continue
            assert len(g[b])==1
            found.add(bg(z)^g[b][0])
        need=set(range(4,min(16,max(g[a]))))-set(g[a])
        if a[0]=='X' and t<9:need-={9,10}
        assert need<=found and not (set(g[a])&found)
        hits['Forward fixed covers']+=len(found)
diff=defaultdict(set)
for a,b in product(x,repeat=2):
    diff[(x[b]-x[a])%R].add((a,b))
assert not diff[d%R]
wires={('S0','R1'),('R0','S1')}
for i in regular:
    y='Y'+str(i)
    assert x[y]-2*R-x['X1']>2*R
    assert x['X'+str(i)]-x['U'+str(i)]>2*R
    wires.add(('X1',y))
    wires.add(('U'+str(i),'X'+str(i)))
    for j in primary:
        wires.add(('T'+str(j),y))
        for k in aux:wires.add(('B'+str(j)+'_'+str(k),y))
for a,b in wires:
    w=x[b]-x[a]
    assert w%2 and diff[w%R]=={(a,b)}
hits['Distinct wires']=len(wires)
print('n:',n,'marks:',len(x),'paired:',len(paired),'even assignments:',len(requirements)-2,'J:',len(J))
print('SHA256 of comma-separated, sorted J:',sha256(','.join(map(str,sorted(J))).encode()).hexdigest())
for key,v in hits.items():print(key,v)
# Compressed exact scans on the column coordinate k of Q+kR and of the
# other pulse shapes. These calculations use the shipped (huge) m, not a
# small substitute. Between listed breakpoints every condition depends on k%2.
def mex(options):
    g=0
    while g in options:g+=1
    return g

def sample(left,right,edges):
    cuts=sorted({left,right}|{p for p in edges if left<p<right})
    return [j for a,b in zip(cuts,cuts[1:]) for j in range(a,min(a+2,b))]

def tower(k):
    if k==0:return 5
    if -2*m-1<=k<=-3 and k%2:return 4
    return 2*((k%2)^int(k< -m-1))

def q_whole(k):
    return k==0 or -2*m-1<=k<=-m-2 and k%2

# Far to the left the even-column rule uses the opposite phase; on the
# first page this is initialized by J symmetric-difference {Q mod R}.
# From Q-(2m+1)R onward both predecessors are positive. The right endpoint
# below includes both last high images and a plain post-contact segment.
breaks={-2*m-1,-m-1,-2,0,1}
probes=sample(-2*m-1,m+4,{e+s for e in breaks for s in (0,1,m)})
for k in probes:
    site=x['Q']+k*R
    assert site>m*R
    options={1,3,tower(k-1),tower(k-m)}
    if q_whole(k):options.add(0)
    assert mex(options)==tower(k),k
print("Q tower exact parity pieces:",len(probes))

# Single pulse, finite pair of pX seeds, pair from two seeds and
# full relay. Test both parity possibilities for each pair mode.
M=m+1
def check_shape(base,kind):
    opposite={1,3} if base%2==0 else {0,2}
    def high(k):
        if k<0:return False
        if kind=="single":return k==0
        if kind=="pX":return k in (0,m-1)
        return k%M in (0,m-1)
    def expected(k):
        if high(k):return 4
        if kind in ('glider','fed') and k>=0 and k%M==m:
            return base%2
        return base^(2*(k%2))
    def extra(k):
        if kind=="single":return k==0
        if kind=="pX":return k in (0,m-1,m)
        if kind=="fed":return high(k)
        return k in (0,m-1)
    cuts={j*M+a for j in range(4) for a in (0,1,m-1,m,m+1)}
    reps=sample(0,3*M,{e+s for e in cuts for s in (0,1,m)})
    for k in reps:
        options=opposite|{expected(k-1),expected(k-m)}
        if extra(k):options.add(base)
        assert min(4,mex(options))==expected(k),(base,kind,k)
        if high(k):
            assert expected(k-1)<4 and expected(k-m)<4
    return len(reps)

total=sum(check_shape(b,"single") for b in (0,1,2,3))
total+=check_shape(0,'pX')+check_shape(0,'glider')+check_shape(1,'glider')+check_shape(1,'fed')+check_shape(0,'fed')
print("Nine column shapes, compressed parity pieces:",total)

# Every 2R window has the untouched 1,2,4 columns in both phases.
assert all(col(z) not in (1,2,4) for z in x.values())
assert {bg(1),bg(R+1)}=={1,3} and {bg(2),bg(4)}=={0,2}

# Exact locations and labels for arbitrary true gate inputs.
for parent in paired:
    if x[parent]%2:
        assert parent[0]=='Y'
    else:
        assert parent[0]=='X' or parent.startswith(('pFF','FF','FY'))
for parent in pulse:
    if x[parent]%2:
        assert parent[0] in 'UKR'
    else:
        assert parent[0] in 'TBZS' and bg(x[parent])==(0 if parent[0]=='Z' else 2)
for at in (0,-2):
    # Y twin/main samples master X1 exactly at main/plain.
    assert ((at+2) in (0,-2))==(at==-2)
    for active in (False,True):
        raised=active or at==-2
        gy=mex(set(range(8))|{9,10}|({8} if raised else set()))
        assert ((gy^9)==1)==((gy^8)==0)==(at==0 and not active)
        gx=mex(set(range(8))|{9,10}|({8} if at==0 and active else set()))
        assert ((gx^9)==2)==(at==0 and active)
assert 8^11==3 and 4^4==0 and 4^6==2 and 14^12==2 and 11^9==2 and 8^9==1

# The master column directly determines divisibility by C.
# On X1+2R*j the loss vanishes in precisely the two consecutive residues
# -1 and 0 modulo c. The center has odd offset and Z has another column.
c=C//(2*R)
assert C==2*R*c and c>2 and c%(2*R)==0
assert 'X1' in paired and bg(x['X1'])==0
assert col(x['X1'])!=col(x['Z'])
assert {v for v in paired|pulse if col(x[v])==col(x['X1'])}=={'X1'}
assert {n//2%c for n in (0,-2)}=={0,c-1}
# A shift preserving the two exceptional residues sends 0 to 0 or -1.
assert [d0 for d0 in (0,c-1) if {(j+d0)%c for j in (0,c-1)}=={0,c-1}]==[0]
print("Master, relay activation and X1 period checks passed.")

# Actual large affine instance bounds and normalized supports; choose
# several parameters without stepping through the very long intervening ranges.
mult=256
assert mult%51==1
k=8*(50*mult+1)//51
assert k==2008
beta=Dstar+1
b=27*beta+1
s0=100*(k+1)*(beta+Dstar+1)+1
shift=(s0+beta).bit_length()
for e in (0,1,3,22,120,2**80):
    s=(2**shift)*(2*e+1)-beta
    A,L=27*s,8*(s+beta)
    F=mult*L;W=50*F
    assert s>=s0>=3*k*b+1 and k*b*10<L and s>Dstar+8*beta+k*b
    actual=d+s*C
    assert bg(actual)==3
    def odd(x):
        return x//(x&-x)
    assert (odd(F)-1)//2==e
    for j in (k,k-8):
        end=j*A+(3*j-2)*L-j
        begin=6*A+11*L+j*b-1
        delayA=end+L+j*b
        r=j-8
        endB=r*A+(3*r-2)*L-r
        delayB=endB+52*L+r*b
        assert begin<34*L
        assert delayA==delayB==W-(0 if j==k else 51)*L
        assert A-4*L+6<0
    for f in (F,F+1):
        assert 0<L<f and W-51*L-f>34*L
        assert (W-51*L)+(mult+51)*L==W+F
    assert W//F+1==51 and F%256==0
    for extra in (0,1,8*beta,k*b):
        a=13*s
        target=a+14*s
        ysite=a-8*s
        assert target==A and ysite==5*s
        assert ysite-(8*beta+extra)+14*s==target-L-extra
        assert (a+a+s)+12*s+s+14*s==2*target
        assert ysite+2*s+s==target-19*s
    # Byte from eight parity readings at powers of two.
    y=F+1
    for t in (1,2,3,4,7,97,251):
        byte=0
        for j in range(7,-1,-1):
            level=8*t-j
            h=51*((1<<level)+4)
            frame=h-153-51
            assert frame%2==0
            bit=(frame%y)%2
            assert bit==((51<<level)//y)%2
            byte=2*byte+bit
        assert byte==(256**t*51//y)%256
    # Position of the prior copies and the two sums, all measured
    # from the truth-table input instant, using only integer arithmetic.
    for t in (51,52,107,5181):
        frame=(t-1)*F
        compare=frame+126*L
        assert compare-254*L==frame-F+128*L
        assert compare-253*L==frame-F+129*L
        assert compare-126*L==frame
        assert compare-125*L==frame+L
if n==15:
    assert len(J)==11662 and sha256(','.join(map(str,sorted(J))).encode()).hexdigest()=="f21f4b27221892d98d38b3cc035ab919408086fd7b9c1d96470d3e4d06a9712e"
print("Affine arithmetic, reset endpoints, latency and byte model tests passed.")

# Affine startup arithmetic for the specified progression s>=s0. Entries give the constant term and
# coefficients of three independent, arbitrary nonnegative integers:
# beta-2, kb-2008*(27*beta+1), s-3*kb-1. This intentionally relaxes
# integrality of k and does not rely on a nominal frame size beyond k>=2008.
class Lin(tuple):
    def __new__(cls,c=0,y=0,z=0,u=0):
        if isinstance(c,cls):return c
        return super().__new__(cls,(c,y,z,u))
    def __add__(l,r):return Lin(*(a+b for a,b in zip(l,Lin(r))))
    __radd__=__add__
    def __mul__(l,f):
        assert isinstance(f,int)
        return Lin(*(a*f for a in l))
    __rmul__=__mul__
    def __neg__(l):return -1*l
    def __sub__(l,r):return l+(-r)
    def __rsub__(l,r):return r+(-l)
    def positive(l):return l[0]>0 and min(l[1:])>=0
    def __lt__(l,r):
        if (r-l).positive():return True
        assert min(l-r)>=0,(l,r)
        return False
    def __le__(l,r):return not Lin(r)<l
    def __ge__(l,r):return not l<Lin(r)
    def __gt__(l,r):return Lin(r)<l

def startup():
    beta=Lin(2,1)
    kb=2008*(27*beta+1)+Lin(0,0,1)
    s=3*kb+Lin(1,0,0,1)
    A,L=27*s,8*(s+beta)
    delta=kb-1
    assert s>32*beta and 3*L<A<4*L and kb*10<L
    def q(i):
        return i*A+2*(i-1)*L,i*A+(3*i-2)*L-i
    def reset(i):
        a,b=q(i)
        return a+L+delta,b+L+delta
    assert reset(1)[0]>=A+L
    assert reset(6)[0]<34*L<reset(6)[1]
    assert reset(7)[0]<reset(6)[1] and L>Lin(1)
    # All later reset intervals overlap up to W: for i>=6 the difference
    # next-start minus end decreases by L-1 at each step.
    lo,hi=A,2*A+L     # NOR with input S+S at total delay L+1
    first,last=lo+L,hi+L
    assert first==A+L
    for i in range(1,6):
        a,b=q(i)
        x,y=lo+a+L,hi+b+L
        assert x==(i+1)*A+(2*i-1)*L and y==(i+2)*A+3*i*L-i
        assert first<=x<=last+1<=y
        if i>1:assert last+1-x==(i-2)*(L-1)
        last=y
    assert 34*L<last==7*A+15*L-5<39*L
    assert first==A+L and first<reset(6)[0]<last
    assert 8*(s+1)<L<=9*(s+1)
    assert 2*(A+L)<10*L
    assert 131*L<128*L+A<129*L+(A+L)<135*L
    assert A+L-1-19*s==16*s+8*beta-1>13*s
    print('Affine guard: one startup interval, packing 9, baseline 49')
startup()

# Every ordered old terminal group supplies all four low offsets in its
# own band, independently of absolute rank. Current direct mate supplies
# exactly offset zero when the target needs offset one. Rank recurrence
# and the compressed four-column mex are checked independently over all
# subsets of a 10-tick window and short waiting times, plus long runs.
for a in terminals:
    offsets={(g[b][0]-16)^bg(x[a]-x[b]-d) for b in terminals}
    assert offsets=={0,1,2,3}
    direct={b for b,c in wires if c==a}
    assert {g[b][0]-16 for b in direct}==({0} if a[1]=='1' else set())
for a,b in combinations_with_replacement(terminals,2):
    # Different ranks give high XOR; no target column can be high.
    assert col(x[a]+x[b]+d) not in marks
    # Same ranks cancel the common multiple of four.
    val=g[a][0]^g[b][0]
    assert val!=bg(x[a]+x[b]+d)
def test_events(seq,s):
    records=[]
    last=-s-1
    rank=3
    for t in seq:
        if t-last>s:rank+=1;last=t
        current={}
        for a in terminals:
            options=set(range(16))
            for old,vals in records:
                for b in terminals:
                    partner=x[a]-x[b]-d+(t-old-s)*C
                    assert (partner>0)==(t-old>s)
                    if partner>0:options.add(vals[b]^bg(partner))
            for b,c in (('S0','R1'),('R0','S1')):
                if c==a:options.add(current[b])
            current[a]=mex(options)
            assert current[a]==4*rank+int(a[1]),(a,t,s,rank)
        records.append((t,current))
    return len(seq)
events=sum(test_events([i for i in range(10) if mask>>i&1],s) for s in (1,2,3,5,10) for mask in range(1024))
events+=test_events(list(range(96)),1)+test_events([20000*i for i in range(129)],12000)
print('Four-column dynamic mex checks:',events,'events; all passed.')
