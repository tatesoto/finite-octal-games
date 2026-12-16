"""One-split, visible edit probe: independent arithmetic and temporal audit.
Direct huge-integer physical address arithmetic, no generator/verifier imports.
Python 3.10+ with assertions. Optional positional argument = odd number n >= 11.
"""
from itertools import product, combinations_with_replacement
from collections import defaultdict, Counter
from hashlib import sha256
import sys

if not __debug__:
    raise ValueError("enable assertions")
n = int(sys.argv[1]) if len(sys.argv)>1 else 11
assert n>=11 and n%2
regular = tuple(k for k in range(n) if k!=1)
primary, aux=regular[::2],regular[1::2]
allinds = tuple(range(n+2))
ordinary_and_report = tuple(k for k in allinds if k!=1)
terms = ("E0","O0","E1","O1")
magnitude = 13+2*(n+2)
R = 2 * 100**(magnitude+5)
C = 2 * 100**(magnitude+8) * R
m = C//R-1
assert m%2 == 1 and C==(m+1)*R
col = lambda z: (z-1)%R + 1
q = lambda z: (z-1)//R
x, labels = {}, {}
s = 0
def primitive(time,phase,parity):
    global s
    s += 1
    return time*(C//100)+C//100**(s+5)+phase*(R//10000)+2*100**s+parity

d = primitive(10,15000,1)
assert 99*C//1000 < d < 101*C//1000
for name,t,p,h,v in [
    ('Q',500,17120,0,5), ('M',1010,5217,1,5), ('A',2037,7554,1,11),
    ('D',2023,9674,1,9), ('P',2037,2228,1,12), ('H',2023,7120,1,8),
    ('G',2023,7337,1,8), ('J',1500,7337,0,8), ('I',1500,5109,0,8),
    ('ra',2500,0,0,12), ('rb',2500,16902,0,12), ('rc',2500,19891,0,13)
]:
    x[name]=primitive(t,p,h)
    labels[name]=(v,)
for family in "XY":
    for i in allinds:
        boundary = 10000*(n+4) + 2*(i-n)
        if family=="X":
            time = 8000 if i==1 else 23000+10000*i if i<n else boundary-4066
            phase = 2880 if i<n else 2663
        else:
            time = 4000 if i==1 else 20000+10000*i if i<n else boundary-4079
            phase = 2663 if i<n else 2880
        key=family+str(i)
        x[key]=primitive(time,phase,int(family=="Y"))
        labels[key]=(8,11)
assert s==magnitude
# The latest physical member of the N tower, not the formal Q mark.
x['N']=x['Q']-3*R
labels['N']=(4,)
triggers={}
def addrow(a,b,target,val,activation):
    key=frozenset((a,b))
    assert key not in triggers and a in x and b in x
    triggers[key]=(target,activation)
    z=x[a]+x[b]+d
    if target in x:
        assert x[target]==z and labels[target][0]==val
    else:
        x[target]=z;labels[target]=(val,)
for k in 'ADPHG':
    x['L'+k]=x[k]-d-x['M']
    labels['L'+k]=(4,)
    addrow("M","L"+k,k,labels[k][0],1)
for k in ['M']+['L'+z for z in 'ADPHG']+['Y'+str(i) for i in allinds]:
    x['p'+k]=x[k]-x['Q']-d
    labels['p'+k]=(4,)
    addrow('Q','p'+k,k,labels[k][0],1)
for i in allinds:
    a=str(i)
    addrow('D','X'+a,'T'+a,11 if i in aux or i>=n else 8,2)
    addrow('D','Y'+a,'U'+a,8,1)
for i,j in product(primary+(1,),aux):
    name=str(i)+'_'+str(j)
    addrow('T'+str(i),'T'+str(j),'K'+name,14,3)
    addrow('K'+name,'ra','B'+name,8,2)
for i in (0,1):
    addrow('T'+str(n+i),'D','E'+str(i),16+i,2)
    addrow('U'+str(n+i),'A','O'+str(i),16+i,3)

# The unique additional exposed column is active precisely at X_{n-2} = 11.
probe='X'+str(primary[-1])
assert primary[-1]==n-2
addrow(probe,'A','Z',4,0)
marked=defaultdict(set)
for a,z in x.items():
    marked[col(z)].add(a)
    assert z>2*C and col(z) not in (1,2,4)
assert [v for v in marked.values() if len(v)!=1] == [{'Q','N'}]
for i,j in product(x,repeat=2):
    if col(x[i])!=col(x[j]):
        assert (x[i]-x[j])%C > 100*R
assert x['Q']-(2*m+1)*R>2*C
assert x['X1']-x['U1']-C+2*R > 2*R
assert all(x['Y'+str(i)]-2*R-x['T1']>2*R for i in ordinary_and_report)
assert sorted(terms,key=x.get)==list(terms)
assert x['O1']-x['E0']<d<C-(x['O1']-x['E0'])
for a in x:
    if x[a]%2:
        assert x[a]>x['Q']+2*R   # other classes near the N tower are all even

# All constraints below use the *physical* address with no N correction.
Jreq={2:False,4:True}
def require(z,v):
    assert 0<=v<4 and v%2==z%2
    j=col(z)
    assert j not in (1,2,4)
    flip=(q(z)%2)^(v>>1)
    if j%2:
        assert not flip
    else:
        assert Jreq.setdefault(j,bool(flip))==bool(flip)
def force_base(a):
    return 3 if a[0] in 'KO' else 2 if a[0] in 'TEB' else x[a]%2
for a in x:
    if a!='N':
        require(x[a],force_base(a))

hits=Counter()
for a,b in combinations_with_replacement(x,2):
    hits['HH']+=1
    z=x[a]+x[b]+d
    affected=marked.get(col(z),set())
    cond=triggers.get(frozenset((a,b)))
    if cond:
        target,activation=cond
        assert affected=={target}
        assert x[target]==z
        assert activation==force_base(target)
        hits['HH activated']+=1
    elif affected:
        pa=b if a=='N' else a
        assert 'N' in (a,b) and pa.startswith('p')
        assert affected=={pa[1:]} and z%2==1
        assert labels[a]==labels[b]==(4,)
        hits['HH harmless']+=1
    for u,v in product(labels[a],labels[b]):
        val=u^v
        if cond:
            if a[0] in 'XY' or b[0] in 'XY':
                XorY=a if a[0] in 'XY' else b
                input_label=u if XorY==a else v
                expected=(input_label==11 if XorY[0]=='X' else input_label==8)
                assert (val==cond[1])==expected
            else:
                assert val==cond[1]
        if val>=4 or val%2!=z%2 or (cond and cond[1]==val):
            continue
        assert not affected
        require(z,val^2)
        hits['HH low exclusion']+=1
assert hits['HH activated']==len(triggers)

def dynamic(k):
    return k[0] in "XYTUKBEOZ"
def latest(k):
    return x[k]+(m-1)*R if k.startswith('pY') else x[k]
def earliest(k):
    return x['Q']-(2*m+1)*R if k=='N' else x[k]

# For a repeated dynamic target, allow every donor. Otherwise use the *actual*
# extremal times of all its sites and all donor sites, including every tower site.
for a,b in product(x,repeat=2):
    hits['HL']+=1
    if not dynamic(a) and latest(a)<=earliest(b)+d:
        continue
    z=x[a]-x[b]-d
    for u,v in product(labels[a],labels[b]):
        needed=u^v
        if a in terms or needed>=4 or needed%2!=z%2:
            continue
        known=marked.get(col(z))
        if known:
            if (a,b)==('M','Q') or (a.startswith('L') and b=='p'+a) or (a[0] in 'TU' and b=='D'):
                partner=('pM' if a=='M' else 'Q' if a[0]=='L' else ('Y' if a[0]=='U' else 'X')+a[1:])
                assert z==x[partner] and partner in known
                assert triggers[frozenset((b,partner))][0]==a
                hits['HL partner necessarily high']+=1
                continue
            if a.startswith('L') and b=='N':
                assert known=={'p'+a} and z==x['p'+a]+3*R
            elif a.startswith('T') and b=='X'+a[1:]:
                assert known=={'D'} and z==x['D']
            else:
                assert a.startswith('U') and b=='Y'+a[1:] and known=={'D'} and z==x['D']
            hits['HL partner plain if low']+=1
        require(z,needed^2)
        hits['HL exclusions']+=1
for a,b in product(terms,repeat=2):
    z=x[a]-x[b]-d
    assert col(z) not in marked
    require(z,1 if z%2 else 2)
    hits['terminal witnesses']+=1

# This is the witness specification, not code imported from the manufacturer.
table={
 "A":"N LD pLA Q D H J", "D":"N LA pLD Q J", "P":"N LH pLP Q J H D G",
 "J":"LA N Q pM", "I":"LA N Q pM", "H":"N LA pLH Q", "G":"N LA pLG Q",
 "M":"pLA", "X":"LA N Q pM A H", "T":"LA N Q pM", "Ts":"LA N Q pM H A X1",
 "Y":"M LA pM LD H A", "U":"M Q N LP", "ra":"Q M LA N G D H A",
 "rb":"Q M LA N G D H A", "rc":"Q M LA N G D H A P",
 "E":"LA N Q pLD H J U1 A P rb rc ra", "O":"M Q N LP D H J X1 rb rc ra P",
 "K":"M Q N LP D H A X1 ra rc", "B":"LA N Q pM"}
pool={k:x[k] for k in x if not dynamic(k) and not k.startswith('pY')}
pool.update({k:x[k] for k in ("X1","Y1","U1")})
value={k:labels[k][0] for k in pool}
value["X1"]=11
for a,vs in labels.items():
    need=[v for v in range(4,min(max(vs),16)) if v not in vs]
    if a=="Q":
        assert need==[4] and x['Q']-m*R<x['N'] and m%2 and 3<=m<=2*m+1
        continue
    spec=table.get("Ts" if a[0]=="T" and vs==(11,) else a[0] if a[0] in "XYTUKBEO" else a,"").split()
    assert len(spec)==len(need)
    for v,b in zip(need,spec):
        z=x[a]-d-pool[b]
        assert z>0 and col(z) not in marked
        require(z,v^value[b])
        hits['fixed covers']+=1

J={r for r,flip in Jreq.items() if flip}
def bg(z):
    return z%2+2*((q(z)%2)^int(col(z) in J))
assert 2 not in J and 4 in J and bg(x["N"])==2
for a,vs in labels.items():
    if a=="Q":continue
    got=set()
    for b,y in pool.items():
        z=x[a]-y-d
        if z>0 and col(z) not in marked:
            got.add(bg(z)^value[b])
    needed=set(range(4,min(max(vs),16)))-set(vs)
    assert needed<=got
    assert not (set(vs)&got)
    hits['independent cover options']+=len(got)
for a in terms:
    for j in (1,2,3,4,5,7,8,15,16,31,32,1023,1024,2**63):
        opts={bg(x[a]+C-x[b]-d)^((j+3)*4+int(b[1])) for b in terms}
        assert opts==set(range(4*(j+3),4*(j+4)))

diff=defaultdict(set)
for a,b in product(x,repeat=2):
    diff[(x[b]-x[a])%R].add((a,b))
wires={("U1","X1"),("O0","E1"),("E0","O1")}
for i in ordinary_and_report:
    wires.add(("T1","Y"+str(i)))
    for j in regular:
        wires.add(("U"+str(j),"X"+str(i)))
    for j in primary+(1,):
        wires.add(("T"+str(j),"Y"+str(i)))
        for h in aux:
            wires.add(("B"+str(j)+"_"+str(h),"Y"+str(i)))
for a,b in wires:
    gap=x[b]-x[a]
    assert gap%2 and diff[gap%R]=={(a,b)}
hits['wire residues']=len(wires)
print("n",n,"roles",len(x),"assigned even residues",len(Jreq)-2,"J",len(J))
print("SHA256 of comma-separated, sorted J:",sha256(','.join(map(str,sorted(J))).encode()).hexdigest())
for key,v in hits.items():
    print(key, v)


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

# Static seed, arbitrary isolated main pulse, finite pair of pY seeds,
# glider from two seeds, and master U1 refuelled at every high.
M=m+1
def check_shape(base,kind):
    opposite={1,3} if base%2==0 else {0,2}
    def high(k):
        if k<0:return False
        if kind=="single":return k==0
        if kind=="pY":return k in (0,m-1)
        return k%M in (0,m-1)
    def expected(k):
        if high(k):return 4
        if kind in ('glider','U1') and k>=0 and k%M==m:
            return base%2
        return base^(2*(k%2))
    def extra(k):
        if kind=="single":return k==0
        if kind=="pY":return k in (0,m-1,m)
        if kind=="U1":return high(k)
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
total+=check_shape(0,'pY')+check_shape(0,'glider')+check_shape(1,'glider')+check_shape(1,'U1')
print("Eight column shapes, compressed parity pieces:",total)

# Every 2R window has the untouched 1,2,4 columns in both phases.
assert all(col(z) not in (1,2,4) for z in x.values())
assert {bg(1),bg(R+1)}=={1,3} and {bg(2),bg(4)}=={0,2}
# No odd short, glider or wire move can be the split d.
assert d>2*R and d%2 and all((x[b]-x[a]-d)%R for a,b in wires)

# Master and signal support transfer. A main/twin input lies at displacement
# 0 or -2 in R-units from its exact macro time. No other displacement can
# alias one of them, as m+1 is huge. The exceptional master shift +2R
# takes U1's next-block twin to X1's main and omits the X1 twin.
for target in (0,-2):
    source=target-2
    assert (source in (0,-2))==(target==0)
    assert (target+2==0)==(target==-2)
for by, bx in product((0,1),repeat=2):
    y=11 if by else 8
    assert ((y^9)==1)==(not by)
    xval=11 if bx else 8
    assert ((xval^9)==2)==bool(bx)
    assert mex(set(range(8))|{9,10}|({8} if by else set()))==y
    assert mex(set(range(8))|{9,10}|({8} if bx else set()))==xval
print("Startup anchors, split/wire separation and truth-table spot checks passed.")

# All repeated losing-site effects outside X gliders are exposed only by Z.
# The endpoints E,O are unused in the edit application; their inclusion in
# HH/HL and cover checks above is an overcheck.
for k in x:
    if dynamic(k) and k[0] not in 'XZ':
        assert bg(x[k])!=0 and k!='Q'
        if k[0] in 'YU':assert bg(x[k])==1
    if k[0] in 'XZ':assert bg(x[k])==0
    if k in ('J','I','ra','rb','rc') or k.startswith('p'):
        assert bg(x[k])==0
Xs=[x['X'+str(i)] for i in allinds]
assert max(Xs)==x['X'+str(n+1)]
assert x['Z']<max(Xs)-R
assert x[probe]+x['A']+d==x['Z']
# Z gets no direct high option and its first possible high label is 4.
# X main is true iff at least one incoming direct U pulse supplies 8;
# X twin is always false. The paired A has the fixed label 11.
for u,v in product((False,True),repeat=2):
    xval=mex(set(range(8))|{9,10}|({8} if u or v else set()))
    zeval=mex({1,2,3,xval^11})
    assert zeval==(4 if u or v else 0)
assert mex({1,2,3,8^11})==0
assert all(latest(k)<max(Xs)-R for k in x if not dynamic(k))

# Eventual P-profile relative to the background and its two-row difference.
delta=Counter()
for a in Xs:
    for off,coef in [(-2,-1),(-1,1),(0,-1)]:
        t=(a+off*R)%C
        delta[t]+=coef
        delta[(t-2*R)%C]-=coef
# Baseline with all Z pulses active, and control with all Z pulses absent:
# a single pulse adds + at Z-2R, - at Z to the two-row derivative.
plain=delta.copy()
delta[(x['Z']-2*R)%C]+=1
delta[x['Z']%C]-=1
ones={t for t,v in delta.items() if v==1}
roots={t for t in ones if (t+3*R)%C in ones}
assert roots=={(z-4*R)%C for z in Xs}
assert len({(u-v)%C for u,v in product(roots,repeat=2) if u!=v})==len(roots)*(len(roots)-1)
onset=max(Xs)-R+1
assert bg(onset-1)==2 and (onset-1+C-max(Xs))==C-R
assert sum(v>0 for v in delta.values())==2*len(Xs)+1
plainones={t for t,v in plain.items() if v==1}
assert {t for t in plainones if (t+3*R)%C in plainones}==roots
print("Exposed probe: b(Z)=0, g(Z) is 0 or 4. P derivatives recover",len(roots),"roots with or without the exposed pulse train.")
if n==11:
    assert len(J)==4464
    assert sha256(','.join(map(str,sorted(J))).encode()).hexdigest()=="238882f1ef1fef2573e12cf19e3667c184bd36f6a2cdd4391e3908eacd5d3888"
