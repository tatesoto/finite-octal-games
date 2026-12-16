"""Finite certificate for one-split address tables. Python >=3.9, no dependencies.
Indices: 1 master; [0,n) except 1 alternate primary/auxiliary. Last primary has probe Z.
Form vectors omit the -iR translation on the Q tower N; fres[N]=2 compensates.
"""

from itertools import product,combinations_with_replacement as pairs
from collections import defaultdict
class V(tuple):
 def __add__(s,t):return V(a+b for a,b in zip(s,t))
 def __neg__(s):return V(-a for a in s)
 def __sub__(s,t):return s+(-t)
 def __str__(s):return ''.join((('+' if k>0 else '-')+(str(abs(k)) if abs(k)>1 else '')+name) for name,k in zip(names,s) if k)

def form(n=11):
 global first,second
 assert n>=2
 ss=[i for i in range(n) if i!=1]
 assert len(ss)%2==0
 second=ss[1::2];first=ss[0::2]
 nx=ny=n
 global names,d,F,x,parity,omega,phase,band,fres,act,ords,counts,mvars
 mvars={'d':15000,'q':17120,'m':5217,'a':7554,'r':9674,'p':2228,'h':7120,'g':7337,'j':7337,'i':5109,'ra':0,'rb':16902,'rc':19891}
 mvars.update({'x'+str(i):2880 if i<nx else 2663 for i in range(nx+2)})
 mvars.update({'y'+str(j):2663 if j<ny else 2880 for j in range(ny+2)})
 names=list(mvars)
 phases=tuple(mvars.values())
 phase=lambda z:sum(v*k for v,k in zip(z,phases))%20000
 V0={k:V(int(m==k) for m in names) for k in names}
 d=V0['d']
 x={'A':V0['a'],'D':V0['r'],'P':V0['p'],'J':V0['j'],'I':V0['i'],'H':V0['h'],'G':V0['g'],'Q':V0['q'],'N':V0['q'],'M':V0['m']}
 F={'A':(11,), 'D':(9,), 'P':(12,), 'J':(8,), 'I':(8,), 'H':(8,),'G':(8,), 'Q':(5,), 'N':(4,), 'M':(5,)}
 odds={'A','D','P','H','G','M'}
 acts=[]
 ords={'N':0,'Q':1,'M':2,'J':4,'I':4,'D':5,'H':5,'G':5,'A':6,'P':6}
 for t in 'ADPHG':
    y='L'+t
    x[y]=x[t]-x['M']-d
    F[y]=(4,);odds.add(y)
    acts.append((y,'M',t,0,1))
    ords[y]=3 if t in 'AP' else 2
 for i in range(nx+2):
    u='X'+str(i);v='T'+str(i)
    x[u]=V0[u.lower()];F[u]=(8,11)
    x[v]=x[u]+x['D']+d;F[v]=(11 if i in second or i>=nx else 8,)
    acts.append((u,'D',v,3,1))
    ords[u]=ords[v]=8
 for j in range(ny+2):
    u='Y'+str(j);v='U'+str(j)
    x[u]=V0[u.lower()];F[u]=(8,11)
    x[v]=x[u]+x['D']+d;F[v]=(8,)
    odds.update([u,v]);acts.append((u,'D',v,0,1))
    ords[u]=ords[v]=8
 for t in ['M']+['L'+q for q in 'ADPHG']+['Y'+str(i) for i in range(ny+2)]:
    u='p'+t
    x[u]=x[t]-x['Q']-d;F[u]=(4,)
    acts.append((u,'Q',t,0,1))
    ords[u]=7 if t[0]=='Y' else 1
 for t in ['ra','rb','rc']:
    x[t]=V0[t];F[t]=(12+(t=='rc'),);ords[t]=6.5
 for j in range(2):
    src='T'+str(j+nx);u='E'+str(j)
    x[u]=x[src]+x['D']+d;F[u]=(16+j,);ords[u]=9
    acts.append((src,'D',u,3,1))
    src='U'+str(j+ny);u='O'+str(j)
    x[u]=x[src]+x['A']+d;F[u]=(16+j,);ords[u]=9
    odds.add(u);acts.append((src,'A',u,0,3))
 # Each first copy (or master) and second copy comes with a sum row, whether read or not.
 for i,j in product(first+[1],second):
    u='K'+str(i)+'_'+str(j)
    x[u]=x['T'+str(i)]+x['T'+str(j)]+d;F[u]=(14,);odds.add(u)
    acts.append(('T'+str(i),'T'+str(j),u,0,3))
    t='B'+str(i)+'_'+str(j)
    x[t]=x[u]+x['ra']+d;F[t]=(8,)
    acts.append((u,'ra',t,2,0))
    ords[u]=ords[t]=8
 # One extra losing-site probe at last primary.
 u='X'+str(first[-1])
 x['Z']=x[u]+x['A']+d;F['Z']=(4,);ords['Z']=8
 acts.append((u,'A','Z',3,3))
 parity={k:k in odds for k in F}
 omega=defaultdict(lambda:defaultdict(set))
 band={k:F[k][0]//4 for k in F}
 fres=defaultdict(int);fres['N']=2
 act={frozenset((a,b)):(u,fa^fb) for a,b,u,fa,fb in acts}
 counts=(nx,ny)
 return acts

def times(n):
 # Hundredths of C, before the tiny generic perturbations.
 w={'d':10,'q':500,'m':1010,'a':2037,'r':2023,'p':2037,'h':2023,
    'g':2023,'j':1500,'i':1500,'ra':2500,'rb':2500,'rc':2500}
 for i in range(n):
    w['y'+str(i)]=4000 if i==1 else 20000+10000*i
    w['x'+str(i)]=8000 if i==1 else w['y'+str(i)]+3000
 for j in range(2):
    e=10000*(n+4)+2*j
    w['x'+str(n+j)]=e-w['r']-w['r']-2*w['d']
    w['y'+str(n+j)]=e+1-w['a']-w['r']-2*w['d']
 return w


def layout(n):
 global R,C,m,period,nominal,addr,dd,odd,position,mag
 form(n)
 w=times(n)
 a=len(names)
 R=2*100**(a+5)
 C=2*100**(a+8)*R
 m=C//R-1
 odd={i:int(i in ('d','m','a','r','p','h','g') or i[0]=='y') for i in names}
 poles=[w[i]*(C//100)+C//100**(s+5)+mvars[i]*(R//10000)+2*100**s+odd[i]
         for s,i in enumerate(names,1)]
 position=lambda z:sum(a*b for a,b in zip(z,poles))
 mag=lambda z:sum(map(abs,z))
 addr={i:position(z) for i,z in x.items()}
 nominal={i:sum(k*w[l] for k,l in zip(z,names)) for i,z in x.items()}
 dd=position(d)
 assert dd>100*R and (C//1000)*99<dd<(C//1000)*101
 assert m%2 and R%2000==0
 assert len(set(v%R for v in addr.values()))==len(addr)-1
 for i,j in product(x,x):
    if i==j or {i,j}=={'Q','N'}:continue
    assert (addr[i]-addr[j])%C>100*R
 for i,z in x.items():
    assert addr[i]%2==parity[i] and mag(z)<=9
    assert addr[i]>2*C and abs(100*addr[i]-nominal[i]*C)*100<C
    assert (addr[i]-1)%R+1 not in [1,2,4]
 for i in ('X1','Y1','T1','U1'):
    assert addr[i]>25*C
 assert addr['X1']>addr['U1']+C+2*R
 assert min(addr['Y'+str(i)] for i in range(n+2) if i!=1)>addr['T1']+4*R
 assert 2*R<addr['E1']-addr['O0']<addr['O1']-addr['E0']<dd
 assert addr['E0']<addr['O0']<addr['E1']<addr['O1']
 assert addr['E0']+C-addr['O1']>dd

def need(v,c,reason):
 assert c in range(4) and mag(v)<=19
 q,r=divmod(position(v)-1,R);r+=1
 assert c%2==r%2 and r not in (1,2,4)
 if c%2:
    assert phase(v) not in (0,10000)
    assert c==1+2*(q%2)==(1 if phase(v)<10000 else 3),(str(v),c,reason)
 else:
    omega[v][c].add(reason)

def contacts():
 counts2=defaultdict(int)
 for i in F:
    if i=='N':continue
    need(x[i],3 if i[0] in 'KO' else 2 if i[0] in 'ETB' else int(parity[i]),i)
 for i,j in pairs(F,2):
    z=x[i]+x[j]+d
    gate=act.get(frozenset((i,j)))
    hits=[k for k,v in x.items() if v==z]
    counts2['HH']+=1
    if gate:
        assert band[i]==band[j] and hits==[gate[0]]
        need(z,gate[1],i+'+'+j)
        counts2['specified contacts']+=1
    elif hits:
        a,b=(i,j) if i=='N' else (j,i)
        assert a=='N' and b[0]=='p' and hits==[b[1:]]
        assert F[a]==F[b]==(4,) and parity[hits[0]]
        counts2['harmless N contacts']+=1
    if band[i]!=band[j]:continue
    for vi,vj in product(F[i],F[j]):
        s=vi^vj
        if s%2!=(parity[i]^parity[j]^1):continue
        if gate and s==gate[1]:continue
        assert not hits
        need(z,s^2^fres[i]^fres[j],i+'+'+j)
        counts2['other same-parity low HH']+=1
 assert len(act)==counts2['specified contacts']
 for i,j in product(F,F):
    counts2['HL']+=1
    if band[i]!=band[j] or band[i]==4:continue
    # Fixed target; even the earliest donor cannot arrive in time.
    if ords[i]<7 and nominal[i] < nominal[j]-(200 if j=='N' else 0)+10:
        assert addr[i] < addr[j]+dd-(2*C if j=='N' else 0)
        continue
    for vi,vj in product(F[i],F[j]):
        s=vi^vj
        if s%2!=(parity[i]^parity[j]^1):continue
        z=x[i]-x[j]-d
        if i=='M' and j=='Q' or i.startswith('L') and j=='p'+i or i.startswith('U') and j=='D' or i.startswith('T') and j=='D':
            # The remaining part is high whenever i is high.
            assert z in x.values()
            counts2['guaranteed high partners']+=1
            continue
        if z in x.values():
            # If low, the partner is ordinary, with the phase shown below.
            assert (i[0]=='L' and j=='N' and z==x['p'+i]
                    or i[0]=='T' and j=='X'+i[1:] and z==x['D']
                    or i[0]=='U' and j=='Y'+i[1:] and z==x['D'])
        need(z,s^2^fres[i]^fres[j],i+'-'+j)
        counts2['HL exclusions']+=1
 for i,j in product(['O0','O1','E0','E1'],repeat=2):
    z=x[i]-x[j]-d
    assert z not in x.values()
    need(z,2 if parity[i]!=parity[j] else 1,i+'-'+j)
    counts2['terminal partners']+=1
 return dict(counts2)

def witnesses():
 used=0

 w0={'A':'N LD pLA Q D H J','D':'N LA pLD Q J','P':'N LH pLP Q J H D G',
     'J':'LA N Q pM','I':'LA N Q pM','H':'N LA pLH Q','G':'N LA pLG Q','M':'pLA',
     'X':'LA N Q pM A H','T':'LA N Q pM','Ts':'LA N Q pM H A X1',
     'Y':'M LA pM LD H A','U':'M Q N LP','ra':'Q M LA N G D H A',
     'rb':'Q M LA N G D H A','rc':'Q M LA N G D H A P',
     'E':'LA N Q pLD H J U1 A P rb rc ra','O':'M Q N LP D H J X1 rb rc ra P',
     'K':'M Q N LP D H A X1 ra rc','B':'LA N Q pM'}
 for i,vs in F.items():
    if i in ('Q','N','Z') or i[0] in ('p','L'):continue
    labels=[z for z in range(4,min(max(vs),16)) if z not in vs]
    key=i[0] if i[0] in 'XTUYKBEO' else i
    if key=='T' and vs==(11,):key='Ts'
    ids=w0[key].split()
    assert len(labels)==len(ids),(i,labels,ids)
    for z,j in zip(labels,ids):
        w=x[i]-x[j]-d
        assert w not in x.values()
        assert band[j]==z//4
        v=11 if j=='X1' else 8 if j=='Y1' else F[j][0]

        assert j in ('X1','Y1','U1') or ords[j]<7
        assert addr[i]>addr[j]+dd
        need(w,v^z^fres[j],(i,j,z));used+=1
 return used

def wires():
 pairs_ok=[]
 n=counts[0]
 for i in range(n+2):
    for j in range(n):
        if i!=1 and j!=1 or i==j==1:pairs_ok.append(('U'+str(j),'X'+str(i)))
        if i!=1 and (j in first or j==1):
            pairs_ok.append(('T'+str(j),'Y'+str(i)))
            for h in second:pairs_ok.append(('B'+str(j)+'_'+str(h),'Y'+str(i)))
 pairs_ok.extend([('E0','O1'),('O0','E1')])
 difs=defaultdict(list)
 for a,b in product(F,F):
    difs[x[b]-x[a]].append((a,b))
 for i,j in pairs_ok:
    assert parity[i]!=parity[j] and difs[x[j]-x[i]]==[(i,j)]
 return len(pairs_ok)

def kernel(n=11,verbose=True):
 global J
 layout(n)
 result=contacts()
 result['cover values']=witnesses()
 result['distinct wire forms']=wires()
 result['marks']=len(F)
 assert addr['X'+str(n+1)]-R > addr['Z']
 result['even assignments']=len(omega)
 J={4}
 columns=set()
 for k,g in omega.items():
    assert len(g)==1,(str(k),dict(g))
    c=next(iter(g))
    q,r=divmod(position(k)-1,R);r+=1
    assert r not in columns
    columns.add(r)
    if (q%2)^(c//2):J.add(r)
 assert 2 not in J and 4 in J
 for k,g in omega.items():
    q,r=divmod(position(k)-1,R);r+=1
    assert 2*((q%2)^((r in J)))==next(iter(g))
 result['J size']=len(J)
 if verbose:
    for field,value in result.items():print(f'{field}: {value}')
 return result

if __name__=='__main__':
 kernel()
