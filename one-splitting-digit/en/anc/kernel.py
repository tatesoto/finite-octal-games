"""Check formal addresses for the one-splitting-digit construction.
Python 3.9 or later, no dependencies. Use ordinary python, not -O.
Indices 0,3,5,... primary, 2,4,6,... auxiliary; 1 master.
N uses Q's formal address; eta=2 for the odd R translation.
"""


from itertools import product,combinations_with_replacement as pairs
from collections import defaultdict
class V(tuple):
 def __add__(s,t):return V(a+b for a,b in zip(s,t))
 def __neg__(s):return V(-a for a in s)
 def __sub__(s,t):return s+(-t)
 def __str__(s):return ''.join((('+' if k>0 else '-')+(str(abs(k)) if abs(k)>1 else '')+name) for name,k in zip(names,s) if k)


def form(n=15):
 global first,second
 assert n>=5 and n%2
 first=[0]+list(range(3,n,2))
 second=list(range(2,n,2))
 nx=ny=n
 global names,d,F,x,parity,omega,phase,band,fres,act,counts,mvars,lead,glide,copies,terminal
 mvars={'c':3600,'o':2400,'w':1830,'e':2710,'d':15000,'q':16670,'m':5150,'r':9674,'h':6650,'g':7560,'j':7220,'i':5109}
 mvars.update({'x'+str(i):2860 if i in (n-3,n-1) else 3100 for i in range(nx)})
 mvars.update({'y'+str(j):2960 if j in (n-3,n-1) else 2663 for j in range(ny) if j!=1})
 names=list(mvars)
 phases=tuple(mvars.values())
 phase=lambda z:sum(v*k for v,k in zip(z,phases))%20000
 V0={k:V(int(m==k) for m in names) for k in names}
 d=V0['d']

 x={'V':V0['e'],'D':V0['r'],'J':V0['j'],'I':V0['i'],'H':V0['h'],'G':V0['g'],'Q':V0['q'],'N':V0['q'],'M':V0['m']}
 F={'V':(8,),'D':(9,), 'J':(8,), 'I':(8,), 'H':(8,),'G':(8,), 'Q':(5,), 'N':(4,), 'M':(5,)}
 odds={'V','D','H','G','M'}
 acts=[]
 x['C']=V0['c'];F['C']=(8,);odds.add('C')
 lead={'C':3,'V':3,'N':0,'Q':0,'M':1,'J':2,'I':2,'D':3,'H':3,'G':3}
 glide=set();copies=set();terminal=[]
 def pad(t,start='Q',pair=False):
    u='p'+t
    x[u]=x[t]-x[start]-d;F[u]=(4,)
    acts.append((u,start,t,0,1 if start=='Q' else 0))
    lead[u]=0
    if pair:copies.add(u)
 pad('M')
 for t in ['D','H','G','V','C']:
    u='L'+t
    x[u]=x[t]-x['M']-d;F[u]=(4,);odds.add(u);lead[u]=1
    acts.append((u,'M',t,0,1))
    pad(u)
 for t in 'JI':pad(t,'LD')
 for i in range(nx):
    u='X'+str(i);v='T'+str(i)
    x[u]=V0[u.lower()];F[u]=(8,) if i==1 else (8,11)
    lead[u]=2;glide.add(u);pad(u,'LD',True)
    if i==1:continue
    x[v]=x[u]+x['D']+d;F[v]=(11 if i in second else 8,)
    acts.append((u,'D',v,3,1))
    lead[v]=13
 for j in range(ny):
    if j==1:continue
    u='Y'+str(j);v='U'+str(j)
    x[u]=V0[u.lower()];F[u]=(8,11)
    lead[u]=5;glide.add(u)
    x[v]=x[u]+x['D']+d;F[v]=(8,)
    odds.update([u,v]);acts.append((u,'D',v,0,1))
    lead[v]=lead[u]+4
    for lv in (4,2):
        t='F'+u
        don='Q' if lv==4 else 'LD'
        x[t]=x[u]-x[don]-d;F[t]=(4,)
        acts.append((t,don,u,0,1 if lv==4 else 0))
        lead[t]=lv;glide.add(t)
        u=t
    pad(u,'LD')
    glide.add('p'+u)
 x['O']=V0['o'];F['O']=(12,);lead['O']=5;odds.add('O')
 for u,start,t,lv in [('FO','Q','O',4),('FFO','LD','FO',2)]:
    x[u]=x[t]-x[start]-d;F[u]=(4,);lead[u]=lv
    acts.append((u,start,t,0,int(start=='Q')))
 pad('FFO','LD')
 x['W']=V0['w'];F['W']=(4,);lead['W']=2
 pad('W','LV')
 for u,start,t,lv,f in [('WW','LH','W',4,4),('A','LV','WW',6,14),('E','LG','W',4,12)]:
    x[u]=x[t]+x[start]+d;F[u]=(f,);lead[u]=lv
    acts.append((t,start,u,0,0))
 x['P']=x['A']+x['O']+d;F['P']=(6,);lead['P']=12
 acts.append(('A','O','P',2,0))
 for i,j in product(first,second):
    u='K'+str(i)+'_'+str(j)
    x[u]=x['T'+str(i)]+x['T'+str(j)]+d;F[u]=(4,);odds.add(u)
    acts.append(('T'+str(i),'T'+str(j),u,0,3));lead[u]=27
    t='B'+str(i)+'_'+str(j)
    donor='P'
    x[t]=x[u]+x[donor]+d;F[t]=(8,)
    acts.append((u,donor,t,0,2));lead[t]=40
 x['UV']=x['V']+x['D']+d;F['UV']=(11,);lead['UV']=7;odds.add('UV')
 acts.append(('V','D','UV',0,1))
 x['Z']=x['Y0']+x['J']+d;F['Z']=(4,);lead['Z']=8
 acts.append(('Y0','J','Z',0,0))
 x['RR']=x['C']+x['D']+d;F['RR']=(12,);lead['RR']=7;odds.add('RR')
 acts.append(('C','D','RR',0,1))
 for j,i in enumerate([n-3,n-1]):
    u='S'+str(j);v='T'+str(i)
    x[u]=x[v]+x['D']+d;F[u]=(16+j,);lead[u]=17;terminal.append(u)
    acts.append((v,'D',u,3,1))
    u='R'+str(j);v='U'+str(i)
    x[u]=x[v]+x['UV']+d;F[u]=(16+j,);lead[u]=17;terminal.append(u);odds.add(u)
    acts.append((v,'UV',u,0,3))
 parity={k:k in odds for k in F}
 omega=defaultdict(lambda:defaultdict(set))
 band={k:F[k][0]//4 for k in F}
 fres=defaultdict(int);fres['N']=2
 act={frozenset((a,b)):(u,fa^fb) for a,b,u,fa,fb in acts}
 counts=(nx,ny)
 return acts

def times(n):
 w={'c':2500,'o':10000,'w':10000,'e':3000,'d':10,'q':500,'m':1100,'r':2500,'h':2500,'g':2500,'j':2000,'i':2100}
 for i in range(n):
    if i==1:w['x1']=5000;continue
    w['y'+str(i)]=20000+10000*i
    w['x'+str(i)]=24000+10000*i
 for j,i in enumerate([n-3,n-1]):
    t=10000*(n+5)+2*j
    w['x'+str(i)]=t-5020
    w['y'+str(i)]=t+1-8030
 return w

def layout(n):
 global R,C,m,nominal,addr,dd,odd,position,mag
 form(n)
 w=times(n)
 a=len(names)
 R=2*100**(a+5)
 C=2*100**(a+8)*R
 m=C//R-1
 odd={i:int(i in ('c','o','e','d','m','r','h','g') or i[0]=='y') for i in names}
 poles=[w[i]*(C//100)+C//100**(s+5)+mvars[i]*(R//10000)+2*100**s+odd[i]
         for s,i in enumerate(names,1)]
 position=lambda z:sum(a*b for a,b in zip(z,poles))
 mag=lambda z:sum(map(abs,z))
 addr={i:position(z) for i,z in x.items()}
 nominal={i:sum(k*w[l] for k,l in zip(z,names)) for i,z in x.items()}
 dd=position(d)
 assert dd>100*R and (C//1000)*99<dd<(C//1000)*101
 assert m%2 and R%20000==0
 assert len(set(v%R for v in addr.values()))==len(addr)-1
 for i,j in product(x,x):
    if i==j or {i,j}=={'Q','N'}:continue
    assert (addr[i]-addr[j])%C>100*R
 for i,z in x.items():
    assert addr[i]%2==parity[i] and mag(z)<=15
    assert addr[i]>3*C and abs(100*addr[i]-nominal[i]*C)*100<C
    assert (addr[i]-1)%R+1 not in [1,2,4]
    assert addr[i]<(1000+200*n)*C
 for i in range(n):
    if i==1:continue
    assert addr['Y'+str(i)]-addr['X1']>4*R
    assert addr['X'+str(i)]-addr['U'+str(i)]>4*R

 assert addr['S0']<addr['R0']<addr['S1']<addr['R1']
 assert addr['R1']-addr['S0']<dd
 assert addr['S0']+C-addr['R1']>dd

def need(v,c,reason):
 assert c in range(4) and mag(v)<=31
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
    need(x[i],3 if i[0]=='K' or i in terminal and i[0]=='R' else 2 if i[0] in 'TBPS' else int(parity[i]),i)
 for i,j in pairs(F,2):
    z=x[i]+x[j]+d
    gate=act.get(frozenset((i,j)))
    hits=[k for k,v in x.items() if v==z]
    counts2['HH']+=1
    if gate:
        assert band[i]==band[j] and hits==[gate[0]]
        need(z,gate[1],i+'+'+j)
        counts2['specified contacts']+=1
    elif hits and (i in terminal or j in terminal):
        t,u=(i,j) if i in terminal else (j,i)
        assert t[0]=='S' and u[0]=='X' and int(u[1:]) in first
        assert hits==['K'+u[1:]+'_'+str(second[-2+int(t[1])])]
        counts2['harmless high-to-K contacts']+=1
    elif hits:
        a,b=(i,j) if i=='N' else (j,i)
        assert a=='N' and b[0] in 'pF' and hits==[b[1:]]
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
    # Bounded-time target whose entire window precedes the donor plus the split.
    if i not in glide and i[0] not in 'UTKBZ' and lead[i]<lead[j]+1:continue
    for vi,vj in product(F[i],F[j]):
        s=vi^vj
        if s%2!=(parity[i]^parity[j]^1):continue
        z=x[i]-x[j]-d
        if ((i,j) in [('W','LV'),('WW','LH')] or i.startswith('F') and j=='LD' or i=='M' and j=='Q'
          or i[0]=='L' and j=='p'+i or i[0] in 'UT' and j=='D'):
            assert z in x.values()
            counts2['guaranteed high partners']+=1
            continue
        if z in x.values():
            assert (i[0]=='L' and j=='N' and z==x['p'+i]
                    or i[0]=='T' and j=='X'+i[1:] and z==x['D']
                    or i[0]=='U' and j=='Y'+i[1:] and z==x['D']
                    or i=='UV' and j=='V' and z==x['D'])
        need(z,s^2^fres[i]^fres[j],i+'-'+j)
        counts2['HL exclusions']+=1
 for i,j in product(terminal,repeat=2):
    z=x[i]-x[j]-d
    assert z not in x.values()
    need(z,2 if parity[i]!=parity[j] else 1,i+'-'+j)
    counts2['terminal partners']+=1
 return dict(counts2)

def witnesses():
 used=0
 w0={'V':'pM LH pLD LD','D':'pM LH pLD LV J','J':'LV M LH pM','I':'LV pJ LH pM',
     'H':'pM LV pLD Q','G':'pM LD pLD Q','M':'pLD','C':'pM LV pLD LD',
     'X':'LV pI LH pM J V','T':'LV M LD pM','Ts':'LV M LD pM V J H','Tt':'LV pJ LD pM V J H',
     'Y':'pM LV pLD LD V J','U':'pM LV pLD Q','Ut':'pM LD pLD LV',
     'O':'pM LV pLD LD J V I G','A':'LD pLD LH pM V I H J O E',
     'E':'LD pI LV pM V J H D','P':'LV pM','B':'LV pI LD pM',
     'UV':'pM LV pLD Q J H I','RR':'pM LD pLD LV J H I V',
     'S':'LV pM LD pLD V J H I O A RR E','R':'pM LD pLD LV J H I V E RR A O'}
 for i,vs in F.items():
    if i in ('Q','N') or i[0] in 'pLFKWZ':continue
    labels=[z for z in range(4,min(16,max(vs))) if z not in vs]
    key=i[0] if i[0] in 'XTUYB' else i
    if key=='T' and vs==(11,):key='Ts'
    if i=='UV':key='UV'
    elif i in ['T'+str(z) for z in second[-2:]]:key='Tt'
    elif i in terminal:key=i[0]
    elif i in ['U'+str(z) for z in second[-2:]]:key='Ut'
    ids=w0[key].split()
    if i=='X1':ids=ids[:4]
    assert len(labels)==len(ids),(i,labels,ids)
    for z,j in zip(labels,ids):
        w=x[i]-x[j]-d
        assert w not in x.values() and band[j]==z//4
        assert j not in glide and j not in copies and j[0] not in 'UTKB'
        earliest=9 if z>8 and i[0]=='X' else lead[i]
        assert earliest>lead[j]
        if earliest==lead[j]+1:
            assert addr[i]>addr[j]+dd+4*R,(i,j,z)
        need(w,F[j][0]^z^fres[j],(i,j,z));used+=1
 return used


def wires():
 n=counts[0]
 wires=[]
 for i in range(n):
    if i==1:continue
    wires.append(('X1','Y'+str(i)))
    wires.append(('U'+str(i),'X'+str(i)))
    for t in F:
        if t[0]=='B' or t[0]=='T' and int(t[1:]) in first:
            wires.append((t,'Y'+str(i)))
 wires.extend([('S0','R1'),('R0','S1')])
 difs=defaultdict(list)
 for a,b in product(F,repeat=2):difs[x[b]-x[a]].append((a,b))
 assert not difs[d] # the optional direct edge of digit 6 or 7
 for i,j in wires:
    assert parity[i]!=parity[j] and difs[x[j]-x[i]]==[(i,j)]
 return len(wires)

def kernel(n=15,verbose=True):
 global J
 layout(n)
 result=contacts()
 result['cover values']=witnesses()
 result['distinct wire forms']=wires()
 result['marks']=len(F)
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
 import sys,hashlib
 n=int(sys.argv[1]) if len(sys.argv)>1 else 15
 print('n:',n)
 kernel(n)
 print('J SHA256',hashlib.sha256(','.join(map(str,sorted(J))).encode()).hexdigest())
