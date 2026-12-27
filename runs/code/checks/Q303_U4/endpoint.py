"""U4, Q303. Reconstruct the arithmetic from XF3's page and my earlier
Q298 implementation. No imports from any XF3 program. The arithmetic
accepts the proposed grid conditionally. word_replay.cpp checks the grid.
Run from this directory with python3 -B endpoint.py.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd,isqrt
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Q298_U4'))
import independent as old
import split_bounds as split
assert __debug__
S,F,B=old.S,old.F,old.B
q,p=old.STAR
delta=old.delta
def read(ext):
    return Path('../../Q303_CEILING_XF3.'+ext).read_text().splitlines()
def pairs(m):
    # Dirichlet hyperbola count independent of both word scans.
    e=m-1
    r=isqrt(e)
    return 2*sum(e//j for j in range(1,r+1))-r*r-e
def params(n,e,b,t):
    m=n+e-t+3
    P=n-b+1+old.ceil(585*(t-b),1000)
    assert m>P and 8*m*3**23<1<<64
    return m,P
def load():
    table={1:[],4:[]}
    def add(typ,n,e):
        assert typ in (1,4) and n>0 and e>0
        table[typ].append((n,n+e))
        if typ==4:
            table[1].append((n,n+e))
    early=Counter()
    smallest=None
    stop=None
    for line in read('cert'):
        tag,*terms=line.split()
        row=list(map(int,terms))
        if tag=='R':
            if stop is not None:assert stop==n
            typ,n,e,first=row
            add(typ,n,e)
            stop=1000*e//1585
            assert first==stop+1
            early['rows']+=1
        else:
            assert tag=='I'
            begin,end,m,P,score,a,u,r,v=row
            assert begin==stop+1 and begin<=end<=n
            assert params(n,e,begin,end)==(m,P)
            slack=score-(1<<(64-min(m-P+1,60)))-4
            assert slack>0
            c=(slack,typ,n,begin,end,m,P,score,a,u,r,v)
            smallest=c if smallest is None else min(smallest,c)
            early['intervals']+=1
            nr=pairs(m)
            early['right']+=nr+m
            early['left']+=nr if typ==4 else 0
            stop=end
    assert stop==n and early['rows']==46 and early['intervals']==7989
    print('small input',dict(early),'tightest',smallest)
    large=Counter()
    plan={}
    for line in read('rows'):
        key=tuple(map(int,line.split()))
        typ,n,e,length=key
        add(typ,n,e)
        assert length>=1 and key not in plan
        ends=[]
        for i in range(1+e*1000//1585,n+1,length):
            m,P=params(n,e,i,min(n,i+length-1))
            nl=pairs(m)
            ends.append((m,nl+m,nl if typ==4 else 0))
        plan[key]=ends
        large['rows']+=1
        large['blocks']+=len(ends)
    used={k:set() for k in plan}
    for line in read('parts'):
        tag,*rest=line.split()
        assert tag=='PASS'
        t,n,e,w,i,j,blocks,ny,nx,m=map(int,rest)
        key=(t,n,e,w)
        row=plan[key]
        portion=row[i-1:j]
        assert len(row)==blocks and 1<=i<=j<=blocks
        assert max(a for a,r,l in portion)==m
        assert sum(r for a,r,l in portion)==ny and sum(l for a,r,l in portion)==nx
        positions=set(range(i,j+1))
        assert not positions&used[key]
        used[key]|=positions
        large['parts']+=1
        large['right']+=ny
        large['left']+=nx
    for key in used:
        assert used[key]==set(range(1,1+len(plan[key])))
    print('large input',dict(large))
    assert large==dict(rows=34,blocks=6216,parts=107,right=4101033748,left=2628498912)
    # No previous unit rows. No windows needed on the four control orbits.
    grid={(c,t):([],[]) for c in (-1,5) for t in (1,4)}
    for t,values in table.items():
        hs=sorted(set(x for x,c in values))
        grid[1,t]=([x*B for x in hs],[min(c for z,c in values if z>=x) for x in hs])
    old.grids.append(grid)
    return len(old.grids)-1,table

def upper(level):
    start=next(i for i,v in enumerate(old.R) if old.fg(*v)[1]<228*S)
    assert old.fg(*old.R[start-1])[0]>358*S
    assert old.R[start+3]==(q,p)
    print('records',len(old.R),'first index',start,'previous gap',old.enclosure(old.fg(*old.R[start-1])))
    H,P=old.profiles(level,1,81,False,2,B//8,96)
    print('H96, P95 rounded up',old.ceil(H[96],B),old.ceil(P[95],B))
    for G in (228,229):
        split.check_tail(G)
        for i,(b,marks) in enumerate([(81,10),(81,6),(81,4),(81,1),(200,1)]):
            k,t=old.R[start+i]
            gap=old.fg(*(old.R[-1] if i==4 else (k,t)))
            cap=old.cap_arc(level,b,G,marks)
            fee=split.price(G,b,marks)
            print('band',G,i+1,k,t,b,marks,'gap',old.enclosure(gap,45 if i==4 else 12),
                  'price',fee,'cap',cap,'slack',k-cap)
            assert gap[0]>fee*S
            assert (k>cap)==(G!=229 or i!=3)
        print('tail pass',G)
    lo,hi=old.fg(q,p)
    c1,c2,c3=[old.cap_arc(level,b,229,l) for b,l in [(81,1),(81,2),(84,3)]]
    assert c2<q and c3<q<=c1<2*q
    fee=split.price(229,81,2)
    assert fee==2+Q(226,2048)
    assert gcd(q,p)==1 and 2*q*hi<F*old.L2 and q*S*fee<F*old.L2
    assert hi<2*S and S*split.price(229,81,1)<lo<=hi<S*split.price(229,80,1)
    assert S*(Q(2,2**75)+Q(2,2**82)+Q(224,2**85))*F<lo and hi*2**74<2*S*F
    print('determinant 0, pair',q,p,'caps 1,2 at 81 and 3 at 84',c1,c2,c3)
    print('first forced b=81, F replacement 2^75 sufficient, 2^74 insufficient with these two marks')

pins=[(81,91,41,30,3),(129,141,7,8,13),(134,145,90,22,3),
      (211,229,181,10,3),(219,230,174,25,2),(353,368,27,195,1)]
def single(b,a,u,m):
    modulus=1<<m
    v=0
    for d in reversed(range(u)):
        v=(pow(3,-1,modulus)*((v<<a)+1-(1<<(a-1))))%modulus
    return v*pow(3,-b,modulus)%modulus
def word(b,e,v,m):
    # Direct integer definition of Q298 section 13.2 on a right witness.
    def T(z,h):return 0 if h<=0 else ((z<<128)>>h)%(1<<128)
    answer=0
    for d in range(v):
        q0=(d//24)*24
        z=pow(3,-b-q0-24,1<<m)
        h=m-e*d
        answer+=3**(q0+23-d)*(T(z,h)-T(z,h-e+1))
    return (answer%(1<<128))>>64
def obstruction():
    for n,w,r,a,u in pins:
        M=w-r+2
        v=single(r,a,u,M)
        numerator=(1-2**(a-1))*(2**(a*u)-3**u)
        den=2**a-3
        assert numerator%den==0
        assert (v*3**(r+u)-numerator//den)%(1<<M)==0
        assert 0<v<=1<<(n-r) and v%2==1 and 1585*r>1000*(w-1-n)
        checked=0
        # Every eligible narrower block containing r, including shortened ends.
        for N in range(n,w-1):
            for E in range(1,w-N):
                first=1000*E//1585+1
                assert first<=r<=N
                for t in range(r,N+1):
                    m=N+E-t+3
                    assert m<=M
                    for b in range(r,first-1,-1):
                        P=N-b+old.ceil(585*(t-b),1000)+1
                        if P>=m:break
                        D=3**(r-b)*v
                        assert 0<D<=1<<(P-1)
                        aa=min(a,m+1)
                        uu=min(u,1+(m-1)//aa)
                        assert D==single(b,aa,uu,m)
                        score=(word(b,aa,uu,m)+3)%(1<<64)
                        assert score<=4+(1<<(64-min(60,m-P+1)))
                        checked+=1
        print('obstruction',n,w,r,a,u,'M',M,'v',v,'bits',v.bit_length(),'eligible blocks',checked)

def retained(b,table,cap,last):
    # Use the same outward 96-place rounding and the full recurrence, with
    # either the optimistic W_low for both types or the filed rows alone.
    def window(i,t):
        n=old.ceil(H[i],B)
        if cap and n>cap:return None
        if table is not None:
            return min((v for N,v in table[t] if N>=n),default=None)
        return max([n+1]+[w for h,w,*_ in pins if h<=n])
    G=229
    A,D=old.coeffs(delta,G)
    H=[];P=[]
    rho=B//8
    for i in range(last+1):
        H.append(b*B if i<2 else max(b*B,P[i-2]-rho))
        options=[old.a*b]
        for j,t in [(i-2,1),(i-3,4),(i-4,None)]:
            if j<0:continue
            loss=rho*(i-j-1)
            y=old.ceil(old.a*(P[j]-loss),B)
            if t:
                w=window(j,t)
                if w is not None:y=min(y,H[j]+(old.a-B)*w-loss)
            options.append(y)
        P.append(max(P[-1] if P else 0,min(max(options),old.ceil(old.a*H[i],B))))
    if table is not None:
        assert (H,P)==old.profiles(level,1,b,False,2,rho,last)
    def T(s):
        return sum(H[j] for j in range(s-2,-1,-2))
    ans=[(b*A[G]//B,0)]
    for i in range(1,last+1):
        v1=T(i)*B**2+max(0,delta*A[G-i]-B**2)*H[i]
        v2=T(i+1)*B**2+max(0,delta*D[G-i]-B**2)*P[i-1]
        ans.append((max(v1,v2)//(delta*B**2),i))
    minimum=min(ans)
    assert minimum[0]>q
    print('retained','filed' if table else 'optimistic','b',b,'cap',cap,
          'last',last,'minimum split',*minimum,'margin',minimum[0]-q)
    return minimum
if __name__=='__main__':
    level,table=load()
    upper(level)
    obstruction()
    retained(70,table,None,228)
    retained(81,None,None,96)
    retained(81,None,5479170,228)
    old.tests(level)
