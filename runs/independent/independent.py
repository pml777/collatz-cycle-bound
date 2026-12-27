"""U4, Q298. Rebuild the inequalities from the page, using only row settings
from the printed files. A separate C++ executable certifies those settings.
No imports from the XF3 scripts. Run from this directory, without -O.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from bisect import bisect_left
from math import gcd
import sys
ROOT = Path(__file__).resolve().parents[1] / "code"
FILES = ["RUN_BOUND","ENDINGS","BLOCKS"]
def read(tag):
    return (ROOT/f"Q298_{tag}_XF3.txt").read_text().splitlines()
def ceil(a,b=1):
    return -((-a)//b)
def fmt(z,p):
    return ("-" if z<0 else "")+str(abs(z)//10**p)+"."+str(abs(z)%10**p).zfill(p)
def enclosure(interval,p=12):
    l,r=interval
    x=l*10**p//S
    assert x*S < l*10**p and r*10**p<(x+1)*S
    return "["+fmt(x,p)+","+fmt(x+1,p)+"]"

# 672 binary places. Direct odd series with flooring on every term.
# The remainder after 345 terms at z<=1/2 is < 2^-689.
S = 2**672
def logs(u,v):
    assert 0<=2*u<=v
    x,y=u,v
    s=0
    for j in range(345):
        s+=(2*S*x)//((2*j+1)*y)
        x*=u*u
        y*=v*v
    return s,s+346
L2,H2=logs(1,3)
L3,H3=logs(1,2)
def ln(a,b):
    # For larger rational arguments avoid constructing huge powers.
    assert min(a,b)>0
    d=a.bit_length()-b.bit_length()
    if d>0: b<<=d
    else: a<<=-d
    if a<b: a*=2; d-=1
    assert b<=a<2*b
    z=((a-b)*S)//(a+b)
    # y encloses z^(2j+1) after rescaling.
    lo=hi=0
    y0=z; y1=z+1
    for j in range(232):
        lo+=2*y0//(2*j+1)
        hi+=ceil(2*y1,2*j+1)
        y0=y0*z*z//(S*S)
        y1=ceil(y1*(z+1)**2,S*S)
    assert 3**465 > S*4
    return lo+min(d*L2,d*H2),hi+1+max(d*L2,d*H2)

F=2**71
B=2**96
a=ceil(B*H3,L2)
assert (a-1)*H2<B*L3 and a*200<317*B
delta=2*B-a-(B>>65)
K0,T0=11571718688839,18340740190704
cut=2**160
HSET=tuple(range(70,85))+(90,100,120,145,170,200)

def gap(k,t):
    return t*L2-k*H3,t*H2-k*L3
def fg(k,t):
    l,h=gap(k,t)
    return F*l,F*h
def records():
    # One denominator at a time in the determinant-one interval.
    x,y=1,1
    u,v=1,2
    r=[(u,v)]
    while x+u<cut:
        assert x*v-u*y==1
        i,j=x+u,y+v
        l,h=gap(i,j)
        if l>0:
            assert h<gap(u,v)[0]
            r.append((i,j))
            u,v=i,j
        else:
            assert h<0
            x,y=i,j
    assert x*v-u*y==1 and gap(u,v)[0]*2**201>400*S
    return r
R=records()
assert len(R)==266
STAR=next(pair for pair in R if fg(*pair)[1]<S)
assert 600*(21+14*162)*317**200<2**160*200**200
assert L3*2**11>1200*S

def req(tag):
    for line in read(tag):
        if line.startswith("CERTIFY "):
            yield tuple(map(int,line.split()[1:]))
        if line.startswith("CHECK "):
            yield (1,6,*map(int,line.split()[1:]))
spec=[list(req(t)) for t in FILES]
assert list(map(len,spec))==[89,57,12]
grids=[]
for level in range(3):
    grid={}
    for c,t,n,e in sum(spec[:level+1],[]):
        grid.setdefault((c,t if t!=6 else 1),[]).append((n,n+e))
    for k,items in grid.items():
        # Coarsening of row input height is allowed. Take suffix minima.
        items.sort()
        vals=[x[1] for x in items]
        for j in range(len(vals)-2,-1,-1): vals[j]=min(vals[j+1],vals[j])
        grid[k]=[B*x[0] for x in items],vals
    grids.append(grid)

@lru_cache(None)
def profiles(level,c,b,m,stage,d,limit):
    def window(t,ht):
        h,v=grids[level][(c,t)]
        j=bisect_left(h,ht)
        return None if j==len(h) else v[j]
    def up(x):
        return ceil(x*a,B)
    w=1 if m else 2
    H=[];P=[]
    for i in range(limit+1):
        H.append(max(b*B,P[i-w]-d) if i>=w else b*B)
        x=up(H[i])
        if m:
            for dist,t in enumerate((2,3,5)[:min(i,stage)],1):
                u=H[i-dist]
                e=window(t,u)
                if e is not None:
                    x=min(x,u+(a-B)*e-d*dist)
        else:
            allowed=min(stage,2)
            bounds=[a*b]
            for f in range(1,min(allowed+1,i-1)+1):
                # f indicates number of intervening falling groups,
                # case allowed+1 includes every larger number.
                pos=i-f-1
                y=up(P[pos]-f*d)
                if f<=allowed:
                    e=window(1 if f==1 else 4,H[pos])
                    if e is not None:
                        y=min(y,H[pos]+(a-B)*e-f*d)
                bounds.append(y)
            x=min(x,max(bounds))
        P.append(max(P[-1] if i else 0,x))
    assert all(l<=r for l,r in zip(H,H[1:]))
    return H,P
@lru_cache(None)
def coeffs(d,G):
    D=[0,B>>32]
    A=D[:]
    for j in range(2,G+1):
        D.append(A[-1]+ceil(max(0,B*B-A[-1]*d),2*B))
        A.append(max(D[-1],B+ceil(a*D[-2],B)))
    return A,D

@lru_cache(None)
def arcs(level,c,b,d,G,relaxed):
    # B[j] and the outgoing slope. In the independent reading use the
    # small drop 1/8 for the actual heights, delta on the adjusted heights.
    A,D=coeffs(d,G)
    splits=range(64,97) if relaxed else range(1,113)
    pmax=min(G-1,splits.stop-1)
    H,P=profiles(level,c,b,False,2,B//8 if relaxed else d,pmax)
    T=[0,0]
    for i in range(pmax):
        T.append(T[i]+H[i])
    best=[0,0]; rate=[0,0]
    for j in range(2,G+1):
        initial=b+(2*j if relaxed else 0)
        fixed=b+2**32+2
        # Integer lengths allow flooring the final rational bound.
        # In the earlier circular test we retain the weaker ceiling.
        length = (lambda x,y:x//y) if relaxed else ceil
        u=fixed+2*j+length(A[j]*initial,B)
        for p in splits:
            if p>=j: break
            l=j-p
            add=2*l*B if relaxed else 0
            # Keep all factors to end, then take ceilings.
            z1=max(0,d*A[l]-B*B)*(H[p]+add)+T[p]*B*B
            z2=max(0,d*D[l]-B*B)*(P[p-1]+add)+T[p+1]*B*B
            cost=length(max(z1,z2)+initial*B**3,d*B*B)
            u=min(u,cost+fixed+2*l)
        best.append(max(best[-1],u))
        rate.append(max(rate[-1],ceil(best[j]-best[2],j-2)) if j>2 else 0)
    return best,rate
def low_arc(level,G):
    A,D=coeffs(delta,G)
    H,P=profiles(level,1,70,False,2,B//8,96)
    return min([70*A[G]//B]+[max(0,(delta*A[G-p]-B*B)*H[p],
        (delta*D[G-p]-B*B)*P[p-1])//(delta*B*B) for p in range(64,97)])
def cap_arc(level,b,G,L,c=1):
    best,rate=arcs(level,c,b,delta,G,True)
    return L*best[2]+(G-2*L)*rate[G-2*L+2]

def capacity(c,b,m,stage,C,d):
    w=1 if m else 2
    H,_=profiles(0,c,b,m,stage,d,C)
    n=C//w
    vals=[]
    if not m and stage==3: best,rate=arcs(0,c,b,d,C,False)
    rises=n*b*B
    for L in range(n,0,-1):
        rises+=H[C-L*w]-b*B
        if m:
            v=C+rises//B
        else:
            v=ceil(rises+B,2*B-a)
            if stage==3:
                v=min(v,L*best[2]+(C-2*L)*rate[C-2*L+2])
        vals.append(v)
    return vals[::-1]
@lru_cache(None)
def caps(m,stage,C,c=1,minimum=0):
    d=delta if c==1 else 2*B-a-ceil(abs(c)*B*S,minimum*L2)
    assert d>0
    heights=HSET if c==1 else tuple(range(9))
    n=C//(1 if m else 2)
    accum=[0]*n
    table=[[] for _ in range(n)]
    for b in heights:
        v=capacity(c,b,m,stage,C,d)
        for j in range(n):
            accum[j]=max(accum[j],v[j])
            table[j].append(accum[j])
    return table
def pins(tab,k,heights=HSET,initial=70):
    v=[bisect_left(col,k) for col in tab]
    return [heights[r-1]+1 if r else initial for r in v]
def prices(tab,m,k):
    e=pins(tab,k)
    rhs=(1 if m else 2)*sum(2**(201-max(71,z)) for z in e)
    return e,rhs
def survives(tab,m,k,t):
    r=prices(tab,m,k)[1]
    l,h=gap(k,t)
    assert h<0 or l>0
    if h<0: return False
    if (l<<201)>r*S: return False
    assert (h<<201)<r*S
    return True

def ranges(e,m,k,t):
    l,h=gap(k,t)
    def enough(f):
        cap=(1 if m else 2)*sum((Q(1,max(f,1<<u)) for u in e),Q(0))
        assert not l<=cap*S<=h
        return cap*S<l
    lo=F//2
    hi=1<<90
    while lo+1<hi:
        mid=(lo+hi)//2
        if enough(2*mid): hi=mid
        else: lo=mid
    assert enough(2*hi) and not enough(2*lo)
    return 2*hi

def mu(x,y,k):
    l=ln(L3,1200*y)[0]
    h=ln(H3,1200*x)[1]
    a1,a2=ln(2*k,1)
    return enclosure((S*l//a2,ceil(S*h,a1)))

def pair_search(m,C):
    tab=caps(m,3,C)
    K=tab[0][-1]
    assert K<cut
    k0,t0=STAR
    z0=-(K*gap(*STAR)[1])//L2
    z1=ceil(k0*C*S,F*L2)
    ok=[]
    for j in range(z0,z1+1):
        start=(-j*pow(t0,-1,k0))%k0
        start+=k0*ceil(K0-start,k0)
        for k in range(start,K+1,k0):
            t,r=divmod(j+t0*k,k0)
            assert not r
            if t>=T0 and survives(tab,m,k,t):ok.append((k,t))
    assert ok==[STAR],ok
    return K,z0,z1

def witnesses(m):
    # Independently solve the last exclusion by a monotone budget search.
    res=[]
    for st in range(4):
        def bad(C):
            tab=caps(m,st,C)
            return [(k,t) for k,t in R if survives(tab,m,k,t)]
        i,j=(1,160) if m else (2,240)
        while j-i>1:
            mid=(i+j)//2
            if bad(mid):j=mid
            else:i=mid
        assert not bad(i) and bad(i+1)==[STAR]
        res.append(i)
    return res

def box_output(m,M):
    kind='m' if m else 'R'
    k,t=STAR
    C=M+1
    K,z0,z1=pair_search(m,C)
    print("BOX",kind,C,"kmax",K,"det",z0,z1)
    tab=caps(m,3,C)
    e,r=prices(tab,m,k)
    def fcap(v): return fmt(ceil(v*F*10**12,1<<201),12)
    print('LEFT',kind,C,'k,t',k,t,'Fg',enclosure(fg(k,t)),'pin exponents',e[:6],'Fcap',fcap(r))
    f=ranges(e,m,k,t)
    l,h=gap(k,t)
    target=mu(l,h,k)
    price=mu(r*(S>>201),r*(S>>201),k)
    print("INPUTS",kind,"least even checked range",f,"bits",(f-1).bit_length(),
          "odd floor",k+1,"call floor",t+1,"exponent at actual gap",target,"exponent at cap",price)
    for c in (M,C):
        u=caps(m,3,c)
        e,r=prices(u,m,k)
        print("ROOT",kind,c,"at b=70..76",u[0][:7],"first floors",e[:6],"Fcap",fcap(r))
    ex,old=prices(tab,m,k)
    assert tab[0][0]>=k and ex[0]==70
    assert (old-(1 if m else 2)*((1<<130)-(1<<126)))*S < (l<<201)

def new_ranges(G,level):
    # First four records where the scaled gap is small enough, then the rest.
    idx=next(i for i,kt in enumerate(R) if fg(*kt)[1]<G*S)
    assert fg(*R[idx-1])[0]>358*S
    print('RECORDS',len(R),'first relevant index',idx,'previous scaled gap',enclosure(fg(*R[idx-1])))
    for j,L in enumerate([10,6,4,1,1]):
        k,t=R[idx+j]
        b=80 if j<4 else 200
        price=2*(L-1)+Q(2*(G//2-L+1),2**(b-70))
        lo,hi=fg(*(R[idx+j] if j<4 else R[-1]))
        assert lo>S*price
        cap=cap_arc(level,b,G,L)
        assert cap<k
        print('BAND',j+1,'from k,t',k,t,'b',b,'marks',L,'scaled gap min',
              enclosure((lo,hi),12 if j<4 else 45),'scaled price',price,
              'cap',cap,'slack',k-cap)
        if L==1:
            assert F*(lo+G*S*F)<(2**(b+1)-1)*(F-G)*lo
            print('RAW one-date count zero at every rising start in band',j+1)
    assert 400*2**11<2**20
    print('TAIL n>=160 PASS')
    K=STAR[0]
    assert fg(*STAR)[1]<2*S and low_arc(level,G+1)>K
    if G==210:
        for b in range(70,81):
            cap=cap_arc(level,b,G+1,1)
            assert cap>K
            print('NEXT',G+1,'one arc at b',b,'cap',cap,'excess',cap-K)
        print('ALL BUDGETS THROUGH',G,'EXCLUDED. FLOOR',G+1)
    else:
        n=(G+1)//2
        b=next(u for u in range(70,201) if fg(*STAR)[0]*2**(u-70)>2*n*S)
        assert fg(*STAR)[1]*2**(b-71)<2*n*S
        least=low_arc(level,G+1)
        print('NEXT',G+1,'first b forcing a mark',b,'cap',cap_arc(level,b,G+1,1),
              'one-arc lower bound for all b>=70',least,'excess',least-K)
        print('ALL BUDGETS THROUGH',G,'EXCLUDED. FLOOR',G+1,
              'gains over 211, 208, 200, 178',G+1-211,G+1-208,G+1-200,G+1-178)

def act(word,x,c):
    for e in word:
        x=(3*x+c)/2 if e else x/2
    return x
def count(word,H,c):
    m=3**sum(word)
    s=act(word,Q(0),c)
    r=s.numerator*pow(s.denominator,-1,m)%m
    v=H.numerator//H.denominator
    return v//m if r==0 else (v+m-r)//m
def tests(level):
    for x,c in [(19,5),(23,5),(5,-1),(17,-1)]:
        path=[]; gaps=[]; curr=x
        while not path or curr!=x:
            assert curr not in path and len(path)<15
            path.append(curr)
            a1=3*curr+c
            f=(a1&-a1).bit_length()-1
            gaps.append(f)
            u=a1>>f
            assert 2**f*u==3*curr+c and u%2==1
            curr=u
        assert min(path)==x and x>=3*abs(c)
        k,t=len(path),sum(gaps)
        lo,hi=gap(k,t)
        mt=[i for i in range(k) if gaps[i-1]>1]
        rt=[i for i in mt if gaps[i]==1]
        group=sum(gaps[i-1]!=gaps[i] for i in range(k))
        tag=''.join(map(str,gaps))
        if not level:
            for m,stages,C,w in [(True,mt,len(mt),1),(False,rt,group,2)]:
                tab=caps(m,3,C,c,x)
                ex=pins(tab,k,tuple(range(9)),0)
                den=[max(x-abs(c),2**j+2-c-abs(c)) if j else x-abs(c) for j in ex]
                assert all(den[i]<=y-abs(c) for i,y in enumerate(sorted(path[i] for i in stages)))
                bound=sum(Q(w*abs(c),d) for d in den)
                assert abs(lo)<bound*S and abs(hi)<bound*S
                print('CONTROL',x,'c',c,'gaps',tag,('m' if m else 'R'),C,
                      'gap',enclosure((lo,hi)),'abs cap',bound,'PASS')
            if x==19:
                assert lo*18>2*S
                print('WRONG UNIT WEIGHT through 19 rejected as expected 2 / 18')
        else:
            checked=0
            for b in range(9):
                Y=2**(b+1)-c
                active=[i for i in rt if path[i]<=Y]
                for l in range(1,len(rt)+1):
                    edge=(l-1)*Q(2*abs(c),x-abs(c))+Q(2*abs(c)*(len(rt)-l+1),
                               max(x-abs(c),2**(b+1)+2-c-abs(c)))
                    assert l<=len(active) or max(abs(lo),abs(hi))<S*edge
                for l in range(1,len(active)+1):
                    for chosen in combinations(active,l):
                        assert k<=cap_arc(level,b,group,l,c)
                        for s,u in zip(chosen,chosen[1:]+chosen[:1]):
                            f=gaps[s:u] if u>s else gaps[s:]+gaps[:u]
                            W=sum(([1]+[0]*(r-1) for r in f),[])
                            B0=min(Q(Y),act(W,Q(Y),c))
                            assert act(W,Q(path[s]),c)==path[u]<=B0
                            more=[] if l==1 else [1,1]
                            assert count(W+more,act(more,B0,c),c)>0
                            checked+=1
            print('CONTROL',x,'c',c,'gaps',tag,'groups',group,'arc checks',checked,'PASS')
    if level:
        nums=[count([1,1,1,0,0],Q(19),c) for c in (5,1)]
        assert nums==[1,0]
        print('CONTROL 11100 through 19 at H=19 counts with +5 and +1',*nums)
def run_bound():
    tests(0)
    print('TAIL beyond 2^160 PASS; row 8 Fg',enclosure(fg(K0,T0),18))
    p=fg(K0,T0)
    assert p[0]//S==p[1]//S
    print('ROW 8 plain R floor',p[0]//S+1)
    assert 3**55>2**87 and 4**78>2**32*3**78
    print('L10 fixed-pair only 139019887 rise+fall cap',55+78,'R floor',2*ceil(139019887,133))
    print('FAREY',len(R),'upper records before',cut,'last',R[-1])
    for m in (True,False):
        st=witnesses(m)
        for i,v in enumerate(st):
            print('STAGE',('m' if m else 'R'),i,'M',v,'next records',[STAR])
        box_output(m,st[-1])

def arithmetic():
    # Build exactly the substantive scalar lines in all three outputs.
    run_bound()
    tests(1)
    print('NEW ROWS',len(spec[1]),'floor gains over 208, 200, 178',211-208,211-200,211-178)
    new_ranges(210,1)
    print('SECTION 9 lower bound on 211 one-arc cap for all b>=70',low_arc(1,211))
    tests(2)
    new_ranges(215,2)

def cited():
    for tag in FILES:
        for i,line in enumerate(read(tag),1):
            if line.split()[0] in ('CERTIFY','GRID','INPUT','CHECK','BOUND','CERTIFIED','WORD'):continue
            yield tag,i,line

def verify():
    from contextlib import redirect_stdout
    import io
    buf=io.StringIO()
    with redirect_stdout(buf):
        arithmetic()
    observed=buf.getvalue().splitlines()
    for (tag,lineno,reported),actual in zip(cited(),observed,strict=True):
        if reported!=actual:
            print("DIFF",tag,lineno,reported)
            print("HERE",actual)
        else:
            print("PASS",tag,lineno,actual)
    assert observed==[v for _,_,v in cited()]
    print("Scalar rows matched",len(observed))
def compare_grid():
    lines=Path('grid.out').read_text().splitlines()
    assert len(lines)==sum(map(len,spec))
    for lev,tag in enumerate(FILES):
        desired=[s for s in read(tag) if s.startswith(('GRID ','BOUND '))]
        total=[0,0,0]
        for (c,t,n,e),line in zip(spec[lev],desired,strict=True):
            c1,t1,n1,u,i,j,A,d,v=map(int,lines.pop(0).split())
            assert (c,t,n,n+e)==(c1,t1,n1,u)
            if t==6:
                assert j==0
                actual='BOUND '+' '.join(map(str,(n,u,i,A,d,v)))
                total=[x+y for x,y in zip(total,[i,d,v])]
            else:
                actual='GRID '+' '.join(map(str,(c,t,n,u,i,j)))
            assert actual==line,(tag,line,actual)
            print('MATCH',actual)
        if lev==2:
            end=f'CERTIFIED {len(desired)} blocks, divisions, windows '+' '.join(map(str,total))
            assert end in read(tag)
            print('MATCH',end)
    assert not lines
if __name__=="__main__":
    assert __debug__
    if 'raw' in sys.argv: arithmetic()
    else:
        verify()
        if 'full' in sys.argv: compare_grid()
