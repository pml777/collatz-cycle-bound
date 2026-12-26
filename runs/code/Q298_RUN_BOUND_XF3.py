"""XF3 Q298. Run with python3 -u Q298_RUN_BOUND_XF3.py. No downloaded code or tables."""
from fractions import Fraction as R
from pathlib import Path
from bisect import bisect_left
import subprocess
import tempfile
from functools import lru_cache

def say(*args):
    print(*args, flush=True)

T0, K0 = 18340740190704, 11571718688839
F = 2**71
Q = 2**448
D = 2**96
TOP = 2**160
BMAX = 200
HEIGHTS=tuple(range(70,85))+(90,100,120,145,170,200)
ONE = 2**(BMAX+1)

def log12(n, d):  # floor recurrence in units 1/Q for 1<=n/d<=2
    assert 0<d<=n<=2*d
    a,b=n-d,n+d
    u=Q*a//b
    s=0
    for j in range(160):
        s+=2*u//(2*j+1)
        u=u*a*a//(b*b)
    return s,s+1024

L,U=log12(2,1)
a,b=log12(3,2)
L3,U3=L+a,U+b
al=(D*U3+L-1)//L
ga=al-D
drop=2*D-al-(D>>65)
assert al*1000<1585*D and L*1000>693*Q and drop>0

def logpos(x):
    n,d=x.numerator,x.denominator
    e=n.bit_length()-d.bit_length()
    if e>=0: d<<=e
    else: n<<=-e
    if n<d: n*=2; e-=1
    l,u=log12(n,d)
    return R(l+min(e*L,e*U),Q),R(u+max(e*L,e*U),Q)

def gap(t,k):
    return t*L-k*U3,t*U-k*L3

def dec(x,digits=12,up=False):
    a=x.numerator*10**digits
    n=(a+(x.denominator-1 if up else 0))//x.denominator
    i,j=divmod(abs(n),10**digits)
    return ('-' if n<0 else '')+str(i)+'.'+str(j).zfill(digits)

def interval(l,u,digits=12):
    return '['+dec(l,digits)+','+dec(u,digits,True)+']'

def step(x,c):
    y=3*x+c
    a=(y&-y).bit_length()-1
    return y>>a,a

def controls():
    for start,c in [(19,5),(23,5),(5,-1),(17,-1)]:
        xs=[]; aa=[]; x=start
        while not xs or x!=start:
            assert x not in xs and len(xs)<20
            xs.append(x); x,a=step(x,c); aa.append(a)
        k,t=len(xs),sum(aa)
        idx=[i for i in range(k) if aa[i-1]>1]
        ridx=[i for i in idx if aa[i]==1]
        m=len(idx); runs=sum(a!=aa[i-1] for i,a in enumerate(aa))
        g,h=gap(t,k)
        assert (g>0 if c>0 else h<0)
        assert max(abs(g),abs(h))<Q*sum(R(abs(c),xs[i]-abs(c)) for i in idx)
        assert max(abs(g),abs(h))<Q*sum(R(2*abs(c),xs[i]-abs(c)) for i in ridx)
        assert 2*len(ridx)<=runs and 2*k-t<=aa.count(1)
        for i in idx:
            X=(xs[i]+c)//2
            r=(X&-X).bit_length()-1
            j=(i+r)%k
            assert aa[j]>1 and all(aa[(i+q)%k]==1 for q in range(r))
            P=(xs[j]+c)//2
            assert P==3**r*(X>>r)
            a=aa[j]
            u=1
            while aa[(j+u)%k]==a: u+=1
            for v in set([1,u]):
                nxt=(xs[(j+v)%k]+c)//2
                carry=sum(3**(v-1-z)*2**(a*z) for z in range(v))
                assert (1<<(a*v))*nxt==3**v*P+c*(2**(a-1)-1)*carry
                assert ((3**v*P+c*(2**(a-1)-1)*carry)%(2**(a*v)*(nxt&-nxt)))==0
        # Feed the exact minimum to the same height, pin and gap tests.
        f=min(xs)-abs(c)
        err=(D*abs(c)*Q+min(xs)*L-1)//(min(xs)*L)
        dy=2*D-al-err
        assert dy>0 and min(xs)>=5 and f>0 and max(abs(g),abs(h))<L
        for label,C,starts in [('m',m,idx),('R',runs,ridx)]:
            obj=Bound(label,3,C,c,tuple(range(9)),dy)
            ex=obj.floors(C,k)
            for v,e in zip(sorted(xs[i] for i in starts),ex):
                assert v-abs(c)>=max(f,(1<<e)+2-c-abs(c))
            right=upper_by_floor(ex,obj.w,f,c)
            assert max(abs(g),abs(h))<Q*right
            say('CONTROL',start,'c',c,'gaps',''.join(map(str,aa)),label,C,
                'gap',interval(R(g,Q),R(h,Q)),'abs cap',right,'PASS')
        if start==19:
            assert g*(start-1)>runs*Q
            say('WRONG UNIT WEIGHT through 19 rejected as expected',runs,'/',start-1)

def records():
    # Lower p/q and upper t/k, with tq-pk=1. The next mediant is the first
    # possible strict improvement of the upper error when it is positive.
    p,q,t,k=1,1,2,1
    result=[]
    while k<TOP:
        assert t*q-p*k==1 and gap(p,q)[1]<0<gap(t,k)[0]
        if k+q>=TOP:
            result.append((k,t))
            break
        lo,hi=gap(p+t,q+k)
        if lo>0:
            result.append((k,t))
            k+=q; t+=p
        else:
            assert hi<0
            p+=t; q+=k
    assert all(gap(t,k)[0]*ONE>400*Q for k,t in result)
    assert any((k,t)==(K0,T0) for k,t in result)
    return result

# (height limit N, excess E). Each row is a proposed inequality, proved
# from scratch before use. The three additions use the same grid routine.
SPEC={
  1: [(75,21),(118,24),(148,27),(202,31),(218,33),(236,34),(255,36),
      (378,46),(409,49),(607,65),(657,69),(711,74),(978,96),(1059,103),
      (1147,110),(1709,157),(1851,169),(2005,182),(2761,245),(3240,285),
      (4461,386),(5234,451),(5670,487),(7807,665),(8457,719),(13667,1153),
      (22088,1855),(35703,2990),(57710,4824),(89561,20616),(133688,30765),
      (152786,35157),(228064,52471),(389065,89501),(640000,200000)],
  2: [(75,20),(14018,577),(22873,931),(37327,1510),(60914,2453),
      (99410,3993),(162237,6506),(282511,23557),(452526,37725),
      (724856,60419),(1306211,108865),(2092295,174372),(3351449,279302),
      (5500000,1600000),(9700000,2350000),(16700000,3800000)],
  3: [(75,43),(323,60),(561,84),(978,125),(1578,185),(2761,304),
      (4783,877),(8860,1611)],
  4: [(76,35),(135,41),(206,48),(244,52),(344,62),(409,68),(630,91),
      (687,96),(1060,134),(1225,274),(1944,425),(3087,665),(5376,1504)],
  5: [(84,82),(180,82)]
}
grids={}
def build():
    source=Path(__file__).with_suffix('.cpp')
    with tempfile.TemporaryDirectory(prefix='xf_XF3_q298_') as work:
        binary=Path(work)/'bounds'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(source),
                        '-lgmpxx','-lgmp','-o',str(binary)],check=True)
        for c in (5,-1,1):
            for i,small in enumerate([8,8,13,12,24],1):
                rows=[(8,small)]+(SPEC[i] if c==1 else [])
                grids[c,i]=[]
                for n,e in rows:
                    say('CERTIFY',c,i,n,e)
                    line=subprocess.check_output([str(binary),*map(str,(i,n,e,c))],text=True).strip()
                    tag,cc,ii,nn,ss,num,nsplit=line.split()
                    assert tag=='GRID' and list(map(int,(cc,ii,nn,ss)))==[c,i,n,n+e]
                    say(line)
                    grids[c,i].append((n,n+e))
                assert all(n<m and v<=u for (n,v),(m,u) in zip(grids[c,i],grids[c,i][1:]))

def grid(i,z,c):
    a=grids[c,i]
    p=bisect_left(a,((z+D-1)//D,0))
    return a[p][1] if p<len(a) else None

def mult(z): return (al*z+D-1)//D
def peaks(z,kind,level,limit,c=1,drop=drop):
    w=1 if kind=='m' else 2
    H=[]; P=[]
    for i in range(limit+1):
        H.append(max(z,P[i-w]-drop) if i>=w else z)
        top=mult(H[i])
        if level and i>=w:
            if kind=='m':
                for size in range(2,level+2):
                    if i>=size-1:
                        h=H[i-size+1]
                        s=grid(5 if size==4 else size,h,c)
                        if s is not None: top=min(top,h+ga*s-(size-1)*drop)
            else:
                alt=mult(z)
                for d in range(1,level+1):
                    if i>=d+1:
                        h=H[i-d-1]
                        s=grid(1 if d==1 else 4,h,c)
                        pair=mult(P[i-d-1]-d*drop)
                        if s is not None: pair=min(pair,h+ga*s-d*drop)
                        alt=max(alt,pair)
                if i>=level+2:
                    alt=max(alt,mult(P[i-level-2]-(level+1)*drop))
                top=min(top,alt)
        P.append(max(P[-1],top) if i else top)
    return H,P

def suffix(limit,drop=drop):
    # Coefficients in units D for a suffix ending with a falling run.
    fall=[0,D>>32]
    both=fall.copy()
    for j in range(2,limit+1):
        rise=D+mult(fall[-1])
        a=both[-1]
        fall.append(a+(max(0,D*D-drop*a)+2*D-1)//(2*D))
        both.append(max(rise,fall[-1]))
    return fall,both

def arc_caps(H,P,coeff,drop=drop):
    # Prefix of b runs followed by l runs. At a split the suffix either
    # starts with a fall, or is unrestricted after a prefix ending in a fall.
    fall,both=coeff
    Z=H[0]
    caps=[0,0]
    sums=[0,0]
    for j in range(2,len(H)):
        sums.append(sums[-2]+H[j-2])
    for c in range(2,len(H)):
        best=None
        # A fixed finite menu of split points suffices for upper bounds.
        for l in range(max(1,c-112),c+1):
            b=c-l
            if b==0:
                num=both[l]*Z
                ux=(num+D*D-1)//(D*D)
            else:
                # If prefix ends with a fall its rise budget is sums[b].
                # If it ends in a rise append a fictitious closing fall.
                x=(Z+sums[b])*D*D+max(0,both[l]*drop-D*D)*H[b]
                y=(Z+sums[b+1])*D*D+max(0,fall[l]*drop-D*D)*P[b-1]
                ux=max(x,y)//(drop*D*D)
            v=ux+2*l+(Z//D)+(1<<32)+2
            best=v if best is None else min(best,v)
        caps.append(max(caps[-1],best))
    # A common chord, valid for every part of a partition.
    slopes=[0,0,0]
    for j in range(3,len(caps)):
        slopes.append(max(slopes[-1],(caps[j]-caps[2]+j-3)//(j-2)))
    return caps[2],slopes

class Bound:
    def __init__(self,kind,level,limit,c=1,heights=HEIGHTS,drop=drop):
        self.w=1 if kind=='m' else 2
        self.limit=limit
        self.heights=heights
        s=[peaks(b*D,kind,level if kind=='m' else min(level,2),limit,c,drop) for b in heights]
        self.curves=[h for h,p in s]
        self.dual=kind=='R' and level>=3
        if self.dual:
            coef=suffix(limit,drop)
            self.extra=[arc_caps(h,p,coef,drop) for h,p in s]
        assert all(all(x<=y for x,y in zip(a,b)) for a,b in zip(self.curves,self.curves[1:]))
        self.kind=kind
    @lru_cache(None)
    def table(self,C):
        # kth sorted starting height: inverse capacity at each tested height.
        w=self.w; M=C//w
        rows=[[] for _ in range(M)]
        for pos,H in enumerate(self.curves):
            total=sum(H[C-j*w] for j in range(1,M+1))
            for j in range(1,M+1):
                k=(total//D+C) if w==1 else (total+D)//(2*D-al)
                if self.dual:
                    c2,slopes=self.extra[pos]
                    k=min(k,j*c2+(C-2*j)*slopes[C-2*j+2])
                rows[j-1].append(k)
                total+=H[0]-H[C-j*w]
        for r in rows:
            for j in range(1,len(r)):
                r[j]=max(r[j],r[j-1])
        return rows
    def floors(self,C,k):
        # First b with capacity >= k. If previous b excluded, denominator >= 2^(previous b +1).
        prev=(self.heights[0],)+tuple(b+1 for b in self.heights)
        return [prev[bisect_left(row,k)] for row in self.table(C)]
    def total(self,C,k):
        return self.w*sum(ONE>>max(71,b) for b in self.floors(C,k))
    def surplus(self,C,k,t):
        lo,hi=gap(t,k)
        weight=self.total(C,k)
        assert hi*ONE<weight*Q or lo*ONE>=weight*Q
        return lo*ONE-weight*Q
    def failures(self,C):
        return [(k,t) for k,t in rec if self.surplus(C,k,t)<0]
    def maximum(self):
        l,r=self.w,self.limit
        assert not self.failures(l) and self.failures(r)
        while r>l+1:
            n=(l+r)//2
            if self.failures(n): r=n
            else: l=n
        return l

def upper_by_floor(b,w,f,c=1):
    return sum((R(w*abs(c),max(f,(1<<e)+2-c-abs(c))) for e in b),R(0))

def all_pairs(obj, C):
    # Outside this finite box the last (b=200) pin suffices, then Rhin.
    kmax=obj.table(C)[0][-1]
    assert kmax<TOP
    q,p=205632218873398596256,325919355854421968365
    gl,gu=gap(p,q)
    assert gl>0
    lo=-(kmax*gu//L)-1
    hi=q*C*Q//(F*L)+1
    assert (hi-lo+1)*(1+kmax//q)<1000000
    say('BOX',obj.kind,C,'kmax',kmax,'det',lo,hi)
    ans=[]
    for j in range(lo,hi+1):
        k=(-j*pow(p,-1,q))%q
        if k<K0: k+=((K0-k+q-1)//q)*q
        while k<=kmax:
            t=(p*k+j)//q
            assert t*q-p*k==j
            l,u=gap(t,k)
            assert u<0 or l>0
            if l>0 and obj.surplus(C,k,t)<0: ans.append((k,t))
            k+=q
    return sorted(ans)

def next_inputs(obj,M):
    C=M+1
    hits=all_pairs(obj,C)
    assert len(hits)>0 and not obj.failures(M)
    need=F
    thresholds=[]; direct=[]
    for k,t in hits:
        b=obj.floors(C,k)
        l,u=gap(t,k)
        say('LEFT',obj.kind,C,'k,t',k,t,'Fg',interval(R(F*l,Q),R(F*u,Q)),
            'pin exponents',b[:6],'Fcap',dec(R(F*obj.total(C,k),ONE),12,True))
        low=F//2; high=low
        def passes(z):
            v=upper_by_floor(b,obj.w,2*z)
            assert l>=v*Q or u<v*Q
            return l>=v*Q
        while not passes(high): high*=2
        while high>low+1:
            mid=(low+high)//2
            if passes(mid): high=mid
            else: low=mid
        assert passes(high) and not passes(high-1)
        need=max(need,2*high)
        num=logpos(R(L3,1200*u))[0],logpos(R(U3,1200*l))[1]
        den=logpos(R(2*k))
        thresholds.append((num[0]/den[1],num[1]/den[0]))
        cap=R(obj.total(C,k),ONE)
        v=logpos(R(L3,Q)/(1200*cap))[0],logpos(R(U3,Q)/(1200*cap))[1]
        direct.append((v[0]/den[1],v[1]/den[0]))
    say('INPUTS',obj.kind,'least even checked range',need,'bits',(need-1).bit_length(),
        'odd floor',max(k for k,t in hits)+1,'call floor',max(t for k,t in hits)+1,
        'exponent at actual gap',interval(min(x for x,y in thresholds),min(y for x,y in thresholds)),
        'exponent at cap',interval(min(x for x,y in direct),min(y for x,y in direct)))
    k,t=hits[0]
    for c in [M,C]:
        r=obj.table(c)[0]
        say('ROOT',obj.kind,c,'at b=70..76',r[:7], 'first floors', obj.floors(c,k)[:6],
            'Fcap',dec(R(F*obj.total(c,k),ONE),12,True))

def proof():
    global rec
    controls()
    rec=records()
    # Entire tail. Each successive octave doubles k and merely adds 14 to Z.
    assert 2**65*Q<F*L and L3>Q and 400*Q<F*L
    assert 600*(21+14*162)*1585**200 < TOP*1000**200
    assert (21+14*163)<2*(21+14*162)
    say('TAIL beyond 2^160 PASS; row 8 Fg',interval(*(R(F*x,Q) for x in gap(T0,K0)),18))
    lo,hi=gap(T0,K0)
    assert F*lo//Q==F*hi//Q
    say('ROW 8 plain R floor',1+F*lo//Q)
    assert 3**55>2**(32+55) and 4**78>3**78*2**32
    low=139019887
    say('L10 fixed-pair only',low,'rise+fall cap',55+78,'R floor',2*((low+132)//133))
    say('FAREY',len(rec),'upper records before',TOP,'last',rec[-1])
    for kind,limit in [('m',145),('R',222)]:
        for lv in range(4):
            obj=Bound(kind,lv,limit)
            M=obj.maximum()
            say('STAGE',kind,lv,'M',M,'next records',obj.failures(M+1))
        next_inputs(obj,M)

if __name__=='__main__':
    assert __debug__
    build()
    proof()
