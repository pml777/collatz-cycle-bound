"""Rational bounds, arc recurrence and signed controls for endpoint.py."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from bisect import bisect_left
from math import gcd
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

# The current replay appends its own single 80-row grid.
grids = []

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
def cap_arc(level,b,G,L,c=1):
    best,rate=arcs(level,c,b,delta,G,True)
    return L*best[2]+(G-2*L)*rate[G-2*L+2]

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
    nums=[count([1,1,1,0,0],Q(19),c) for c in (5,1)]
    assert nums==[1,0]
    print('CONTROL 11100 through 19 at H=19 counts with +5 and +1',*nums)
