"""Section 9. Use the checked Q298 grid as input and prove new rows on the same checker."""
from pathlib import Path
import tempfile
from functools import lru_cache
import subprocess
from fractions import Fraction as R
import Q298_RUN_BOUND_XF3 as x
from Q298_RUN_BOUND_XF3 import D,Q,F,drop,gap,interval,say

EXTRA={
  1: [
    (80,21),(127,22),(140,22),(154,22),(214,23),(221,23),
    (234,23),(257,24),(353,25),(371,25),(385,25),(421,26),
    (574,27),(602,28),(625,28),(682,29),(926,32),(971,32),
    (1007,33),(1098,34),(1486,38),(1558,39),(1615,40),(1761,42),
    (2378,49),(2492,50),(2584,52),(2815,54),(3797,66),(4126,70),
    (4493,74),(6057,93),(7165,106),(9655,136),(11418,250),(15382,812),
    (18190,304),(28830,6396),(45694,10139),(72423,16070),(114787,25472),
  ],
  4: [
    (80,45),(140,49),(214,53),(221,54),(353,73),(371,64),
    (574,104),(602,90),(971,109),(1558,161),(1615,436),(2378,359),
    (2584,209),(4126,321),(6580,1691),(11418,2629),
  ],
}

def build():
    source=Path(x.__file__).with_suffix('.cpp')
    lines=source.with_suffix('.txt').read_text().splitlines()
    for line in lines:
        if line.startswith('GRID '):
            _,c,i,n,s,_,_=line.split()
            x.grids.setdefault((int(c),int(i)),[]).append((int(n),int(s)))
    for i,small in enumerate([8,8,13,12,24],1):
        for c in (5,-1,1):
            expect=[(8,8+small)]+([(n,n+e) for n,e in x.SPEC[i]] if c==1 else [])
            assert x.grids[c,i]==expect
    say('INPUT rows checked against original SPEC',sum(map(len,x.grids.values())))
    with tempfile.TemporaryDirectory(prefix='xf_XF3_s9_') as work:
        binary=Path(work)/'bounds'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(source),
                        '-lgmpxx','-lgmp','-o',str(binary)],check=True)
        for i in EXTRA:
            for n,e in EXTRA[i]:
                say('CERTIFY',1,i,n,e)
                line=subprocess.check_output([str(binary),*map(str,(i,n,e,1))],text=True).strip()
                tag,cc,ii,nn,ss,num,nsplit=line.split()
                assert tag=='GRID' and list(map(int,(cc,ii,nn,ss)))==[1,i,n,n+e]
                say(line)
                x.grids[1,i].append((n,n+e))
            x.grids[1,i].sort()
            rows=x.grids[1,i]
            for j in range(len(rows)-2,-1,-1):
                n,s=rows[j]
                rows[j]=n,min(s,rows[j+1][1])

# The height at an open cut is inflated by two bits per remaining run
# only for length estimates. Peak bounds use only a 1/8-bit drop per fall.
@lru_cache(None)
def lines_at(b, limit, c=1):
    Z=b*D
    H,P=x.peaks(Z,'R',2,limit,c,drop=D//8)
    fall,both=x.suffix(limit)
    sums=[0,0]
    caps=[0,0]
    slopes=[0,0,0]
    for j in range(2,limit+1):
        sums.append(sums[-2]+H[j-2])
        # Exact prefix cost p, suffix length l. Use any of these splits.
        bound=None
        for p in (0, *range(64,min(j,97))):
            l=j-p
            z0=Z+2*j*D
            if p==0:
                u=both[l]*z0//(D*D)
            else:
                h=(z0+sums[p])*D*D+max(0,both[l]*drop-D*D)*(H[p]+2*l*D)
                v=(z0+sums[p+1])*D*D+max(0,fall[l]*drop-D*D)*(P[p-1]+2*l*D)
                u=max(h,v)//(drop*D*D)
            u+=2*l+b+(1<<32)+2
            bound=u if bound is None else min(bound,u)
        caps.append(max(caps[-1],bound))
        if j>2:
            slopes.append(max(slopes[-1],(caps[j]-caps[2]+j-3)//(j-2)))
    return caps[2],slopes


def arc_cap(G,b,j,c=1):
    if 2*j>G: return 0
    base,sl=lines_at(b,G,c)
    return j*base+(G-2*j)*sl[G-2*j+2]

def raw(word,c,Y):
    # Upper endpoint for the arc. Check T_11(B) for a proper arc followed by 11.
    p=1
    s=0
    for i,e in enumerate(word):
        p*=3**e
        s=3**e*s+e*(1<<i)
    d=1<<len(word)
    def count(top):
        first=(c*s*pow(d,-1,p))%p or p
        return max(0,1+(top-first)//p)
    return count(Y), R(p*Y+c*s,d)

def controls():
    for start,c in [(19,5),(23,5),(5,-1),(17,-1)]:
        xs=[]; aa=[]; v=start
        while not xs or v!=start:
            assert v>=3*abs(c) and v not in xs and len(xs)<20
            xs.append(v)
            v,e=x.step(v,c)
            aa.append(e)
        k,t=len(xs),sum(aa)
        G=sum(aa[i-1]!=a for i,a in enumerate(aa))
        idx=[i for i in range(k) if aa[i]==1 and aa[i-1]>1]
        l,u=gap(t,k)
        f=min(xs)-abs(c)
        assert Q*sum(R(2*abs(c),xs[i]-abs(c)) for i in idx)>max(abs(l),abs(u))
        tested=0
        for b in range(9):
            Y=(1<<(b+1))-c
            chosen=[i for i in idx if xs[i]<=Y]
            # Every candidate h with too little mass at h-1 must actually fit.
            for j in range(1,1+G//2):
                price=x.upper_by_floor([0]*(j-1)+[b+1]*(G//2-j+1),2,f,c)
                if Q*price<=max(abs(l),abs(u)):
                    assert Q*price<=min(abs(l),abs(u)) and len(chosen)>=j
                    assert k<=arc_cap(G,b,j,c)
            for mask in range(1,1<<len(chosen)):
                pin=[i for j,i in enumerate(chosen) if mask>>j&1]
                assert k<=arc_cap(G,b,len(pin),c)
                for pos,i in enumerate(pin):
                    j=pin[(pos+1)%len(pin)]
                    steps=(j-i)%k or k
                    seg=[aa[(i+q)%k] for q in range(steps)]
                    runs=sum(v!=seg[q-1] for q,v in enumerate(seg))
                    assert steps<=arc_cap(runs,b,1,c)
                    W=[e for a in seg for e in [1]+[0]*(a-1)]
                    N,T=raw(W,c,Y)
                    B=min(Y,T)
                    assert N>0 and xs[j]<=B
                    if len(pin)==1:
                        assert raw(W,c,B)[0]>0
                    else:
                        assert raw(W+[1,1],c,raw([1,1],c,B)[1])[0]>0
                    tested+=1
        assert tested
        say('CONTROL',start,'c',c,'gaps',''.join(map(str,aa)),
            'groups',G,'arc checks',tested,'PASS')
    assert raw([1,1,1,0,0],5,19)[0]==1 and raw([1,1,1,0,0],1,19)[0]==0
    say('CONTROL 11100 through 19 at H=19 counts with +5 and +1',1,0)

def proof():
    controls()
    G=210
    say('NEW ROWS',sum(map(len,EXTRA.values())),'floor gains over 208, 200, 178',*(G+1-a for a in (208,200,178)))
    assert 8**8>2*7**8 and 2*210<2**9
    rec=x.records()
    # All records below the cut have g*2^201>400 by x.records.
    # Prove five integer intervals by their first upper error.
    start=next(i for i,(k,t) in enumerate(rec) if F*gap(t,k)[0]<G*Q)
    k0,t0=rec[start-1]
    assert F*gap(t0,k0)[0]>G*Q
    say('RECORDS',len(rec),'first relevant index',start,
        'previous scaled gap',interval(*(R(F*v,Q) for v in gap(t0,k0))))
    cases=[(80,10),(80,6),(80,4),(80,1),(200,1)]
    for i,(b,j) in enumerate(cases):
        k,t=rec[start+i]
        l,u=gap(t,k)
        if i==4:
            # One bound through the whole remaining range.
            kmin,tmin=rec[-1]
            l,u=gap(tmin,kmin)
        Y=(1<<(b+1))-1
        cost=R(2*(j-1))+R(G-2*(j-1),1<<(b-70))
        assert F*l>Q*cost
        cap=arc_cap(G,b,j)
        assert cap<k
        say('BAND',i+1,'from k,t',k,t,'b',b,'marks',j,
            'scaled gap min',interval(R(F*l,Q),R(F*u,Q),45 if i==4 else 12),
            'scaled price',cost,'cap',cap,'slack',k-cap)
        if j==1:
            # On every mass-eligible list P<=1/(1-G/F). Even the raw endpoint
            # ceiling 1+G/g puts both ends inside Y, with room to spare.
            assert (1+R(G*Q,l))*R(F,F-G)<Y
            say('RAW one-date count zero at every rising start in band',i+1)
    assert 400*Q<F*x.L and x.L3>Q
    assert 600*(21+14*162)*1585**200 < (1<<160)*1000**200
    assert 1+G*(1<<(11+14*162)) < (1<<(20+14*162))-1
    say('TAIL n>=160 PASS')
    assert 2*D-x.al>0
    # At the next budget the first mark already fits the height calculation.
    k,t=rec[start+3]
    assert F*gap(t,k)[1]<2*Q
    for b in range(70,81):
        y=arc_cap(G+1,b,1)
        assert y>=k
        say('NEXT',G+1,'one arc at b',b,'cap',y,'excess',y-k)
    say('ALL BUDGETS THROUGH',G,'EXCLUDED. FLOOR',G+1)

if __name__=='__main__':
    assert __debug__
    build()
    proof()
