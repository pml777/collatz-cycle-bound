"""Q303 XF3. Use --cap, --arithmetic, or the paths of both compiled checkers."""
from fractions import Fraction as R
from math import gcd, isqrt
from pathlib import Path
from subprocess import run
from sys import argv

import Q301_COVER_XF3 as g
from Q301_COVER_XF3 import F, D, Q

HERE = Path(__file__).resolve().parent
BASE = HERE / 'Q303_CEILING_XF3'
K = 205632218873398596256
T = 325919355854421968365
# n, w, r, a, u. Each forces total >=w at every table height N>=n.
OBS = [(81,91,41,30,3), (129,141,7,8,13), (134,145,90,22,3),
       (211,229,181,10,3), (219,230,174,25,2), (353,368,27,195,1)]

def upper_gap(k,t):
    return t*g.h2-k*g.l3

def obstruction():
    assert 0 < F*g.gap(K,T) <= F*upper_gap(K,T) < 2*Q
    assert 210163*Q < 10**6*F*g.gap(K,T) <= 10**6*F*upper_gap(K,T) < 210164*Q
    assert F*upper_gap(K,T)*1024 < 228*Q < F*g.gap(K,T)*2048
    for n,w,r,a,u in OBS:
        assert 1<=r<=n<w and 1585*r>1000*(w-1-n) and a>=2 and u>=1
        L=2**(w-r+2)
        poly=(1-2**(a-1))*((2**(a*u)-3**u)//(2**a-3))
        v=poly*pow(3,-r-u,L)%L
        assert 0<v<=2**(n-r) and v%2==1
        print('RESIDUE',n,w,r,a,u,'bits',v.bit_length())
    # First allow every row height. Then allow every prefix length.
    for top,last in [(None,96),(5479170,228)]:
        h,p,values=lower(229,81,top)
        least,cut=min(values[:last+1])
        assert least>K
        print('LOWER','N',top or 'unlimited','prefix',last,
              'ceil H94',-(-h[94]//D),'ceil H96',-(-h[96]//D),
              'minimum',least,'at',cut,'excess',least-K)

def lower(G,b,top,witnesses=OBS,fixed=None):
    """Lower bound on the numerical upper estimate, in units of odd steps."""
    H=[]; P=[]
    for i in range(G):
        H.append(max(b*D,P[i-2]-D//8) if i>=2 else b*D)
        c=[g.up(b*D)]
        for r in (1,2):
            j=i-1-r
            if j<0:
                continue
            y=g.up(P[j]-r*D//8)
            n=-(-H[j]//D)
            if fixed is not None:
                options=[s+e for t,s,e in fixed if s>=n and (t==4 or r==1)]
            elif top is None or n<=top:
                options=[max([n+1]+[w for n0,w,*_ in witnesses if n>=n0])]
            else:
                options=[]
            if options:
                y=min(y,H[j]+(g.alpha-D)*min(options)-r*D//8)
            c.append(y)
        if i>=4:
            c.append(g.up(P[i-4]-3*D//8))
        P.append(max(P[-1] if P else 0,min(g.up(H[i]),max(c))))
    A=[0,D//2**32]; B=A.copy()
    for i in range(2,G+1):
        B.append(A[-1]-(-max(0,D**2-g.delta*A[-1])//(2*D)))
        A.append(max(B[-1],D+g.up(B[i-1])))
    sums=[sum(H[i-2*j] for j in range(1,i//2+1)) for i in range(G+1)]
    def bound(p):
        l=G-p
        if p==0:
            return b*A[G]//D
        def term(i,c,h):
            return (sums[i]*D**2+max(0,g.delta*c-D**2)*h)//(g.delta*D**2)
        return max(term(p,A[l],H[p]),term(p+1,B[l],P[p-1]))
    return H,P,[(bound(p),p) for p in range(G)]

def window_count(m):
    # sum floor((m-1)/a) over 2<=a<m by pairing factors about sqrt(m-1).
    r=isqrt(m-1)
    return 2*sum((m-1)//i for i in range(1,r+1))-r*r-(m-1)

def later(checker):
    rows=[tuple(map(int,l.split())) for l in BASE.with_suffix('.rows').read_text().splitlines()]
    receipt=BASE.with_suffix('.parts').read_bytes()
    if checker:
        tests=b''.join(b' '.join(line.split()[1:7])+b'\n' for line in receipt.splitlines())
        got=run([checker],input=tests,capture_output=True,check=True)
        assert got.stdout==receipt
        for t in (1,4):
            bad=run([checker],input=f'{t} 80 4 1\n',text=True,capture_output=True)
            assert bad.returncode==1 and 'HIT' in bad.stderr
    # Original jobs can finish in any order. Verify an exact partition and the
    # word counts independently of the program which performed the exclusions.
    counts=[0,0,0]
    starts={row:1 for row in rows}
    assert len(starts)==len(rows)==34
    for line in receipt.splitlines():
        tag,*fields=line.split()
        assert tag==b'PASS'
        t,n,e,width,f,l,all_blocks,rights,lefts,big=map(int,fields)
        row=t,n,e,width
        first=1+1000*e//1585
        assert t in (1,4) and 0<e<n<=5000000 and 1<=width<=n
        assert all_blocks==(n-first)//width+1 and starts[row]==f<=l<=all_blocks
        L=Rgt=largest=0
        for j in range(f,l+1):
            b=first+(j-1)*width
            end=min(b+width-1,n)
            m=n+e-end+3
            p=n-b+1+(585*(end-b)+999)//1000
            assert b<=end and 2<=m<=5000000 and m-p+1>=2 and 8*m*3**23<2**64
            v=window_count(m)
            Rgt+=m+v
            if t==4:
                L+=v
            largest=max(largest,m)
        assert (rights,lefts,big)==(Rgt,L,largest)
        starts[row]=l+1
        counts[0]+=l-f+1
        counts[1]+=rights
        counts[2]+=lefts
    for row,i in starts.items():
        t,n,e,width=row
        assert i==(n-1-1000*e//1585)//width+2
    print('LARGE rows',len(rows),'parts',len(receipt.splitlines()),'blocks right left',*counts)
    return [row[:3] for row in rows]

def controls():
    def raw(word,c,Y):
        p,s=1,0
        for i,e in enumerate(word):
            p*=3**e
            s=3**e*s+e*2**i
        d=2**len(word)
        first=c*s*pow(d,-1,p)%p or p
        return max(0,1+(Y-first)//p),R(p*Y+c*s,d)
    for start,c in [(19,5),(23,5),(5,-1),(17,-1)]:
        xs=[]; aa=[]; v=start
        while not xs or v!=start:
            assert v>=3*abs(c) and v not in xs and len(xs)<20
            xs.append(v)
            y=3*v+c
            a=(y&-y).bit_length()-1
            v=y>>a
            aa.append(a)
        k,t=len(xs),sum(aa)
        idx=[i for i in range(k) if aa[i]==1 and aa[i-1]>1]
        groups=sum(aa[i-1]!=a for i,a in enumerate(aa))
        assert Q*sum(R(2*abs(c),xs[i]-abs(c)) for i in idx)>max(abs(g.gap(k,t)),abs(upper_gap(k,t)))
        tested=0
        for b in range(9):
            Y=2**(b+1)-c
            chosen=[i for i in idx if xs[i]<=Y]
            for mask in range(1,1<<len(chosen)):
                pin=[i for j,i in enumerate(chosen) if mask>>j&1]
                for pos,i in enumerate(pin):
                    j=pin[(pos+1)%len(pin)]
                    steps=(j-i)%k or k
                    seg=[aa[(i+q)%k] for q in range(steps)]
                    word=[e for a in seg for e in [1]+[0]*(a-1)]
                    cap=min(Y,raw(word,c,Y)[1])
                    assert xs[j]<=cap
                    extra=[] if len(pin)==1 else [1,1]
                    assert raw(word+extra,c,raw(extra,c,cap)[1])[0]>0
                    tested+=1
        assert tested
        print('SIGNED',start,c,groups,'arcs',tested)
    assert [raw([1,1,1,0,0],c,19)[0] for c in (5,1)]==[1,0]
    print('CONTROL 11100 +5 and +1',1,0)

def conclusion(grid):
    # A two-descent certificate always includes the single descent.
    rows=grid+[(1,n,e) for t,n,e in grid if t==4]
    rec=g.records()
    assert len(rec)>97 and rec[96]==(K,T) and gcd(K,T)==1
    assert F*g.gap(*rec[92])>358*Q and 229*Q<F*g.l2
    assert g.l3>Q and g.alpha*1000<1585*D and 8**8>2*7**8
    for G in (228,229):
        for i,(b,j) in enumerate([(81,10),(81,6),(81,4),(81,1),(200,1)]):
            k,t=rec[93+i]
            lo=g.gap(k,t) if i<4 else g.gap(*rec[-1])
            price=2*(j-1)+R(2*(G//2-j+1),2**(b-70))
            assert 2*j<=G and F*lo>price*Q
            cap=g.capacity(rows,G,b,j)
            print('BAND',G,i+1,'first',k,'b',b,'marks',j,'price',price,
                  'capacity',cap,'slack',k-cap)
            if G==229 and i==3:
                assert K<cap<2*K
            else:
                assert cap<k
            if j==1:
                assert (1+R(G*Q,lo))*R(F,F-G)<2**(b+1)-1
    assert 1+229*2**(11+14*162)<2**(20+14*162)-1
    assert 600*(21+14*162)*1585**200<2**160*1000**200
    print('TAIL PASS and records',len(rec))
    h,p,_=lower(229,81,None,fixed=grid)
    for j,(t,n,e) in enumerate(grid[46:]):
        i=30+4*(j//2)+j%2
        assert t==(4 if j%2==0 else 1) and h[i-2]<=n*D
        if t==4:
            assert h[i-3]<=n*D
    print('CEIL H96 P95',-(-h[96]//D),-(-p[95]//D))
    low,cut=min(lower(229,70,None,fixed=grid)[2])
    assert low>K
    print('FILED all b>=70 all splits lower',low,'at',cut)
    two=g.capacity(rows,229,81,2)
    three=g.capacity(rows,229,84,3)
    assert max(two,three)<K
    assert K*(2+R(226,2048))*Q<F*g.l2 and 2*K*upper_gap(K,T)<g.l2
    assert R(2,2**75)+R(2,2**82)+R(224,2**85)<R(g.gap(K,T),Q)
    assert R(2,2**74)>R(upper_gap(K,T),Q)
    print('ONLY PAIR',K,T,'two',two,'three',three,'sufficient exponent',75)

if __name__=='__main__':
    if not __debug__ or (len(argv)!=3 and argv[1:] not in (['--cap'],['--arithmetic'])):
        raise SystemExit('Use --cap, --arithmetic or /path/to/early /path/to/large')
    obstruction()
    if argv[1:]!=['--cap']:
        controls()
        path=BASE.with_suffix('.cert')
        if argv[1:]==['--arithmetic']:
            print('ARITHMETIC ONLY, assuming the residue exclusions')
            small=[tuple(map(int,l.split()[1:4])) for l in path.read_bytes().splitlines()
                   if l.startswith(b'R ')]
            large=later(None)
        else:
            small=g.read(path,argv[1])
            large=later(argv[2])
        assert len(small)==46
        conclusion(small+large)

