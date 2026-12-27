"""Standalone arithmetic over the base certificates and added single-descent rows."""
from fractions import Fraction as R
from math import gcd
from bisect import bisect_left
from pathlib import Path
from sys import argv
from subprocess import run
import small_rows as g
import base_rows as x
from small_rows import D,Q,F
from base_rows import K,T
HERE=Path(__file__).resolve().parent
BASE=HERE/'base_rows'
SMALL=[tuple(map(int,l.split()[1:4])) for l in BASE.with_suffix('.cert').read_bytes().splitlines() if l.startswith(b'R ')]
LARGE=[tuple(map(int,l.split()[:3])) for l in BASE.with_suffix('.rows').read_bytes().splitlines()]
ROWS=SMALL+LARGE
assert len(ROWS)==80
REC=g.records()
def ceilings(grid,b,G):
    return x.lower(G+1,b,None,fixed=grid)[:2]

A=[0,D//2**32]
B=A.copy()
for i in range(2,301):
    B.append(A[-1]-(-max(0,D**2-g.delta*A[-1])//(2*D)))
    A.append(max(B[-1],D+g.up(B[i-1])))

def capacity(G,b,j,p,h,pks):
    length=G-2*j+2
    # The extra 97 split matters only in the long hypothetical continuation.
    splits=[p] if p<=130 else [97,p]
    sums={i:sum(h[i-2*t] for t in range(1,i//2+1)) for s in splits for i in (s,s+1)}
    def cut(i):
        z=(b+2*i)*D
        out=2*i+b+2**32+2+A[i]*z//D**2
        for s in splits:
            if i<=s: continue
            l=i-s
            def term(a,c,y):
                return (z+sums[a])*D**2+max(0,g.delta*c-D**2)*(y+2*l*D)
            amount=max(term(s,A[l],h[s]),term(s+1,B[l],pks[s-1]))
            out=min(out,2*l+b+2**32+2+amount//(g.delta*D**2))
        return out
    base=cut(2)
    slope=max([0]+[-((base-cut(i))//(i-2)) for i in range(3,length+1)])
    return j*base+(G-2*j)*slope

def comparison(G,grid,cut,detail=False):
    assert REC[96]==(K,T) and 2*(G//2)*Q<F*g.gap(*REC[92])
    bands=[(81,12),(81,8),(81,4),(81,1),(200,1)]
    hp={b:ceilings(grid,b,G) for b in (81,200)}
    caps=[]
    for i,(b,j) in enumerate(bands):
        k,t=REC[93+i]
        lo=g.gap(k,t) if i<4 else g.gap(*REC[-1])
        price=2*(j-1)+R(2*(G//2-j+1),2**(b-70))
        assert F*lo>Q*price and 2*j<=G
        c=capacity(G,b,j,cut,*hp[b])
        if detail:print('BAND',G,i+1,b,j,price,c,k-c)
        caps.append(c)
    return caps

def direct(grid,G,b=81,legacy=False):
    # base pair count with the option of using every new row. Units 10^-6.
    d=1000000
    a=1584963
    drop=d//4
    h=[b*d,b*d]
    for i in range(2,G-1):
        choices=[a*b-drop]
        for r in (1,2):
            k=i-3-r
            if k<0: continue
            n=-(-h[k]//d)
            w=min((s+e for t,s,e in grid if s>=n and (t==4 or r==1)),default=None)
            if w is None:
                choices.append(-(-a*h[i-2]//d)-drop)
            else:
                choices.append(h[k]+(a-d)*w-(r+1)*drop)
        one=-(-a*h[i-2]//d)-drop
        h.append(max(h[-1],min(one,max(choices))))
    target=2*K-T
    if legacy:
        assert h[96]<=6822000*d
        count=G//2-48
        cap=int(6822000*(48+sum(R(a,d)**j for j in range((G%2),count+(G%2)))))
    else:
        cap=sum(h[G-2*r]//d for r in range(1,G//2+1))
    return cap,cap-target

def ready(grid,G,cut,detail=False):
    cs=comparison(G,grid,cut,detail)
    return all(cs[i]<REC[93+i][0] for i in range(5))



def readparts(data):
    groups={}
    for line in data.splitlines():
        n,e,b,last,m,P,visits,score,a,u=map(int,line.split())
        assert 0<e<n<=450000000 and 1<=b<=last<=n
        assert m==n+e-last+3 and 2<=m<=450000000
        assert P==n-b+1+(585*(last-b)+999)//1000
        w=min(60,m-P+1)
        assert w>=2 and 2**(64-w)+(4*m if n<=180000000 else 0)<score<2**64
        assert visits==m+x.window_count(m)
        assert 2<=a<=m+1 and u>=1 and (u-1)*a<m
        groups.setdefault((n,e),[]).append((b,last))
    rows=[]
    for (n,e),intervals in sorted(groups.items()):
        pos=1+e*1000//1585
        for b,last in sorted(intervals):
            assert b==pos
            pos=last+1
        assert pos==n+1
        rows.append((1,n,e))
    return rows


def sharp(grid,G,b):
    # Apply (4) using the drop valid on actual cycles and every row and budget.
    h=[];p=[]
    for i in range(G-1):
        h.append(max(b*D,p[i-2]-g.delta) if i>=2 else b*D)
        c=[g.up(b*D)]
        for r in (1,2):
            j=i-r-1
            if j<0: continue
            opts=[s+e for t,s,e in grid if s*D>=h[j] and (t==4 or r==1)]
            y=g.up(p[j]-r*g.delta)
            if opts: y=min(y,h[j]+(g.alpha-D)*min(opts)-r*g.delta)
            c.append(y)
        if i>=4: c.append(g.up(p[i-4]-3*g.delta))
        p.append(max(p[-1] if p else 0,min(g.up(h[i]),max(c))))
    return sum(h[G-2*r]//D for r in range(1,G//2+1))

def control():
    x.controls()
    assert 2*5**4<6**4 and 1584963*D>10**6*g.alpha
    assert 1000*(g.alpha+D//2**65)<1585*D and 2**65*Q<F*g.l2
    assert direct(ROWS,224,legacy=True)==(73791702645670928242,-11553379246704295905)
    assert direct(ROWS,225,legacy=True)[1]>0
    assert gcd(K,T)==1 and REC[96]==(K,T) and REC[97][0]>=2*K
    for start,c in [(19,5),(23,5),(5,-1),(17,-1)]:
        v=start
        ex=[]
        while not ex or v!=start:
            assert len(ex)<20
            num=3*v+c
            a=(num&-num).bit_length()-1
            y=num>>a
            assert y*(1<<a)!=3*v+1
            ex.append(a)
            v=y
        assert ex.count(1)-(2*len(ex)-sum(ex))==sum(max(0,a-2) for a in ex)
    print('CONTROL legacy',direct(ROWS,224,legacy=True),direct(ROWS,225,legacy=True))

def stages(extra):
    print('REQUIRED rises',2*K-T)
    for i in range(1,len(extra)+1):
        grid=ROWS+extra[:i]
        G=228+i
        p=97+3*i
        c=comparison(G,grid,p)
        assert all(v<REC[93+j][0] for j,v in enumerate(c))
        c1=comparison(G+1,grid,p)
        assert K<c1[3]<2*K
        # The fourth band contains at most one surviving pair.
        h,z=ceilings(grid,81,G+1)
        two=capacity(G+1,81,2,p,h,z)
        assert two<K
        price=2+R(2*((G+1)//2-1),2**11)
        assert price*K*Q<F*g.l2 and K*x.upper_gap(K,T)*2<g.l2
        assert F*g.gap(K,T)*2048>2*((G+1)//2)*Q
        assert F*x.upper_gap(K,T)*1024<2*((G+1)//2)*Q
        cap,excess=direct(grid,G+1)
        best=sharp(grid,G+1,70)
        assert cap>=best>=2*K-T
        print('FLOOR',G+1,'split',p,'N E',*grid[-1][1:],'slack',K-c[3],
              'next K cap',c1[3],'two',two,'direct',cap,'sharp70',best)
    assert G<260 and 2*(G//2)*Q<F*g.gap(*REC[92]) and G*Q<F*g.l2
    assert 1+G*2**(11+14*162)<2**(20+14*162)-1
    assert 600*(21+14*162)*1585**200<2**160*1000**200
    print('BANDS budget b marks price cap slack')
    comparison(G,grid,p,True)
    print('At the next budget')
    comparison(G+1,grid,p,True)


def retained(grid,G,b,extra=(),ideal=()):
    # base lower, with free additional rows for lookups l<=n<=h.
    opt={r:sorted((s,s+e) for t,s,e in [*grid,*extra] if t==4 or r==1) for r in (1,2)}
    for L in opt.values():
        for i in range(len(L)-1,0,-1):
            if L[i-1][1]>L[i][1]:L[i-1]=(L[i-1][0],L[i][1])
    h=[];p=[];ss=[0,0];v=[(A[G]*b//D,0)]
    for i in range(G):
        h.append(max(b*D,p[i-2]-D//8) if i>=2 else b*D)
        c=[g.up(b*D)]
        for r in (1,2):
            j=i-r-1
            if j<0: continue
            n=-(-h[j]//D)
            L=opt[r]
            pos=bisect_left(L,(n,))
            opts=[L[pos][1]] if pos<len(L) else []
            for t,l,u in ideal:
                if max(n,l)<=u and (t==4 or r==1):
                    a=max(n,l)
                    opts.append(max([a+1]+[w for n0,w,*_ in x.OBS if n0<=a]))
            y=g.up(p[j]-r*D//8)
            if opts: y=min(y,h[j]+(g.alpha-D)*min(opts)-r*D//8)
            c.append(y)
        if i>=4: c.append(g.up(p[i-4]-3*D//8))
        p.append(max(p[-1] if p else 0,min(g.up(h[i]),max(c))))
        ss.append(h[i]+ss[i])
        if i:
            def part(t,x,h0):
                return ss[t]*D**2+max(0,g.delta*x-D**2)*h0
            v.append((max(part(i,A[G-i],h[i]),part(i+1,B[G-i],p[i-1]))//(g.delta*D**2),i))
    return v
def single(grid,G,b,kind=1,minimum=1,maximum=10**14,):
    # A row, of either type for kind=4, with N in a range [l,u].
    # Grant its best possible W at the widest possible coverage.
    def go(l,u):
        w=l+1
        m,p=min(retained(grid,G,b,extra=[(kind,u,w-u)]))
        if m>=K:return
        if l==u:return l,w-l,m,p
        a=(l+u)//2
        return go(l,a) or go(a+1,u)
    return go(minimum,maximum)
def ideal_min(grid,G,b,t,lo,more=()):
    y=lo-1;z=-(-ceilings(grid,b,G)[0][G]//D)
    def allowed(u):
        return retained(grid,G,b,ideal=[(t,lo,u),*more])
    allfree=allowed(z)
    if min(allfree)[0]>=K:return None,min(allfree)
    first=min(i for v,i in allfree if v<K)
    while y+1<z:
        mid=(y+z)//2
        if min(allowed(mid))[0]>=K:y=mid
        else:z=mid
    return z,first,min(allowed(y))


def proposed(n,e):
    step=1+(e-64)*1000//1585
    start=1+e*1000//1585
    sizes=[n+e-min(a+step-1,n)+3 for a in range(start,n+1,step)]
    return len(sizes),max(sizes),sum(m+x.window_count(m) for m in sizes)

def beyond(grid,G,target):
    assert G<=target<=295
    assert min(retained(grid,G,70))[0]>K
    assert retained(grid,G,70)==x.lower(G,70,None,fixed=grid)[2]
    print('LOWER split all b>=70',G,min(retained(grid,G,70)))
    print('LOWER split all b>=81',G,min(retained(grid,G,81)))
    N=grid[-1][1]
    h,p=ceilings(grid,81,G+1)
    U=-(-h[G+1]//D)
    ans=single(grid,G,81,4,1,U)
    assert ans and ans[0]>N
    print('SINGLE ADDITION either type, least N in relaxation',ans,'domain ends',U)
    assert single(grid,G+1,81,4,1,U) is None
    print('SINGLE ADDITION either type cannot exclude',G+1)
    # The candidate is a conditional calculation. No row above N is certified here.
    cut=100+3*(G-229)
    n=-(-p[cut-5]//D)
    assert n>=ans[0]
    e=-(-155*n//1000)
    hypothetical=grid+[(1,n,e)]
    assert ready(hypothetical,G,cut)
    strict=min(i for v,i in retained(hypothetical,G,81) if v<K)
    assert strict==cut
    print('CONDITIONAL one row, N E split',n,e,cut,'K slack',K-comparison(G,hypothetical,cut)[3],
          'blocks max-m visits',*proposed(n,e))
    print('IDEAL minima are max N, first prefix with arbitrary N, best retained below max N')
    print('IDEAL extensions of type 1',ideal_min(grid,G,81,1,N+1))
    print('IDEAL extensions of either type',ideal_min(grid,G,81,4,4169343))
    print('IDEAL redesign either type',ideal_min(grid,G,81,4,1))
    print('DIRECT columns G legacy all-rows actual81 actual70 lower70 prefix')
    for j in range(G,target+1):
        cap=direct(grid,j,legacy=True)[0]
        real=sharp(grid,j,81)
        gift=sharp(grid,j,70)
        plain=direct(grid,j)[0]
        lower,at=min(retained(grid,j,70))
        assert min(cap,plain,real,gift)>2*K-T and lower>K
        assert F*g.gap(K,T)*2048>2*(j//2)*Q
        print('DIRECT',j,cap,plain,real,gift,lower,at)
    if target>G:
        print('IDEAL type 1 extensions at',target,ideal_min(grid,target,81,1,N+1))
        print('IDEAL both extensions at',target,ideal_min(grid,target,81,4,4169343))
        print('IDEAL both redesign at',target,ideal_min(grid,target,81,4,1))
        opt=grid[:]
        for j in range(G,target+1):
            c=cut+3*(j-G)
            n=-(-ceilings(opt,81,j)[1][c-5]//D)
            e=-(-12*n//100)
            opt.append((1,n,e))
            assert ready(opt,j,c)
            print('CONDITIONAL chain G N E split',j,n,e,c,'K slack',K-comparison(j,opt,c)[3])


def challenge(exe):
    # A real hit, the same small weak row as for the base rows.
    bad=run([exe],input=b'80 4 3 3\n',capture_output=True)
    assert bad.returncode==1 and b'check failed' in bad.stderr and bad.stdout
    n,e,b,last,m,P,_,s,a,u=map(int,bad.stdout.split())
    assert (n,e,b,last,m,P)==(80,4,3,3,84,78) and s<=2**(63+P-m)+4*m
    # Compare both modes against direct residues, with no pruning or word rounding.
    for n,e,b,last in [(1253,251,159,200),(180000001,1000,179999651,180000001)]:
        data=f'{n} {e} {b} {last}\n'.encode()
        out=run([exe],input=data,capture_output=True,check=True).stdout
        assert run([exe,'--full'],input=data,capture_output=True,check=True).stdout==out
        _,_,_,_,m,P,total,score,ba,bu=map(int,out.split())
        assert (n+e-last+3,n-b+1+(585*(last-b)+999)//1000)==(m,P)
        M=1<<m
        count=0
        for a in range(2,m+2):
            c=((1-2**(a-1))*pow(3,-b-1,M))%M
            v=0
            for d in range((m-1)//a+1):
                count+=1
                v=(v+(c<<(a*d)))%M
                assert v>2**(P-1)
                if (a,d+1)==(ba,bu):
                    z=v<<64
                    if n<=180000000: z+=M*(2*m-score)
                    else: z=min(z,(M<<64)-z)-M*(score+2*bu)
                    assert abs(z)<2*bu*M
                c=(c+M*((-c*pow(M,-1,3))%3))//3
        assert count==total
        print('CONTROL exact residues',n,m,count,score,ba,bu)

def replay(exe,workers,lines):
    from concurrent.futures import ThreadPoolExecutor
    assert workers>=1
    def one(line):
        data=b' '.join(line.split()[:4])+b'\n'
        part=run([exe],input=data,check=True,capture_output=True)
        assert part.stdout==line+b'\n'
        print('REPLAY',data.decode().strip(),flush=True)
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(one,sorted(lines,key=lambda l:-int(l.split()[4]))))

def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parts=(HERE/'single_rows.parts').read_bytes()
    lines=parts.splitlines()
    extra=readparts(parts)
    assert extra and len(lines)==9*len(extra)
    if len(argv)==3 and argv[1]=='--control':
        challenge(argv[2])
        return
    if len(argv)==4 and argv[1]=='--replay':
        challenge(argv[2])
        replay(argv[2],int(argv[3]),lines)
        return
    assert 2<=len(argv)<=3 and argv[1]=='--arithmetic'
    target=int(argv[2]) if len(argv)==3 else 229+len(extra)
    print('ASSUME',len(ROWS),'base rows and',len(extra),'extra rows')
    print('BLOCKS',len(lines),'visits',sum(int(l.split()[6]) for l in lines))
    for _,n,e in extra:
        tests=[list(map(int,l.split())) for l in lines if int(l.split()[0])==n]
        print('TYPE 1',n,e,'max m',max(t[4] for t in tests),'words',sum(t[6] for t in tests),
              'min score',min(t[7] for t in tests))
    control()
    stages(extra)
    beyond(ROWS+extra,229+len(extra),target)

if __name__=='__main__':
    main()

