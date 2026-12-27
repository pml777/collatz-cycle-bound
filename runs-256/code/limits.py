"""Independent arithmetic for the single-halving test and ordered cuts entry heights.
No ordered cut result is assumed here. The entry points and record offsets are explicit.
"""
from pathlib import Path
from subprocess import run
from sys import argv
from single_rows import A,B,D,F,HERE,K,Q,R,REC,ROWS,T,comparison,direct,g,readparts,retained,sharp,x

if not __debug__:
    raise RuntimeError("Enable assertions")

def mixed(data,checker=None,*,lifted=False):
    rows={}
    words=[0,0]
    for line in data.splitlines():
        tag,*fields=line.split()
        assert tag==b'PASS'
        t,n,e,width,f,l,blocks,right,left,m=map(int,fields)
        assert t==4 and 0<e<n<=(28000000 if lifted else 24000000) and 0<width<=n
        k=(n,e)
        first=1+1000*e//1585
        assert blocks==(n-first)//width+1 and 1<=f==l<=blocks
        b=first+(f-1)*width
        last=min(n,b+width-1)
        assert b==rows.get(k,first) and b<=last<=n
        assert m==n+e-last+3 and 2<=m<=(22025908 if lifted else 24000000)
        assert m>=n-b+2+(585*(last-b)+999)//1000
        assert m*(8*3**23*2**128+8*64*2**64)<2**192
        assert left==x.window_count(m) and right==left+m
        if checker:
            given=b' '.join(fields[:6])+b'\n'
            out=run([checker],input=given,capture_output=True,check=True)
            assert out.stdout==line+b'\n'
            print('REPLAY',given.decode().strip(),flush=True)
        words[0]+=right
        words[1]+=left
        rows[k]=last+1
    for (n,e),i in rows.items():
        assert i==n+1
    if checker:
        bad=run([checker],input=b'4 80 4 1 1 1\n',capture_output=True)
        assert bad.returncode==1 and b'HIT 4 80 4 3 3' in bad.stderr
    print('TYPE 4, blocks right left',len(data.splitlines()),*words)
    return [(4,n,e) for n,e in rows]

def actual(G,b,grid,extra=(),ideal=(),restrict=False,price4=None,price1=None):
    # One-arc comparison for ordered cuts, for any split 1..G-1.
    h=[];p=[];ss=[0,0];v=[]
    rows=[*grid,*extra]
    for i in range(G):
        h.append(max(b*D,p[i-2]-g.delta) if i>=2 else b*D)
        c=[g.up(b*D)]
        for r in (1,2):
            j=i-r-1
            if j<0: continue
            n=-(-h[j]//D)
            opts=[s+e for t,s,e in rows if s>=n and (t==4 or r==1)]
            opts.extend(max(n,l)+1 for t,l,u in ideal if max(n,l)<=u and (t==4 or r==1))
            if price4 is not None:
                w=price4(n)
                if w is not None: opts.append(w)
            if price1 is not None and r==1:
                w=price1(n)
                if w is not None: opts.append(w)
            y=g.up(p[j]-r*g.delta)
            if opts: y=min(y,h[j]+(g.alpha-D)*min(opts)-r*g.delta)
            c.append(y)
        if i>=4 and not restrict: c.append(g.up(p[i-4]-3*g.delta))
        p.append(max(p[-1] if p else 0,min(g.up(h[i]),max(c))))
        ss.append(h[i]+ss[i])
        if i:
            j=G-i
            prefix=(b*D+ss[i+1])//g.delta
            suffix=max(A[j]*h[i],B[j]*p[i-1])//D**2
            v.append((prefix+suffix+2*j+b+2**32+2,i))
    return v,h,p

def anchor_min(G,b,grid,kind=4):
    def go(l,u):
        vals=actual(G,b,grid,extra=[(kind,u,l+1-u)])[0]
        if min(vals)[0]>=K:return
        if l==u:return l,min(i for v,i in vals if v<K),min(vals)
        a=(l+u)//2
        return go(l,a) or go(a+1,u)
    return go(1,-(-actual(G,b,grid)[1][-1]//D))

def limit(G,b,grid,kind,lo,restrict=False,more=()):
    def vals(z):
        return actual(G,b,grid,ideal=[(kind,lo,z),*more],restrict=restrict)[0]
    y=lo-1
    z=-(-actual(G,b,grid)[1][-1]//D)
    if min(vals(z))[0]>=K:return None,min(vals(z))
    first=min(i for v,i in vals(z) if v<K)
    while y+1<z:
        mid=(y+z)//2
        if min(vals(mid))[0]>=K:y=mid
        else:z=mid
    return z,first,min(vals(y))

def cap_ratio(grid,q,b,n,top,kind=4):
    # Height at least n, at most top. Grant a single row of weight W at every height up to top.
    def trial(W):
        return min(actual(q,b,grid,extra=[(kind,top,W-top)])[0])
    l=n;u=n*3
    if trial(u)[0]<K:return None
    while l+1<u:
        m=(l+u)//2
        if trial(m)[0]<K:l=m
        else:u=m
    return l-n,trial(l),trial(u)

def fourprice(n,e):
    step=1+(e-64)*1000//1585
    start=1+e*1000//1585
    sizes=[n+e-min(a+step-1,n)+3 for a in range(start,n+1,step)]
    largest=max(sizes)
    lefts=[x.window_count(m) for m in sizes]
    cells=1
    while 7*cells < 10*(largest+max(lefts)):cells*=2
    return (len(sizes),largest,sum(sizes)+2*sum(lefts),cells*8,sum(m*m for m in sizes))

def scale(grid,M):
    q,b=M+189,9529
    # Extra weight 290388 is already too costly even if the coverage is enlarged.
    n=20235046
    assert min(actual(q,b,grid,extra=[(4,n,290387)])[0])[0]<K
    assert min(actual(q,b,grid,extra=[(4,24000000,n+290388-24000000)])[0])[0]>=K
    print('ALONE 4 N <= 24000000 allowed E at best',cap_ratio(grid,q,b,n,24000000))
    print('PRICE 4 columns N E blocks max-m both-lists peak-table-bytes sum-m2')
    for s,e in [(6821200,1070000),(11440000,3600000),(n,290387),(11440000,1200000),(18835000,3900000)]:
        print('PRICE 4',s,e,*fourprice(s,e))
    again=grid+[(4,11440000,1200000),(4,18835000,3900000)]
    print('CONDITIONAL 4 two changes',anchors(again,M+1))
    assert anchors(again,M+1)[0]>10**17

ANCHORS={187:9529,188:9529,191:5990,192:5990,195:3758,196:3758,
         199:2351,200:2351,204:1469}

def anchors(grid,M):
    out=[]
    for j,b in ANCHORS.items():
        for i,s in [(96,0),(95,5),(94,10)]:
            v=actual(j+M-s,b,grid)[0]
            c,p=min(v[:144])
            out.append((REC[i][0]-c,j,b,i,p))
    return min(out)

def pair(grid,C):
    need=2*K-T
    assert 2*(C//2)*Q<F*g.gap(K,T)*2048 and F*x.upper_gap(K,T)*1024<2*(C//2)*Q
    n1=max(n for t,n,e in grid if t==1)
    n2=max(n for t,n,e in grid if t==4)
    assert n1>=n2
    ideal=[(1,1,n1),(4,1,n2)]
    def total(h):return sum(h[C-2*r]//D for r in range(1,C//2+1))
    v,h,_=actual(C,70,grid,ideal=ideal,restrict=True)
    lo=min(retained(grid,C,70))
    exact=sharp(grid,C,81)
    assert total(actual(C,81,grid)[1])==exact
    bound=total(h)
    assert exact>=sharp(grid,C,70)>=bound>need
    assert direct(grid,C)[0]>need and direct(grid,C,legacy=True)[0]>need
    assert lo[0]>K and min(v)[0]>K
    print('PAIR',C,'need',need,'original',direct(grid,C,legacy=True)[0],
          'all rows',direct(grid,C)[0],'actual81',exact,'actual70',sharp(grid,C,70),
          'ideal70',bound,'excess',bound-need)
    print('SPLITS',C,'filed70',lo,'actual ideal70',min(v),'all rows through 450M',
          min(actual(C,70,grid,ideal=[(4,1,450000000)],restrict=True)[0]))
    print('LIMIT actual from 70',limit(C,70,grid,4,1,True))
    print('LIMIT actual from 81',limit(C,81,grid,4,1,True))

def evaluate(extra,twos):
    allrows=ROWS+extra+twos
    N=extra[-1][1]
    M=len(extra)
    print('TYPE 4 inputs',twos)
    for k in range(4):
        test=anchors(allrows,M+k)
        print('ANCHORS',M+k,'min slack j b record split',*test)
        if test[0]<=10**16+10**9: break
    assert k>=1
    M+=k-1
    C=243+M
    for target in [C-1,C]:
        pair(allrows,target)
    G,b=188+M+1,9529
    print('NEXT anchor',G,b,'all splits',min(actual(G,b,allrows)[0]))
    print('NEXT arbitrary extensions type 1',limit(G,b,allrows,1,N+1))
    print('NEXT arbitrary extensions either type',
          limit(G,b,allrows,4,max(n for t,n,e in allrows if t==4)+1))
    print('NEXT single type 1',anchor_min(G,b,allrows,1))
    print('NEXT single either type',anchor_min(G,b,allrows))
    # Price the next single-descent row, which has not been verified.
    n,e={8:(355917266,55167177),9:(564976794,87571404)}[len(extra)]
    print('NEXT conditional',n,e,anchors(allrows+[(1,n,e)],M+1))
    if M==len(extra)+1:scale(allrows,M)

def main():
    data=(HERE/'double_rows.parts').read_bytes()
    if argv[1:2] in (['--extended'],['--replay-extended']):
        data+=(HERE/'extra_double.parts').read_bytes()
    if len(argv)==3 and argv[1] in ('--replay','--replay-extended'):
        mixed(data,argv[2])
        return
    assert argv[1:] in (['--arithmetic'],['--extended'])
    extra=readparts((HERE/'single_rows.parts').read_bytes())
    twos=mixed(data)
    evaluate(extra,twos)

if __name__=='__main__':main()

