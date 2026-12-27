"""Costs of further two-descent rows. Assumes the supplied bounds."""
from limits import A,B,D,HERE,K,R,ROWS,actual,anchors,cap_ratio,fourprice,g,mixed,readparts

def box_test(grid,q,b,count,top,excess=lambda n:1,maxcalls=3000,kind=4):
    # Sort added heights. Optimistically give every box its widest coverage
    # and its smallest possible weight, then split on requested heights.
    calls=0
    def box(lo,hi):
        nonlocal calls
        lo=list(lo);hi=list(hi)
        for k in range(1,count):lo[k]=max(lo[k],lo[k-1])
        for k in range(count-2,-1,-1):hi[k]=min(hi[k],hi[k+1])
        if any(s>u for s,u in zip(lo,hi)):return
        calls+=1
        if calls>maxcalls:raise ValueError(calls)
        extra=[(kind,u,s+excess(s)-u) for s,u in zip(lo,hi)]
        vals,h,p=actual(q,b,grid,extra=extra)
        if min(vals)[0]>=K:return
        hh=[-(-k//D) for k in h]
        for k in sorted(range(count),key=lambda j:lo[j]-hi[j]):
            cand=[m for m in hh if lo[k]<m<=hi[k]]
            if not cand:continue
            cut=min(cand,key=lambda j:abs(j-(lo[k]+hi[k])//2))
            u,l=hi[:],lo[:]
            u[k]=cut-1
            l[k]=cut
            return box(lo,u) or box(l,hi)
        test=[(kind,s,excess(s)) for s in lo]
        assert min(actual(q,b,grid,extra=test)[0])==min(vals)
        return lo,min(vals)
    return box([1]*count,[top]*count),calls

def cheap(grid,q,b,edges,weights,rate=25):
    def options(n):
        best=None
        for L,U,r in zip(edges,edges[1:],weights):
            a=max(n,L)
            if a>=U: continue
            e=max(1,-(-a*rate//100)-3)
            if r: e=min(e,max(1,-(-a*a//r)-3))
            if best is None or a+e<best:best=a+e
        return best
    from bisect import bisect_left
    tables={r:sorted((s,s+e) for t,s,e in grid if t==4 or r==1) for r in (1,2)}
    for t in tables.values():
        for k in range(len(t)-1,0,-1):t[k-1]=(t[k-1][0],min(t[k-1][1],t[k][1]))
    h=[];p=[];ss=[0,0]
    for i in range(q):
        h.append(max(b*D,p[i-2]-g.delta) if i>=2 else b*D)
        c=[g.up(b*D)]
        for r in (1,2):
            j=i-r-1
            if j<0: continue
            n=-(-h[j]//D)
            t=tables[r]
            pos=bisect_left(t,(n,))
            opts=[t[pos][1]] if pos<len(t) else []
            a=options(n)
            if a: opts.append(a)
            y=g.up(p[j]-r*g.delta)
            if opts: y=min(y,h[j]+(g.alpha-D)*min(opts)-r*g.delta)
            c.append(y)
        if i>=4: c.append(g.up(p[i-4]-3*g.delta))
        p.append(max(p[-1] if p else 0,min(g.up(h[i]),max(c))))
        ss.append(h[i]+ss[i])
        if i:
            j=q-i
            prefix=(b*D+ss[i+1])//g.delta
            suffix=max(A[j]*h[i],B[j]*p[i-1])//D**2
            val=prefix+suffix+2*j+b+2**32+2
            if val<K:return True
    return False

def expense(grid,q,b,edges,coeffs,millions):
    calls=0
    def ok(x,y):
        nonlocal calls
        if sum(x)>millions:return
        y=[min(yi,millions-sum(x)+xi) for xi,yi in zip(x,y)]
        calls+=1
        args=[10**20]+[-(-(a+1)*10**6//c) for a,c in zip(y,coeffs)]
        if not cheap(grid,q,b,edges,args):return
        width,k=max((v-u,i) for i,(u,v) in enumerate(zip(x,y)))
        if width<=25:return x,y
        m=(x[k]+y[k])//2
        l,r=x[:],y[:]
        r[k]=m;l[k]=m+1
        return ok(x,r) or ok(l,y)
    return ok([0]*len(coeffs),[millions]*len(coeffs)),calls

def budget_check(grid,q,b,total):
    from math import isqrt
    edges=[1,100000,2600000,5100000,8600000,13800000,24000001]
    coeffs=[13,18,19,20,21]
    for s,c in zip(edges[1:],coeffs):
        m=s//10
        d=isqrt(m-1)
        harmonic=sum(R(1,i) for i in range(1,d+1))
        lower=R(49,100)*R(1585,1000)*(4*harmonic-3-R(4,d))*R(m-1,m)
        assert lower>c
        print('BAND',s,c,'coefficient at least',int(1000*lower),'/1000')
    result,calls=expense(grid,q,b,edges,coeffs,total)
    print('TYPE 4 price cap in millions',total,'boxes',calls,'unresolved',result,flush=True)
    return result is None

def pricing(grid,q=200,b=9529):
    print('record 96, anchor 188, q',q,'b',b)
    fail,calls=box_test(grid,q,b,2,29846643)
    assert fail is None
    print('TWO through 29846643 all fail in',calls,'boxes')
    yes,calls=box_test(grid,q,b,2,29846644)
    assert yes
    print('TWO at next height, E=1 only a relaxation',yes)
    n=32130258
    a,low,high=cap_ratio(grid,q,b,n,35000000)
    assert a==423502 and low[0]<K<=high[0]
    print('SINGLE N <= 35000000 max E',a,low,high)
    print('SINGLE price blocks max-m both-lists peak-table-bytes sum-m2',fourprice(n,a))
    opts=[(4,18831186,1600000),(4,30782663,4000000)]
    extra=grid+opts
    slack=anchors(extra,12)
    assert slack[0]>10**17
    print('CONDITIONAL two rows, minimum over 27',slack)
    for _,s,e in opts:
        print(s,e,'blocks max-m both-lists peak-table-bytes sum-m2',fourprice(s,e))
    assert budget_check(grid,q,b,10000)

if __name__=='__main__':
    from sys import argv
    if not __debug__: raise RuntimeError('Assertions required')
    ex=readparts((HERE/'single_rows.parts').read_bytes())
    data=(HERE/'double_rows.parts').read_bytes()
    if argv[1:]==['--proposal']:
        print('CONDITIONAL on two proposed type 4 rows')
        more=mixed(data)+[(4,11440000,1200000),(4,18835000,3900000)]
    else:
        assert argv[1:]==['--extended']
        more=mixed(data+(HERE/'extra_double.parts').read_bytes())
    assert len(ex)==9 and (4,18835000,3900000) in more and (4,11440000,1200000) in more
    pricing(ROWS+ex+more)

