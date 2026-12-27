"""Price obstruction for arbitrary additional rows of BOTH families at the next entry."""
from math import isqrt
from extensions import SMALL,TWO,load_grid
from limits import K,R,actual,anchor_min,anchors,limit,x

def check():
    if not __debug__:raise RuntimeError('Assertions required')
    base=load_grid('--both')
    earlier=base+TWO
    rows=earlier+SMALL
    print('Previous comparison at 254, j=188 q=200 b=9529',min(actual(200,9529,earlier)[0]))
    for kind,start in ((1,355917267),(4,18835001)):
        print('PREVIOUS TYPE',kind,'ANY NUMBER lower N',start,limit(200,9529,earlier,kind,start))
        print('PREVIOUS TYPE',kind,'SINGLE at any height',anchor_min(200,9529,earlier,kind))
    timed=[r for r in base if r!=(1,355917266,56946763)]
    assert len(timed)==len(base)-1
    for name,grid in [('first eight and first two',timed),('all but ninth',timed+TWO+SMALL)]:
        for m in (9,10,11,12):
            print('SUBSET',name,'M',m,'min slack j b record split',anchors(grid,m))
        print('SUBSET',name,'q=201 all splits',min(actual(201,9529,grid)[0]))
    bands=((1,0),(100000,13),(2600000,18),(5100000,19),(8600000,20),(13800000,21))
    for L,c in bands[1:]:
        m=L//10
        d=isqrt(m-1)
        harmonic=sum(R(1,i) for i in range(1,d+1))
        lower=R(49,100)*R(1585,1000)*(4*harmonic-3-R(4,d))*R(m-1,m)
        assert lower>c
        print('BAND',L,c,'coefficient >=',int(1000*lower),'/1000')
    print('j=188 q=201 b=9529 record 96 K',K)
    for budget in (10**9,5*10**9,10**10,5*10**10):
        def price(n):
            if n>24000000:return None
            c=max(c for L,c in bands if L<=n)
            return n+max(1,min(-(-n//4),-(-c*n*n//budget))-3)
        def bound(top):
            return actual(201,9529,rows,ideal=[(1,1,top)],price4=price)[0]
        lo=355917266
        hi=450000000
        minimum=min(bound(lo))
        assert minimum[0]>=K and min(bound(hi))[0]<K
        print('TYPE 4 budget per row',budget,'TYPE 1 through',lo,'minimum',*minimum)
        while lo+1<hi:
            mid=(lo+hi)//2
            if min(bound(mid))[0]>=K:lo=mid
            else:hi=mid
        peak=-(-(1585*hi+3415)//2000)
        assert min(bound(lo))[0]>=K>min(bound(hi))[0]
        assert peak>300000000
        print('REQUIRED N >=',hi,'m >=',peak,'below',min(bound(lo)),
              'at',min(bound(hi)),'earliest split with unlimited heights through checker',
              min(i for value,i in bound(450000000) if value<K))
    print('No mixed design passes with type 1 through 355917266 or new m <= 300000000',
          'and type 4 through 24000000 at <= 50000000000 entries per new row.')
    # Relax the N cutoff in the two-descent checker but respect the size of
    # its hash table. A table with 2^30 uint64_t cells would use 8 GiB.
    lo,hi=1,24000000
    while hi>lo+1:
        m=(lo+hi)//2
        if 10*(m+x.window_count(m))>7*2**29:hi=m
        else:lo=m
    assert 10*(lo+x.window_count(lo))<=7*2**29<10*(hi+x.window_count(hi))
    print('MAX m at 2^29 cells',lo,'first over',hi,'entries',hi+x.window_count(hi))
    for budget in (10**10,5*10**10,10**24):
        def bigger(n):
            c=max(c for L,c in bands if L<=n)
            e=max(1,min(-(-n//4),-(-c*n*n//budget))-3,-(-(1585*(n+2-lo)-1000)//415))
            return n+e if e<n and e<=lo-3 else None
        def trial(top):
            return actual(201,9529,rows,ideal=[(1,1,top)],price4=bigger)[0]
        a,b=355917266,450000000
        val=min(trial(a))
        print('NO TYPE 4 HEIGHT CUTOFF. budget',budget,'TYPE 1 through 355917266',val)
        if val[0]>=K and min(trial(b))[0]<K:
            while a+1<b:
                mid=(a+b)//2
                if min(trial(mid))[0]>=K:a=mid
                else:b=mid
            assert min(trial(a))[0]>=K>min(trial(b))[0]
            print('WITH HASH LIMIT required N >=',b,'m >=',-(-(1585*b+3415)//2000),
                  'below',min(trial(a)),'at',min(trial(b)),
                  'earliest split through 450000000',min(i for v,i in trial(450000000) if v<K))
        elif min(trial(b))[0]>=K:
            print('WITH HASH LIMIT even 450000000 fails',min(trial(b)))
    print('END cost')

if __name__=='__main__':check()
