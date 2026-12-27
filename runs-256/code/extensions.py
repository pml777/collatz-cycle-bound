"""Additional single and double descent rows. Run with assertions."""
from sys import argv
from limits import (HERE,K,ROWS,actual,anchor_min,anchors,
                            limit,mixed,pair,readparts)
from single_rows import proposed,replay
from price import box_test
if not __debug__:
    raise RuntimeError('Assertions required')
TWO=[(4,11440000,1200000),(4,18835000,3900000)]
SMALL=[(1,n,e) for n,e in (
    (388652,6524),(619814,11691),(620377,11704),(989220,20971),
    (992102,21048),(1580143,37659),(1590155,37958),(2526496,67709),
    (2556341,68711),(4004400,120412),(6417260,217113),(10298118,392144),
    (16551520,709652),(26648657,1287041))]
def smaller():
    data=(HERE/'extra_single.parts').read_bytes()
    rows=readparts(data)
    assert rows==SMALL
    print('SMALL receipt blocks visits',len(data.splitlines()),sum(int(s.split()[6]) for s in data.splitlines()))
    return data.splitlines()

def load_grid(mode):
    raw=(HERE/'single_rows.parts').read_bytes()
    old=(HERE/'double_rows.parts').read_bytes()
    assert raw==(HERE/'ordered_cuts.rows').read_bytes()
    assert old==(HERE/'ordered_cuts.mix').read_bytes()
    start=ROWS+readparts(raw)+mixed(old)
    if mode=='--proposal':
        print('CONDITIONAL ONLY, assume both proposed type 4 and 14 type 1 rows')
        return start
    if mode in ('--two','--both'):
        data=(HERE/'extra_double.parts').read_bytes()
        assert mixed(data)==TWO
    if mode in ('--small','--both'):
        smaller()
    return start

def bands(r,J,h):
    """Same charges as ordered cuts. Offset high records too, so no high-band
    inference relies on a particular prefix split at the old budget."""
    C=J+r.M
    assert J in (242,243) and C<=r.G and r.records[96]==(r.K,r.T)
    assert 1000*(r.alpha+r.D//2**65)<1585*r.D and 2**65*r.Q<r.F*r.g.l2
    assert r.g.gap(*r.records[92])*r.F>r.G*r.Q and r.G*r.Q<r.F*r.g.l2
    assert r.g.l3>r.Q and r.G//2<=200
    assert 1+r.G*2**(11+14*162)<2**(20+14*162)-1
    assert 600*(21+14*162)*1585**200<2**160*1000**200
    assert 10000*(2*1000**2+1585*1000+1585**2)<200000*415*1000
    assert 200000*r.G+3000<10**9 and 10**16+10**9<5*10**16
    n=C//2
    print('BUDGET',C,'normalized',J)
    for i,b,j in ((93,81,25),(94,81,12),(97,81,1),(98,82,1),(99,83,1),
                  (100,89,1),(101,200,1)):
        k,t=r.records[i]
        lo=r.F*r.g.gap(*(r.records[-1] if i==101 else (k,t)))
        price=2*(j-1)+r.R(2*(n-j+1),2**(b-70))
        assert price*r.Q<lo
        short=(j-1)*r.cap(n,b)[0]
        assert short<10**16
        if i==93:
            c,p=r.cap(C-2*j+2,b)
            assert c+short<k
            print('RECORD',i,'price',price,'split',p,'slack',k-c-short)
        else:
            shift=10 if i==94 else (-19 if i==101 else -10)
            entry=224 if i==101 else 233
            assert J+shift-2*j+2<=entry and b<=h[entry]
            print('RECORD',i,'price',price,'shift',shift,'entry',entry,h[entry],'short',short)
    for b in (74,77,93):
        size=(n-1)*r.cap(n,b)[0]
        assert size<10**16
        print('SHORT',b,size)
    for i,s in ((95,5),(96,0)):
        lo=r.F*r.g.gap(*r.records[i])
        m=(J+s-234)//2+1
        assert h[233]>=93 and J+s-2*m<=233 and m>=3
        high=r.R(2*(n-m),2**23)
        price=(6+r.R(2*(m-3),2**4) if i==95 else r.R(2,2**4)+r.R(2*(m-1),2**7))+high
        assert price*r.Q<lo
        print('RECORD',i,'max93',m,'price',price,'gap*F >',lo*10**12//r.Q,'e-12')

def recalc(base,add,m,*,reserve=10**17):
    import ordered_cuts as cut_table
    grid=base+add
    print('ADDED',add)
    init=cut_table.grid[:]
    old=cut_table.M
    assert init==base and old==10
    try:
        cut_table.grid.extend(add)
        cut_table.M=m
        cut_table.heights.cache_clear()
        cut_table.cap.cache_clear()
        print('MINIMUM slack j b record split',anchors(grid,m))
        assert anchors(grid,m)[0]>reserve>=5*10**16
        shifts=[(96,0),(95,5),(94,10),(97,-10),(98,-10),(99,-10),(100,-10),(101,-19)]
        h=cut_table.cuts(shifts,True)
        bands(cut_table,242,h)
        cut_table.specs()
        cut_table.prefix(h)
        print('NEXT BUDGET, comparison and direct tests')
        bands(cut_table,243,h)
        cut_table.obstruction(m+243)
        pair(grid,m+243)
    finally:
        cut_table.grid[:]=init
        cut_table.M=old
        cut_table.heights.cache_clear()
        cut_table.cap.cache_clear()

def need(grid,m):
    q,b=m+189,9529
    print('NEXT record 96 entry j=188 q',q,'b',b,'minimum',min(actual(q,b,grid)[0]))
    for kind,lo in ((1,1),(1,355917267),(4,1),(4,18835001)):
        print('TYPE',kind,'ANY NUMBER lower N',lo,limit(q,b,grid,kind,lo))
    for kind in (1,4):
        print('TYPE',kind,'SINGLE at any height',anchor_min(q,b,grid,kind))
    for top in (355917266,450000000):
        print('ALL TYPE 1 through',top,min(actual(q,b,grid,ideal=[(1,1,top)])[0]))
        print('ANY TYPE 4 in addition need N',limit(q,b,grid,4,1,more=[(1,1,top)]))
    print('TWO TYPES TO CHECKER LIMITS',min(actual(q,b,grid,ideal=[(1,1,450000000),(4,1,24000000)])[0]))
    print('ANY TYPE 1 with TYPE 4 through 24M need N',limit(q,b,grid,1,1,more=[(4,1,24000000)]))
    n,e=564976794,87571404
    print('TYPE 1 CONDITIONAL',n,e,'price',*proposed(n,e),'anchors',anchors(grid+[(1,n,e)],m+1))
    # For one height, an undeclared upper precision is not a verified row.
    for n in (564753166,564976794):
        lo,hi=0,n
        while hi>lo+1:
            mid=(lo+hi)//2
            if min(actual(q,b,grid+[(1,n,mid)])[0])[0]+10**17<K:lo=mid
            else:hi=mid
        if lo>64:
            print('TYPE 1 OPTION',n,lo,'price',*proposed(n,lo),'anchors',anchors(grid+[(1,n,lo)],m+1))

def main():
    if len(argv)==3 and argv[1]=='--replay':
        replay(argv[2],1,smaller())
        return
    assert len(argv)==2 and argv[1] in ('--two','--small','--both','--proposal')
    mode=argv[1]
    base=load_grid(mode)
    print('MODE',mode)
    if mode in ('--two','--both'):
        print('TWO VERIFIED ROW RECEIPTS')
        recalc(base,TWO,11)
    if mode in ('--proposal','--both','--two'):
        if mode!='--both':
            print('CONDITIONAL ONLY, assume the 14 new type 1 rows in the following comparisons')
        for extra in (SMALL,TWO,SMALL+TWO[:1],SMALL+TWO[1:],TWO+SMALL):
            print('SUBSET',len(extra),extra[:1],extra[-1:],'M 11 and 12',anchors(base+extra,11),anchors(base+extra,12))
        sizes=[proposed(n,e) for _,n,e in SMALL]
        print('SUBDIVISION',len(SMALL),'rows',sum(v[0] for v in sizes),'blocks',
              max(v[1] for v in sizes),'max m',sum(v[2] for v in sizes),'visits')
        fail,calls=box_test(base+TWO,200,9529,3,450000000,kind=1)
        assert not fail
        print('Up to three type 1 additions through 450M fail',calls,'boxes')
        recalc(base,TWO+SMALL,12)
        need(base+TWO+SMALL,12)
    else:
        print('SMALL ALONE',anchors(base+SMALL,11))
        if anchors(base+SMALL,11)[0]>10**17:
            recalc(base,SMALL,11)
    print('END',mode)
if __name__=='__main__':main()
