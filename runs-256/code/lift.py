"""Separate height and block precision. Use --receipts for the proof inputs."""
from sys import argv
from subprocess import run
from extensions import TWO, SMALL, load_grid, recalc
from limits import HERE, K, actual, mixed, readparts, anchor_min, limit, anchors, x
from single_rows import proposed, replay, challenge
if not __debug__:
    raise RuntimeError('Assertions required')
S4=22025908
S1=300000000
PLAN=[tuple(map(int,line.split())) for line in (HERE/'lift.rows').read_text().splitlines()]
assert len(PLAN)==len(set(PLAN))==34 and PLAN==sorted(PLAN)
assert sum(t==1 for t,n,e in PLAN)==25
assert sum(t==4 for t,n,e in PLAN)==9

def blocks():
    for t in (1,4):
        count=total=largest=0
        for a,n,e in PLAN:
            if a!=t:continue
            assert 64<e<n<=(450000000 if t==1 else 28000000)
            w=1+(e-64)*1000//1585
            if t==4:w=w//8*8
            start=1+e*1000//1585
            for b in range(start,n+1,w):
                last=min(n,b+w-1)
                m=n+e-last+3
                assert m>=n-b+2+(585*(last-b)+999)//1000
                assert m<=(S1 if t==1 else S4)
                total+=m+(1 if t==1 else 2)*x.window_count(m)
                count+=1
                largest=max(largest,m)
        print('DESIGN type rows blocks peak visits',t,sum(a==t for a,n,e in PLAN),count,largest,total)

def one():
    data=(HERE/'lift.parts').read_bytes()
    assert readparts(data)==[r for r in PLAN if r[0]==1]
    lines=data.splitlines()
    print('TYPE 1 receipts blocks peak visits',len(lines),max(int(s.split()[4]) for s in lines),
          sum(int(s.split()[6]) for s in lines))
    return lines

def two(exe=None):
    data=(HERE/'lift.mix').read_bytes()
    assert mixed(data,exe,lifted=True)==[r for r in PLAN if r[0]==4]
    print('TYPE 4 receipts peak',max(int(s.split()[-1]) for s in data.splitlines()))

def control(exe):
    # A true hit followed by a filed interval. Only the latter may print PASS.
    data=b'4 80 4 1 1 1\n4 386858 9202 5760 65 65\n'
    out=run([exe],input=data,capture_output=True)
    assert out.returncode==1 and out.stderr==b'HIT 4 80 4 3 3\n'
    assert out.stdout==b'PASS 4 386858 9202 5760 65 65 67 155810 139952 15858\n'
    print('CONTROL rejected the hit with exit 1 and reproduced the next block')

def weight(n,s):
    # First block requires 1585*s >= 1585*(N+2)-415*E-1000.
    # Last block requires s >= E+3.
    e=max(1,-(-(1585*(n+2-s)-1000)//415))
    return n+e if e<n and e<=s-3 else None

def priced(n,s,entries,factor):
    # The right list alone has at least half the combined entries.
    w=weight(n,s)
    if w is None:return
    c=max(c for a,c in ((1,0),(100000,13),(2600000,18),(5100000,19),
                        (8600000,20),(13800000,21)) if a<=n)
    e=max(w-n,min(-(-n//4),-(-c*n*n//(factor*entries)))-3)
    return n+e if e<n and e<=s-3 else None

def budgets(grid):
    for P1,P4 in ((35000000000,5000000000),(70000000000,10000000000),
                  (10**24,10000000000),(10**24,50000000000)):
        def vals(s):
            return actual(202,9529,grid,price1=lambda n:priced(n,s,P1,2),
                          price4=lambda n:priced(n,S4,P4,1))[0]
        print('PER ROW budgets 1,4',P1,P4,'at 305078441',min(vals(305078441)),
              'at 341006958',min(vals(341006958)))
        lo,hi=S1,450000000
        assert min(vals(lo))[0]>=K
        if min(vals(hi))[0]>=K:
            print('EVEN peak 450000000 fails',min(vals(hi)))
            continue
        while hi>lo+1:
            m=(lo+hi)//2
            if min(vals(m))[0]>=K:lo=m
            else:hi=m
        a,b=vals(lo),vals(hi)
        assert min(a)[0]>=K>min(b)[0]
        print('REQUIRED peak 1',hi,'below',min(a),'at',min(b),
              'earliest split at threshold',min(i for c,i in b if c<K))

def obstruction(grid):
    q,b=202,9529
    print('NEXT record 96 j=188 q=202 b=9529 K',K)
    print('ALL positive splits',min(actual(q,b,grid)[0]))
    def vals(m1,m4):
        return actual(q,b,grid,price1=lambda n:weight(n,m1),price4=lambda n:weight(n,m4))[0]
    for m in (214725988,269149924,S1,305078441,341006958):
        print('RELAXED maximum type 1,4 precisions',m,S4,'minimum',min(vals(m,S4)))
    assert min(vals(S1,S4))[0]>=K
    def first(label,f,lo,hi):
        assert min(f(lo))[0]>=K and min(f(hi))[0]<K
        while lo+1<hi:
            mid=(lo+hi)//2
            if min(f(mid))[0]>=K:lo=mid
            else:hi=mid
        below=f(lo)
        at=f(hi)
        assert min(below)[0]>=K>min(at)[0]
        print('FIRST POSSIBLE PEAK',label,hi,'below',min(below),'at',min(at),
              'first split at threshold',min(i for c,i in at if c<K))
    first('type 1 at fixed type 4 peak',lambda m:vals(m,S4),S1,10**10)
    first('type 4 at fixed type 1 peak',lambda m:vals(S1,m),S4,10**10)
    for t,N in ((1,355917266),(4,27111132)):
        assert N==max(n for a,n,e in grid if a==t)
        for low in (1,N+1):
            print('ANY NUMBER type',t,'from',low,limit(q,b,grid,t,low))
        s=anchor_min(q,b,grid,t)
        print('SINGLE type',t,s)
        if t!=1 or s is None:continue
        for n in sorted(set([s[0],564976794,900000000])):
            lo,hi=0,n
            while lo+1<hi:
                mid=(lo+hi)//2
                if min(actual(q,b,grid+[(1,n,mid)])[0])[0]+6*10**16<K:lo=mid
                else:hi=mid
            if lo>=max(128,n//200):
                print('HYPOTHETICAL type 1 at',n,lo,'blocks peak visits',*proposed(n,lo),
                      '27 anchors',anchors(grid+[(1,n,lo)],14))
    print('HYPOTHETICAL pricing only. No credit for further rows.')

def main():
    if len(argv)==3 and argv[1]=='--control-two':
        control(argv[2])
        return
    if len(argv)==3 and argv[1]=='--replay-one':
        challenge(argv[2])
        replay(argv[2],1,one())
        return
    if len(argv)==3 and argv[1]=='--replay-two':
        control(argv[2])
        two(argv[2])
        return
    assert argv[1:] in (['--plan'],['--receipts'])
    assert 10*(S4+x.window_count(S4))<=7*2**29<10*(S4+1+x.window_count(S4+1))
    base=load_grid('--both')
    blocks()
    if argv[1]=='--receipts':
        one()
        two()
    else:
        print('CONDITIONAL ONLY, assume all 34 design rows')
    old=base+TWO+SMALL
    print('M=13 with type 1 additions only',anchors(old+PLAN[:25],13))
    print('M=13 with type 4 additions only',anchors(old+PLAN[25:],13))
    print('M=13 excluding the row above 24 million',anchors(old+PLAN[:-1],13))
    recalc(base,TWO+SMALL+PLAN,13,reserve=5*10**16)
    obstruction(old+PLAN)
    budgets(old+PLAN)
    print('END',argv[1])
if __name__=='__main__':main()
