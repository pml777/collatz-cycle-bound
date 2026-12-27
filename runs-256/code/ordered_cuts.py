"""Default checks receipts. --rows, --control and --prefix run the checkers."""
from subprocess import run
from sys import argv
from fractions import Fraction as R
from pathlib import Path
from functools import lru_cache
import small_rows as g
import base_rows as a
from small_rows import D,Q,F,delta,up,alpha
from base_rows import K,T
here=Path(__file__).resolve().parent
G=260
extra=[(8611550,1377848),(13648980,2183837),(21926076,3508173),(34950974,5592156),(55729778,8916765),(88691115,14190579),(141043892,22567023),(224114726,35858357),(355917266,56946763)]
mix=[(6821200,1070000),(11440000,3600000)]
if not __debug__:
    raise RuntimeError("Enable assertions")

def inputs():
    small=[tuple(map(int,l.split()[1:4])) for l in a.BASE.with_suffix('.cert').read_text().splitlines() if l.startswith('R ')]
    grid=small+a.later(None)
    assert len(small)==46 and len(grid)==80
    # Match the additional row receipts, not a substitute for their modular replay.
    lines=(here/'ordered_cuts.rows').read_text().splitlines()
    for n,e in extra:
        first=1+1000*e//1585
        count=total=0
        for line in lines:
            if not line.startswith(f'{n} {e} '): continue
            _,_,b,t,m,P,vis,best,exp,u=map(int,line.split())
            assert first==b<=t<=n<=450000000 and 2<=m<=450000000
            assert m==n+e-t+3 and P==n-b+1+((t-b)*585+999)//1000
            assert m-P>=1 and best>(1<<max(4,63+P-m))+(4*m if n<=180000000 else 0)
            assert vis==m+a.window_count(m)
            first=t+1
            count+=1
            total+=vis
        assert first==n+1
        print('ASSUME type 1',n,e,'blocks',count,'visits',total)
        grid.append((1,n,e))

    # Separate type 4 jobs. These are assumptions until their modular replay.
    for n,e in mix:
        rows=[]
        for line in (here/'ordered_cuts.mix').read_text().splitlines():
            tag,*data=line.split()
            assert tag=='PASS'
            t,N,E,w,lo,hi,num,r,l,m=map(int,data)
            if (t,N,E)!=(4,n,e):continue
            first=1+1000*e//1585
            assert 0<e<n<=24000000 and 1<=w<=n
            assert 1<=lo<=hi<=num==(n-first)//w+1
            prec=[]
            for pos in range(lo,hi+1):
                b=first+w*(pos-1)
                stop=min(n,b+w-1)
                z=n+e-stop+3
                assert z>=n-b+2+(585*(stop-b)+999)//1000
                prec.append(z)
            assert m<=24000000 and m*(8*3**23*2**128+8*64*2**64)<2**192
            assert m==max(prec) and l==sum(map(a.window_count,prec)) and r==l+sum(prec)
            rows.append((first+w*(lo-1),min(n,first+w*hi-1),r,l))
        start=1+1000*e//1585
        for b,stop,r,l in sorted(rows):
            assert b==start and stop>=b
            start=stop+1
        assert start==n+1
        grid.append((4,n,e))
        print('ASSUME type 4',n,e,'job parts',len(rows),'right left',
              sum(v[2] for v in rows),sum(v[3] for v in rows))
    return grid

grid=inputs()
def W(d,h):
    return min((n+e for t,n,e in grid if (d==1 or t==4) and n*D>=h),default=None)

@lru_cache(None)
def heights(b):
    h=[];p=[]
    for i in range(145):
        h.append(b*D if i<2 else max(b*D,p[i-2]-delta))
        choices=[up(b*D)]
        for d in (1,2):
            j=i-d-1
            if j<0: continue
            z=up(p[j]-d*delta)
            s=W(d,h[j])
            if s: z=min(z,h[j]+(alpha-D)*s-d*delta)
            choices.append(z)
        if i>=4: choices.append(up(p[i-4]-3*delta))
        p.append(max(p[-1] if p else 0,min(up(h[i]),max(choices))))
    return h,p

fall=[0,D//2**32]
both=fall.copy()
for i in range(2,G+1):
    rem=max(0,D**2-delta*both[-1])
    fall.append(both[-1]-(-rem//(2*D)))
    both.append(max(fall[-1],D+up(fall[i-1])))
assert all(u<=v for col in (fall,both) for u,v in zip(col,col[1:]))

@lru_cache(None)
def cap(q,b):
    # Actual cycle, ending at height <= b. A variable cut handles shorter lengths.
    assert 2<=q<=G
    h,p=heights(b)
    def split(i):
        j=q-i
        prefix=(b*D+sum(h[i-2*v+1] for v in range(1,(i+1)//2+1)))//delta
        suffix=max(both[j]*h[i],fall[j]*p[i-1])//D**2
        return prefix+suffix+2*j+b+2**32+2
    return min((split(i),i) for i in range(1,min(144,q-1)+1))

records=g.records()


M=len(extra)+1
parts=(here/'ordered_cuts.parts').read_text().splitlines()
quads=(here/'ordered_cuts.quad').read_text().splitlines()
def cuts(shifts,verbose=False):
    anchors={187:9529,188:9529,191:5990,192:5990,195:3758,196:3758,199:2351,200:2351,204:1469}
    h={}
    def anchor(j):
        if j in h:return h[j]
        b=h[j]=anchors[j]
        slack=[]
        for i,s in shifts:
            k=records[i][0]
            c,p=cap(j+M-s,b)
            slack.append((k-c,p))
            assert k-c>5*10**16, (j,b,i,s,k-c,p)
        if verbose: print('ANCHOR',j,b,*slack)
        return b
    assert len(parts)%2==0
    for double,tri in zip(parts[::2],parts[1::2]):
        x,typ,*v=double.split()
        j=int(x)
        type4,b,e,w,lo,hi,num,right,left,m=map(int,v)
        assert typ=='PASS' and type4==4 and lo==1 and hi==num
        y,typ,*v=tri.split()
        n,f,width,first,num,m,left,right=map(int,v)
        assert typ=='TRI' and x==y and n==b and j not in h
        l2,l5,l6=[anchor(j-s) for s in (2,5,6)]
        slack=(1000*(l2-b)-585*(first-1)+415,1000*(l5-b)-585*(b+e)+2245,
               1000*(l6-b)-585*(b+f)+1245,1000*l5-1585*b+3660)
        assert min(slack)>=0, (j,b,l2,l5,l6,e,f,first,slack)
        h[j]=b
        if verbose:print('CUT',j,b,'first',first,'E',e,f,'slack',*slack)
    for quad in quads:
        x,typ,*v=quad.split()
        j=int(x)
        n,f,width,first,num,m,left,right=map(int,v)
        assert typ=='QUAD' and n>h.get(j,0)
        slack=(1000*(h[j-2]-n)-585*(first-1)+415,
               1000*(h[j-6]-n)-585*(n+f)+1245,1000*h[j-6]-1585*n+4075)
        assert min(slack)>=0,(j,n,slack)
        h[j]=n
        if verbose:print('FOUR',j,n,'first',first,'E',f,'slack',*slack)
    return h


def specs():
    # Independently check the two-list block counts and the longer windows.
    for lines,key in [(parts[::2],'PASS'),(parts[1::2],'TRI'),(quads,'QUAD')]:
        visits=0
        for line in lines:
            _,typ,*vals=line.split()
            v=list(map(int,vals))
            assert typ==key
            if key=='PASS':
                t,n,e,width,f,l,blocks,right,left,m=v
                assert t==4 and 0<e<n<=5000000 and 1<=width<=n
                start=1+1000*e//1585
                ww=[]
                for b in range(start,n+1,width):
                    stop=min(b+width-1,n)
                    prec=n+e-stop+3
                    assert prec>=n-b+2+(585*(stop-b)+999)//1000
                    ww.append(prec)
                assert f==1 and l==blocks==len(ww) and m==max(ww)
                assert left==sum(map(a.window_count,ww)) and right==left+sum(ww)
                assert 8*m*3**23<2**64
            else:
                n,e,w,start,blocks,m,left,right=v
                assert 1<=start<=n<=6000 and 35<=w<=50 and w<=e<=6000
                step=(e-w)*1000//1585+1
                ww=[]
                for b in range(start,n+1,step):
                    span=min(step-1,n-b)
                    prec=n-b+(585*span+999)//1000+1+w
                    assert prec<=n+e+1-b-span and 4*prec<1<<(64-w)
                    ww.append(prec)
                assert blocks==len(ww) and m==max(ww)<12000
                assert left==sum(map(a.window_count,ww)) and right>0
            visits+=right
        print('RECEIPT',key,len(lines),'right visits',visits)

def replay_rows(paths):
    for binary,rows,example,err in zip(paths,[parts[::2],parts[1::2],quads],
            ['4 80 4 1','120 50 42 1','120 50 42 1'],['HIT','collision','collision']):
        bad=run([binary],input=example+'\n',text=True,capture_output=True)
        assert bad.returncode==1 and err in bad.stderr
        data=''.join(' '.join(s.split()[2:6])+'\n' for s in rows)
        result=run([binary],input=data,text=True,capture_output=True,check=True)
        assert result.stdout==''.join(s.split(' ',1)[1]+'\n' for s in rows)
        print('REPLAY PASS',len(rows),'negative control rejected',example)

def compare(J,h):
    C=J+M
    assert C<=G and J in (240,241,242,243)
    assert 1000*(alpha+D//2**65)<1585*D and 2**65*Q<F*g.l2
    assert records[96]==(K,T) and g.gap(*records[92])*F>G*Q and G*Q<F*g.l2
    assert g.l3>Q and G//2<=200
    assert 1+G*2**(11+14*162)<2**(20+14*162)-1
    assert 600*(21+14*162)*1585**200<2**160*1000**200
    print('BUDGET',C,'previous record and tail PASS. F',F,'pair',K,T,'J',J)
    for i,j,b in [(93,25,81),(94,12,81),(97,1,81),(98,1,82),(99,1,83),(100,1,89),(101,1,200)]:
        k,t=records[i]
        lo=F*g.gap(*(records[-1] if i==101 else (k,t)))
        price=2*(j-1)+R(2*(C//2-j+1),2**(b-70))
        assert price*Q<lo
        q=C-2*j+2
        short=(j-1)*cap(C//2,b)[0]
        if i==97 and J==243:
            for m,ht in [(2,81),(4,93),(1,74)]:
                c,p=cap(C-2*m+2,ht)
                slack=k-c-(m-1)*cap(C//2,ht)[0]
                print('RECORD 97 next',m,ht,'split',p,'slack',slack)
                assert slack>0
            price=R(2,2**4)+R(4,2**11)+R(2*(C//2-3),2**23)
            print('RECORD 97 next sorted price',price)
            assert price*Q<lo
        elif i==94:
            # At least 12 starts of height <=81. Use the same induction as in 95,96.
            assert q-M+10<=233 and b<=h[233] and short<10**16
            print('RECORD',i,k,'price',price,'marks',j,b,'normalized groups',q-M+10,'other',short)
        else:
            c,p=cap(q,b)
            print('RECORD',i,k,'price',price,'marks',j,b,'cut',p,'slack',k-c-short)
            assert c+short<k
    assert (10000*(2*1000**2+1585*1000+1585**2)<200000*415*1000)
    assert 200000*G+3000<10**9 and 10**16+10**9<5*10**16
    for b in (74,77,93):
        short=(C//2-1)*cap(C//2,b)[0]
        print('SHORT',b,short)
        assert short<10**16
    for i,s in [(95,5),(96,0)]:
        lo=F*g.gap(*records[i])
        max93=(J+s-234)//2+1
        assert h[233]>=93 and J+s-2*max93<=233 and max93>=3
        high=R(2*(C//2-max93),2**23)
        if i==95:
            price=6+R(2*(max93-3),2**4)+high
        else:
            price=R(2,2**4)+R(2*(max93-1),2**7)+high
        print('RECORD',i,*records[i],'max93',max93,'price',price,'gap*F >',lo*10**12//Q,'e-12')
        assert price*Q<lo
    print('LONG ARCS reduce to (74,77,J) or (77,77,J-2)')

def obstruction(C):
    need=2*K-T
    assert (C//2)*2*Q > (F*a.upper_gap(K,T))*2**10
    assert (C//2)*2*Q < (F*g.gap(K,T))*2**11
    # Uniform charge therefore supplies height 81. One low term alone can pay.
    assert F*a.upper_gap(K,T)<2*Q
    h,p=heights(81)
    def grow(k):
        if k<=144:return h[k]
        return up(grow(k-2))-delta
    upper=sum(grow(C-2*j) for j in range(1,C//2+1))//D
    assert upper>need
    print('RISES demand',need,'bound',upper,'excess',upper-need)
    # Envelope for the actual-height comparison in this proof.
    def optimistic(top,b=81):
        H=[];P=[]
        for i in range(C):
            H.append(b*D if i<2 else max(b*D,P[i-2]-delta))
            choices=[up(b*D)]
            for d in (1,2):
                j=i-d-1
                if j<0: continue
                z=up(P[j]-d*delta)
                n=-(-H[j]//D)
                if n<=top:
                    z=min(z,H[j]+(alpha-D)*(n+1)-d*delta)
                choices.append(z)
            if i>=4:choices.append(up(P[i-4]-3*delta))
            P.append(max(P[-1] if P else 0,min(up(H[i]),max(choices))))
        vals=[]
        for i in range(1,C):
            l=C-i
            prefix=(b*D+sum(H[i-2*v+1] for v in range(1,(i+1)//2+1)))//delta
            suffix=max(both[l]*H[i],fall[l]*P[i-1])//D**2
            vals.append((prefix+suffix+2*l+b+2**32+2,i))
        return vals
    for name,f in [('BASE',lambda top:a.lower(C,81,top)[2]),('ACTUAL',optimistic)]:
        lo,hi=0,10**14
        assert min(f(hi))[0]<K
        while hi>lo+1:
            mid=(lo+hi)//2
            if min(f(mid))[0]<K:hi=mid
            else:lo=mid
        first=next(p for v,p in f(10**14) if v<K)
        print(name,'top filed',extra[-1][0],min(f(extra[-1][0])),'top 450M',min(f(450000000)),
              'first possible top',hi,'prev',min(f(lo)),'at',min(f(hi)),'prefix at least',first)
    print('PAIR 81 actual cap and cut',*cap(C,81),'even 74',*cap(C,74))

def extension(C):
    """Use only the current data for the stop, then test one explicit hypothetical row."""
    global M, W
    import single_rows as row_table
    for legacy in (True,False):
        bound,excess=row_table.direct(grid,C,legacy=legacy)
        assert excess>0
        print('SINGLE DIRECT',C,'legacy',legacy,bound,excess)
    for b in (81,70):
        bound=row_table.sharp(grid,C,b)
        assert bound>2*K-T
        print('SHARP',b,bound,bound-2*K+T)
    orig=W
    old=M
    def clear():
        heights.cache_clear()
        cap.cache_clear()
    def optimistic(top):
        global W
        def combined(d,z):
            v=orig(d,z)
            n=-(-z//D)
            if d==1 and max(n,extra[-1][0]+1)<=top:
                return min(v or 10**50,max(n,extra[-1][0]+1)+1)
            return v
        W=combined
        clear()
        return cap(188+old+1,9529)
    try:
        actual=cap(188+old+1,9529)
        assert actual[0]>=K
        lo=extra[-1][0]
        hi=10**11
        assert optimistic(hi)[0]<K
        while hi-lo>1:
            mid=(lo+hi)//2
            if optimistic(mid)[0]<K:hi=mid
            else:lo=mid
        print('NEXT 188 no addition',actual,'ideal 450M',optimistic(450000000),
              'first possible top',hi,'prev',optimistic(lo),'at',optimistic(hi))
    finally:
        W=orig
        clear()
    # The same next type 1 row as the short comparison, at E/N rounded up from .155.
    p=100+3*len(extra)
    n=-(-row_table.ceilings(grid[:80+len(extra)],81,229+len(extra))[1][p-5]//D)
    e=-(-155*n//1000)
    print('HYPOTHETICAL ONLY N E short comparison prefix',n,e,p,'blocks max-m visits',*row_table.proposed(n,e))
    grid.append((1,n,e))
    try:
        M+=1
        clear()
        h=cuts([(96,0),(95,5),(94,10)])
        print('HYPOTHETICAL 188 cap and split',*cap(188+M,9529))
        compare(242,h)
        print('END HYPOTHETICAL ONLY, assuming this row adds one to the floor')
    finally:
        M=old
        grid.pop()
        clear()

def estimate(B,cuts):
    c=[0,0]+cuts+[cuts[-1]]
    @lru_cache(None)
    def ct(k,t,p,last):
        if t==B: return 0
        q0=p+(last!=1)
        need=1000*c[q0+1]+415-1000*(B-t)-1585*k
        s=min(B-t,max(1,need//585+1))
        n=1+ct(k+s,t+s,q0,1)
        if not k:return n
        for a in range(2,B-t+1):
            q=p+int(last!=a)
            if 1000*(B-t-a)+1585*(k+1)<=1000*c[q]:
                if a>=last: break
                continue
            n+=ct(k+1,t+a,q,a)
        return n
    n=ct(0,0,0,0)
    ct.cache_clear()
    return n

def small(B,c):
    cuts=[0,0]+c+[c[-1]]
    first=None
    count=0
    for start in range(2,(1<<B)+1,2):
        x=start
        last=p=0
        for k in range(1,1000):
            w=3*x-1
            a=1
            while w%2==0:
                a+=1
                w//=2
            x=(w+1)//2
            p+=a!=last
            last=a
            if a>1:
                if x<=1<<cuts[p]:break
                if p>=len(c)+1:
                    if first is None:first=(start,k,p,x)
                    count+=1
                    break
        else: raise AssertionError('step limit')
    return count,first

def control(binary=None):
    for early in (6,12,16):
        c=[early]*4+[16]
        count,first=small(10,c)
        n=estimate(10,c)
        assert count=={6:2,12:1,16:0}[early]
        if binary:
            data=' '.join(map(str,[10,6,5000]+c))
            got=run([binary],input=data+'\n',text=True,capture_output=True,check=True)
            assert int(got.stdout.split(' survived ')[1])==count
            assert int(got.stdout.split(' nodes ')[1].split()[0])==n
        print('CONTROL B 10 early',early,'nodes',n,'survivors',count,'first',first)

def schedule(h,J,B):
    c=[]
    for p in range(2,20):
        c.append(max(77,h.get(J-p,0)))
        if 1000*c[-1]>1585*B:break
    assert all(x<=y for x,y in zip(c,c[1:])) and 1000*c[-1]>1585*B
    return c

def witness(c):
    # At the next budget stop at exactly twelve groups, ending at a rising start.
    x=11<<69
    assert F<2*x-1 and x<=2**74 and (2*x-1)%3
    assert 2*F*Q>F*a.upper_gap(K,T)*(2*x-2)
    y=x
    word=[]
    heights=[]
    for k in range(1,1000):
        v=3*y-1
        e=(v&-v).bit_length()
        z=((v>>(e-1))+1)//2
        assert z*2**e==3*y-1+2**(e-1)
        if not word or word[-1][0]!=e:word.append([e,0])
        word[-1][1]+=1
        if e>1:
            heights.append(z.bit_length()-1)
            assert z>1<<c[len(word)-2]
            if len(word)==12 and z%2==0:
                print('SURVIVING OPENING',x,'steps',k,'word',word,'fall heights',heights,'exit',z)
                return
        y=z
    raise AssertionError('No witness')

def prefix(h,binary=None):
    lines=(here/'ordered_cuts.prefix').read_text().splitlines()
    assert len(lines)==3
    for B,J,line,limit in zip((74,77,74),(242,240,243),lines,(21500000000,4700000000,100000000)):
        c=schedule(h,J,B)
        n=estimate(B,c)
        data=' '.join(map(str,[B,1+len(c),limit]+c))
        print('JUMP',data,'exact required nodes',n)
        if binary:
            got=run([binary],input=data+'\n',capture_output=True,text=True)
            assert got.returncode==(2 if n>limit else 0)
            assert got.stdout==line+'\n'
        if J!=243:
            assert n<=limit and line.startswith('B '+str(B)+' cuts '+' '.join(map(str,c))+' nodes '+str(n)+' exact ')
            assert int(line.split(' max_k ')[1].split()[0])<1000
            assert line.endswith(' survived 0')
        else:
            assert n>limit and line=='LIMIT '+str(limit+1)
            witness(c)
            print('Even if all pruned at group 11, nodes',estimate(B,c[:9]+[154]))
            print('REQUIRED nodes/sec to finish in 3600s',-(-n//3600))
        print(line)
    if binary: print('REPLAY PASS both complete runs and the bounded probe')

def current_cost(n,e):
    step=1+(e-64)*1000//1585
    start=1+e*1000//1585
    sizes=[n+e-min(b+step-1,n)+3 for b in range(start,n+1,step)]
    return len(sizes),max(sizes),sum(m+2*a.window_count(m) for m in sizes)

def pending():
    # A priced alternative at the 253 stop. No modular assumption enters the main run.
    global M
    assert M==10
    rows=[(4,11440000,1200000),(4,18835000,3900000)]
    print('CONDITIONAL ONLY, two uncredited type 4 rows')
    for t,n,e in rows:
        print('PROPOSED',t,n,e,'blocks bits entries',*current_cost(n,e))
    grid.extend(rows)
    M+=1
    try:
        cap.cache_clear()
        heights.cache_clear()
        h=cuts([(96,0),(95,5),(94,10)])
        print('CONDITIONAL ONLY anchor 188',cap(188+M,9529))
        compare(242,h)
    finally:
        M-=1
        del grid[-len(rows):]
        cap.cache_clear()
        heights.cache_clear()
    print('END CONDITIONAL NO CREDIT FOR THESE ROWS')

if __name__=='__main__':
    if len(argv)==3 and argv[1]=='--control':
        control(argv[2])
        raise SystemExit
    assert len(argv)==1 or (len(argv)==5 and argv[1]=='--rows') or (len(argv)==3 and argv[1]=='--prefix')
    specs()
    h=cuts([(96,0),(95,5),(94,10)],True)
    compare(242,h)
    print('NEXT BUDGET, reduction only')
    compare(243,h)
    obstruction(243+M)
    extension(243+M)
    pending()
    if len(argv)==5:
        replay_rows(argv[2:])
    else:
        control(argv[2] if len(argv)==3 else None)
        prefix(h,argv[2] if len(argv)==3 else None)
        print('FLOOR',243+M,'on the stated rows and prefix receipts')

