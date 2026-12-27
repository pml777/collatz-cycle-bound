"""Use the standalone checker and the two plain integer certificates. No prior grid."""
from fractions import Fraction
from pathlib import Path
from subprocess import run
from sys import argv

HERE = Path(__file__).resolve().parent
Q, D, F = 2**512, 2**96, 2**71

def logarithm(x):
    # log((x+1)/(x-1)). Each of 270 divisions loses <1 unit, tail <1.
    assert x >= 2 and 4*Q < x**541
    v = sum((2*Q)//((2*i+1)*x**(2*i+1)) for i in range(270))
    return v, v+271

l2,h2 = logarithm(3)
l3,h3 = logarithm(2)
alpha = -(-D*h3//l2)
delta = 2*D-alpha-D//2**65

def up(z):
    return -(-alpha*z//D)

def gap(k,t):
    return t*l2-k*h3

def records():
    a,b,c,d = 1,1,2,1
    ans = []
    while True:
        assert c*b-a*d == 1 and a*h2 < b*l3 and gap(d,c)>0
        if b+d >= 2**160:
            return ans+[(d,c)]
        if gap(b+d,a+c) > 0:
            ans.append((d,c))
            c,d = c+a,d+b
        else:
            a,b = a+c,b+d

def capacity(rows,G,b,j):
    # H,P use an actual 1/8 fall. Lengths use height inflated by 2 per group.
    h,p = [],[]
    for i in range(97):
        h.append(b*D if i<2 else max(b*D,p[i-2]-D//8))
        choices = [up(b*D)]
        for r,kind in [(1,1),(2,4)]:
            k = i-r-1
            if k>=0:
                options = [up(p[k]-r*D//8)]
                options.extend(h[k]+(alpha-D)*(n+e)-r*D//8
                               for t,n,e in rows if t==kind and n*D>=h[k])
                choices.append(min(options))
        if i>=4:
            choices.append(up(p[i-4]-3*D//8))
        bound = up(h[i]) if i<2 else min(up(h[i]),max(choices))
        p.append(max(p[-1] if p else 0,bound))
    sums = [sum(h[i-2*t] for t in range(1,i//2+1)) for i in range(98)]
    limit = G-2*j+2
    fall = [0,D//2**32]
    both = fall.copy()
    for i in range(2,limit+1):
        rem = max(0,D**2-delta*both[-1])
        fall.append(both[-1]-(-rem//(2*D)))
        both.append(max(fall[-1],D+up(fall[i-1])))
    def split(i,k):
        l,z = i-k,(b+2*i)*D
        constant = 2*l+b+2**32+2
        if k==0:
            return constant+both[l]*z//D**2
        def ends(idx,coef,height):
            return (z+sums[idx])*D**2+max(0,delta*coef-D**2)*(height+2*l*D)
        amount = max(ends(k,both[l],h[k]),ends(k+1,fall[l],p[k-1]))
        return constant+amount//(delta*D**2)
    base = split(2,0)
    slope = 0
    for i in range(3,limit+1):
        cap = min(split(i,k) for k in (0,*range(64,min(i,97))))
        # A nonnegative slope bounding every term also bounds the running maximum.
        slope = max(slope,-((base-cap)//(i-2)))
    return j*base+(G-2*j)*slope

def check(rows,G):
    rec = records()
    start = next(i for i,kt in enumerate(rec) if F*gap(*kt)<=G*Q)
    assert start>0 and F*gap(*rec[start-1])>G*Q
    for i,(b,j) in enumerate([(80,10),(80,6),(80,4),(80 if G==210 else 81,1),(200,1)]):
        k,t = rec[start+i]
        lo = gap(k,t) if i<4 else gap(*rec[-1])
        price = 2*(j-1)+Fraction(2*(G//2-j+1),2**(b-70))
        assert F*lo>Q*price and 2*j<=G
        if j==1:
            assert (1+Fraction(G*Q,lo))*Fraction(F,F-G)<2**(b+1)-1
        cap = capacity(rows,G,b,j)
        assert cap<k
        print('BAND',i+1,'from',k,t,'height',b,'marks',j,'price',price,'cap',cap,'slack',k-cap)
    assert 400*Q<F*l2 and l3>Q and 1000*alpha<1585*D and 8**8>2*7**8
    assert 1+G*2**(11+14*162)<2**(20+14*162)-1
    assert 600*(21+14*162)*1585**200 < 2**160*1000**200
    print('RECORDS',len(rec),'TAIL PASS','FLOOR',G+1,flush=True)

def example(t,b,m,P,score,witness):
    # For one small interval per type and file compare exact geometric sums
    # and all pairs directly, bypassing limbs, sorting and the division routine.
    B = 2**64
    def entries(left):
        for a in range(2,m+2):
            for u in range(1,(m-1)//a+2-int(left)):
                k = m+(a*u if left else 0)
                inv = pow(3,-b if left else -b-u,2**k)
                poly = (1-2**(a-1))*((2**(a*u)-3**u)//(2**a-3))
                exact = (inv*poly % 2**k) << (2*m-k)
                z = 0
                for d in range(u):
                    q = 24*(d//24)
                    power = pow(3,q-b if left else -q-b-24,2**(2*m if left else m))
                    h = m+a*(d+1) if left else m-a*d
                    def part(k):
                        return 0 if k<=0 else power*B**2//2**k % B**2
                    z += 3**(d-q if left else q+23-d)*(part(h)-part(h-a+1))
                word = z//B % B
                assert (exact*B//2**(2*m)-word)%B in (0,1,B-1)
                yield a,u,word,exact
    rights = list(entries(False))
    lefts = [(0,0,0,0)]+(list(entries(True)) if t==4 else [])
    minimum = B
    tested = 0
    for a,u,l,x in lefts:
        for e,v,r,y in rights:
            if a==e:
                continue
            assert (x+y)%2**(2*m)>2**(P-1+m)
            d = (l+r+3)%B
            if (a,u,e,v)==witness:
                assert d==score
            minimum = min(minimum,d)
            tested += 1
    assert minimum==score
    print('EXACT type',t,'comparisons',tested,'score',score,'witness',*witness)

def read(path,checker):
    data = path.read_bytes()
    # Pass exactly the bytes from which we will take the row statements.
    run([checker],input=data,check=True)
    rows = []
    examples = set()
    end = n = count = 0
    for line in data.splitlines():
        tag,*fields = line.split()
        if tag==b'R':
            assert end==n
            t,n,e,first = map(int,fields)
            assert first==1000*e//1585+1 and t in (1,4) and 0<e<n
            rows.append((t,n,e))
            end = first-1
        else:
            assert tag==b'I' and rows
            b,last,m,P,score,a,u,f,v = map(int,fields)
            assert b==end+1 and b<=last<=n
            assert m==n+e-last+3 and P==n-b+1-(-(last-b)*585//1000)
            assert 2<=f<=m+1 and v>=1 and (v-1)*f<m
            assert (a==u==0) or (t==4 and a>=2 and u>=1 and a*u<m and a!=f)
            assert 2**max(4,63+P-m)+4 < score < 2**64
            if t not in examples and m<128:
                example(t,b,m,P,score,(a,u,f,v))
                examples.add(t)
            count += 1
            end = last
    assert end==n and rows and examples=={1,4}
    print(path.name,'rows',len(rows),'intervals',count)
    return rows

if __name__=='__main__':
    if not __debug__ or len(argv)!=2:
        raise SystemExit('Use python3 -B Q301_COVER_XF3.py /path/to/compiled/checker')
    grid = []
    for floor in (211,224):
        grid.extend(read(HERE/f'Q301_COVER_{floor}_XF3.cert',argv[1]))
        check(grid,floor-1)
