"""U4, Q301. Combine the independently computed sec. 11 lists with my old
158 certificates. Run from this directory after split_lists.cpp. No XF3
source imports. Python must have assertions enabled.
"""
from pathlib import Path
from math import gcd
from fractions import Fraction as Q
import independent as u

F,S,B,R=u.F,u.S,u.B,u.R
def requests():
    for line in Path('split.in').read_text().splitlines():
        t,n,e=map(int,line.split())
        assert t in (1,4) and n>0 and e>0
        yield t,n,e

def grid():
    # Build by height, including coalescence before taking suffix minima.
    ds={}
    data=iter(Path('grid.out').read_text().splitlines())
    for name,spec in zip(u.FILES,u.spec,strict=True):
        for c,r,n,e in spec:
            a,b,x,y,*_=map(int,next(data).split())
            assert (a,b,x,y)==(c,r,n,n+e)
            table=ds.setdefault((a,1 if b==6 else b),{})
            table[x]=min(y,table.get(x,y))
        print('INPUT Q298_'+name+'_XF3.txt matched rows',len(spec))
    assert next(data,None) is None
    outputs=iter(Path('split.out').read_text().splitlines())
    for c in (1,5,-1):
        comparison=next(outputs)
        assert comparison.startswith(f'COMPARE {c} cumulative ') and comparison.endswith(' PASS')
        print(comparison)
    totals={1:[0,0,0,0],4:[0,0,0,0]}
    assert ds[1,1][214]==237
    for t,n,e in requests():
        s=next(outputs)
        assert s.startswith('BOUND ')
        code,N,y,blocks,peak,right,left=map(int,s.split()[1:])
        assert (code,N,y)==(t,n,n+e)
        # Recount by the divisor hyperbola rather than by running lengths.
        from math import isqrt
        q=200*e//317
        width=1+200*max(0,e-64)//317
        assert blocks==u.ceil(n-q,width)
        lengths=[n+e+3-min(a+width,n) for a in range(q,n,width)]
        assert max(lengths)==peak<=2_000_000
        def pairs(m):
            # sum_{i=1}^{m-1} floor((m-1)/i), less the row for a=1
            r=isqrt(m-1)
            return 2*sum((m-1)//i for i in range(1,r+1))-r*r-(m-1)
        count=sum(map(pairs,lengths))
        assert right==count+sum(lengths) and left==(count if t==4 else 0)
        totals[t]=[l+r for l,r in zip(totals[t],(1,blocks,right,left),strict=True)]
        table=ds[1,t]
        table[n]=min(y,table.get(n,y))
        print('CHECK',code,N,e)
        print(s)
    assert next(outputs,None) is None
    assert ds[1,1][214]==233
    for t,(rows,blocks,right,left) in totals.items():
        print('CERTIFIED type',t,'rows',rows,'blocks, right, left',blocks,right,left)
    out={}
    for key,table in ds.items():
        hs=sorted(table)
        ys=[min(table[n] for n in hs[j:]) for j in range(len(hs))]
        assert ys==sorted(ys)
        out[key]=([h*B for h in hs],ys)
    level=len(u.grids)
    u.grids.append(out)
    return level

def price(G,b,l):
    assert 1<=l<=G//2
    return 2*(l-1)+Q(2*(G//2-l+1),1<<(b-70))

def check_tail(G):
    # g > 2^(-11-14(n+2)), H=1+G/g < 2^b-1, P<2.
    assert 1<=G//2<=200 and G*S<F*u.L2
    assert u.L3*2048>1200*S and (512-G)*(1<<11)>2
    assert 41*B < 100*(2*B-u.a) and 58*B < 100*(u.a-B-1)
    assert Q(100,41)*(Q(100,58)+1)<600
    n=160
    assert 600*(21+14*(n+2))*317**200 < (1<<n)*200**200
    assert 21+14*(n+3)<2*(21+14*(n+2))

def finish(level):
    k0,t0=u.STAR
    p0,p1=u.fg(k0,t0)
    first=next(i for i,kt in enumerate(R) if u.fg(*kt)[1]<222*S)
    assert u.fg(*R[first-1])[0]>358*S
    print('RECORDS',len(R),'first relevant index',first,'previous scaled gap',u.enclosure(u.fg(*R[first-1])))
    assert R[first+3]==u.STAR and len(R)>first+4
    bands=[(80,10),(80,6),(80,4),(81,1),(200,1)]
    def test(G):
        for j,(b,l) in enumerate(bands):
            k,t=R[first+j]
            z=u.fg(*(R[first+j] if j!=4 else R[-1]))
            rhs=price(G,b,l)
            assert z[0]>S*rhs
            if j==3:
                assert z[1]<S*price(G,b-1,l)
            cap=u.cap_arc(level,b,G,l)
            if G==224 and j==3:continue
            assert cap<k
            if G==223:
                print('BAND',j+1,'from k,t',k,t,'b',b,'marks',l,'scaled gap min',
                      u.enclosure(z,45 if j==4 else 12),'scaled price',rhs,'cap',cap,'slack',k-cap)
            else:
                print('NEXT closed band',j+1,'scaled price',rhs,'cap',cap,'slack',k-cap)
            if l==1:
                assert F*(z[0]+S*G*F)<((1<<(b+1))-1)*(F-G)*z[0]
                if G==223: print('RAW one-date count zero at every rising start in band',j+1)
        check_tail(G)
    test(223)
    print('TAIL n>=160 PASS')
    test(224)

    G=224
    b=next(h for h in range(70,201) if price(G,h,1)*S<p0)
    assert b==81
    K=u.cap_arc(level,b,G,1)
    low=u.low_arc(level,G)
    assert k0<low<=u.arcs(level,1,70,u.delta,G,True)[0][G]<=u.cap_arc(level,70,G,1)
    assert k0<K<2*k0
    print('NEXT',G,'first b forcing a mark',b,'cap',K,'one-arc lower bound for all b>=70',
          low,'excess',low-k0)
    # Strictly between -ln 2 and ln 2. Positive k and the cap leave
    # only one multiple of the primitive pair, regardless of any lap floor.
    two=u.cap_arc(level,81,G,2)
    three=u.cap_arc(level,97,G,3)
    assert two<k0 and three<k0
    assert price(G,b,2)==2+Q(222,2048)
    assert K*p1<F*u.L2 and k0*S*price(G,b,2)<F*u.L2
    assert gcd(k0,t0)==1 and 0<p0<=p1<2*S
    assert price(G,81,1)*S<p0 and low>k0
    print('NEXT determinant zero, only remaining pair',k0,t0,'first sufficient k or t floor respectively',k0+1,t0+1)
    print('NEXT cap at 2 marks b=81',two,'at 3 marks b=97',three)
    # Direct inversion of the two-pivot price, independently checked by
    # binary search against the earlier full integer-floor implementation.
    gl,gh=u.gap(k0,t0)
    fixed=(2<<(672-82))+(220<<(672-98))
    assert gl>fixed
    even=2*u.ceil(S,gl-fixed)
    assert even==u.ranges([70,82]+110*[98],False,k0,t0)
    assert F<even<2**82 and (gl-fixed)*even>2*S>(gh-fixed)*(even-2)
    z=(even-1).bit_length()
    assert 2*S>gh*(1<<(z-1)) and 2*S<(gl-fixed)*(1<<z)
    print('NEXT least even F for those two cutoffs',even,'power of two',z)
    print('ALL BUDGETS THROUGH 223 EXCLUDED. FLOOR 224 gains over 216, 211, 208, 200, 178',
          *(224-i for i in (216,211,208,200,178)))

if __name__=='__main__':
    assert __debug__
    l=grid()
    u.tests(l)
    finish(l)
