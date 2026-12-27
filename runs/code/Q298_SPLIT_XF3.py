"""Section 11. Independent open readings with two successive constant descents."""
from fractions import Fraction as R
from pathlib import Path
import subprocess
import tempfile

import Q298_RUN_BOUND_XF3 as x
import Q298_ENDINGS_XF3 as arcs
import Q298_BLOCKS_XF3 as blk
from Q298_RUN_BOUND_XF3 import F, Q, gap, interval, say

ROWS = {
    1:[
        (81,17), (129,18), (139,20), (155,18), (214,19),
        (231,22), (256,20), (351,21), (366,22), (379,29),
        (417,22), (568,23), (593,24), (618,24), (674,25),
        (913,27), (954,28), (993,28), (1082,29), (1463,34),
        (1528,35), (1590,36), (1732,37), (2338,45), (2442,46),
        (2541,47), (2766,50), (3732,61), (3897,63), (4055,65),
        (4413,69), (5951,88), (6213,91), (6464,94), (7035,101),
        (9483,130), (9901,135), (10300,140), (11209,151), (15106,198),
        (15771,206), (16407,213), (17854,231), (24058,305), (25117,318),
        (26129,330), (28433,358), (38309,476), (39995,496), (41606,516),
        (45274,560), (60997,748), (63680,781), (66246,811), (72085,882),
        (97115,1182), (101387,1233), (105471,1283), (114768,1394), (154615,1872),
        (161416,6669), (167918,2032), (182718,2209), (246154,2970), (267332,3224),
        (290893,3508), (391881,4719), (425597,18103), (463106,37896), (623877,24089),
        (677552,116517),
    ],
    4:[
        (81,45), (219,55), (351,64), (366,65), (568,92),
        (593,91), (913,138), (1463,211), (1590,421), (2442,223),
        (3897,345), (5951,802), (6464,523), (9483,1267), (10300,824),
        (15106,2008), (16407,1301), (24058,3187), (26129,2061), (38309,5064),
        (41606,3271), (60997,8052), (66246,5197), (97115,12809), (105471,8265),
        (167918,11794), (267332,19437), (463106,54109),
    ],
}

def merge(i,values):
    # A new row can strengthen the bound at an already certified N.
    by_height = dict(x.grids[1,i])
    for n,s in values:
        by_height[n] = min(s,by_height.get(n,s))
    x.grids[1,i] = []
    blk.add_rows(1,i,by_height.items())

def build():
    blk.inputs()
    file = Path(blk.__file__).with_suffix('.txt')
    earlier = [tuple(map(int,line.split()[1:3]))
               for line in file.read_text().splitlines() if line.startswith('BOUND ')]
    assert earlier==[(n,n+e) for n,e in blk.ROWS]
    blk.add_rows(1,1,earlier)
    say('INPUT',file.name,'matched rows',len(earlier))
    with tempfile.TemporaryDirectory(prefix='xf_XF3_s11_') as work:
        source = Path(work)/'joined.cpp'
        binary = Path(work)/'bounds'
        code = ''
        for module in (x,blk):
            part,sep,_ = Path(module.__file__).with_suffix('.cpp').read_text().partition('int main(')
            assert sep
            code += part
        source.write_text(code+Path(__file__).with_suffix('.cpp').read_text())
        subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-O3',str(source),
                        '-lgmpxx','-lgmp','-o',str(binary)],check=True)
        checks = []
        rows = {i:[] for i in ROWS}
        totals = {i:[0,0,0] for i in ROWS}
        with subprocess.Popen([str(binary)],text=True,stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as proc:
            for i,values in ROWS.items():
                for n,e in values:
                    proc.stdin.write(f'{i} {n} {e}\n')
            proc.stdin.close()
            for line in proc.stdout:
                say(line.rstrip())
                parts = line.split()
                if parts[0]=='COMPARE':
                    checks.append((int(parts[1]),int(parts[3])))
                if parts[0]=='BOUND':
                    i,n,s,blocks,m,right,left = map(int,parts[1:])
                    rows[i].append((n,s))
                    totals[i] = [a+b for a,b in zip(totals[i],(blocks,right,left))]
            assert proc.wait()==0
        assert checks==[(1,34915),(5,69918),(-1,104844)]
        for i,values in rows.items():
            assert values==[(n,n+e) for n,e in ROWS[i]]
            merge(i,values)
            say('CERTIFIED type',i,'rows',len(values),'blocks, right, left',*totals[i])

def next_budget(rec,first):
    G = 224
    for i,b,j in [(0,80,10),(1,80,6),(2,80,4),(4,200,1)]:
        k,t = rec[first+i]
        kg,tg = rec[-1] if i==4 else (k,t)
        price = 2*(j-1)+R(G-2*(j-1),1<<(b-70))
        cap = arcs.arc_cap(G,b,j)
        assert F*gap(tg,kg)[0]>price*Q and cap<k
        say('NEXT closed band',i+1,'scaled price',price,'cap',cap,'slack',k-cap)
    k,t = rec[first+3]
    l,u = gap(t,k)
    assert F*gap(rec[first-1][1],rec[first-1][0])[0]>G*Q
    assert F*u<2*Q and F*u*1024<G*Q and F*l*2048>G*Q
    v = blk.lower(G)
    cap = arcs.arc_cap(G,81,1)
    two = arcs.arc_cap(G,81,2)
    three = arcs.arc_cap(G,97,3)
    assert v>=k and cap<2*k and max(two,three)<k
    say('NEXT',G,'first b forcing a mark',81,'cap',cap,
        'one-arc lower bound for all b>=70',v,'excess',v-k)
    assert k*(2+R(222,2048))*Q<F*x.L and cap*u<x.L
    from math import gcd
    assert gcd(t,k)==1
    say('NEXT determinant zero, only remaining pair',k,t,
        'first sufficient k or t floor respectively',k+1,t+1)
    say('NEXT cap at 2 marks b=81',two,'at 3 marks b=97',three)
    rest = R(2,2**82)+R(220,2**98)
    assert R(l,Q)>rest
    need = 2*(1//(R(l,Q)-rest)+1)
    assert 2**74<need<=2**75
    assert R(2,need)+rest<R(l,Q) and R(2,need-2)+rest>R(u,Q)
    assert R(2,2**74)>R(u,Q) and need<2**82
    say('NEXT least even F for those two cutoffs',need,'power of two',75)

def proof():
    arcs.controls()
    G = 223
    n = G//2
    assert 8**8>2*7**8 and 2*G<2**9 and G*Q<F*x.L and x.L3>Q
    rec = x.records()
    first = next(i for i,(k,t) in enumerate(rec) if F*gap(t,k)[0]<2*n*Q)
    k,t = rec[first-1]
    assert first==93 and F*gap(t,k)[0]>2*n*Q
    say('RECORDS',len(rec),'first relevant index',first,'previous scaled gap',
        interval(*(R(F*v,Q) for v in gap(t,k))))
    for i,(b,j) in enumerate([(80,10),(80,6),(80,4),(81,1),(200,1)]):
        k,t = rec[first+i]
        kg,tg = rec[-1] if i==4 else (k,t)
        l,u = gap(tg,kg)
        price = 2*(j-1)+R(2*(n-j+1),1<<(b-70))
        cap = arcs.arc_cap(G,b,j)
        assert F*l>price*Q and cap<k
        say('BAND',i+1,'from k,t',k,t,'b',b,'marks',j,
            'scaled gap min',interval(R(F*l,Q),R(F*u,Q),45 if i==4 else 12),
            'scaled price',price,'cap',cap,'slack',k-cap)
        if j==1:
            assert (1+R(G*Q,l))*R(F,F-G)<(1<<(b+1))-1
            say('RAW one-date count zero at every rising start in band',i+1)
    assert n<=200 and 600*(21+14*162)*1585**200 < (1<<160)*1000**200
    assert 1+G*(1<<(11+14*162)) < (1<<(20+14*162))-1
    say('TAIL n>=160 PASS')
    next_budget(rec,first)
    say('ALL BUDGETS THROUGH',G,'EXCLUDED. FLOOR',G+1,
        'gains over 216, 211, 208, 200, 178',*(G+1-old for old in (216,211,208,200,178)))

if __name__=='__main__':
    assert __debug__
    build()
    proof()
