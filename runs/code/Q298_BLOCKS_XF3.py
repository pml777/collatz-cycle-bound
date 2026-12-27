"""Section 10 of Q298_RUN_BOUND_XF3. New open descent bounds for all lengths."""
from fractions import Fraction as R
from pathlib import Path
import subprocess
import tempfile

import Q298_RUN_BOUND_XF3 as x
import Q298_ENDINGS_XF3 as arcs
from Q298_RUN_BOUND_XF3 import D, Q, F, drop, gap, interval, say

ROWS = [
    (28678,5900), (45453,9400), (72041,15000), (114181,23700),
    (180972,37600), (286834,59700), (454620,94600), (720555,150000),
    (1142052,237700), (1810109,377000), (2868955,597000), (4896813,1498000),
]

def add_rows(c, i, new):
    rows = x.grids.setdefault((c,i), [])
    rows.extend(new)
    rows.sort()
    for j in range(len(rows)-2, -1, -1):
        n,s = rows[j]
        rows[j] = n,min(s,rows[j+1][1])
    assert all(n<m and v<=u for (n,v),(m,u) in zip(rows,rows[1:]))
    arcs.lines_at.cache_clear()

def inputs():
    first = {}
    for c in (5,-1,1):
        for i,e in enumerate((8,8,13,12,24),1):
            first[c,i] = [(8,8+e)]
            if c==1:
                first[c,i].extend((n,n+v) for n,v in x.SPEC[i])
    second = {(1,i):[(n,n+e) for n,e in values] for i,values in arcs.EXTRA.items()}
    for source,expect in [(x,first),(arcs,second)]:
        file = Path(source.__file__).with_suffix('.txt')
        got = {}
        for line in file.read_text().splitlines():
            if line.startswith('GRID '):
                c,i,n,s,_,_ = map(int,line.split()[1:])
                got.setdefault((c,i),[]).append((n,s))
        assert got==expect
        for (c,i),values in got.items():
            add_rows(c,i,values)
        say('INPUT',file.name,'matched rows',sum(map(len,got.values())))

def build():
    prefix,sep,_ = Path(x.__file__).with_suffix('.cpp').read_text().partition('int main(')
    assert sep
    with tempfile.TemporaryDirectory(prefix='xf_XF3_s10_') as work:
        source = Path(work)/'joined.cpp'
        binary = Path(work)/'bounds'
        source.write_text(prefix+Path(__file__).with_suffix('.cpp').read_text())
        subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-O3',str(source),
                        '-lgmpxx','-lgmp','-o',str(binary)],check=True)
        words,rows = [],[]
        totals = [0,0,0]
        with subprocess.Popen([str(binary)],text=True,stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as proc:
            for n,e in ROWS:
                proc.stdin.write(f'{n} {e}\n')
            proc.stdin.close()
            for line in proc.stdout:
                say(line.rstrip())
                parts = line.split()
                if parts[0]=='WORD':
                    words.append((int(parts[2]),int(parts[4])))
                if parts[0]=='BOUND':
                    n,s,blocks,m,divisions,windows = map(int,parts[1:])
                    rows.append((n,s))
                    totals = [a+b for a,b in zip(totals,(blocks,divisions,windows))]
            assert proc.wait()==0
        assert words==[(1,100190),(5,200556),(-1,300768)]
        assert rows==[(n,n+e) for n,e in ROWS]
        add_rows(1,1,rows)
        say('CERTIFIED',len(rows),'blocks, divisions, windows',*totals)

# Lower bound on the numerical one-arc upper estimate for every height >= b.
# Discard nonnegative summands and use just the j=G term in the slope.
def lower(G,b=70):
    h,p = x.peaks(b*D,'R',2,G,drop=D//8)
    fall,both = x.suffix(G)
    bound = both[G]*b//D
    for cut in range(64,min(G,97)):
        l = G-cut
        u = max((both[l]*drop-D*D)*h[cut],(fall[l]*drop-D*D)*p[cut-1],0)
        bound = min(bound,u//(drop*D*D))
    return bound

def proof():
    arcs.controls()
    G = 215
    n = G//2
    assert 8**8>2*7**8 and 2*G<2**9 and G*Q<F*x.L and x.L3>Q
    rec = x.records()
    first = next(i for i,(k,t) in enumerate(rec) if F*gap(t,k)[0]<2*n*Q)
    k,t = rec[first-1]
    assert first==93 and F*gap(t,k)[0]>2*n*Q
    say('RECORDS',len(rec),'first relevant index',first,'previous scaled gap',
        interval(*(R(F*v,Q) for v in gap(t,k))))
    for i,(b,j) in enumerate([(80,10),(80,6),(80,4),(80,1),(200,1)]):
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
    k,t = rec[first+3]
    l,u = gap(t,k)
    assert F*u<2*Q and F*u*1024<(G+1)*Q and F*l*2048>(G+1)*Q
    v = lower(G+1)
    assert v>=k
    say('NEXT',G+1,'first b forcing a mark',81,'cap',arcs.arc_cap(G+1,81,1),
        'one-arc lower bound for all b>=70',v,'excess',v-k)
    say('ALL BUDGETS THROUGH',G,'EXCLUDED. FLOOR',G+1,
        'gains over 211, 208, 200, 178',*(G+1-old for old in (211,208,200,178)))

if __name__=='__main__':
    assert __debug__
    inputs()
    say('SECTION 9 lower bound on 211 one-arc cap for all b>=70',lower(211))
    build()
    proof()
